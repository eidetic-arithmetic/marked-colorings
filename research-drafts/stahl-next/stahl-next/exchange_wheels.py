#!/usr/bin/env python3
"""Find and check exchange wheels for an antipodal middle-layer signing.

A signing JSON file contains k and high, a list of high (k+1)-sets on
points numbered 0 through 2k+1. The find command emits a wheel certificate
as JSON, or null if no rim of length at least three is found. The check
command reads the signing and the certificate separately.
"""

import argparse
from collections import deque
from itertools import combinations, combinations_with_replacement, islice, permutations
import json
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def points(mask):
    return [bit.bit_length() - 1 for bit in bits(mask)]


def point_set(elements, size, order):
    if len(elements) != size or any(type(point) is not int or not 0 <= point < order for point in elements):
        raise ValueError(f"expected {size} points between 0 and {order - 1}")
    if len(set(elements)) != size:
        raise ValueError("repeated point")
    return sum(1 << point for point in elements)


class Signing:
    def __init__(self, k, high):
        if type(k) is not int or k < 1:
            raise ValueError("k must be a positive integer")
        self.k = k
        self.order = 2 * k + 2
        self.ground = (1 << self.order) - 1
        self.high = frozenset(high)
        self.branches = self.layer(k)
        middle = self.layer(k + 1)
        if not self.high.issubset(middle) or any((x in self.high) == ((self.ground ^ x) in self.high) for x in middle):
            raise ValueError("exactly one set of every middle complement pair must be high")
        self.routes = {}

    def layer(self, size):
        return [sum(choice) for choice in combinations(bits(self.ground), size)]

    @classmethod
    def read(cls, path):
        data = json.loads(path.read_text())
        k = data["k"]
        if type(k) is not int or k < 1:
            raise ValueError("k must be a positive integer")
        return cls(k, (point_set(row, k + 1, 2 * k + 2) for row in data["high"]))

    def data(self):
        return {"k": self.k, "high": [points(mask) for mask in sorted(self.high)]}

    def extensions(self, branch):
        return sum((branch | inserted) in self.high for inserted in bits(self.ground ^ branch))

    def route(self, left, right):
        """Return explicit reducing moves, or None if the pair fails."""
        if not left & right:
            return ()
        if left > right:
            moves = self.route(right, left)
            return None if moves is None else tuple((1 - side, x, y) for side, x, y in moves)
        pair = (left, right)
        if pair not in self.routes:
            self.routes[pair] = self.first_route(left, right)
        return self.routes[pair]

    def first_route(self, left, right):
        for side, branch in enumerate((left, right)):
            for inserted in bits(self.ground ^ (left | right)):
                if (branch | inserted) not in self.high:
                    continue
                for removed in bits(left & right):
                    changed = branch ^ removed ^ inserted
                    suffix = self.route(changed, right) if side == 0 else self.route(left, changed)
                    if suffix is not None:
                        return ((side, removed, inserted), *suffix)
        return None


def rim_edges(signing, hub, branches):
    for i, j in combinations_with_replacement(range(len(branches)), 2):
        left, right = branches[i], branches[j]
        if not hub & left & right and signing.route(left, right) is not None:
            yield i, j


class Cover:
    def __init__(self, signing, hub):
        self.outside = signing.ground ^ hub
        self.branches = [branch for branch in signing.branches if signing.route(hub, branch) is not None]
        self.labels = [label for branch in self.branches
                       for label in (branch & self.outside, self.outside ^ (branch & self.outside))]
        self.neighbors = [[] for label in self.labels]
        for i, j in rim_edges(signing, hub, self.branches):
            for a, b in {(2 * i, 2 * j + 1), (2 * j, 2 * i + 1)}:
                self.neighbors[a].append(b)
                self.neighbors[b].append(a)

        self.component = [-1] * len(self.labels)
        self.stationary = []
        for node, label in enumerate(self.labels):
            if self.component[node] >= 0:
                continue
            group = [node]
            number = len(self.stationary)
            self.component[node] = number
            for current in group:
                for neighbor in self.neighbors[current]:
                    if self.labels[neighbor] == label and self.component[neighbor] < 0:
                        self.component[neighbor] = number
                        group.append(neighbor)
            self.stationary.append(group)
        self.arcs = [{} for group in self.stationary]
        for a, neighbors in enumerate(self.neighbors):
            for b in neighbors:
                source, target = self.component[a], self.component[b]
                if source != target:
                    self.arcs[source][target] = (a, b)

    def find(self):
        tested = set()
        for start in range(0, len(self.labels), 2):
            source = self.component[start]
            if source in tested:
                continue
            # The involution exchanging the sheets maps entire components.
            tested.add(source)
            finish = start ^ 1
            trail = self.find_trail(start, finish)
            if trail is not None:
                return [self.branches[node // 2] for node in trail[:-1]]
        return None

    def find_trail(self, start, finish):
        source, target = self.component[start], self.component[finish]
        initial = self.labels[start]
        previous = {source: None}
        queue = deque([source])
        while queue and target not in previous:
            group = queue.popleft()
            changed = initial ^ self.labels[self.stationary[group][0]]
            for other, (a, b) in self.arcs[group].items():
                if other in previous or changed & (initial ^ self.labels[b]) != changed:
                    continue
                # An isolated rim loop gives a one-edge full path, but
                # cannot give a rim of length at least three.
                if group == source and other == target and len(self.stationary[source]) == 1:
                    continue
                previous[other] = (a, b)
                queue.append(other)
        if target not in previous:
            return None
        arcs = []
        group = target
        while group != source:
            a, b = previous[group]
            arcs.append((a, b))
            group = self.component[a]
        trail = [start]
        for a, b in reversed(arcs):
            trail.extend(self.stationary_path(trail[-1], a)[1:])
            trail.append(b)
        trail.extend(self.stationary_path(trail[-1], finish)[1:])
        if len(trail) == 2:
            neighbor = next(b for b in self.neighbors[start] if self.component[b] == source)
            trail = [start, neighbor] + trail
        return trail

    def stationary_path(self, start, finish):
        previous = {start: None}
        queue = deque([start])
        while finish not in previous:
            a = queue.popleft()
            for b in self.neighbors[a]:
                if b not in previous and self.component[b] == self.component[start]:
                    previous[b] = a
                    queue.append(b)
        path = [finish]
        while path[-1] != start:
            path.append(previous[path[-1]])
        return path[::-1]


def cycle_edges(rim):
    return zip(rim, rim[1:] + rim[:1])


def certificate(signing, hub, rim):
    def moves(left, right):
        return [[side, x.bit_length() - 1, y.bit_length() - 1] for side, x, y in signing.route(left, right)]

    return {
        "hub": points(hub), "rim": [points(branch) for branch in rim],
        "spokes": [moves(hub, branch) for branch in rim],
        "rim_edges": [moves(left, right) for left, right in cycle_edges(rim)],
    }


def check_certificate(signing, data):
    hub = point_set(data["hub"], signing.k, signing.order)
    rim = [point_set(row, signing.k, signing.order) for row in data["rim"]]
    if len(rim) < 3 or len(rim) % 2 == 0:
        raise ValueError("rim length must be odd and at least three")
    counts = [0] * signing.order
    for left, right in cycle_edges(rim):
        if hub & left & right:
            raise ValueError("a hub point occurs in consecutive rim sets")
        for point in points(signing.ground & ~(hub | (left ^ right))):
            counts[point] += 1
    if any(counts[point] != 1 for point in points(signing.ground ^ hub)):
        raise ValueError("an exterior point does not have exactly one equality")

    for edges, routes in (([(hub, branch) for branch in rim], data["spokes"]),
                          (list(cycle_edges(rim)), data["rim_edges"])):
        for (left, right), moves in zip(edges, routes, strict=True):
            pair = [left, right]
            if len(moves) != (left & right).bit_count():
                raise ValueError("wrong number of reducing moves")
            for side, removed, inserted in moves:
                if type(side) is not int or side not in (0, 1):
                    raise ValueError("unknown end of the pair")
                x = point_set([removed], 1, signing.order)
                y = point_set([inserted], 1, signing.order)
                if not (pair[0] & pair[1] & x) or (pair[0] | pair[1]) & y or (pair[side] | y) not in signing.high:
                    raise ValueError("illegal reducing move")
                pair[side] ^= x | y
            if pair[0] & pair[1]:
                raise ValueError("moves did not end with disjoint sets")


def direct_word(signing, left, right):
    """Test the high-then-low condition by explicitly ordering both point sets."""
    overlap = list(bits(left & right))
    outside = list(bits(signing.ground ^ (left | right)))
    for removed in permutations(overlap):
        for inserted in permutations(outside, len(removed) + 1):
            middle = left | inserted[0]
            was_low = middle not in signing.high
            for x, y in zip(removed, inserted[1:]):
                middle ^= x | y
                high = middle in signing.high
                if was_low and high:
                    break
                was_low = not high
            else:
                return True
    return False


def direct_rim(signing, hub, compatible):
    """Search literal rim walks, counting equality events without a cover."""
    outside = signing.ground ^ hub
    branches = [branch for branch in signing.branches if compatible[hub, branch]]
    neighbors = {branch: [other for other in branches
                         if not hub & branch & other and compatible[branch, other]]
                 for branch in branches}
    for start in branches:
        queue = [(start, 0, 0, 0)]
        seen = set(queue)
        for branch, used, parity, length in queue:
            for other in neighbors[branch]:
                equal = outside & ~(branch ^ other)
                if used & equal:
                    continue
                target = (other, used | equal, 1 - parity, min(3, length + 1))
                if target == (start, outside, 1, 3):
                    return True
                if target not in seen:
                    seen.add(target)
                    queue.append(target)
    return False


def find(signing, chosen=None):
    candidates = [chosen] if chosen is not None else sorted(signing.branches, key=signing.extensions, reverse=True)
    for hub in candidates:
        rim = Cover(signing, hub).find()
        if rim is not None:
            data = certificate(signing, hub, rim)
            check_certificate(signing, data)
            return data
    return None


def parity_fixture(k, parity):
    """The parity signing with an extreme degree failing hub and a rectangle."""
    if k < 5 or k % 2 == 0:
        raise ValueError("the parity obstruction uses odd k at least five")
    inside = (1 << k) - 1
    ground = (1 << (2 * k + 2)) - 1
    middle = (sum(choice) for choice in combinations(bits(ground), k + 1))
    signing = Signing(k, (mask for mask in middle if (mask & inside).bit_count() % 2 == parity))
    inner, outer = iter(bits(inside)), iter(bits(ground ^ inside))

    def take(s_count, y_count):
        return sum(islice(inner, s_count)) + sum(islice(outer, y_count))

    a, r = divmod(k, 4)
    y = (k - 1) // 2 - a
    c00, c01, c10, c11 = (take(a, y) for _ in range(4))
    s0, s1, s2, s3 = (take(int(i < r), int(i >= r)) for i in range(4))
    hub = c00 | c01 | s0
    rim = [c10 | c11 | s1, c00 | c10 | s2, c01 | c11 | s3]
    data = certificate(signing, hub, rim)
    check_certificate(signing, data)
    return signing, inside, data


def compare(signing, hubs):
    compatible = {}
    for a, b in combinations_with_replacement(signing.branches, 2):
        expected = direct_word(signing, a, b)
        assert (signing.route(a, b) is not None) == expected
        assert (signing.route(b, a) is not None) == expected
        compatible[a, b] = compatible[b, a] = expected
    successful = 0
    for hub in hubs:
        rim = Cover(signing, hub).find()
        assert (rim is not None) == direct_rim(signing, hub, compatible)
        if rim is not None:
            successful += 1
            check_certificate(signing, certificate(signing, hub, rim))
    return successful


def exhaustive():
    for k in (1, 2):
        ground = (1 << (2 * k + 2)) - 1
        left = [sum(choice) for choice in combinations(bits(ground), k + 1) if choice[0] == 1]
        tested = 1 << len(left)
        full = all_hubs = 0
        for word in range(tested):
            signing = Signing(k, (middle if word >> i & 1 else ground ^ middle for i, middle in enumerate(left)))
            successful = compare(signing, signing.branches)
            full += successful == len(signing.branches)
            all_hubs += successful
        print(f"k={k} all {tested} signings checked, {all_hubs} successful hubs in total, "
              f"{full} signings where every hub works", flush=True)
    k = 3
    parity_set = (1 << k) - 1
    ground = (1 << (2 * k + 2)) - 1
    middle = tuple(sum(choice) for choice in combinations(bits(ground), k + 1))
    for parity in (0, 1):
        signing = Signing(k, (mask for mask in middle if (mask & parity_set).bit_count() % 2 == parity))
        successful = compare(signing, signing.branches)
        print(f"k=3 parity {parity}: both searches agree on all 56 hubs, {successful} work.", flush=True)
    for parity in (0, 1):
        signing, hub, data = parity_fixture(5, parity)
        extreme = (signing.k + 2) * parity
        assert [branch for branch in signing.branches if signing.extensions(branch) == extreme] == [hub]
        cover = Cover(signing, hub)
        assert not any(cover.neighbors) and cover.find() is None
        check_certificate(signing, data)
        print(f"k=5 parity {parity}: unique hub with {extreme} high extensions has no rim edges; "
              "another hub has a verified triangular rim.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    finder = actions.add_parser("find")
    finder.add_argument("signing", type=Path)
    finder.add_argument("--hub", type=int, nargs="+", help="search only this hub")
    checker = actions.add_parser("check")
    checker.add_argument("signing", type=Path)
    checker.add_argument("certificate", type=Path)
    actions.add_parser("audit")
    fixture = actions.add_parser("parity", help="emit a parity signing, a failing hub and a successful wheel")
    fixture.add_argument("k", type=int)
    fixture.add_argument("--even-high", action="store_true")
    args = parser.parse_args()
    if args.action == "audit":
        exhaustive()
    elif args.action == "parity":
        signing, hub, data = parity_fixture(args.k, int(not args.even_high))
        print(json.dumps({"signing": signing.data(), "failing_hub": points(hub), "certificate": data}))
    elif args.action == "find":
        signing = Signing.read(args.signing)
        hub = point_set(args.hub, signing.k, signing.order) if args.hub is not None else None
        print(json.dumps(find(signing, hub)))
    else:
        check_certificate(Signing.read(args.signing), json.loads(args.certificate.read_text()))
        print("Wheel certificate verified.")


if __name__ == "__main__":
    main()
