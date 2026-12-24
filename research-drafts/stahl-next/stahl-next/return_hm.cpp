// One mark on the retained eleven points, with a Hilton--Milner color
// centered there. See return-eleven.md.
#include "regular.hpp"

vector<Shape> shapes;
Family prior[5];
int gain[5], tie_score[5];
uint64_t nodes[5], tests;

void search(int left, int need, const Row &r, const Cells &groups) {
    ++nodes[left];
    if (left == 1) {
        if (int(r[0].count()) < need) return;
        ++tests;
        assert(!one_color(r[0], int(r[0].count()) - need));
        return;
    }
    int quota = (need+left-1)/left;
    assert(quota >= 68);
    prior[left] = r[0];
    // The initial support omits just five sites.
    int cap = left == 4 ? 92 : min(92, gain[4]+5);
    auto visit = [&](const Family &f) {
        for (int i = left+1; i <= 4; ++i) {
            Family old = f & prior[i];
            int value = old.count();
            if (value > gain[i] ||
                (value == gain[i] && int((old & ~star[0]).count()) > tie_score[i])) return;
        }
        Family paid = f & r[0];
        gain[left] = paid.count();
        tie_score[left] = (paid & ~star[0]).count();
        assert(gain[left] >= quota);
        if (left == 2) search(1, need-gain[left], pay(r, f), {});
        else search(left-1, need-gain[left], pay(r, f), refine(groups, f));
    };
    place_regular(shapes, quota, cap, r[0], groups, visit);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    const auto types = read_types(argv[1]);
    for (const auto &t : types) shapes.emplace_back(t);
    Row r;
    for (int v = 0; v < V; ++v) {
        int s = points[v];
        if ((s & 31) == s) continue;
        r[0].set(v);
        if ((s & 1) && !(s & 30)) r[1].set(v);
    }
    assert(r[0].count() == 325 && r[1].count() == 20);
    search(4, 320, r, {{0}, {1,2,3,4}, {5,6,7,8,9,10}});
    cout << "One marked center, prefixes " << nodes[3] << " " << nodes[2] << " "
         << nodes[1] << ", one-color tests " << tests << endl;
}
