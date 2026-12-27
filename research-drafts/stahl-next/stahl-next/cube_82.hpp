// Charge at most 18, total budget 81. See Eighty-Two.md.
// A cutoff or failed packing abandons the entire root. Only a proof
// with all children closed can exclude an assignment.
vector<Prices> final_prices;
long long retries[limit+1], attempts, unresolved;
long long restarts, five_axes, long_calls, price_tests, final_cuts;
int calls;
bool failed, retrying;

void visit(int c, const Block *cache) {
    if (failed) return;
    if (++calls > (retrying ? 800 : 32)) {
        failed = true;
        return;
    }
    if (test_order(c, cache)) return;
    if (!retrying) {
        failed = true;
        return;
    }
    ++retries[c];
    int saved[64];
    copy(label, label + 64, saved);
    On old = deleted, prior = confirmed;
    int p[6] = {0,1,2,3,4,5};
    for (int it = 0; it < 24; ++it) {
        ++attempts;
        int shift = (37*it + 16) % 64;
        if (it && it % 6 == 0)
            for (int j = 0; j < 23; ++j) next_permutation(p, p + 6);
        int image[64];
        for (int x = 0; x < 64; ++x) {
            int y = shift;
            for (int j = 0; j < 6; ++j)
                if ((x >> j) & 1) y ^= 1 << p[j];
            image[x] = y;
            label[y] = saved[x];
        }
        deleted.reset();
        confirmed.reset();
        for (int t = 0; t < 192; ++t) if (old[t] || prior[t]) {
            const auto &e = edges[t];
            int u = at[image[e.x]][p[__builtin_ctz(e.x ^ e.y)]];
            if (old[t]) deleted.set(u);
            else confirmed.set(u);
        }
        if (test_order(c, nullptr)) {
            copy(saved, saved + 64, label);
            deleted = old;
            confirmed = prior;
            return;
        }
    }
    copy(saved, saved + 64, label);
    deleted = old;
    confirmed = prior;
    failed = true;
}

void check(int c, const Block *cache) {
    if (deleted.any()) {
        if (!retrying && !failed) ++depth_count[deleted.count()];
        visit(c, cache);
        return;
    }
    assert(confirmed.none());
    if (++depth_count[0] % 1000000 == 0)
        cerr << depth_count[0] << " restarts " << restarts
             << " final prices " << final_cuts << " unresolved " << unresolved << endl;
    retrying = failed = false;
    calls = 0;
    visit(c, cache);
    if (!failed) return;

    assert(deleted.none() && confirmed.none());
    ++restarts;
    // The five-coordinate theorem applies at this minimizing matching.
    for (int i = 0; i < 6; ++i) {
        bool changes = false;
        for (int x = 0; x < 64; ++x)
            changes |= label[x] != label[x ^ (1 << i)];
        if (!changes) {
            ++five_axes;
            return;
        }
    }

    // Rebuild all edge masks from the root labels.
    retrying = true;
    failed = false;
    calls = 0;
    visit(c, nullptr);
    long_calls += calls;
    assert(deleted.none() && confirmed.none());
    if (!failed) return;

    ++price_tests;
    for (const Prices &pr : final_prices) if (pr.reject(deleted)) {
        ++final_cuts;
        return;
    }
    ++unresolved;
    for (int v : label) cerr << v;
    cerr << " cost " << c << endl;
}
