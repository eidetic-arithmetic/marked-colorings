// Nick Etz and Jason Gray, with OpenAI assistance.
// Exact lower hull for Pair-Frontier.md.
#include "weighted_shift.hpp"
#include <iostream>
#include <memory>
#include <numeric>
#include <set>
using namespace std;

using Point = array<int,3>;
using Plane = array<int,4>;
const vector<Point> vertices = {
    {0,100,100}, {45,75,75}, {56,70,70}, {252,0,0},
    {100,0,150}, {100,150,0}, {105,0,140}, {105,140,0}
};

int dot(Point x, Point y) {
    return x[0]*y[0] + x[1]*y[1] + x[2]*y[2];
}
set<Plane> facets() {
    set<Plane> result;
    for (Point x : vertices) {
        vector<Point> rays = {{1,0,0},{0,1,0},{0,0,1}};
        for (Point y : vertices)
            rays.push_back({y[0]-x[0],y[1]-x[1],y[2]-x[2]});
        for (Point a : rays) for (Point b : rays) {
            Point t;
            for (int j=0; j<3; ++j) {
                int k=(j+1)%3, l=(j+2)%3;
                t[j] = a[k]*b[l]-a[l]*b[k];
            }
            int g = gcd(t[0],gcd(t[1],t[2]));
            if (!g || min({t[0],t[1],t[2]}) < 0) continue;
            for (int& c : t) c /= g;
            int d = dot(t,x);
            if (!d) continue;
            bool valid = true;
            for (Point y : vertices) if (dot(t,y)<d) valid = false;
            if (valid)
                result.insert({t[0],max(t[1],t[2]),min(t[1],t[2]),d});
        }
    }
    return result;
}

int main() {
    const set<Plane> expected = {
        {1,1,0,100}, {4,5,2,700}, {20,29,15,4200},
        {20,35,21,5040}, {140,177,75,25200}
    };
    assert(facets() == expected);
    vector<vector<int>> parts = {{},{1024},{2048}};
    for (int j = 0; j < 10; ++j) parts[0].push_back(1<<j);
    auto graph = make_unique<shift_graph::Weighted<1344>>();
    for (auto [u,v,w,d] : expected) {
        vector<int> sites, weights;
        // Omit both-point sites, and omit any layer of zero weight.
        for (int t = 0; t < 3072; ++t) {
            if (__builtin_popcount(t) != 5) continue;
            int c = t < 1024 ? u : (t < 2048 ? v : w);
            if (!c) continue;
            sites.push_back(t);
            weights.push_back(c);
        }
        int total = accumulate(weights.begin(),weights.end(),0);
        assert(total == 252*u + 210*(v+w));
        long long before = graph->calls;
        assert(!graph->covers(sites,parts,weights,total-d+1));
        cout << u << ' ' << v << ' ' << w << " bound " << d
             << " nodes " << graph->calls-before << endl;
    }
}
