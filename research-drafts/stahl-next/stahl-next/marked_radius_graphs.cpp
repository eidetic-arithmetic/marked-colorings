#define main original_ordinary_pairs_main
#include "ordinary_pairs.cpp"
#undef main

int main(int argc, char **argv) {
    assert(argc == 2);
    ifstream input(argv[1]);
    assert(input);
    Graphs<12> twelve;
    Graphs<13> thirteen;
    Graphs<14> fourteen;
    int points, upper;
    string types;
    while (input >> points >> types >> upper) {
        switch (points) {
            case 12: twelve.reject(types, upper); break;
            case 13: thirteen.reject(types, upper); break;
            case 14: fourteen.reject(types, upper); break;
            default: assert(false);
        }
    }
    assert(input.eof());
    assert((twelve.queries == 15 && !thirteen.queries && !fourteen.queries) ||
           (!twelve.queries && thirteen.queries == 23 && fourteen.queries == 24));
    cout << "Graph queries " << twelve.queries << " " << thirteen.queries << " " << fourteen.queries
         << ", prefixes " << twelve.calls << " " << thirteen.calls << " " << fourteen.calls << endl;
}
