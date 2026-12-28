#include <algorithm>
#include <charconv>
#include <climits>
#include <cstddef>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;

// Zero is reserved for clause terminators. The parser bounds every variable.
std::size_t index(int literal) {
    return 2 * static_cast<std::size_t>(literal < 0 ? -literal : literal) + (literal < 0);
}

class Propagation {
    std::vector<signed char> values;
    Clause trail;
    std::size_t head = 0;
    std::vector<Clause> implications;
    std::vector<std::vector<std::size_t>> watches;
    Clause arena;
    bool inconsistent = false;

    int value(int literal) const {
        return literal < 0 ? -values[-literal] : values[literal];
    }

    bool assign(int literal) {
        int previous = value(literal);
        if (previous != 0) return previous > 0;
        values[literal < 0 ? -literal : literal] = literal < 0 ? -1 : 1;
        trail.push_back(literal);
        return true;
    }

    bool propagate() {
        while (head < trail.size()) {
            int literal = trail[head++];
            for (int other : implications[index(literal)]) {
                if (!assign(other)) return false;
            }
            auto& pending = watches[index(literal)];
            std::size_t i = 0;
            while (i < pending.size()) {
                auto start = pending[i];
                int* clause = arena.data() + start;
                if (clause[0] != -literal) std::swap(clause[0], clause[1]);
                if (value(clause[1]) > 0) {
                    ++i;
                    continue;
                }
                int* replacement = clause + 2;
                while (*replacement && value(*replacement) < 0) ++replacement;
                if (*replacement) {
                    std::swap(clause[0], *replacement);
                    // The new watch is on a different literal, so pending stays valid.
                    watches[index(-clause[0])].push_back(start);
                    pending[i] = pending.back();
                    pending.pop_back();
                } else {
                    if (!assign(clause[1])) return false;
                    ++i;
                }
            }
        }
        return true;
    }

public:
    explicit Propagation(int variables)
        : values(variables + 1), implications(index(variables) + 2),
          watches(index(variables) + 2) {}

    bool root_conflict() const { return inconsistent; }

    // This operation is also used with polarity +1 for the activation tests.
    bool conflict(const Clause& assumptions, int polarity) {
        if (inconsistent) return true;
        auto root = trail.size();
        bool contradicted = false;
        for (int literal : assumptions) {
            if (!assign(polarity * literal)) {
                contradicted = true;
                break;
            }
        }
        if (!contradicted) contradicted = !propagate();
        while (trail.size() > root) {
            int literal = trail.back();
            values[literal < 0 ? -literal : literal] = 0;
            trail.pop_back();
        }
        // Watch moves remain valid when temporary assignments are undone.
        head = root;
        return contradicted;
    }

    void add(Clause& clause) {
        if (inconsistent) return;
        std::sort(clause.begin(), clause.end(), [](int a, int b) { return index(a) < index(b); });
        std::size_t size = 0;
        int previous = 0;
        for (int literal : clause) {
            int current = value(literal);
            if (current > 0 || literal == -previous) return;
            if (current == 0 && literal != previous) clause[size++] = literal;
            previous = literal;
        }
        if (size == 0) {
            inconsistent = true;
        } else if (size == 1) {
            inconsistent = !assign(clause[0]) || !propagate();
        } else if (size == 2) {
            implications[index(-clause[0])].push_back(clause[1]);
            implications[index(-clause[1])].push_back(clause[0]);
        } else {
            auto start = arena.size();
            arena.insert(arena.end(), clause.begin(), clause.begin() + size);
            arena.push_back(0);
            watches[index(-clause[0])].push_back(start);
            watches[index(-clause[1])].push_back(start);
        }
    }
};

const char* skip_space(const char* cursor, const char* end) {
    while (cursor != end && (*cursor == ' ' || *cursor == '\t' || *cursor == '\r')) ++cursor;
    return cursor;
}

struct Row {
    Clause literals;
    bool deletion = false;
};

// The audit writes one clause per line. A row has exactly one final zero.
bool read_row(const std::string& line, int variables, bool allow_deletion, Row& row) {
    auto end = line.data() + line.size();
    auto cursor = skip_space(line.data(), end);
    if (cursor == end || *cursor == 'c') return false;
    row.literals.clear();
    row.deletion = allow_deletion && *cursor == 'd';
    if (row.deletion) {
        ++cursor;
        auto number = skip_space(cursor, end);
        if (number == cursor) throw std::runtime_error("expected space after d");
        cursor = number;
    }
    while (cursor != end) {
        int literal;
        auto result = std::from_chars(cursor, end, literal);
        if (result.ec != std::errc() || literal < -variables || literal > variables)
            throw std::runtime_error("invalid literal");
        auto next = skip_space(result.ptr, end);
        if (next != end && next == result.ptr) throw std::runtime_error("invalid separator");
        if (literal == 0) {
            if (next != end) throw std::runtime_error("extra tokens after zero");
            return true;
        }
        row.literals.push_back(literal);
        cursor = next;
    }
    throw std::runtime_error("missing clause terminator");
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc < 2 || argc > 3) {
        std::cerr << "Usage: rup-check CNF [ACTIVATIONS] < PROOF\n";
        return 2;
    }
    const bool conditional = argc == 3;
    const char* source = "CNF";
    std::size_t line_number = 0;
    try {
        std::ifstream cnf(argv[1]);
        if (!cnf) throw std::runtime_error("cannot open CNF");
        std::string line;
        while (std::getline(cnf, line)) {
            ++line_number;
            auto start = line.find_first_not_of(" \t\r");
            if (start != std::string::npos && line[start] != 'c') break;
        }
        std::istringstream header(line);
        std::string prefix, format, extra;
        int variables;
        long long expected;
        if (!(header >> prefix >> format >> variables >> expected) || prefix != "p" ||
            format != "cnf" || variables < 0 || variables > INT_MAX / 2 || expected < 0 ||
            header >> extra)
            throw std::runtime_error("expected p cnf VARIABLES CLAUSES");

        Propagation engine(variables);
        Row row;
        long long inputs = 0;
        while (std::getline(cnf, line)) {
            ++line_number;
            if (!read_row(line, variables, false, row)) continue;
            engine.add(row.literals);
            ++inputs;
        }
        if (!cnf.eof() || cnf.bad()) throw std::runtime_error("CNF read error");
        if (inputs != expected) throw std::runtime_error("CNF clause count differs from header");
        bool input_up = engine.root_conflict();

        source = "proof";
        line_number = 0;
        std::size_t additions = 0, deletions = 0, markers = 0;
        bool empty_checked = false;
        while (std::getline(std::cin, line)) {
            ++line_number;
            if (!read_row(line, variables, true, row)) continue;
            if (row.deletion) {
                // Every retained clause is a consequence of the original CNF.
                ++deletions;
                continue;
            }
            if (conditional && row.literals.empty()) {
                // These markers can refer to individual solves under assumptions.
                ++markers;
                continue;
            }
            if (!engine.conflict(row.literals, -1)) throw std::runtime_error("addition fails RUP");
            if (row.literals.empty()) empty_checked = true;
            engine.add(row.literals);
            ++additions;
        }
        if (!std::cin.eof() || std::cin.bad()) throw std::runtime_error("proof read error");

        std::size_t goals = 0;
        if (conditional) {
            source = "activations";
            line_number = 0;
            std::ifstream activations(argv[2]);
            if (!activations) throw std::runtime_error("cannot open activations");
            while (std::getline(activations, line)) {
                ++line_number;
                if (!read_row(line, variables, false, row)) continue;
                if (!engine.conflict(row.literals, 1))
                    throw std::runtime_error("activation assumptions fail unit propagation");
                ++goals;
            }
            if (!activations.eof() || activations.bad())
                throw std::runtime_error("activations read error");
            if (goals == 0) throw std::runtime_error("no activation tests given");
        } else if (!input_up && !empty_checked) {
            throw std::runtime_error("missing checked empty clause");
        }
        std::cout << variables << ' ' << inputs << ' ' << additions << ' ' << deletions << ' '
                  << markers << ' ' << goals << ' ' << input_up << '\n';
    } catch (const std::exception& error) {
        std::cerr << source << " line " << line_number << ": " << error.what() << '\n';
        return 1;
    }
}
