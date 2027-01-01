// An independent left-to-right exhaustive check, with a single forward cut.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Mask = std::uint64_t;
constexpr Mask bit(unsigned x) { return Mask{1} << x; }

struct Check {
    const unsigned D;
    Mask S[4]{}, F[4]{};
    std::uint64_t nodes = 0;
    unsigned g[64]{};

    bool search(unsigned y, unsigned used) {
        ++nodes;
        if (y == D) return true;
        for (unsigned i = 0; i < 4 && i <= used; ++i) {
            if (F[i] & bit(y)) continue;
            g[y] = i + 1;
            Mask old = F[i];
            S[i] |= bit(y);
            // x <= y is already present and x+x+y <= D is required.
            Mask eligible = S[i] & (bit((D-y)/2 + 1) - 1);
            F[i] |= eligible << y;
            Mask all = F[0] & F[1] & F[2] & F[3];
            if (!(all >> (y + 1)) && search(y + 1, std::max(used, i + 1)))
                return true;
            S[i] ^= bit(y);
            F[i] = old;
        }
        return false;
    }
};

int main() {
    for (unsigned d : {61, 62}) {
        Check c{d};
        bool sat = c.search(1, 0);
        if (sat) {
            for (unsigned x = 1; x < d; ++x) {
                std::cout << c.g[x];
                for (unsigned y = x; 2*x + y <= d; ++y)
                    if (c.g[x] == c.g[y] && c.g[x] == c.g[x+y])
                        throw std::logic_error("bad witness");
            }
            std::cout << '\n';
        }
        std::cout << "D=" << d << " valid coloring=" << sat
                  << " calls=" << c.nodes << '\n';
        if (sat != (d == 61)) return 1;
    }
}
