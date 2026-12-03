#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

using U32 = std::uint32_t;
using U64 = std::uint64_t;
using I64 = std::int64_t;

constexpr U32 first_order = 246, last_order = 500'000;
const char* table_header = "lo\thi\tT_lo\tT_hi\tS_hi(T_hi)";

U32 floor_root(U64 value) {
    U64 r = static_cast<U64>(std::sqrt(static_cast<double>(value)));
    while ((r + 1)*(r + 1) <= value) ++r;
    while (r*r > value) --r;
    return static_cast<U32>(r);
}

U64 whole_integer_box(U32 side, U64 cutoff) {
    // All positive lattice points, including nonprimitive ones. The first
    // floor(cutoff/side) columns are full. Reflect about the diagonal.
    if (cutoff >= U64(side)*side) return U64(side)*side;
    U32 diagonal = floor_root(cutoff);
    U32 full = static_cast<U32>(cutoff / side);
    U64 half = U64(side)*full;
    if (cutoff <= std::numeric_limits<U32>::max()) {
        U32 small_cutoff = static_cast<U32>(cutoff);
        for (U32 x = full + 1; x <= diagonal; ++x) half += small_cutoff / x;
    } else {
        for (U32 x = full + 1; x <= diagonal; ++x) half += cutoff / x;
    }
    return 2*half - U64(diagonal)*diagonal;
}

struct Sieve {
    std::vector<U64> totals;
    std::vector<int> mu, mertens;

    explicit Sieve(U32 n) : totals(n+1), mu(n+1,1), mertens(n+1) {
        std::vector<U32> phi(n+1);
        for (U32 i = 0; i <= n; ++i) phi[i] = i;
        for (U32 p = 2; p <= n; ++p) {
            if (phi[p] != p) continue;
            for (U32 i = p; i <= n; i += p) {
                phi[i] -= phi[i] / p;
                mu[i] = -mu[i];
            }
            U64 sq = U64(p)*p;
            for (U64 i = sq; i <= n; i += sq) mu[static_cast<U32>(i)] = 0;
        }
        for (U32 i = 1; i <= n; ++i) {
            totals[i] = totals[i-1] + phi[i];
            mertens[i] = mertens[i-1] + mu[i];
        }
    }

    I64 primitive_box(U32 n, U64 threshold) const {
        // Möbius inversion acts on the entire two-dimensional square.
        U32 last = std::min(n, floor_root(threshold));
        U32 direct = std::min(last, 4*floor_root(n) + 16);
        I64 count = 0;
        for (U32 d = 1; d <= direct; ++d) {
            if (mu[d] != 0) {
                auto box = whole_integer_box(n/d, threshold/(U64(d)*d));
                count += I64(mu[d])*static_cast<I64>(box);
            }
        }
        for (U32 d = direct + 1; d <= last;) {
            U32 side = n/d;
            U64 cap = threshold/(U64(d)*d);
            U32 end = std::min({last, n/side, floor_root(threshold/cap)});
            int weight = mertens[end] - mertens[d-1];
            if (weight != 0) count += I64(weight)*static_cast<I64>(whole_integer_box(side,cap));
            d = end + 1;
        }
        return count;
    }
};

void replay(const std::string& filename) {
    std::ifstream input(filename);
    std::string header;
    if (!std::getline(input, header) || header != table_header)
        throw std::runtime_error("unexpected TSV header");
    Sieve sieve(last_order);
    U32 expected_lo = first_order, number = 0, lo, hi;
    U64 tlo, thi, shi;
    U64 least_size = std::numeric_limits<U64>::max(), least_diagonal = least_size;
    std::string line;
    while (std::getline(input, line)) {
        std::istringstream fields(line);
        if (!(fields >> lo >> hi >> tlo >> thi >> shi) || !(fields >> std::ws).eof())
            throw std::runtime_error("malformed data row after order " + std::to_string(expected_lo-1));
        if (lo != expected_lo || lo > hi || hi > last_order ||
            tlo != sieve.totals[lo] || thi != sieve.totals[hi])
            throw std::runtime_error("order or totient mismatch at " + std::to_string(lo));
        I64 fresh = sieve.primitive_box(hi, thi);
        if (fresh < 0 || static_cast<U64>(fresh) != shi)
            throw std::runtime_error("primitive-box mismatch at " + std::to_string(hi));
        if (4*(tlo-1) < U64(hi)*hi || 3*shi+3 > 4*tlo ||
            (lo > first_order && 3*shi+3 <= 4*sieve.totals[lo-1]))
            throw std::runtime_error("interval bounds failed at " + std::to_string(lo));
        least_size = std::min(least_size, 4*tlo-3*shi-3);
        least_diagonal = std::min(least_diagonal, 4*(tlo-1)-U64(hi)*hi);
        expected_lo = hi + 1;
        ++number;
        if (number % 2000 == 0) std::cout << "checked " << number << ", through " << hi << std::endl;
    }
    if (!input.eof() || number != 10'631 || expected_lo != last_order+1)
        throw std::runtime_error("incomplete interval coverage");
    std::cout << "verified " << number << " complete intervals [" << first_order << ',' << last_order
              << "]; minimum strong-size slack " << least_size
              << ", minimum strict-diagonal slack " << least_diagonal << '\n';
}

void generate(std::ostream& output) {
    struct Record { U32 lo, hi; U64 tlo, thi, shi; };
    Sieve sieve(last_order);
    std::vector<Record> records;
    for (U32 hi = last_order; hi >= first_order;) {
        U64 thi = sieve.totals[hi];
        I64 exact = sieve.primitive_box(hi, thi);
        if (exact < 0) throw std::runtime_error("negative primitive count");
        U64 shi = static_cast<U64>(exact);
        auto end = sieve.totals.begin() + hi + 1;
        auto at = std::lower_bound(sieve.totals.begin() + first_order, end, (3*shi+6)/4);
        if (at == end || 4*(*at-1) < U64(hi)*hi)
            throw std::runtime_error("no suitable interval at " + std::to_string(hi));
        U32 lo = static_cast<U32>(at - sieve.totals.begin());
        records.push_back({lo, hi, *at, thi, shi});
        hi = lo - 1;
    }
    output << table_header << '\n';
    for (auto it = records.rbegin(); it != records.rend(); ++it) {
        output << it->lo << '\t' << it->hi << '\t' << it->tlo << '\t' << it->thi << '\t' << it->shi << '\n';
    }
    if (!output) throw std::runtime_error("failed while writing the table");
}

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("supply the interval TSV path, or --generate for stdout");
        if (std::string(argv[1]) == "--generate") {
#ifdef _WIN32
            if (_setmode(_fileno(stdout), _O_BINARY) == -1) throw std::runtime_error("binary stdout failed");
#endif
            generate(std::cout);
        } else {
            replay(argv[1]);
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
    return 0;
}
