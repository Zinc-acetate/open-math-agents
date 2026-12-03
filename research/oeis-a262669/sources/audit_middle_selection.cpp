#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U32 = std::uint32_t;
using U64 = std::uint64_t;

constexpr U32 ceiling_order = 128'000'000;
constexpr std::array<U32, 6> ends{4'000'000, 8'000'000, 16'000'000, 32'000'000,
                                  64'000'000, ceiling_order};
constexpr std::array<U32, 6> thresholds{494, 406, 333, 276, 224, 180};

U64 little_integer(const unsigned char* bytes, int size) {
    U64 value = 0;
    for (int j = size - 1; j >= 0; --j) value = (value << 8) | bytes[j];
    return value;
}

void match_record(std::ifstream& file, U32 order, U32 phi, U64 previous) {
    std::array<unsigned char, 16> bytes{};
    if (!file.read(reinterpret_cast<char*>(bytes.data()), bytes.size()) ||
        little_integer(bytes.data(), 4) != order || little_integer(bytes.data() + 4, 4) != phi ||
        little_integer(bytes.data() + 8, 8) != previous) {
        throw std::runtime_error("mismatched selection at n=" + std::to_string(order));
    }
}

std::vector<U32> odd_totients(U32 n) {
    // Euler's linear sieve, restricted to odd numbers; each odd composite is
    // produced exactly once by multiplying its cofactor by its least prime.
    std::vector<U32> phi((n + 1) / 2);
    std::vector<U32> primes;
    primes.reserve(n / 16);
    phi[0] = 1;
    for (U32 i = 3; i <= n; i += 2) {
        if (phi[i / 2] == 0) {
            phi[i / 2] = i - 1;
            primes.push_back(i);
        }
        const U32 largest_prime = n / i;
        for (U32 p : primes) {
            if (p > largest_prime) break;
            if (i % p == 0) {
                phi[i * p / 2] = phi[i / 2] * p;
                break;
            }
            phi[i * p / 2] = phi[i / 2] * (p - 1);
        }
    }
    return phi;
}

void check_selection(const std::filesystem::path& folder) {
    std::array<std::ifstream, 6> files;
    for (std::size_t b = 0; b < ends.size(); ++b) {
        files[b].open(folder / ("middle-band-" + std::to_string(b) + ".bin"), std::ios::binary);
        if (!files[b]) throw std::runtime_error("cannot open an input band");
    }
    const std::vector<U32> odd = odd_totients(ceiling_order);
    std::array<U32, 6> selected{};
    std::array<U64, 6> orders_sum{};
    U64 prefix = 0, divisor_check = 0;
    std::size_t band = 0;
    for (U32 n = 1; n <= ceiling_order; ++n) {
        if (band < ends.size() && n == ends[band]) ++band;
        unsigned power2 = std::countr_zero(n);
        U32 odd_part = n >> power2;
        U32 h = odd[odd_part / 2];
        if (power2 > 0) h <<= power2 - 1;
        if (n > 2'000'000 && band < ends.size() && U64(1000)*h < U64(thresholds[band])*n) {
            U64 qsq = U64(n)*n;
            U64 hi = U64(445)*n/1000;
            if (4*prefix <= qsq || hi*hi >= prefix || 1000*(prefix+h) >= U64(310)*n*(n-1)
                || 2000*(prefix+h-1) <= U64(607)*qsq) {
                throw std::runtime_error("strip or boundary term failed at n=" + std::to_string(n));
            }
            match_record(files[band], n, h, prefix);
            ++selected[band];
            orders_sum[band] += n;
        }
        prefix += h;
        divisor_check += U64(h) * (ceiling_order / n);
        if (n == 2'000'000 || (band != 0 && n == ends[band - 1])) {
            std::cout << "totient\t" << n << '\t' << h << '\t' << prefix << '\n';
        }
    }
    for (std::size_t b = 0; b < ends.size(); ++b) {
        if (files[b].peek() != std::char_traits<char>::eof() || files[b].bad())
            throw std::runtime_error("extra or unreadable data in band " + std::to_string(b));
        std::cout << "band\t" << b << '\t' << selected[b] << '\t' << orders_sum[b] << '\n';
    }
    if (divisor_check != U64(ceiling_order) * (ceiling_order + 1) / 2)
        throw std::runtime_error("totient divisor-sum identity failed");
    std::cout << "divisor_identity\t" << divisor_check << '\n';
}

U32 euclid(U32 a, U32 b) {
    while (b != 0) {
        U32 r = a % b;
        a = b;
        b = r;
    }
    return a;
}

void check_points() {
    U32 n, h;
    U64 t;
    while (std::cin >> n >> h >> t) {
        if (n <= 2'000'000 || n >= ceiling_order || h == 0 || h >= n || t == 0)
            throw std::runtime_error("sample parameters out of range");
        const U32 lo = (U64(31)*n + 99) / 100;
        const U32 hi = U64(445)*n / 1000;
        U32 count = 0;
        for (U32 u = lo; u <= hi; ++u) {
            const U32 first = (t + u - 1) / u;
            const U32 last = (t + h - 1) / u;
            for (U32 v = first; v <= last; ++v) {
                if (!(u < v && v < n && U64(u)*v >= t && U64(u)*v < t+h))
                    throw std::runtime_error("sample count left the Farey strip");
                count += euclid(u, v) == 1;
            }
        }
        std::cout << n << '\t' << count << '\n';
    }
    if (!std::cin.eof()) throw std::runtime_error("invalid sample input");
}

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("supply the input folder or --points");
        if (std::string(argv[1]) == "--points") check_points();
        else check_selection(argv[1]);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
    return 0;
}
