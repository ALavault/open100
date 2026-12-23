#include <gmpxx.h>

#include <array>
#include <charconv>
#include <cctype>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

constexpr unsigned denominator_bits = 28;

struct Family {
    unsigned a;
    unsigned d;
    unsigned threshold;
};

constexpr std::array families{
    Family{5, 1, 268},
    Family{4, 4, 964},
    Family{3, 14, 805},
};

struct Row {
    unsigned a;
    unsigned d;
    unsigned p;
    std::vector<unsigned long> points;
};

template <typename UInt>
bool read_unsigned(std::string_view& line, UInt& value) {
    const auto start = line.find_first_not_of(" \t\r\n\f\v");
    if (start == std::string_view::npos) {
        return false;
    }
    line.remove_prefix(start);
    const auto end = line.data() + line.size();
    const auto parsed = std::from_chars(line.data(), end, value);
    if (parsed.ec != std::errc{} ||
        (parsed.ptr != end && !std::isspace(static_cast<unsigned char>(*parsed.ptr)))) {
        return false;
    }
    line.remove_prefix(parsed.ptr - line.data());
    return true;
}

// Return 0 on success, -1 for an invalid endpoint coefficient, or the
// one-based index of the first point whose sign is incorrect.
int check_signs(const Row& row) {
    const auto& [a, d, p, points] = row;
    std::vector<mpz_class> coefficients(p + 1);
    mpz_class left;
    mpz_class right;
    mpz_class subtract;
    for (unsigned k = 0; k <= p; ++k) {
        mpz_bin_uiui(left.get_mpz_t(), p, k);
        mpz_bin_uiui(right.get_mpz_t(), p + d, k);
        coefficients[k] = left * right;
        if (k > 0) {
            mpz_bin_uiui(left.get_mpz_t(), p - a + 1, k + 1);
            mpz_bin_uiui(right.get_mpz_t(), p + d + a - 1, k - 1);
            subtract = left * right;
            coefficients[k] -= subtract;
        }

        // Horner with argument -z yields 2^(28p) N(-z/2^28).
        mpz_mul_2exp(coefficients[k].get_mpz_t(), coefficients[k].get_mpz_t(),
                     denominator_bits * (p - k));
    }
    if (coefficients.front() <= 0 || coefficients.back() <= 0) {
        return -1;
    }

    mpz_class value;
    for (unsigned i = 0; i < points.size(); ++i) {
        value = coefficients[p];
        for (unsigned k = p; k > 0; --k) {
            mpz_mul_ui(value.get_mpz_t(), value.get_mpz_t(), points[i]);
            mpz_sub(value.get_mpz_t(), coefficients[k - 1].get_mpz_t(), value.get_mpz_t());
        }
        const int expected = (i % 2 == 0) ? -1 : 1;
        if (mpz_sgn(value.get_mpz_t()) != expected) {
            return i + 1;
        }
    }
    return 0;
}

}  // namespace

int main() {
    std::array<std::vector<bool>, families.size()> seen;
    for (std::size_t i = 0; i < families.size(); ++i) {
        seen[i].resize(families[i].threshold);
    }

    std::vector<Row> rows;
    std::string line;
    unsigned line_number = 0;
    while (std::getline(std::cin, line)) {
        ++line_number;
        std::string_view input = line;
        Row row{};
        if (!read_unsigned(input, row.a) || !read_unsigned(input, row.d) ||
            !read_unsigned(input, row.p)) {
            std::cerr << "Invalid row header on line " << line_number << '\n';
            return 1;
        }

        std::size_t family = 0;
        while (family < families.size() &&
               (row.a != families[family].a || row.d != families[family].d)) {
            ++family;
        }
        if (family == families.size() || row.p <= row.a ||
            row.p >= families[family].threshold || seen[family][row.p]) {
            std::cerr << "Unexpected or duplicate row on line " << line_number << '\n';
            return 1;
        }

        row.points.reserve(row.p - 1);
        unsigned long previous = 0;
        for (unsigned i = 1; i < row.p; ++i) {
            unsigned long point;
            if (!read_unsigned(input, point) || point <= previous) {
                std::cerr << "Invalid point " << i << " on line " << line_number << '\n';
                return 1;
            }
            row.points.push_back(point);
            previous = point;
        }
        if (input.find_first_not_of(" \t\r\n\f\v") != std::string_view::npos) {
            std::cerr << "Extra input on line " << line_number << '\n';
            return 1;
        }
        seen[family][row.p] = true;
        rows.push_back(std::move(row));
    }
    if (!std::cin.eof() || std::cin.bad()) {
        std::cerr << "Input read error\n";
        return 1;
    }

    for (std::size_t i = 0; i < families.size(); ++i) {
        const auto [a, d, threshold] = families[i];
        for (unsigned p = a + 1; p < threshold; ++p) {
            if (!seen[i][p]) {
                std::cerr << "Missing row for a=" << a << " d=" << d << " p=" << p << '\n';
                return 1;
            }
        }
    }

    std::vector<int> failures(rows.size());
#pragma omp parallel for schedule(dynamic)
    for (std::size_t i = 0; i < rows.size(); ++i) {
        failures[i] = check_signs(rows[i]);
    }

    for (std::size_t i = 0; i < rows.size(); ++i) {
        if (failures[i] != 0) {
            const auto& row = rows[i];
            std::cerr << "Incorrect sign for a=" << row.a << " d=" << row.d
                      << " p=" << row.p;
            if (failures[i] > 0) {
                std::cerr << " at point " << failures[i];
            } else {
                std::cerr << " in the constant or leading coefficient";
            }
            std::cerr << '\n';
            return 1;
        }
    }

    std::cout << "PASS " << rows.size() << " rows\n";
}
