#include <algorithm>
#include <cctype>
#include <deque>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <optional>
#include <sstream>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#if defined(_WIN32)
#include <io.h>
#else
#include <fcntl.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <unistd.h>
#endif

namespace {

using i64 = long long;

// Search overview:
// We look for affine permutation maps over Z_P:
//   f_i(x) = a_i x + b_i (mod P), g_j(x) = c_j x + d_j (mod P).
// Constraints are expressed as commutation/noncommutation relations between
// (f_i, g_j) pairs, plus optional cycle and Psi constraints. The algorithm
// constructs f_i and g_j sequentially with backtracking.

static constexpr int kBoxWidthMax = 96;
static int g_box_width = kBoxWidthMax;
static constexpr const char *kColorReset = "\033[0m";
static constexpr const char *kColorBold = "\033[1m";
static constexpr const char *kColorCyan = "\033[36m";
static constexpr const char *kColorMagenta = "\033[35m";

static bool env_no_color() {
    const char *value = std::getenv("NO_COLOR");
    return value && *value;
}

static bool is_tty_stdout() {
#if defined(_WIN32)
    return _isatty(_fileno(stdout));
#else
    return isatty(fileno(stdout));
#endif
}

static bool use_color_stdout() {
    if (env_no_color()) return false;
    return is_tty_stdout();
}

static int box_width() {
    return g_box_width;
}

static void update_box_width_from_terminal() {
    if (!is_tty_stdout()) return;
#if !defined(_WIN32)
    struct winsize ws {};
    if (ioctl(fileno(stdout), TIOCGWINSZ, &ws) == 0 && ws.ws_col > 0) {
        int cols = static_cast<int>(ws.ws_col);
        int width = (cols > 2) ? (cols - 2) : cols;
        if (width > 0) {
            g_box_width = std::min(kBoxWidthMax, width);
        }
    }
#endif
}

static void set_color(std::ostream &os, bool use_color, const char *code) {
    if (use_color) os << code;
}

static bool g_inline_progress_enabled = false;
static bool g_progress_inline_active = false;
static size_t g_progress_block_lines = 0;

static void finish_progress_inline() {
    if (!g_progress_inline_active) return;
    std::cout << "\n";
    std::cout.flush();
    g_progress_inline_active = false;
    g_progress_block_lines = 0;
}

static void print_box_header(std::ostream &os, const std::string &title) {
    bool use_color = (&os == &std::cout) ? use_color_stdout() : false;
    int width = box_width();
    std::string line(static_cast<size_t>(width), '-');
    std::string label = " " + title;
    if (static_cast<int>(label.size()) > width) {
        label.resize(static_cast<size_t>(width));
    }
    set_color(os, use_color, kColorCyan);
    os << "+" << line << "+\n";
    set_color(os, use_color, kColorCyan);
    os << "|";
    set_color(os, use_color, kColorBold);
    set_color(os, use_color, kColorMagenta);
    os << label;
    set_color(os, use_color, kColorCyan);
    os << std::string(static_cast<size_t>(width - label.size()), ' ') << "|\n";
    set_color(os, use_color, kColorCyan);
    os << "+" << line << "+\n";
    set_color(os, use_color, kColorReset);
}

static std::vector<std::string> wrap_text_line(const std::string &line, size_t width) {
    std::vector<std::string> out;
    std::string rest = line;
    while (rest.size() > width) {
        size_t cut = rest.rfind(' ', width);
        if (cut == std::string::npos || cut == 0) {
            cut = width;
        }
        out.push_back(rest.substr(0, cut));
        size_t next = cut;
        while (next < rest.size() && rest[next] == ' ') ++next;
        rest = rest.substr(next);
    }
    if (!rest.empty()) {
        out.push_back(rest);
    }
    return out;
}

static void append_multiline(std::vector<std::string> &lines, const std::string &text) {
    size_t start = 0;
    while (start < text.size()) {
        size_t nl = text.find('\n', start);
        if (nl == std::string::npos) {
            lines.push_back(text.substr(start));
            break;
        }
        lines.push_back(text.substr(start, nl - start));
        start = nl + 1;
    }
}

static size_t print_boxed_block(
    std::ostream &os,
    const std::string &title,
    const std::vector<std::string> &lines
) {
    bool use_color = (&os == &std::cout) ? use_color_stdout() : false;
    int width = box_width();
    std::string border(static_cast<size_t>(width), '-');
    std::string label = " " + title;
    if (label.size() > static_cast<size_t>(width)) {
        label.resize(static_cast<size_t>(width));
    }
    size_t printed = 0;
    set_color(os, use_color, kColorCyan);
    os << "+" << border << "+\n";
    ++printed;
    set_color(os, use_color, kColorCyan);
    os << "|";
    set_color(os, use_color, kColorBold);
    set_color(os, use_color, kColorMagenta);
    os << label;
    set_color(os, use_color, kColorCyan);
    os << std::string(static_cast<size_t>(width) - label.size(), ' ') << "|\n";
    ++printed;
    set_color(os, use_color, kColorCyan);
    os << "+" << border << "+\n";
    ++printed;
    set_color(os, use_color, kColorReset);

    for (const auto &raw : lines) {
        auto wrapped = wrap_text_line(raw, static_cast<size_t>(width));
        for (const auto &line : wrapped) {
            os << "|" << line;
            if (line.size() < static_cast<size_t>(width)) {
                os << std::string(static_cast<size_t>(width) - line.size(), ' ');
            }
            os << "|\n";
            ++printed;
        }
    }

    set_color(os, use_color, kColorCyan);
    os << "+" << border << "+\n";
    set_color(os, use_color, kColorReset);
    ++printed;
    return printed;
}

static void print_progress_block(const std::vector<std::string> &lines) {
    if (!g_inline_progress_enabled) {
        print_boxed_block(std::cout, "PROGRESS", lines);
        std::cout.flush();
        return;
    }
    if (g_progress_inline_active && g_progress_block_lines > 0) {
        std::cout << "\033[" << g_progress_block_lines << "A\r";
    }
    size_t printed = print_boxed_block(std::cout, "PROGRESS", lines);
    std::cout.flush();
    g_progress_inline_active = true;
    g_progress_block_lines = printed;
}

static void print_stdout_header(const std::string &title) {
    bool use_color = use_color_stdout();
    finish_progress_inline();
    set_color(std::cout, use_color, kColorBold);
    set_color(std::cout, use_color, kColorMagenta);
    std::cout << "Run:";
    set_color(std::cout, use_color, kColorReset);
    std::cout << " ";
    set_color(std::cout, use_color, kColorBold);
    set_color(std::cout, use_color, kColorCyan);
    std::cout << title;
    set_color(std::cout, use_color, kColorReset);
    std::cout << "\n";
}

static void print_stdout_section(const std::string &title) {
    std::cout << "\n";
    finish_progress_inline();
    print_box_header(std::cout, title);
}

static void print_kv_compact(
    std::ostream &os,
    const std::vector<std::pair<std::string, std::string>> &items,
    size_t max_width
) {
    std::string line;
    for (const auto &kv : items) {
        std::string token = kv.first + "=" + kv.second;
        if (line.empty()) {
            line = token;
            continue;
        }
        if (line.size() + 2 + token.size() <= max_width) {
            line += "  " + token;
        } else {
            os << line << "\n";
            line = token;
        }
    }
    if (!line.empty()) {
        os << line << "\n";
    }
}

static std::string trim_trailing_zeros(std::string s) {
    auto dot = s.find('.');
    if (dot == std::string::npos) return s;
    while (!s.empty() && s.back() == '0') s.pop_back();
    if (!s.empty() && s.back() == '.') s.pop_back();
    return s;
}

static std::string format_double_compact(double value) {
    double rounded = std::round(value);
    if (std::fabs(value - rounded) < 1e-9) {
        std::ostringstream oss;
        oss << static_cast<long long>(rounded);
        return oss.str();
    }
    std::ostringstream oss;
    oss << std::fixed << std::setprecision(3) << value;
    return trim_trailing_zeros(oss.str());
}

static std::string format_phat(double value) {
    if (value < 0.0) value = 0.0;
    std::ostringstream oss;
    if (value > 0.0 && value < 1e-3) {
        oss << std::scientific << std::setprecision(3) << value;
    } else {
        oss << std::fixed << std::setprecision(3) << value;
    }
    return oss.str();
}

static std::string format_double_list(const std::vector<double> &vals) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < vals.size(); ++i) {
        if (i) oss << " ";
        oss << format_double_compact(vals[i]);
    }
    oss << "]";
    return oss.str();
}

static std::string pad_left(const std::string &s, int width) {
    if (width <= static_cast<int>(s.size())) return s;
    return std::string(static_cast<size_t>(width - s.size()), ' ') + s;
}

static std::string pad_right(const std::string &s, int width) {
    if (width <= static_cast<int>(s.size())) return s;
    return s + std::string(static_cast<size_t>(width - s.size()), ' ');
}

static std::string format_percent(double value, int width) {
    if (value < 0.0) value = 0.0;
    if (value > 100.0) value = 100.0;
    std::ostringstream oss;
    oss << std::fixed << std::setprecision(1) << value << "%";
    return pad_left(oss.str(), width);
}

static void print_wrapped_lines(std::ostream &os, const std::vector<std::string> &lines) {
    for (const auto &line : lines) {
        auto wrapped = wrap_text_line(line, static_cast<size_t>(box_width()));
        for (const auto &chunk : wrapped) {
            os << chunk << "\n";
        }
    }
}

static std::string format_int_set(const std::vector<int> &values) {
    std::ostringstream oss;
    oss << "{";
    for (size_t i = 0; i < values.size(); ++i) {
        if (i) oss << ",";
        oss << values[i];
    }
    oss << "}";
    return oss.str();
}

static std::string format_pair_set(const std::vector<std::pair<int, int>> &pairs) {
    std::ostringstream oss;
    oss << "{";
    for (size_t i = 0; i < pairs.size(); ++i) {
        if (i) oss << " ";
        oss << "(" << pairs[i].first << "," << pairs[i].second << ")";
    }
    oss << "}";
    return oss.str();
}

static std::string format_duration(double seconds) {
    if (seconds < 0.0) seconds = 0.0;
    long long total = static_cast<long long>(seconds + 0.5);
    long long h = total / 3600;
    long long m = (total % 3600) / 60;
    long long s = total % 60;
    std::ostringstream oss;
    if (h > 0) {
        oss << h << ":" << std::setw(2) << std::setfill('0') << m
            << ":" << std::setw(2) << std::setfill('0') << s;
    } else {
        oss << m << ":" << std::setw(2) << std::setfill('0') << s;
    }
    return oss.str();
}

static std::string format_duration_fixed(double seconds) {
    if (seconds < 0.0) seconds = 0.0;
    long long total = static_cast<long long>(seconds + 0.5);
    long long h = total / 3600;
    long long m = (total % 3600) / 60;
    long long s = total % 60;
    std::ostringstream oss;
    oss << std::setw(2) << std::setfill('0') << h
        << ":" << std::setw(2) << std::setfill('0') << m
        << ":" << std::setw(2) << std::setfill('0') << s;
    return oss.str();
}

static std::string format_rate(double per_sec) {
    if (per_sec < 0.0) per_sec = 0.0;
    std::ostringstream oss;
    if (per_sec >= 1000.0) {
        oss << std::fixed << std::setprecision(1) << (per_sec / 1000.0) << "k/s";
    } else if (per_sec >= 10.0) {
        oss << std::fixed << std::setprecision(1) << per_sec << "/s";
    } else {
        oss << std::fixed << std::setprecision(2) << per_sec << "/s";
    }
    return oss.str();
}

static int num_digits_i64(i64 value) {
    i64 v = value;
    if (v < 0) v = -v;
    int digits = 1;
    while (v >= 10) {
        v /= 10;
        digits++;
    }
    return digits;
}

static int num_digits_product_i64(i64 a, i64 b) {
    if (a <= 0 || b <= 0) return 1;
    __int128 prod = static_cast<__int128>(a) * static_cast<__int128>(b);
    int digits = 1;
    while (prod >= 10) {
        prod /= 10;
        digits++;
    }
    return digits;
}

struct State;
struct ProgressReporter;
struct StageStatsState;
struct ConstraintStats;

static std::vector<std::string> build_progress_lines(
    ProgressReporter &pr,
    const std::chrono::steady_clock::time_point &now
);
static void append_stage_stats_lines(std::vector<std::string> &lines, ProgressReporter &pr, char stage);
static void constraint_check(ConstraintStats *stats, const char *key);
static void constraint_fail(ConstraintStats *stats, const char *key);

struct ProgressReporter {
    bool enabled = true;
    bool inline_enabled = false;
    int report_every = 200;
    int try_report_every = 200;
    int backtrack_limit = 0;
    i64 P = 0;
    long long attempts_total = 0;
    long long attempts_done = 0;
    long long failures = 0;
    bool attempt_failed = false;
    int stage_k = 0;
    char stage = 'f';
    int local_try = 0;
    int local_try_limit = 0;
    double phat = 0.0;
    int backtracks = 0;
    int l2 = 0;
    int cell_digits = 0;
    int cell_width = 0;
    int attempt_width = 0;
    int attempt_total_width = 0;
    int fail_width = 0;
    int percent_width = 0;
    int elapsed_width = 0;
    int rate_width = 0;
    int stage_k_width = 0;
    int try_width = 0;
    int try_limit_width = 0;
    int backtrack_width = 0;
    int phat_width = 0;
    int max_stage_rank = -1;
    char max_stage = 'f';
    int max_stage_k = 0;
    int reject_count_width = 1;
    int stats_idx_width = 1;
    int stats_s_width = 1;
    int stats_f_width = 1;
    int stats_p_width = 1;
    const StageStatsState *stage_stats = nullptr;
    std::string last_event;
    std::string reject_line;
    std::vector<std::string> f_cells;
    std::vector<std::string> g_cells;
    std::string max_f_cell;
    std::string max_g_cell;
    std::chrono::steady_clock::time_point start;
    std::chrono::steady_clock::time_point last_report;
    long long last_report_attempt = -1;

    void start_run(long long total, long long max_local_try) {
        attempts_total = total;
        attempts_done = 0;
        failures = 0;
        attempt_failed = false;
        stage_k = 0;
        stage = 'f';
        local_try = 0;
        local_try_limit = 0;
        phat = 0.0;
        backtracks = 0;
        l2 = 0;
        cell_digits = 0;
        cell_width = 0;
        attempt_width = num_digits_i64(attempts_total);
        attempt_total_width = attempt_width;
        fail_width = attempt_width;
        percent_width = 5;
        elapsed_width = 8;
        rate_width = 8;
        stage_k_width = 1;
        try_width = 1;
        try_limit_width = 1;
        backtrack_width = num_digits_i64(backtrack_limit);
        phat_width = 9;
        max_stage_rank = -1;
        max_stage = 'f';
        max_stage_k = 0;
        int local_try_width = num_digits_i64(max_local_try > 0 ? max_local_try : 1);
        reject_count_width = local_try_width;
        stats_idx_width = 1;
        stats_s_width = num_digits_product_i64(attempts_total > 0 ? attempts_total : 1,
                                               max_local_try > 0 ? max_local_try : 1);
        stats_f_width = stats_s_width;
        stats_p_width = static_cast<int>(std::max(format_phat(1.0).size(), format_phat(1e-300).size()));
        last_event.clear();
        reject_line.clear();
        f_cells.clear();
        g_cells.clear();
        max_f_cell.clear();
        max_g_cell.clear();
        start = std::chrono::steady_clock::now();
        last_report = start;
        last_report_attempt = -1;
    }

    double elapsed_seconds() const {
        auto now = std::chrono::steady_clock::now();
        return std::chrono::duration<double>(now - start).count();
    }

    void on_attempt_start(long long att) {
        attempts_done = att;
        attempt_failed = false;
        last_event = "attempt " + std::to_string(att);
        maybe_report(false);
    }

    void on_stage_start(char st, int k, int limit, double p, int backtrack_count) {
        stage = st;
        stage_k = k;
        local_try = 0;
        local_try_limit = limit;
        phat = p;
        backtracks = backtrack_count;
        try_limit_width = std::max(try_limit_width, num_digits_i64(local_try_limit));
        try_width = std::max(try_width, try_limit_width);
        phat_width = std::max(phat_width, static_cast<int>(format_phat(phat).size()));
        last_event = std::string("select ") + st + "_" + std::to_string(k);
        reject_line.clear();
        maybe_report(inline_enabled);
    }

    void on_try(int t) {
        local_try = t;
        if (try_report_every > 0 && (t % try_report_every == 0)) {
            maybe_report(false);
        }
    }

    void on_backtrack(int backtrack_count, const std::string &target) {
        backtracks = backtrack_count;
        last_event = "backtrack -> " + target;
        maybe_report(inline_enabled);
    }

    void on_attempt_failed(const std::string &reason) {
        if (attempt_failed) {
            return;
        }
        failures++;
        attempt_failed = true;
        last_event = "attempt failed: " + reason;
        maybe_report(false);
    }

    void on_solution_found() {
        last_event = "solution found";
        maybe_report(true);
    }

    void update_assignments(const State &st);
    void on_stage_success(char st, int k);

    void maybe_report(bool force) {
        if (!enabled) return;
        auto now = std::chrono::steady_clock::now();
        bool due = force;
        if (!due) {
            if (inline_enabled) {
                double since = std::chrono::duration<double>(now - last_report).count();
                if (since >= 2.0) {
                    due = true;
                }
            } else if (report_every > 0 && attempts_done > 0 &&
                       (attempts_done % report_every == 0) &&
                       attempts_done != last_report_attempt) {
                due = true;
            }
        }
        if (!due) return;
        last_report = now;
        last_report_attempt = attempts_done;
        print_progress_block(build_progress_lines(*this, now));
    }
};

static std::vector<std::string> build_progress_lines(
    ProgressReporter &pr,
    const std::chrono::steady_clock::time_point &now
) {
    double elapsed = std::chrono::duration<double>(now - pr.start).count();
    double rate = (pr.attempts_done > 0 && elapsed > 0.0)
        ? static_cast<double>(pr.attempts_done) / elapsed
        : 0.0;

    std::vector<std::string> lines;
    std::ostringstream line1;
    if (pr.P > 0) {
        line1 << "P=" << pr.P << " ";
    }
    if (pr.attempts_total > 0) {
        double pct = 100.0 * static_cast<double>(pr.attempts_done) /
                     static_cast<double>(pr.attempts_total);
        std::string done = std::to_string(pr.attempts_done);
        std::string total = std::to_string(pr.attempts_total);
        pr.attempt_width = std::max(pr.attempt_width, static_cast<int>(done.size()));
        pr.attempt_total_width = std::max(pr.attempt_total_width, static_cast<int>(total.size()));
        pr.fail_width = std::max(pr.fail_width, pr.attempt_width);
        std::ostringstream pct_oss;
        pct_oss << std::fixed << std::setprecision(1) << pct;
        std::string pct_str = pct_oss.str();
        pr.percent_width = std::max(pr.percent_width, static_cast<int>(pct_str.size()));
        line1 << "attempt=" << pad_left(done, pr.attempt_width)
              << "/" << pad_left(total, pr.attempt_total_width)
              << " (" << pad_left(pct_str, pr.percent_width) << "%)";
    } else {
        std::string done = std::to_string(pr.attempts_done);
        pr.attempt_width = std::max(pr.attempt_width, static_cast<int>(done.size()));
        line1 << "attempt=" << pad_left(done, pr.attempt_width);
    }
    std::string fail = std::to_string(pr.failures);
    pr.fail_width = std::max(pr.fail_width, static_cast<int>(fail.size()));
    std::string elapsed_str = format_duration_fixed(elapsed);
    pr.elapsed_width = std::max(pr.elapsed_width, static_cast<int>(elapsed_str.size()));
    std::string rate_str = format_rate(rate);
    pr.rate_width = std::max(pr.rate_width, static_cast<int>(rate_str.size()));
    line1 << " fail=" << pad_left(fail, pr.fail_width)
          << " elapsed=" << pad_left(elapsed_str, pr.elapsed_width)
          << " rate=" << pad_left(rate_str, pr.rate_width);
    lines.push_back(line1.str());

    std::ostringstream line2;
    pr.stage_k_width = std::max(pr.stage_k_width, num_digits_i64(pr.stage_k));
    line2 << "stage=" << pr.stage << "_" << pad_left(std::to_string(pr.stage_k), pr.stage_k_width);
    line2 << " max=";
    if (pr.max_stage_rank >= 0) {
        line2 << pr.max_stage << "_" << pad_left(std::to_string(pr.max_stage_k), pr.stage_k_width);
    } else {
        line2 << "-";
    }
    if (pr.local_try_limit > 0) {
        std::string local_try = std::to_string(pr.local_try);
        std::string local_lim = std::to_string(pr.local_try_limit);
        pr.try_width = std::max(pr.try_width, static_cast<int>(local_try.size()));
        pr.try_limit_width = std::max(pr.try_limit_width, static_cast<int>(local_lim.size()));
        line2 << " try=" << pad_left(local_try, pr.try_width)
              << "/" << pad_left(local_lim, pr.try_limit_width);
    } else {
        line2 << " try=-";
    }
    std::string phat_str = format_phat(pr.phat);
    pr.phat_width = std::max(pr.phat_width, static_cast<int>(phat_str.size()));
    line2 << " phat~" << pad_left(phat_str, pr.phat_width);
    if (pr.backtrack_limit > 0) {
        std::string bt = std::to_string(pr.backtracks);
        std::string bt_lim = std::to_string(pr.backtrack_limit);
        pr.backtrack_width = std::max(pr.backtrack_width, static_cast<int>(bt_lim.size()));
        line2 << " backtracks=" << pad_left(bt, pr.backtrack_width)
              << "/" << pad_left(bt_lim, pr.backtrack_width);
    } else {
        std::string bt = std::to_string(pr.backtracks);
        pr.backtrack_width = std::max(pr.backtrack_width, static_cast<int>(bt.size()));
        line2 << " backtracks=" << pad_left(bt, pr.backtrack_width);
    }
    lines.push_back(line2.str());

    if (pr.max_stage_rank >= 0) {
        std::ostringstream maxline;
        maxline << "max_reached=" << pr.max_stage << "_" << pad_left(std::to_string(pr.max_stage_k), pr.stage_k_width);
        if (!pr.max_f_cell.empty() || !pr.max_g_cell.empty()) {
            std::string fcell = pr.max_f_cell.empty() ? "--" : pr.max_f_cell;
            std::string gcell = pr.max_g_cell.empty() ? "--" : pr.max_g_cell;
            maxline << " f_" << pr.max_stage_k << "=" << fcell
                    << " g_" << pr.max_stage_k << "=" << gcell;
        }
        lines.push_back(maxline.str());
    }

    if (pr.l2 > 0 && !pr.f_cells.empty()) {
        std::ostringstream fline;
        fline << "f=[";
        for (int i = 0; i < pr.l2; ++i) {
            if (i) fline << " ";
            std::string cell = (i < static_cast<int>(pr.f_cells.size())) ? pr.f_cells[static_cast<size_t>(i)] : "--";
            if (pr.cell_width > 0 && cell.size() < static_cast<size_t>(pr.cell_width)) {
                cell = std::string(static_cast<size_t>(pr.cell_width - cell.size()), ' ') + cell;
            }
            fline << "(" << cell << ")";
        }
        fline << "]";
        lines.push_back(fline.str());
    }
    if (pr.l2 > 0 && !pr.g_cells.empty()) {
        std::ostringstream gline;
        gline << "g=[";
        for (int i = 0; i < pr.l2; ++i) {
            if (i) gline << " ";
            std::string cell = (i < static_cast<int>(pr.g_cells.size())) ? pr.g_cells[static_cast<size_t>(i)] : "--";
            if (pr.cell_width > 0 && cell.size() < static_cast<size_t>(pr.cell_width)) {
                cell = std::string(static_cast<size_t>(pr.cell_width - cell.size()), ' ') + cell;
            }
            gline << "(" << cell << ")";
        }
        gline << "]";
        lines.push_back(gline.str());
    }
    if (pr.stage_stats && pr.l2 > 0) {
        append_stage_stats_lines(lines, pr, 'f');
        append_stage_stats_lines(lines, pr, 'g');
    }
    if (!pr.reject_line.empty()) {
        append_multiline(lines, pr.reject_line);
    }
    if (!pr.last_event.empty()) {
        lines.push_back("event=" + pr.last_event);
    }
    return lines;
}

struct APM {
    i64 A = 0;
    i64 B = 0;
};

static i64 mod_norm(i64 x, i64 m) {
    i64 r = x % m;
    if (r < 0) r += m;
    return r;
}

static i64 egcd(i64 a, i64 b, i64 &x, i64 &y) {
    if (b == 0) {
        x = 1;
        y = 0;
        return a;
    }
    i64 x1 = 0, y1 = 0;
    i64 g = egcd(b, a % b, x1, y1);
    x = y1;
    y = x1 - (a / b) * y1;
    return g;
}

static std::optional<i64> modinv(i64 a, i64 m) {
    a = mod_norm(a, m);
    if (m == 1) return 0;
    i64 x = 0, y = 0;
    i64 g = egcd(a, m, x, y);
    if (g != 1) return std::nullopt;
    return mod_norm(x, m);
}

static i64 mul_mod(i64 a, i64 b, i64 m) {
    __int128 prod = static_cast<__int128>(a) * static_cast<__int128>(b);
    prod %= static_cast<__int128>(m);
    if (prod < 0) prod += m;
    return static_cast<i64>(prod);
}

static APM compose_affine(const APM &f, const APM &g, i64 P) {
    APM out;
    out.A = mul_mod(f.A, g.A, P);
    out.B = mod_norm(mul_mod(f.A, g.B, P) + f.B, P);
    return out;
}

static std::optional<APM> inv_affine(const APM &f, i64 P) {
    auto inv = modinv(f.A, P);
    if (!inv) return std::nullopt;
    i64 ia = *inv;
    APM out;
    out.A = ia;
    out.B = mod_norm(-mul_mod(ia, f.B, P), P);
    return out;
}

static bool has_fixed_point_affine(const APM &h, i64 P) {
    i64 C = mod_norm(h.A - 1, P);
    i64 D = mod_norm(-h.B, P);
    if (C == 0) {
        return D == 0;
    }
    i64 g = std::gcd(C, P);
    return (D % g) == 0;
}

static bool is_identity_affine(const APM &h, i64 P) {
    return mod_norm(h.A, P) == 1 && mod_norm(h.B, P) == 0;
}

static std::optional<i64> choose_random_unit(i64 m, std::mt19937_64 &rng, int max_tries = 5000) {
    if (m <= 1) return std::nullopt;
    std::uniform_int_distribution<i64> dist(1, m - 1);
    for (int t = 0; t < max_tries; ++t) {
        i64 x = dist(rng);
        if (std::gcd(x, m) == 1) return x;
    }
    return std::nullopt;
}

static std::optional<std::pair<i64, i64>> solve_linear_congruence_1d(i64 A, i64 B, i64 m) {
    A = mod_norm(A, m);
    B = mod_norm(B, m);
    i64 g = std::gcd(A, m);
    if (B % g != 0) return std::nullopt;
    i64 A1 = A / g;
    i64 B1 = B / g;
    i64 m1 = m / g;
    if (m1 == 1) {
        return std::make_pair(0, 1);
    }
    auto inv = modinv(A1, m1);
    if (!inv) return std::nullopt;
    i64 x0 = mod_norm(mul_mod(*inv, B1, m1), m1);
    return std::make_pair(x0, m1);
}

static std::optional<std::pair<i64, i64>> merge_congruences(i64 x0_1, i64 step1, i64 x0_2, i64 step2) {
    i64 rhs = x0_2 - x0_1;
    i64 g = std::gcd(step1, step2);
    if (rhs % g != 0) return std::nullopt;
    i64 step1_g = step1 / g;
    i64 step2_g = step2 / g;
    i64 rhs_g = rhs / g;
    i64 t0 = 0;
    if (step2_g != 1) {
        auto inv = modinv(mod_norm(step1_g, step2_g), step2_g);
        if (!inv) return std::nullopt;
        t0 = mod_norm(mul_mod(*inv, rhs_g, step2_g), step2_g);
    }
    i64 x0 = x0_1 + step1 * t0;
    i64 lcm = step1 * step2_g;
    x0 = mod_norm(x0, lcm);
    return std::make_pair(x0, lcm);
}

static i64 pick_random_from_congruence(i64 x0, i64 step, i64 m, std::mt19937_64 &rng) {
    if (step <= 0) {
        throw std::runtime_error("step must be positive");
    }
    if (m % step != 0) {
        std::uniform_int_distribution<i64> dist(-10, 10);
        i64 t = dist(rng);
        return mod_norm(x0 + step * t, m);
    }
    i64 n = m / step;
    std::uniform_int_distribution<i64> dist(0, n - 1);
    i64 t = dist(rng);
    return mod_norm(x0 + step * t, m);
}

// Commutation requirement table: true means (f_i, g_j) must commute.
// Noncomm pairs are set to false.
static std::vector<std::vector<bool>> build_commute_pattern(int L2, const std::vector<std::pair<int, int>> &noncomm_pairs) {
    std::vector<std::vector<bool>> req(L2, std::vector<bool>(L2, true));
    for (auto [i, j] : noncomm_pairs) {
        if (0 <= i && i < L2 && 0 <= j && j < L2) {
            req[i][j] = false;
        }
    }
    return req;
}

// Delta is the set of active differences r=(k-i) mod L2 for i,k in [0,J-1].
static std::vector<int> compute_delta(int J, int L2) {
    std::vector<bool> flags(static_cast<size_t>(L2), false);
    for (int i = 0; i < J; ++i) {
        for (int k = 0; k < J; ++k) {
            int r = static_cast<int>(mod_norm(k - i, L2));
            flags[static_cast<size_t>(r)] = true;
        }
    }
    std::vector<int> delta;
    for (int r = 0; r < L2; ++r) {
        if (flags[static_cast<size_t>(r)]) {
            delta.push_back(r);
        }
    }
    return delta;
}

// Gamma is the set of pairs (i,j) with (i+j) mod L2 in Delta.
static std::vector<std::pair<int, int>> compute_gamma(const std::vector<int> &delta, int L2) {
    std::vector<bool> in_delta(static_cast<size_t>(L2), false);
    for (int r : delta) {
        if (0 <= r && r < L2) {
            in_delta[static_cast<size_t>(r)] = true;
        }
    }
    std::vector<std::pair<int, int>> gamma;
    for (int i = 0; i < L2; ++i) {
        for (int j = 0; j < L2; ++j) {
            int r = static_cast<int>(mod_norm(i + j, L2));
            if (in_delta[static_cast<size_t>(r)]) {
                gamma.emplace_back(i, j);
            }
        }
    }
    return gamma;
}

static void print_matrix_header(int L2, int row_width, int cell_width) {
    std::cout << std::string(static_cast<size_t>(row_width + 2), ' ');
    for (int j = 0; j < L2; ++j) {
        std::string label = "g" + std::to_string(j);
        std::cout << pad_left(label, cell_width);
        if (j + 1 < L2) std::cout << " ";
    }
    std::cout << "\n";
}

static void print_matrix_separator(int L2, int row_width, int cell_width) {
    int col_width = (cell_width + 1) * L2 - 1;
    if (col_width < 0) col_width = 0;
    std::cout << std::string(static_cast<size_t>(row_width + 1), '-')
              << "+"
              << std::string(static_cast<size_t>(col_width), '-')
              << "\n";
}

static void print_commutation_table(const std::vector<std::vector<bool>> &commute_req) {
    int L2 = static_cast<int>(commute_req.size());
    int digits = num_digits_i64(L2 > 0 ? L2 - 1 : 0);
    int row_width = digits + 3;
    int cell_width = std::max(2, digits + 1);
    std::cout << "commute_table (C=commute, N=noncomm)\n";
    print_matrix_header(L2, row_width, cell_width);
    print_matrix_separator(L2, row_width, cell_width);
    for (int i = 0; i < L2; ++i) {
        std::string label = "f" + std::to_string(i);
        std::cout << pad_left(label, row_width) << " |";
        for (int j = 0; j < L2; ++j) {
            char mark = commute_req[i][j] ? 'C' : 'N';
            std::cout << pad_left(std::string(1, mark), cell_width);
            if (j + 1 < L2) std::cout << " ";
        }
        std::cout << "\n";
    }
}

static void print_gamma_table(const std::vector<int> &delta, int L2) {
    std::vector<bool> in_delta(static_cast<size_t>(L2), false);
    for (int r : delta) {
        if (0 <= r && r < L2) {
            in_delta[static_cast<size_t>(r)] = true;
        }
    }
    int digits = num_digits_i64(L2 > 0 ? L2 - 1 : 0);
    int row_width = digits + 3;
    int cell_width = std::max(2, digits + 1);
    std::cout << "gamma_table (1 in Gamma)\n";
    print_matrix_header(L2, row_width, cell_width);
    print_matrix_separator(L2, row_width, cell_width);
    for (int i = 0; i < L2; ++i) {
        std::string label = "f" + std::to_string(i);
        std::cout << pad_left(label, row_width) << " |";
        for (int j = 0; j < L2; ++j) {
            int r = static_cast<int>(mod_norm(i + j, L2));
            char mark = in_delta[static_cast<size_t>(r)] ? '1' : '0';
            std::cout << pad_left(std::string(1, mark), cell_width);
            if (j + 1 < L2) std::cout << " ";
        }
        std::cout << "\n";
    }
}

static std::string format_reject_summary(
    const std::unordered_map<std::string, int> &fail_stats,
    const std::unordered_map<std::string, int> &cycle_stats,
    int *width,
    size_t break_after,
    const std::string &indent
) {
    struct Item {
        const char *key;
        const char *label;
        bool from_cycle;
    };
    const Item items[] = {
        {"no_unit", "unit", false},
        {"congruence_no_solution", "nosol", false},
        {"congruence_merge_incompatible", "merge", false},
        {"stage_timeout", "timeout", false},
        {"noncomm_violation", "noncomm", false},
        {"HX", "HXcyc", true},
        {"HZ", "HZcyc", true}
    };
    auto get_count = [&](const char *key, bool from_cycle) -> long long {
        const auto &src = from_cycle ? cycle_stats : fail_stats;
        auto it = src.find(key);
        if (it == src.end()) return 0;
        return static_cast<long long>(it->second);
    };
    int max_digits = 1;
    std::array<long long, sizeof(items) / sizeof(items[0])> counts{};
    for (size_t idx = 0; idx < sizeof(items) / sizeof(items[0]); ++idx) {
        const auto &item = items[idx];
        long long count = get_count(item.key, item.from_cycle);
        counts[idx] = count;
        int digits = num_digits_i64(count);
        if (digits > max_digits) max_digits = digits;
    }
    int pad_width = max_digits;
    if (width && *width > pad_width) {
        pad_width = *width;
    }
    std::ostringstream oss;
    for (size_t idx = 0; idx < sizeof(items) / sizeof(items[0]); ++idx) {
        const auto &item = items[idx];
        if (idx) {
            if (break_after > 0 && idx == break_after) {
                oss << "\n" << indent;
            } else {
                oss << " ";
            }
        }
        oss << item.label << "=" << pad_left(std::to_string(counts[idx]), pad_width);
    }
    return oss.str();
}

static std::string make_reject_line(
    char stage,
    int k,
    const std::unordered_map<std::string, int> &fail_stats,
    const std::unordered_map<std::string, int> &cycle_stats,
    int *width
) {
    std::string prefix = "rejects ";
    prefix.push_back(stage);
    prefix += "_";
    prefix += std::to_string(k);
    prefix += ": ";
    std::string indent(prefix.size(), ' ');
    return prefix + format_reject_summary(fail_stats, cycle_stats, width, 4, indent);
}

static std::string trim_ascii(const std::string &s) {
    size_t start = 0;
    while (start < s.size() && std::isspace(static_cast<unsigned char>(s[start]))) start++;
    size_t end = s.size();
    while (end > start && std::isspace(static_cast<unsigned char>(s[end - 1]))) end--;
    return s.substr(start, end - start);
}

static bool parse_noncomm_pairs_arg(const std::string &s, std::vector<std::pair<int, int>> &out) {
    std::stringstream ss(s);
    std::string token;
    while (std::getline(ss, token, ';')) {
        token = trim_ascii(token);
        if (token.empty()) continue;
        auto comma = token.find(',');
        if (comma == std::string::npos) return false;
        std::string left = trim_ascii(token.substr(0, comma));
        std::string right = trim_ascii(token.substr(comma + 1));
        if (left.empty() || right.empty()) return false;
        size_t pos1 = 0;
        size_t pos2 = 0;
        int i = 0;
        int j = 0;
        try {
            i = std::stoi(left, &pos1);
            j = std::stoi(right, &pos2);
        } catch (...) {
            return false;
        }
        if (pos1 != left.size() || pos2 != right.size()) return false;
        out.emplace_back(i, j);
    }
    return !out.empty();
}

static bool parse_double_list_arg(const std::string &s, std::vector<double> &out) {
    std::stringstream ss(s);
    std::string token;
    while (std::getline(ss, token, ',')) {
        token = trim_ascii(token);
        if (token.empty()) continue;
        size_t pos = 0;
        double v = 0.0;
        try {
            v = std::stod(token, &pos);
        } catch (...) {
            return false;
        }
        if (pos != token.size()) return false;
        if (!(v > 0.0)) return false;
        out.push_back(v);
    }
    return !out.empty();
}

static bool expand_multiplier_list(const std::vector<double> &src, int L2, std::vector<double> &out) {
    if (L2 <= 0) return false;
    if (src.empty()) {
        out.assign(static_cast<size_t>(L2), 1.0);
        return true;
    }
    if (src.size() == 1) {
        out.assign(static_cast<size_t>(L2), src[0]);
        return true;
    }
    if (src.size() != static_cast<size_t>(L2)) return false;
    out = src;
    return true;
}

static bool validate_noncomm_pairs(const std::vector<std::pair<int, int>> &pairs, int L2) {
    for (const auto &p : pairs) {
        if (p.first < 0 || p.first >= L2 || p.second < 0 || p.second >= L2) {
            return false;
        }
    }
    return true;
}

static std::string noncomm_pairs_tag(const std::vector<std::pair<int, int>> &pairs) {
    if (pairs.empty()) return "ncnone";
    std::ostringstream oss;
    oss << "nc";
    for (size_t i = 0; i < pairs.size(); ++i) {
        if (i) oss << "_";
        oss << pairs[i].first << "-" << pairs[i].second;
    }
    return oss.str();
}

// Commutation residual for affine maps:
// f(g(x)) = g(f(x))  <=>  d*(a-1) == b*(c-1) (mod P).
// This returns 0 when they commute.
static i64 commute_condition_residual(i64 P, i64 ai, i64 bi, i64 cj, i64 dj) {
    i64 left = mul_mod(dj, mod_norm(ai - 1, P), P);
    i64 right = mul_mod(bi, mod_norm(cj - 1, P), P);
    return mod_norm(left - right, P);
}

static std::optional<i64> compute_lmin(i64 P, i64 ai, i64 bi, i64 cj, i64 dj) {
    i64 res = commute_condition_residual(P, ai, bi, cj, dj);
    if (res == 0 || P <= 0) return std::nullopt;
    i64 g = std::gcd(res, P);
    if (g <= 0) return std::nullopt;
    return P / g;
}

struct State {
    i64 P = 0;
    int J = 0;
    int L2 = 0;
    std::vector<i64> a, b, c, d;
    std::vector<bool> f_set, g_set;
};

static std::string format_affine_pair(i64 a, i64 b, i64 mod) {
    std::ostringstream oss;
    oss << mod_norm(a, mod) << "," << mod_norm(b, mod);
    return oss.str();
}

static std::string format_affine_pair_fixed(i64 a, i64 b, i64 mod, int digits) {
    std::ostringstream oss;
    oss << std::setw(digits) << mod_norm(a, mod)
        << "," << std::setw(digits) << mod_norm(b, mod);
    return oss.str();
}

static std::string format_missing_cell(int width) {
    if (width <= 2) return "--";
    return std::string(static_cast<size_t>(width - 2), ' ') + "--";
}

void ProgressReporter::update_assignments(const State &st) {
    P = st.P;
    l2 = st.L2;
    cell_digits = num_digits_i64(st.P > 0 ? st.P - 1 : 0);
    cell_width = cell_digits * 2 + 1;
    stage_k_width = num_digits_i64(l2 > 0 ? l2 - 1 : 0);
    f_cells.assign(static_cast<size_t>(l2), format_missing_cell(cell_width));
    g_cells.assign(static_cast<size_t>(l2), format_missing_cell(cell_width));
    for (int i = 0; i < l2; ++i) {
        if (i < static_cast<int>(st.f_set.size()) && st.f_set[i]) {
            f_cells[static_cast<size_t>(i)] = format_affine_pair_fixed(st.a[i], st.b[i], st.P, cell_digits);
        }
        if (i < static_cast<int>(st.g_set.size()) && st.g_set[i]) {
            g_cells[static_cast<size_t>(i)] = format_affine_pair_fixed(st.c[i], st.d[i], st.P, cell_digits);
        }
    }
}

void ProgressReporter::on_stage_success(char st, int k) {
    int rank = 2 * k + ((st == 'g') ? 1 : 0);
    if (rank < max_stage_rank) {
        return;
    }
    max_stage_rank = rank;
    max_stage = st;
    max_stage_k = k;
    if (k >= 0 && k < static_cast<int>(f_cells.size())) {
        max_f_cell = trim_ascii(f_cells[static_cast<size_t>(k)]);
    } else {
        max_f_cell.clear();
    }
    if (k >= 0 && k < static_cast<int>(g_cells.size())) {
        max_g_cell = trim_ascii(g_cells[static_cast<size_t>(k)]);
    } else {
        max_g_cell.clear();
    }
}

static std::optional<APM> get_block_affine_HX(const State &st, int row, int col) {
    if (row >= st.J) return std::nullopt;
    if (col < st.L2) {
        int idx = (col - row) % st.L2;
        if (idx < 0) idx += st.L2;
        if (!st.f_set[idx]) return std::nullopt;
        return APM{mod_norm(st.a[idx], st.P), mod_norm(st.b[idx], st.P)};
    }
    int t = col - st.L2;
    int idx = (t - row) % st.L2;
    if (idx < 0) idx += st.L2;
    if (!st.g_set[idx]) return std::nullopt;
    return APM{mod_norm(st.c[idx], st.P), mod_norm(st.d[idx], st.P)};
}

static std::optional<APM> get_block_affine_HZ(const State &st, int row, int col) {
    if (row >= st.J) return std::nullopt;
    if (col < st.L2) {
        int k = (col - row) % st.L2;
        if (k < 0) k += st.L2;
        int idx = (-k) % st.L2;
        if (idx < 0) idx += st.L2;
        if (!st.g_set[idx]) return std::nullopt;
        auto invc = modinv(mod_norm(st.c[idx], st.P), st.P);
        if (!invc) return std::nullopt;
        i64 alpha = *invc;
        i64 beta = mod_norm(-mul_mod(*invc, mod_norm(st.d[idx], st.P), st.P), st.P);
        return APM{alpha, beta};
    }
    int t = col - st.L2;
    int k = (t - row) % st.L2;
    if (k < 0) k += st.L2;
    int idx = (-k) % st.L2;
    if (idx < 0) idx += st.L2;
    if (!st.f_set[idx]) return std::nullopt;
    auto inva = modinv(mod_norm(st.a[idx], st.P), st.P);
    if (!inva) return std::nullopt;
    i64 alpha = *inva;
    i64 beta = mod_norm(-mul_mod(*inva, mod_norm(st.b[idx], st.P), st.P), st.P);
    return APM{alpha, beta};
}

struct Token {
    int sym = 0; // 0=f, 1=g
    int idx = 0;
    int exp = 1; // +1 or -1
};

static bool can_swap_fg(const Token &t1, const Token &t2, const std::vector<std::vector<bool>> &commute_req) {
    if (t1.sym == t2.sym) return false;
    int fi = (t1.sym == 0) ? t1.idx : t2.idx;
    int gj = (t1.sym == 1) ? t1.idx : t2.idx;
    return commute_req[fi][gj];
}

struct VecHash {
    size_t operator()(const std::vector<int> &v) const {
        size_t h = 1469598103934665603ULL;
        for (int x : v) {
            h ^= static_cast<size_t>(x + 0x9e3779b9);
            h *= 1099511628211ULL;
        }
        return h;
    }
};

static std::vector<int> encode_word(const std::vector<Token> &tokens, int L2) {
    std::vector<int> out;
    out.reserve(tokens.size());
    for (const auto &t : tokens) {
        int exp_bit = (t.exp == -1) ? 1 : 0;
        int code = t.sym * (2 * L2) + t.idx * 2 + exp_bit;
        out.push_back(code);
    }
    return out;
}

static bool is_unavoidable_identity_word(const std::vector<Token> &tokens, const std::vector<std::vector<bool>> &commute_req, int L2) {
    std::deque<std::vector<Token>> queue;
    std::unordered_set<std::vector<int>, VecHash> seen;

    if (tokens.empty()) return true;
    queue.push_back(tokens);
    seen.insert(encode_word(tokens, L2));

    while (!queue.empty()) {
        auto word = queue.front();
        queue.pop_front();
        if (word.empty()) return true;

        for (size_t i = 0; i + 1 < word.size(); ++i) {
            const auto &t1 = word[i];
            const auto &t2 = word[i + 1];
            if (t1.sym == t2.sym && t1.idx == t2.idx && (t1.exp + t2.exp == 0)) {
                std::vector<Token> new_word;
                new_word.reserve(word.size() - 2);
                new_word.insert(new_word.end(), word.begin(), word.begin() + static_cast<long long>(i));
                new_word.insert(new_word.end(), word.begin() + static_cast<long long>(i + 2), word.end());
                auto key = encode_word(new_word, L2);
                if (!seen.count(key)) {
                    seen.insert(key);
                    queue.push_back(std::move(new_word));
                }
            }
        }

        for (size_t i = 0; i + 1 < word.size(); ++i) {
            const auto &t1 = word[i];
            const auto &t2 = word[i + 1];
            if (can_swap_fg(t1, t2, commute_req)) {
                std::vector<Token> new_word = word;
                std::swap(new_word[i], new_word[i + 1]);
                auto key = encode_word(new_word, L2);
                if (!seen.count(key)) {
                    seen.insert(key);
                    queue.push_back(std::move(new_word));
                }
            }
        }
    }
    return false;
}

static std::vector<Token> word_tokens_for_edges(
    const std::vector<std::pair<int, int>> &edges,
    int L2,
    bool hz_label
) {
    std::vector<Token> tokens;
    tokens.reserve(edges.size());
    for (size_t pos = 0; pos < edges.size(); ++pos) {
        int r = edges[pos].first;
        int c = edges[pos].second;
        int diff = (c - r) % L2;
        if (diff < 0) diff += L2;
        Token t;
        if (!hz_label) {
            if (c < L2) {
                t.sym = 0;
                t.idx = diff;
            } else {
                t.sym = 1;
                t.idx = diff;
            }
            t.exp = (pos % 2 == 0) ? 1 : -1;
        } else {
            int idx = (-diff) % L2;
            if (idx < 0) idx += L2;
            if (c < L2) {
                t.sym = 1;
                t.idx = idx;
            } else {
                t.sym = 0;
                t.idx = idx;
            }
            t.exp = (pos % 2 == 0) ? -1 : 1;
        }
        tokens.push_back(t);
    }
    return tokens;
}

static std::string token_to_string(const Token &t) {
    std::ostringstream oss;
    oss << (t.sym == 0 ? "F" : "G") << t.idx;
    if (t.exp < 0) oss << "^-1";
    return oss.str();
}

static std::string tokens_to_string(const std::vector<Token> &tokens) {
    std::ostringstream oss;
    for (size_t i = 0; i < tokens.size(); ++i) {
        if (i) oss << " ";
        oss << token_to_string(tokens[i]);
    }
    return oss.str();
}

static std::string edges_to_string(const std::vector<std::pair<int, int>> &edges) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < edges.size(); ++i) {
        if (i) oss << " ";
        oss << "(" << edges[i].first << "," << edges[i].second << ")";
    }
    oss << "]";
    return oss.str();
}

static std::vector<std::vector<int>> row_sequences_for_8cycle(int J) {
    std::vector<std::vector<int>> seqs;
    for (int r0 = 0; r0 < J; ++r0) {
        for (int r1 = 0; r1 < J; ++r1) {
            if (r1 == r0) continue;
            for (int r2 = 0; r2 < J; ++r2) {
                if (r2 == r1) continue;
                for (int r3 = 0; r3 < J; ++r3) {
                    if (r3 == r2 || r3 == r0) continue;
                    std::set<int> uniq = {r0, r1, r2, r3};
                    if (uniq.size() < 3) continue;
                    seqs.push_back({r0, r1, r2, r3});
                }
            }
        }
    }
    return seqs;
}

static std::vector<std::pair<int, int>> cycle_edges_from_rows_cols(
    const std::vector<int> &rows,
    const std::array<int, 4> &cols
) {
    std::vector<std::pair<int, int>> edges;
    edges.reserve(8);
    int r0 = rows[0], r1 = rows[1], r2 = rows[2], r3 = rows[3];
    int c0 = cols[0], c1 = cols[1], c2 = cols[2], c3 = cols[3];
    edges.push_back({r0, c0});
    edges.push_back({r1, c0});
    edges.push_back({r1, c1});
    edges.push_back({r2, c1});
    edges.push_back({r2, c2});
    edges.push_back({r3, c2});
    edges.push_back({r3, c3});
    edges.push_back({r0, c3});
    return edges;
}

using CycleKey = std::array<int, 16>;

static CycleKey encode_cycle_key(const std::vector<std::pair<int, int>> &edges, int shift, bool reversed) {
    CycleKey key{};
    int n = static_cast<int>(edges.size());
    for (int i = 0; i < n; ++i) {
        int idx = reversed ? (n - 1 - ((shift + i) % n)) : ((shift + i) % n);
        key[2 * i] = edges[idx].first;
        key[2 * i + 1] = edges[idx].second;
    }
    return key;
}

static CycleKey canonical_cycle_key(const std::vector<std::pair<int, int>> &edges) {
    int n = static_cast<int>(edges.size());
    CycleKey best{};
    bool init = false;
    for (int shift = 0; shift < n; ++shift) {
        CycleKey key = encode_cycle_key(edges, shift, false);
        if (!init || key < best) {
            best = key;
            init = true;
        }
    }
    for (int shift = 0; shift < n; ++shift) {
        CycleKey key = encode_cycle_key(edges, shift, true);
        if (key < best) {
            best = key;
        }
    }
    return best;
}

template <typename GetBlockFn>
static bool has_bad_8cycle_affine(
    const State &st,
    int J,
    int L2,
    const GetBlockFn &get_block_fn,
    const std::vector<std::vector<bool>> &commute_req,
    bool allow_unavoidable_identity,
    bool debug_cycles,
    bool hz_label
) {
    int L = 2 * L2;
    std::unordered_map<int, APM> blocks;
    std::unordered_map<int, APM> inv_blocks;

    for (int r = 0; r < J; ++r) {
        for (int c = 0; c < L; ++c) {
            auto blk = get_block_fn(st, r, c);
            if (!blk) continue;
            int key = r * L + c;
            blocks[key] = *blk;
            auto inv = inv_affine(*blk, st.P);
            if (inv) {
                inv_blocks[key] = *inv;
            }
        }
    }
    if (blocks.empty()) return false;

    auto rows = row_sequences_for_8cycle(J);
    std::set<CycleKey> seen;

    std::array<int, 4> cols{};
    for (const auto &rows4 : rows) {
        for (int c0 = 0; c0 < L; ++c0) {
            for (int c1 = 0; c1 < L; ++c1) {
                if (c1 == c0) continue;
                for (int c2 = 0; c2 < L; ++c2) {
                    if (c2 == c0 || c2 == c1) continue;
                    for (int c3 = 0; c3 < L; ++c3) {
                        if (c3 == c0 || c3 == c1 || c3 == c2) continue;
                        cols = {c0, c1, c2, c3};
                        auto edges = cycle_edges_from_rows_cols(rows4, cols);
                        bool ok_edges = true;
                        for (const auto &e : edges) {
                            int key = e.first * L + e.second;
                            if (!blocks.count(key)) {
                                ok_edges = false;
                                break;
                            }
                        }
                        if (!ok_edges) continue;

                        CycleKey key = canonical_cycle_key(edges);
                        if (seen.count(key)) continue;
                        seen.insert(key);

                        APM acc{1, 0};
                        bool ok = true;
                        for (size_t pos = 0; pos < edges.size(); ++pos) {
                            int key_ec = edges[pos].first * L + edges[pos].second;
                            const APM *step = nullptr;
                            if (pos % 2 == 0) {
                                auto it = blocks.find(key_ec);
                                if (it == blocks.end()) {
                                    ok = false;
                                    break;
                                }
                                step = &it->second;
                            } else {
                                auto it = inv_blocks.find(key_ec);
                                if (it == inv_blocks.end()) {
                                    ok = false;
                                    break;
                                }
                                step = &it->second;
                            }
                            acc = compose_affine(acc, *step, st.P);
                        }
                        if (!ok) continue;

                        if (has_fixed_point_affine(acc, st.P)) {
                            auto tokens = word_tokens_for_edges(edges, L2, hz_label);
                            bool is_identity = is_identity_affine(acc, st.P);
                            bool unavoidable = false;
                            if (is_identity && allow_unavoidable_identity) {
                                unavoidable = is_unavoidable_identity_word(tokens, commute_req, L2);
                                if (unavoidable) {
                                    if (debug_cycles) {
                                        std::cerr << (hz_label ? "[HZ]" : "[HX]") << " 不可避恒等の8サイクルを検出 (許容)\n";
                                        std::cerr << "  ブロック列=" << edges_to_string(edges) << "\n";
                                        std::cerr << "  合成語=" << tokens_to_string(tokens) << "\n";
                                    }
                                    continue;
                                }
                            }
                            if (debug_cycles) {
                                i64 A = mod_norm(acc.A, st.P);
                                i64 B = mod_norm(acc.B, st.P);
                                i64 g = std::gcd(mod_norm(A - 1, st.P), st.P);
                                i64 bmod = (g == 0) ? 0 : (B % g);
                                std::cerr << (hz_label ? "[HZ]" : "[HX]") << " 8サイクルを検出 (除外)\n";
                                std::cerr << "  ブロック列=" << edges_to_string(edges) << "\n";
                                std::cerr << "  合成語=" << tokens_to_string(tokens) << "\n";
                                std::cerr << "  W=(A=" << A << ",B=" << B << ") gcd(A-1,P)=" << g
                                          << " B mod gcd=" << bmod << "\n";
                                if (is_identity) {
                                    std::cerr << "  恒等=true 不可避=false\n";
                                }
                            }
                            return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

template <typename GetBlockFn>
static bool has_cycle_upto_2d_through_edge_affine(
    const State &st,
    int J,
    int L2,
    const GetBlockFn &get_block_fn,
    int r0,
    int c0,
    int dmax
) {
    int L = 2 * L2;
    auto A0 = get_block_fn(st, r0, c0);
    if (!A0) return false;
    auto invA0 = inv_affine(*A0, st.P);
    if (!invA0) return false;

    std::vector<std::vector<int>> row_nbrs(J);
    std::vector<std::vector<int>> col_nbrs(L);
    std::unordered_map<int, APM> blocks;
    std::unordered_map<int, APM> inv_blocks;

    for (int r = 0; r < J; ++r) {
        for (int c = 0; c < L; ++c) {
            auto blk = get_block_fn(st, r, c);
            if (!blk) continue;
            int key = r * L + c;
            blocks[key] = *blk;
            row_nbrs[r].push_back(c);
            col_nbrs[c].push_back(r);
            auto inv = inv_affine(*blk, st.P);
            if (inv) inv_blocks[key] = *inv;
        }
    }

    struct Node {
        bool at_row = false;
        int at_idx = 0;
        bool prev_is_row = false;
        int prev_idx = 0;
        APM acc;
        int depth = 0;
    };

    for (int ell = 2; ell <= dmax; ++ell) {
        int target = 2 * ell;
        std::vector<Node> stack;
        stack.push_back(Node{true, r0, false, c0, *invA0, 1});

        while (!stack.empty()) {
            Node cur = stack.back();
            stack.pop_back();

            if (cur.depth == target) {
                if (!cur.at_row && cur.at_idx == c0) {
                    if (has_fixed_point_affine(cur.acc, st.P)) {
                        return true;
                    }
                }
                continue;
            }

            if (cur.at_row) {
                int r = cur.at_idx;
                for (int c : row_nbrs[r]) {
                    if (!cur.prev_is_row && c == cur.prev_idx) continue;
                    int key = r * L + c;
                    auto it = blocks.find(key);
                    if (it == blocks.end()) continue;
                    APM next = compose_affine(cur.acc, it->second, st.P);
                    stack.push_back(Node{false, c, true, r, next, cur.depth + 1});
                }
            } else {
                int c = cur.at_idx;
                for (int r : col_nbrs[c]) {
                    if (cur.prev_is_row && r == cur.prev_idx) continue;
                    int key = r * L + c;
                    auto it = inv_blocks.find(key);
                    if (it == inv_blocks.end()) continue;
                    APM next = compose_affine(cur.acc, it->second, st.P);
                    stack.push_back(Node{true, r, false, c, next, cur.depth + 1});
                }
            }
        }
    }
    return false;
}

template <typename GetBlockFn>
static std::vector<std::vector<bool>> snapshot_present_matrix(
    const State &st,
    int J,
    int L2,
    const GetBlockFn &get_block_fn
) {
    int L = 2 * L2;
    std::vector<std::vector<bool>> present(J, std::vector<bool>(L, false));
    for (int r = 0; r < J; ++r) {
        for (int c = 0; c < L; ++c) {
            present[r][c] = static_cast<bool>(get_block_fn(st, r, c));
        }
    }
    return present;
}

template <typename GetBlockFn>
static std::pair<std::vector<std::pair<int, int>>, std::vector<std::vector<bool>>> newly_activated_edges(
    const State &st,
    int J,
    int L2,
    const std::vector<std::vector<bool>> &prev_present,
    const GetBlockFn &get_block_fn
) {
    int L = 2 * L2;
    std::vector<std::pair<int, int>> new_edges;
    std::vector<std::vector<bool>> cur(J, std::vector<bool>(L, false));
    for (int r = 0; r < J; ++r) {
        for (int c = 0; c < L; ++c) {
            bool on = static_cast<bool>(get_block_fn(st, r, c));
            cur[r][c] = on;
            if (on && !prev_present[r][c]) {
                new_edges.push_back({r, c});
            }
        }
    }
    return {new_edges, cur};
}

template <typename GetBlockFn>
static bool violates_cycle_upto_2d_due_to_new_edges(
    const State &st,
    int J,
    int L2,
    const std::vector<std::pair<int, int>> &new_edges,
    int dmax,
    const GetBlockFn &get_block_fn
) {
    for (const auto &e : new_edges) {
        if (has_cycle_upto_2d_through_edge_affine(st, J, L2, get_block_fn, e.first, e.second, dmax)) {
            return true;
        }
    }
    return false;
}

static bool choose_f_k_smith(
    int k,
    State &st,
    const std::vector<std::vector<bool>> &commute_req,
    std::mt19937_64 &rng,
    std::unordered_map<std::string, int> *trace_stats,
    ConstraintStats *constraint_stats,
    int max_trials = 2000
) {
    // Stage f_k:
    // 1) sample a unit slope a_k (gcd(a_k,P)=1),
    // 2) solve linear congruences for b_k from required commuting g_j,
    // 3) merge congruences (CRT-style); if inconsistent, reject,
    // 4) sample b_k from the solution class and check noncomm pairs.
    int L2 = st.L2;
    std::vector<int> known_js;
    for (int j = 0; j < L2; ++j) {
        if (st.g_set[j]) known_js.push_back(j);
    }

    for (int t = 0; t < max_trials; ++t) {
        auto ak_opt = choose_random_unit(st.P, rng);
        constraint_check(constraint_stats, "unit");
        if (!ak_opt) {
            constraint_fail(constraint_stats, "unit");
            if (trace_stats) (*trace_stats)["no_unit"]++;
            continue;
        }
        i64 ak = *ak_opt;
        std::optional<std::pair<i64, i64>> congr;
        bool possible = true;
        for (int j : known_js) {
            if (commute_req[k][j]) {
                // From d_j*(a_k-1) == b_k*(c_j-1) (mod P).
                i64 A = mod_norm(st.c[j] - 1, st.P);
                i64 B = mul_mod(st.d[j], mod_norm(ak - 1, st.P), st.P);
                auto sol = solve_linear_congruence_1d(A, B, st.P);
                constraint_check(constraint_stats, "nosol");
                if (!sol) {
                    constraint_fail(constraint_stats, "nosol");
                    if (trace_stats) (*trace_stats)["congruence_no_solution"]++;
                    possible = false;
                    break;
                }
                if (!congr) {
                    congr = sol;
                } else {
                    // Merge multiple congruences for b_k.
                    auto merged = merge_congruences(congr->first, congr->second, sol->first, sol->second);
                    constraint_check(constraint_stats, "merge");
                    if (!merged) {
                        constraint_fail(constraint_stats, "merge");
                        if (trace_stats) (*trace_stats)["congruence_merge_incompatible"]++;
                        possible = false;
                        break;
                    }
                    congr = merged;
                }
            }
        }
        if (!possible) continue;

        i64 bk = 0;
        if (!congr) {
            std::uniform_int_distribution<i64> dist(0, st.P - 1);
            bk = dist(rng);
        } else {
            bk = pick_random_from_congruence(congr->first, congr->second, st.P, rng);
        }

        bool ok_nc = true;
        for (int j : known_js) {
            if (!commute_req[k][j]) {
                // Required noncommutation.
                if (commute_condition_residual(st.P, ak, bk, st.c[j], st.d[j]) == 0) {
                    constraint_check(constraint_stats, "noncomm");
                    constraint_fail(constraint_stats, "noncomm");
                    if (trace_stats) (*trace_stats)["noncomm_violation"]++;
                    ok_nc = false;
                    break;
                }
                constraint_check(constraint_stats, "noncomm");
            }
        }
        if (!ok_nc) continue;

        st.a[k] = ak;
        st.b[k] = bk;
        st.f_set[k] = true;
        return true;
    }
    return false;
}

static bool choose_g_k_smith(
    int k,
    State &st,
    const std::vector<std::vector<bool>> &commute_req,
    std::mt19937_64 &rng,
    std::unordered_map<std::string, int> *trace_stats,
    ConstraintStats *constraint_stats,
    int max_trials = 2000
) {
    // Stage g_k:
    // 1) sample a unit slope c_k (gcd(c_k,P)=1),
    // 2) solve linear congruences for d_k from required commuting f_i,
    // 3) merge congruences (CRT-style); if inconsistent, reject,
    // 4) sample d_k from the solution class and check noncomm pairs.
    int L2 = st.L2;
    std::vector<int> known_is;
    for (int i = 0; i < L2; ++i) {
        if (st.f_set[i]) known_is.push_back(i);
    }

    for (int t = 0; t < max_trials; ++t) {
        auto ck_opt = choose_random_unit(st.P, rng);
        constraint_check(constraint_stats, "unit");
        if (!ck_opt) {
            constraint_fail(constraint_stats, "unit");
            if (trace_stats) (*trace_stats)["no_unit"]++;
            continue;
        }
        i64 ck = *ck_opt;
        std::optional<std::pair<i64, i64>> congr;
        bool possible = true;
        for (int i : known_is) {
            if (commute_req[i][k]) {
                // From b_i*(c_k-1) == d_k*(a_i-1) (mod P).
                i64 A = mod_norm(st.a[i] - 1, st.P);
                i64 B = mul_mod(st.b[i], mod_norm(ck - 1, st.P), st.P);
                auto sol = solve_linear_congruence_1d(A, B, st.P);
                constraint_check(constraint_stats, "nosol");
                if (!sol) {
                    constraint_fail(constraint_stats, "nosol");
                    if (trace_stats) (*trace_stats)["congruence_no_solution"]++;
                    possible = false;
                    break;
                }
                if (!congr) {
                    congr = sol;
                } else {
                    // Merge multiple congruences for d_k.
                    auto merged = merge_congruences(congr->first, congr->second, sol->first, sol->second);
                    constraint_check(constraint_stats, "merge");
                    if (!merged) {
                        constraint_fail(constraint_stats, "merge");
                        if (trace_stats) (*trace_stats)["congruence_merge_incompatible"]++;
                        possible = false;
                        break;
                    }
                    congr = merged;
                }
            }
        }
        if (!possible) continue;

        i64 dk = 0;
        if (!congr) {
            std::uniform_int_distribution<i64> dist(0, st.P - 1);
            dk = dist(rng);
        } else {
            dk = pick_random_from_congruence(congr->first, congr->second, st.P, rng);
        }

        bool ok_nc = true;
        for (int i : known_is) {
            if (!commute_req[i][k]) {
                // Required noncommutation.
                if (commute_condition_residual(st.P, st.a[i], st.b[i], ck, dk) == 0) {
                    constraint_check(constraint_stats, "noncomm");
                    constraint_fail(constraint_stats, "noncomm");
                    if (trace_stats) (*trace_stats)["noncomm_violation"]++;
                    ok_nc = false;
                    break;
                }
                constraint_check(constraint_stats, "noncomm");
            }
        }
        if (!ok_nc) continue;

        st.c[k] = ck;
        st.d[k] = dk;
        st.g_set[k] = true;
        return true;
    }
    return false;
}

// Psi_r is computed by aggregating affine pairs from F_u G_{r-u} and
// G_{r-u} F_u over all u. Over F2, Psi_r is nonzero if any pair appears
// an odd number of times.
static std::vector<bool> psi_nonzero_flags_affine(const State &st) {
    int L2 = st.L2;
    std::vector<bool> flags;
    flags.reserve(L2);

    struct PairHash {
        size_t operator()(const std::pair<i64, i64> &p) const {
            size_t h = 1469598103934665603ULL;
            h ^= static_cast<size_t>(p.first + 0x9e3779b97f4a7c15ULL);
            h *= 1099511628211ULL;
            h ^= static_cast<size_t>(p.second + 0x9e3779b97f4a7c15ULL);
            h *= 1099511628211ULL;
            return h;
        }
    };

    for (int r = 0; r < L2; ++r) {
        std::unordered_map<std::pair<i64, i64>, int, PairHash> counts;
        for (int u = 0; u < L2; ++u) {
            int j = (r - u) % L2;
            if (j < 0) j += L2;

            i64 au = mod_norm(st.a[u], st.P);
            i64 bu = mod_norm(st.b[u], st.P);
            i64 cj = mod_norm(st.c[j], st.P);
            i64 dj = mod_norm(st.d[j], st.P);

            i64 cu = mod_norm(st.c[u], st.P);
            i64 du = mod_norm(st.d[u], st.P);
            i64 aj = mod_norm(st.a[j], st.P);
            i64 bj = mod_norm(st.b[j], st.P);

            i64 alpha1 = mul_mod(au, cj, st.P);
            i64 beta1 = mod_norm(mul_mod(au, dj, st.P) + bu, st.P);
            counts[{alpha1, beta1}]++;

            i64 alpha2 = mul_mod(cu, aj, st.P);
            i64 beta2 = mod_norm(mul_mod(cu, bj, st.P) + du, st.P);
            counts[{alpha2, beta2}]++;
        }
        bool all_even = true;
        for (const auto &kv : counts) {
            if (kv.second % 2 != 0) {
                all_even = false;
                break;
            }
        }
        flags.push_back(!all_even);
    }
    return flags;
}

static bool psi_r_has_no_zero_rows_cols_affine(const State &st, int r, bool verbose) {
    if (r < 0 || r >= st.L2) return true;
    int L2 = st.L2;
    std::vector<APM> terms;
    terms.reserve(2 * L2);
    for (int u = 0; u < L2; ++u) {
        int j = (r - u) % L2;
        if (j < 0) j += L2;
        i64 au = mod_norm(st.a[u], st.P);
        i64 bu = mod_norm(st.b[u], st.P);
        i64 cj = mod_norm(st.c[j], st.P);
        i64 dj = mod_norm(st.d[j], st.P);
        i64 alpha = mul_mod(au, cj, st.P);
        i64 beta1 = mod_norm(mul_mod(au, dj, st.P) + bu, st.P);
        i64 beta2 = mod_norm(mul_mod(cj, bu, st.P) + dj, st.P);
        terms.push_back(APM{alpha, beta1});
        terms.push_back(APM{alpha, beta2});
    }

    std::vector<char> col_has_one(static_cast<size_t>(st.P), 0);
    std::vector<i64> vals(terms.size());
    for (i64 x = 0; x < st.P; ++x) {
        for (size_t i = 0; i < terms.size(); ++i) {
            vals[i] = mod_norm(mul_mod(terms[i].A, x, st.P) + terms[i].B, st.P);
        }
        std::sort(vals.begin(), vals.end());
        bool row_has_one = false;
        size_t idx = 0;
        while (idx < vals.size()) {
            size_t j = idx + 1;
            while (j < vals.size() && vals[j] == vals[idx]) j++;
            if (((j - idx) % 2) == 1) {
                row_has_one = true;
                col_has_one[static_cast<size_t>(vals[idx])] = 1;
            }
            idx = j;
        }
        if (!row_has_one) {
            if (verbose) {
                std::cout << "Psi_" << r << " に全ゼロ行を検出: row=" << x << "\n";
            }
            return false;
        }
    }
    for (i64 y = 0; y < st.P; ++y) {
        if (!col_has_one[static_cast<size_t>(y)]) {
            if (verbose) {
                std::cout << "Psi_" << r << " に全ゼロ列を検出: col=" << y << "\n";
            }
            return false;
        }
    }
    return true;
}

static bool psi_pattern_ok_general(
    const State &st,
    const std::vector<int> &target_zero_r,
    const std::vector<int> &target_nonzero_r,
    bool verbose
) {
    auto flags = psi_nonzero_flags_affine(st);
    if (verbose) {
        std::cout << "Psi 非ゼロフラグ: [";
        for (size_t i = 0; i < flags.size(); ++i) {
            if (i) std::cout << " ";
            std::cout << (flags[i] ? 1 : 0);
        }
        std::cout << "]\n";
    }
    for (int r : target_zero_r) {
        if (r >= 0 && r < static_cast<int>(flags.size()) && flags[r]) return false;
    }
    for (int r : target_nonzero_r) {
        if (r >= 0 && r < static_cast<int>(flags.size()) && !flags[r]) return false;
    }
    if (!psi_r_has_no_zero_rows_cols_affine(st, 3, verbose)) return false;
    return true;
}

using BitVec = std::vector<uint64_t>;

static bool bit_at(const BitVec &v, int idx) {
    return (v[static_cast<size_t>(idx / 64)] >> (idx % 64)) & 1ULL;
}

static void set_bit(BitVec &v, int idx) {
    v[static_cast<size_t>(idx / 64)] |= (1ULL << (idx % 64));
}

static void toggle_bit(BitVec &v, int idx) {
    v[static_cast<size_t>(idx / 64)] ^= (1ULL << (idx % 64));
}

static void xor_inplace(BitVec &a, const BitVec &b) {
    for (size_t i = 0; i < a.size(); ++i) {
        a[i] ^= b[i];
    }
}

static int popcount_bits(const BitVec &v) {
    int cnt = 0;
    for (uint64_t w : v) {
        cnt += __builtin_popcountll(w);
    }
    return cnt;
}

static uint64_t hash_bits(const BitVec &v) {
    uint64_t h = 1469598103934665603ULL;
    for (uint64_t w : v) {
        h ^= w;
        h *= 1099511628211ULL;
    }
    return h;
}

struct PsiMatrix {
    std::vector<BitVec> rows;
    std::vector<BitVec> cols;
    int n = 0;
    int words = 0;
};

// Psi_r is a P x P binary matrix defined by
//   Psi_r = sum_u (F_u G_{r-u} + G_u F_{r-u}) over F2,
// where each product is an affine permutation matrix.
static PsiMatrix build_psi_matrix_affine(const State &st, int r) {
    PsiMatrix out;
    if (st.P <= 0 || r < 0 || r >= st.L2) return out;
    int n = static_cast<int>(st.P);
    int words = (n + 63) / 64;
    out.n = n;
    out.words = words;
    out.rows.assign(static_cast<size_t>(n), BitVec(static_cast<size_t>(words), 0));
    out.cols.assign(static_cast<size_t>(n), BitVec(static_cast<size_t>(words), 0));

    auto apply_affine = [&](i64 A, i64 B) {
        A = mod_norm(A, st.P);
        B = mod_norm(B, st.P);
        for (int x = 0; x < n; ++x) {
            i64 y = mod_norm(mul_mod(A, static_cast<i64>(x), st.P) + B, st.P);
            int yi = static_cast<int>(y);
            toggle_bit(out.rows[static_cast<size_t>(x)], yi);
            toggle_bit(out.cols[static_cast<size_t>(yi)], x);
        }
    };

    for (int u = 0; u < st.L2; ++u) {
        int j = (r - u) % st.L2;
        if (j < 0) j += st.L2;

        i64 au = mod_norm(st.a[u], st.P);
        i64 bu = mod_norm(st.b[u], st.P);
        i64 cj = mod_norm(st.c[j], st.P);
        i64 dj = mod_norm(st.d[j], st.P);

        i64 cu = mod_norm(st.c[u], st.P);
        i64 du = mod_norm(st.d[u], st.P);
        i64 aj = mod_norm(st.a[j], st.P);
        i64 bj = mod_norm(st.b[j], st.P);

        i64 alpha1 = mul_mod(au, cj, st.P);
        i64 beta1 = mod_norm(mul_mod(au, dj, st.P) + bu, st.P);
        apply_affine(alpha1, beta1);

        i64 alpha2 = mul_mod(cu, aj, st.P);
        i64 beta2 = mod_norm(mul_mod(cu, bj, st.P) + du, st.P);
        apply_affine(alpha2, beta2);
    }
    return out;
}

struct NullspaceBasis {
    std::vector<BitVec> basis;
    int rank = 0;
    int nbits = 0;
    int words_n = 0;
};

// RowBasis provides fast membership testing in a row space over F2.
class RowBasis {
public:
    explicit RowBasis(int nbits)
        : words_((nbits + 63) / 64) {}

    void add_row(const BitVec &row) {
        BitVec v = row;
        for (size_t i = 0; i < basis_.size(); ++i) {
            int p = pivot_[i];
            if (bit_at(v, p)) {
                xor_inplace(v, basis_[i]);
            }
        }
        int p = leading_bit(v);
        if (p < 0) return;

        size_t pos = 0;
        while (pos < pivot_.size() && pivot_[pos] > p) {
            ++pos;
        }
        basis_.insert(basis_.begin() + static_cast<long>(pos), v);
        pivot_.insert(pivot_.begin() + static_cast<long>(pos), p);

        for (size_t i = 0; i < basis_.size(); ++i) {
            if (i == pos) continue;
            if (bit_at(basis_[i], p)) {
                xor_inplace(basis_[i], v);
            }
        }
    }

    bool contains(const BitVec &vec) const {
        BitVec v = vec;
        for (size_t i = 0; i < basis_.size(); ++i) {
            int p = pivot_[i];
            if (bit_at(v, p)) {
                xor_inplace(v, basis_[i]);
            }
        }
        return is_zero(v);
    }

private:
    int words_;
    std::vector<BitVec> basis_;
    std::vector<int> pivot_;

    int leading_bit(const BitVec &row) const {
        for (int i = words_ - 1; i >= 0; --i) {
            uint64_t w = row[static_cast<size_t>(i)];
            if (w != 0) {
                return i * 64 + (63 - __builtin_clzll(w));
            }
        }
        return -1;
    }

    bool is_zero(const BitVec &row) const {
        for (int i = 0; i < words_; ++i) {
            if (row[static_cast<size_t>(i)] != 0) return false;
        }
        return true;
    }
};

static NullspaceBasis compute_nullspace_basis(std::vector<BitVec> rows, int nbits) {
    int m = static_cast<int>(rows.size());
    int words_n = (nbits + 63) / 64;
    std::vector<int> pivot_col;
    int row = 0;

    for (int col = 0; col < nbits && row < m; ++col) {
        int pivot = -1;
        for (int r = row; r < m; ++r) {
            if (bit_at(rows[static_cast<size_t>(r)], col)) {
                pivot = r;
                break;
            }
        }
        if (pivot < 0) continue;
        if (pivot != row) {
            std::swap(rows[static_cast<size_t>(pivot)], rows[static_cast<size_t>(row)]);
        }

        for (int r = row + 1; r < m; ++r) {
            if (bit_at(rows[static_cast<size_t>(r)], col)) {
                xor_inplace(rows[static_cast<size_t>(r)], rows[static_cast<size_t>(row)]);
            }
        }
        pivot_col.push_back(col);
        ++row;
    }

    int rank = row;
    for (int i = rank - 1; i >= 0; --i) {
        int col = pivot_col[static_cast<size_t>(i)];
        for (int r = 0; r < i; ++r) {
            if (bit_at(rows[static_cast<size_t>(r)], col)) {
                xor_inplace(rows[static_cast<size_t>(r)], rows[static_cast<size_t>(i)]);
            }
        }
    }

    std::vector<char> is_pivot(static_cast<size_t>(nbits), 0);
    for (int c : pivot_col) {
        is_pivot[static_cast<size_t>(c)] = 1;
    }

    std::vector<BitVec> basis;
    basis.reserve(static_cast<size_t>(nbits - rank));
    for (int f = 0; f < nbits; ++f) {
        if (is_pivot[static_cast<size_t>(f)]) continue;
        BitVec v(static_cast<size_t>(words_n), 0);
        set_bit(v, f);
        for (int i = 0; i < rank; ++i) {
            if (bit_at(rows[static_cast<size_t>(i)], f)) {
                set_bit(v, pivot_col[static_cast<size_t>(i)]);
            }
        }
        basis.push_back(std::move(v));
    }

    return NullspaceBasis{std::move(basis), rank, nbits, words_n};
}

struct Candidate {
    int weight = -1;
    BitVec vec;
    bool valid() const { return weight > 0; }
};

static Candidate best_in_basis(const std::vector<BitVec> &basis, const RowBasis *exclude) {
    Candidate best;
    for (const auto &v : basis) {
        int w = popcount_bits(v);
        if (w == 0) continue;
        if (best.weight > 0 && w >= best.weight) continue;
        if (exclude && exclude->contains(v)) continue;
        best.weight = w;
        best.vec = v;
    }
    return best;
}

static Candidate random_search_candidate(
    const std::vector<BitVec> &basis,
    const RowBasis *exclude,
    int words_n,
    int samples,
    int max_comb,
    std::mt19937_64 &rng,
    Candidate best
) {
    if (basis.empty()) return best;
    int max_k = std::min<int>(max_comb, static_cast<int>(basis.size()));
    std::uniform_int_distribution<int> dist_k(1, std::max(1, max_k));
    std::uniform_int_distribution<int> dist_idx(0, static_cast<int>(basis.size()) - 1);

    BitVec v(static_cast<size_t>(words_n), 0);
    for (int s = 0; s < samples; ++s) {
        std::fill(v.begin(), v.end(), 0);
        int k = dist_k(rng);
        for (int i = 0; i < k; ++i) {
            int idx = dist_idx(rng);
            xor_inplace(v, basis[static_cast<size_t>(idx)]);
        }
        int w = popcount_bits(v);
        if (w == 0) continue;
        if (best.weight > 0 && w >= best.weight) continue;
        if (exclude && exclude->contains(v)) continue;
        best.weight = w;
        best.vec = v;
    }
    return best;
}

static bool has_weight1(const std::vector<BitVec> &cols) {
    for (const auto &col : cols) {
        if (popcount_bits(col) == 0) return true;
    }
    return false;
}

static bool has_weight2(const std::vector<BitVec> &cols) {
    std::unordered_map<uint64_t, std::vector<int>> map;
    map.reserve(cols.size() * 2);
    for (int i = 0; i < static_cast<int>(cols.size()); ++i) {
        uint64_t h = hash_bits(cols[static_cast<size_t>(i)]);
        auto &bucket = map[h];
        for (int j : bucket) {
            if (cols[static_cast<size_t>(i)] == cols[static_cast<size_t>(j)]) return true;
        }
        bucket.push_back(i);
    }
    return false;
}

static std::vector<int> bit_indices(const BitVec &v, int nbits) {
    std::vector<int> idx;
    int words = static_cast<int>(v.size());
    for (int w = 0; w < words; ++w) {
        uint64_t x = v[static_cast<size_t>(w)];
        while (x) {
            int t = __builtin_ctzll(x);
            int pos = w * 64 + t;
            if (pos < nbits) idx.push_back(pos);
            x &= (x - 1);
        }
    }
    return idx;
}

static BitVec build_latent_block_vector(const BitVec &vec, int block_idx, int block_size, int blocks) {
    int nbits = blocks * block_size;
    int words = (nbits + 63) / 64;
    BitVec out(static_cast<size_t>(words), 0);
    std::vector<int> idx = bit_indices(vec, block_size);
    int offset = block_idx * block_size;
    for (int pos : idx) {
        set_bit(out, offset + pos);
    }
    return out;
}

static std::optional<APM> get_block_affine_HX_full(const State &st, int row, int col) {
    if (row < 0 || row >= st.L2) return std::nullopt;
    if (col < st.L2) {
        int idx = (col - row) % st.L2;
        if (idx < 0) idx += st.L2;
        if (!st.f_set[idx]) return std::nullopt;
        return APM{mod_norm(st.a[idx], st.P), mod_norm(st.b[idx], st.P)};
    }
    int t = col - st.L2;
    int idx = (t - row) % st.L2;
    if (idx < 0) idx += st.L2;
    if (!st.g_set[idx]) return std::nullopt;
    return APM{mod_norm(st.c[idx], st.P), mod_norm(st.d[idx], st.P)};
}

static std::optional<APM> get_block_affine_HZ_full(const State &st, int row, int col) {
    if (row < 0 || row >= st.L2) return std::nullopt;
    if (col < st.L2) {
        int k = (col - row) % st.L2;
        if (k < 0) k += st.L2;
        int idx = (-k) % st.L2;
        if (idx < 0) idx += st.L2;
        if (!st.g_set[idx]) return std::nullopt;
        auto invc = modinv(mod_norm(st.c[idx], st.P), st.P);
        if (!invc) return std::nullopt;
        i64 alpha = *invc;
        i64 beta = mod_norm(-mul_mod(*invc, mod_norm(st.d[idx], st.P), st.P), st.P);
        return APM{alpha, beta};
    }
    int t = col - st.L2;
    int k = (t - row) % st.L2;
    if (k < 0) k += st.L2;
    int idx = (-k) % st.L2;
    if (idx < 0) idx += st.L2;
    if (!st.f_set[idx]) return std::nullopt;
    auto inva = modinv(mod_norm(st.a[idx], st.P), st.P);
    if (!inva) return std::nullopt;
    i64 alpha = *inva;
    i64 beta = mod_norm(-mul_mod(*inva, mod_norm(st.b[idx], st.P), st.P), st.P);
    return APM{alpha, beta};
}

static BitVec multiply_latent_matrix(const State &st, const BitVec &u, bool hx) {
    int L = 2 * st.L2;
    int nbits = L * static_cast<int>(st.P);
    int words = (nbits + 63) / 64;
    BitVec out(static_cast<size_t>(words), 0);
    int latent_rows = st.L2 - st.J;
    if (latent_rows <= 0) return out;
    std::vector<int> rows = bit_indices(u, latent_rows * static_cast<int>(st.P));
    for (int idx : rows) {
        int local_row = idx / static_cast<int>(st.P);
        int x = idx % static_cast<int>(st.P);
        int row = st.J + local_row;
        for (int col = 0; col < L; ++col) {
            std::optional<APM> blk = hx ? get_block_affine_HX_full(st, row, col)
                                        : get_block_affine_HZ_full(st, row, col);
            if (!blk) continue;
            i64 y = mod_norm(mul_mod(blk->A, static_cast<i64>(x), st.P) + blk->B, st.P);
            int pos = col * static_cast<int>(st.P) + static_cast<int>(y);
            toggle_bit(out, pos);
        }
    }
    return out;
}

static std::string format_support_pairs(const BitVec &vec, int P, int L, int max_items) {
    int nbits = L * P;
    std::vector<int> idx = bit_indices(vec, nbits);
    std::ostringstream oss;
    oss << "[";
    int limit = (max_items > 0 && static_cast<int>(idx.size()) > max_items)
        ? max_items
        : static_cast<int>(idx.size());
    for (int i = 0; i < limit; ++i) {
        int pos = idx[static_cast<size_t>(i)];
        int c = pos / P;
        int y = pos % P;
        if (i) oss << " ";
        oss << "(" << c << "," << y << ")";
    }
    if (limit < static_cast<int>(idx.size())) {
        oss << " ...";
    }
    oss << "]";
    return oss.str();
}

static Candidate find_best_candidate(
    const NullspaceBasis &ns,
    const RowBasis *exclude,
    int samples,
    int max_comb,
    std::mt19937_64 &rng
) {
    Candidate best = best_in_basis(ns.basis, exclude);
    return random_search_candidate(ns.basis, exclude, ns.words_n, samples, max_comb, rng, best);
}

static std::string format_distance_result(bool weight1, bool weight2, const Candidate &best) {
    if (weight1) return "d = 1 (zero column)";
    if (weight2) return "d = 2 (duplicate columns)";
    if (best.valid()) {
        return "d <= " + std::to_string(best.weight) + " (probabilistic)";
    }
    return "no nonzero codeword found";
}

static std::string format_logical_result(const Candidate &best, const char *label) {
    if (best.valid()) {
        return "min weight <= " + std::to_string(best.weight) + " (probabilistic)";
    }
    return std::string("no nontrivial logical ") + label + " found";
}

// Adaptive local try limit based on a Beta(1,1) posterior mean phat.
static int local_try_limit_from_phat(double phat, double target_fail_prob, int base, int cap) {
    if (phat <= 0.0) return cap;
    double N = std::log(target_fail_prob) / std::log(std::max(1e-12, 1.0 - phat));
    int Ni = static_cast<int>(std::ceil(N));
    if (Ni < base) return base;
    if (Ni > cap) return cap;
    return Ni;
}

struct StageStat {
    int success = 0;
    int fail = 0;
};

struct StageStatsState {
    std::vector<StageStat> f;
    std::vector<StageStat> g;
};

static void init_stage_stats(StageStatsState &stats, int L2) {
    stats.f.assign(static_cast<size_t>(L2), StageStat{});
    stats.g.assign(static_cast<size_t>(L2), StageStat{});
}

static StageStat &stage_stat_at(StageStatsState &stats, char stage, int k) {
    return (stage == 'f') ? stats.f[static_cast<size_t>(k)] : stats.g[static_cast<size_t>(k)];
}

static const StageStat &stage_stat_at(const StageStatsState &stats, char stage, int k) {
    return (stage == 'f') ? stats.f[static_cast<size_t>(k)] : stats.g[static_cast<size_t>(k)];
}

static double get_phat(const StageStat &st) {
    // Beta(1,1) posterior mean for success probability at a stage.
    double s = static_cast<double>(st.success);
    double f = static_cast<double>(st.fail);
    return (s + 1.0) / (s + f + 2.0);
}

static void add_stage_stats(StageStatsState &dst, const StageStatsState &src) {
    size_t n = std::min(dst.f.size(), src.f.size());
    for (size_t i = 0; i < n; ++i) {
        dst.f[i].success += src.f[i].success;
        dst.f[i].fail += src.f[i].fail;
    }
    n = std::min(dst.g.size(), src.g.size());
    for (size_t i = 0; i < n; ++i) {
        dst.g[i].success += src.g[i].success;
        dst.g[i].fail += src.g[i].fail;
    }
}

static StageStatsState stage_stats_delta(const StageStatsState &cur, const StageStatsState &base) {
    StageStatsState delta;
    init_stage_stats(delta, static_cast<int>(std::min(cur.f.size(), base.f.size())));
    size_t n = std::min(cur.f.size(), base.f.size());
    for (size_t i = 0; i < n; ++i) {
        int ds = cur.f[i].success - base.f[i].success;
        int df = cur.f[i].fail - base.f[i].fail;
        delta.f[i].success = (ds > 0) ? ds : 0;
        delta.f[i].fail = (df > 0) ? df : 0;
    }
    n = std::min(cur.g.size(), base.g.size());
    for (size_t i = 0; i < n; ++i) {
        int ds = cur.g[i].success - base.g[i].success;
        int df = cur.g[i].fail - base.g[i].fail;
        delta.g[i].success = (ds > 0) ? ds : 0;
        delta.g[i].fail = (df > 0) ? df : 0;
    }
    return delta;
}

static void print_stage_stats(std::ostream &os, const StageStatsState &stats, char stage, int L2, int width) {
    std::string label = (stage == 'f') ? "f_stats:" : "g_stats:";
    os << label << "\n";
    int idx_width = num_digits_i64(L2 > 0 ? L2 - 1 : 0);
    int s_width = 1;
    int f_width = 1;
    int p_width = 1;
    for (int i = 0; i < L2; ++i) {
        const StageStat &st = stage_stat_at(stats, stage, i);
        s_width = std::max(s_width, num_digits_i64(st.success));
        f_width = std::max(f_width, num_digits_i64(st.fail));
        p_width = std::max(p_width, static_cast<int>(format_phat(get_phat(st)).size()));
    }
    std::string line;
    for (int i = 0; i < L2; ++i) {
        const StageStat &st = stage_stat_at(stats, stage, i);
        std::ostringstream tok;
        tok << stage << std::setw(idx_width) << i
            << " s=" << std::setw(s_width) << st.success
            << " f=" << std::setw(f_width) << st.fail
            << " p=" << pad_left(format_phat(get_phat(st)), p_width);
        std::string token = tok.str();
        if (line.empty()) {
            line = token;
        } else if (static_cast<int>(line.size() + 2 + token.size()) <= width) {
            line += "  " + token;
        } else {
            os << line << "\n";
            line = token;
        }
    }
    if (!line.empty()) {
        os << line << "\n";
    }
}

static void append_stage_stats_lines(std::vector<std::string> &lines, ProgressReporter &pr, char stage) {
    if (!pr.stage_stats || pr.l2 <= 0) return;
    const StageStatsState &stats = *pr.stage_stats;
    int L2 = pr.l2;
    pr.stats_idx_width = std::max(pr.stats_idx_width, num_digits_i64(L2 > 0 ? L2 - 1 : 0));

    lines.push_back(stage == 'f' ? "f_stats:" : "g_stats:");
    std::string line;
    for (int i = 0; i < L2; ++i) {
        const StageStat &st = stage_stat_at(stats, stage, i);
        std::ostringstream tok;
        tok << stage << std::setw(pr.stats_idx_width) << i
            << " s=" << std::setw(pr.stats_s_width) << st.success
            << " f=" << std::setw(pr.stats_f_width) << st.fail
            << " p=" << pad_left(format_phat(get_phat(st)), pr.stats_p_width);
        std::string token = tok.str();
        if (line.empty()) {
            line = token;
        } else if (static_cast<int>(line.size() + 2 + token.size()) <= box_width()) {
            line += "  " + token;
        } else {
            lines.push_back(line);
            line = token;
        }
    }
    if (!line.empty()) {
        lines.push_back(line);
    }
}

struct SearchOptions {
    int attempts = 200000;
    int backtrack_limit = 3;
    bool trace_fail = true;
    bool trace_cycles = false;
    bool enforce_cycles = true;
    bool enforce_psi = false;
    bool verbose = false;
    bool progress = true;
    int report_every = 200;
    int try_report_every = 50;
    double target_fail_prob = 0.01;
    int local_try_base = 1000;
    int local_try_cap = 10000;
    bool save_mtx = false;
    std::vector<double> f_try_mult;
    std::vector<double> g_try_mult;
    double stage_time_limit = 0.0;
};

struct ConstraintStats {
    std::unordered_map<std::string, long long> checks;
    std::unordered_map<std::string, long long> fails;
};

struct SearchStats {
    std::unordered_map<std::string, long long> reject_counts;
    ConstraintStats constraints;
    std::unordered_map<std::string, long long> attempt_fail_counts;
};

static bool load_stage_stats(
    const std::string &path,
    i64 P,
    int J,
    int L,
    int L2,
    StageStatsState &out,
    std::string *err
) {
    std::ifstream in(path);
    if (!in) return false;
    std::string header;
    if (!(in >> header) || header != "apm_g8_mod_learn_v1") {
        if (err) *err = "bad header";
        return false;
    }
    auto read_tag = [&](const char *expected, auto &value) -> bool {
        std::string tag;
        if (!(in >> tag)) return false;
        if (tag != expected) return false;
        return static_cast<bool>(in >> value);
    };
    i64 P_in = 0;
    int J_in = 0;
    int L_in = 0;
    int L2_in = 0;
    if (!read_tag("P", P_in) || !read_tag("J", J_in) || !read_tag("L", L_in) || !read_tag("L2", L2_in)) {
        if (err) *err = "bad header fields";
        return false;
    }
    if (P_in != P || J_in != J || L_in != L || L2_in != L2) {
        if (err) *err = "header mismatch";
        return false;
    }
    init_stage_stats(out, L2);
    std::string tag;
    int idx = 0;
    int succ = 0;
    int fail = 0;
    while (in >> tag >> idx >> succ >> fail) {
        if (idx < 0 || idx >= L2) continue;
        if (tag == "f") {
            out.f[static_cast<size_t>(idx)] = StageStat{succ, fail};
        } else if (tag == "g") {
            out.g[static_cast<size_t>(idx)] = StageStat{succ, fail};
        }
    }
    return true;
}

static bool save_stage_stats(
    const std::string &path,
    i64 P,
    int J,
    int L,
    int L2,
    const StageStatsState &stats
) {
    std::ofstream out(path, std::ios::trunc);
    if (!out) return false;
    out << "apm_g8_mod_learn_v1"
        << " P " << P
        << " J " << J
        << " L " << L
        << " L2 " << L2
        << "\n";
    for (int i = 0; i < L2; ++i) {
        const StageStat &st = (i < static_cast<int>(stats.f.size())) ? stats.f[static_cast<size_t>(i)] : StageStat{};
        out << "f " << i << " " << st.success << " " << st.fail << "\n";
    }
    for (int i = 0; i < L2; ++i) {
        const StageStat &st = (i < static_cast<int>(stats.g.size())) ? stats.g[static_cast<size_t>(i)] : StageStat{};
        out << "g " << i << " " << st.success << " " << st.fail << "\n";
    }
    return true;
}

#if defined(_WIN32)
static int acquire_learn_lock(const std::string &) {
    return 0;
}

static void release_learn_lock(int) {}
#else
static int acquire_learn_lock(const std::string &path) {
    int fd = open(path.c_str(), O_CREAT | O_RDWR, 0666);
    if (fd < 0) return -1;
    if (flock(fd, LOCK_EX) != 0) {
        close(fd);
        return -1;
    }
    return fd;
}

static void release_learn_lock(int fd) {
    if (fd >= 0) {
        flock(fd, LOCK_UN);
        close(fd);
    }
}
#endif

struct LearnSyncContext {
    std::string path;
    i64 P = 0;
    int J = 0;
    int L = 0;
    int L2 = 0;
    StageStatsState last_synced;
    std::chrono::steady_clock::time_point last_sync;
    double interval_sec = 2.0;
    bool enabled = false;
};

static bool sync_learn_stats(LearnSyncContext &ctx, StageStatsState &current, bool force) {
    if (!ctx.enabled || ctx.path.empty()) return false;
    auto now = std::chrono::steady_clock::now();
    if (!force) {
        double since = std::chrono::duration<double>(now - ctx.last_sync).count();
        if (since < ctx.interval_sec) return false;
    }
    if (ctx.last_synced.f.size() != static_cast<size_t>(ctx.L2) ||
        ctx.last_synced.g.size() != static_cast<size_t>(ctx.L2)) {
        init_stage_stats(ctx.last_synced, ctx.L2);
    }
    if (current.f.size() != static_cast<size_t>(ctx.L2) ||
        current.g.size() != static_cast<size_t>(ctx.L2)) {
        init_stage_stats(current, ctx.L2);
    }

    StageStatsState delta = stage_stats_delta(current, ctx.last_synced);
    StageStatsState file_stats;

    std::string lock_path = ctx.path + ".lock";
    int lock_fd = acquire_learn_lock(lock_path);
    if (lock_fd < 0) return false;
    if (!load_stage_stats(ctx.path, ctx.P, ctx.J, ctx.L, ctx.L2, file_stats, nullptr)) {
        file_stats = ctx.last_synced;
    }
    StageStatsState merged = file_stats;
    add_stage_stats(merged, delta);
    bool saved = save_stage_stats(ctx.path, ctx.P, ctx.J, ctx.L, ctx.L2, merged);
    release_learn_lock(lock_fd);

    if (saved) {
        current = merged;
        ctx.last_synced = merged;
        ctx.last_sync = now;
    }
    return saved;
}

template <typename Map>
static void print_reason_stats_to(std::ostream &os, const Map &stats, const std::string &label) {
    os << label;
    auto get_count = [&](const std::string &key) -> long long {
        auto it = stats.find(key);
        if (it == stats.end()) return 0;
        return static_cast<long long>(it->second);
    };
    os << " unit=" << get_count("no_unit");
    os << " nosol=" << get_count("congruence_no_solution");
    os << " merge=" << get_count("congruence_merge_incompatible");
    os << " timeout=" << get_count("stage_timeout");
    os << " noncomm=" << get_count("noncomm_violation");
    os << " HXcyc=" << get_count("HX");
    os << " HZcyc=" << get_count("HZ");
    os << "\n";
}

static void print_reason_stats(const std::unordered_map<std::string, int> &stats, const std::string &label) {
    print_reason_stats_to(std::cerr, stats, label);
}

template <typename Map>
static void accumulate_stats(std::unordered_map<std::string, long long> &dst, const Map &src) {
    for (const auto &kv : src) {
        dst[kv.first] += static_cast<long long>(kv.second);
    }
}

static void constraint_check(ConstraintStats *stats, const char *key) {
    if (!stats) return;
    stats->checks[key] += 1;
}

static void constraint_fail(ConstraintStats *stats, const char *key) {
    if (!stats) return;
    stats->fails[key] += 1;
}

static long long get_constraint_value(const std::unordered_map<std::string, long long> &map, const char *key) {
    auto it = map.find(key);
    if (it == map.end()) return 0;
    return it->second;
}

static void print_constraint_ratios(std::ostream &os, const ConstraintStats &stats) {
    struct Item {
        const char *key;
        const char *label;
    };
    const Item items[] = {
        {"unit", "unit"},
        {"nosol", "nosol"},
        {"merge", "merge"},
        {"noncomm", "noncomm"},
        {"HXcyc", "HXcyc"},
        {"HZcyc", "HZcyc"},
        {"timeout", "timeout"},
        {"psi", "psi"}
    };

    int label_width = static_cast<int>(std::strlen("constraint"));
    int count_width = 1;
    for (const auto &item : items) {
        int len = static_cast<int>(std::strlen(item.label));
        if (len > label_width) label_width = len;
        long long checks = get_constraint_value(stats.checks, item.key);
        long long fails = get_constraint_value(stats.fails, item.key);
        long long pass = checks - fails;
        if (pass < 0) pass = 0;
        count_width = std::max(count_width, num_digits_i64(checks));
        count_width = std::max(count_width, num_digits_i64(fails));
        count_width = std::max(count_width, num_digits_i64(pass));
    }
    int pct_width = 6;
    os << pad_right("constraint", label_width) << " "
       << pad_left("pass%", pct_width) << " "
       << pad_left("fail%", pct_width) << " "
       << pad_left("pass", count_width) << " "
       << pad_left("fail", count_width) << " "
       << pad_left("checks", count_width) << "\n";
    for (const auto &item : items) {
        long long checks = get_constraint_value(stats.checks, item.key);
        long long fails = get_constraint_value(stats.fails, item.key);
        long long pass = checks - fails;
        if (pass < 0) pass = 0;
        std::string pass_pct = (checks > 0)
            ? format_percent(100.0 * static_cast<double>(pass) / static_cast<double>(checks), pct_width)
            : pad_left("n/a", pct_width);
        std::string fail_pct = (checks > 0)
            ? format_percent(100.0 * static_cast<double>(fails) / static_cast<double>(checks), pct_width)
            : pad_left("n/a", pct_width);
        os << pad_right(item.label, label_width) << " "
           << pass_pct << " "
           << fail_pct << " "
           << pad_left(std::to_string(pass), count_width) << " "
           << pad_left(std::to_string(fails), count_width) << " "
           << pad_left(std::to_string(checks), count_width) << "\n";
    }
}

static void print_attempt_outcomes(
    std::ostream &os,
    const std::unordered_map<std::string, long long> &fail_counts,
    long long attempts_done,
    long long failures
) {
    struct Item {
        const char *key;
        const char *label;
    };
    const Item items[] = {
        {"f-stage exhausted", "f_stage_exhausted"},
        {"backtrack limit", "backtrack_limit"},
        {"missing g-state", "missing_g_state"},
        {"missing f-state", "missing_f_state"},
        {"noncomm", "noncomm"},
        {"psi", "psi"}
    };

    long long success = attempts_done - failures;
    if (success < 0) success = 0;
    int label_width = static_cast<int>(std::strlen("outcome"));
    int count_width = num_digits_i64(std::max<long long>(1, attempts_done));
    for (const auto &item : items) {
        label_width = std::max(label_width, static_cast<int>(std::strlen(item.label)));
        long long count = get_constraint_value(fail_counts, item.key);
        count_width = std::max(count_width, num_digits_i64(count));
    }
    count_width = std::max(count_width, num_digits_i64(success));
    int pct_width = 6;

    os << pad_right("outcome", label_width) << " "
       << pad_left("pct", pct_width) << " "
       << pad_left("count", count_width) << "\n";

    auto emit = [&](const std::string &label, long long count) {
        std::string pct = (attempts_done > 0)
            ? format_percent(100.0 * static_cast<double>(count) / static_cast<double>(attempts_done), pct_width)
            : pad_left("n/a", pct_width);
        os << pad_right(label, label_width) << " "
           << pct << " "
           << pad_left(std::to_string(count), count_width) << "\n";
    };

    emit("success", success);

    long long failed_counted = 0;
    for (const auto &item : items) {
        long long count = get_constraint_value(fail_counts, item.key);
        failed_counted += count;
        emit(item.label, count);
    }
    long long unclassified = failures - failed_counted;
    if (unclassified > 0) {
        emit("unclassified", unclassified);
    }
}

static void save_mtx_matrix(const State &st, const std::string &path, bool hz) {
    int L = 2 * st.L2;
    int n_rows = st.J * st.P;
    int n_cols = L * st.P;

    std::ofstream out(path);
    if (!out) {
        std::cerr << "書き込みに失敗しました: " << path << "\n";
        return;
    }
    out << "%%MatrixMarket matrix coordinate integer general\n";
    long long nnz = static_cast<long long>(st.J) * L * st.P;
    out << n_rows << " " << n_cols << " " << nnz << "\n";
    for (int r = 0; r < st.J; ++r) {
        for (int c = 0; c < L; ++c) {
            std::optional<APM> blk = hz ? get_block_affine_HZ(st, r, c) : get_block_affine_HX(st, r, c);
            if (!blk) continue;
            for (i64 x = 0; x < st.P; ++x) {
                i64 y = mod_norm(mul_mod(blk->A, x, st.P) + blk->B, st.P);
                long long row = static_cast<long long>(r) * st.P + x + 1;
                long long col = static_cast<long long>(c) * st.P + y + 1;
                out << row << " " << col << " 1\n";
            }
        }
    }
}

// Main search loop with backtracking. Each attempt builds f_i and g_i
// sequentially; failure at a stage backtracks to the previous stage.
static std::optional<State> search_apm_system_smith(
    i64 P,
    int J,
    int L2,
    const std::vector<std::pair<int, int>> &noncomm_pairs,
    const std::vector<int> &target_zero_r,
    const std::vector<int> &target_nonzero_r,
    std::mt19937_64 &rng,
    const SearchOptions &opt,
    ProgressReporter *progress,
    SearchStats *stats,
    StageStatsState *stage_stats,
    LearnSyncContext *learn_sync
) {
    int dmax = opt.enforce_cycles ? 3 : 0;
    auto commute_req = build_commute_pattern(L2, noncomm_pairs);
    ConstraintStats *constraint_stats = stats ? &stats->constraints : nullptr;

    if (progress) {
        double max_mult = 1.0;
        for (double v : opt.f_try_mult) {
            if (v > max_mult) max_mult = v;
        }
        for (double v : opt.g_try_mult) {
            if (v > max_mult) max_mult = v;
        }
        long long max_local_try = static_cast<long long>(std::ceil(opt.local_try_cap * max_mult));
        if (max_local_try < 1) max_local_try = 1;
        progress->start_run(opt.attempts, max_local_try);
        progress->last_event = "init";
        progress->maybe_report(true);
    }

    StageStatsState local_stage_stats;
    StageStatsState &stage_stat = stage_stats ? *stage_stats : local_stage_stats;
    if (stage_stat.f.size() != static_cast<size_t>(L2) || stage_stat.g.size() != static_cast<size_t>(L2)) {
        init_stage_stats(stage_stat, L2);
    }

    auto maybe_sync_learn = [&](bool force) {
        if (learn_sync) {
            sync_learn_stats(*learn_sync, stage_stat, force);
        }
    };

    if (opt.verbose) {
        if (opt.enforce_cycles) {
            std::cout << "[サイクル判定] 短サイクル: 長さ<=6 を禁止\n";
            std::cout << "[サイクル判定] 8サイクル: 判定しない (恒等/非恒等とも許容)\n";
        } else {
            std::cout << "[サイクル判定] 無効 (可換/非可換条件のみ)\n";
        }
        if (opt.enforce_psi) {
            std::cout << "[Psi判定] 有効\n";
        } else {
            std::cout << "[Psi判定] 無効\n";
        }
        std::cout << "   | ";
        for (int j = 0; j < L2; ++j) {
            if (j) std::cout << " ";
            std::cout << "g" << j;
        }
        std::cout << "\n---+" << std::string(L2 * 3, '-') << "\n";
        for (int i = 0; i < L2; ++i) {
            std::cout << "f" << i << " | ";
            for (int j = 0; j < L2; ++j) {
                std::cout << (commute_req[i][j] ? " ✓ " : " ✗ ");
            }
            std::cout << "\n";
        }
    }

    auto record_stage_stats = [&](const std::unordered_map<std::string, int> &fail_stats,
                                  const std::unordered_map<std::string, int> &cycle_stats) {
        if (!stats) return;
        accumulate_stats(stats->reject_counts, fail_stats);
        accumulate_stats(stats->reject_counts, cycle_stats);
    };

    for (int att = 0; att < opt.attempts; ++att) {
        if (opt.verbose) {
            std::cout << "[試行 " << att << "]\n";
        }
        bool attempt_fail_recorded = false;
        auto record_attempt_failure = [&](const char *reason) {
            if (attempt_fail_recorded) return;
            attempt_fail_recorded = true;
            if (stats) {
                stats->attempt_fail_counts[reason] += 1;
            }
            if (progress) {
                progress->on_attempt_failed(reason);
            }
        };

        State st;
        st.P = P;
        st.J = J;
        st.L2 = L2;
        st.a.assign(L2, 0);
        st.b.assign(L2, 0);
        st.c.assign(L2, 0);
        st.d.assign(L2, 0);
        st.f_set.assign(L2, false);
        st.g_set.assign(L2, false);
        if (progress) {
            progress->update_assignments(st);
            progress->on_attempt_start(att + 1);
        }

        auto prevHX_present = snapshot_present_matrix(st, J, L2, get_block_affine_HX);
        auto prevHZ_present = snapshot_present_matrix(st, J, L2, get_block_affine_HZ);

        int k = 0;
        char stage = 'f';
        int backtracks_used = 0;
        bool ok_attempt = true;

        struct SavedState {
            State st;
            std::vector<std::vector<bool>> hx;
            std::vector<std::vector<bool>> hz;
        };
        std::vector<std::optional<SavedState>> state_before_f(L2);
        std::vector<std::optional<SavedState>> state_before_g(L2);

        while (true) {
            if (k >= L2) break;
            if (backtracks_used > opt.backtrack_limit) {
                record_attempt_failure("backtrack limit");
                ok_attempt = false;
                break;
            }

            if (stage == 'f') {
                state_before_f[k] = SavedState{st, prevHX_present, prevHZ_present};
                StageStat &st_stat = stage_stat_at(stage_stat, 'f', k);
                double phat = get_phat(st_stat);
                int lim_base = local_try_limit_from_phat(phat, opt.target_fail_prob, opt.local_try_base, opt.local_try_cap);
                double mult = 1.0;
                if (k < static_cast<int>(opt.f_try_mult.size())) {
                    mult = opt.f_try_mult[static_cast<size_t>(k)];
                }
                int lim = static_cast<int>(std::ceil(lim_base * mult));
                if (lim < 1) lim = 1;
                if (progress) {
                    progress->on_stage_start('f', k, lim, phat, backtracks_used);
                    if (opt.trace_fail) {
                        static const std::unordered_map<std::string, int> empty_stats;
                        progress->reject_line = make_reject_line(
                            'f',
                            k,
                            empty_stats,
                            empty_stats,
                            &progress->reject_count_width
                        );
                    }
                }
                if (opt.verbose) {
                    std::cout << "  f_" << k << " を選択中 (local_try_limit=" << lim << ", phat~"
                              << format_phat(phat) << ")\n";
                }

                if (opt.stage_time_limit > 0.0) {
                    constraint_check(constraint_stats, "timeout");
                }

                bool success = false;
                std::unordered_map<std::string, int> fail_stats;
                std::unordered_map<std::string, int> cycle_stats;
                auto stage_start = std::chrono::steady_clock::now();
                for (int t = 0; t < lim; ++t) {
                    if (opt.stage_time_limit > 0.0) {
                        double elapsed = std::chrono::duration<double>(
                            std::chrono::steady_clock::now() - stage_start).count();
                        if (elapsed >= opt.stage_time_limit) {
                            constraint_fail(constraint_stats, "timeout");
                            fail_stats["stage_timeout"]++;
                            st_stat.fail++;
                            if (progress) {
                                progress->phat = get_phat(st_stat);
                                progress->last_event = "timeout f_" + std::to_string(k);
                                if (opt.trace_fail) {
                                    progress->reject_line = make_reject_line(
                                        'f',
                                        k,
                                        fail_stats,
                                        cycle_stats,
                                        &progress->reject_count_width
                                    );
                                }
                            }
                            break;
                        }
                    }
                    if (progress) {
                        progress->on_try(t + 1);
                    }
                    std::unordered_map<std::string, int> trace_stats;
                    bool chosen = choose_f_k_smith(k, st, commute_req, rng,
                                                   opt.trace_fail ? &trace_stats : nullptr,
                                                   constraint_stats);
                    if (opt.trace_fail) {
                        for (const auto &kv : trace_stats) {
                            fail_stats[kv.first] += kv.second;
                        }
                    }
                    if (!chosen) {
                        st_stat.fail++;
                        if (progress) {
                            progress->phat = get_phat(st_stat);
                            if (opt.trace_fail) {
                                progress->reject_line = make_reject_line(
                                    'f',
                                    k,
                                    fail_stats,
                                    cycle_stats,
                                    &progress->reject_count_width
                                );
                            }
                        }
                        continue;
                    }

                    bool bad = false;
                    if (opt.enforce_cycles) {
                        auto newHX = newly_activated_edges(st, J, L2, prevHX_present, get_block_affine_HX);
                        auto newHZ = newly_activated_edges(st, J, L2, prevHZ_present, get_block_affine_HZ);
                        int local_dmax = (dmax < 4) ? dmax : 3;
                        if (!newHX.first.empty()) {
                            constraint_check(constraint_stats, "HXcyc");
                            if (violates_cycle_upto_2d_due_to_new_edges(st, J, L2, newHX.first, local_dmax, get_block_affine_HX)) {
                                constraint_fail(constraint_stats, "HXcyc");
                                bad = true;
                                cycle_stats["HX"]++;
                            }
                        }
                        if (!bad && !newHZ.first.empty()) {
                            constraint_check(constraint_stats, "HZcyc");
                            if (violates_cycle_upto_2d_due_to_new_edges(st, J, L2, newHZ.first, local_dmax, get_block_affine_HZ)) {
                                constraint_fail(constraint_stats, "HZcyc");
                                bad = true;
                                cycle_stats["HZ"]++;
                            }
                        }
                        if (!bad) {
                            prevHX_present = std::move(newHX.second);
                            prevHZ_present = std::move(newHZ.second);
                        }
                    }
                    if (bad) {
                        st_stat.fail++;
                        if (progress) {
                            progress->phat = get_phat(st_stat);
                            if (opt.trace_fail) {
                                progress->reject_line = make_reject_line(
                                    'f',
                                    k,
                                    fail_stats,
                                    cycle_stats,
                                    &progress->reject_count_width
                                );
                            }
                        }
                        continue;
                    }
                    st_stat.success++;
                    if (progress) {
                        progress->phat = get_phat(st_stat);
                        progress->update_assignments(st);
                        progress->on_stage_success('f', k);
                    }
                    success = true;
                    if (progress) {
                        progress->last_event = "picked f_" + std::to_string(k);
                        progress->maybe_report(progress->inline_enabled);
                    }
                    if (opt.verbose) {
                        std::cout << "    f_" << k << ": x -> " << st.a[k] << " x + " << st.b[k] << " (mod " << st.P << ")\n";
                    }
                    break;
                }
                record_stage_stats(fail_stats, cycle_stats);
                if (!success) {
                    if (k > 0) {
                        backtracks_used++;
                        if (!state_before_g[k - 1]) {
                            record_attempt_failure("missing g-state");
                            ok_attempt = false;
                            break;
                        }
                        st = state_before_g[k - 1]->st;
                        prevHX_present = state_before_g[k - 1]->hx;
                        prevHZ_present = state_before_g[k - 1]->hz;
                        if (progress) {
                            progress->update_assignments(st);
                            progress->on_backtrack(backtracks_used, "g_" + std::to_string(k - 1));
                        }
                        k -= 1;
                        stage = 'g';
                        continue;
                    }
                    record_attempt_failure("f-stage exhausted");
                    ok_attempt = false;
                    break;
                }
                state_before_g[k] = SavedState{st, prevHX_present, prevHZ_present};
                stage = 'g';
                continue;
            }

            if (stage == 'g') {
                StageStat &st_stat = stage_stat_at(stage_stat, 'g', k);
                double phat = get_phat(st_stat);
                int lim_base = local_try_limit_from_phat(phat, opt.target_fail_prob, opt.local_try_base, opt.local_try_cap);
                double mult = 1.0;
                if (k < static_cast<int>(opt.g_try_mult.size())) {
                    mult = opt.g_try_mult[static_cast<size_t>(k)];
                }
                int lim = static_cast<int>(std::ceil(lim_base * mult));
                if (lim < 1) lim = 1;
                if (progress) {
                    progress->on_stage_start('g', k, lim, phat, backtracks_used);
                    if (opt.trace_fail) {
                        static const std::unordered_map<std::string, int> empty_stats;
                        progress->reject_line = make_reject_line(
                            'g',
                            k,
                            empty_stats,
                            empty_stats,
                            &progress->reject_count_width
                        );
                    }
                }
                if (opt.verbose) {
                    std::cout << "  g_" << k << " を選択中 (local_try_limit=" << lim << ", phat~"
                              << format_phat(phat) << ")\n";
                }

                if (opt.stage_time_limit > 0.0) {
                    constraint_check(constraint_stats, "timeout");
                }

                bool success = false;
                std::unordered_map<std::string, int> fail_stats;
                std::unordered_map<std::string, int> cycle_stats;
                auto stage_start = std::chrono::steady_clock::now();
                for (int t = 0; t < lim; ++t) {
                    if (opt.stage_time_limit > 0.0) {
                        double elapsed = std::chrono::duration<double>(
                            std::chrono::steady_clock::now() - stage_start).count();
                        if (elapsed >= opt.stage_time_limit) {
                            constraint_fail(constraint_stats, "timeout");
                            fail_stats["stage_timeout"]++;
                            st_stat.fail++;
                            if (progress) {
                                progress->phat = get_phat(st_stat);
                                progress->last_event = "timeout g_" + std::to_string(k);
                                if (opt.trace_fail) {
                                    progress->reject_line = make_reject_line(
                                        'g',
                                        k,
                                        fail_stats,
                                        cycle_stats,
                                        &progress->reject_count_width
                                    );
                                }
                            }
                            break;
                        }
                    }
                    if (progress) {
                        progress->on_try(t + 1);
                    }
                    std::unordered_map<std::string, int> trace_stats;
                    bool chosen = choose_g_k_smith(k, st, commute_req, rng,
                                                   opt.trace_fail ? &trace_stats : nullptr,
                                                   constraint_stats);
                    if (opt.trace_fail) {
                        for (const auto &kv : trace_stats) {
                            fail_stats[kv.first] += kv.second;
                        }
                    }
                    if (!chosen) {
                        st_stat.fail++;
                        if (progress) {
                            progress->phat = get_phat(st_stat);
                            if (opt.trace_fail) {
                                progress->reject_line = make_reject_line(
                                    'g',
                                    k,
                                    fail_stats,
                                    cycle_stats,
                                    &progress->reject_count_width
                                );
                            }
                        }
                        continue;
                    }

                    bool bad = false;
                    if (opt.enforce_cycles) {
                        auto newHX = newly_activated_edges(st, J, L2, prevHX_present, get_block_affine_HX);
                        auto newHZ = newly_activated_edges(st, J, L2, prevHZ_present, get_block_affine_HZ);
                        int local_dmax = (dmax < 4) ? dmax : 3;
                        if (!newHX.first.empty()) {
                            constraint_check(constraint_stats, "HXcyc");
                            if (violates_cycle_upto_2d_due_to_new_edges(st, J, L2, newHX.first, local_dmax, get_block_affine_HX)) {
                                constraint_fail(constraint_stats, "HXcyc");
                                bad = true;
                                cycle_stats["HX"]++;
                            }
                        }
                        if (!bad && !newHZ.first.empty()) {
                            constraint_check(constraint_stats, "HZcyc");
                            if (violates_cycle_upto_2d_due_to_new_edges(st, J, L2, newHZ.first, local_dmax, get_block_affine_HZ)) {
                                constraint_fail(constraint_stats, "HZcyc");
                                bad = true;
                                cycle_stats["HZ"]++;
                            }
                        }
                        if (!bad) {
                            prevHX_present = std::move(newHX.second);
                            prevHZ_present = std::move(newHZ.second);
                        }
                    }
                    if (bad) {
                        st_stat.fail++;
                        if (progress) {
                            progress->phat = get_phat(st_stat);
                            if (opt.trace_fail) {
                                progress->reject_line = make_reject_line(
                                    'g',
                                    k,
                                    fail_stats,
                                    cycle_stats,
                                    &progress->reject_count_width
                                );
                            }
                        }
                        continue;
                    }
                    st_stat.success++;
                    if (progress) {
                        progress->phat = get_phat(st_stat);
                        progress->update_assignments(st);
                        progress->on_stage_success('g', k);
                    }
                    success = true;
                    if (progress) {
                        progress->last_event = "picked g_" + std::to_string(k);
                        progress->maybe_report(progress->inline_enabled);
                    }
                    if (opt.verbose) {
                        std::cout << "    g_" << k << ": x -> " << st.c[k] << " x + " << st.d[k] << " (mod " << st.P << ")\n";
                    }
                    break;
                }
                record_stage_stats(fail_stats, cycle_stats);
                if (!success) {
                    backtracks_used++;
                    if (!state_before_f[k]) {
                        record_attempt_failure("missing f-state");
                        ok_attempt = false;
                        break;
                    }
                    st = state_before_f[k]->st;
                    prevHX_present = state_before_f[k]->hx;
                    prevHZ_present = state_before_f[k]->hz;
                    if (progress) {
                        progress->update_assignments(st);
                        progress->on_backtrack(backtracks_used, "f_" + std::to_string(k));
                    }
                    stage = 'f';
                    continue;
                }
                k += 1;
                stage = 'f';
            }
        }

        if (!ok_attempt) {
            if (!attempt_fail_recorded) {
                record_attempt_failure("backtrack limit");
            }
            maybe_sync_learn(false);
            continue;
        }

        bool noncomm_ok = true;
        for (const auto &p : noncomm_pairs) {
            if (commute_condition_residual(st.P, st.a[p.first], st.b[p.first], st.c[p.second], st.d[p.second]) == 0) {
                noncomm_ok = false;
                break;
            }
        }
        if (!noncomm_ok) {
            record_attempt_failure("noncomm");
            maybe_sync_learn(false);
            continue;
        }

        if (opt.enforce_psi) {
            constraint_check(constraint_stats, "psi");
            if (!psi_pattern_ok_general(st, target_zero_r, target_nonzero_r, opt.verbose)) {
                constraint_fail(constraint_stats, "psi");
                record_attempt_failure("psi");
                maybe_sync_learn(false);
                continue;
            }
        }

        if (progress) {
            progress->on_solution_found();
        }
        maybe_sync_learn(true);
        return st;
    }
    return std::nullopt;
}

static const char *onoff(bool v) {
    return v ? "on" : "off";
}

static std::string format_pairs_list(const std::vector<std::pair<int, int>> &pairs) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < pairs.size(); ++i) {
        if (i) oss << " ";
        oss << "(" << pairs[i].first << "," << pairs[i].second << ")";
    }
    oss << "]";
    return oss.str();
}

static void print_usage(const char *prog) {
    std::cerr << "Usage: " << prog << " --P N --J N --L N --noncomm i,j;u,v\n"
              << "       [--seed N] [--attempts N] [--report-every N]\n"
              << "       [--f-try-mult LIST] [--g-try-mult LIST]\n"
              << "       [--stage-time-limit SEC]\n"
              << "       [--no-progress] [--verbose] [--quiet]\n"
              << "       [--trace-fail 0|1] [--backtrack-limit N] [--trace-cycles]\n"
              << "       [--check-cycles] [--no-check-cycles] [--check-psi]\n"
              << "       [--save-mtx]\n";
}

} // namespace

int main(int argc, char **argv) {
    i64 P = 0;
    int J = 0;
    int L = 0;
    bool p_provided = false;
    bool j_provided = false;
    bool l_provided = false;
    unsigned long long seed = 101;
    bool seed_provided = false;
    SearchOptions opt;
    bool quiet = false;
    std::string noncomm_str;
    bool noncomm_override = false;
    std::string f_try_mult_str;
    std::string g_try_mult_str;
    bool f_try_mult_set = false;
    bool g_try_mult_set = false;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--P" && i + 1 < argc) {
            P = std::stoll(argv[++i]);
            p_provided = true;
        } else if (arg == "--J" && i + 1 < argc) {
            J = std::stoi(argv[++i]);
            j_provided = true;
        } else if (arg == "--L" && i + 1 < argc) {
            L = std::stoi(argv[++i]);
            l_provided = true;
        } else if (arg == "--seed" && i + 1 < argc) {
            seed = std::stoull(argv[++i]);
            seed_provided = true;
        } else if (arg == "--attempts" && i + 1 < argc) {
            opt.attempts = std::stoi(argv[++i]);
        } else if (arg == "--report-every" && i + 1 < argc) {
            opt.report_every = std::stoi(argv[++i]);
        } else if (arg == "--f-try-mult" && i + 1 < argc) {
            f_try_mult_str = argv[++i];
            f_try_mult_set = true;
        } else if (arg == "--g-try-mult" && i + 1 < argc) {
            g_try_mult_str = argv[++i];
            g_try_mult_set = true;
        } else if (arg == "--stage-time-limit" && i + 1 < argc) {
            opt.stage_time_limit = std::stod(argv[++i]);
        } else if (arg == "--trace-fail" && i + 1 < argc) {
            opt.trace_fail = std::stoi(argv[++i]) != 0;
        } else if (arg == "--no-progress") {
            opt.progress = false;
        } else if (arg == "--trace-cycles") {
            opt.trace_cycles = true;
        } else if (arg == "--verbose") {
            opt.verbose = true;
        } else if (arg == "--check-cycles") {
            opt.enforce_cycles = true;
        } else if (arg == "--no-check-cycles") {
            opt.enforce_cycles = false;
        } else if (arg == "--check-psi") {
            opt.enforce_psi = true;
        } else if (arg == "--noncomm" && i + 1 < argc) {
            if (!noncomm_str.empty()) noncomm_str += ";";
            noncomm_str += argv[++i];
            noncomm_override = true;
        } else if (arg == "--backtrack-limit" && i + 1 < argc) {
            opt.backtrack_limit = std::stoi(argv[++i]);
        } else if (arg == "--save-mtx") {
            opt.save_mtx = true;
        } else if (arg == "--quiet") {
            quiet = true;
            opt.verbose = false;
            opt.progress = false;
            opt.trace_fail = false;
        } else if (arg == "--help" || arg == "-h") {
            print_usage(argv[0]);
            return 0;
        } else {
            print_usage(argv[0]);
            return 1;
        }
    }

    if (!p_provided || !j_provided || !l_provided || !noncomm_override) {
        print_usage(argv[0]);
        std::cerr << "Missing required arguments: --P --J --L --noncomm\n";
        return 1;
    }

    if (P <= 0) {
        std::cerr << "P must be positive\n";
        return 1;
    }
    if (J <= 0) {
        std::cerr << "J must be positive\n";
        return 1;
    }
    if (L <= 0 || (L % 2) != 0) {
        std::cerr << "L must be positive and even\n";
        return 1;
    }

    if (opt.report_every <= 0) {
        opt.progress = false;
    }
    if (opt.stage_time_limit < 0.0) {
        std::cerr << "stage-time-limit must be >= 0\n";
        return 1;
    }

    if (!seed_provided) {
        auto now = std::chrono::high_resolution_clock::now().time_since_epoch();
        seed = static_cast<unsigned long long>(
            std::chrono::duration_cast<std::chrono::nanoseconds>(now).count());
    }

    std::mt19937_64 rng(seed);

    int L2 = L / 2;
    if (J > L2) {
        std::cerr << "J must be <= L/2\n";
        return 1;
    }
    std::vector<std::pair<int, int>> noncomm_pairs;
    if (noncomm_override) {
        if (!parse_noncomm_pairs_arg(noncomm_str, noncomm_pairs)) {
            std::cerr << "非可換ペアの形式が不正です: " << noncomm_str << "\n";
            return 1;
        }
    }
    if (!validate_noncomm_pairs(noncomm_pairs, L2)) {
        std::cerr << "非可換ペアが範囲外です (0.." << (L2 - 1) << ")\n";
        return 1;
    }
    {
        std::vector<double> tmp;
        if (f_try_mult_set) {
            if (!parse_double_list_arg(f_try_mult_str, tmp)) {
                std::cerr << "f-try-mult format is invalid: " << f_try_mult_str << "\n";
                return 1;
            }
        }
        if (!expand_multiplier_list(tmp, L2, opt.f_try_mult)) {
            std::cerr << "f-try-mult must have length 1 or L2\n";
            return 1;
        }
    }
    {
        std::vector<double> tmp;
        if (g_try_mult_set) {
            if (!parse_double_list_arg(g_try_mult_str, tmp)) {
                std::cerr << "g-try-mult format is invalid: " << g_try_mult_str << "\n";
                return 1;
            }
        }
        if (!expand_multiplier_list(tmp, L2, opt.g_try_mult)) {
            std::cerr << "g-try-mult must have length 1 or L2\n";
            return 1;
        }
    }
    // Delta and Gamma per the paper: Delta controls active orthogonality,
    // Gamma indicates which (i,j) pairs contribute to Psi_r for r in Delta.
    auto delta = compute_delta(J, L2);
    std::vector<int> target_zero_r = delta;
    std::vector<int> target_nonzero_r;
    {
        std::vector<bool> in_delta(static_cast<size_t>(L2), false);
        for (int r : delta) {
            if (0 <= r && r < L2) {
                in_delta[static_cast<size_t>(r)] = true;
            }
        }
        for (int r = 0; r < L2; ++r) {
            if (!in_delta[static_cast<size_t>(r)]) {
                target_nonzero_r.push_back(r);
            }
        }
    }
    auto gamma = compute_gamma(delta, L2);
    auto commute_req = build_commute_pattern(L2, noncomm_pairs);

    update_box_width_from_terminal();
    bool progress_output = opt.progress && !opt.verbose && !quiet;
    g_inline_progress_enabled = progress_output && is_tty_stdout();
    ProgressReporter progress;
    progress.enabled = progress_output;
    progress.inline_enabled = g_inline_progress_enabled;
    progress.report_every = opt.report_every;
    progress.try_report_every = opt.try_report_every;
    progress.backtrack_limit = opt.backtrack_limit;
    SearchStats stats;
    StageStatsState learn_stage_stats;
    LearnSyncContext learn_sync;
    bool learn_loaded = false;
    std::string learn_path = "learn_P" + std::to_string(P) + "_J" + std::to_string(J) + "_L" + std::to_string(L) + ".txt";
    {
        std::string err;
        if (load_stage_stats(learn_path, P, J, L, L2, learn_stage_stats, &err)) {
            learn_loaded = true;
        } else {
            init_stage_stats(learn_stage_stats, L2);
            if (!err.empty() && !quiet) {
                std::cerr << "learn: " << err << " (" << learn_path << ")\n";
            }
        }
    }
    progress.stage_stats = &learn_stage_stats;
    learn_sync.enabled = true;
    learn_sync.path = learn_path;
    learn_sync.P = P;
    learn_sync.J = J;
    learn_sync.L = L;
    learn_sync.L2 = L2;
    learn_sync.last_synced = learn_stage_stats;
    learn_sync.last_sync = std::chrono::steady_clock::now();
    learn_sync.interval_sec = 2.0;

    if (!quiet) {
        print_stdout_header("APM G8 MOD Search");
        print_stdout_section("Input");
        std::vector<std::pair<std::string, std::string>> items = {
            {"P", std::to_string(P)},
            {"J", std::to_string(J)},
            {"L", std::to_string(L)},
            {"L2", std::to_string(L2)},
            {"attempts", std::to_string(opt.attempts)},
            {"seed", std::to_string(seed)},
            {"backtrack_limit", std::to_string(opt.backtrack_limit)},
            {"cycles", onoff(opt.enforce_cycles)},
            {"psi", onoff(opt.enforce_psi)},
            {"progress", onoff(progress_output)},
            {"report_every", std::to_string(opt.report_every)}
        };
        items.push_back({"stage_time_limit", format_double_compact(opt.stage_time_limit)});
        if (opt.verbose) items.push_back({"verbose", "on"});
        if (opt.trace_fail) items.push_back({"trace_fail", "on"});
        if (opt.trace_cycles) items.push_back({"trace_cycles", "on"});
        print_kv_compact(std::cout, items, static_cast<size_t>(box_width()));
        std::cout << "noncomm=" << format_pairs_list(noncomm_pairs) << "\n";
        std::cout << "noncomm_tag=" << noncomm_pairs_tag(noncomm_pairs) << "\n";
        std::cout << "f_try_mult=" << format_double_list(opt.f_try_mult) << "\n";
        std::cout << "g_try_mult=" << format_double_list(opt.g_try_mult) << "\n";
        std::cout << "learn_file=" << learn_path << " loaded=" << onoff(learn_loaded) << "\n";
        print_stdout_section("Learning");
        print_stage_stats(std::cout, learn_stage_stats, 'f', L2, box_width());
        print_stage_stats(std::cout, learn_stage_stats, 'g', L2, box_width());
        std::cout << "learn_sync_interval=" << format_double_compact(learn_sync.interval_sec) << "s\n";
        print_stdout_section("Theory");
        std::vector<std::string> theory_lines = {
            "Bandit view: each stage (f_k or g_k) is an arm with an unknown success rate.",
            "phat=(success+1)/(success+fail+2) is the Beta(1,1) posterior mean used to size local_try_limit.",
            "Delta=" + format_int_set(delta) + " (active differences r=(k-i) mod L2, i,k in [0,J-1]).",
            "Gamma=" + format_pair_set(gamma) + " where (i+j) mod L2 in Delta."
        };
        print_wrapped_lines(std::cout, theory_lines);
        print_stdout_section("Constraints");
        std::vector<std::string> constraint_lines = {
            "Goal: choose affine maps f_i(x)=a_i x + b_i (mod P), g_j(x)=c_j x + d_j (mod P).",
            "Unit constraint: gcd(a_i,P)=1 and gcd(c_j,P)=1.",
            "Commutation (Gamma/C pairs): commute_condition_residual(P,a_i,b_i,c_j,d_j)=0.",
            "Noncomm (NC pairs): commute_condition_residual(P,a_i,b_i,c_j,d_j)!=0.",
            "If --check-cycles: reject if HX/HZ create cycles length<=6 (dmax=3).",
            "If --check-psi: require Psi_r=0 for r in Delta and Psi_r!=0 for r not in Delta."
        };
        print_wrapped_lines(std::cout, constraint_lines);
        print_stdout_section("Technique");
        std::vector<std::string> technique_lines = {
            "Stage-wise random search with backtracking: choose f_k, then g_k.",
            "For f_k: pick unit a_k, derive linear congruences for b_k from commuting g_j:",
            "  (c_j-1)*b_k == d_j*(a_k-1) (mod P), one per required pair.",
            "Merge congruences with CRT-style merge; if inconsistent, reject and resample.",
            "Pick b_k from the solution class, then check noncomm constraints with known g_j.",
            "For g_k: symmetric with (a_i-1)*d_k == b_i*(c_k-1) (mod P)."
        };
        print_wrapped_lines(std::cout, technique_lines);
        print_stdout_section("Reject Legend");
        std::vector<std::string> legend_lines = {
            "unit=a_i/c_j not coprime to P, nosol=congruence has no solution, "
            "merge=congruence merge inconsistent, timeout=stage time limit hit, "
            "noncomm=noncomm pair commuted, HXcyc/HZcyc=short cycle (length<=6) detected.",
            "Counts: progress line shows rejections within the current stage; Reject Stats shows totals."
        };
        print_wrapped_lines(std::cout, legend_lines);
        print_stdout_section("Gamma Table");
        print_gamma_table(delta, L2);
        print_stdout_section("Commutation");
        print_commutation_table(commute_req);
        print_stdout_section("Search");
    }

    auto res = search_apm_system_smith(P, J, L2, noncomm_pairs, target_zero_r, target_nonzero_r,
                                       rng, opt, &progress, &stats, &learn_stage_stats, &learn_sync);
    finish_progress_inline();
    bool learn_saved = sync_learn_stats(learn_sync, learn_stage_stats, true);
    if (!res) {
        if (!quiet) {
            print_stdout_section("Result");
            std::vector<std::pair<std::string, std::string>> items = {
                {"status", "not_found"},
                {"attempts", std::to_string(progress.attempts_done)},
                {"failures", std::to_string(progress.failures)},
                {"elapsed", format_duration(progress.elapsed_seconds())}
            };
            print_kv_compact(std::cout, items, static_cast<size_t>(box_width()));
            if (opt.trace_fail && !stats.reject_counts.empty()) {
                print_stdout_section("Reject Stats");
                print_reason_stats_to(std::cout, stats.reject_counts, "total_rejects:");
            }
            if (!stats.attempt_fail_counts.empty()) {
                print_stdout_section("Attempt Outcomes");
                print_attempt_outcomes(std::cout, stats.attempt_fail_counts,
                                       progress.attempts_done, progress.failures);
            }
            if (!stats.constraints.checks.empty()) {
                print_stdout_section("Constraint Ratios");
                print_constraint_ratios(std::cout, stats.constraints);
            }
            std::cout << "learn_saved=" << onoff(learn_saved) << "\n";
        }
        std::cerr << "試行回数内では見つかりませんでした。\n";
        return 1;
    }

    const State &st = *res;
    int dmax = opt.enforce_cycles ? 3 : 0;
    std::string nc_tag = noncomm_pairs_tag(noncomm_pairs);
    std::string txtname = "H_P" + std::to_string(P) + "_J" + std::to_string(J) + "_L" + std::to_string(L) +
                          "_dmax" + std::to_string(dmax) + "_" + nc_tag + "_seed" + std::to_string(seed) + ".txt";
    std::ofstream out(txtname);
    if (!out) {
        std::cerr << "書き込みに失敗しました: " << txtname << "\n";
        return 1;
    }
    out << P << " " << J << " " << L << "\n";
    out << seed << "\n";
    for (int i = 0; i < L2; ++i) {
        if (i) out << " ";
        out << mod_norm(st.a[i], P);
    }
    out << "\n";
    for (int i = 0; i < L2; ++i) {
        if (i) out << " ";
        out << mod_norm(st.b[i], P);
    }
    out << "\n";
    for (int i = 0; i < L2; ++i) {
        if (i) out << " ";
        out << mod_norm(st.c[i], P);
    }
    out << "\n";
    for (int i = 0; i < L2; ++i) {
        if (i) out << " ";
        out << mod_norm(st.d[i], P);
    }
    out << "\n";
    out.close();
    if (opt.save_mtx) {
        save_mtx_matrix(st, "HX.mtx", false);
        save_mtx_matrix(st, "HZ.mtx", true);
    }

    if (!quiet) {
        print_stdout_section("Result");
        std::vector<std::pair<std::string, std::string>> items = {
            {"status", "found"},
            {"attempts", std::to_string(progress.attempts_done)},
            {"failures", std::to_string(progress.failures)},
            {"elapsed", format_duration(progress.elapsed_seconds())}
        };
        print_kv_compact(std::cout, items, static_cast<size_t>(box_width()));
        if (opt.trace_fail && !stats.reject_counts.empty()) {
            print_stdout_section("Reject Stats");
            print_reason_stats_to(std::cout, stats.reject_counts, "total_rejects:");
        }
        if (!stats.attempt_fail_counts.empty()) {
            print_stdout_section("Attempt Outcomes");
            print_attempt_outcomes(std::cout, stats.attempt_fail_counts,
                                   progress.attempts_done, progress.failures);
        }
        if (!stats.constraints.checks.empty()) {
            print_stdout_section("Constraint Ratios");
            print_constraint_ratios(std::cout, stats.constraints);
        }
        std::cout << "learn_saved=" << onoff(learn_saved) << "\n";

        print_stdout_section("Lmin");
        std::string lmin_str = "n/a";
        if (L2 > 3 && st.f_set.size() > 0 && st.g_set.size() > 3 && st.f_set[0] && st.g_set[3]) {
            auto lmin = compute_lmin(P, st.a[0], st.b[0], st.c[3], st.d[3]);
            lmin_str = lmin ? std::to_string(*lmin) : "n/a (commutes)";
        } else {
            lmin_str = "n/a (requires f0,g3)";
        }
        print_kv_compact(std::cout,
                         {{"pair", "(f0,g3)"}, {"lmin", lmin_str}},
                         static_cast<size_t>(box_width()));

        // Psi_3 metrics: estimate code distances and logical operator weights
        // from nullspaces of Psi_3 and Psi_3^T (CSS pair Hx=Psi_3, Hz=Psi_3^T).
        print_stdout_section("Psi_3 Metrics");
        constexpr int kPsiSamples = 2000;
        constexpr int kPsiMaxComb = 6;
        bool psi_metrics_ready = false;
        std::string psi3_d = "n/a";
        std::string psi3t_d = "n/a";
        std::string logical_z = "n/a";
        std::string logical_x = "n/a";
        Candidate best_psi;
        Candidate best_psi_t;
        if (L2 > 3) {
            PsiMatrix psi3 = build_psi_matrix_affine(st, 3);
            if (psi3.n > 0) {
                RowBasis basis_psi(psi3.n);
                RowBasis basis_psi_t(psi3.n);
                for (const auto &row : psi3.rows) {
                    basis_psi.add_row(row);
                }
                for (const auto &row : psi3.cols) {
                    basis_psi_t.add_row(row);
                }
                NullspaceBasis ns_psi = compute_nullspace_basis(psi3.rows, psi3.n);
                NullspaceBasis ns_psi_t = compute_nullspace_basis(psi3.cols, psi3.n);
                best_psi = find_best_candidate(ns_psi, nullptr, kPsiSamples, kPsiMaxComb, rng);
                best_psi_t = find_best_candidate(ns_psi_t, nullptr, kPsiSamples, kPsiMaxComb, rng);
                Candidate best_logical_z = find_best_candidate(ns_psi, &basis_psi_t, kPsiSamples, kPsiMaxComb, rng);
                Candidate best_logical_x = find_best_candidate(ns_psi_t, &basis_psi, kPsiSamples, kPsiMaxComb, rng);

                bool psi_w1 = has_weight1(psi3.cols);
                bool psi_w2 = has_weight2(psi3.cols);
                bool psi_t_w1 = has_weight1(psi3.rows);
                bool psi_t_w2 = has_weight2(psi3.rows);
                psi3_d = format_distance_result(psi_w1, psi_w2, best_psi);
                psi3t_d = format_distance_result(psi_t_w1, psi_t_w2, best_psi_t);
                logical_z = format_logical_result(best_logical_z, "Z");
                logical_x = format_logical_result(best_logical_x, "X");
                psi_metrics_ready = true;
            } else {
                psi3_d = "n/a (Psi_3 unavailable)";
                psi3t_d = "n/a (Psi_3 unavailable)";
                logical_z = "n/a (Psi_3 unavailable)";
                logical_x = "n/a (Psi_3 unavailable)";
            }
        } else {
            psi3_d = "n/a (L2 <= 3)";
            psi3t_d = "n/a (L2 <= 3)";
            logical_z = "n/a (L2 <= 3)";
            logical_x = "n/a (L2 <= 3)";
        }
        std::vector<std::pair<std::string, std::string>> psi_items = {
            {"Psi_3 d", psi3_d},
            {"Psi_3^T d", psi3t_d},
            {"logical Z (Psi_3)", logical_z},
            {"logical X (Psi_3^T)", logical_x}
        };
        print_kv_compact(std::cout, psi_items, static_cast<size_t>(box_width()));
        if (psi_metrics_ready) {
            std::cout << "note=upper bounds from nullspace basis + random combos "
                      << "(samples=" << kPsiSamples << ", max_comb=" << kPsiMaxComb << ")\n";
        }

        print_stdout_section("Psi_3 Latent Operators");
        if (psi_metrics_ready && J == 3 && L2 == 6 && best_psi.valid() && best_psi_t.valid()) {
            int latent_rows = L2 - J;
            int block_idx = 0;
            int latent_row = J + block_idx;
            BitVec u = build_latent_block_vector(best_psi_t.vec, block_idx, static_cast<int>(P), latent_rows);
            BitVec v = build_latent_block_vector(best_psi.vec, block_idx, static_cast<int>(P), latent_rows);
            BitVec x = multiply_latent_matrix(st, u, true);
            BitVec z = multiply_latent_matrix(st, v, false);
            int x_w = popcount_bits(x);
            int z_w = popcount_bits(z);
            std::vector<std::pair<std::string, std::string>> latent_items = {
                {"u_source", "Ker(Psi_3^T)"},
                {"v_source", "Ker(Psi_3)"},
                {"latent_row", std::to_string(latent_row)},
                {"x_weight", std::to_string(x_w)},
                {"z_weight", std::to_string(z_w)}
            };
            print_kv_compact(std::cout, latent_items, static_cast<size_t>(box_width()));
            std::cout << "x_support=" << format_support_pairs(x, static_cast<int>(P), 2 * L2, 24) << "\n";
            std::cout << "z_support=" << format_support_pairs(z, static_cast<int>(P), 2 * L2, 24) << "\n";
            std::cout << "note=latent_row selects deleted row index J..L2-1 (block 0 shown)\n";
        } else {
            std::string reason = "n/a";
            if (!(J == 3 && L2 == 6)) {
                reason = "n/a (requires J=3, L2=6)";
            } else if (!psi_metrics_ready) {
                reason = "n/a (Psi_3 unavailable)";
            } else if (!best_psi.valid() || !best_psi_t.valid()) {
                reason = "n/a (no nonzero kernel vector found)";
            }
            std::vector<std::pair<std::string, std::string>> latent_items = {
                {"x", reason},
                {"z", reason}
            };
            print_kv_compact(std::cout, latent_items, static_cast<size_t>(box_width()));
        }

        print_stdout_section("Output");
        std::cout << "params=" << txtname << "\n";
        if (opt.save_mtx) {
            std::cout << "mtx=HX.mtx HZ.mtx\n";
        }
    } else {
        std::cout << "params=" << txtname << "\n";
        if (opt.save_mtx) {
            std::cout << "mtx=HX.mtx HZ.mtx\n";
        }
    }

    return 0;
}
