# APM G8 MOD Search

This program searches for affine maps f_i(x)=a_i x + b_i (mod P) and
g_j(x)=c_j x + d_j (mod P) that satisfy commutation, noncommutation, and
optional cycle/psi constraints for the APM construction.
It is an implementation of the code construction method described in
https://arxiv.org/abs/2601.08824.

## Clone

```
git clone https://github.com/kasaikenta/construct_apm_css_code.git
cd construct_apm_css_code
```

## Build

```
c++ -std=c++17 -O2 -o apm_g8_mod apm_g8_mod.cpp
```

Note: You may see a linker warning about `/opt/local/lib`; it is harmless
if the build succeeds.

## Required arguments

- `--P N` modulus P (positive)
- `--J N` active block rows
- `--L N` total block columns (must be even)
- `--noncomm "i,j;u,v"` noncommuting pairs, 0-based, `;` separated

Constraints: `J <= L/2`, `L` is even, `P > 0`.

Example:

```
./apm_g8_mod --P 768 --J 3 --L 12 --noncomm "0,3;1,2"
```

## Optional try multipliers

You can scale the number of trials per stage with:

- `--f-try-mult LIST` for `f_i` stages
- `--g-try-mult LIST` for `g_j` stages

`LIST` is a comma-separated list of positive numbers. If it has length 1,
the value is applied to all indices; if it has length `L/2`, it is applied
per index.

Example:

```
./apm_g8_mod --P 768 --J 3 --L 12 --noncomm "0,3;1,2" \
  --f-try-mult "2,2,1,1,1,1" --g-try-mult "1,1,1,1,2,2"
```

## Optional stage time limit

Use `--stage-time-limit SEC` to cap the time spent on each stage (`f_k` or `g_k`).
This is a per-stage wall-clock limit (seconds) applied uniformly to all indices.

Example:

```
./apm_g8_mod --P 768 --J 3 --L 12 --noncomm "0,3;1,2" --stage-time-limit 0.1
```

## Output

On success it writes a parameter file:

```
H_P{P}_J{J}_L{L}_dmax{dmax}_{nc_tag}_seed{seed}.txt
```

With `--save-mtx`, it also writes `HX.mtx` and `HZ.mtx`.

## Psi_3 distance metrics

After a solution is found, the program builds `Psi_3` and `Psi_3^T` and reports:

- classical minimum distance of `Psi_3` and `Psi_3^T` (as parity checks)
- minimum logical `Z`/`X` weights for the CSS pair `Hx=Psi_3`, `Hz=Psi_3^T`

Distances are reported as upper bounds from a nullspace basis plus random
combinations (samples=2000, max_comb=6). If a weight-1 or weight-2 codeword
is detected (zero/duplicate columns), the distance is exact.

## Constraints (what is searched)

- Unit constraint: `gcd(a_i,P)=1` and `gcd(c_j,P)=1`.
- Commutation (Gamma/C pairs): `commute_condition_residual(P,a_i,b_i,c_j,d_j)=0`.
- Noncomm (NC pairs): `commute_condition_residual(P,a_i,b_i,c_j,d_j)!=0`.
- If `--check-cycles`: reject if HX/HZ create cycles of length <= 6.
- If `--check-psi`: require `Psi_r=0` for `r in Delta` and `Psi_r!=0` for `r not in Delta`.

Delta and Gamma follow the paper definition:

- `Delta = { (k-i) mod L2 | i,k in [0,J-1] }`
- `Gamma = { (i,j) | (i+j) mod L2 in Delta }`

The program prints Delta, Gamma (set and table), and the commutation table.

## Theory (short summary)

The APM construction uses affine permutation blocks over Z_P:

- F_i corresponds to f_i(x)=a_i x + b_i (mod P)
- G_j corresponds to g_j(x)=c_j x + d_j (mod P)

Two affine maps commute if:

```
d*(a-1) == b*(c-1) (mod P)
```

This is derived from f(g(x))=g(f(x)). The program enforces commutation on
Gamma pairs and noncommutation on explicit NC pairs.

Delta and Gamma:

- Delta is the set of active differences r=(k-i) mod L2 for active rows.
- Gamma is the set of (i,j) pairs that contribute to Psi_r for r in Delta.

Psi_r is built from the sum of products F_u G_{r-u} and G_{r-u} F_u.
Active orthogonality requires Psi_r=0 for r in Delta, while at least one
Psi_r must be nonzero for r not in Delta (when --check-psi is enabled).

## Search technique (high level)

The search is stage-wise with backtracking and uses algebraic congruences:

- For each f_k, choose a unit slope a_k and solve a set of linear congruences
  for b_k so that all required commuting pairs (f_k, g_j) commute.
- Multiple congruences are merged CRT-style; inconsistency causes rejection.
- For each g_k, do the symmetric step with c_k and d_k.

`phat` is a Beta(1,1) posterior mean `(success+1)/(success+fail+2)` used to
adapt the local try limit per stage (bandit-like exploration control).

## Learning reuse

Stage statistics (success/fail counts for each f_i/g_i stage) are stored in:

```
learn_P{P}_J{J}_L{L}.txt
```

This file is loaded on startup (if it exists) and saved on exit, so the
`phat` estimates carry over to the next run. Delete the file to reset.
During a run, the file is also synced periodically (every ~2 seconds) and
merged under a lock so parallel runs can share learning progress.

## Progress and rejection stats

The progress block is updated inline (TTY only). It shows:

- attempts, elapsed time, rate, stage, `phat`
- current `f_i`/`g_j` selections
- per-stage reject counts

Reject codes:

- `unit`: a_i/c_j not coprime to P
- `nosol`: a linear congruence has no solution
- `merge`: merging congruences is inconsistent
- `noncomm`: a noncomm pair accidentally commuted
- `HXcyc`/`HZcyc`: short cycle detected (length <= 6)

The progress line reports per-stage rejects. The final "Reject Stats"
section reports totals across the run.

## Options (most used)

- `--attempts N` number of attempts (default: 200000)
- `--report-every N` progress update interval
- `--f-try-mult LIST` multiplier list for f-stage tries
- `--g-try-mult LIST` multiplier list for g-stage tries
- `--stage-time-limit SEC` per-stage time cap (seconds)
- `--no-progress` disable progress block
- `--trace-fail 0` disable reject tracing
- `--check-cycles` / `--no-check-cycles`
- `--check-psi`
- `--save-mtx`

Use `-h` to see full usage.
