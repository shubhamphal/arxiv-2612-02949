# arxiv-2612-02949

Lean 4 / Mathlib formalization resolving Open Problem 5.1 of Collier Gaiser
and Mykyta Zavhorodko, *Off-diagonal Rado numbers for equations with unit
fractions* ([arXiv:2612.02949](https://arxiv.org/abs/2612.02949), December 2,
2026), and determining the exact asymptotic slope and sharp bounds for the
linear-reciprocal off-diagonal Rado numbers `f(L_k, U_l)`.

## Main Results

For integers `k, l >= 2`, let `L_k` denote `x_1 + ... + x_k = y` and `U_l`
denote `1/x_1 + ... + 1/x_l = 1/y` over the positive integers (repetitions
allowed), and let `f(L_k, U_l)` (`Arxiv261202949.offDiagRado k l`) be the least
positive integer `n` such that every red/blue two-coloring of `{1, ..., n}`
contains a red solution to `L_k` or a blue solution to `U_l`. The module
`Arxiv261202949.lean` proves:

1. **Affirmative resolution of Open Problem 5.1 and low-threshold bounds**
   (`open_problem_5_1`, `no_avoiding_first_blue`, `upper_bound_odd_ge_five`,
   `upper_bound_ge_four`, `upper_bound_three`, `upper_bound_two`):
   `f(L_k, U_l) <= (k + 1) * l` for every `k >= 2` and all `l >= L_0(k)` with
   `L_0(2) = 270`, `L_0(3) = 50`, `L_0(k) = 4 * k^2 + 10` for odd `k >= 5`,
   and `L_0(k) = 2 * k^4` for even `k >= 4`; bounded-width windows
   `k * l + k - 1 <= f(L_k, U_l) <= k * l + 2 * k` for `k >= 4` and
   `l >= L_0(k)`, narrowing to `{k * l + k - 1, k * l + k}` for odd `l` (and
   for `k = 3` with odd `l >= 23`); and `c(1) = true` elimination on
   `{1, ..., k * l}` for all `k >= 2` and `l >= 4 * k^2 + 10`.
2. **Two exact infinite evaluation families for every `k >= 3`**
   (`exact_rado_of_prime`, `exact_rado_robertson_schaal`):
   `f(L_k, U_l) = k * l + k` for odd `l` when `k * l + k - 1` is prime, and
   `f(L_k, U_l) = k * l + k - 1` whenever `l = 1 (mod 2 * k - 1)` above the
   stated thresholds.
3. **Effective two-slope bounds and exact asymptotic slope for all `k >= 2`**
   (`effective_slope_two`, `effective_slope_three`, `tendsto_offDiagRado_div`):
   `f(L_2, U_l) <= floor((2 + 1 / (12 * t + 2)) * l)` and
   `f(L_3, U_l) <= floor((3 + 1 / (12 * t + 7)) * l)` for every `t >= 0` and
   sufficiently large `l`, yielding `lim_{l -> infty} f(L_k, U_l) / l = k` for
   every `k >= 2`.
4. **Existence, baseline lower bounds, and supercritical triple-product bound**
   (`offDiagRado_spec`, `exists_forcesMono`, `lower_bound_le`,
   `lower_bound_gt_three`): unconditional existence for all `k, l >= 2`, the
   Gaiser-Zavhorodko lower bounds for `2 <= k <= l`, and
   `f(L_k, U_l) >= 3 * k * l` for all `k > l >= 3` (excluding
   `h in {l - 1, l}` in Open Problem 5.2).

All 15 exported theorems are sorry-free and depend only on the standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Arxiv261202949.lean` -- definitions and complete proofs.
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement-only
  challenge module, solution wrapper, and comparator configuration.
- `paper/arxiv_2612_02949.tex`, `paper/arxiv_2612_02949.pdf` -- companion AMS
  paper.
- `formalization.yaml` -- structured metadata and theorem alignment.
- `scripts/`, `test/`, `docbuild/` -- source hygiene, metadata validation, and
  documentation build configuration.

## Building and Verification

Using Lean `v4.35.0-rc2` (`lean-toolchain`) and Mathlib `v4.35.0-rc2`:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (`LICENSE`).
