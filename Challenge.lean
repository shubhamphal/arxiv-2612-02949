module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace Arxiv261202949

/-- A `2`-coloring `c : ℕ → Bool` of `{1, ..., n}` has a monochromatic solution of color `col`
to the `k`-term linear equation `L_k : x_1 + ... + x_k = y` (with repetitions allowed). -/
def HasMonoLinear (k n : ℕ) (c : ℕ → Bool) (col : Bool) : Prop :=
  ∃ (x : Fin k → ℕ) (y : ℕ),
    (∀ i : Fin k, 1 ≤ x i ∧ x i ≤ n ∧ c (x i) = col) ∧
      1 ≤ y ∧ y ≤ n ∧ c y = col ∧ (∑ i : Fin k, x i) = y

/-- A `2`-coloring `c : ℕ → Bool` of `{1, ..., n}` has a monochromatic solution of color `col`
to the `l`-term unit-fraction equation `U_l : 1/x_1 + ... + 1/x_l = 1/y` (with repetitions
allowed). -/
def HasMonoUnitFrac (l n : ℕ) (c : ℕ → Bool) (col : Bool) : Prop :=
  ∃ (x : Fin l → ℕ) (y : ℕ),
    (∀ i : Fin l, 1 ≤ x i ∧ x i ≤ n ∧ c (x i) = col) ∧
      1 ≤ y ∧ y ≤ n ∧ c y = col ∧
        (∑ i : Fin l, (1 : ℚ) / (x i : ℚ)) = (1 : ℚ) / (y : ℚ)

/-- The interval `{1, ..., n}` forces a first-color (`false`, Red) solution to `L_k` or a
second-color (`true`, Blue) solution to `U_l` under every `2`-coloring. -/
def ForcesMono (k l n : ℕ) : Prop :=
  ∀ c : ℕ → Bool, HasMonoLinear k n c false ∨ HasMonoUnitFrac l n c true

/-- The off-diagonal Rado number `f(L_k, U_l)`, defined as the least positive integer `n` such
that every `2`-coloring of `{1, ..., n}` contains a first-color solution to `L_k` or a
second-color solution to `U_l`. -/
noncomputable def offDiagRado (k l : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ForcesMono k l n}

/-- Exact specification of `offDiagRado k l` whenever an admissible upper bound exists, together
with upward monotonicity of `ForcesMono`. -/
theorem offDiagRado_spec {k l : ℕ} (hex : ∃ n : ℕ, 1 ≤ n ∧ ForcesMono k l n) :
    1 ≤ offDiagRado k l ∧ ForcesMono k l (offDiagRado k l) ∧
      (∀ m : ℕ, 1 ≤ m → ForcesMono k l m → offDiagRado k l ≤ m) ∧
      (∀ m n : ℕ, ForcesMono k l m → m ≤ n → ForcesMono k l n) := by
  sorry

/-- Unconditional existence of the off-diagonal Rado number `f(L_k, U_l)` for all `k ≥ 2` and
`l ≥ 2` (following Collier Gaiser and Mykyta Zavhorodko, Theorem 2.6). -/
theorem exists_forcesMono (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ n : ℕ, 1 ≤ n ∧ ForcesMono k l n := by
  sorry

/-- Baseline lower bounds of Collier Gaiser and Mykyta Zavhorodko (Theorem 4.1 and Remark 4.2):
for `2 ≤ k ≤ l`, `offDiagRado k l ≥ k * l + k - 1`, strengthened to `k * l + k` when
`k * l + k - 1` is prime, and to `2 * l + 3` when `k = 2` and `2 * l + 1` is prime. -/
theorem lower_bound_le (k l : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) :
    k * l + k - 1 ≤ offDiagRado k l ∧
      (Nat.Prime (k * l + k - 1) → k * l + k ≤ offDiagRado k l) ∧
      (k = 2 → Nat.Prime (2 * l + 1) → 2 * l + 3 ≤ offDiagRado k l) := by
  sorry

/-- Universal triple-product lower bound toward Open Problem 5.2 of Collier Gaiser and Mykyta
Zavhorodko: for all integers `k > l ≥ 3`, `offDiagRado k l ≥ 3 * k * l`, ruling out
`h ∈ {l - 1, l}` in the conjectured form `k * l * (l - h + 1)`. -/
theorem lower_bound_gt_three (k l : ℕ) (hl : 3 ≤ l) (hlk : l < k) :
    3 * k * l ≤ offDiagRado k l := by
  sorry

/-- Universal first-element pinning: for every `k ≥ 2` and every `l ≥ 4 * k ^ 2 + 10`, any
`2`-coloring of `{1, ..., k * l}` with `c 1 = true` already yields a first-color solution to
`L_k` or a second-color solution to `U_l`. -/
theorem no_avoiding_first_blue (k l : ℕ) (hk : 2 ≤ k) (hl : 4 * k ^ 2 + 10 ≤ l)
    (c : ℕ → Bool) (hc1 : c 1 = true) :
    HasMonoLinear k (k * l) c false ∨ HasMonoUnitFrac l (k * l) c true := by
  sorry

/-- Quadratic-threshold bounded-width sandwich for every odd `k ≥ 5`: whenever
`l ≥ 4 * k ^ 2 + 10`, we have `k * l + k - 1 ≤ offDiagRado k l ≤ k * l + 2 * k`, narrowing to
`offDiagRado k l ∈ {k * l + k - 1, k * l + k}` for all odd `l ≥ 4 * k ^ 2 + 10`. -/
theorem upper_bound_odd_ge_five (k l : ℕ) (hk : 5 ≤ k) (hkodd : Odd k)
    (hl : 4 * k ^ 2 + 10 ≤ l) :
    k * l + k - 1 ≤ offDiagRado k l ∧ offDiagRado k l ≤ k * l + 2 * k ∧
      (Odd l → offDiagRado k l ≤ k * l + k) := by
  sorry

/-- Bounded-width additive sandwich for every `k ≥ 4`: whenever `l ≥ 2 * k ^ 4`, we have
`k * l + k - 1 ≤ offDiagRado k l ≤ k * l + 2 * k`, narrowing to
`offDiagRado k l ∈ {k * l + k - 1, k * l + k}` for all odd `l ≥ 2 * k ^ 4`. -/
theorem upper_bound_ge_four (k l : ℕ) (hk : 4 ≤ k) (hl : 2 * k ^ 4 ≤ l) :
    k * l + k - 1 ≤ offDiagRado k l ∧ offDiagRado k l ≤ k * l + 2 * k ∧
      (Odd l → offDiagRado k l ≤ k * l + k) := by
  sorry

/-- Low-threshold bounds for `k = 3`: for every odd `l ≥ 23`,
`offDiagRado 3 l ∈ {3 * l + 2, 3 * l + 3}`, and for every `l ≥ 50`,
`3 * l + 2 ≤ offDiagRado 3 l ≤ 4 * l - 2 < 4 * l`. -/
theorem upper_bound_three :
    (∀ l : ℕ, 23 ≤ l → Odd l →
      offDiagRado 3 l = 3 * l + 2 ∨ offDiagRado 3 l = 3 * l + 3) ∧
      (∀ l : ℕ, 50 ≤ l → 3 * l + 2 ≤ offDiagRado 3 l ∧ offDiagRado 3 l ≤ 4 * l - 2) := by
  sorry

/-- Low-threshold resolution for `k = 2`: for every `l ≥ 270`,
`2 * l + 1 ≤ offDiagRado 2 l ≤ 3 * l - 1 < 3 * l`. -/
theorem upper_bound_two (l : ℕ) (hl : 270 ≤ l) :
    2 * l + 1 ≤ offDiagRado 2 l ∧ offDiagRado 2 l ≤ 3 * l - 1 := by
  sorry

/-- Affirmative resolution of Section 5, Open Problem 5.1 of Collier Gaiser and Mykyta
Zavhorodko (arXiv:2612.02949, December 2, 2026): for every integer `k ≥ 2`, there exists `L ≥ 2`
such that for all `l ≥ L`, the off-diagonal Rado number `f(L_k, U_l)` exists and satisfies
`f(L_k, U_l) ≤ (k + 1) * l`. -/
theorem open_problem_5_1 (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ l : ℕ, L ≤ l →
      (∃ n : ℕ, 1 ≤ n ∧ ForcesMono k l n) ∧ offDiagRado k l ≤ (k + 1) * l := by
  sorry

/-- Prime-obstruction exact formula: for every `k ≥ 3` and every odd `l` at least the explicit
threshold (`23` for `k = 3`, `4 * k ^ 2 + 10` for odd `k ≥ 5`, and `2 * k ^ 4` for even
`k ≥ 4`) such that `k * l + k - 1` is prime, `offDiagRado k l = k * l + k`. -/
theorem exact_rado_of_prime (k l : ℕ) (hk : 3 ≤ k) (hlodd : Odd l)
    (hl : (k = 3 ∧ 23 ≤ l) ∨ (5 ≤ k ∧ Odd k ∧ 4 * k ^ 2 + 10 ≤ l) ∨ (4 ≤ k ∧ 2 * k ^ 4 ≤ l))
    (hp : Nat.Prime (k * l + k - 1)) :
    offDiagRado k l = k * l + k := by
  sorry

/-- Exact Robertson-Schaal coincidence formula: for every `k ≥ 3` and every `l` (of either parity)
satisfying `l ≡ 1 (mod 2 * k - 1)` above the explicit threshold (`270` for `k = 3`,
`4 * k ^ 2 + 10` for odd `k ≥ 5`, and `2 * k ^ 4` for even `k ≥ 4`),
`offDiagRado k l = k * l + k - 1`. -/
theorem exact_rado_robertson_schaal (k l : ℕ) (hk : 3 ≤ k)
    (hl : (k = 3 ∧ 270 ≤ l) ∨ (5 ≤ k ∧ Odd k ∧ 4 * k ^ 2 + 10 ≤ l) ∨ (4 ≤ k ∧ 2 * k ^ 4 ≤ l))
    (hmod : l % (2 * k - 1) = 1) :
    offDiagRado k l = k * l + k - 1 := by
  sorry

/-- Effective rational upper bounds achieving slope `2 + 1 / (12 * t + 2)` for `k = 2`: for every
`t : ℕ`, there exists `L ≥ 2` such that for all `l ≥ L`,
`2 * l + 1 ≤ offDiagRado 2 l ≤ ((4 * (6 * t + 1) + 1) * l) / (2 * (6 * t + 1))`
(in particular `offDiagRado 2 l ≤ (5 * l) / 2` at `t = 0`). -/
theorem effective_slope_two (t : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ l : ℕ, L ≤ l →
      2 * l + 1 ≤ offDiagRado 2 l ∧
        offDiagRado 2 l ≤ ((4 * (6 * t + 1) + 1) * l) / (2 * (6 * t + 1)) := by
  sorry

/-- Effective rational upper bounds achieving slope `3 + 1 / (12 * t + 7)` for `k = 3`: for every
`t : ℕ`, there exists `L ≥ 2` such that for all `l ≥ L`,
`3 * l + 2 ≤ offDiagRado 3 l ≤ ((3 * (12 * t + 7) + 1) * l) / (12 * t + 7)`
(in particular `offDiagRado 3 l ≤ (22 * l) / 7` at `t = 0`). -/
theorem effective_slope_three (t : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ l : ℕ, L ≤ l →
      3 * l + 2 ≤ offDiagRado 3 l ∧
        offDiagRado 3 l ≤ ((3 * (12 * t + 7) + 1) * l) / (12 * t + 7) := by
  sorry

/-- Exact asymptotic slope of `f(L_k, U_l)` for every integer `k ≥ 2`: as `l → ∞`,
`offDiagRado k l / l → k`, sharpening Open Problem 5.1's `k + 1` bound to the exact lower-bound
constant `k` across all `k ≥ 2`. -/
theorem tendsto_offDiagRado_div (k : ℕ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun l : ℕ => (offDiagRado k l : ℝ) / (l : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
  sorry

end Arxiv261202949

end
