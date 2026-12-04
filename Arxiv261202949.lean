module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Off-Diagonal Rado Numbers for Linear and Unit-Fraction Equations

We resolve Open Problem 5.1 of Collier Gaiser and Mykyta Zavhorodko (arXiv:2612.02949,
December 2, 2026) in the affirmative for every `k ≥ 2`, showing that the off-diagonal Rado
number `f(L_k, U_l)` for `L_k : ∑_{i=1}^k x_i = x_{k+1}` and `U_l : ∑_{i=1}^l 1/x_i = 1/x_{l+1}`
satisfies `f(L_k, U_l) ≤ (k + 1) * l` for all sufficiently large `l` with explicit polynomial
thresholds. Going further, we prove the exact asymptotic slope `lim_{l → ∞} f(L_k, U_l) / l = k`
for every `k ≥ 2`, prove the bounded-width sandwich `k * l + k - 1 ≤ f(L_k, U_l) ≤ k * l + 2 * k`
for all `k ≥ 4` and `l ≥ 2 * k ^ 4` (narrowing to `{k * l + k - 1, k * l + k}` for odd `l` and
all `k ≥ 3`, with quadratic threshold `4 * k ^ 2 + 10` for odd `k ≥ 5`), determine `f(L_k, U_l)`
exactly on two infinite families for every `k ≥ 3` (`k * l + k` when `l` is odd and
`k * l + k - 1` is prime, and `k * l + k - 1` whenever `l ≡ 1 (mod 2 * k - 1)`), and prove the
universal lower bound `f(L_k, U_l) ≥ 3 * k * l` for all `k > l ≥ 3`.
-/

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

private theorem forcesMono_mono {k l m n : ℕ} (hm : ForcesMono k l m) (hmn : m ≤ n) :
    ForcesMono k l n := by
  intro c
  rcases hm c with ⟨x, y, hx, hy1, hym, hyc, hsum⟩ | ⟨x, y, hx, hy1, hym, hyc, hsum⟩
  · left
    exact ⟨x, y, fun i => ⟨(hx i).1, (hx i).2.1.trans hmn, (hx i).2.2⟩,
      hy1, hym.trans hmn, hyc, hsum⟩
  · right
    exact ⟨x, y, fun i => ⟨(hx i).1, (hx i).2.1.trans hmn, (hx i).2.2⟩,
      hy1, hym.trans hmn, hyc, hsum⟩

private def IsAvoiding (k l n : ℕ) (c : ℕ → Bool) : Prop :=
  ¬ HasMonoLinear k n c false ∧ ¬ HasMonoUnitFrac l n c true

private theorem forcesMono_of_no_avoiding {k l n : ℕ}
    (h : ∀ c : ℕ → Bool, IsAvoiding k l n c → False) : ForcesMono k l n := by
  intro c
  by_cases hL : HasMonoLinear k n c false
  · exact Or.inl hL
  · by_cases hU : HasMonoUnitFrac l n c true
    · exact Or.inr hU
    · exact False.elim (h c ⟨hL, hU⟩)

private theorem offDiagRado_le_of_forces {k l n : ℕ} (hn1 : 1 ≤ n) (hf : ForcesMono k l n) :
    offDiagRado k l ≤ n :=
  Nat.sInf_le ⟨hn1, hf⟩

private theorem le_offDiagRado_of_forall {k l b : ℕ}
    (hex : ∃ n : ℕ, 1 ≤ n ∧ ForcesMono k l n)
    (hb : ∀ n : ℕ, 1 ≤ n → ForcesMono k l n → b ≤ n) :
    b ≤ offDiagRado k l := by
  have hmem : offDiagRado k l ∈ {n : ℕ | 1 ≤ n ∧ ForcesMono k l n} := Nat.sInf_mem hex
  exact hb (offDiagRado k l) hmem.1 hmem.2

/-- Exact specification of `offDiagRado k l` whenever an admissible upper bound exists, together
with upward monotonicity of `ForcesMono`. -/
theorem offDiagRado_spec {k l : ℕ} (hex : ∃ n : ℕ, 1 ≤ n ∧ ForcesMono k l n) :
    1 ≤ offDiagRado k l ∧ ForcesMono k l (offDiagRado k l) ∧
      (∀ m : ℕ, 1 ≤ m → ForcesMono k l m → offDiagRado k l ≤ m) ∧
      (∀ m n : ℕ, ForcesMono k l m → m ≤ n → ForcesMono k l n) := by
  have hmem : offDiagRado k l ∈ {n : ℕ | 1 ≤ n ∧ ForcesMono k l n} := Nat.sInf_mem hex
  exact ⟨hmem.1, hmem.2, fun _ hm1 hfm => Nat.sInf_le ⟨hm1, hfm⟩,
    fun _ _ hfm hmn => forcesMono_mono hfm hmn⟩

/-! ### Finite-support witness constructors for `L_k` and `U_l` -/

private theorem red_linear_one {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 1 ≤ k) {a : ℕ} (ha1 : 1 ≤ a) (hkan : k * a ≤ n) (hca : c a = false) :
    c (k * a) = true := by
  cases hck : c (k * a)
  · exfalso
    apply hav.1
    refine ⟨fun _ => a, k * a, fun _ => ⟨ha1, ?_, hca⟩, ?_, hkan, hck, ?_⟩
    · exact (Nat.le_mul_of_pos_left a (by omega)).trans hkan
    · exact Nat.mul_pos (by omega) (by omega)
    · simp
  · rfl

private theorem red_linear_one_rev {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 1 ≤ k) {a : ℕ} (ha1 : 1 ≤ a) (hkan : k * a ≤ n) (hck : c (k * a) = false) :
    c a = true := by
  cases hca : c a
  · have h := red_linear_one (l := l) hav hk ha1 hkan hca
    rw [hck] at h
    cases h
  · rfl

private theorem blue_unit_one {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hl : 1 ≤ l) {b : ℕ} (hb1 : 1 ≤ b) (hlbn : l * b ≤ n) (hcb : c b = true) :
    c (l * b) = false := by
  cases hcl : c (l * b)
  · rfl
  · exfalso
    apply hav.2
    have hbp : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlp : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨fun _ => l * b, b, fun _ => ⟨?_, hlbn, hcl⟩, hb1, ?_, hcb, ?_⟩
    · exact Nat.mul_pos (by omega) (by omega)
    · exact (Nat.le_mul_of_pos_left b (by omega)).trans hlbn
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp

private theorem blue_unit_one_rev {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hl : 1 ≤ l) {b : ℕ} (hb1 : 1 ≤ b) (hlbn : l * b ≤ n) (hcl : c (l * b) = true) :
    c b = false := by
  cases hcb : c b
  · rfl
  · have h := blue_unit_one hav hl hb1 hlbn hcb
    rw [hcl] at h
    cases h

private theorem not_red_two {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 a1 a2 y : ℕ} (hc : c1 + c2 = k)
    (ha1 : c1 = 0 ∨ (1 ≤ a1 ∧ a1 ≤ n ∧ c a1 = false))
    (ha2 : c2 = 0 ∨ (1 ≤ a2 ∧ a2 ≤ n ∧ c a2 = false))
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (hcy : c y = false)
    (hsum : c1 * a1 + c2 * a2 = y) : False := by
  apply hav.1
  let x : Fin k → ℕ := fun i => if i.1 < c1 then a1 else a2
  refine ⟨x, y, ?_, hy1, hyn, hcy, ?_⟩
  · intro i
    dsimp only [x]
    split_ifs with h1
    · rcases ha1 with rfl | h
      · omega
      · exact h
    · rcases ha2 with rfl | h
      · omega
      · exact h
  · have hpart : (Finset.univ : Finset (Fin k)) =
        Finset.univ.filter (fun i : Fin k => i.1 < c1) ∪
          Finset.univ.filter (fun i : Fin k => ¬ i.1 < c1) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => i.1 < c1))
        (Finset.univ.filter (fun i : Fin k => ¬ i.1 < c1)) :=
      Finset.disjoint_filter_filter_not Finset.univ Finset.univ (fun i : Fin k => i.1 < c1)
    have hcard1 : (Finset.univ.filter (fun i : Fin k => i.1 < c1)).card = c1 := by
      have hbij : (Finset.univ.filter (fun i : Fin k => i.1 < c1)).card =
          (Finset.range c1).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i _ j _ hij
          exact Fin.ext hij
        · intro m hm
          have hmc : m < c1 := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, by simp [hmc], rfl⟩
      simpa using hbij
    have hcard2 : (Finset.univ.filter (fun i : Fin k => ¬ i.1 < c1)).card = c2 := by
      have htot : k = (Finset.univ.filter (fun i : Fin k => i.1 < c1)).card +
          (Finset.univ.filter (fun i : Fin k => ¬ i.1 < c1)).card := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ, Fintype.card_fin]
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < c1), x i = c1 * a1 := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < c1), x i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i.1 < c1), a1 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact if_pos hi
      rw [hcongr, Finset.sum_const, hcard1, smul_eq_mul]
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < c1), x i = c2 * a2 := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < c1), x i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < c1), a2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact if_neg hi
      rw [hcongr, Finset.sum_const, hcard2, smul_eq_mul]
    rw [hs1, hs2, hsum]

private theorem fin_three_partition {m c1 c2 c3 : ℕ} (hc : c1 + c2 + c3 = m) {M : Type*}
    [AddCommMonoid M] (v1 v2 v3 : M) :
    (∑ i : Fin m, if i.1 < c1 then v1 else if i.1 < c1 + c2 then v2 else v3) =
      c1 • v1 + c2 • v2 + c3 • v3 := by
  let S1 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 < c1)
  let S2 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => c1 ≤ i.1 ∧ i.1 < c1 + c2)
  let S3 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => c1 + c2 ≤ i.1)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro i h12 h3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h12 h3
    omega
  have huniv : (Finset.univ : Finset (Fin m)) = (S1 ∪ S2) ∪ S3 := by
    ext i
    simp only [S1, S2, S3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    omega
  have hc1 : S1.card = c1 := by
    have hb : S1.card = (Finset.range c1).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
      · intro i hi
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro j hj
        have hlt : j < c1 := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, by simp [S1, hlt], rfl⟩
    simpa using hb
  have hc2 : S2.card = c2 := by
    have hb : S2.card = (Finset.range c2).card := by
      refine Finset.card_bij (fun i _ => i.1 - c1) ?_ ?_ ?_
      · intro i hi
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact Fin.ext (by omega)
      · intro j hj
        have hlt : j < c2 := Finset.mem_range.mp hj
        refine ⟨⟨c1 + j, by omega⟩, ?_, by simp⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    simpa using hb
  have hc3 : S3.card = c3 := by
    have htot : m = S1.card + S2.card + S3.card := by
      have h1 := Finset.card_union_of_disjoint hd123
      have h2 := Finset.card_union_of_disjoint hd12
      have h3 : ((S1 ∪ S2) ∪ S3).card = m := by
        rw [← huniv, Finset.card_univ, Fintype.card_fin]
      omega
    omega
  conv_lhs => rw [huniv]
  rw [Finset.sum_union hd123, Finset.sum_union hd12]
  have hs1 : (∑ i ∈ S1, if i.1 < c1 then v1 else if i.1 < c1 + c2 then v2 else v3) = c1 • v1 := by
    rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, hc1]
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact if_pos hi
  have hs2 : (∑ i ∈ S2, if i.1 < c1 then v1 else if i.1 < c1 + c2 then v2 else v3) = c2 • v2 := by
    rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, hc2]
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [if_neg (by omega), if_pos hi.2]
  have hs3 : (∑ i ∈ S3, if i.1 < c1 then v1 else if i.1 < c1 + c2 then v2 else v3) = c3 • v3 := by
    rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, hc3]
    simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hs1, hs2, hs3]

private theorem not_red_three {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 c3 a1 a2 a3 y : ℕ} (hc : c1 + c2 + c3 = k)
    (ha1 : c1 = 0 ∨ (1 ≤ a1 ∧ a1 ≤ n ∧ c a1 = false))
    (ha2 : c2 = 0 ∨ (1 ≤ a2 ∧ a2 ≤ n ∧ c a2 = false))
    (ha3 : c3 = 0 ∨ (1 ≤ a3 ∧ a3 ≤ n ∧ c a3 = false))
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (hcy : c y = false)
    (hsum : c1 * a1 + c2 * a2 + c3 * a3 = y) : False := by
  apply hav.1
  refine ⟨fun i => if i.1 < c1 then a1 else if i.1 < c1 + c2 then a2 else a3,
    y, ?_, hy1, hyn, hcy, ?_⟩
  · intro i
    dsimp only
    split_ifs with h1 h2
    · exact ha1.resolve_left (by omega)
    · exact ha2.resolve_left (by omega)
    · exact ha3.resolve_left (by omega)
  · rw [fin_three_partition hc a1 a2 a3, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsum]

private theorem not_red_four {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 c3 c4 a1 a2 a3 a4 y : ℕ} (hc : c1 + c2 + c3 + c4 = k)
    (ha1 : c1 = 0 ∨ (1 ≤ a1 ∧ a1 ≤ n ∧ c a1 = false))
    (ha2 : c2 = 0 ∨ (1 ≤ a2 ∧ a2 ≤ n ∧ c a2 = false))
    (ha3 : c3 = 0 ∨ (1 ≤ a3 ∧ a3 ≤ n ∧ c a3 = false))
    (ha4 : c4 = 0 ∨ (1 ≤ a4 ∧ a4 ≤ n ∧ c a4 = false))
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (hcy : c y = false)
    (hsum : c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4 = y) : False := by
  apply hav.1
  let f : Fin k → ℕ := fun i =>
    if i.1 < c1 then a1 else if i.1 < c1 + c2 then a2
      else if i.1 < c1 + c2 + c3 then a3 else a4
  refine ⟨f, y, ?_, hy1, hyn, hcy, ?_⟩
  · intro i
    dsimp only [f]
    split_ifs with h1 h2 h3
    · exact ha1.resolve_left (by omega)
    · exact ha2.resolve_left (by omega)
    · exact ha3.resolve_left (by omega)
    · exact ha4.resolve_left (by omega)
  · have hsplit : (∑ i : Fin k, f i) =
        (∑ i : Fin k, if i.1 < c1 then a1 else if i.1 < c1 + c2 then a2 else 0) +
          (∑ i : Fin k, if i.1 < c1 + c2 then 0 else if i.1 < c1 + c2 + c3 then a3 else a4) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f]
      split_ifs <;> omega
    have h12 : c1 + c2 + (c3 + c4) = k := by omega
    have h34 : (c1 + c2) + c3 + c4 = k := by omega
    rw [hsplit, fin_three_partition h12 a1 a2 0, fin_three_partition h34 0 a3 a4]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    omega

private theorem not_blue_three {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 c3 x1 x2 x3 y : ℕ} (hc : c1 + c2 + c3 = l)
    (hx1 : c1 = 0 ∨ (1 ≤ x1 ∧ x1 ≤ n ∧ c x1 = true))
    (hx2 : c2 = 0 ∨ (1 ≤ x2 ∧ x2 ≤ n ∧ c x2 = true))
    (hx3 : c3 = 0 ∨ (1 ≤ x3 ∧ x3 ≤ n ∧ c x3 = true))
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (hcy : c y = true)
    (hsum : (c1 : ℚ) / (x1 : ℚ) + (c2 : ℚ) / (x2 : ℚ) + (c3 : ℚ) / (x3 : ℚ) =
      (1 : ℚ) / (y : ℚ)) : False := by
  apply hav.2
  refine ⟨fun i => if i.1 < c1 then x1 else if i.1 < c1 + c2 then x2 else x3,
    y, ?_, hy1, hyn, hcy, ?_⟩
  · intro i
    dsimp only
    split_ifs with h1 h2
    · exact hx1.resolve_left (by omega)
    · exact hx2.resolve_left (by omega)
    · exact hx3.resolve_left (by omega)
  · have hfn : (∑ i : Fin l, (1 : ℚ) /
        ((if i.1 < c1 then x1 else if i.1 < c1 + c2 then x2 else x3 : ℕ) : ℚ)) =
        (∑ i : Fin l, if i.1 < c1 then (1 : ℚ) / (x1 : ℚ)
          else if i.1 < c1 + c2 then (1 : ℚ) / (x2 : ℚ) else (1 : ℚ) / (x3 : ℚ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [hfn, fin_three_partition hc ((1 : ℚ) / x1) ((1 : ℚ) / x2) ((1 : ℚ) / x3)]
    simp only [nsmul_eq_mul, mul_one_div]
    exact hsum

private theorem not_blue_two {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 x1 x2 y : ℕ} (hc : c1 + c2 = l)
    (hx1 : c1 = 0 ∨ (1 ≤ x1 ∧ x1 ≤ n ∧ c x1 = true))
    (hx2 : c2 = 0 ∨ (1 ≤ x2 ∧ x2 ≤ n ∧ c x2 = true))
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (hcy : c y = true)
    (hsum : (c1 : ℚ) / (x1 : ℚ) + (c2 : ℚ) / (x2 : ℚ) = (1 : ℚ) / (y : ℚ)) : False := by
  refine not_blue_three hav (c3 := 0) (x3 := 1) (by omega) hx1 hx2 (Or.inl rfl) hy1 hyn hcy ?_
  simpa using hsum

private theorem force_red_of_blue_two {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 x1 w y : ℕ} (hc : c1 + c2 = l) (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2)
    (hx1 : 1 ≤ x1 ∧ x1 ≤ n ∧ c x1 = true) (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hy : 1 ≤ y ∧ y ≤ n ∧ c y = true)
    (hsum : (c1 : ℚ) / (x1 : ℚ) + (c2 : ℚ) / (w : ℚ) = (1 : ℚ) / (y : ℚ)) :
    c w = false := by
  cases hcw : c w
  · rfl
  · exfalso
    have _ := hc1
    have _ := hc2
    exact not_blue_two hav hc (Or.inr hx1) (Or.inr ⟨hw1, hwn, hcw⟩) hy.1 hy.2.1 hy.2.2 hsum

private theorem force_red_of_blue_three {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 c3 x1 x2 w y : ℕ} (hc : c1 + c2 + c3 = l)
    (hx1 : 1 ≤ x1 ∧ x1 ≤ n ∧ c x1 = true) (hx2 : 1 ≤ x2 ∧ x2 ≤ n ∧ c x2 = true)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) (hy : 1 ≤ y ∧ y ≤ n ∧ c y = true)
    (hsum : (c1 : ℚ) / (x1 : ℚ) + (c2 : ℚ) / (x2 : ℚ) + (c3 : ℚ) / (w : ℚ) =
      (1 : ℚ) / (y : ℚ)) : c w = false := by
  cases hcw : c w
  · rfl
  · exfalso
    exact not_blue_three hav hc (Or.inr hx1) (Or.inr hx2) (Or.inr ⟨hw1, hwn, hcw⟩)
      hy.1 hy.2.1 hy.2.2 hsum

/-! ### Symmetric and asymmetric reciprocal balance lemmas -/

private theorem sym_balance_contra {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {b t : ℕ} (hb1 : 1 ≤ b) (ht1 : 1 ≤ t) (htl : t < l) (hpar : t % 2 = l % 2)
    (hhi : b * (l + t) ≤ n) (hcb : c b = true)
    (hlo_c : c (b * (l - t)) = true) (hhi_c : c (b * (l + t)) = true) : False := by
  set A : ℕ := (l - t) / 2
  set B : ℕ := (l + t) / 2
  have h2A : 2 * A = l - t := by omega
  have h2B : 2 * B = l + t := by omega
  have hAB : A + B = l := by omega
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hbn : b ≤ n := (Nat.le_mul_of_pos_right b (by omega)).trans hhi
  have hlon : b * (l - t) ≤ n := (Nat.mul_le_mul_left b (by omega)).trans hhi
  have hlo1 : 1 ≤ b * (l - t) := Nat.mul_pos (by omega) (by omega)
  have hhi1 : 1 ≤ b * (l + t) := Nat.mul_pos (by omega) (by omega)
  refine not_blue_two hav hAB (Or.inr ⟨hlo1, hlon, hlo_c⟩) (Or.inr ⟨hhi1, hhi, hhi_c⟩)
    hb1 hbn hcb ?_
  have hbp : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAp : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hBp : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx1 : ((b * (l - t) : ℕ) : ℚ) = (2 : ℚ) * b * A := by
    rw [← h2A]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hx2 : ((b * (l + t) : ℕ) : ℚ) = (2 : ℚ) * b * B := by
    rw [← h2B]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hx1, hx2]
  field_simp
  ring

private theorem shift_blue_pair_one {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 2 ≤ k) {a m : ℕ} (ha : 1 ≤ a ∧ a ≤ n ∧ c a = false)
    (hm : 1 ≤ m ∧ m ≤ n ∧ c m = false)
    (hlo : (k - 1) * a < m) (hhi : m + (k - 1) * a ≤ n) :
    c (m - (k - 1) * a) = true ∧ c (m + (k - 1) * a) = true := by
  constructor
  · cases h1 : c (m - (k - 1) * a)
    · exfalso
      exact not_red_two hav (c1 := k - 1) (c2 := 1) (by omega) (Or.inr ha)
        (Or.inr ⟨by omega, by omega, h1⟩) hm.1 hm.2.1 hm.2.2 (by omega)
    · rfl
  · cases h2 : c (m + (k - 1) * a)
    · exfalso
      exact not_red_two hav (c1 := k - 1) (c2 := 1) (by omega) (Or.inr ha) (Or.inr hm)
        (by omega) hhi h2 (by omega)
    · rfl

private theorem shift_blue_pair_two {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {c1 c2 a1 a2 m : ℕ} (hc : c1 + c2 = k - 1) (hk : 2 ≤ k)
    (ha1 : c1 = 0 ∨ (1 ≤ a1 ∧ a1 ≤ n ∧ c a1 = false))
    (ha2 : c2 = 0 ∨ (1 ≤ a2 ∧ a2 ≤ n ∧ c a2 = false))
    (hm : 1 ≤ m ∧ m ≤ n ∧ c m = false)
    (hlo : c1 * a1 + c2 * a2 < m) (hhi : m + (c1 * a1 + c2 * a2) ≤ n) :
    c (m - (c1 * a1 + c2 * a2)) = true ∧ c (m + (c1 * a1 + c2 * a2)) = true := by
  set s : ℕ := c1 * a1 + c2 * a2
  constructor
  · cases h1 : c (m - s)
    · exfalso
      exact not_red_three hav (c1 := c1) (c2 := c2) (c3 := 1) (by omega) ha1 ha2
        (Or.inr ⟨by omega, by omega, h1⟩) hm.1 hm.2.1 hm.2.2 (by omega)
    · rfl
  · cases h2 : c (m + s)
    · exfalso
      exact not_red_three hav (c1 := c1) (c2 := c2) (c3 := 1) (by omega) ha1 ha2 (Or.inr hm)
        (by omega) hhi h2 (by omega)
    · rfl

private theorem anchor_shift_contra {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 2 ≤ k) (hl : 2 ≤ l) {b c1 c2 a1 a2 t : ℕ}
    (hb1 : 1 ≤ b) (hcb : c b = true) (hc : c1 + c2 = k - 1)
    (ha1 : c1 = 0 ∨ (1 ≤ a1 ∧ a1 ≤ n ∧ c a1 = false))
    (ha2 : c2 = 0 ∨ (1 ≤ a2 ∧ a2 ≤ n ∧ c a2 = false))
    (hs : c1 * a1 + c2 * a2 = b * t) (ht1 : 1 ≤ t) (htl : t < l)
    (hpar : t % 2 = l % 2) (hhi : b * (l + t) ≤ n) : False := by
  have hbl_le : l * b ≤ n := by
    have h1 : l * b = b * l := Nat.mul_comm l b
    have h2 : b * l ≤ b * (l + t) := Nat.mul_le_mul_left b (by omega)
    omega
  have hbl_red : c (b * l) = false := by
    rw [Nat.mul_comm]
    exact blue_unit_one hav (by omega) hb1 hbl_le hcb
  have hbl_pos : 1 ≤ b * l := Nat.mul_pos (by omega) (by omega)
  have hbt_lt : b * t < b * l := Nat.mul_lt_mul_of_pos_left htl (by omega)
  have hbt_hi : b * l + b * t ≤ n := by
    have h1 : b * l + b * t = b * (l + t) := (Nat.mul_add b l t).symm
    omega
  have hpair := shift_blue_pair_two hav hc hk ha1 ha2
    ⟨hbl_pos, by omega, hbl_red⟩ (by omega) (by omega)
  rw [hs, ← Nat.mul_sub_left_distrib, ← Nat.mul_add] at hpair
  exact sym_balance_contra hav hb1 ht1 htl hpar hhi hcb hpair.1 hpair.2

/-! ### Unconditional existence of `f(L_k, U_l)` for all `k, l ≥ 2` -/

private theorem nr2_fast {k l n a1 a2 y : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (c1 c2 : ℕ) (ha1 : c a1 = false) (ha2 : c a2 = false) (hy : c y = false)
    (h : c1 + c2 = k ∧ 1 ≤ a1 ∧ a1 ≤ n ∧ 1 ≤ a2 ∧ a2 ≤ n ∧
      1 ≤ y ∧ y ≤ n ∧ c1 * a1 + c2 * a2 = y) : False :=
  not_red_two hav h.1 (Or.inr ⟨h.2.1, h.2.2.1, ha1⟩) (Or.inr ⟨h.2.2.2.1, h.2.2.2.2.1, ha2⟩)
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hy h.2.2.2.2.2.2.2

private theorem nr3_fast {k l n a1 a2 a3 y : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (c1 c2 c3 : ℕ) (ha1 : c a1 = false) (ha2 : c a2 = false) (ha3 : c a3 = false)
    (hy : c y = false)
    (h : c1 + c2 + c3 = k ∧ 1 ≤ a1 ∧ a1 ≤ n ∧ 1 ≤ a2 ∧ a2 ≤ n ∧ 1 ≤ a3 ∧ a3 ≤ n ∧
      1 ≤ y ∧ y ≤ n ∧ c1 * a1 + c2 * a2 + c3 * a3 = y) : False :=
  not_red_three hav h.1 (Or.inr ⟨h.2.1, h.2.2.1, ha1⟩) (Or.inr ⟨h.2.2.2.1, h.2.2.2.2.1, ha2⟩)
    (Or.inr ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ha3⟩) h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 hy
    h.2.2.2.2.2.2.2.2.2

private theorem sbp1_fast {k l n a m : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (ha : c a = false) (hm : c m = false)
    (h : 2 ≤ k ∧ 1 ≤ a ∧ a ≤ n ∧ 1 ≤ m ∧ m ≤ n ∧ (k - 1) * a < m ∧ m + (k - 1) * a ≤ n) :
    c (m - (k - 1) * a) = true ∧ c (m + (k - 1) * a) = true :=
  shift_blue_pair_one hav h.1 ⟨h.2.1, h.2.2.1, ha⟩ ⟨h.2.2.2.1, h.2.2.2.2.1, hm⟩
    h.2.2.2.2.2.1 h.2.2.2.2.2.2

private theorem rat_unit_two {c1 c2 x1 x2 y : ℕ} (h1 : 1 ≤ x1) (h2 : 1 ≤ x2) (hy : 1 ≤ y)
    (heq : (c1 * x2 + c2 * x1) * y = x1 * x2) :
    (c1 : ℚ) / (x1 : ℚ) + (c2 : ℚ) / (x2 : ℚ) = (1 : ℚ) / (y : ℚ) := by
  have hx1 : (x1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx2 : (x2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_add_div _ _ hx1 hx2, div_eq_div_iff (mul_ne_zero hx1 hx2) hyq, one_mul]
  rw [Nat.mul_comm c2 x1] at heq
  exact_mod_cast heq

private theorem frb2_nat {k l n x1 w y : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (c1 c2 : ℕ) (hx1 : c x1 = true) (hy : c y = true)
    (h : c1 + c2 = l ∧ 1 ≤ c1 ∧ 1 ≤ c2 ∧ 1 ≤ x1 ∧ x1 ≤ n ∧ 1 ≤ w ∧ w ≤ n ∧ 1 ≤ y ∧ y ≤ n)
    (heq : (c1 * w + c2 * x1) * y = x1 * w) : c w = false :=
  force_red_of_blue_two hav h.1 h.2.1 h.2.2.1 ⟨h.2.2.2.1, h.2.2.2.2.1, hx1⟩
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, hy⟩
    (rat_unit_two h.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 heq)

private theorem bu1_fast {k l n b : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hcb : c b = true) (h : 1 ≤ l ∧ 1 ≤ b ∧ l * b ≤ n) : c (l * b) = false :=
  blue_unit_one hav h.1 h.2.1 h.2.2 hcb

private theorem rl1_fast {k l n a : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hca : c a = false) (h : 1 ≤ k ∧ 1 ≤ a ∧ k * a ≤ n) : c (k * a) = true :=
  red_linear_one hav h.1 h.2.1 h.2.2 hca

private theorem frb2_scale {k l n x1 w y : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (c1 c2 m1 m2 : ℕ) (hx1 : c x1 = true) (hy : c y = true)
    (h : c1 + c2 = l ∧ 1 ≤ c1 ∧ 1 ≤ c2 ∧ 1 ≤ x1 ∧ x1 ≤ n ∧ 1 ≤ w ∧ w ≤ n ∧ 1 ≤ y ∧ y ≤ n ∧
      x1 = m1 * c1 ∧ w = m2 * c2 ∧ (m1 + m2) * y = m1 * m2) : c w = false := by
  refine frb2_nat hav c1 c2 hx1 hy ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩ ?_
  rcases h.2.2.2.2.2.2.2.2.2 with ⟨rfl, rfl, hm⟩
  calc (c1 * (m2 * c2) + c2 * (m1 * c1)) * y
      = ((m1 + m2) * y) * (c1 * c2) := by ring
    _ = (m1 * m2) * (c1 * c2) := by rw [hm]
    _ = m1 * c1 * (m2 * c2) := by ring

private theorem asc1_fast {k l n b a1 : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (c1 t : ℕ) (hcb : c b = true) (ha1 : c a1 = false)
    (h : 2 ≤ k ∧ 2 ≤ l ∧ 1 ≤ b ∧ c1 = k - 1 ∧ 1 ≤ a1 ∧ a1 ≤ n ∧
      c1 * a1 = b * t ∧ 1 ≤ t ∧ t < l ∧ t % 2 = l % 2 ∧ b * (l + t) ≤ n) : False :=
  anchor_shift_contra (a2 := 1) hav h.1 h.2.1 h.2.2.1 hcb (by have := h.2.2.2.1; omega)
    (Or.inr ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, ha1⟩) (Or.inl rfl)
    (by simpa using h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2

private theorem asc2_fast {k l n b a1 a2 : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (c1 c2 t : ℕ) (hcb : c b = true) (ha1 : c a1 = false) (ha2 : c a2 = false)
    (h : 2 ≤ k ∧ 2 ≤ l ∧ 1 ≤ b ∧ c1 + c2 = k - 1 ∧ 1 ≤ a1 ∧ a1 ≤ n ∧ 1 ≤ a2 ∧ a2 ≤ n ∧
      c1 * a1 + c2 * a2 = b * t ∧ 1 ≤ t ∧ t < l ∧ t % 2 = l % 2 ∧ b * (l + t) ≤ n) : False := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact anchor_shift_contra hav h1 h2 h3 hcb h4 (Or.inr ⟨h5, h6, ha1⟩)
    (Or.inr ⟨h7, h8, ha2⟩) h9 h10 h11 h12 h13

private theorem forcesMono_symm {k l m : ℕ} (_hm1 : 1 ≤ m) (hfm : ForcesMono k l m) :
    ∃ N : ℕ, 1 ≤ N ∧ ForcesMono l k N := by
  let N : ℕ := ∏ a ∈ Finset.Icc 1 m, a
  have hN1 : 1 ≤ N := by
    refine Nat.one_le_iff_ne_zero.mpr ?_
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    have h1 := (Finset.mem_Icc.mp ha).1
    omega
  have hdvd : ∀ a : ℕ, 1 ≤ a → a ≤ m → a ∣ N := fun a h1 h2 =>
    Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hq : ∀ a : ℕ, 1 ≤ a → a ≤ m → 1 ≤ N / a ∧ N / a ≤ N ∧ a * (N / a) = N := by
    intro a h1 h2
    have hmul : a * (N / a) = N := Nat.mul_div_cancel' (hdvd a h1 h2)
    have hle : N / a ≤ N := Nat.div_le_self N a
    have hpos : 1 ≤ N / a := by
      rcases Nat.eq_zero_or_pos (N / a) with hz | hp
      · rw [hz, mul_zero] at hmul
        omega
      · exact hp
    exact ⟨hpos, hle, hmul⟩
  refine ⟨N, hN1, fun c => ?_⟩
  let c' : ℕ → Bool := fun a => !(c (N / a))
  rcases hfm c' with ⟨x, y, hx, hy1, hym, hyc, hsum⟩ | ⟨x, y, hx, hy1, hym, hyc, hsum⟩
  · right
    refine ⟨fun i => N / x i, N / y, ?_, (hq y hy1 hym).1, (hq y hy1 hym).2.1, ?_, ?_⟩
    · intro i
      have hqi := hq (x i) (hx i).1 (hx i).2.1
      have hci : c (N / x i) = true := by
        have h := (hx i).2.2
        dsimp only [c'] at h
        cases hcc : c (N / x i) <;> simp_all
      exact ⟨hqi.1, hqi.2.1, hci⟩
    · dsimp only [c'] at hyc
      cases hcc : c (N / y) <;> simp_all
    · have hNp : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hterm : ∀ a : ℕ, 1 ≤ a → a ≤ m → (1 : ℚ) / ((N / a : ℕ) : ℚ) = (a : ℚ) / (N : ℚ) := by
        intro a h1 h2
        have hqa := hq a h1 h2
        have hqp : ((N / a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast : (a : ℚ) * ((N / a : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast hqa.2.2
        rw [div_eq_div_iff hqp hNp, one_mul, hcast]
      calc (∑ i : Fin k, (1 : ℚ) / ((N / x i : ℕ) : ℚ))
          = ∑ i : Fin k, (x i : ℚ) / (N : ℚ) :=
            Finset.sum_congr rfl fun i _ => hterm (x i) (hx i).1 (hx i).2.1
        _ = (∑ i : Fin k, (x i : ℚ)) / (N : ℚ) := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ = (y : ℚ) / (N : ℚ) := by
            have hsc : (∑ i : Fin k, (x i : ℚ)) = (y : ℚ) := by rw [← Nat.cast_sum, hsum]
            rw [hsc]
        _ = (1 : ℚ) / ((N / y : ℕ) : ℚ) := (hterm y hy1 hym).symm
  · left
    refine ⟨fun i => N / x i, N / y, ?_, (hq y hy1 hym).1, (hq y hy1 hym).2.1, ?_, ?_⟩
    · intro i
      have hqi := hq (x i) (hx i).1 (hx i).2.1
      have hci : c (N / x i) = false := by
        have h := (hx i).2.2
        dsimp only [c'] at h
        cases hcc : c (N / x i) <;> simp_all
      exact ⟨hqi.1, hqi.2.1, hci⟩
    · dsimp only [c'] at hyc
      cases hcc : c (N / y) <;> simp_all
    · have hterm : ∀ a : ℕ, 1 ≤ a → a ≤ m → ((N / a : ℕ) : ℚ) = (N : ℚ) * ((1 : ℚ) / (a : ℚ)) := by
        intro a h1 h2
        have hqa := hq a h1 h2
        have hap : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast : (a : ℚ) * ((N / a : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast hqa.2.2
        field_simp
        linarith
      have hrat : (∑ i : Fin l, ((N / x i : ℕ) : ℚ)) = ((N / y : ℕ) : ℚ) := by
        calc (∑ i : Fin l, ((N / x i : ℕ) : ℚ))
            = ∑ i : Fin l, (N : ℚ) * ((1 : ℚ) / (x i : ℚ)) :=
              Finset.sum_congr rfl fun i _ => hterm (x i) (hx i).1 (hx i).2.1
          _ = (N : ℚ) * (∑ i : Fin l, (1 : ℚ) / (x i : ℚ)) := (Finset.mul_sum _ _ _).symm
          _ = (N : ℚ) * ((1 : ℚ) / (y : ℚ)) := by rw [hsum]
          _ = ((N / y : ℕ) : ℚ) := (hterm y hy1 hym).symm
      rw [← Nat.cast_sum] at hrat
      exact Nat.cast_injective hrat

private theorem forcesMono_ge_three_red {k l : ℕ} {c : ℕ → Bool} (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hav : IsAvoiding k l (k * (k + 10) * l) c) (hc1 : c 1 = false) : False := by
  set N : ℕ := k * (k + 10) * l
  have hkp : 1 ≤ k := by omega
  have hlp : 1 ≤ l := by omega
  have hN_pos : 1 ≤ N := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hkk10_pos : 1 ≤ k * (k + 10) := Nat.mul_pos (by omega) (by omega)
  have hkk10_n : k * (k + 10) ≤ N := Nat.le_mul_of_pos_right _ (by omega)
  have hk10l_pos : 1 ≤ (k + 10) * l := Nat.mul_pos (by omega) (by omega)
  have hk10l_n : (k + 10) * l ≤ N := by
    have h1 : k * ((k + 10) * l) = N := by dsimp only [N]; ring
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (le_of_eq h1)
  have hk10_n : k + 10 ≤ N := (Nat.le_mul_of_pos_left _ (by omega)).trans hkk10_n
  have h3kl_n : 3 * k * (l - 1) ≤ N := by
    have h1 : 3 * k ≤ k * (k + 10) := by
      calc 3 * k = k * 3 := by ring
        _ ≤ k * (k + 10) := Nat.mul_le_mul_left k (by omega)
    exact Nat.mul_le_mul h1 (Nat.sub_le l 1)
  have h3l1_n : 3 * (l - 1) ≤ N :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans
      ((by ring : k * (3 * (l - 1)) = 3 * k * (l - 1)) ▸ h3kl_n)
  have hkk1_le : k * (k + 1) * l ≤ N :=
    Nat.mul_le_mul_right l (Nat.mul_le_mul_left k (by omega))
  have hk2l_le : k * k * l ≤ N :=
    (Nat.mul_le_mul_right l (Nat.mul_le_mul_left k (by omega))).trans hkk1_le
  have h2k_k2 : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
  have h2kl_le : 2 * k * l ≤ N := (Nat.mul_le_mul_right l h2k_k2).trans hk2l_le
  have hkl_le : k * l ≤ N :=
    (Nat.mul_le_mul_right l (by omega : k ≤ 2 * k)).trans h2kl_le
  have hkk1_n : k * (k + 1) ≤ N :=
    (Nat.le_mul_of_pos_right (k * (k + 1)) (by omega)).trans hkk1_le
  have hk2_n : k * k ≤ N := (Nat.mul_le_mul_left k (by omega)).trans hkk1_n
  have h2k_n : 2 * k ≤ N := h2k_k2.trans hk2_n
  have h2l_n : 2 * l ≤ N := (Nat.mul_le_mul_right l (by omega : 2 ≤ 2 * k)).trans h2kl_le
  have hkl_pos : 1 ≤ k * l := Nat.mul_pos (by omega) (by omega)
  have hk2_pos : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
  have hk2l_pos : 1 ≤ k * k * l := Nat.mul_pos hk2_pos (by omega)
  have hkk1_pos : 1 ≤ k * (k + 1) := Nat.mul_pos (by omega) (by omega)
  have hA_pos : 1 ≤ k * (k + 1) * (l - 1) := Nat.mul_pos hkk1_pos (by omega)
  have hA_le : k * (k + 1) * (l - 1) ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.sub_le l 1)).trans hkk1_le
  have hB_pos : 1 ≤ (k + 1) * (l - 1) := Nat.mul_pos (by omega) (by omega)
  have hB_le : (k + 1) * (l - 1) ≤ N :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans
      ((by ring : k * ((k + 1) * (l - 1)) = k * (k + 1) * (l - 1)) ▸ hA_le)
  have hck : c k = true := by
    simpa using red_linear_one (l := l) hav hkp (a := 1) (by omega) (by omega) hc1
  have hckl : c (k * l) = false := by
    rw [Nat.mul_comm]
    exact blue_unit_one hav hlp hkp (by linarith) hck
  have hck2l : c (k * k * l) = true := by
    have h1 : k * (k * l) = k * k * l := by ring
    rw [← h1]
    exact red_linear_one (l := l) hav hkp hkl_pos (by linarith) hckl
  have hck2 : c (k * k) = false := by
    have h1 : l * (k * k) = k * k * l := by ring
    rw [← h1] at hck2l
    exact blue_unit_one_rev hav hlp hk2_pos (by omega) hck2l
  have hckp1 : c (k + 1) = true := by
    cases h : c (k + 1)
    · exfalso
      refine not_red_two hav (c1 := k - 1) (c2 := 1) (by omega)
        (Or.inr ⟨by omega, by omega, h⟩) (Or.inr ⟨by omega, hN_pos, hc1⟩)
        hk2_pos hk2_n hck2 ?_
      zify [hkp]
      ring
    · rfl
  have hcA : c (k * (k + 1) * (l - 1)) = false := by
    refine force_red_of_blue_two hav (c1 := 1) (c2 := l - 1) (by omega) (by omega) (by omega)
      ⟨by omega, by omega, hckp1⟩ hA_pos hA_le ⟨hkp, by omega, hck⟩ ?_
    have h1 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA0 : ((k * (k + 1) * (l - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_add_div _ _ h2 hA0, div_eq_div_iff (mul_ne_zero h2 hA0) h1]
    push_cast
    ring
  have hcB : c ((k + 1) * (l - 1)) = true := by
    have hmul : k * ((k + 1) * (l - 1)) = k * (k + 1) * (l - 1) := by ring
    rw [← hmul] at hcA
    exact red_linear_one_rev hav hkp hB_pos (by linarith) hcA
  have hckk1 : c (k * (k + 1)) = false := by
    refine force_red_of_blue_two hav (c1 := l - 1) (c2 := 1) (by omega) (by omega) (by omega)
      ⟨hB_pos, hB_le, hcB⟩ hkk1_pos hkk1_n ⟨hkp, by omega, hck⟩ ?_
    have h1 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB0 : (((k + 1) * (l - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK0 : ((k * (k + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_add_div _ _ hB0 hK0, div_eq_div_iff (mul_ne_zero hB0 hK0) h1]
    push_cast
    ring
  have hc2 : c 2 = true := by
    cases h : c 2
    · exfalso
      refine not_red_three hav (c1 := k - 2) (c2 := 1) (c3 := 1) (by omega)
        (Or.inr ⟨by omega, hN_pos, hc1⟩) (Or.inr ⟨by omega, by omega, h⟩)
        (Or.inr ⟨hk2_pos, hk2_n, hck2⟩) hkk1_pos hkk1_n hckk1 ?_
      zify [show 2 ≤ k by omega]
      ring
    · rfl
  have hc2l : c (2 * l) = false := by
    rw [Nat.mul_comm]
    exact blue_unit_one hav hlp (by omega) (by omega) hc2
  have hc2kl : c (2 * k * l) = true := by
    have h1 : k * (2 * l) = 2 * k * l := by ring
    rw [← h1]
    exact red_linear_one (l := l) hav hkp (by omega) (by linarith) hc2l
  have hc2k : c (2 * k) = false := by
    have h1 : l * (2 * k) = 2 * k * l := by ring
    rw [← h1] at hc2kl
    exact blue_unit_one_rev hav hlp (by omega) (by linarith) hc2kl
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hk_eq : k = 2 * r := by omega
    have hc3r : c (3 * r) = true := by
      cases h : c (3 * r)
      · exfalso
        refine not_red_three hav (c1 := r) (c2 := 1) (c3 := r - 1) (by omega)
          (Or.inr ⟨by omega, hN_pos, hc1⟩) (Or.inr ⟨by omega, by omega, h⟩)
          (Or.inr ⟨by omega, h2k_n, hc2k⟩) hk2_pos hk2_n hck2 ?_
        subst hk_eq
        zify [show 1 ≤ r by omega]
        ring
      · rfl
    have hc3kl : c (3 * k * (l - 1)) = false := by
      refine force_red_of_blue_two hav (c1 := 1) (c2 := l - 1) (by omega) (by omega) (by omega)
        ⟨by omega, by omega, hc3r⟩ (Nat.mul_pos (by omega) (by omega)) h3kl_n
        ⟨hkp, by omega, hck⟩ ?_
      have h3r0 : ((3 * r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3k0 : ((3 * k * (l - 1) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_add_div _ _ h3r0 h3k0, div_eq_div_iff (mul_ne_zero h3r0 h3k0) hk0]
      subst hk_eq
      push_cast
      ring
    have hc3l1 : c (3 * (l - 1)) = true := by
      have h1 : k * (3 * (l - 1)) = 3 * k * (l - 1) := by ring
      rw [← h1] at hc3kl
      exact red_linear_one_rev hav hkp (by omega) (by linarith) hc3kl
    have hc6 : c 6 = false := by
      refine force_red_of_blue_two hav (c1 := l - 1) (c2 := 1) (by omega) (by omega) (by omega)
        ⟨by omega, h3l1_n, hc3l1⟩ (by omega) (by omega) ⟨by omega, by omega, hc2⟩ ?_
      have h3l0 : ((3 * (l - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_add_div _ _ h3l0 (by norm_num), div_eq_div_iff (mul_ne_zero h3l0 (by norm_num))
        (by norm_num)]
      push_cast
      ring
    by_cases hr_eq : r = 2
    · subst hr_eq
      rw [hc3r] at hc6
      cases hc6
    · have hk6 : 6 ≤ k := by omega
      have hck10 : c (k + 10) = true := by
        cases h : c (k + 10)
        · exact False.elim (not_red_two hav (c1 := k - 2) (c2 := 2) (by omega)
            (Or.inr ⟨by omega, hN_pos, hc1⟩) (Or.inr ⟨by omega, by omega, hc6⟩)
            (by omega) hk10_n h (by omega))
        · rfl
      have hck10l : c ((k + 10) * l) = false := by
        rw [Nat.mul_comm]
        exact blue_unit_one hav hlp (by omega) (by linarith) hck10
      have hcN : c (k * (k + 10) * l) = true := by
        have h1 : k * ((k + 10) * l) = k * (k + 10) * l := by ring
        rw [← h1]
        exact red_linear_one (l := l) hav hkp hk10l_pos (by dsimp only [N]; linarith) hck10l
      have hckk10 : c (k * (k + 10)) = false := by
        have h1 : l * (k * (k + 10)) = k * (k + 10) * l := by ring
        rw [← h1] at hcN
        exact blue_unit_one_rev hav hlp hkk10_pos (by dsimp only [N]; linarith) hcN
      refine not_red_four hav (c1 := k - 6) (c2 := 1) (c3 := 4) (c4 := 1) (a1 := 1) (by omega) ?_
        (Or.inr ⟨by omega, by omega, hc6⟩) (Or.inr ⟨by omega, h2k_n, hc2k⟩)
        (Or.inr ⟨hkk1_pos, hkk1_n, hckk1⟩) hkk10_pos hkk10_n hckk10 ?_
      · by_cases h0 : k - 6 = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, hN_pos, hc1⟩
      · zify [hk6]
        ring
  · have hcr1 : c (r + 1) = true := by
      cases h : c (r + 1)
      · exfalso
        refine not_red_three hav (c1 := r) (c2 := r) (c3 := 1) (by omega)
          (Or.inr ⟨by omega, hN_pos, hc1⟩) (Or.inr ⟨by omega, h2k_n, hc2k⟩)
          (Or.inr ⟨by omega, by omega, h⟩) hk2_pos hk2_n hck2 ?_
        subst hr
        ring
      · rfl
    refine not_blue_two hav (c1 := 1) (c2 := l - 1) (by omega)
      (Or.inr ⟨by omega, by omega, hckp1⟩) (Or.inr ⟨hB_pos, hB_le, hcB⟩)
      (by omega) (by omega) hcr1 ?_
    have hk10 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB0 : (((k + 1) * (l - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr0 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkp1_eq : ((k + 1 : ℕ) : ℚ) = (2 : ℚ) * ((r + 1 : ℕ) : ℚ) := by
      subst hr; push_cast; ring
    rw [div_add_div _ _ hk10 hB0, div_eq_div_iff (mul_ne_zero hk10 hB0) hr0]
    simp only [Nat.cast_one, Nat.cast_mul, hkp1_eq]
    ring

private theorem forcesMono_ge_three {k l : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l) :
    ForcesMono k l (k * (k + 10) * l) := by
  set N : ℕ := k * (k + 10) * l
  refine forcesMono_of_no_avoiding fun c hav => ?_
  cases hc1 : c 1
  · exact forcesMono_ge_three_red hk hl hav hc1
  · have hkp : 1 ≤ k := by omega
    have hlp : 1 ≤ l := by omega
    have hkk1_le : k * (k + 1) * l ≤ N :=
      Nat.mul_le_mul_right l (Nat.mul_le_mul_left k (by omega))
    have hk2p1_le : (k * k + 1) * l ≤ N :=
      (Nat.mul_le_mul_right l (by rw [Nat.mul_add, Nat.mul_one]; omega)).trans hkk1_le
    have hk2l_le : k * k * l ≤ N :=
      (Nat.mul_le_mul_right l (Nat.mul_le_mul_left k (by omega))).trans hkk1_le
    have hkp1l_le : (k + 1) * l ≤ N :=
      (Nat.mul_le_mul_right l (by calc k + 1 ≤ 2 * k := by omega
        _ ≤ k * k := Nat.mul_le_mul_right k (by omega))).trans hk2l_le
    have hkl_le : k * l ≤ N :=
      (Nat.mul_le_mul_right l (by omega : k ≤ k + 1)).trans hkp1l_le
    have hl_le : l ≤ N := (Nat.le_mul_of_pos_left l (by omega)).trans hkl_le
    have hkk1_pos : 1 ≤ k * (k + 1) := Nat.mul_pos (by omega) (by omega)
    have hkk1_n : k * (k + 1) ≤ N := (Nat.le_mul_of_pos_right _ (by omega)).trans hkk1_le
    have hk2p1_n : k * k + 1 ≤ N :=
      (show k * k + 1 ≤ k * (k + 1) by rw [Nat.mul_add, Nat.mul_one]; omega).trans hkk1_n
    have hk2_n : k * k ≤ N := (by omega : k * k ≤ k * k + 1).trans hk2p1_n
    have hkp1_n : k + 1 ≤ N := (show k + 1 ≤ k * k by
      calc k + 1 ≤ 2 * k := by omega
        _ ≤ k * k := Nat.mul_le_mul_right k (by omega)).trans hk2_n
    have hk2_pos : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
    have hcl : c l = false := by
      simpa using blue_unit_one hav hlp (by omega) (by omega) hc1
    have hckl : c (k * l) = true := red_linear_one (l := l) hav hkp (by omega) hkl_le hcl
    have hck : c k = false := by
      rw [Nat.mul_comm] at hckl
      exact blue_unit_one_rev hav hlp hkp (by rwa [Nat.mul_comm]) hckl
    have hck2 : c (k * k) = true := red_linear_one (l := l) hav hkp hkp hk2_n hck
    have hck2l : c (k * k * l) = false := by
      have h1 : l * (k * k) = k * k * l := by ring
      rw [← h1]
      exact blue_unit_one hav hlp hk2_pos (by linarith) hck2
    have hckp1l : c ((k + 1) * l) = true := by
      cases h : c ((k + 1) * l)
      · exfalso
        refine not_red_two hav (c1 := k - 1) (c2 := 1) (by omega)
          (Or.inr ⟨Nat.mul_pos (by omega) (by omega), hkp1l_le, h⟩)
          (Or.inr ⟨by omega, hl_le, hcl⟩) (Nat.mul_pos hk2_pos (by omega)) hk2l_le hck2l ?_
        zify [hkp]
        ring
      · rfl
    have hckp1 : c (k + 1) = false := by
      rw [Nat.mul_comm] at hckp1l
      exact blue_unit_one_rev hav hlp (by omega) (by linarith) hckp1l
    have hckk1 : c (k * (k + 1)) = true := red_linear_one (l := l) hav hkp (by omega) hkk1_n hckp1
    have hckk1l : c (k * (k + 1) * l) = false := by
      have h1 : l * (k * (k + 1)) = k * (k + 1) * l := by ring
      rw [← h1]
      exact blue_unit_one hav hlp hkk1_pos (by linarith) hckk1
    have hck2p1 : c (k * k + 1) = true := by
      cases h : c (k * k + 1)
      · exfalso
        refine not_red_two hav (c1 := k - 1) (c2 := 1) (by omega)
          (Or.inr ⟨hkp, by omega, hck⟩) (Or.inr ⟨by omega, by omega, hckp1⟩)
          (by omega) (by omega) h ?_
        zify [hkp]
        ring
      · rfl
    have hck2p1l : c ((k * k + 1) * l) = false := by
      rw [Nat.mul_comm]
      exact blue_unit_one hav hlp (by omega) (by rwa [Nat.mul_comm]) hck2p1
    refine not_red_two hav (c1 := 1) (c2 := k - 1) (by omega)
      (Or.inr ⟨Nat.mul_pos (by omega) (by omega), hk2p1_le, hck2p1l⟩)
      (Or.inr ⟨by omega, hl_le, hcl⟩) (Nat.mul_pos hkk1_pos (by omega)) hkk1_le hckk1l ?_
    zify [hkp]
    ring

private theorem forcesMono_two_two : ForcesMono 2 2 10 := by
  refine forcesMono_of_no_avoiding fun c hav => ?_
  cases hc1 : c 1
  · have hc2 : c 2 = true :=
      red_linear_one hav (k := 2) (a := 1) (by omega) (by omega) (by omega) hc1
    have hc4 : c 4 = false := bu1_fast hav hc2 (by omega)
    have hc5 : c 5 = true := by
      cases h : c 5
      · exact False.elim (not_red_two hav (c1 := 1) (c2 := 1) rfl
          (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inr ⟨by omega, by omega, hc4⟩)
          (by omega) (by omega) h rfl)
      · rfl
    have hc10 : c 10 = false := bu1_fast hav hc5 (by omega)
    cases hc6 : c 6
    · exact not_red_two hav (c1 := 1) (c2 := 1) rfl
        (Or.inr ⟨by omega, by omega, hc4⟩) (Or.inr ⟨by omega, by omega, hc6⟩)
        (by omega) (by omega) hc10 rfl
    · have hc3 : c 3 = false := force_red_of_blue_two hav (c1 := 1) (c2 := 1) rfl
        (by omega) (by omega) ⟨by omega, by omega, hc6⟩ (by omega) (by omega)
        ⟨by omega, by omega, hc2⟩ (by norm_num)
      exact not_red_two hav (c1 := 1) (c2 := 1) rfl
        (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inr ⟨by omega, by omega, hc3⟩)
        (by omega) (by omega) hc4 rfl
  · have hc2 : c 2 = false := bu1_fast hav hc1 (by omega)
    have hc4 : c 4 = true :=
      red_linear_one hav (k := 2) (a := 2) (by omega) (by omega) (by omega) hc2
    have hc8 : c 8 = false := bu1_fast hav hc4 (by omega)
    cases hc3 : c 3
    · have hc5 : c 5 = true := by
        cases h : c 5
        · exact False.elim (not_red_two hav (c1 := 1) (c2 := 1) rfl
            (Or.inr ⟨by omega, by omega, hc2⟩) (Or.inr ⟨by omega, by omega, hc3⟩)
            (by omega) (by omega) h rfl)
        · rfl
      have hc10 : c 10 = false := bu1_fast hav hc5 (by omega)
      exact not_red_two hav (c1 := 1) (c2 := 1) rfl
        (Or.inr ⟨by omega, by omega, hc2⟩) (Or.inr ⟨by omega, by omega, hc8⟩)
        (by omega) (by omega) hc10 rfl
    · have hc6 : c 6 = false := bu1_fast hav hc3 (by omega)
      exact not_red_two hav (c1 := 1) (c2 := 1) rfl
        (Or.inr ⟨by omega, by omega, hc2⟩) (Or.inr ⟨by omega, by omega, hc6⟩)
        (by omega) (by omega) hc8 rfl

/-- Unconditional existence of the off-diagonal Rado number `f(L_k, U_l)` for all `k ≥ 2` and
`l ≥ 2` (following Collier Gaiser and Mykyta Zavhorodko, Theorem 2.6). -/
theorem exists_forcesMono (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ n : ℕ, 1 ≤ n ∧ ForcesMono k l n := by
  by_cases hk3 : 3 ≤ k
  · exact ⟨k * (k + 10) * l, Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega),
      forcesMono_ge_three hk3 hl⟩
  · have hk2 : k = 2 := by omega
    subst hk2
    by_cases hl3 : 3 ≤ l
    · exact forcesMono_symm (k := l) (l := 2) (m := l * (l + 10) * 2)
        (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        (forcesMono_ge_three hl3 (by omega))
    · have hl2 : l = 2 := by omega
      subst hl2
      exact ⟨10, by omega, forcesMono_two_two⟩

/-! ### Baseline and triple-product lower bounds -/

private theorem no_unit_frac_in_band_union_prime {l a b p : ℕ} (hl : 2 ≤ l)
    (ha : 1 ≤ a) (_hab : a ≤ b) (hbl : b < a * l) (hbp : b < p) (hlp : l < p) (hp : p.Prime)
    {x : Fin l → ℕ} {y : ℕ}
    (hx : ∀ i : Fin l, (a ≤ x i ∧ x i ≤ b) ∨ x i = p)
    (hy : (a ≤ y ∧ y ≤ b) ∨ y = p)
    (hsum : (∑ i : Fin l, (1 : ℚ) / (x i : ℚ)) = (1 : ℚ) / (y : ℚ)) : False := by
  have hx_pos : ∀ i : Fin l, 1 ≤ x i := fun i => by rcases hx i with h | h <;> omega
  rcases hy with ⟨hya, hyb⟩ | rfl
  · let S : Finset (Fin l) := Finset.univ.filter (fun i : Fin l => x i = p)
    let T : Finset (Fin l) := Finset.univ.filter (fun i : Fin l => x i ≠ p)
    have hdisj : Disjoint S T := Finset.disjoint_filter_filter_not _ _ _
    have huniv : (Finset.univ : Finset (Fin l)) = S ∪ T := by
      ext i
      simp only [S, T, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    by_cases hS0 : S.card = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hxle : ∀ i : Fin l, x i ≤ b := by
        intro i
        rcases hx i with h | h
        · exact h.2
        · have hmem : i ∈ S := by simp [S, h]
          rw [hSempty] at hmem
          exact False.elim (Finset.notMem_empty i hmem)
      have hbp_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
      have hge : (l : ℚ) / (b : ℚ) ≤ ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
        have h1 : (∑ _i : Fin l, (1 : ℚ) / (b : ℚ)) ≤ ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hx_pos i))
            (Nat.cast_le.mpr (hxle i))
        simpa [div_eq_mul_inv] using h1
      have hgt : (1 : ℚ) / (y : ℚ) < (l : ℚ) / (b : ℚ) := by
        have hyp : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_div_iff₀ hyp hbp_q, one_mul]
        have hnat : b < l * y := lt_of_lt_of_le (by rwa [Nat.mul_comm] : b < l * a)
          (Nat.mul_le_mul_left l hya)
        exact_mod_cast hnat
      linarith
    · have hS1 : 1 ≤ S.card := by omega
      have hSl : S.card ≤ l := (Finset.card_le_univ S).trans (by simp)
      let P : ℕ := ∏ i ∈ T, x i
      have hP_pos : 1 ≤ P := by
        refine Nat.one_le_iff_ne_zero.mpr ?_
        rw [Finset.prod_ne_zero_iff]
        intro i _
        have h1 := hx_pos i
        omega
      have hsplit : (S.card : ℚ) / (p : ℚ) + (∑ i ∈ T, (1 : ℚ) / (x i : ℚ)) =
          (1 : ℚ) / (y : ℚ) := by
        have hSsum : (∑ i ∈ S, (1 : ℚ) / (x i : ℚ)) = (S.card : ℚ) / (p : ℚ) := by
          have hc : (∑ i ∈ S, (1 : ℚ) / (x i : ℚ)) = ∑ _i ∈ S, (1 : ℚ) / (p : ℚ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hi]
          rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [← hSsum, ← Finset.sum_union hdisj, ← huniv, hsum]
      have hTdvd : ∀ i ∈ T, x i ∣ P := fun i hi => Finset.dvd_prod_of_mem (fun j => x j) hi
      let Q : ℕ := ∑ i ∈ T, P / x i
      have hTmul : (P : ℚ) * (∑ i ∈ T, (1 : ℚ) / (x i : ℚ)) = (Q : ℚ) := by
        rw [Finset.mul_sum]
        simp only [Q, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmul : x i * (P / x i) = P := Nat.mul_div_cancel' (hTdvd i hi)
        have hxp : (x i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx_pos i; omega)
        have hcast : (x i : ℚ) * ((P / x i : ℕ) : ℚ) = (P : ℚ) := by exact_mod_cast hmul
        field_simp
        linarith
      have hpp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hyp : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq_q : (y : ℚ) * (P : ℚ) * (S.card : ℚ) + (p : ℚ) * (y : ℚ) * (Q : ℚ) =
          (p : ℚ) * (P : ℚ) := by
        have h1 := congrArg (fun z : ℚ => (p : ℚ) * (y : ℚ) * ((P : ℚ) * z)) hsplit
        simp only [mul_add] at h1
        have hL1 : (p : ℚ) * (y : ℚ) * ((P : ℚ) * ((S.card : ℚ) / (p : ℚ))) =
            (y : ℚ) * (P : ℚ) * (S.card : ℚ) := by
          field_simp
        have hL2 : (p : ℚ) * (y : ℚ) * ((P : ℚ) * (∑ i ∈ T, (1 : ℚ) / (x i : ℚ))) =
            (p : ℚ) * (y : ℚ) * (Q : ℚ) := by
          rw [hTmul]
        have hR : (p : ℚ) * (y : ℚ) * ((P : ℚ) * ((1 : ℚ) / (y : ℚ))) =
            (p : ℚ) * (P : ℚ) := by
          field_simp
        linarith
      have heq_nat : y * P * S.card + p * (y * Q) = p * P := by
        have hq' : ((y * P * S.card + p * (y * Q) : ℕ) : ℚ) = ((p * P : ℕ) : ℚ) := by
          push_cast
          linarith
        exact_mod_cast hq'
      have hle_PQ : y * Q ≤ P := by
        have h1 : p * (y * Q) ≤ p * P := by omega
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hdvd_prod : p ∣ y * P * S.card :=
        ⟨P - y * Q, by rw [Nat.mul_sub_left_distrib]; omega⟩
      rcases hp.dvd_mul.mp hdvd_prod with hypP | hS
      · rcases hp.dvd_mul.mp hypP with hpy | hpP
        · exact absurd (Nat.le_of_dvd (by omega) hpy) (by omega)
        · have hpP' : ∃ i ∈ T, p ∣ x i := by
            dsimp only [P] at hpP
            revert hpP
            refine Finset.induction_on T (fun h => by
              rw [Finset.prod_empty] at h
              exact absurd (Nat.le_of_dvd (by omega) h) (by have := hp.two_le; omega))
              fun j s hjs ih h => ?_
            rw [Finset.prod_insert hjs] at h
            rcases hp.dvd_mul.mp h with hj | hs
            · exact ⟨j, Finset.mem_insert_self j s, hj⟩
            · rcases ih hs with ⟨i, his, hi⟩
              exact ⟨i, Finset.mem_insert_of_mem his, hi⟩
          have hpP := hpP'
          rcases hpP with ⟨i, hiT, hpxi⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
          have hxib : x i ≤ b := (hx i).resolve_right hiT |>.2
          exact absurd (Nat.le_of_dvd (hx_pos i) hpxi) (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) hS) (by omega)
  · have hpp : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr (by omega)
    have hge : (l : ℚ) / (y : ℚ) ≤ ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
      have h1 : (∑ _i : Fin l, (1 : ℚ) / (y : ℚ)) ≤ ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : x i ≤ y := by rcases hx i with h | h <;> omega
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hx_pos i)) (Nat.cast_le.mpr hle)
      simpa [div_eq_mul_inv] using h1
    have hgt : (1 : ℚ) / (y : ℚ) < (l : ℚ) / (y : ℚ) :=
      div_lt_div_of_pos_right (by exact_mod_cast (show 1 < l by omega)) hpp
    linarith

private theorem no_red_in_two_blocks {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    {x : Fin k → ℕ} {y : ℕ}
    (hx : ∀ i : Fin k, (1 ≤ x i ∧ x i ≤ k - 1) ∨ (k * l ≤ x i ∧ x i ≤ k * l + k - 2))
    (hy : (1 ≤ y ∧ y ≤ k - 1) ∨ (k * l ≤ y ∧ y ≤ k * l + k - 2))
    (hsum : (∑ i : Fin k, x i) = y) : False := by
  let Hi : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => k * l ≤ x i)
  let Lo : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ k * l ≤ x i)
  have hdisj : Disjoint Hi Lo := Finset.disjoint_filter_filter_not _ _ _
  have huniv : (Finset.univ : Finset (Fin k)) = Hi ∪ Lo := by
    ext i
    simp only [Lo, Hi, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hcards : Hi.card + Lo.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, ← huniv, Finset.card_univ, Fintype.card_fin]
  by_cases hH0 : Hi.card = 0
  · have hHempty : Hi = ∅ := Finset.card_eq_zero.mp hH0
    have hxlo : ∀ i : Fin k, 1 ≤ x i ∧ x i ≤ k - 1 := by
      intro i
      rcases hx i with h | h
      · exact h
      · have hm : i ∈ Hi := by simp [Hi, h.1]
        rw [hHempty] at hm
        exact False.elim (Finset.notMem_empty i hm)
    have hge : k ≤ ∑ i : Fin k, x i := by
      have h1 : (∑ _i : Fin k, 1) ≤ ∑ i : Fin k, x i :=
        Finset.sum_le_sum fun i _ => (hxlo i).1
      simpa using h1
    have hle : (∑ i : Fin k, x i) ≤ k * (k - 1) := by
      have h1 : (∑ i : Fin k, x i) ≤ ∑ _i : Fin k, (k - 1) :=
        Finset.sum_le_sum fun i _ => (hxlo i).2
      simpa using h1
    have hlt_kl : k * (k - 1) < k * l := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rcases hy with hy1 | hy2 <;> omega
  · have hH1 : 1 ≤ Hi.card := by omega
    have hsum_split : (∑ i : Fin k, x i) = (∑ i ∈ Hi, x i) + (∑ i ∈ Lo, x i) := by
      conv_lhs => rw [huniv]
      exact Finset.sum_union hdisj
    have hHi_ge : Hi.card * (k * l) ≤ ∑ i ∈ Hi, x i := by
      have h1 : (∑ _i ∈ Hi, k * l) ≤ ∑ i ∈ Hi, x i := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      simpa using h1
    have hLo_ge : Lo.card ≤ ∑ i ∈ Lo, x i := by
      have hkl2 : k ≤ k * l := Nat.le_mul_of_pos_right k (by omega)
      have h1 : (∑ _i ∈ Lo, 1) ≤ ∑ i ∈ Lo, x i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases hx i with h | h <;> omega
      simpa using h1
    have hkl2 : k ≤ k * l := Nat.le_mul_of_pos_right k (by omega)
    have htot_ge : k * l + k - 1 ≤ ∑ i : Fin k, x i := by
      by_cases hH2 : 2 ≤ Hi.card
      · have h2 : 2 * (k * l) ≤ Hi.card * (k * l) := Nat.mul_le_mul_right _ hH2
        omega
      · have hHeq : Hi.card = 1 := by omega
        have hLoeq : Lo.card = k - 1 := by omega
        rw [hHeq, one_mul] at hHi_ge
        omega
    have hsum_ge : k * l + k - 1 ≤ y := hsum ▸ htot_ge
    rcases hy with hy1 | hy2 <;> omega

/-- Baseline lower bounds of Collier Gaiser and Mykyta Zavhorodko (Theorem 4.1 and Remark 4.2):
for `2 ≤ k ≤ l`, `offDiagRado k l ≥ k * l + k - 1`, strengthened to `k * l + k` when
`k * l + k - 1` is prime, and to `2 * l + 3` when `k = 2` and `2 * l + 1` is prime. -/
theorem lower_bound_le (k l : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) :
    k * l + k - 1 ≤ offDiagRado k l ∧
      (Nat.Prime (k * l + k - 1) → k * l + k ≤ offDiagRado k l) ∧
      (k = 2 → Nat.Prime (2 * l + 1) → 2 * l + 3 ≤ offDiagRado k l) := by
  have hl : 2 ≤ l := hk.trans hkl
  have hkl4 : 2 * k ≤ k * l := by rw [Nat.mul_comm 2 k]; exact Nat.mul_le_mul_left k hl
  have hex := exists_forcesMono k l hk hl
  refine ⟨?_, ?_, ?_⟩
  · refine le_offDiagRado_of_forall hex fun n hn1 hfn => ?_
    by_contra hlt
    have hn : n ≤ k * l + k - 2 := by omega
    let c : ℕ → Bool := fun a => (Nat.ble k a) && (Nat.ble a (k * l - 1))
    have hc_iff : ∀ a : ℕ, c a = true ↔ k ≤ a ∧ a ≤ k * l - 1 := fun a => by
      simp only [c, Bool.and_eq_true, Nat.ble_eq]
    rcases hfn c with ⟨x, y, hx, hy1, hyn, hyc, hsum⟩ | ⟨x, y, hx, hy1, hyn, hyc, hsum⟩
    · refine no_red_in_two_blocks hk hkl (x := x) (y := y) ?_ ?_ hsum
      · intro i
        have hxi := hx i
        have hnot : ¬ (k ≤ x i ∧ x i ≤ k * l - 1) := fun h => by
          have ht := (hc_iff (x i)).mpr h; rw [hxi.2.2] at ht; cases ht
        omega
      · have hnot : ¬ (k ≤ y ∧ y ≤ k * l - 1) := fun h => by
          have ht := (hc_iff y).mpr h; rw [hyc] at ht; cases ht
        omega
    · have hbx : ∀ i : Fin l, k ≤ x i ∧ x i ≤ k * l - 1 := fun i => (hc_iff (x i)).mp (hx i).2.2
      have hby : k ≤ y ∧ y ≤ k * l - 1 := (hc_iff y).mp hyc
      have hbp : (0 : ℚ) < ((k * l - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hge : (l : ℚ) / ((k * l - 1 : ℕ) : ℚ) ≤ ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
        have h1 : (∑ _i : Fin l, (1 : ℚ) / ((k * l - 1 : ℕ) : ℚ)) ≤
            ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) :=
          Finset.sum_le_sum fun i _ =>
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (by have := (hbx i).1; omega))
              (Nat.cast_le.mpr (hbx i).2)
        simpa [div_eq_mul_inv] using h1
      have hgt : (1 : ℚ) / (y : ℚ) < (l : ℚ) / ((k * l - 1 : ℕ) : ℚ) := by
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) hbp, one_mul]
        have h1 : k * l ≤ l * y := by rw [Nat.mul_comm l y]; exact Nat.mul_le_mul_right l hby.1
        have hnat : k * l - 1 < l * y := by omega
        exact_mod_cast hnat
      linarith
  · intro hp
    refine le_offDiagRado_of_forall hex fun n _ hfn => ?_
    by_contra hlt
    have hn : n ≤ k * l + k - 1 := by omega
    let c : ℕ → Bool := fun a =>
      ((Nat.ble k a) && (Nat.ble a (k * l - 1))) || (a == k * l + k - 1)
    have hc_iff : ∀ a : ℕ, c a = true ↔ (k ≤ a ∧ a ≤ k * l - 1) ∨ a = k * l + k - 1 := fun a => by
      simp only [c, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
    rcases hfn c with ⟨x, y, hx, hy1, hyn, hyc, hsum⟩ | ⟨x, y, hx, hy1, hyn, hyc, hsum⟩
    · refine no_red_in_two_blocks hk hkl (x := x) (y := y) ?_ ?_ hsum
      · intro i
        have hxi := hx i
        have hnot : ¬ ((k ≤ x i ∧ x i ≤ k * l - 1) ∨ x i = k * l + k - 1) := fun h => by
          have ht := (hc_iff (x i)).mpr h; rw [hxi.2.2] at ht; cases ht
        omega
      · have hnot : ¬ ((k ≤ y ∧ y ≤ k * l - 1) ∨ y = k * l + k - 1) := fun h => by
          have ht := (hc_iff y).mpr h; rw [hyc] at ht; cases ht
        omega
    · have hkl2 : k * l + k - 1 < 2 * (k * l) := by omega
      have hkl_l : l * k = k * l := Nat.mul_comm l k
      have h2l_kl : 2 * l ≤ k * l := Nat.mul_le_mul_right l hk
      refine no_unit_frac_in_band_union_prime hl (a := k) (b := k * l - 1) (p := k * l + k - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hp
        (fun i => (hc_iff (x i)).mp (hx i).2.2) ((hc_iff y).mp hyc) hsum
  · intro hk2 hp
    subst hk2
    refine le_offDiagRado_of_forall hex fun n _ hfn => ?_
    by_contra hlt
    have hn : n ≤ 2 * l + 2 := by omega
    let c : ℕ → Bool := fun a =>
      ((Nat.ble 2 a) && (Nat.ble a (2 * l - 1))) || (a == 2 * l + 1)
    have hc_iff : ∀ a : ℕ, c a = true ↔ (2 ≤ a ∧ a ≤ 2 * l - 1) ∨ a = 2 * l + 1 := fun a => by
      simp only [c, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
    rcases hfn c with ⟨x, y, hx, hy1, hyn, hyc, hsum⟩ | ⟨x, y, hx, hy1, hyn, hyc, hsum⟩
    · have hred : ∀ a : ℕ, 1 ≤ a → a ≤ n → c a = false →
          a = 1 ∨ a = 2 * l ∨ a = 2 * l + 2 := by
        intro a ha1 han hca
        have hnot : ¬ ((2 ≤ a ∧ a ≤ 2 * l - 1) ∨ a = 2 * l + 1) := fun h => by
          have ht := (hc_iff a).mpr h; rw [hca] at ht; cases ht
        omega
      have hx0 := hred (x 0) (hx 0).1 (hx 0).2.1 (hx 0).2.2
      have hx1 := hred (x 1) (hx 1).1 (hx 1).2.1 (hx 1).2.2
      have hy0 := hred y hy1 hyn hyc
      have hs2 : x 0 + x 1 = y := by simpa [Fin.sum_univ_two] using hsum
      omega
    · refine no_unit_frac_in_band_union_prime hl (a := 2) (b := 2 * l - 1) (p := 2 * l + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hp
        (fun i => (hc_iff (x i)).mp (hx i).2.2) ((hc_iff y).mp hyc) hsum

/-- Universal triple-product lower bound toward Open Problem 5.2 of Collier Gaiser and Mykyta
Zavhorodko: for all integers `k > l ≥ 3`, `offDiagRado k l ≥ 3 * k * l`, ruling out
`h ∈ {l - 1, l}` in the conjectured form `k * l * (l - h + 1)`. -/
theorem lower_bound_gt_three (k l : ℕ) (hl : 3 ≤ l) (hlk : l < k) :
    3 * k * l ≤ offDiagRado k l := by
  have hex := exists_forcesMono k l (by omega) (by omega)
  refine le_offDiagRado_of_forall hex fun n _ hfn => ?_
  by_contra hlt
  have hn : n ≤ 3 * k * l - 1 := by omega
  let c : ℕ → Bool := fun a => !((Nat.ble 3 a) && (Nat.ble a (3 * k - 1)))
  have hc_false : ∀ a : ℕ, c a = false ↔ 3 ≤ a ∧ a ≤ 3 * k - 1 := fun a => by
    simp only [c, Bool.not_eq_false', Bool.and_eq_true, Nat.ble_eq]
  rcases hfn c with ⟨x, y, hx, _, _, hyc, hsum⟩ | ⟨x, y, hx, hy1, hyn, hyc, hsum⟩
  · have hrx : ∀ i : Fin k, 3 ≤ x i ∧ x i ≤ 3 * k - 1 := fun i => (hc_false (x i)).mp (hx i).2.2
    have hry : 3 ≤ y ∧ y ≤ 3 * k - 1 := (hc_false y).mp hyc
    have hge : 3 * k ≤ ∑ i : Fin k, x i := by
      have h1 : (∑ _i : Fin k, 3) ≤ ∑ i : Fin k, x i :=
        Finset.sum_le_sum fun i _ => (hrx i).1
      simpa [Nat.mul_comm] using h1
    omega
  · have hblue : ∀ a : ℕ, 1 ≤ a → a ≤ n → c a = true →
        a = 1 ∨ a = 2 ∨ (3 * k ≤ a ∧ a ≤ 3 * k * l - 1) := by
      intro a ha1 han hca
      have hnot : ¬ (3 ≤ a ∧ a ≤ 3 * k - 1) := fun h => by
        have hf := (hc_false a).mpr h; rw [hca] at hf; cases hf
      omega
    have hpos : ∀ i : Fin l, (0 : ℚ) < (1 : ℚ) / (x i : ℚ) := fun i =>
      one_div_pos.mpr (Nat.cast_pos.mpr (by have := (hx i).1; omega))
    have hby := hblue y hy1 hyn hyc
    rcases hby with rfl | rfl | ⟨hy_lo, _⟩
    · by_cases hex1 : ∃ i : Fin l, x i = 1
      · rcases hex1 with ⟨i0, hi0⟩
        have hgt : (1 : ℚ) < ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0]
          have hj : ∃ j : Fin l, j ≠ i0 := by
            by_cases h0 : i0.1 = 0
            · exact ⟨⟨1, by omega⟩, fun heq => by
                have := congrArg Fin.val heq; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun heq => by
                have := congrArg Fin.val heq; dsimp at this; omega⟩
          rcases hj with ⟨j, hjne⟩
          have hmem : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩
          have hsp : (0 : ℚ) < ∑ i ∈ Finset.univ.erase i0, (1 : ℚ) / (x i : ℚ) :=
            Finset.sum_pos (fun i _ => hpos i) ⟨j, hmem⟩
          simp only [Nat.cast_one, div_one]
          linarith
        simp only [Nat.cast_one, div_one] at hsum
        linarith
      · let S2 : Finset (Fin l) := Finset.univ.filter (fun i : Fin l => x i = 2)
        let SL : Finset (Fin l) := Finset.univ.filter (fun i : Fin l => x i ≠ 2)
        have hdisj : Disjoint S2 SL := Finset.disjoint_filter_filter_not _ _ _
        have huniv : (Finset.univ : Finset (Fin l)) = S2 ∪ SL := by
          ext i
          simp only [S2, SL, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            true_iff]
          exact em _
        have hcards : S2.card + SL.card = l := by
          rw [← Finset.card_union_of_disjoint hdisj, ← huniv, Finset.card_univ, Fintype.card_fin]
        have hsplit : (∑ i : Fin l, (1 : ℚ) / (x i : ℚ)) =
            (S2.card : ℚ) / 2 + ∑ i ∈ SL, (1 : ℚ) / (x i : ℚ) := by
          conv_lhs => rw [huniv]
          rw [Finset.sum_union hdisj]
          congr 1
          have hc : (∑ i ∈ S2, (1 : ℚ) / (x i : ℚ)) = ∑ _i ∈ S2, (1 : ℚ) / 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        by_cases hcard2 : 2 ≤ S2.card
        · by_cases hcard3 : 3 ≤ S2.card
          · have hge1 : (3 : ℚ) / 2 ≤ (S2.card : ℚ) / 2 := by
              have h3 : (3 : ℚ) ≤ (S2.card : ℚ) := by exact_mod_cast hcard3
              linarith
            have hge2 : (0 : ℚ) ≤ ∑ i ∈ SL, (1 : ℚ) / (x i : ℚ) :=
              Finset.sum_nonneg fun i _ => le_of_lt (hpos i)
            simp only [Nat.cast_one, div_one] at hsum
            linarith
          · have hS2eq : S2.card = 2 := by omega
            have hSLne : SL.Nonempty := Finset.card_pos.mp (by omega)
            have hSLpos : (0 : ℚ) < ∑ i ∈ SL, (1 : ℚ) / (x i : ℚ) :=
              Finset.sum_pos (fun i _ => hpos i) hSLne
            rw [hS2eq] at hsplit
            simp only [Nat.cast_one, div_one, Nat.cast_ofNat] at hsum hsplit
            linarith
        · have hS2le : (S2.card : ℚ) ≤ 1 := by exact_mod_cast (show S2.card ≤ 1 by omega)
          have hSL_bound : (∑ i ∈ SL, (1 : ℚ) / (x i : ℚ)) ≤
              (SL.card : ℚ) / ((3 * k : ℕ) : ℚ) := by
            have h1 : (∑ i ∈ SL, (1 : ℚ) / (x i : ℚ)) ≤
                ∑ _i ∈ SL, (1 : ℚ) / ((3 * k : ℕ) : ℚ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hbi := hblue (x i) (hx i).1 (hx i).2.1 (hx i).2.2
              have hge3k : 3 * k ≤ x i := by
                rcases hbi with h1 | h2 | h3
                · exact False.elim (hex1 ⟨i, h1⟩)
                · exact False.elim (hi h2)
                · exact h3.1
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hge3k)
            simpa [div_eq_mul_inv] using h1
          have hSL_lt : (SL.card : ℚ) / ((3 * k : ℕ) : ℚ) < (1 : ℚ) / 3 := by
            have h3kp : (0 : ℚ) < ((3 * k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
            rw [div_lt_div_iff₀ h3kp (by norm_num), one_mul]
            exact_mod_cast (show SL.card * 3 < 3 * k by omega)
          simp only [Nat.cast_one, div_one] at hsum
          linarith
    · by_cases hex12 : ∃ i : Fin l, x i ≤ 2
      · rcases hex12 with ⟨i0, hi0⟩
        have hgt : (1 : ℚ) / 2 < ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hi0_ge : (1 : ℚ) / 2 ≤ (1 : ℚ) / (x i0 : ℚ) :=
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (by have := (hx i0).1; omega))
              (by exact_mod_cast hi0)
          have hne : (Finset.univ.erase i0).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro he
            have hc := congrArg Finset.card he
            simp at hc
            omega
          have hsp : (0 : ℚ) < ∑ i ∈ Finset.univ.erase i0, (1 : ℚ) / (x i : ℚ) :=
            Finset.sum_pos (fun i _ => hpos i) hne
          linarith
        simp only [Nat.cast_ofNat] at hsum
        linarith
      · have hle : (∑ i : Fin l, (1 : ℚ) / (x i : ℚ)) ≤ (l : ℚ) / ((3 * k : ℕ) : ℚ) := by
          have h1 : (∑ i : Fin l, (1 : ℚ) / (x i : ℚ)) ≤
              ∑ _i : Fin l, (1 : ℚ) / ((3 * k : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hbi := hblue (x i) (hx i).1 (hx i).2.1 (hx i).2.2
            have h3k : 3 * k ≤ x i := by
              rcases hbi with h1 | h2 | h3
              · exact False.elim (hex12 ⟨i, by omega⟩)
              · exact False.elim (hex12 ⟨i, by omega⟩)
              · exact h3.1
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr h3k)
          simpa [div_eq_mul_inv] using h1
        have hlt2 : (l : ℚ) / ((3 * k : ℕ) : ℚ) < (1 : ℚ) / 2 := by
          rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num), one_mul]
          exact_mod_cast (show l * 2 < 3 * k by omega)
        simp only [Nat.cast_ofNat] at hsum
        linarith
    · have hbp : (0 : ℚ) < ((3 * k * l - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr
        (by have := Nat.mul_pos (show 0 < k by omega) (show 0 < l by omega); omega)
      have hge : (l : ℚ) / ((3 * k * l - 1 : ℕ) : ℚ) ≤ ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) := by
        have h1 : (∑ _i : Fin l, (1 : ℚ) / ((3 * k * l - 1 : ℕ) : ℚ)) ≤
            ∑ i : Fin l, (1 : ℚ) / (x i : ℚ) :=
          Finset.sum_le_sum fun i _ =>
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (by have := (hx i).1; omega))
              (Nat.cast_le.mpr ((hx i).2.1.trans hn))
        simpa [div_eq_mul_inv] using h1
      have hgt : (1 : ℚ) / (y : ℚ) < (l : ℚ) / ((3 * k * l - 1 : ℕ) : ℚ) := by
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) hbp, one_mul]
        have h1 : 3 * k * l ≤ l * y := by rw [Nat.mul_comm l y]; exact Nat.mul_le_mul_right l hy_lo
        have hnat : 3 * k * l - 1 < l * y := by omega
        exact_mod_cast hnat
      linarith

/-! ### Universal elimination of `c 1 = true` on `{1, ..., k * l}` -/

private theorem quad_lin_bounds {k l n : ℕ} (hk : 2 ≤ k) (hl : 4 * k ^ 2 + 10 ≤ l)
    (hkl : k * l ≤ n) :
    2 * l ≤ n ∧ 8 * k + 10 ≤ l ∧ 26 ≤ l ∧ (k - 1) * l + l = k * l := by
  have hk2 : 2 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk
  have h2l : 2 * l ≤ k * l := Nat.mul_le_mul_right l hk
  have hsub : (k - 1) * l + l = k * l := by
    calc (k - 1) * l + l = (k - 1 + 1) * l := by ring
      _ = k * l := by rw [Nat.sub_add_cancel (by omega)]
  exact ⟨h2l.trans hkl, by omega, by omega, hsub⟩

private theorem no_first_blue_even_odd {k l n rk : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 2 ≤ k) (hk_even : k = 2 * rk) (hl_big : 4 * k ^ 2 + 10 ≤ l) (hlodd : l % 2 = 1)
    (hkl_le : k * l ≤ n) (hc1 : c 1 = true) (hck : c k = false) : False := by
  rcases quad_lin_bounds hk hl_big hkl_le with ⟨h2l_n, h8k_l, _, _⟩
  have hall_odd : ∀ u : ℕ, 1 ≤ u → u ≤ 3 * k ^ 2 + 9 → u % 2 = 1 → c u = true := by
    intro u hu1 hub huodd
    cases hcu : c u
    · exfalso
      have hs_odd : ((k - 2) * k + u) % 2 = 1 := by
        have h1 : (k - 2) * k = 2 * ((k - 2) * rk) := by rw [hk_even]; ring
        omega
      have hs_lt : (k - 2) * k + u < l := by
        have h1 : (k - 2) * k ≤ k ^ 2 := by
          calc (k - 2) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
            _ = k ^ 2 := by ring
        omega
      refine anchor_shift_contra hav hk (by omega) (b := 1) (c1 := k - 2) (c2 := 1)
        (a1 := k) (a2 := u) (t := (k - 2) * k + u) (by omega) hc1 (by omega) ?_
        (Or.inr ⟨hu1, by omega, hcu⟩) (by simp) (by omega) hs_lt (by omega) ?_
      · by_cases h0 : k - 2 = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, by omega, hck⟩
      · simp only [one_mul]
        omega
    · rfl
  have hc3 : c 3 = true := hall_odd 3 (by omega) (by omega) (by omega)
  cases hc6 : c 6
  · by_cases hk4 : 4 ≤ k
    · have h4l_n : 4 * l ≤ n := (Nat.mul_le_mul_right l hk4).trans hkl_le
      have h3odd_ub : 3 * (2 * k - 1) ≤ 3 * k ^ 2 + 9 := by
        have h1 : 2 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
        omega
      have hw1 : c (3 * l - 6) = false := by
        exact frb2_nat hav 2 (l - 2) hc3 hc1 (by omega) (by omega)
      have h3odd : c (3 * (2 * k - 1)) = true :=
        hall_odd (3 * (2 * k - 1)) (by omega) h3odd_ub (by omega)
      have hw2 : c (3 * l - 6 * k) = false := by
        refine force_red_of_blue_three hav (c1 := 1) (c2 := 2 * k - 1) (c3 := l - 2 * k)
          (by omega) ⟨by omega, by omega, hc3⟩ ⟨by omega, by omega, h3odd⟩
          (by omega) (by omega) ⟨by omega, by omega, hc1⟩ ?_
        have ha0 : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
        have hb0 : ((3 * (2 * k - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc0 : (3 : ℚ) * ((l - 2 * k : ℕ) : ℚ) ≠ 0 :=
          mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
        have h3 : ((3 * l - 6 * k : ℕ) : ℚ) = (3 : ℚ) * ((l - 2 * k : ℕ) : ℚ) := by
          zify [show 2 * k ≤ l by omega, show 6 * k ≤ 3 * l by omega]; ring
        rw [h3, div_add_div _ _ ha0 hb0, div_add_div _ _ (mul_ne_zero ha0 hb0) hc0,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) (by norm_num)]
        push_cast
        ring
      exact nr2_fast hav (k - 1) 1 hc6 hw2 hw1 (by omega)
    · have hk2 : k = 2 := by omega
      subst hk2
      have hc4 : c 4 = true := rl1_fast (l := l) hav hck (by omega)
      have hc12 : c 12 = true := rl1_fast (l := l) hav hc6 (by omega)
      have hw1 : c (2 * l - 4) = false := by
        exact frb2_nat hav 2 (l - 2) hc4 hc1 (by omega) (by omega)
      have hw2 : c (2 * l - 6) = false := by
        refine force_red_of_blue_three hav (c1 := 1) (c2 := 2) (c3 := l - 3) (by omega)
          ⟨by omega, by omega, hc3⟩ ⟨by omega, by omega, hc12⟩
          (by omega) (by omega) ⟨by omega, by omega, hc1⟩ ?_
        have h1 : (0 : ℚ) < ((l - 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have h2 : ((2 * l - 6 : ℕ) : ℚ) = (2 : ℚ) * ((l - 3 : ℕ) : ℚ) := by
          zify [show 3 ≤ l by omega, show 6 ≤ 2 * l by omega]
          ring
        rw [h2, div_add_div _ _ (by positivity) (by positivity),
          div_add_div _ _ (by positivity) (by positivity),
          div_eq_div_iff (by positivity) (by positivity)]
        push_cast
        ring
      exact nr2_fast hav 1 1 hck hw2 hw1 (by omega)
  · set D : ℕ := rk * (k - 1)
    have h2D : 2 * D = (k - 1) * k := by dsimp only [D]; rw [hk_even]; ring
    have hDle : D ≤ k ^ 2 := by
      have h1 : (k - 1) * k ≤ k ^ 2 := by
        calc (k - 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
          _ = k ^ 2 := by ring
      omega
    by_cases hDodd : D % 2 = 1
    · have hw1 : c (2 * l - 6) = false := by
        exact frb2_nat hav 3 (l - 3) hc6 hc1 (by omega) (by omega)
      have h3D : c (3 * (D + 2)) = true := hall_odd (3 * (D + 2)) (by omega) (by omega) (by omega)
      have hw2 : c (2 * l - 6 - 2 * D) = false := by
        refine force_red_of_blue_three hav (c1 := 1) (c2 := D + 2) (c3 := l - (D + 3))
          (by omega) ⟨by omega, by omega, hc6⟩ ⟨by omega, by omega, h3D⟩
          (by omega) (by omega) ⟨by omega, by omega, hc1⟩ ?_
        have h1 : (0 : ℚ) < ((D + 2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have h2 : (0 : ℚ) < ((l - (D + 3) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have h3 : ((2 * l - 6 - 2 * D : ℕ) : ℚ) = (2 : ℚ) * ((l - (D + 3) : ℕ) : ℚ) := by
          zify [show D + 3 ≤ l by omega, show 2 * D ≤ 2 * l - 6 by omega,
            show 6 ≤ 2 * l by omega]
          ring
        rw [h3, div_add_div _ _ (by positivity) (by positivity),
          div_add_div _ _ (by positivity) (by positivity),
          div_eq_div_iff (by positivity) (by positivity)]
        push_cast
        ring
      exact nr2_fast hav (k - 1) 1 hck hw2 hw1 (by omega)
    · have hw1 : c (2 * l - 4) = false := by
        refine force_red_of_blue_three hav (c1 := 1) (c2 := 1) (c3 := l - 2) (by omega)
          ⟨by omega, by omega, hc6⟩ ⟨by omega, by omega, hc3⟩
          (by omega) (by omega) ⟨by omega, by omega, hc1⟩ ?_
        have h1 : (0 : ℚ) < ((l - 2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have h2 : ((2 * l - 4 : ℕ) : ℚ) = (2 : ℚ) * ((l - 2 : ℕ) : ℚ) := by
          zify [show 2 ≤ l by omega, show 4 ≤ 2 * l by omega]
          ring
        rw [h2, div_add_div _ _ (by positivity) (by positivity),
          div_add_div _ _ (by positivity) (by positivity),
          div_eq_div_iff (by positivity) (by positivity)]
        push_cast
        ring
      have h3D : c (3 * (D + 1)) = true := hall_odd (3 * (D + 1)) (by omega) (by omega) (by omega)
      have hw2 : c (2 * l - 4 - 2 * D) = false := by
        refine force_red_of_blue_three hav (c1 := 1) (c2 := D + 1) (c3 := l - (D + 2))
          (by omega) ⟨by omega, by omega, hc6⟩ ⟨by omega, by omega, h3D⟩
          (by omega) (by omega) ⟨by omega, by omega, hc1⟩ ?_
        have h1 : (0 : ℚ) < ((D + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have h2 : (0 : ℚ) < ((l - (D + 2) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have h3 : ((2 * l - 4 - 2 * D : ℕ) : ℚ) = (2 : ℚ) * ((l - (D + 2) : ℕ) : ℚ) := by
          zify [show D + 2 ≤ l by omega, show 2 * D ≤ 2 * l - 4 by omega,
            show 4 ≤ 2 * l by omega]
          ring
        rw [h3, div_add_div _ _ (by positivity) (by positivity),
          div_add_div _ _ (by positivity) (by positivity),
          div_eq_div_iff (by positivity) (by positivity)]
        push_cast
        ring
      exact nr2_fast hav (k - 1) 1 hck hw2 hw1 (by omega)

private theorem no_first_blue_core {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 2 ≤ k) (hkl_le : k * l ≤ n)
    (hl : (k = 3 ∧ 23 ≤ l) ∨ 4 * k ^ 2 + 10 ≤ l) : c 1 = false := by
  cases hc1 : c 1
  · rfl
  · exfalso
    have hl23 : 23 ≤ l := by
      rcases hl with ⟨_, h⟩ | h
      · omega
      · have := Nat.mul_le_mul hk hk; rw [sq] at h; omega
    have h2l_n : 2 * l ≤ n := (Nat.mul_le_mul_right l hk).trans hkl_le
    have hk_le_kl : 2 * k ≤ k * l := by
      rw [Nat.mul_comm 2 k]; exact Nat.mul_le_mul_left k (by omega)
    have hcl : c l = false := by
      simpa using bu1_fast hav hc1 (by omega)
    have hckl : c (k * l) = true :=
      red_linear_one (l := l) hav (by omega) (by omega) hkl_le hcl
    have hck : c k = false := by
      rw [Nat.mul_comm] at hckl
      exact blue_unit_one_rev hav (by omega) (by omega) (by linarith) hckl
    by_cases hleven : l % 2 = 0
    · have ht_par : ((k - 1) * k) % 2 = 0 := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · have h1 : (k - 1) * k = 2 * ((k - 1) * r) := by
            rw [show k = 2 * r by omega]; ring
          omega
        · have h1 : (k - 1) * k = 2 * (r * k) := by
            rw [show k - 1 = 2 * r by omega]; ring
          omega
      have ht_pos : 1 ≤ (k - 1) * k := Nat.mul_pos (by omega) (by omega)
      have ht_lt : (k - 1) * k < l := by
        rcases hl with ⟨rfl, h⟩ | h
        · omega
        · have h1 : (k - 1) * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
          omega
      refine anchor_shift_contra hav hk (by omega) (b := 1) (c1 := k - 1) (c2 := 0)
        (a1 := k) (a2 := 1) (t := (k - 1) * k) (by omega) hc1 (by omega)
        (Or.inr ⟨by omega, by omega, hck⟩) (Or.inl rfl) (by simp)
        ht_pos ht_lt (by omega) ?_
      simp only [one_mul]
      omega
    · have hlodd : l % 2 = 1 := by omega
      rcases Nat.even_or_odd k with ⟨rk, hrk⟩ | ⟨rk, hrk⟩
      · have hl_big : 4 * k ^ 2 + 10 ≤ l := by
          rcases hl with ⟨hk3, _⟩ | h
          · omega
          · exact h
        exact no_first_blue_even_odd hav hk (show k = 2 * rk by omega) hl_big hlodd hkl_le hc1 hck
      · have hrk1 : 1 ≤ rk := by omega
        set D : ℕ := rk * k
        have h2D : 2 * D = (k - 1) * k := by
          have hsub : k - 1 = 2 * rk := by omega
          dsimp only [D]
          rw [hsub]
          ring
        have h2D1_lt : (k - 2) * k + 2 * (D + 1) < l := by
          rcases hl with ⟨hk3, h⟩ | h
          · have hrk_eq : rk = 1 := by omega
            subst hk3 hrk_eq
            dsimp only [D]
            omega
          · have h1 : (k - 1) * k ≤ k ^ 2 := by
              calc (k - 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
                _ = k ^ 2 := by ring
            have h2 : (k - 2) * k ≤ k ^ 2 := by
              calc (k - 2) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
                _ = k ^ 2 := by ring
            omega
        have hall_even : ∀ m : ℕ, 1 ≤ m → m ≤ D + 1 → c (2 * m) = true := by
          intro m hm1 hmb
          cases hcm : c (2 * m)
          · exfalso
            have hs_odd : ((k - 2) * k + 2 * m) % 2 = 1 := by
              have h2 : (k - 2) * k = 2 * (2 * rk * rk - 1) + 1 := by
                have hsub : k - 2 = 2 * rk - 1 := by omega
                have hrk2 : 1 ≤ 2 * rk * rk := Nat.mul_pos (by omega) (by omega)
                rw [hsub, hrk]
                zify [show 1 ≤ 2 * rk by omega, hrk2]
                ring
              omega
            have hmk : (k - 2) * k + 2 * m ≤ (k - 2) * k + 2 * (D + 1) := by omega
            refine anchor_shift_contra hav hk (by omega) (b := 1) (c1 := k - 2) (c2 := 1)
              (a1 := k) (a2 := 2 * m) (t := (k - 2) * k + 2 * m) (by omega) hc1 (by omega)
              (Or.inr ⟨by omega, by omega, hck⟩) (Or.inr ⟨by omega, by omega, hcm⟩)
              (by simp) (by omega) (by omega) (by omega) ?_
            simp only [one_mul]
            omega
          · rfl
        have hc2 : c 2 = true := hall_even 1 (by omega) (by omega)
        have hc2D : c (2 * (D + 1)) = true := hall_even (D + 1) (by omega) (le_refl _)
        have hw1 : c (2 * l - 2) = false := by
          exact frb2_nat hav 1 (l - 1) hc2 hc1 (by omega) (by omega)
        have hw2 : c (2 * l - 2 - 2 * D) = false := by
          exact frb2_scale hav (D + 1) (l - (D + 1)) 2 2 hc2D hc1 (by omega)
        exact nr2_fast hav (k - 1) 1 hck hw2 hw1 (by omega)

private theorem nfbc_fast {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (h : 2 ≤ k ∧ k * l ≤ n ∧ 4 * k ^ 2 + 10 ≤ l) : c 1 = false :=
  no_first_blue_core hav h.1 h.2.1 (Or.inr h.2.2)

/-- Universal first-element pinning: for every `k ≥ 2` and every `l ≥ 4 * k ^ 2 + 10`, any
`2`-coloring of `{1, ..., k * l}` with `c 1 = true` already yields a first-color solution to
`L_k` or a second-color solution to `U_l`. -/
theorem no_avoiding_first_blue (k l : ℕ) (hk : 2 ≤ k) (hl : 4 * k ^ 2 + 10 ≤ l)
    (c : ℕ → Bool) (hc1 : c 1 = true) :
    HasMonoLinear k (k * l) c false ∨ HasMonoUnitFrac l (k * l) c true := by
  by_contra hnot
  have hav : IsAvoiding k l (k * l) c :=
    ⟨fun hL => hnot (Or.inl hL), fun hU => hnot (Or.inr hU)⟩
  have hf := no_first_blue_core hav hk (le_refl _) (Or.inr hl)
  rw [hc1] at hf
  cases hf

/-! ### Case `c 1 = c 2 = false` and case `c 1 = false, c 2 = true` for `k ≥ 4` -/

private theorem red_one_two_contra_ge_four {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 4 ≤ k) (hl : 2 * k + 2 ≤ l)
    (hn : (l % 2 = 1 ∧ k * l + k ≤ n) ∨ (l % 2 = 0 ∧ k * l + 2 * k ≤ n) ∨
      (l % (2 * k - 1) = 1 ∧ k * l + k - 1 ≤ n))
    (hc1 : c 1 = false) (hc2 : c 2 = false) : False := by
  have hkl_le : k * l ≤ n := by rcases hn with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h4l_kl : 4 * l ≤ k * l := Nat.mul_le_mul_right l hk
  have h10k_kl : 10 * k ≤ k * l := by
    calc 10 * k = k * 10 := by ring
      _ ≤ k * l := Nat.mul_le_mul_left k (by omega)
  have hck : c k = true := by
    simpa using rl1_fast (l := l) hav hc1 (by omega)
  rcases hn with ⟨hlodd, hnk⟩ | ⟨hleven, hn2k⟩ | ⟨hlmod, hnk1⟩
  · refine anchor_shift_contra hav (by omega) (by omega) (b := k) (c1 := k - 2) (c2 := 1)
      (a1 := 1) (a2 := 2) (t := 1) (by omega) hck (by omega)
      (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inr ⟨by omega, by omega, hc2⟩)
      (by omega) (by omega) (by omega) (by omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)
  · cases hc3 : c 3
    · have hbl_red : c (k * l) = false := by
        rw [Nat.mul_comm]
        exact blue_unit_one hav (by omega) (by omega) (by linarith) hck
      have hpair : c (k * (l - 2)) = true ∧ c (k * (l + 2)) = true := by
        by_cases hk4 : k = 4
        · subst hk4
          have hp := shift_blue_pair_two hav (c1 := 1) (c2 := 2) (a1 := 2) (a2 := 3)
            (m := 4 * l) rfl (by omega) (Or.inr ⟨by omega, by omega, hc2⟩)
            (Or.inr ⟨by omega, by omega, hc3⟩) ⟨by omega, by omega, hbl_red⟩
            (by omega) (by omega)
          have e1 : 4 * l - (1 * 2 + 2 * 3) = 4 * (l - 2) := by omega
          have e2 : 4 * l + (1 * 2 + 2 * 3) = 4 * (l + 2) := by omega
          rwa [e1, e2] at hp
        · by_cases hk5 : k = 5
          · subst hk5
            have hp := shift_blue_pair_two hav (c1 := 1) (c2 := 3) (a1 := 1) (a2 := 3)
              (m := 5 * l) rfl (by omega) (Or.inr ⟨by omega, by omega, hc1⟩)
              (Or.inr ⟨by omega, by omega, hc3⟩) ⟨by omega, by omega, hbl_red⟩
              (by omega) (by omega)
            have e1 : 5 * l - (1 * 1 + 3 * 3) = 5 * (l - 2) := by omega
            have e2 : 5 * l + (1 * 1 + 3 * 3) = 5 * (l + 2) := by omega
            rwa [e1, e2] at hp
          · have hs : (k - 3) * 2 + 2 * 3 = 2 * k := by omega
            have hp := shift_blue_pair_two hav (c1 := k - 3) (c2 := 2) (a1 := 2) (a2 := 3)
              (m := k * l) (by omega) (by omega) (Or.inr ⟨by omega, by omega, hc2⟩)
              (Or.inr ⟨by omega, by omega, hc3⟩) ⟨by omega, hkl_le, hbl_red⟩
              (by omega) (by omega)
            have e1 : k * l - 2 * k = k * (l - 2) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_comm k 2]
            have e2 : k * l + 2 * k = k * (l + 2) := by
              rw [Nat.mul_add, Nat.mul_comm k 2]
            rwa [hs, e1, e2] at hp
      exact sym_balance_contra hav (b := k) (t := 2) (by omega) (by omega) (by omega)
        (by omega) (by rw [Nat.mul_add]; omega) hck hpair.1 hpair.2
    · set m : ℕ := (2 * k - 2) / 6
      have hm1 : 1 ≤ m := by omega
      have h6m_lo : k - 1 ≤ 6 * m := by omega
      have h6m_hi : 6 * m ≤ 2 * k - 2 := by omega
      set j : ℕ := 6 * m - (k - 1)
      have hj_le : j ≤ k - 1 := by omega
      refine anchor_shift_contra hav (by omega) (by omega) (b := 3) (c1 := k - 1 - j) (c2 := j)
        (a1 := 1) (a2 := 2) (t := 2 * m) (by omega) hc3 (by omega) ?_ ?_
        (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases h0 : k - 1 - j = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, by omega, hc1⟩
      · by_cases h0 : j = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, by omega, hc2⟩
  · have hbl_red : c (k * l) = false := by
      rw [Nat.mul_comm]
      exact blue_unit_one hav (by omega) (by omega) (by linarith) hck
    have hhi_b : c (k * l + k - 1) = true := by
      have hp := shift_blue_pair_one hav (by omega) ⟨by omega, by omega, hc1⟩
        ⟨by omega, hkl_le, hbl_red⟩ (by omega) (by omega)
      have he : k * l + (k - 1) * 1 = k * l + k - 1 := by omega
      exact he ▸ hp.2
    have hkl1_eq : k * (l - 1) = k * l - k := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hlo_b : c (k * (l - 1)) = true := by
      cases h : c (k * (l - 1))
      · exact False.elim (not_red_three hav (c1 := k - 2) (c2 := 1) (c3 := 1) (by omega)
          (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inr ⟨by omega, by omega, hc2⟩)
          (Or.inr ⟨by omega, by omega, h⟩) (by omega) hkl_le hbl_red (by omega))
      · rfl
    set q : ℕ := (l - 1) / (2 * k - 1)
    have hq_eq : l - 1 = (2 * k - 1) * q := by
      have h1 : (l - 1) % (2 * k - 1) = 0 := by
        have hmod := Nat.div_add_mod l (2 * k - 1)
        rw [hlmod] at hmod
        have hsub : l - 1 = (2 * k - 1) * (l / (2 * k - 1)) := by omega
        rw [hsub, Nat.mul_mod_right]
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hz | hp
      · rw [hz, mul_zero] at hq_eq
        omega
      · exact hp
    set A : ℕ := (k - 1) * q
    set B : ℕ := k * q + 1
    have hklk1 : k * l + k - 1 = (2 * k - 1) * B := by
      have h1 : k * (l - 1) = k * ((2 * k - 1) * q) := by rw [hq_eq]
      have h2 : k * (l - 1) + 2 * k - 1 = k * l + k - 1 := by omega
      have h3 : (2 * k - 1) * B = k * ((2 * k - 1) * q) + (2 * k - 1) := by
        dsimp only [B]
        ring
      omega
    have hAB : A + B = l := by
      have h1 : A + B = (2 * k - 1) * q + 1 := by
        dsimp only [A, B]
        zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega]
        ring
      omega
    have hA1 : 1 ≤ A := Nat.mul_pos (by omega) hq1
    refine not_blue_two hav hAB
      (Or.inr ⟨by omega, by omega, hlo_b⟩)
      (Or.inr ⟨by omega, hnk1, hhi_b⟩)
      (by omega) (by omega) hck ?_
    have hkp : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    have hqp : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq1
    have hBp : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr (by dsimp only [B]; omega)
    have h2kp : (0 : ℚ) < ((2 * k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have ha0 : ((k * ((2 * k - 1) * q) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega)))
    have hb0 : (((2 * k - 1) * B : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by dsimp only [B]; omega))
    rw [hq_eq, hklk1]
    dsimp only [A]
    rw [div_add_div _ _ ha0 hb0, div_eq_div_iff (mul_ne_zero ha0 hb0) hkp.ne']
    zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega]
    ring

private theorem exists_mod_mul_solution {M s r : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime s M) :
    ∃ j : ℕ, j < M ∧ (s * j) % M = r % M := by
  by_contra hnot
  let f : Fin M → Fin M := fun j => ⟨(s * j.1) % M, Nat.mod_lt _ hM⟩
  have hinj : Function.Injective f := by
    have haux : ∀ i j : Fin M, (s * i.1) % M = (s * j.1) % M → i.1 ≤ j.1 → i = j := by
      intro i j hmod hle
      have hdvd : M ∣ s * (j.1 - i.1) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 := Nat.div_add_mod (s * i.1) M
        have h2 := Nat.div_add_mod (s * j.1) M
        have h4 : s * i.1 / M ≤ s * j.1 / M := Nat.div_le_div_right (Nat.mul_le_mul_left s hle)
        refine ⟨s * j.1 / M - s * i.1 / M, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hd2 : M ∣ j.1 - i.1 := hcop.symm.dvd_of_dvd_mul_left hdvd
      rcases Nat.eq_zero_or_pos (j.1 - i.1) with hz | hp
      · exact Fin.ext (by omega)
      · exact False.elim (absurd (Nat.le_of_dvd hp hd2) (by omega))
    intro i j hij
    have hmod : (s * i.1) % M = (s * j.1) % M := congrArg Fin.val hij
    by_cases hle : i.1 ≤ j.1
    · exact haux i j hmod hle
    · exact (haux j i hmod.symm (by omega)).symm
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  rcases hsurj ⟨r % M, Nat.mod_lt _ hM⟩ with ⟨j, hj⟩
  exact hnot ⟨j.1, j.2, congrArg Fin.val hj⟩

private theorem dyadic_odd_descent {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 5 ≤ k) (hkodd : k % 2 = 1) (hl : 4 * k ^ 2 + 10 ≤ l) (hleven : l % 2 = 0)
    (hkl : k * l ≤ n) (hc1 : c 1 = false) (hc2 : c 2 = true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ (k - 1) / 2 → m % 2 = 1 → (k - 1) % 4 = 2 → c m = false → False := by
  rcases quad_lin_bounds (by omega) hl hkl with ⟨_, h8k_l, _, hsub_kl⟩
  have h5l_n : 5 * l ≤ n := (Nat.mul_le_mul_right l hk).trans hkl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm2 hmh hmodd hk4 hcm
    by_cases hm4 : m % 4 = 3
    · set t : ℕ := ((k - 2) + m) / 2
      have hst : (k - 2) * 1 + 1 * m = 2 * t := by omega
      exact anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := k - 2) (c2 := 1)
        (a1 := 1) (a2 := m) (t := t) (by omega) hc2 (by omega)
        (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inr ⟨by omega, by omega, hcm⟩)
        hst (by omega) (by omega) (by omega) (by omega)
    · set mp : ℕ := (m + 1) / 2
      have hmp_bounds : 3 ≤ mp ∧ mp < m ∧ mp % 2 = 1 := by omega
      have hsub : m - 1 = 2 * (mp - 1) := by omega
      have hcop : Nat.Coprime (mp - 1) mp := Nat.dvd_one.mp (by
        have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (mp - 1) mp) (Nat.gcd_dvd_left (mp - 1) mp)
        rwa [show mp - (mp - 1) = 1 by omega] at hsub)
      set h : ℕ := (k - 1) / 2
      rcases exists_mod_mul_solution (M := mp) (s := mp - 1) (r := mp - h % mp)
        (by omega) hcop with ⟨a, ha_lt, ha_mod⟩
      have hdiv : mp ∣ h + (mp - 1) * a := by
        have hlt : h % mp < mp := Nat.mod_lt h (by omega)
        have h1 : (h + (mp - 1) * a) % mp = 0 := by
          rw [Nat.add_mod, ha_mod]
          by_cases hz : h % mp = 0
          · simp [hz]
          · rw [Nat.mod_eq_of_lt (show mp - h % mp < mp by omega),
              show h % mp + (mp - h % mp) = mp by omega, Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero h1
      rcases hdiv with ⟨u, hu⟩
      have hu1 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with rfl | hp
        · simp only [mul_zero] at hu
          omega
        · exact hp
      have ha_le : a ≤ k - 1 := by omega
      have hs_eq : (k - 1 - a) * 1 + a * m = mp * (2 * u) := by
        have h1 : (k - 1 - a) * 1 + a * m = (k - 1) + a * (m - 1) := by
          zify [ha_le, show 1 ≤ m by omega]
          ring
        have h2 : k - 1 = 2 * h := by omega
        rw [h1, h2, hsub]
        linarith
      have hmpu_le : mp * (2 * u) ≤ k ^ 2 := by
        rw [← hs_eq]
        have h1 : a * m ≤ a * k := Nat.mul_le_mul_left a (by omega)
        have h2 : (k - 1 - a) + a * k ≤ (k - 1 - a) * k + a * k :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
        have h3 : (k - 1 - a) * k + a * k = (k - 1) * k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha_le]
        have h4 : (k - 1) * k ≤ k ^ 2 := by
          calc (k - 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
            _ = k ^ 2 := by ring
        omega
      have h2u_le : 2 * u ≤ mp * (2 * u) := Nat.le_mul_of_pos_left _ (by omega)
      have hhi : mp * (l + 2 * u) ≤ n := by
        have ha1 : mp * l ≤ (k - 1) * l := Nat.mul_le_mul_right l (by omega)
        rw [Nat.mul_add]
        omega
      cases hcmp : c mp
      · exact ih mp hmp_bounds.2.1 (by omega) (by omega) hmp_bounds.2.2 hk4 hcmp
      · refine anchor_shift_contra hav (by omega) (by omega) (b := mp) (c1 := k - 1 - a) (c2 := a)
          (a1 := 1) (a2 := m) (t := 2 * u) (by omega) hcmp (by omega)
          (Or.inr ⟨by omega, by omega, hc1⟩) ?_ hs_eq (by omega) (by omega) (by omega) hhi
        by_cases ha0 : a = 0
        · exact Or.inl ha0
        · exact Or.inr ⟨by omega, by omega, hcm⟩

private theorem red_one_blue_two_odd {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 5 ≤ k) (hkodd : k % 2 = 1) (hl : 4 * k ^ 2 + 10 ≤ l) (hkl : k * l ≤ n)
    (hc1 : c 1 = false) (hc2 : c 2 = true) : False := by
  rcases quad_lin_bounds (by omega) hl hkl with ⟨_, h8k_l, _, hsub_kl⟩
  have h5l_n : 5 * l ≤ n := (Nat.mul_le_mul_right l hk).trans hkl
  by_cases hlodd : l % 2 = 1
  · cases hck1 : c (k - 1)
    · set t0 : ℕ := (k - 1) / 2
      set t2 : ℕ := (3 * k - 5) / 2
      by_cases ht0 : t0 % 2 = 1
      · exact asc1_fast hav (k - 1) t0 hc2 hc1 (by omega)
      · exact asc2_fast hav (k - 3) 2 t2 hc2 hc1 hck1 (by omega)
    · have hk1_hi : (k - 1) * (l + 1) ≤ n := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact anchor_shift_contra hav (by omega) (by omega) (b := k - 1) (c1 := k - 1) (c2 := 0)
        (a1 := 1) (a2 := 1) (t := 1) (by omega) hck1 (by omega)
        (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inl rfl) (by omega)
        (by omega) (by omega) (by omega) hk1_hi
  · have hleven : l % 2 = 0 := by omega
    set h : ℕ := (k - 1) / 2
    cases hch : c h
    · by_cases hheven : h % 2 = 0
      · exact asc1_fast hav (k - 1) h hc2 hc1 (by omega)
      · exact dyadic_odd_descent hav hk hkodd hl hleven hkl hc1 hc2 h
          (by omega) (le_refl h) (by omega) (by omega) hch
    · have hh_hi : h * (l + 2) ≤ n := by
        have h1 : h * l ≤ (k - 1) * l := Nat.mul_le_mul_right l (by omega)
        rw [Nat.mul_add]; omega
      exact anchor_shift_contra hav (by omega) (by omega) (b := h) (c1 := k - 1) (c2 := 0)
        (a1 := 1) (a2 := 1) (t := 2) (by omega) hch (by omega)
        (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inl rfl) (by omega)
        (by omega) (by omega) (by omega) hh_hi

private theorem force_slope_red_mult4 {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {p q cc : ℕ} (hq1 : 1 ≤ q) (hp_eq : p = 2 * q + 1) (hcc2 : 2 ≤ cc) (hccl : cc < l)
    (hdvd : q ∣ l - cc) (hc2 : c 2 = true)
    (hblue4 : ∀ m : ℕ, 1 ≤ m → 4 * m ≤ 4 * cc * p → c (4 * m) = true)
    (hwn : p * ((l - cc) / q) ≤ n) (h4n : 4 * cc * p ≤ n) :
    c (p * ((l - cc) / q)) = false := by
  set u : ℕ := (l - cc) / q
  have hqu : l - cc = q * u := (Nat.mul_div_cancel' hdvd).symm
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hz | hpos
    · rw [hz, mul_zero] at hqu; omega
    · exact hpos
  have hw1 : 1 ≤ p * u := Nat.mul_pos (by omega) hu1
  have hccp_ge : 6 ≤ cc * p := Nat.mul_le_mul hcc2 (show 3 ≤ p by omega)
  have h4ccp : 4 * cc * p = 4 * (cc * p) := by ring
  have h2n : 2 ≤ n := by omega
  have hpp : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (by omega)
  have hup : (0 : ℚ) < (u : ℚ) := Nat.cast_pos.mpr hu1
  by_cases hcceven : cc % 2 = 0
  · set m : ℕ := (cc / 2) * p
    have hm1 : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
    have h4m : 4 * m = 2 * cc * p := by
      calc 4 * m = 2 * (2 * (cc / 2)) * p := by dsimp only [m]; ring
        _ = 2 * cc * p := by rw [show 2 * (cc / 2) = cc by omega]
    have h2ccp : 2 * cc * p = 2 * (cc * p) := by ring
    have hcb : c (2 * cc * p) = true := h4m ▸ hblue4 m hm1 (by omega)
    refine force_red_of_blue_two hav (c1 := cc) (c2 := l - cc) (by omega) (by omega) (by omega)
      ⟨by omega, by omega, hcb⟩ hw1 hwn ⟨by omega, h2n, hc2⟩ ?_
    have hccp : (0 : ℚ) < (cc : ℚ) := Nat.cast_pos.mpr (by omega)
    have ha0 : ((2 * cc * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : ((p * u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hqu, div_add_div _ _ ha0 hb0, div_eq_div_iff (mul_ne_zero ha0 hb0) (by norm_num)]
    subst hp_eq
    push_cast
    ring
  · set m1 : ℕ := ((cc - 1) / 2) * p
    have hm1 : 1 ≤ m1 := Nat.mul_pos (by omega) (by omega)
    have h4m1 : 4 * m1 = 2 * (cc - 1) * p := by
      calc 4 * m1 = 2 * (2 * ((cc - 1) / 2)) * p := by dsimp only [m1]; ring
        _ = 2 * (cc - 1) * p := by rw [show 2 * ((cc - 1) / 2) = cc - 1 by omega]
    have h4m2 : 4 * (2 * m1) = 4 * (cc - 1) * p := by
      calc 4 * (2 * m1) = 2 * (4 * m1) := by ring
        _ = 4 * (cc - 1) * p := by rw [h4m1]; ring
    have hc1p_le : (cc - 1) * p ≤ cc * p := Nat.mul_le_mul_right p (by omega)
    have hc1p_ge : 6 ≤ (cc - 1) * p :=
      Nat.mul_le_mul (show 2 ≤ cc - 1 by omega) (show 3 ≤ p by omega)
    have he1 : 2 * (cc - 1) * p = 2 * ((cc - 1) * p) := by ring
    have he2 : 4 * (cc - 1) * p = 4 * ((cc - 1) * p) := by ring
    have hcb1 : c (2 * (cc - 1) * p) = true := h4m1 ▸ hblue4 m1 hm1 (by omega)
    have hcb2 : c (4 * (cc - 1) * p) = true := h4m2 ▸ hblue4 (2 * m1) (by omega) (by omega)
    refine force_red_of_blue_three hav (c1 := cc - 2) (c2 := 2) (c3 := l - cc) (by omega)
      ⟨by omega, by omega, hcb1⟩ ⟨by omega, by omega, hcb2⟩ hw1 hwn ⟨by omega, h2n, hc2⟩ ?_
    have ha0 : ((2 * (cc - 1) * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : ((4 * (cc - 1) * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : ((p * u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hqu, div_add_div _ _ ha0 hb0, div_add_div _ _ (mul_ne_zero ha0 hb0) hc0,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) (by norm_num)]
    subst hp_eq
    zify [show 2 ≤ cc by omega, show 1 ≤ cc by omega]
    ring

private theorem force_slope_red_two_mod4 {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {p q cc : ℕ} (_hq1 : 1 ≤ q) (hp_eq : p = 2 * q + 1) (hcc1 : 1 ≤ cc) (hccodd : cc % 2 = 1)
    (hccl : cc < l) (hdvd : q ∣ l - cc) (hc2 : c 2 = true) (hcb : c (2 * cc * p) = true)
    (hwn : p * ((l - cc) / q) ≤ n) (hen : 2 * cc * p ≤ n) :
    c (p * ((l - cc) / q)) = false := by
  have _ := hccodd
  set u : ℕ := (l - cc) / q
  have hqu : l - cc = q * u := (Nat.mul_div_cancel' hdvd).symm
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hz | hpos
    · rw [hz, mul_zero] at hqu
      omega
    · exact hpos
  have h2cp : 2 ≤ 2 * cc * p := by
    have := Nat.mul_pos (show 0 < cc by omega) (show 0 < p by omega)
    rw [Nat.mul_assoc]; omega
  have hpw : 1 ≤ p * ((l - cc) / q) := Nat.mul_pos (by omega) (by omega)
  refine force_red_of_blue_two hav (c1 := cc) (c2 := l - cc) (by omega) hcc1 (by omega)
    ⟨by omega, hen, hcb⟩ hpw hwn ⟨by omega, h2cp.trans hen, hc2⟩ ?_
  have hccp : (cc : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hup : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hqu]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  subst hp_eq
  push_cast
  ring

private theorem quart_lin_bounds {k l n : ℕ} (hk : 4 ≤ k) (_hl : 2 * k ^ 4 ≤ l)
    (hkl : k * l ≤ n) :
    4 * l ≤ n ∧ 256 ≤ k ^ 4 ∧ 4 * k ^ 3 ≤ k ^ 4 ∧ 16 * k ^ 2 ≤ k ^ 4 ∧ 64 * k ≤ k ^ 4 := by
  have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk
  have hk3 : 4 * k ^ 2 ≤ k ^ 3 := by
    calc 4 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
      _ = k ^ 3 := by ring
  have hk4 : 4 * k ^ 3 ≤ k ^ 4 := by
    calc 4 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk
      _ = k ^ 4 := by ring
  exact ⟨(Nat.mul_le_mul_right l hk).trans hkl, by omega, hk4, by omega, by omega⟩

private theorem slope_div_le_kl {k l p q cc : ℕ} (hk : 4 ≤ k) (hq1 : 1 ≤ q)
    (hp_eq : p = 2 * q + 1) : p * ((l - cc) / q) ≤ k * l := by
  have h1 : q * ((l - cc) / q) ≤ l := (Nat.mul_div_le (l - cc) q).trans (Nat.sub_le l cc)
  calc p * ((l - cc) / q) ≤ (3 * q) * ((l - cc) / q) := Nat.mul_le_mul_right _ (by omega)
    _ = 3 * (q * ((l - cc) / q)) := by ring
    _ ≤ 3 * l := Nat.mul_le_mul_left 3 h1
    _ ≤ k * l := Nat.mul_le_mul_right l (by omega)

private theorem red_one_blue_two_even_same {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 4 ≤ k) (hkeven : k % 2 = 0) (hl : 2 * k ^ 4 ≤ l) (hkl : k * l ≤ n)
    (hqpar : ((k - 2) / 2) % 2 = l % 2) (hc1 : c 1 = false) (hc2 : c 2 = true) : False := by
  rcases quart_lin_bounds hk hl hkl with ⟨h4l_n, _, _, hk2_k4, hk_k4⟩
  set q : ℕ := (k - 2) / 2
  set p : ℕ := k - 1
  have hq1 : 1 ≤ q := by omega
  have hp_eq : p = 2 * q + 1 := by omega
  set c1 : ℕ := (l - 2) % q + 2
  set c2 : ℕ := c1 + q
  have hc1_hi : c1 ≤ q + 1 := by have := Nat.mod_lt (l - 2) hq1; omega
  have hc2_hi : c2 ≤ k := by omega
  have hc2p_le : c2 * p ≤ k ^ 2 := by
    calc c2 * p ≤ k * k := Nat.mul_le_mul hc2_hi (by omega)
      _ = k ^ 2 := by ring
  have hc1p_le : c1 * p ≤ c2 * p := Nat.mul_le_mul_right p (by omega)
  have hdvd1 : q ∣ l - c1 := by
    rw [show l - c1 = l - 2 - (l - 2) % q by omega]
    exact ⟨(l - 2) / q, by have := Nat.div_add_mod (l - 2) q; omega⟩
  have hdvd2 : q ∣ l - c2 := by
    rcases hdvd1 with ⟨u, hu⟩
    have hu2 : 2 ≤ u := by
      by_contra h; have h1 : q * u ≤ q * 1 := Nat.mul_le_mul_left q (by omega); omega
    exact ⟨u - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega⟩
  have hblue4 : ∀ m : ℕ, 1 ≤ m → 4 * m ≤ 4 * c2 * p → c (4 * m) = true := by
    intro m hm1 hmb
    cases hcm : c (4 * m)
    · have he : 4 * c2 * p = 4 * (c2 * p) := by ring
      exact False.elim (asc2_fast hav (k - 2) 1 (q + 2 * m) hc2 hc1 hcm (by omega))
    · rfl
  have he1 : 4 * c1 * p = 4 * (c1 * p) := by ring
  have he2 : 4 * c2 * p = 4 * (c2 * p) := by ring
  have hw1 : c (p * ((l - c1) / q)) = false :=
    force_slope_red_mult4 hav hq1 hp_eq (by omega) (by omega) hdvd1 hc2
      (fun m hm1 hmb => hblue4 m hm1 (by omega))
      ((slope_div_le_kl hk hq1 hp_eq).trans hkl) (by omega)
  have hw2 : c (p * ((l - c2) / q)) = false :=
    force_slope_red_mult4 hav hq1 hp_eq (by omega) (by omega) hdvd2 hc2 hblue4
      ((slope_div_le_kl hk hq1 hp_eq).trans hkl) (by omega)
  have hdiff : (l - c1) / q = (l - c2) / q + 1 := by
    rcases hdvd2 with ⟨u, hu⟩
    have h1 : l - c1 = q * (u + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, hu, Nat.mul_div_cancel_left _ hq1, Nat.mul_div_cancel_left _ hq1]
  have hw2_pos : 1 ≤ p * ((l - c2) / q) := by
    rcases hdvd2 with ⟨u, hu⟩
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | hup
      · simp only [mul_zero] at hu; omega
      · exact hup
    rw [hu, Nat.mul_div_cancel_left _ hq1]
    exact Nat.mul_pos (by omega) hu1
  have hw1_pos : 1 ≤ p * ((l - c1) / q) := by rw [hdiff, Nat.mul_add]; omega
  refine not_red_two hav (c1 := k - 1) (c2 := 1) (by omega)
    (Or.inr ⟨by omega, by omega, hc1⟩)
    (Or.inr ⟨hw2_pos, (slope_div_le_kl hk hq1 hp_eq).trans hkl, hw2⟩)
    hw1_pos ((slope_div_le_kl hk hq1 hp_eq).trans hkl) hw1 ?_
  rw [hdiff, Nat.mul_add, Nat.mul_one]
  dsimp only [p]
  omega

private theorem red_one_blue_two_even {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    (hk : 4 ≤ k) (hkeven : k % 2 = 0) (hl : 2 * k ^ 4 ≤ l) (hkl : k * l ≤ n)
    (hc1 : c 1 = false) (hc2 : c 2 = true) : False := by
  set q : ℕ := (k - 2) / 2
  set p : ℕ := k - 1
  by_cases hqpar : q % 2 = l % 2
  · exact red_one_blue_two_even_same hav hk hkeven hl hkl hqpar hc1 hc2
  · rcases quart_lin_bounds hk hl hkl with ⟨h4l_n, _, _, hk2_k4, hk_k4⟩
    have hq1 : 1 ≤ q := by omega
    have hp_eq : p = 2 * q + 1 := by omega
    have hblue2 : ∀ m : ℕ, 2 * (2 * m + 1) ≤ 3 * k ^ 4 → c (2 * (2 * m + 1)) = true := by
      intro m hmb
      cases hcm : c (2 * (2 * m + 1))
      · exact False.elim (asc2_fast hav (k - 2) 1 (q + 2 * m + 1) hc2 hc1 hcm (by omega))
      · rfl
    set c0 : ℕ := (l - 1) % q + 1
    have hc0_hi : c0 ≤ q := by have := Nat.mod_lt (l - 1) hq1; omega
    have hdvd0 : q ∣ l - c0 := by
      rw [show l - c0 = l - 1 - (l - 1) % q by omega]
      exact ⟨(l - 1) / q, by have := Nat.div_add_mod (l - 1) q; omega⟩
    set c1 : ℕ := if c0 % 2 = 1 then c0 else c0 + q
    have hc1_odd : c1 % 2 = 1 := by
      dsimp only [c1]
      split_ifs with h
      · exact h
      · rcases hdvd0 with ⟨u, hu⟩
        by_cases hqo : q % 2 = 1
        · omega
        · have hqu_e : (q * u) % 2 = 0 := by
            rw [show q = 2 * (q / 2) by omega, mul_assoc]; omega
          omega
    have hc1_bounds : 1 ≤ c1 ∧ c1 ≤ 2 * q := by dsimp only [c1]; split_ifs <;> omega
    have hdvd1 : q ∣ l - c1 := by
      dsimp only [c1]
      split_ifs
      · exact hdvd0
      · rcases hdvd0 with ⟨u, hu⟩
        have hu2 : 2 ≤ u := by
          by_contra h; have h1 : q * u ≤ q * 1 := Nat.mul_le_mul_left q (by omega); omega
        exact ⟨u - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega⟩
    set c2 : ℕ := c1 + q
    have hc2_hi : c2 ≤ 3 * q := by omega
    have hdvd2 : q ∣ l - c2 := by
      rcases hdvd1 with ⟨u, hu⟩
      have hu2 : 2 ≤ u := by
        by_contra h; have h1 : q * u ≤ q * 1 := Nat.mul_le_mul_left q (by omega); omega
      exact ⟨u - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega⟩
    have hc1p_k2 : 2 * c1 * p ≤ 2 * k ^ 2 := by
      calc 2 * c1 * p ≤ (2 * k) * k := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * k ^ 2 := by ring
    have hc2p_k2 : 2 * c2 * p ≤ 3 * k ^ 2 := by
      calc 2 * c2 * p ≤ (3 * k) * k := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * k ^ 2 := by ring
    have hc2p_pos : 1 ≤ 2 * c2 * p := Nat.mul_pos (by omega) (by omega)
    have hblue_odd : ∀ cc : ℕ, cc % 2 = 1 → 2 * cc * p ≤ 3 * k ^ 4 → c (2 * cc * p) = true := by
      intro cc hcco hle
      set m : ℕ := 2 * (cc / 2) * q + (cc / 2) + q
      have he : 2 * cc * p = 2 * (2 * m + 1) := by
        have hcc_eq : cc = 2 * (cc / 2) + 1 := by omega
        calc 2 * cc * p = 2 * ((2 * (cc / 2) + 1) * (2 * q + 1)) := by
              rw [← hcc_eq, ← hp_eq]; ring
          _ = 2 * (2 * m + 1) := by dsimp only [m]; ring
      exact he ▸ hblue2 m (he ▸ hle)
    have hw1 : c (p * ((l - c1) / q)) = false :=
      force_slope_red_two_mod4 hav hq1 hp_eq hc1_bounds.1 hc1_odd (by omega) hdvd1 hc2
        (hblue_odd c1 hc1_odd (by omega))
        ((slope_div_le_kl hk hq1 hp_eq).trans hkl) (by omega)
    have hcb2 : c (2 * c2 * p) = true := by
      by_cases hc2o : c2 % 2 = 1
      · exact hblue_odd c2 hc2o (by omega)
      · cases hce : c (2 * c2 * p)
        · exfalso
          set E : ℕ := 2 * c2 * p
          set c3 : ℕ := c1 + E * q
          have hc3_odd : c3 % 2 = 1 := by
            have hEq : (E * q) % 2 = 0 := by
              rw [show E = 2 * (c2 * p) by dsimp only [E]; ring, mul_assoc]; omega
            omega
          have h2c3p_le : 2 * c3 * p ≤ 3 * k ^ 4 := by
            have hE_le : E ≤ 3 * (k - 2) * k := by
              calc E = (2 * c2) * p := by dsimp only [E]
                _ ≤ (3 * (k - 2)) * k := Nat.mul_le_mul (by omega) (by omega)
                _ = 3 * (k - 2) * k := by ring
            have h2c3 : 2 * c3 ≤ 2 * k + (3 * (k - 2) * (k - 2)) * k := by
              have h1 : 2 * (E * q) = E * (k - 2) := by
                calc 2 * (E * q) = E * (2 * q) := by ring
                  _ = E * (k - 2) := by rw [show 2 * q = k - 2 by omega]
              have h2 : E * (k - 2) ≤ (3 * (k - 2) * (k - 2)) * k := by
                calc E * (k - 2) ≤ (3 * (k - 2) * k) * (k - 2) := Nat.mul_le_mul_right _ hE_le
                  _ = (3 * (k - 2) * (k - 2)) * k := by ring
              omega
            have hstep : 2 * k + (3 * (k - 2) * (k - 2)) * k ≤ 3 * k ^ 3 := by
              have h1 : 3 * (k - 2) * (k - 2) + 2 ≤ 3 * k ^ 2 := by
                obtain ⟨d, hd⟩ : ∃ d : ℕ, d = k - 2 := ⟨k - 2, rfl⟩
                have ha : k = d + 2 := by omega
                have hb : 3 * k ^ 2 = 3 * d * d + 12 * d + 12 := by rw [ha]; ring
                rw [← hd]; omega
              calc 2 * k + (3 * (k - 2) * (k - 2)) * k
                  = (3 * (k - 2) * (k - 2) + 2) * k := by ring
                _ ≤ (3 * k ^ 2) * k := Nat.mul_le_mul_right k h1
                _ = 3 * k ^ 3 := by ring
            calc 2 * c3 * p ≤ (3 * k ^ 3) * k := Nat.mul_le_mul (h2c3.trans hstep) (by omega)
              _ = 3 * k ^ 4 := by ring
          have hc3_le : 2 * c3 ≤ 2 * c3 * p := Nat.le_mul_of_pos_right _ (by omega)
          have hc3_lt : c3 < l := by omega
          have hqE : q * E = E * q := Nat.mul_comm q E
          have hdvd3 : q ∣ l - c3 := by
            rcases hdvd1 with ⟨u, hu⟩
            have huE : E + 1 ≤ u := by
              by_contra h; have := Nat.mul_le_mul_left q (show u ≤ E by omega); omega
            exact ⟨u - E, by rw [Nat.mul_sub_left_distrib]; omega⟩
          have hcb3 : c (2 * c3 * p) = true := hblue_odd c3 hc3_odd h2c3p_le
          have hw3 : c (p * ((l - c3) / q)) = false :=
            force_slope_red_two_mod4 hav hq1 hp_eq (by omega) hc3_odd hc3_lt hdvd3 hc2 hcb3
              ((slope_div_le_kl hk hq1 hp_eq).trans hkl) (by omega)
          have hdiff3 : (l - c1) / q = (l - c3) / q + E := by
            rcases hdvd3 with ⟨u, hu⟩
            have h1 : l - c1 = q * (u + E) := by rw [Nat.mul_add]; omega
            rw [h1, hu, Nat.mul_div_cancel_left _ hq1, Nat.mul_div_cancel_left _ hq1]
          have hw3_pos : 1 ≤ p * ((l - c3) / q) := by
            rcases hdvd3 with ⟨u, hu⟩
            have hu1 : 1 ≤ u := by
              rcases Nat.eq_zero_or_pos u with rfl | hup
              · simp only [mul_zero] at hu; omega
              · exact hup
            rw [hu, Nat.mul_div_cancel_left _ hq1]
            exact Nat.mul_pos (by omega) hu1
          have hw1_pos : 1 ≤ p * ((l - c1) / q) := by
            rw [hdiff3, Nat.mul_add]; exact le_add_of_le_left hw3_pos
          refine not_red_two hav (c1 := k - 1) (c2 := 1) (by omega)
            (Or.inr ⟨hc2p_pos, by omega, hce⟩)
            (Or.inr ⟨hw3_pos, (slope_div_le_kl hk hq1 hp_eq).trans hkl, hw3⟩)
            hw1_pos ((slope_div_le_kl hk hq1 hp_eq).trans hkl) hw1 ?_
          rw [hdiff3, Nat.mul_add]
          dsimp only [p]
          ring
        · rfl
    set u2 : ℕ := (l - c2) / q
    have hqu2 : l - c2 = q * u2 := (Nat.mul_div_cancel' hdvd2).symm
    have hu2_pos : 1 ≤ u2 := by
      rcases Nat.eq_zero_or_pos u2 with hz | hup
      · rw [hz, mul_zero] at hqu2; omega
      · exact hup
    have hw2_pos : 1 ≤ p * u2 := Nat.mul_pos (by omega) hu2_pos
    have hw2 : c (p * u2) = false := by
      refine force_red_of_blue_two hav (c1 := c2) (c2 := l - c2) (by omega) (by omega) (by omega)
        ⟨hc2p_pos, by omega, hcb2⟩ hw2_pos
        ((slope_div_le_kl hk hq1 hp_eq).trans hkl) ⟨by omega, by omega, hc2⟩ ?_
      have hc2p : (0 : ℚ) < (c2 : ℚ) := Nat.cast_pos.mpr (by omega)
      have hpp : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (by omega)
      have hup : (0 : ℚ) < (u2 : ℚ) := Nat.cast_pos.mpr hu2_pos
      have ha0 : ((2 * c2 * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : ((p * u2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hqu2, div_add_div _ _ ha0 hb0, div_eq_div_iff (mul_ne_zero ha0 hb0) (by norm_num),
        hp_eq]
      push_cast
      ring
    have hdiff : (l - c1) / q = u2 + 1 := by
      have h1 : l - c1 = q * (u2 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h1, Nat.mul_div_cancel_left _ hq1]
    have hw1_pos : 1 ≤ p * ((l - c1) / q) := by rw [hdiff, Nat.mul_add]; omega
    refine not_red_two hav (c1 := k - 1) (c2 := 1) (by omega)
      (Or.inr ⟨by omega, by omega, hc1⟩)
      (Or.inr ⟨hw2_pos, (slope_div_le_kl hk hq1 hp_eq).trans hkl, hw2⟩)
      hw1_pos ((slope_div_le_kl hk hq1 hp_eq).trans hkl) hw1 ?_
    rw [hdiff, Nat.mul_add, Nat.mul_one]
    dsimp only [p]
    omega

/-- Quadratic-threshold bounded-width sandwich for every odd `k ≥ 5`: whenever
`l ≥ 4 * k ^ 2 + 10`, we have `k * l + k - 1 ≤ offDiagRado k l ≤ k * l + 2 * k`, narrowing to
`offDiagRado k l ∈ {k * l + k - 1, k * l + k}` for all odd `l ≥ 4 * k ^ 2 + 10`. -/
theorem upper_bound_odd_ge_five (k l : ℕ) (hk : 5 ≤ k) (hkodd : Odd k)
    (hl : 4 * k ^ 2 + 10 ≤ l) :
    k * l + k - 1 ≤ offDiagRado k l ∧ offDiagRado k l ≤ k * l + 2 * k ∧
      (Odd l → offDiagRado k l ≤ k * l + k) := by
  have hkmod : k % 2 = 1 := Nat.odd_iff.mp hkodd
  have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
  have hkl_pos : 1 ≤ k * l := Nat.mul_pos (by omega) (by omega)
  have hlb := (lower_bound_le k l (by omega) (by omega)).1
  have hgen : ∀ n : ℕ, ((l % 2 = 1 ∧ k * l + k ≤ n) ∨ (l % 2 = 0 ∧ k * l + 2 * k ≤ n)) →
      ForcesMono k l n := by
    intro n hn
    have hkl : k * l ≤ n := by rcases hn with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    refine forcesMono_of_no_avoiding fun c hav => ?_
    have hc1 := no_first_blue_core hav (by omega) hkl (Or.inr hl)
    cases hc2 : c 2
    · exact red_one_two_contra_ge_four hav (by omega) (by omega)
        (hn.elim Or.inl (fun h => Or.inr (Or.inl h))) hc1 hc2
    · exact red_one_blue_two_odd hav hk hkmod hl hkl hc1 hc2
  refine ⟨hlb, ?_, ?_⟩
  · refine offDiagRado_le_of_forces (by omega) (hgen (k * l + 2 * k) ?_)
    by_cases hlo : l % 2 = 1
    · exact Or.inl ⟨hlo, by omega⟩
    · exact Or.inr ⟨by omega, le_refl _⟩
  · intro hlodd
    exact offDiagRado_le_of_forces (by omega)
      (hgen (k * l + k) (Or.inl ⟨Nat.odd_iff.mp hlodd, le_refl _⟩))

/-- Bounded-width additive sandwich for every `k ≥ 4`: whenever `l ≥ 2 * k ^ 4`, we have
`k * l + k - 1 ≤ offDiagRado k l ≤ k * l + 2 * k`, narrowing to
`offDiagRado k l ∈ {k * l + k - 1, k * l + k}` for all odd `l ≥ 2 * k ^ 4`. -/
theorem upper_bound_ge_four (k l : ℕ) (hk : 4 ≤ k) (hl : 2 * k ^ 4 ≤ l) :
    k * l + k - 1 ≤ offDiagRado k l ∧ offDiagRado k l ≤ k * l + 2 * k ∧
      (Odd l → offDiagRado k l ≤ k * l + k) := by
  have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk
  have hl_quad : 4 * k ^ 2 + 10 ≤ l := by
    have h2 : 16 ≤ k ^ 2 := by omega
    have h3 : 16 * k ^ 2 ≤ k ^ 4 := by
      calc 16 * k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ h2
        _ = k ^ 4 := by ring
    omega
  have hkl_pos : 1 ≤ k * l := Nat.mul_pos (by omega) (by omega)
  have hlb := (lower_bound_le k l (by omega) (by omega)).1
  have hgen : ∀ n : ℕ, ((l % 2 = 1 ∧ k * l + k ≤ n) ∨ (l % 2 = 0 ∧ k * l + 2 * k ≤ n)) →
      ForcesMono k l n := by
    intro n hn
    have hkl : k * l ≤ n := by rcases hn with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    refine forcesMono_of_no_avoiding fun c hav => ?_
    have hc1 := no_first_blue_core hav (by omega) hkl (Or.inr hl_quad)
    cases hc2 : c 2
    · exact red_one_two_contra_ge_four hav hk (by omega)
        (hn.elim Or.inl (fun h => Or.inr (Or.inl h))) hc1 hc2
    · rcases Nat.even_or_odd k with ⟨r, hr⟩ | hko
      · exact red_one_blue_two_even hav hk (by omega) hl hkl hc1 hc2
      · exact red_one_blue_two_odd hav (by have := Nat.odd_iff.mp hko; omega)
          (Nat.odd_iff.mp hko) hl_quad hkl hc1 hc2
  refine ⟨hlb, ?_, ?_⟩
  · refine offDiagRado_le_of_forces (by omega) (hgen (k * l + 2 * k) ?_)
    by_cases hlo : l % 2 = 1
    · exact Or.inl ⟨hlo, by omega⟩
    · exact Or.inr ⟨by omega, le_refl _⟩
  · intro hlodd
    exact offDiagRado_le_of_forces (by omega)
      (hgen (k * l + k) (Or.inl ⟨Nat.odd_iff.mp hlodd, le_refl _⟩))

/-! ### Low-threshold resolutions for `k = 3` and `k = 2` and Open Problem 5.1 -/

private theorem forcesMono_three_odd {l : ℕ} (hl : 23 ≤ l) (hlodd : l % 2 = 1) :
    ForcesMono 3 l (3 * l + 3) := by
  refine forcesMono_of_no_avoiding fun c hav => ?_
  have hc1 := no_first_blue_core hav (k := 3) (by omega) (by omega) (Or.inl ⟨rfl, hl⟩)
  cases hc2 : c 2
  · have hc3 : c 3 = true := by
      simpa using rl1_fast (l := l) (k := 3) hav hc1 (by omega)
    exact anchor_shift_contra hav (by omega) (by omega) (b := 3) (c1 := 1) (c2 := 1)
      (a1 := 1) (a2 := 2) (t := 1) (by omega) hc3 rfl
      (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inr ⟨by omega, by omega, hc2⟩)
      rfl (by omega) (by omega) (by omega) (by omega)
  · exact anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 2) (c2 := 0)
      (a1 := 1) (a2 := 1) (t := 1) (by omega) hc2 rfl
      (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inl rfl)
      rfl (by omega) (by omega) (by omega) (by omega)

private theorem forcesMono_three_even {l : ℕ} (hl : 50 ≤ l) (hleven : l % 2 = 0) :
    ForcesMono 3 l (4 * l - 2) := by
  set N : ℕ := 4 * l - 2
  refine forcesMono_of_no_avoiding fun c hav => ?_
  have hc1 := nfbc_fast hav (k := 3) (by omega)
  cases hc2 : c 2
  · have hc3 : c 3 = true := by
      simpa using rl1_fast (l := l) (k := 3) hav hc1 (by omega)
    have hblue_3m : ∀ m : ℕ, 1 ≤ m ∧ 3 * l + 6 * m ≤ N → c (3 * m) = true := by
      rintro m ⟨hm1, hmb⟩
      cases hcm : c (3 * m)
      · exfalso
        exact asc1_fast hav 2 (2 * m) hc3 hcm (by omega)
      · rfl
    have hc12 : c 12 = true := hblue_3m 4 (by omega)
    have hc24 : c 24 = true := hblue_3m 8 (by omega)
    have hw1 : c (4 * l - 4) = false := by
      exact frb2_nat hav 1 (l - 1) hc12 hc3 (by omega) (by omega)
    have hw2 : c (4 * l - 8) = false := by
      exact frb2_nat hav 2 (l - 2) hc24 hc3 (by omega) (by omega)
    exact nr2_fast hav 2 1 hc2 hw2 hw1 (by omega)
  · have hblue_even : ∀ m : ℕ, 1 ≤ m ∧ m ≤ 21 → c (2 * m) = true := by
      rintro m ⟨hm1, hmb⟩
      cases hcm : c (2 * m)
      · exfalso
        exact asc1_fast hav 2 (2 * m) hc2 hcm (by omega)
      · rfl
    have hc3 : c 3 = true := by
      cases h : c 3
      · exfalso
        exact anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 1) (c2 := 1)
          (a1 := 1) (a2 := 3) (t := 2) (by omega) hc2 rfl
          (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inr ⟨by omega, by omega, h⟩) rfl
          (by omega) (by omega) (by omega) (by omega)
      · rfl
    have hred3 : ∀ j : ℕ, j ≤ 7 → c (3 * l - 3 * j) = false := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · simpa [Nat.mul_comm] using bu1_fast hav hc3 (by omega)
      · have hc6j : c (6 * j) = true := by
          have h1 : 6 * j = 2 * (3 * j) := by ring
          exact h1 ▸ hblue_even (3 * j) (by omega)
        exact frb2_scale hav j (l - j) 6 3 hc6j hc2 (by omega)
    have hblue3u : ∀ u : ℕ, 1 ≤ u ∧ u ≤ 19 ∧ u % 3 ≠ 0 → c (3 * l - u) = true := by
      rintro u ⟨hu1, hu19, humod⟩
      by_cases hr : u % 3 = 2
      · set j : ℕ := u / 3
        have hrj := hred3 j (by omega)
        have hp := sbp1_fast hav (k := 3) hc1 hrj (by omega)
        have he : 3 * l - 3 * j - (3 - 1) * 1 = 3 * l - u := by omega
        exact he ▸ hp.1
      · set j : ℕ := u / 3 + 1
        have hrj := hred3 j (by omega)
        have hp := sbp1_fast hav (k := 3) hc1 hrj (by omega)
        have he : 3 * l - 3 * j + (3 - 1) * 1 = 3 * l - u := by omega
        exact he ▸ hp.2
    have hblue4v : ∀ j : ℕ, 1 ≤ j ∧ j ≤ 7 → c (4 * l - (4 * j + 2)) = true := by
      rintro j ⟨hj1, hj7⟩
      have hc4j : c (4 * j) = true := by
        have h1 : 4 * j = 2 * (2 * j) := by ring
        exact h1 ▸ hblue_even (2 * j) (by omega)
      have hr4j : c (4 * l - 4 * j) = false := by
        exact frb2_scale hav j (l - j) 4 4 hc4j hc2 (by omega)
      cases h : c (4 * l - (4 * j + 2))
      · exfalso
        exact nr2_fast hav 2 1 hc1 h hr4j (by omega)
      · rfl
    have hc4l2 : c (4 * l - 2) = true := by
      have hc40 : c 40 = true := hblue_even 20 (by omega)
      have hr10 : c (4 * l - 40) = false := by
        exact frb2_scale hav 10 (l - 10) 4 4 hc40 hc2 (by omega)
      have hb42 : c (4 * l - 42) = true := by
        cases h42 : c (4 * l - 42)
        · exact False.elim (nr2_fast hav 2 1 hc1 h42 hr10 (by omega))
        · rfl
      cases h : c (4 * l - 2)
      · exfalso
        by_cases h3 : l % 5 = 3
        · set A4 : ℕ := (3 * l - 19) / 5
          set B3 : ℕ := (4 * l - 42) / 10
          have hA4 : 5 * A4 = 3 * l - 19 := by omega
          have hB3 : 10 * B3 = 4 * l - 42 := by omega
          refine not_blue_three hav (show 8 + A4 + B3 = l by omega)
            (Or.inr ⟨by omega, by omega, hc40⟩)
            (Or.inr ⟨by omega, by omega, hblue3u 19 (by omega)⟩)
            (Or.inr ⟨by omega, by omega, hb42⟩)
            (by omega) (by omega) hc2 ?_
          have hAp : (A4 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hBp : (B3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← hA4, ← hB3]
          simp only [Nat.cast_mul, Nat.cast_ofNat]; field_simp; norm_num
        · have hc4 : c 4 = true := hblue_even 2 (by omega)
          have hc4l : c (4 * l) = true ∨ c (4 * l) = false := by cases c (4 * l) <;> simp
          have _ := hc4
          have _ := hc4l
          have hc20' : c 20 = true := hblue_even 10 (by omega)
          have hv_ex : ∃ v : ℕ, (v = 6 ∨ v = 14 ∨ v = 18 ∨ v = 30) ∧ (4 * l - v) % 10 = 0 := by
            by_cases h0 : l % 5 = 0
            · exact ⟨30, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
            · by_cases h1 : l % 5 = 1
              · exact ⟨14, Or.inr (Or.inl rfl), by omega⟩
              · by_cases h2 : l % 5 = 2
                · exact ⟨18, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
                · exact ⟨6, Or.inl rfl, by omega⟩
          rcases hv_ex with ⟨v, hv2, hvmod⟩
          have hb_v : c (4 * l - v) = true := by
            rcases hv2 with rfl | rfl | rfl | rfl
            · exact hblue4v 1 (by omega)
            · exact hblue4v 3 (by omega)
            · exact hblue4v 4 (by omega)
            · exact hblue4v 7 (by omega)
          set B' : ℕ := (4 * l - v) / 10
          set u : ℕ := 20 - v / 2
          set A' : ℕ := (3 * l - u) / 5
          have hB' : 10 * B' = 4 * l - v := by omega
          have hA' : 5 * A' = 3 * l - u := by rcases hv2 with rfl | rfl | rfl | rfl <;> omega
          have hbu : c (3 * l - u) = true := by
            rcases hv2 with rfl | rfl | rfl | rfl <;>
              exact hblue3u _ (by omega)
          refine not_blue_three hav (show 4 + A' + B' = l by
              rcases hv2 with rfl | rfl | rfl | rfl <;> omega)
            (Or.inr ⟨by omega, by omega, hc20'⟩)
            (Or.inr ⟨by omega, by rcases hv2 with rfl | rfl | rfl | rfl <;> omega, hbu⟩)
            (Or.inr ⟨by omega, by rcases hv2 with rfl | rfl | rfl | rfl <;> omega, hb_v⟩)
            (by omega) (by omega) hc2 ?_
          have hAp : (A' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hBp : (B' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← hA', ← hB']
          simp only [Nat.cast_mul, Nat.cast_ofNat]; field_simp; norm_num
      · rfl
    have hc20 : c 20 = true := hblue_even 10 (by omega)
    have h10 : ∃ v : ℕ, (v = 2 ∨ v = 6 ∨ v = 14 ∨ v = 18 ∨ v = 30) ∧ (4 * l - v) % 10 = 0 := by
      by_cases h0 : l % 5 = 0
      · exact ⟨30, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by omega⟩
      · by_cases h1 : l % 5 = 1
        · exact ⟨14, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
        · by_cases h2 : l % 5 = 2
          · exact ⟨18, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega⟩
          · by_cases h3 : l % 5 = 3
            · exact ⟨2, Or.inl rfl, by omega⟩
            · exact ⟨6, Or.inr (Or.inl rfl), by omega⟩
    rcases h10 with ⟨v, hv, hvmod⟩
    have hbv : c (4 * l - v) = true := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hc4l2
      · exact hblue4v 1 (by omega)
      · exact hblue4v 3 (by omega)
      · exact hblue4v 4 (by omega)
      · exact hblue4v 7 (by omega)
    set B : ℕ := (4 * l - v) / 10
    set u : ℕ := 20 - v / 2
    set A : ℕ := (3 * l - u) / 5
    have hB : 10 * B = 4 * l - v := by omega
    have hA : 5 * A = 3 * l - u := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    have hcnt : 4 + A + B = l := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    have hbu : c (3 * l - u) = true := by
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        exact hblue3u _ (by omega)
    have hvn : 4 * l - v ≤ N := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    have hun : 3 * l - u ≤ N := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    refine not_blue_three hav hcnt
      (Or.inr ⟨by omega, by omega, hc20⟩)
      (Or.inr ⟨by omega, hun, hbu⟩)
      (Or.inr ⟨by omega, hvn, hbv⟩)
      (by omega) (by omega) hc2 ?_
    have hAp : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hBp : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hA, ← hB]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    norm_num

/-- Low-threshold bounds for `k = 3`: for every odd `l ≥ 23`,
`offDiagRado 3 l ∈ {3 * l + 2, 3 * l + 3}`, and for every `l ≥ 50`,
`3 * l + 2 ≤ offDiagRado 3 l ≤ 4 * l - 2 < 4 * l`. -/
theorem upper_bound_three :
    (∀ l : ℕ, 23 ≤ l → Odd l →
      offDiagRado 3 l = 3 * l + 2 ∨ offDiagRado 3 l = 3 * l + 3) ∧
      (∀ l : ℕ, 50 ≤ l → 3 * l + 2 ≤ offDiagRado 3 l ∧ offDiagRado 3 l ≤ 4 * l - 2) := by
  constructor
  · intro l hl hlodd
    have hlb := (lower_bound_le 3 l (by omega) (by omega)).1
    have hub : offDiagRado 3 l ≤ 3 * l + 3 :=
      offDiagRado_le_of_forces (by omega) (forcesMono_three_odd hl (Nat.odd_iff.mp hlodd))
    omega
  · intro l hl
    have hlb := (lower_bound_le 3 l (by omega) (by omega)).1
    refine ⟨hlb, ?_⟩
    rcases Nat.even_or_odd l with ⟨r, hr⟩ | hlo
    · exact offDiagRado_le_of_forces (by omega) (forcesMono_three_even hl (by omega))
    · have hub : offDiagRado 3 l ≤ 3 * l + 3 :=
        offDiagRado_le_of_forces (by omega)
          (forcesMono_three_odd (by omega) (Nat.odd_iff.mp hlo))
      omega

private theorem three_quarter_eighth_contra {k l n : ℕ} {c : ℕ → Bool} (hav : IsAvoiding k l n c)
    {x y : ℕ} (hl : 30 ≤ l) (hc2 : c 2 = true) (hc72 : c 72 = true)
    (hx : 1 ≤ x ∧ x ≤ n ∧ c x = true) (hy : 1 ≤ y ∧ y ≤ n ∧ c y = true)
    (hx4 : x % 4 = 0) (hy_eq : 8 * (l - 9) = 2 * x + y) (hy8 : y % 8 = 0) (h72n : 72 ≤ n) :
    False := by
  set A : ℕ := x / 4
  set B : ℕ := y / 8
  have hA : 4 * A = x := by omega
  have hB : 8 * B = y := by omega
  have hcnt : 9 + A + B = l := by omega
  refine not_blue_three hav hcnt
    (Or.inr ⟨by omega, h72n, hc72⟩) (Or.inr hx) (Or.inr hy)
    (by omega) (by omega) hc2 ?_
  have hAp : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hBp : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hA, ← hB]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  norm_num

private theorem forcesMono_two_low {l : ℕ} (hl : 270 ≤ l) : ForcesMono 2 l (3 * l - 1) := by
  set N : ℕ := 3 * l - 1
  refine forcesMono_of_no_avoiding fun c hav => ?_
  have hc1 := nfbc_fast hav (k := 2) (by omega)
  have hc2 : c 2 = true := rl1_fast (l := l) (k := 2) hav hc1 (by omega)
  have hred3_pos : ∀ j : ℕ, 1 ≤ j → j ≤ 22 → c (3 * l - 3 * j) = false := by
    by_cases hle : l % 2 = 0
    · have hblue4 : ∀ m : ℕ, 1 ≤ m → 4 * m ≤ 264 → c (4 * m) = true := by
        intro m hm1 hmb
        cases hcm : c (4 * m)
        · exfalso
          exact asc1_fast hav 1 (2 * m) hc2 hcm (by omega)
        · rfl
      have hge2 : ∀ j : ℕ, 2 ≤ j → j ≤ 22 → c (3 * l - 3 * j) = false := by
        intro j hj2 hj22
        have h := force_slope_red_mult4 hav (p := 3) (q := 1) (cc := j) (by omega) rfl hj2
          (by omega) (one_dvd _) hc2 (fun m hm1 hmb => hblue4 m hm1 (by omega))
          (by omega) (by omega)
        have he : 3 * ((l - j) / 1) = 3 * l - 3 * j := by omega
        exact he ▸ h
      have hc6 : c 6 = true := by
        cases h6 : c 6
        · exact False.elim (nr2_fast hav 1 1 h6 (hge2 4 (by omega) (by omega)) (hge2 2 (by omega)
          (by omega)) (by omega))
        · rfl
      intro j hj1 hj22
      by_cases hj_eq : j = 1
      · subst hj_eq
        exact frb2_nat hav 1 (l - 1) hc6 hc2 (by omega) (by omega)
      · exact hge2 j (by omega) hj22
    · have hblue2 : ∀ m : ℕ, 2 * (2 * m + 1) ≤ 270 → c (2 * (2 * m + 1)) = true := by
        intro m hmb
        cases hcm : c (2 * (2 * m + 1))
        · exfalso
          have hhi : 2 * (l + (2 * m + 1)) ≤ N := by
            by_cases htop : 2 * (2 * m + 1) = 270
            · have hm67 : 2 * m + 1 = 135 := by omega
              have hl271 : 271 ≤ l := by omega
              omega
            · omega
          exact anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 1) (c2 := 0)
            (a1 := 2 * (2 * m + 1)) (a2 := 1) (t := 2 * m + 1) (by omega) hc2 rfl
            (Or.inr ⟨by omega, by omega, hcm⟩) (Or.inl rfl) (by omega)
            (by omega) (by omega) (by omega) hhi
        · rfl
      have hodd_j : ∀ j : ℕ, 1 ≤ j → j ≤ 45 → j % 2 = 1 → c (3 * l - 3 * j) = false := by
        intro j hj1 hj45 hjo
        have hc6j : c (6 * j) = true := by
          set m : ℕ := (3 * j) / 2
          have he : 6 * j = 2 * (2 * m + 1) := by omega
          exact he ▸ hblue2 m (by omega)
        have h := force_slope_red_two_mod4 hav (p := 3) (q := 1) (cc := j) (by omega) rfl
          hj1 hjo (by omega) (one_dvd _) hc2 (by rwa [show 2 * j * 3 = 6 * j by ring])
          (by omega) (by omega)
        have he : 3 * ((l - j) / 1) = 3 * l - 3 * j := by omega
        exact he ▸ h
      intro j hj1 hj22
      by_cases hjo : j % 2 = 1
      · exact hodd_j j hj1 (by omega) hjo
      · set s : ℕ := j / 2
        have hc12s : c (12 * s) = true := by
          cases h : c (12 * s)
          · exfalso
            exact nr2_fast hav 1 1 h (hodd_j (1 + 4 * s) (by omega) (by omega) (by omega)) (hodd_j 1
              (by omega) (by omega) (by omega)) (by omega)
          · rfl
        have hc6j : c (6 * j) = true := (show 12 * s = 6 * j by omega) ▸ hc12s
        exact frb2_scale hav j (l - j) 6 3 hc6j hc2 (by omega)
  have hc72 : c 72 = true := by
    by_cases hle : l % 2 = 0
    · cases h : c 72
      · exact False.elim (anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 1)
          (c2 := 0) (a1 := 72) (a2 := 1) (t := 36) (by omega) hc2 rfl
          (Or.inr ⟨by omega, by omega, h⟩) (Or.inl rfl) rfl
          (by omega) (by omega) (by omega) (by omega))
      · rfl
    · cases h : c 72
      · have hr25 : c (3 * l - 75) = false := by
          have hc150 : c 150 = true := by
            cases h150 : c 150
            · exact False.elim (anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 1)
                (c2 := 0) (a1 := 150) (a2 := 1) (t := 75) (by omega) hc2 rfl
                (Or.inr ⟨by omega, by omega, h150⟩) (Or.inl rfl) rfl
                (by omega) (by omega) (by omega) (by omega))
            · rfl
          exact frb2_nat hav 25 (l - 25) hc150 hc2 (by omega) (by omega)
        exact False.elim (nr2_fast hav 1 1 h hr25 (hred3_pos 1 (by omega) (by omega)) (by omega))
      · rfl
  have hblue3u : ∀ u : ℕ, 4 ≤ u → u ≤ 65 → u % 3 ≠ 0 → c (3 * l - u) = true := by
    intro u hu4 hu65 humod
    by_cases hr : u % 3 = 1
    · set j : ℕ := u / 3
      have hp := sbp1_fast hav (k := 2) hc1 (hred3_pos j (by omega) (by omega)) (by omega)
      have he : 3 * l - 3 * j - (2 - 1) * 1 = 3 * l - u := by omega
      exact he ▸ hp.1
    · set j : ℕ := u / 3 + 1
      have hp := sbp1_fast hav (k := 2) hc1 (hred3_pos j (by omega) (by omega)) (by omega)
      have he : 3 * l - 3 * j + (2 - 1) * 1 = 3 * l - u := by omega
      exact he ▸ hp.2
  have hred5 : ∀ c0 : ℕ, 1 ≤ c0 → c0 ≤ 12 → c0 % 2 = l % 2 →
      c (5 * ((l - c0) / 2)) = false := by
    intro c0 hc01 hc012 hc0par
    have hc10 : c (10 * c0) = true := by
      cases h : c (10 * c0)
      · exfalso
        exact asc1_fast hav 1 (5 * c0) hc2 h (by omega)
      · rfl
    set d : ℕ := (l - c0) / 2
    have h2d : l - c0 = 2 * d := by omega
    exact frb2_nat hav c0 (l - c0) hc10 hc2 (by omega) (by rw [h2d]; ring)
  have hkill : ∀ c0 u x : ℕ, 1 ≤ c0 ∧ c0 ≤ 12 ∧ c0 % 2 = l % 2 ∧ 4 ≤ u ∧ u ≤ 65 ∧ u % 3 ≠ 0 ∧
      (x = 5 * ((l - c0) / 2) + 1 ∨ x = 5 * ((l - c0) / 2) - 1) ∧
      x % 4 = 0 ∧ 8 * (l - 9) = 2 * x + (3 * l - u) ∧ (3 * l - u) % 8 = 0 → False := by
    rintro c0 u x ⟨hc01, hc012, hc0par, hu4, hu65, humod, hxeq, hx4, hyeq, hy8⟩
    have hp := sbp1_fast hav (k := 2) hc1 (hred5 c0 hc01 hc012 hc0par) (by omega)
    have hcx : c x = true := by
      rcases hxeq with rfl | rfl
      · simpa using hp.2
      · simpa using hp.1
    exact three_quarter_eighth_contra hav (by omega) hc2 hc72 ⟨by omega, by omega, hcx⟩
      ⟨by omega, by omega, hblue3u u hu4 hu65 humod⟩ hx4 hyeq hy8 (by omega)
  by_cases h0 : l % 8 = 0
  · exact hkill 2 64 (5 * ((l - 2) / 2) + 1) (by omega)
  · by_cases h1 : l % 8 = 1
    · exact hkill 3 59 (5 * ((l - 3) / 2) + 1) (by omega)
    · by_cases h2 : l % 8 = 2
      · exact hkill 12 14 (5 * ((l - 12) / 2) + 1) (by omega)
      · by_cases h3 : l % 8 = 3
        · exact hkill 1 65 (5 * ((l - 1) / 2) - 1) (by omega)
        · by_cases h4 : l % 8 = 4
          · exact hkill 6 44 (5 * ((l - 6) / 2) + 1) (by omega)
          · by_cases h5 : l % 8 = 5
            · exact hkill 3 55 (5 * ((l - 3) / 2) - 1) (by omega)
            · by_cases h6 : l % 8 = 6
              · exact hkill 4 50 (5 * ((l - 4) / 2) - 1) (by omega)
              · exact hkill 9 29 (5 * ((l - 9) / 2) + 1) (by omega)

/-- Low-threshold resolution for `k = 2`: for every `l ≥ 270`,
`2 * l + 1 ≤ offDiagRado 2 l ≤ 3 * l - 1 < 3 * l`. -/
theorem upper_bound_two (l : ℕ) (hl : 270 ≤ l) :
    2 * l + 1 ≤ offDiagRado 2 l ∧ offDiagRado 2 l ≤ 3 * l - 1 :=
  ⟨(lower_bound_le 2 l (by omega) (by omega)).1,
    offDiagRado_le_of_forces (by omega) (forcesMono_two_low hl)⟩

/-- Affirmative resolution of Section 5, Open Problem 5.1 of Collier Gaiser and Mykyta
Zavhorodko (arXiv:2612.02949, December 2, 2026): for every integer `k ≥ 2`, there exists `L ≥ 2`
such that for all `l ≥ L`, the off-diagonal Rado number `f(L_k, U_l)` exists and satisfies
`f(L_k, U_l) ≤ (k + 1) * l`. -/
theorem open_problem_5_1 (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ l : ℕ, L ≤ l →
      (∃ n : ℕ, 1 ≤ n ∧ ForcesMono k l n) ∧ offDiagRado k l ≤ (k + 1) * l := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨270, by omega, fun l hl => ⟨exists_forcesMono 2 l (by omega) (by omega), ?_⟩⟩
    have h := (upper_bound_two l hl).2
    omega
  · by_cases hk3 : k = 3
    · subst hk3
      refine ⟨50, by omega, fun l hl => ⟨exists_forcesMono 3 l (by omega) (by omega), ?_⟩⟩
      have h := (upper_bound_three.2 l hl).2
      omega
    · have hk4 : 4 ≤ k := by omega
      have hk4_pos : 1 ≤ k ^ 4 := Nat.pow_pos (by omega)
      refine ⟨2 * k ^ 4, by omega, fun l hl =>
        ⟨exists_forcesMono k l (by omega) (by omega), ?_⟩⟩
      have h := (upper_bound_ge_four k l hk4 hl).2.1
      have h2k : 2 * k ≤ l := by
        have h2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk4
        have h3 : 16 * k ^ 2 ≤ k ^ 4 := by
          calc 16 * k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = k ^ 4 := by ring
        omega
      refine h.trans ?_
      calc k * l + 2 * k ≤ k * l + l := by omega
        _ = (k + 1) * l := by ring

/-! ### Exact evaluations on two infinite families for every `k ≥ 3` -/

/-- Prime-obstruction exact formula: for every `k ≥ 3` and every odd `l` at least the explicit
threshold (`23` for `k = 3`, `4 * k ^ 2 + 10` for odd `k ≥ 5`, and `2 * k ^ 4` for even
`k ≥ 4`) such that `k * l + k - 1` is prime, `offDiagRado k l = k * l + k`. -/
theorem exact_rado_of_prime (k l : ℕ) (hk : 3 ≤ k) (hlodd : Odd l)
    (hl : (k = 3 ∧ 23 ≤ l) ∨ (5 ≤ k ∧ Odd k ∧ 4 * k ^ 2 + 10 ≤ l) ∨ (4 ≤ k ∧ 2 * k ^ 4 ≤ l))
    (hp : Nat.Prime (k * l + k - 1)) :
    offDiagRado k l = k * l + k := by
  have hk_le_l : k ≤ l := by
    rcases hl with ⟨rfl, h⟩ | ⟨_, _, h⟩ | ⟨hk4, h⟩
    · omega
    · have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
      omega
    · have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk4
      have h3 : 16 * k ^ 2 ≤ k ^ 4 := by
        calc 16 * k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 4 := by ring
      omega
  have hlb : k * l + k ≤ offDiagRado k l := (lower_bound_le k l (by omega) hk_le_l).2.1 hp
  have hub : offDiagRado k l ≤ k * l + k := by
    rcases hl with ⟨rfl, h⟩ | ⟨hk5, hko, h⟩ | ⟨hk4, h⟩
    · rcases upper_bound_three.1 l h hlodd with h1 | h2 <;> omega
    · exact (upper_bound_odd_ge_five k l hk5 hko h).2.2 hlodd
    · exact (upper_bound_ge_four k l hk4 h).2.2 hlodd
  omega

private theorem slope_three_blue_two {l N : ℕ} {c : ℕ → Bool} (hav : IsAvoiding 3 l N c)
    (hl : 270 ≤ l) (hle : l % 2 = 0) (hN : 3 * l + 2 ≤ N) (hc1 : c 1 = false)
    (hc2 : c 2 = true) : False := by
  have hblue_even : ∀ m : ℕ, 1 ≤ m ∧ m ≤ 66 → c (2 * m) = true := by
    rintro m ⟨hm1, hmb⟩
    cases hcm : c (2 * m)
    · exact False.elim (asc1_fast hav 2 (2 * m) hc2 hcm (by omega))
    · rfl
  have hc72 : c 72 = true := hblue_even 36 (by omega)
  have hred3 : ∀ j : ℕ, 1 ≤ j ∧ j ≤ 22 → c (3 * l - 3 * j) = false := by
    rintro j ⟨hj1, hj22⟩
    have hc6j : c (6 * j) = true := (show 2 * (3 * j) = 6 * j by ring) ▸
      hblue_even (3 * j) (by omega)
    exact frb2_scale hav j (l - j) 6 3 hc6j hc2 (by omega)
  have hblue3u : ∀ u : ℕ, 5 ≤ u → u ≤ 65 → u % 3 ≠ 0 → c (3 * l - u) = true := by
    intro u hu5 hu65 humod
    by_cases hr' : u % 3 = 2
    · set j : ℕ := u / 3
      have hp := sbp1_fast hav (k := 3) hc1 (hred3 j (by omega)) (by omega)
      exact (show 3 * l - 3 * j - (3 - 1) * 1 = 3 * l - u by omega) ▸ hp.1
    · set j : ℕ := u / 3 + 1
      have hp := sbp1_fast hav (k := 3) hc1 (hred3 j (by omega)) (by omega)
      exact (show 3 * l - 3 * j + (3 - 1) * 1 = 3 * l - u by omega) ▸ hp.2
  have hkill : ∀ c0 u x : ℕ, 2 ≤ c0 ∧ c0 ≤ 8 ∧ c0 % 2 = 0 ∧ 5 ≤ u ∧ u ≤ 65 ∧ u % 3 ≠ 0 ∧
      (x = 5 * ((l - c0) / 2) + 2 ∨ x = 5 * ((l - c0) / 2) - 2) ∧
      x % 4 = 0 ∧ 8 * (l - 9) = 2 * x + (3 * l - u) ∧ (3 * l - u) % 8 = 0 → False := by
    rintro c0 u x ⟨hc02, hc08, hc0e, hu5, hu65, humod, hxeq, hx4, hyeq, hy8⟩
    have hc10 : c (10 * c0) = true := (show 2 * (5 * c0) = 10 * c0 by ring) ▸
      hblue_even (5 * c0) (by omega)
    set d : ℕ := (l - c0) / 2
    have h2d : l - c0 = 2 * d := by omega
    have hrm : c (5 * d) = false := by
      exact frb2_nat hav c0 (l - c0) hc10 hc2 (by omega) (by rw [h2d]; ring)
    have hp := sbp1_fast hav (k := 3) hc1 hrm (by omega)
    have hcx : c x = true := by
      rcases hxeq with rfl | rfl
      · simpa using hp.2
      · simpa using hp.1
    exact three_quarter_eighth_contra hav (by omega) hc2 hc72 ⟨by omega, by omega, hcx⟩
      ⟨by omega, by omega, hblue3u u hu5 hu65 humod⟩ hx4 hyeq hy8 (by omega)
  by_cases h0 : l % 8 = 0
  · exact hkill 4 56 (5 * ((l - 4) / 2) + 2) (by omega)
  · by_cases h2 : l % 8 = 2
    · exact hkill 6 38 (5 * ((l - 6) / 2) - 2) (by omega)
    · by_cases h4 : l % 8 = 4
      · exact hkill 8 28 (5 * ((l - 8) / 2) - 2) (by omega)
      · exact hkill 2 58 (5 * ((l - 2) / 2) - 2) (by omega)

private theorem forcesMono_three_mod_five {l : ℕ} (hl : 270 ≤ l) (hmod : l % 5 = 1) :
    ForcesMono 3 l (3 * l + 2) := by
  set N : ℕ := 3 * l + 2
  refine forcesMono_of_no_avoiding fun c hav => ?_
  have hc1 := nfbc_fast hav (k := 3) (by omega)
  cases hc2 : c 2
  · have hc3 : c 3 = true := by
      simpa using rl1_fast (l := l) (k := 3) hav hc1 (by omega)
    have h3l : c (3 * l) = false := by
      rw [Nat.mul_comm]
      exact bu1_fast hav hc3 (by omega)
    have hhi : c (3 * l + 2) = true := by
      have hp := sbp1_fast hav (k := 3) hc1 h3l (by omega)
      simpa using hp.2
    have hlo : c (3 * (l - 1)) = true := by
      cases h : c (3 * (l - 1))
      · exact False.elim (nr3_fast hav 1 1 1 hc1 hc2 h h3l (by omega))
      · rfl
    set q : ℕ := (l - 1) / 5
    have hq : l - 1 = 5 * q := by omega
    set A : ℕ := 2 * q
    set B : ℕ := 3 * q + 1
    have hB : 3 * l + 2 = 5 * B := by omega
    refine not_blue_two hav (show A + B = l by omega)
      (Or.inr ⟨by omega, by omega, hlo⟩) (Or.inr ⟨by omega, le_refl N, hhi⟩)
      (by omega) (by omega) hc3 ?_
    have hqp : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hBp : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [N, A]
    rw [hq, hB]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  · by_cases hlo : l % 2 = 1
    · exact anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 2) (c2 := 0)
        (a1 := 1) (a2 := 1) (t := 1) (by omega) hc2 rfl
        (Or.inr ⟨by omega, by omega, hc1⟩) (Or.inl rfl) rfl
        (by omega) (by omega) (by omega) (by omega)
    · exact slope_three_blue_two hav hl (by omega) (by omega) hc1 hc2

/-- Exact Robertson-Schaal coincidence formula: for every `k ≥ 3` and every `l` (of either parity)
satisfying `l ≡ 1 (mod 2 * k - 1)` above the explicit threshold (`270` for `k = 3`,
`4 * k ^ 2 + 10` for odd `k ≥ 5`, and `2 * k ^ 4` for even `k ≥ 4`),
`offDiagRado k l = k * l + k - 1`. -/
theorem exact_rado_robertson_schaal (k l : ℕ) (hk : 3 ≤ k)
    (hl : (k = 3 ∧ 270 ≤ l) ∨ (5 ≤ k ∧ Odd k ∧ 4 * k ^ 2 + 10 ≤ l) ∨ (4 ≤ k ∧ 2 * k ^ 4 ≤ l))
    (hmod : l % (2 * k - 1) = 1) :
    offDiagRado k l = k * l + k - 1 := by
  rcases hl with ⟨rfl, h⟩ | ⟨hk5, hko, h⟩ | ⟨hk4, h⟩
  · have hlb := (lower_bound_le 3 l (by omega) (by omega)).1
    have hub := offDiagRado_le_of_forces (by omega) (forcesMono_three_mod_five h hmod)
    omega
  · have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
    have hlb := (lower_bound_le k l (by omega) (by omega)).1
    have hfm : ForcesMono k l (k * l + k - 1) := by
      refine forcesMono_of_no_avoiding fun c hav => ?_
      have hc1 := no_first_blue_core hav (by omega) (by omega) (Or.inr h)
      cases hc2 : c 2
      · exact red_one_two_contra_ge_four hav (by omega) (by omega)
          (Or.inr (Or.inr ⟨hmod, le_refl _⟩)) hc1 hc2
      · exact red_one_blue_two_odd hav hk5 (Nat.odd_iff.mp hko) h (by omega) hc1 hc2
    have hklp : 1 ≤ k * l := Nat.mul_pos (by omega) (by omega)
    have hub := offDiagRado_le_of_forces (by omega) hfm
    omega
  · have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk4
    have hl_quad : 4 * k ^ 2 + 10 ≤ l := by
      have h3 : 16 * k ^ 2 ≤ k ^ 4 := by
        calc 16 * k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 4 := by ring
      omega
    have hlb := (lower_bound_le k l (by omega) (by omega)).1
    have hfm : ForcesMono k l (k * l + k - 1) := by
      refine forcesMono_of_no_avoiding fun c hav => ?_
      have hc1 := no_first_blue_core hav (by omega) (by omega) (Or.inr hl_quad)
      cases hc2 : c 2
      · exact red_one_two_contra_ge_four hav hk4 (by omega)
          (Or.inr (Or.inr ⟨hmod, le_refl _⟩)) hc1 hc2
      · rcases Nat.even_or_odd k with ⟨r, hr⟩ | hko
        · exact red_one_blue_two_even hav hk4 (by omega) h (by omega) hc1 hc2
        · exact red_one_blue_two_odd hav (by have := Nat.odd_iff.mp hko; omega)
            (Nat.odd_iff.mp hko) hl_quad (by omega) hc1 hc2
    have hklp : 1 ≤ k * l := Nat.mul_pos (by omega) (by omega)
    have hub := offDiagRado_le_of_forces (by omega) hfm
    omega

/-! ### Parametric two-slope Egyptian decompositions and exact asymptotic slope for all `k ≥ 2` -/

private theorem mod_eq_of_add_mod {m a b c : ℕ} (hm : 1 ≤ m)
    (h : (a % m + (m + b - c)) % m = b) (hb : b < m) (hc : c < m) : a % m = c := by
  have ha : a % m < m := Nat.mod_lt a hm
  set z : ℕ := a % m + (m + b - c)
  have hdm := Nat.div_add_mod z m
  rw [h] at hdm
  by_cases h1 : z < m
  · have hq : z / m = 0 := Nat.div_eq_of_lt h1
    rw [hq, mul_zero, zero_add] at hdm; dsimp only [z] at hdm; omega
  · by_cases h2 : z < 2 * m
    · have hq : z / m = 1 := by
        have hsub : z - m < m := by omega
        have he : z = z - m + m := by omega
        rw [he, Nat.add_div_right _ hm, Nat.div_eq_of_lt hsub]
      rw [hq, mul_one] at hdm; dsimp only [z] at hdm; omega
    · have hq : z / m = 2 := by
        have hsub : z - 2 * m < m := by dsimp only [z]; omega
        have he : z = z - 2 * m + m * 2 := by omega
        rw [he, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hsub]
      rw [hq] at hdm; dsimp only [z] at hdm; omega

private theorem coprime_slope_two (t : ℕ) :
    let r := 6 * t + 1
    let pa := 4 * r + 1
    let pb := 4 * r + 3
    let qb := 2 * r + 1
    Nat.Coprime (4 * qb * pb) (pa * r) := by
  intro r pa pb qb
  have h1 : Nat.Coprime 2 pa := Nat.Coprime.symm ((by dsimp only [pa, r]; omega : pa % 2 = 1) |>
    Nat.odd_iff.mpr |> Nat.coprime_two_right.mpr)
  have h2 : Nat.Coprime 2 r := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by dsimp only [r]; omega))
  have h4_pa : Nat.Coprime 4 pa := by
    have he : (4 : ℕ) = 2 * 2 := rfl
    rw [he]
    exact h1.mul_left h1
  have h4_r : Nat.Coprime 4 r := by
    have he : (4 : ℕ) = 2 * 2 := rfl
    rw [he]
    exact h2.mul_left h2
  have hqb_pa : Nat.Coprime qb pa := by
    have he : pa = qb * 2 - 1 := by dsimp only [pa, qb]; omega
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hd3 : p ∣ qb * 2 := dvd_mul_of_dvd_left hd1 2
    have hd4 : p ∣ 1 := by
      have hsub : qb * 2 - pa = 1 := by dsimp only [pa, qb]; omega
      rw [← hsub]
      exact Nat.dvd_sub hd3 hd2
    exact absurd (Nat.le_of_dvd (by omega) hd4) (by have := hp.two_le; omega)
  have hqb_r : Nat.Coprime qb r := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hsub : qb - 2 * r = 1 := by dsimp only [qb]; omega
    have hd3 : p ∣ 1 := hsub ▸ Nat.dvd_sub hd1 (dvd_mul_of_dvd_right hd2 2)
    exact absurd (Nat.le_of_dvd (by omega) hd3) (by have := hp.two_le; omega)
  have hpb_pa : Nat.Coprime pb pa := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hsub : pb - pa = 2 := by dsimp only [pb, pa]; omega
    have hd3 : p ∣ 2 := hsub ▸ Nat.dvd_sub hd1 hd2
    rcases (Nat.dvd_prime Nat.prime_two).mp hd3 with h1' | h2'
    · exact absurd h1' hp.ne_one
    · subst h2'
      have : pa % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
      dsimp only [pa, r] at this
      omega
  have hpb_r : Nat.Coprime pb r := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hsub : pb - 4 * r = 3 := by dsimp only [pb]; omega
    have hd3 : p ∣ 3 := hsub ▸ Nat.dvd_sub hd1 (dvd_mul_of_dvd_right hd2 4)
    rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h1' | h3'
    · exact absurd h1' hp.ne_one
    · subst h3'
      have : r % 3 = 0 := Nat.mod_eq_zero_of_dvd hd2
      dsimp only [r] at this
      omega
  exact ((h4_pa.mul_left hqb_pa).mul_left hpb_pa).mul_right
    ((h4_r.mul_left hqb_r).mul_left hpb_r)

private theorem slope_two_red_oracle (t l N M : ℕ) {c : ℕ → Bool} (hav : IsAvoiding 2 l N c)
    (hM : M = 32 * (4 * (6 * t + 1) + 1) * (4 * (6 * t + 1) + 3) * (2 * (6 * t + 1) + 1) *
      (6 * t + 1) * ((4 * (6 * t + 1) + 3) * (6 * t + 1) + 2))
    (hM_ge : 100 ≤ M) (hM_l : M + 100 ≤ l) (hN_ge : 2 * l + M + 2 ≤ N)
    (hM_cc : ∀ cc : ℕ, cc ≤ 5 * (2 * (6 * t + 1) + 1) * (4 * (6 * t + 1) + 3) * (6 * t + 1) +
        5 * (2 * (6 * t + 1) + 1) →
      4 * cc * (4 * (6 * t + 1) + 3) ≤ M ∧ cc + (2 * (6 * t + 1) + 1) ≤ M)
    (hslope_bound : ∀ p q cc : ℕ,
      (p = 4 * (6 * t + 1) + 1 ∧ q = 2 * (6 * t + 1) ∨
        p = 4 * (6 * t + 1) + 3 ∧ q = 2 * (6 * t + 1) + 1) →
      1 ≤ cc → cc < l → p * ((l - cc) / q) + 1 ≤ N)
    (hc2 : c 2 = true) (p q cc : ℕ)
    (hpq : p = 4 * (6 * t + 1) + 1 ∧ q = 2 * (6 * t + 1) ∨
      p = 4 * (6 * t + 1) + 3 ∧ q = 2 * (6 * t + 1) + 1)
    (hcc3 : 3 ≤ cc)
    (hcc_hi : cc ≤ 5 * (2 * (6 * t + 1) + 1) * (4 * (6 * t + 1) + 3) * (6 * t + 1) +
      5 * (2 * (6 * t + 1) + 1))
    (hdvd : q ∣ l - cc) : c (p * ((l - cc) / q)) = false := by
  set r : ℕ := 6 * t + 1
  set pa : ℕ := 4 * r + 1
  set qa : ℕ := 2 * r
  set pb : ℕ := 4 * r + 3
  set qb : ℕ := 2 * r + 1
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hpa1 : 5 ≤ pa := by dsimp only [pa]; omega
  have hpb1 : 7 ≤ pb := by dsimp only [pb]; omega
  have hqb1 : 3 ≤ qb := by dsimp only [qb]; omega
  have hpar_pos : 1 ≤ pa * r := Nat.mul_pos (by omega) hr1
  have _ := hM_ge
  have hq1 : 1 ≤ q := by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> dsimp only [qa, qb] <;> omega
  have hp_eq : p = 2 * q + 1 := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [pa, qa, pb, qb] <;> omega
  have hq_le : q ≤ qb := by
    rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> dsimp only [qa, qb] <;> omega
  have hp_le : p ≤ pb := by
    rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only [pa, pb] <;> omega
  have h4ccp : 4 * cc * p ≤ M :=
    (Nat.mul_le_mul_left (4 * cc) hp_le).trans (hM_cc cc hcc_hi).1
  have hccl : cc < l := by have := (hM_cc cc hcc_hi).2; omega
  have hwn : p * ((l - cc) / q) ≤ N :=
    (Nat.le_succ _).trans (hslope_bound p q cc hpq (by omega) hccl)
  by_cases hle : l % 2 = 0
  · have hblue4 : ∀ m : ℕ, 1 ≤ m → 4 * m ≤ 4 * cc * p → c (4 * m) = true := by
      intro m hm1 hmb
      cases hcm : c (4 * m)
      · exfalso
        exact asc1_fast hav 1 (2 * m) hc2 hcm (by omega)
      · rfl
    exact force_slope_red_mult4 hav hq1 hp_eq (by omega) hccl hdvd hc2 hblue4 hwn (by omega)
  · have hblue2 : ∀ m : ℕ, 2 * (2 * m + 1) ≤ M → c (2 * (2 * m + 1)) = true := by
      intro m hmb
      cases hcm : c (2 * (2 * m + 1))
      · exfalso
        exact asc1_fast hav 1 (2 * m + 1) hc2 hcm (by omega)
      · rfl
    have hodd_cc : ∀ d : ℕ, 1 ≤ d → d % 2 = 1 → 2 * d * p ≤ M → q ∣ l - d →
        c (p * ((l - d) / q)) = false := by
      intro d hd1 hdo hdm hdvdd
      have hdl : d < l := by
        have h1 : d ≤ 2 * d * p := by
          calc d ≤ d * (2 * p) := Nat.le_mul_of_pos_right d (by omega)
            _ = 2 * d * p := by ring
        omega
      have hwnd : p * ((l - d) / q) ≤ N := by
        have h := hslope_bound p q d hpq hd1 hdl
        omega
      have hcbd : c (2 * d * p) = true := by
        set dhalf : ℕ := d / 2
        have h1 : d = 2 * dhalf + 1 := by dsimp only [dhalf]; omega
        have hdp_odd : (d * p) % 2 = 1 := by
          have h2 : d * p = 2 * (2 * dhalf * q + dhalf + q) + 1 := by
            rw [h1, hp_eq]; ring
          omega
        set m : ℕ := (d * p) / 2
        have hm1 : 2 * m + 1 = d * p := by dsimp only [m]; omega
        have he : 2 * d * p = 2 * (2 * m + 1) := by rw [hm1]; ring
        exact he ▸ hblue2 m (by linarith)
      exact force_slope_red_two_mod4 hav hq1 hp_eq hd1 hdo hdl hdvdd hc2 hcbd hwnd (by omega)
    by_cases hcco : cc % 2 = 1
    · exact hodd_cc cc (by omega) hcco (by linarith) hdvd
    · set s : ℕ := cc / 2
      have hcc_2s : cc = 2 * s := by dsimp only [s]; omega
      have hq_odd : q % 2 = 1 := by
        rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exfalso
          rcases hdvd with ⟨u, hu⟩
          have h1 : qa * u = 2 * (r * u) := by dsimp only [qa]; ring
          omega
        · dsimp only [qb]; omega
      have hc4sp : c (4 * s * p) = true := by
        cases h : c (4 * s * p)
        · exfalso
          set d0 : ℕ := (l - 1) % q + 1
          set d1 : ℕ := if d0 % 2 = 1 then d0 else d0 + q
          have hd1_odd : d1 % 2 = 1 := by dsimp only [d1]; split_ifs <;> omega
          have hd1_b : 1 ≤ d1 ∧ d1 ≤ 2 * q := by
            have := Nat.mod_lt (l - 1) hq1
            dsimp only [d1, d0]
            split_ifs <;> omega
          have hdvd_d0 : q ∣ l - d0 :=
            ⟨(l - 1) / q, by have := Nat.div_add_mod (l - 1) q; dsimp only [d0]; omega⟩
          have hdvd_d1 : q ∣ l - d1 := by
            dsimp only [d1]
            split_ifs
            · exact hdvd_d0
            · rcases hdvd_d0 with ⟨u, hu⟩
              have hu2 : 2 ≤ u := by
                have h1 : 2 * q < l := by
                  have h0 := (hM_cc qb (by omega)).2
                  linarith
                by_contra hc
                have hqu : q * u ≤ q * 1 := Nat.mul_le_mul_left q (by omega)
                rw [mul_one] at hqu
                have hd0q : d0 ≤ q := by have := Nat.mod_lt (l - 1) hq1; dsimp only [d0]; omega
                omega
              exact ⟨u - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hu]; omega⟩
          set d2 : ℕ := d1 + 4 * s * q
          have h4sq_even : 4 * s * q = 2 * (2 * s * q) := by ring
          have hd2_odd : d2 % 2 = 1 := by dsimp only [d2]; omega
          have h2d2p : 2 * d2 * p ≤ M := by
            have h1 : d2 = d1 + 2 * cc * q := by dsimp only [d2]; rw [hcc_2s]; ring
            have h2 : 2 * d2 * p = 2 * d1 * p + 4 * cc * p * q := by rw [h1]; ring
            have h3 : 4 * cc * pb * qb ≤ 20 * pb * qb * qb * (pb * r + 1) := by
              calc 4 * cc * pb * qb = (4 * pb * qb) * cc := by ring
                _ ≤ (4 * pb * qb) * (5 * qb * pb * r + 5 * qb) := Nat.mul_le_mul_left _ hcc_hi
                _ = 20 * pb * qb * qb * (pb * r + 1) := by ring
            have h4 : 2 * d1 * p ≤ 4 * qb * pb := by
              calc 2 * d1 * p ≤ (2 * (2 * qb)) * pb :=
                    Nat.mul_le_mul (by linarith [hd1_b.2]) hp_le
                _ = 4 * qb * pb := by ring
            have h5 : 4 * cc * p * q ≤ 4 * cc * pb * qb := by
              calc 4 * cc * p * q = (4 * cc) * (p * q) := by ring
                _ ≤ (4 * cc) * (pb * qb) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp_le hq_le)
                _ = 4 * cc * pb * qb := by ring
            have h6 : 4 * qb * pb + 20 * pb * qb * qb * (pb * r + 1) ≤ M := by
              have hqb_pa : qb ≤ pa := by dsimp only [qb, pa]; omega
              have hpa_r : qb ≤ pa * r := le_trans hqb_pa (Nat.le_mul_of_pos_right pa hr1)
              have hsub : 20 * pb * qb * qb * (pb * r + 1) ≤
                  20 * pa * pb * qb * r * (pb * r + 2) := by
                calc 20 * pb * qb * qb * (pb * r + 1)
                    = (20 * (pb * qb) * qb) * (pb * r + 1) := by ring
                  _ ≤ (20 * (pb * qb) * (pa * r)) * (pb * r + 2) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_r) (by omega)
                  _ = 20 * pa * pb * qb * r * (pb * r + 2) := by ring
              have hsub3 : 4 * qb * pb ≤ 12 * pa * pb * qb * r * (pb * r + 2) := by
                have ha : 1 ≤ pa * r * (pb * r + 2) := Nat.mul_pos hpar_pos (by omega)
                calc 4 * qb * pb = 4 * (qb * pb) := by ring
                  _ ≤ 12 * (qb * pb) := by omega
                  _ ≤ (12 * (qb * pb)) * (pa * r * (pb * r + 2)) :=
                    Nat.le_mul_of_pos_right _ ha
                  _ = 12 * pa * pb * qb * r * (pb * r + 2) := by ring
              rw [hM]; linarith
            linarith
          have hq4s : q * (4 * s) = 4 * s * q := by ring
          have hd2_lt : d2 < l := by
            have hb : 2 * d2 ≤ 2 * d2 * p := Nat.le_mul_of_pos_right _ (by omega)
            omega
          have hd1_le_d2 : d1 ≤ d2 := Nat.le_add_right d1 (4 * s * q)
          have hdvd_d2 : q ∣ l - d2 := by
            rcases hdvd_d1 with ⟨u, hu⟩
            have hu_ge : 4 * s + 1 ≤ u := by
              by_contra hc
              have hqu : q * u ≤ q * (4 * s) := Nat.mul_le_mul_left q (by omega)
              rw [hq4s] at hqu
              dsimp only [d2] at hd2_lt; omega
            exact ⟨u - 4 * s, by rw [Nat.mul_sub_left_distrib, hq4s]; dsimp only [d2]; omega⟩
          have hr1' := hodd_cc d1 hd1_b.1 hd1_odd
            ((Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hd1_le_d2)).trans h2d2p) hdvd_d1
          have hr2' := hodd_cc d2 (le_trans hd1_b.1 hd1_le_d2) hd2_odd h2d2p hdvd_d2
          have hdiff : (l - d1) / q = (l - d2) / q + 4 * s := by
            rcases hdvd_d2 with ⟨u, hu⟩
            have h1 : l - d1 = q * (u + 4 * s) := by
              rw [Nat.mul_add, hq4s]; dsimp only [d2] at hu; omega
            rw [h1, hu, Nat.mul_div_cancel_left _ hq1, Nat.mul_div_cancel_left _ hq1]
          have hw2_pos : 1 ≤ p * ((l - d2) / q) := by
            rcases hdvd_d2 with ⟨u, hu⟩
            have hu1 : 1 ≤ u := by
              rcases Nat.eq_zero_or_pos u with rfl | hpos
              · rw [mul_zero] at hu; omega
              · exact hpos
            rw [hu, Nat.mul_div_cancel_left _ hq1]
            exact Nat.mul_pos (by omega) hu1
          have hw1_n : p * ((l - d1) / q) ≤ N := (Nat.le_succ _).trans
            (hslope_bound p q d1 hpq hd1_b.1 (lt_of_le_of_lt hd1_le_d2 hd2_lt))
          have h2ccp : 2 * cc * p = 4 * s * p := by rw [hcc_2s]; ring
          have h4sp_pos : 1 ≤ 4 * s * p := Nat.mul_pos (by omega) (by omega)
          have h4sp_n : 4 * s * p ≤ N := by linarith
          refine not_red_two hav (c1 := 1) (c2 := 1) rfl
            (Or.inr ⟨h4sp_pos, h4sp_n, h⟩)
            (Or.inr ⟨hw2_pos, by rw [hdiff, Nat.mul_add] at hw1_n; linarith, hr2'⟩)
            (by rw [hdiff, Nat.mul_add]; linarith) hw1_n hr1' ?_
          rw [hdiff, Nat.mul_add]
          ring
        · rfl
      set u : ℕ := (l - cc) / q
      have hqu : l - cc = q * u := (Nat.mul_div_cancel' hdvd).symm
      have hu1 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with hz | hpos
        · rw [hz, mul_zero] at hqu; omega
        · exact hpos
      have h2ccp : 2 * cc * p = 4 * s * p := by rw [hcc_2s]; ring
      have h2ccp_pos : 1 ≤ 2 * cc * p := Nat.mul_pos (by omega) (by omega)
      refine force_red_of_blue_two hav (c1 := cc) (c2 := l - cc) (by omega) (by omega) (by omega)
        ⟨h2ccp_pos, by linarith, h2ccp ▸ hc4sp⟩ (Nat.mul_pos (by omega) hu1) hwn
        ⟨by omega, by omega, hc2⟩ ?_
      have hccp : (cc : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hup : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hqu]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      rw [hp_eq]
      push_cast
      ring

private theorem slope_two_cfix_blue (t l N M : ℕ) {c : ℕ → Bool} (hav : IsAvoiding 2 l N c)
    (hM : M = 32 * (4 * (6 * t + 1) + 1) * (4 * (6 * t + 1) + 3) * (2 * (6 * t + 1) + 1) *
      (6 * t + 1) * ((4 * (6 * t + 1) + 3) * (6 * t + 1) + 2))
    (hM_l : M + 100 ≤ l) (hN_ge : 2 * l + M + 2 ≤ N)
    (h4qb_le : 4 * (2 * (6 * t + 1) + 1) *
      ((4 * (6 * t + 1) + 1) * ((4 * (6 * t + 1) + 3) * (6 * t + 1) + 2)) ≤ M)
    (hcfix_pos : 1 ≤ (4 * (6 * t + 1) + 1) * ((4 * (6 * t + 1) + 3) * (6 * t + 1) + 2))
    (hslope_bound : ∀ p q cc : ℕ,
      (p = 4 * (6 * t + 1) + 1 ∧ q = 2 * (6 * t + 1) ∨
        p = 4 * (6 * t + 1) + 3 ∧ q = 2 * (6 * t + 1) + 1) →
      1 ≤ cc → cc < l → p * ((l - cc) / q) + 1 ≤ N)
    (hc2 : c 2 = true) :
    c (4 * (2 * (6 * t + 1) + 1) *
      ((4 * (6 * t + 1) + 1) * ((4 * (6 * t + 1) + 3) * (6 * t + 1) + 2))) = true := by
  set r : ℕ := 6 * t + 1
  set pa : ℕ := 4 * r + 1
  set qa : ℕ := 2 * r
  set pb : ℕ := 4 * r + 3
  set qb : ℕ := 2 * r + 1
  obtain ⟨cfix, hcfix⟩ : ∃ cfix : ℕ, cfix = pa * (pb * r + 2) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hpa1 : 5 ≤ pa := by dsimp only [pa]; omega
  have hpb1 : 7 ≤ pb := by dsimp only [pb]; omega
  have hqb1 : 3 ≤ qb := by dsimp only [qb]; omega
  have hqbc_pos : 1 ≤ qb * cfix := Nat.mul_pos (by omega) (hcfix.symm ▸ hcfix_pos)
  have h4qbc_eq : 4 * qb * cfix = 4 * (qb * cfix) := by ring
  have h2qbc_eq : 2 * qb * cfix = 2 * (qb * cfix) := by ring
  by_cases hle : l % 2 = 0
  · rw [← hcfix] at h4qb_le ⊢
    cases h : c (4 * qb * cfix)
    · exact False.elim (anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 1)
        (c2 := 0) (a1 := 4 * qb * cfix) (a2 := 1) (t := 2 * qb * cfix) (by omega) hc2 rfl
        (Or.inr ⟨by omega, by linarith, h⟩) (Or.inl rfl) (by ring)
        (by omega) (by omega) (by omega) (by omega))
    · rfl
  · rw [← hcfix] at h4qb_le ⊢
    cases h : c (4 * qb * cfix)
    · exfalso
      obtain ⟨sfix, hsfix⟩ : ∃ sfix : ℕ, sfix = qb * (pb * r + 2) := ⟨_, rfl⟩
      have h4s : 4 * qb * cfix = 4 * sfix * pa := by rw [hcfix, hsfix]; ring
      set d0 : ℕ := (l - 1) % qa + 1
      have hd0_odd : d0 % 2 = 1 := by
        have := Nat.div_add_mod (l - 1) qa
        have h1 : qa * ((l - 1) / qa) = 2 * (r * ((l - 1) / qa)) := by dsimp only [qa]; ring
        dsimp only [d0]; omega
      have hd0_b : 1 ≤ d0 ∧ d0 ≤ qa := by
        have := Nat.mod_lt (l - 1) (show 1 ≤ qa by dsimp only [qa]; omega)
        dsimp only [d0]; omega
      have hdvd_d0 : qa ∣ l - d0 :=
        ⟨(l - 1) / qa, by have := Nat.div_add_mod (l - 1) qa; dsimp only [d0]; omega⟩
      set d2 : ℕ := d0 + 4 * sfix * qa
      have hd2_odd : d2 % 2 = 1 := by
        have : 4 * sfix * qa = 2 * (2 * sfix * qa) := by ring
        dsimp only [d2]; omega
      have h2d2 : 2 * d2 * pa ≤ M := by
        have h1 : 2 * d2 * pa = 2 * d0 * pa + 16 * pa * qb * r * (pb * r + 2) := by
          dsimp only [d2, qa]; rw [hsfix]; ring
        have h2 : 2 * d0 * pa ≤ 4 * (pa * r) := by
          calc 2 * d0 * pa ≤ 2 * (2 * r) * pa :=
                Nat.mul_le_mul_right pa (Nat.mul_le_mul_left 2 hd0_b.2)
            _ = 4 * (pa * r) := by ring
        have h3 : 16 * pa * qb * r * (pb * r + 2) ≤ 16 * pa * pb * qb * r * (pb * r + 2) := by
          have ha : 16 * (pa * qb * r) ≤ (16 * (pa * qb * r)) * pb :=
            Nat.le_mul_of_pos_right _ (by omega)
          calc 16 * pa * qb * r * (pb * r + 2)
              = (16 * (pa * qb * r)) * (pb * r + 2) := by ring
            _ ≤ ((16 * (pa * qb * r)) * pb) * (pb * r + 2) := Nat.mul_le_mul_right _ ha
            _ = 16 * pa * pb * qb * r * (pb * r + 2) := by ring
        have h4 : 4 * (pa * r) ≤ 16 * pa * pb * qb * r * (pb * r + 2) := by
          have ha : 1 ≤ pb * qb * (pb * r + 2) :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          calc 4 * (pa * r) ≤ 16 * (pa * r) := by omega
            _ ≤ (16 * (pa * r)) * (pb * qb * (pb * r + 2)) := Nat.le_mul_of_pos_right _ ha
            _ = 16 * pa * pb * qb * r * (pb * r + 2) := by ring
        rw [h1, hM]; linarith
      have hblue_odd : ∀ d : ℕ, 1 ≤ d → d % 2 = 1 → 2 * d * pa ≤ M → c (2 * d * pa) = true := by
        intro d hd1 hdo hdm
        cases hcd : c (2 * d * pa)
        · exfalso
          set dhalf : ℕ := d / 2
          have h1 : d = 2 * dhalf + 1 := by dsimp only [dhalf]; omega
          have hdpa : (d * pa) % 2 = 1 := by
            have h2 : d * pa = 2 * (4 * dhalf * r + dhalf + 2 * r) + 1 := by
              rw [h1]; dsimp only [pa]; ring
            omega
          have hdpa_pos : 1 ≤ d * pa := Nat.mul_pos hd1 (by omega)
          have h2dpa : 2 * d * pa = 2 * (d * pa) := by ring
          exact anchor_shift_contra hav (by omega) (by omega) (b := 2) (c1 := 1) (c2 := 0)
            (a1 := 2 * d * pa) (a2 := 1) (t := d * pa) (by omega) hc2 rfl
            (Or.inr ⟨by omega, by omega, hcd⟩) (Or.inl rfl) (by ring)
            hdpa_pos (by omega) (by omega) (by omega)
        · rfl
      have hqa4s : qa * (4 * sfix) = 4 * sfix * qa := by ring
      have hd2_lt : d2 < l := by
        have hb : 2 * d2 ≤ 2 * d2 * pa := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hd0_le_d2 : d0 ≤ d2 := Nat.le_add_right d0 (4 * sfix * qa)
      have hd0_lt : d0 < l := lt_of_le_of_lt hd0_le_d2 hd2_lt
      have hdvd_d2 : qa ∣ l - d2 := by
        rcases hdvd_d0 with ⟨u, hu⟩
        have hug : 4 * sfix + 1 ≤ u := by
          by_contra hc
          have hqu : qa * u ≤ qa * (4 * sfix) := Nat.mul_le_mul_left qa (by omega)
          rw [hqa4s] at hqu
          dsimp only [d2] at hd2_lt; omega
        exact ⟨u - 4 * sfix, by rw [Nat.mul_sub_left_distrib, hqa4s]; dsimp only [d2]; omega⟩
      have hqa_pos : 1 ≤ qa := by dsimp only [qa]; omega
      have h2d0_pa : 2 * d0 * pa ≤ M :=
        (Nat.mul_le_mul_right pa (Nat.mul_le_mul_left 2 hd0_le_d2)).trans h2d2
      have hd2_pos : 1 ≤ d2 := le_trans hd0_b.1 hd0_le_d2
      have hw0_n : pa * ((l - d0) / qa) ≤ N :=
        (Nat.le_succ _).trans (hslope_bound pa qa d0 (Or.inl ⟨rfl, rfl⟩) hd0_b.1 hd0_lt)
      have hw2_n : pa * ((l - d2) / qa) ≤ N :=
        (Nat.le_succ _).trans (hslope_bound pa qa d2 (Or.inl ⟨rfl, rfl⟩) hd2_pos hd2_lt)
      have hr0 := force_slope_red_two_mod4 hav (p := pa) (q := qa) (cc := d0)
        hqa_pos (by dsimp only [pa, qa]; ring) hd0_b.1 hd0_odd hd0_lt hdvd_d0 hc2
        (hblue_odd d0 hd0_b.1 hd0_odd h2d0_pa) hw0_n (by omega)
      have hr2 := force_slope_red_two_mod4 hav (p := pa) (q := qa) (cc := d2)
        hqa_pos (by dsimp only [pa, qa]; ring) hd2_pos hd2_odd hd2_lt hdvd_d2 hc2
        (hblue_odd d2 hd2_pos hd2_odd h2d2) hw2_n (by omega)
      have hdiff : (l - d0) / qa = (l - d2) / qa + 4 * sfix := by
        rcases hdvd_d2 with ⟨u, hu⟩
        have h1 : l - d0 = qa * (u + 4 * sfix) := by
          rw [Nat.mul_add, hqa4s]; dsimp only [d2] at hu; omega
        rw [h1, hu, Nat.mul_div_cancel_left _ hqa_pos, Nat.mul_div_cancel_left _ hqa_pos]
      have hw2_pos : 1 ≤ pa * ((l - d2) / qa) := by
        rcases hdvd_d2 with ⟨u, hu⟩
        have hu1 : 1 ≤ u := by
          rcases Nat.eq_zero_or_pos u with rfl | hpos
          · rw [mul_zero] at hu; omega
          · exact hpos
        rw [hu, Nat.mul_div_cancel_left _ hqa_pos]
        exact Nat.mul_pos (by omega) hu1
      refine not_red_two hav (c1 := 1) (c2 := 1) rfl
        (Or.inr ⟨by omega, by linarith, h⟩) (Or.inr ⟨hw2_pos, hw2_n, hr2⟩)
        (by rw [hdiff, Nat.mul_add]; linarith) hw0_n hr0 ?_
      rw [hdiff, hcfix, hsfix]; ring
    · rfl

private theorem slope_two_end {r l cfix N ca cb baseRhs : ℕ} {posB : Bool} {c : ℕ → Bool}
    (hav : IsAvoiding 2 l N c) (hr1 : 1 ≤ r) (hcfix_pos : 1 ≤ cfix)
    (h4qb_n : 4 * (2 * r + 1) * cfix ≤ N) (hc1 : c 1 = false) (hc2 : c 2 = true)
    (hcfix_blue : c (4 * (2 * r + 1) * cfix) = true) (hcal : ca ≤ l) (hcbl : cb ≤ l)
    (hdvd_ca : 2 * r ∣ l - ca) (hdvd_cb : 2 * r + 1 ∣ l - cb)
    (hwa_ge2 : 2 ≤ (4 * r + 1) * ((l - ca) / (2 * r)))
    (hwb_ge2 : 2 ≤ (4 * r + 3) * ((l - cb) / (2 * r + 1)))
    (hwa_n : (4 * r + 1) * ((l - ca) / (2 * r)) + 1 ≤ N)
    (hwb_n : (4 * r + 3) * ((l - cb) / (2 * r + 1)) + 1 ≤ N)
    (hwa_red : c ((4 * r + 1) * ((l - ca) / (2 * r))) = false)
    (hwb_red : c ((4 * r + 3) * ((l - cb) / (2 * r + 1))) = false)
    (hy4 : (if posB then (4 * r + 3) * ((l - cb) / (2 * r + 1)) + 1
      else (4 * r + 3) * ((l - cb) / (2 * r + 1)) - 1) % 4 = 0)
    (hpaz : (4 * r + 1) * ca + (4 * r + 3) * cb = baseRhs)
    (hbaseRhs : baseRhs = if posB then 4 * (2 * r + 1) * cfix + (2 * r + 1) + 2 * r
      else 4 * (2 * r + 1) * cfix + 2 * r - (2 * r + 1)) : False := by
  set pa : ℕ := 4 * r + 1
  set qa : ℕ := 2 * r
  set pb : ℕ := 4 * r + 3
  set qb : ℕ := 2 * r + 1
  set wa : ℕ := pa * ((l - ca) / qa)
  set wb : ℕ := pb * ((l - cb) / qb)
  set y : ℕ := if posB then wb + 1 else wb - 1
  set x : ℕ := wa + 1
  have hcy : c y = true := by
    have hp := sbp1_fast hav (k := 2) hc1 hwb_red (by omega)
    dsimp only [y]; cases posB
    · simpa using hp.1
    · simpa using hp.2
  have hcx : c x = true := by
    have hp := sbp1_fast hav (k := 2) hc1 hwa_red (by omega)
    simpa [x] using hp.2
  obtain ⟨B, h4B⟩ : ∃ B : ℕ, 4 * B = y := ⟨y / 4, by omega⟩
  have hB1 : 1 ≤ B := by
    dsimp only [y] at h4B
    cases posB
    · rw [if_neg Bool.false_ne_true] at h4B; omega
    · rw [if_pos rfl] at h4B; omega
  have hid_n : 4 * qb * cfix + 4 * qb * B + qa * x = 4 * qb * l := by
    have h1 : qa * x + pa * ca = pa * l + qa := by
      have hmul : qa * ((l - ca) / qa) = l - ca := Nat.mul_div_cancel' hdvd_ca
      have hsub : pa * (l - ca) + pa * ca = pa * l := by
        rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left pa hcal)]
      calc qa * x + pa * ca = pa * (qa * ((l - ca) / qa)) + pa * ca + qa := by
            dsimp only [x, wa]; ring
        _ = pa * l + qa := by rw [hmul, hsub]
    have hqbw : qb * wb + pb * cb = pb * l := by
      have hmul : qb * ((l - cb) / qb) = l - cb := Nat.mul_div_cancel' hdvd_cb
      calc qb * wb + pb * cb = pb * (qb * ((l - cb) / qb)) + pb * cb := by
            dsimp only [wb]; ring
        _ = pb * l := by
            rw [hmul, Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left pb hcbl)]
    have h4Bz : 4 * qb * B = qb * y := by
      calc 4 * qb * B = qb * (4 * B) := by ring
        _ = qb * y := by rw [h4B]
    have hrel : pa * l + pb * l = 4 * qb * l := by dsimp only [pa, pb, qb]; ring
    cases posB
    · have hy' : 4 * qb * B + qb = qb * wb := by
        have hwb1 : qb ≤ qb * wb := Nat.le_mul_of_pos_right qb (by omega)
        dsimp only [y] at h4Bz
        rw [h4Bz, if_neg Bool.false_ne_true, Nat.mul_sub_left_distrib, mul_one,
          Nat.sub_add_cancel hwb1]
      have hbr' : baseRhs + qb = 4 * qb * cfix + qa := by
        have hqble : qb ≤ 4 * qb * cfix + qa := by
          have ha : qb ≤ qb * (4 * cfix) := Nat.le_mul_of_pos_right qb (by omega)
          rw [show qb * (4 * cfix) = 4 * qb * cfix by ring] at ha; omega
        rw [hbaseRhs, if_neg Bool.false_ne_true]; exact Nat.sub_add_cancel hqble
      refine Nat.add_right_cancel (m := pa * ca + pb * cb + qb + qa) ?_
      calc (4 * qb * cfix + 4 * qb * B + qa * x) + (pa * ca + pb * cb + qb + qa)
          = (4 * qb * cfix + qa) + (4 * qb * B + qb + pb * cb) + (qa * x + pa * ca) := by ring
        _ = (baseRhs + qb) + (qb * wb + pb * cb) + (pa * l + qa) := by rw [← hbr', hy', h1]
        _ = (pa * l + pb * l) + (pa * ca + pb * cb + qb + qa) := by rw [hqbw, ← hpaz]; ring
        _ = 4 * qb * l + (pa * ca + pb * cb + qb + qa) := by rw [hrel]
    · have hy' : 4 * qb * B = qb * wb + qb := by
        dsimp only [y] at h4Bz; rw [h4Bz, if_pos rfl]; ring
      have hbr' : baseRhs = 4 * qb * cfix + qb + qa := by rwa [if_pos rfl] at hbaseRhs
      refine Nat.add_right_cancel (m := pa * ca + pb * cb + qb + qa) ?_
      calc (4 * qb * cfix + 4 * qb * B + qa * x) + (pa * ca + pb * cb + qb + qa)
          = (4 * qb * cfix + qb + qa) + (qb * wb + pb * cb) + (qa * x + pa * ca) + qb := by
            rw [hy']; ring
        _ = baseRhs + pb * l + (pa * l + qa) + qb := by rw [← hbr', hqbw, h1]
        _ = (pa * l + pb * l) + (pa * ca + pb * cb + qb + qa) := by rw [← hpaz]; ring
        _ = 4 * qb * l + (pa * ca + pb * cb + qb + qa) := by rw [hrel]
  have hcfix_B_lt : cfix + B < l := by
    by_contra hc
    have hle : 4 * qb * l ≤ 4 * qb * cfix + 4 * qb * B := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hpos : 1 ≤ qa * x := Nat.mul_pos (by omega) (by omega)
    omega
  set A : ℕ := l - cfix - B
  have h2qbA : 2 * qb * A = r * x := by
    have hsum : 4 * qb * cfix + 4 * qb * B + 2 * (2 * qb * A) = 4 * qb * l := by
      calc 4 * qb * cfix + 4 * qb * B + 2 * (2 * qb * A) = 4 * qb * (cfix + B + A) := by ring
        _ = 4 * qb * l := by rw [show cfix + B + A = l by omega]
    have hqax : qa * x = 2 * (r * x) := by dsimp only [qa]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega)
      (Nat.add_left_cancel (hsum.trans (hqax ▸ hid_n.symm)))
  have hy_b : 1 ≤ y ∧ y ≤ N := by
    dsimp only [y]; cases posB
    · rw [if_neg Bool.false_ne_true]; omega
    · rw [if_pos rfl]; omega
  refine not_blue_three hav (show cfix + A + B = l by omega)
    (Or.inr ⟨Nat.mul_pos (by omega) hcfix_pos, h4qb_n, hcfix_blue⟩)
    (Or.inr ⟨by omega, hwa_n, hcx⟩) (Or.inr ⟨hy_b.1, hy_b.2, hcy⟩)
    (by omega) (by omega) hc2 ?_
  have hcfp : (cfix : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqbp : (qb : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxp : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hBp : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2qb : (2 : ℚ) * (qb : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hqbp
  have h4qb : (4 : ℚ) * (qb : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hqbp
  have hAx : (A : ℚ) / (x : ℚ) = (r : ℚ) / ((2 : ℚ) * (qb : ℚ)) := by
    rw [div_eq_div_iff hxp h2qb]
    have hc' : (2 : ℚ) * (qb : ℚ) * (A : ℚ) = (r : ℚ) * (x : ℚ) := by exact_mod_cast h2qbA
    rw [← hc']; ring
  have hBy : (B : ℚ) / (y : ℚ) = (1 : ℚ) / 4 := by
    rw [← h4B, Nat.cast_mul, Nat.cast_ofNat,
      div_eq_div_iff (mul_ne_zero (by norm_num) hBp) (by norm_num)]; ring
  have hcf : (cfix : ℚ) / ↑(4 * qb * cfix) = (1 : ℚ) / ((4 : ℚ) * (qb : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      div_eq_div_iff (mul_ne_zero h4qb hcfp) h4qb]; ring
  rw [hcf, hAx, hBy, show ((2 : ℕ) : ℚ) = 2 by norm_num, div_add_div _ _ h4qb h2qb,
    div_add_div _ _ (mul_ne_zero h4qb h2qb) (by norm_num),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h4qb h2qb) (by norm_num)) (by norm_num)]
  have hqb_def : (qb : ℚ) = (2 : ℚ) * (r : ℚ) + 1 := by
    dsimp only [qb]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hqb_def]; ring

/-- Effective rational upper bounds achieving slope `2 + 1 / (12 * t + 2)` for `k = 2`: for every
`t : ℕ`, there exists `L ≥ 2` such that for all `l ≥ L`,
`2 * l + 1 ≤ offDiagRado 2 l ≤ ((4 * (6 * t + 1) + 1) * l) / (2 * (6 * t + 1))`
(in particular `offDiagRado 2 l ≤ (5 * l) / 2` at `t = 0`). -/
theorem effective_slope_two (t : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ l : ℕ, L ≤ l →
      2 * l + 1 ≤ offDiagRado 2 l ∧
        offDiagRado 2 l ≤ ((4 * (6 * t + 1) + 1) * l) / (2 * (6 * t + 1)) := by
  set r : ℕ := 6 * t + 1
  set pa : ℕ := 4 * r + 1
  set qa : ℕ := 2 * r
  set pb : ℕ := 4 * r + 3
  set qb : ℕ := 2 * r + 1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 32 * pa * pb * qb * r * (pb * r + 2) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 2 * r * (M + 4) + 100 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hpa1 : 5 ≤ pa := by dsimp only [pa]; omega
  have hpb1 : 7 ≤ pb := by dsimp only [pb]; omega
  have hqb1 : 3 ≤ qb := by dsimp only [qb]; omega
  have hpar_pos : 1 ≤ pa * r := Nat.mul_pos (by omega) hr1
  have hpbr_pos : 1 ≤ pb * r := Nat.mul_pos (by omega) hr1
  have hM_pbqbr : 32 * (pb * qb * r) ≤ M := by
    have h1 : 32 * (pb * qb * r) ≤ (32 * (pb * qb * r)) * (pa * (pb * r + 2)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    calc 32 * (pb * qb * r) ≤ (32 * (pb * qb * r)) * (pa * (pb * r + 2)) := h1
      _ = M := by rw [hM]; ring
  have hM_ge : 100 ≤ M := by
    have h1 : 21 ≤ pb * qb := Nat.mul_le_mul hpb1 hqb1
    have h2 : 21 ≤ pb * qb * r := le_trans h1 (Nat.le_mul_of_pos_right _ hr1)
    omega
  have hM_20 : 20 * pb * qb * (pb * r + 1) ≤ M := by
    have h1 : 20 * (pb * qb) ≤ (32 * (pb * qb)) * (pa * r) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right (32 * (pb * qb)) hpar_pos)
    calc 20 * pb * qb * (pb * r + 1)
        = (20 * (pb * qb)) * (pb * r + 1) := by ring
      _ ≤ ((32 * (pb * qb)) * (pa * r)) * (pb * r + 2) := Nat.mul_le_mul h1 (by omega)
      _ = M := by rw [hM]; ring
  have hM_cc : ∀ cc : ℕ, cc ≤ 5 * qb * pb * r + 5 * qb → 4 * cc * pb ≤ M ∧ cc + qb ≤ M := by
    intro cc hcc
    have h1 : 4 * cc * pb ≤ 20 * pb * qb * (pb * r + 1) := by
      calc 4 * cc * pb = 4 * pb * cc := by ring
        _ ≤ 4 * pb * (5 * qb * pb * r + 5 * qb) := Nat.mul_le_mul_left _ hcc
        _ = 20 * pb * qb * (pb * r + 1) := by ring
    have h4 : 4 * cc * pb ≤ M := h1.trans hM_20
    have h2 : 4 * cc ≤ 4 * cc * pb := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : qb ≤ pb * qb * r := by
      calc qb ≤ pb * qb := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ pb * qb * r := Nat.le_mul_of_pos_right _ hr1
    exact ⟨h4, by omega⟩
  have hL_ge : M + 100 ≤ L := by
    have h1 : M + 4 ≤ 2 * r * (M + 4) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨L, by omega, fun l hl => ?_⟩
  have hM_l : M + 100 ≤ l := hL_ge.trans hl
  have hlb := (lower_bound_le 2 l (by omega) (by omega)).1
  refine ⟨hlb, ?_⟩
  set N : ℕ := (pa * l) / qa
  have hN_ge : 2 * l + M + 2 ≤ N := by
    have hpa_l : pa * l = qa * (2 * l) + l := by dsimp only [pa, qa]; ring
    have hl_ge : qa * (M + 3) ≤ l := by
      have : qa * (M + 3) ≤ qa * (M + 4) := Nat.mul_le_mul_left qa (by omega)
      have : qa * (M + 4) + 100 = L := by rw [hL]
      omega
    have hmul : qa * (2 * l + M + 2) ≤ pa * l := by
      calc qa * (2 * l + M + 2) = qa * (2 * l) + qa * (M + 2) := by ring
        _ ≤ qa * (2 * l) + qa * (M + 3) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left qa (by omega)) _
        _ ≤ qa * (2 * l) + l := Nat.add_le_add_left hl_ge _
        _ = pa * l := hpa_l.symm
    exact (Nat.le_div_iff_mul_le (by dsimp only [qa]; omega)).mpr (by rwa [Nat.mul_comm])
  refine offDiagRado_le_of_forces (by omega) (forcesMono_of_no_avoiding fun c hav => ?_)
  have hc1 := nfbc_fast hav (k := 2) (by omega)
  have hc2 : c 2 = true := rl1_fast (l := l) (k := 2) hav hc1 (by omega)
  have hslope_bound : ∀ p q cc : ℕ, (p = pa ∧ q = qa ∨ p = pb ∧ q = qb) →
      1 ≤ cc → cc < l → p * ((l - cc) / q) + 1 ≤ N := by
    intro p q cc hpq hcc1 hccl
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : qa * ((l - cc) / qa) ≤ l - 1 :=
        (Nat.mul_div_le (l - cc) qa).trans (by omega)
      have h3 : pa * (qa * ((l - cc) / qa)) ≤ pa * (l - 1) := Nat.mul_le_mul_left pa h1
      have h4 : qa ≤ pa := by dsimp only [pa, qa]; omega
      have h5 : pa * (l - 1) + pa = pa * l := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      have hmul : (pa * ((l - cc) / qa) + 1) * qa ≤ pa * l := by
        calc (pa * ((l - cc) / qa) + 1) * qa = pa * (qa * ((l - cc) / qa)) + qa := by ring
          _ ≤ pa * (l - 1) + pa := Nat.add_le_add h3 h4
          _ = pa * l := h5
      exact (Nat.le_div_iff_mul_le (by dsimp only [qa]; omega)).mpr hmul
    · set u : ℕ := (l - cc) / qb
      have h1 : qb * u ≤ l := (Nat.mul_div_le _ _).trans (Nat.sub_le l cc)
      have h3 : pa * (qb * u) ≤ pa * l := Nat.mul_le_mul_left pa h1
      have hrel : qa * pb + 1 = pa * qb := by dsimp only [pa, qa, pb, qb]; ring
      have hmul : (pb * u + 1) * qa ≤ pa * l := by
        by_cases hbig : qa ≤ u
        · calc (pb * u + 1) * qa = (qa * pb) * u + qa := by ring
            _ ≤ (qa * pb) * u + u := Nat.add_le_add_left hbig _
            _ = (qa * pb + 1) * u := by ring
            _ = pa * (qb * u) := by rw [hrel]; ring
            _ ≤ pa * l := h3
        · have h6 : pb * qa + 1 ≤ M := by
            have ha : pb * r ≤ pb * qb * r := by
              calc pb * r ≤ (pb * r) * qb := Nat.le_mul_of_pos_right _ (by omega)
                _ = pb * qb * r := by ring
            have : pb * qa = 2 * (pb * r) := by dsimp only [qa]; ring
            omega
          have h7 : pb * u + 1 ≤ 2 * l + M + 2 := by
            have : pb * u ≤ pb * qa := Nat.mul_le_mul_left pb (by omega)
            omega
          exact (Nat.mul_le_mul_right qa (h7.trans hN_ge)).trans (Nat.div_mul_le_self (pa * l) qa)
      exact (Nat.le_div_iff_mul_le (by dsimp only [qa]; omega)).mpr hmul
  have hred_slope := slope_two_red_oracle t l N M hav hM hM_ge hM_l hN_ge hM_cc hslope_bound hc2
  obtain ⟨cfix, hcfix⟩ : ∃ cfix : ℕ, cfix = pa * (pb * r + 2) := ⟨_, rfl⟩
  have hcfix_pos : 1 ≤ cfix := hcfix ▸ Nat.mul_pos (by omega) (by omega)
  have h4qb_le : 4 * qb * cfix ≤ M := by
    have h3 : 4 * (pa * qb) ≤ (32 * (pa * qb)) * (pb * r) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right (32 * (pa * qb)) hpbr_pos)
    calc 4 * qb * cfix = (4 * (pa * qb)) * (pb * r + 2) := by rw [hcfix]; ring
      _ ≤ ((32 * (pa * qb)) * (pb * r)) * (pb * r + 2) := Nat.mul_le_mul_right _ h3
      _ = M := by rw [hM]; ring
  have hcfix_blue : c (4 * qb * cfix) = true := hcfix.symm ▸ slope_two_cfix_blue t l N M hav hM
    hM_l hN_ge (hcfix ▸ h4qb_le) (hcfix ▸ hcfix_pos) hslope_bound hc2
  set cb_init : ℕ := (l - 3) % qb + 3
  set cb0 : ℕ := if cb_init % 2 ≠ l % 2 then cb_init else cb_init + qb
  have hcb0_b : 3 ≤ cb0 ∧ cb0 ≤ 2 * qb + 2 := by
    have := Nat.mod_lt (l - 3) (show 1 ≤ qb by omega)
    dsimp only [cb0, cb_init]; split_ifs <;> omega
  have hcb0_par : cb0 % 2 ≠ l % 2 := by
    have hqbo : qb % 2 = 1 := by dsimp only [qb]; omega
    dsimp only [cb0]; split_ifs with h
    · exact h
    · omega
  have hdvd_cb0 : qb ∣ l - cb0 := by
    have hd0 : qb ∣ l - cb_init :=
      ⟨(l - 3) / qb, by have := Nat.div_add_mod (l - 3) qb; dsimp only [cb_init]; omega⟩
    dsimp only [cb0]; split_ifs
    · exact hd0
    · rcases hd0 with ⟨u, hu⟩
      have hqb_hi : qb ≤ 5 * qb * pb * r + 5 * qb := by omega
      have hu2 : 2 ≤ u := by
        have ha : 2 * qb + 3 < l := by have := (hM_cc qb hqb_hi).2; omega
        by_contra h
        have hb : qb * u ≤ qb * 1 := Nat.mul_le_mul_left qb (by omega)
        rw [mul_one] at hb
        have hci : cb_init ≤ qb + 2 := by
          have := Nat.mod_lt (l - 3) (show 0 < qb by omega); dsimp only [cb_init]; omega
        omega
      exact ⟨u - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hu]; omega⟩
  set wb0 : ℕ := pb * ((l - cb0) / qb)
  have hwb0_odd : wb0 % 2 = 1 := by
    rcases hdvd_cb0 with ⟨u, hu⟩
    have hu_eq : (l - cb0) / qb = u := by rw [hu, Nat.mul_div_cancel_left _ (by omega)]
    have hcb0_lt : cb0 < l := by have := (hM_cc qb (by omega)).2; omega
    have hu_odd : u % 2 = 1 := by
      have h1 : (l - cb0) % 2 = 1 := by omega
      by_cases hue : u % 2 = 0
      · set uh : ℕ := u / 2
        have huh : u = 2 * uh := by dsimp only [uh]; omega
        have h2 : qb * u = 2 * (qb * uh) := by rw [huh]; ring
        omega
      · omega
    dsimp only [wb0]
    rw [hu_eq]
    set uh : ℕ := u / 2
    have huh : u = 2 * uh + 1 := by dsimp only [uh]; omega
    have h2 : pb * u = 2 * (4 * r * uh + 2 * r + 3 * uh + 1) + 1 := by
      dsimp only [pb]; rw [huh]; ring
    omega
  obtain ⟨posB, hposB⟩ : ∃ posB : Bool, posB = ((wb0 + 1) % 4 == 0) := ⟨_, rfl⟩
  have hmod_pos : 1 ≤ pa * r := Nat.mul_pos (by omega) (by omega)
  set modM : ℕ := pa * r
  obtain ⟨baseRhs, hbaseRhs⟩ : ∃ baseRhs : ℕ,
      baseRhs = if posB then 4 * qb * cfix + qb + qa else 4 * qb * cfix + qa - qb := ⟨_, rfl⟩
  have hbase_ge : pb * (cb0 + 4 * qb * modM) + pa * 3 ≤ baseRhs := by
    have h1 : 4 * qb * cfix = 4 * qb * pb * (pa * r) + 8 * qb * pa := by
      rw [hcfix]; ring
    have h2 : pb * (cb0 + 4 * qb * modM) = 4 * qb * pb * (pa * r) + pb * cb0 := by
      dsimp only [modM]; ring
    have h3 : pb * cb0 + pa * 3 + qb ≤ 8 * qb * pa := by
      have ha : pb * cb0 ≤ pb * (2 * qb + 2) := Nat.mul_le_mul_left pb hcb0_b.2
      set rm : ℕ := r - 1
      have hrm : r = rm + 1 := by dsimp only [rm]; omega
      set slack : ℕ := 48 * rm * rm + 102 * rm + 46
      have hb : pb * (2 * qb + 2) + pa * 3 + qb + slack = 8 * qb * pa := by
        dsimp only [pa, pb, qb, slack]; rw [hrm]; ring
      omega
    have h4 : qb ≤ 8 * qb * pa := by
      calc qb ≤ qb * (8 * pa) := Nat.le_mul_of_pos_right qb (by omega)
        _ = 8 * qb * pa := by ring
    cases posB
    · rw [hbaseRhs, if_neg Bool.false_ne_true]; exact Nat.le_sub_of_add_le (by linarith)
    · rw [hbaseRhs, if_pos rfl]; linarith
  set rem0 : ℕ := (baseRhs - pb * cb0) % modM
  set want : ℕ := (modM + rem0 - (pa * l) % modM) % modM
  rcases exists_mod_mul_solution (M := modM) (s := 4 * qb * pb) (r := want)
    hmod_pos (coprime_slope_two t) with ⟨j, hj_lt, hj_mod⟩
  set cb : ℕ := cb0 + 4 * qb * j
  have hcb_bounds : 3 ≤ cb ∧ cb ≤ 5 * qb * pb * r + 5 * qb := by
    refine ⟨by dsimp only [cb]; omega, ?_⟩
    have hj_le : j ≤ pa * r - 1 := by dsimp only [modM] at hj_lt; omega
    have h1 : 4 * qb * j ≤ 4 * qb * (pa * r) := Nat.mul_le_mul_left _ (by omega)
    have hpa_pb : pa ≤ pb := by dsimp only [pa, pb]; omega
    have h2 : pa * r ≤ pb * r := Nat.mul_le_mul_right r hpa_pb
    have h3 : 4 * qb * (pa * r) ≤ 4 * qb * (pb * r) := Nat.mul_le_mul_left _ h2
    have h4 : cb0 ≤ 5 * qb := by omega
    have h5 : 4 * qb * (pb * r) ≤ 5 * qb * pb * r := by
      calc 4 * qb * (pb * r) = 4 * (qb * pb * r) := by ring
        _ ≤ 5 * (qb * pb * r) := by omega
        _ = 5 * qb * pb * r := by ring
    dsimp only [cb]; linarith
  have hdvd_cb : qb ∣ l - cb := by
    rcases hdvd_cb0 with ⟨u, hu⟩
    have hqb4j : qb * (4 * j) = 4 * qb * j := by ring
    have hug : 4 * j + 1 ≤ u := by
      have ha : cb < l := by have := (hM_cc cb hcb_bounds.2).2; omega
      by_contra hc
      have hqu : qb * u ≤ qb * (4 * j) := Nat.mul_le_mul_left qb (by omega)
      rw [hqb4j] at hqu
      dsimp only [cb] at ha; omega
    exact ⟨u - 4 * j, by rw [Nat.mul_sub_left_distrib, hqb4j]; dsimp only [cb]; omega⟩
  have hpb_cb_le : pb * cb ≤ pb * (cb0 + 4 * qb * modM) := by
    have h1 : 4 * qb * j ≤ 4 * qb * modM := Nat.mul_le_mul_left _ (Nat.le_of_lt hj_lt)
    exact Nat.mul_le_mul_left pb (by dsimp only [cb]; omega)
  have hpb_cb_rhs : pb * cb ≤ baseRhs := hpb_cb_le.trans (le_trans (Nat.le_add_right _ _) hbase_ge)
  obtain ⟨num, hnum⟩ : ∃ num : ℕ, num = baseRhs - pb * cb := ⟨_, rfl⟩
  have hnum_ge : pa * 3 ≤ num := by omega
  have hnum_mod : num % modM = (pa * l) % modM := by
    have h1 : num + 4 * qb * pb * j = baseRhs - pb * cb0 := by
      have hmul : pb * cb = pb * cb0 + 4 * qb * pb * j := by dsimp only [cb]; ring
      have hle' : pb * cb0 + 4 * qb * pb * j ≤ baseRhs := hmul ▸ hpb_cb_rhs
      rw [hnum, hmul]; omega
    have h2 := congrArg (fun z => z % modM) h1
    rw [Nat.add_mod, hj_mod, Nat.mod_mod, Nat.add_mod_mod] at h2
    exact mod_eq_of_add_mod hmod_pos h2 (Nat.mod_lt _ hmod_pos) (Nat.mod_lt _ hmod_pos)
  have hdvd_pa : pa ∣ num := by
    have h1 : num % pa = 0 := by
      have hd : pa ∣ modM := ⟨r, rfl⟩
      have hm1 : num % pa = (num % modM) % pa := (Nat.mod_mod_of_dvd num hd).symm
      have hm2 : (pa * l) % pa = ((pa * l) % modM) % pa := (Nat.mod_mod_of_dvd (pa * l) hd).symm
      rw [hm1, hnum_mod, ← hm2, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero h1
  obtain ⟨ca, hpa_ca⟩ : ∃ ca : ℕ, pa * ca = num := ⟨num / pa, Nat.mul_div_cancel' hdvd_pa⟩
  have hca_ge : 3 ≤ ca :=
    Nat.le_of_mul_le_mul_left (show pa * 3 ≤ pa * ca by rw [hpa_ca]; exact hnum_ge) (by omega)
  have hca_hi : ca ≤ 5 * qb * pb * r + 5 * qb := by
    have h1 : num ≤ 4 * qb * cfix + qb + qa := by
      rw [hnum]; refine (Nat.sub_le _ _).trans ?_
      cases posB
      · rw [hbaseRhs, if_neg Bool.false_ne_true]; exact (Nat.sub_le _ _).trans (by linarith)
      · rw [hbaseRhs, if_pos rfl]
    have h2 : 4 * qb * cfix + qb + qa ≤ pa * (4 * qb * (pb * r + 2) + 1) := by
      have ha : qb + qa ≤ pa := by dsimp only [pa, qa, qb]; omega
      calc 4 * qb * cfix + qb + qa = pa * (4 * qb * (pb * r + 2)) + (qb + qa) := by
            rw [hcfix]; ring
        _ ≤ pa * (4 * qb * (pb * r + 2)) + pa := Nat.add_le_add_left ha _
        _ = pa * (4 * qb * (pb * r + 2) + 1) := by ring
    have h3 : ca ≤ 4 * qb * (pb * r + 2) + 1 :=
      Nat.le_of_mul_le_mul_left (by linarith) (show 0 < pa by omega)
    have h4 : 4 * qb * (pb * r + 2) + 1 = 4 * qb * pb * r + 5 * qb + (3 * qb + 1) := by ring
    have h5 : 3 * qb + 1 ≤ qb * pb * r := by
      have ha : 7 * qb ≤ qb * pb * r := by
        calc 7 * qb = qb * 7 := by ring
          _ ≤ qb * pb := Nat.mul_le_mul_left qb hpb1
          _ ≤ (qb * pb) * r := Nat.le_mul_of_pos_right _ hr1
          _ = qb * pb * r := by ring
      omega
    have h6 : 4 * qb * pb * r + qb * pb * r = 5 * qb * pb * r := by ring
    linarith
  have hdvd_ca : qa ∣ l - ca := by
    have hca_lt : ca < l := by
      have ha := (hM_cc ca hca_hi).2
      omega
    have hr_dvd : r ∣ l - ca := by
      have hd : r ∣ modM := ⟨pa, Nat.mul_comm pa r⟩
      have h1 : (pa * ca) % r = (pa * l) % r := by
        rw [hpa_ca, ← Nat.mod_mod_of_dvd num hd, hnum_mod, Nat.mod_mod_of_dvd (pa * l) hd]
      have h2 : pa * (l - ca) = pa * l - pa * ca := Nat.mul_sub_left_distrib pa l ca
      have h3 : r ∣ pa * (l - ca) := by
        rw [h2]
        have ha := Nat.div_add_mod (pa * ca) r
        have hb := Nat.div_add_mod (pa * l) r
        have hc : pa * ca ≤ pa * l := Nat.mul_le_mul_left pa (by omega)
        have hd' : pa * ca / r ≤ pa * l / r := Nat.div_le_div_right hc
        refine ⟨pa * l / r - pa * ca / r, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hcop_par : Nat.Coprime pa r := by
        refine Nat.coprime_of_dvd' fun p hp hdp hdr => ?_
        have hsub : pa - 4 * r = 1 := by dsimp only [pa]; omega
        have hd1 : p ∣ 1 := hsub ▸ Nat.dvd_sub hdp (dvd_mul_of_dvd_right hdr 4)
        exact absurd (Nat.le_of_dvd (by omega) hd1) (by have := hp.two_le; omega)
      exact hcop_par.symm.dvd_of_dvd_mul_left h3
    have hqble_rhs : qb ≤ 4 * qb * cfix + qa := by
      have ha : qb ≤ qb * (4 * cfix) := Nat.le_mul_of_pos_right qb (by omega)
      have hb : qb * (4 * cfix) = 4 * qb * cfix := by ring
      omega
    have h2_dvd : 2 ∣ l - ca := by
      have hbase_odd : baseRhs % 2 = 1 := by
        have hqbo : qb % 2 = 1 := by dsimp only [qb]; omega
        have hqae : qa % 2 = 0 := by dsimp only [qa]; omega
        have h1 : 4 * qb * cfix = 2 * (2 * qb * cfix) := by ring
        cases posB
        · rw [hbaseRhs, if_neg Bool.false_ne_true]; omega
        · rw [hbaseRhs, if_pos rfl]; omega
      have hcb_par : (pb * cb) % 2 = 1 - l % 2 := by
        have h4j : 4 * qb * j = 2 * (2 * qb * j) := by ring
        have hcb_m : cb % 2 = 1 - l % 2 := by dsimp only [cb]; omega
        set cbh : ℕ := cb / 2
        set cbm : ℕ := cb % 2
        have h1 : cb = 2 * cbh + cbm := by dsimp only [cbh, cbm]; omega
        have h2 : pb * cb = 2 * (4 * r * cbh + 2 * r * cbm + 3 * cbh + cbm) + cbm := by
          dsimp only [pb]; rw [h1]; ring
        dsimp only [cbm] at h2; omega
      have hnum_par : num % 2 = l % 2 := by omega
      have hca_par : ca % 2 = l % 2 := by
        set cah : ℕ := ca / 2
        set cam : ℕ := ca % 2
        have h1 : ca = 2 * cah + cam := by dsimp only [cah, cam]; omega
        have h2 : pa * ca = 2 * (4 * r * cah + 2 * r * cam + cah) + cam := by
          dsimp only [pa]; rw [h1]; ring
        dsimp only [cam] at h2; omega
      omega
    have hcop2r : Nat.Coprime 2 r :=
      Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by dsimp only [r]; omega))
    simpa [qa] using hcop2r.mul_dvd_of_dvd_of_dvd h2_dvd hr_dvd
  set wb : ℕ := pb * ((l - cb) / qb)
  set wa : ℕ := pa * ((l - ca) / qa)
  have hwb_red : c wb = false := hred_slope pb qb cb (Or.inr ⟨rfl, rfl⟩)
    hcb_bounds.1 hcb_bounds.2 hdvd_cb
  have hwa_red : c wa = false := hred_slope pa qa ca (Or.inl ⟨rfl, rfl⟩)
    hca_ge hca_hi hdvd_ca
  have hwb_step : wb0 = wb + 4 * pb * j := by
    rcases hdvd_cb with ⟨u, hu⟩
    have h1 : l - cb0 = qb * (u + 4 * j) := by
      have hcbl : cb < l := by have := (hM_cc cb hcb_bounds.2).2; omega
      rw [Nat.mul_add, show qb * (4 * j) = 4 * qb * j by ring]; dsimp only [cb] at hu hcbl; omega
    dsimp only [wb0, wb]
    rw [h1, hu, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    ring
  set y : ℕ := if posB then wb + 1 else wb - 1
  have hy4 : y % 4 = 0 := by
    dsimp only [y]
    have h4pbj : 4 * pb * j = 4 * (pb * j) := by ring
    by_cases h : (wb0 + 1) % 4 = 0
    · have ht : posB = true := hposB.trans (beq_iff_eq.mpr h)
      rw [ht]; simp only [↓reduceIte]; omega
    · have hf : posB = false := hposB.trans (beq_false_of_ne h)
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hwb_pos : 4 ≤ wb := by
        have ha := (hM_cc cb hcb_bounds.2).2
        have h2 : 1 ≤ (l - cb) / qb := Nat.div_pos (by omega) (by omega)
        exact le_trans (show 4 ≤ pb by omega) (Nat.le_mul_of_pos_right pb h2)
      omega
  have hcb_M : cb + qb ≤ M := (hM_cc cb hcb_bounds.2).2
  have hca_M : ca + qb ≤ M := (hM_cc ca hca_hi).2
  have hqa_qb : qa ≤ qb := by dsimp only [qa, qb]; omega
  have hwb_n : wb + 1 ≤ N :=
    hslope_bound pb qb cb (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)
  have hwa_n : wa + 1 ≤ N :=
    hslope_bound pa qa ca (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
  have hwb_ge2 : 2 ≤ wb := by
    have h2 : 1 ≤ (l - cb) / qb := Nat.div_pos (by omega) (by omega)
    exact le_trans (by omega : 2 ≤ pb) (Nat.le_mul_of_pos_right pb h2)
  have hwa_ge2 : 2 ≤ wa := by
    have h2 : 1 ≤ (l - ca) / qa := Nat.div_pos (by omega) (by omega)
    exact le_trans (by omega : 2 ≤ pa) (Nat.le_mul_of_pos_right pa h2)
  exact slope_two_end hav hr1 hcfix_pos (show 4 * qb * cfix ≤ N by omega) hc1 hc2 hcfix_blue
    (by omega) (by omega) hdvd_ca hdvd_cb hwa_ge2 hwb_ge2 hwa_n hwb_n hwa_red hwb_red hy4
    (by rw [hpa_ca, hnum, Nat.sub_add_cancel hpb_cb_rhs]) hbaseRhs

private theorem coprime_slope_three (t : ℕ) :
    let r := 12 * t + 7
    let pa2 := 18 * t + 11
    let pb := 3 * r + 4
    let qb := r + 1
    Nat.Coprime (18 * qb * pb) (pa2 * r) := by
  intro r pa2 pb qb
  have h2_pa2 : Nat.Coprime 2 pa2 :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by dsimp only [pa2]; omega))
  have h2_r : Nat.Coprime 2 r :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by dsimp only [r]; omega))
  have h3_pa2 : Nat.Coprime 3 pa2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by dsimp only [pa2]; omega)
  have h3_r : Nat.Coprime 3 r :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by dsimp only [r]; omega)
  have h18_pa2 : Nat.Coprime 18 pa2 := by
    have he : (18 : ℕ) = 2 * (3 * 3) := rfl
    rw [he]
    exact h2_pa2.mul_left (h3_pa2.mul_left h3_pa2)
  have h18_r : Nat.Coprime 18 r := by
    have he : (18 : ℕ) = 2 * (3 * 3) := rfl
    rw [he]
    exact h2_r.mul_left (h3_r.mul_left h3_r)
  have hqb_pa2 : Nat.Coprime qb pa2 := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hsub : 3 * qb - 2 * pa2 = 2 := by dsimp only [qb, r, pa2]; omega
    have hd3 : p ∣ 2 :=
      hsub ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hd1 3) (dvd_mul_of_dvd_right hd2 2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd3 with h1 | h2
    · exact absurd h1 hp.ne_one
    · subst h2
      have : pa2 % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
      dsimp only [pa2] at this; omega
  have hqb_r : Nat.Coprime qb r := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hsub : qb - r = 1 := by dsimp only [qb]; omega
    have hd3 : p ∣ 1 := hsub ▸ Nat.dvd_sub hd1 hd2
    exact absurd (Nat.le_of_dvd (by omega) hd3) (by have := hp.two_le; omega)
  have hpb_pa2 : Nat.Coprime pb pa2 := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hsub : pb - 2 * pa2 = 3 := by dsimp only [pb, r, pa2]; omega
    have hd3 : p ∣ 3 := hsub ▸ Nat.dvd_sub hd1 (dvd_mul_of_dvd_right hd2 2)
    rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h1 | h3
    · exact absurd h1 hp.ne_one
    · subst h3
      have : pa2 % 3 = 0 := Nat.mod_eq_zero_of_dvd hd2
      dsimp only [pa2] at this; omega
  have hpb_r : Nat.Coprime pb r := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 => ?_
    have hsub : pb - 3 * r = 4 := by dsimp only [pb]; omega
    have hd3 : p ∣ 4 := hsub ▸ Nat.dvd_sub hd1 (dvd_mul_of_dvd_right hd2 3)
    have hle := Nat.le_of_dvd (by omega) hd3
    have hp2 := hp.two_le
    have hp_eq : p = 2 := by
      by_cases h2 : p = 2
      · exact h2
      · by_cases h3 : p = 3
        · subst h3; omega
        · have h4 : p = 4 := by omega
          subst h4
          exact absurd (hp.dvd_mul.mp (show 4 ∣ 2 * 2 from dvd_refl 4)) (by omega)
    subst hp_eq
    have : r % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
    dsimp only [r] at this; omega
  exact ((h18_pa2.mul_left hqb_pa2).mul_left hpb_pa2).mul_right
    ((h18_r.mul_left hqb_r).mul_left hpb_r)

private theorem coprime_pb_18 (t : ℕ) : Nat.Coprime (3 * (12 * t + 7) + 4) 18 := by
  set pb : ℕ := 3 * (12 * t + 7) + 4
  have h2 : Nat.Coprime pb 2 :=
    Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by dsimp only [pb]; omega))
  have h3 : Nat.Coprime pb 3 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (by dsimp only [pb]; omega))
  have he : (18 : ℕ) = 2 * (3 * 3) := rfl
  rw [he]
  exact h2.mul_right (h3.mul_right h3)

private theorem slope_three_red_setup (t l cfix M : ℕ) {c : ℕ → Bool}
    (hav : IsAvoiding 3 l (((3 * (12 * t + 7) + 1) * l) / (12 * t + 7)) c)
    (hle : l % 2 = 0) (hcfix_pb : 4 * (3 * (12 * t + 7) + 4) ≤ cfix)
    (hM_9qb : 9 * (12 * t + 7 + 1) * cfix ≤ M) (hM_l : M + 300 ≤ l)
    (hN_ge : 3 * l + M + 6 ≤ ((3 * (12 * t + 7) + 1) * l) / (12 * t + 7))
    (hc1 : c 1 = false) :
    c 3 = true ∧ (∀ m : ℕ, 1 ≤ m → 6 * m ≤ M → c (3 * m) = true) ∧
      (∀ p q cc : ℕ,
        (p = 3 * (12 * t + 7) + 1 ∧ q = 12 * t + 7 ∨
          p = 3 * (12 * t + 7) + 4 ∧ q = 12 * t + 7 + 1) →
        2 ≤ cc → cc < l →
          p * ((l - cc) / q) + 4 ≤ ((3 * (12 * t + 7) + 1) * l) / (12 * t + 7)) ∧
      (∀ p q cc : ℕ,
        (p = 3 * (12 * t + 7) + 1 ∧ q = 12 * t + 7 ∨
          p = 3 * (12 * t + 7) + 4 ∧ q = 12 * t + 7 + 1) →
        2 ≤ cc → 6 * p * cc ≤ M → q ∣ l - cc → c (p * ((l - cc) / q)) = false) := by
  set r : ℕ := 12 * t + 7
  set pa : ℕ := 3 * r + 1
  set pb : ℕ := 3 * r + 4
  set qb : ℕ := r + 1
  set N : ℕ := (pa * l) / r
  have hr7 : 7 ≤ r := by dsimp only [r]; omega
  have hpb25 : 25 ≤ pb := by dsimp only [pb]; omega
  have hqb8 : 8 ≤ qb := by dsimp only [qb]; omega
  have hc3 : c 3 = true := by
    simpa using rl1_fast (l := l) (k := 3) hav hc1 (by omega)
  have hblue3m : ∀ m : ℕ, 1 ≤ m → 6 * m ≤ M → c (3 * m) = true := by
    intro m hm1 hmb
    cases hcm : c (3 * m)
    · exfalso
      exact asc1_fast hav 2 (2 * m) hc3 hcm (by omega)
    · rfl
  have hslope_n : ∀ p q cc : ℕ, (p = pa ∧ q = r ∨ p = pb ∧ q = qb) →
      2 ≤ cc → cc < l → p * ((l - cc) / q) + 4 ≤ N := by
    intro p q cc hpq hcc2 hccl
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1' : r * ((l - cc) / r) ≤ l - 2 := (Nat.mul_div_le _ _).trans (by omega)
      have h2' : pa * (r * ((l - cc) / r)) ≤ pa * (l - 2) := Nat.mul_le_mul_left pa h1'
      have h4r : 4 * r ≤ 2 * pa := by dsimp only [pa]; omega
      have hsub : pa * (l - 2) + 2 * pa = pa * l := by
        calc pa * (l - 2) + 2 * pa = pa * (l - 2 + 2) := by ring
          _ = pa * l := by rw [Nat.sub_add_cancel (by omega)]
      have hmul : (pa * ((l - cc) / r) + 4) * r ≤ pa * l := by
        calc (pa * ((l - cc) / r) + 4) * r = pa * (r * ((l - cc) / r)) + 4 * r := by ring
          _ ≤ pa * (l - 2) + 2 * pa := Nat.add_le_add h2' h4r
          _ = pa * l := hsub
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    · set u : ℕ := (l - cc) / qb
      have h1 : qb * u ≤ l := (Nat.mul_div_le _ _).trans (Nat.sub_le l cc)
      have hrel : r * pb + 1 = pa * qb := by dsimp only [pa, pb, qb]; ring
      have h2 : pa * (qb * u) ≤ pa * l := Nat.mul_le_mul_left pa h1
      by_cases hbig : 4 * r ≤ u
      · have hmul : (pb * u + 4) * r ≤ pa * l := by
          calc (pb * u + 4) * r = (r * pb) * u + 4 * r := by ring
            _ ≤ (r * pb) * u + u := Nat.add_le_add_left hbig _
            _ = (r * pb + 1) * u := by ring
            _ = pa * (qb * u) := by rw [hrel]; ring
            _ ≤ pa * l := h2
        exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
      · have h3 : pb * (4 * r) + 4 ≤ M := by
          have ha : pb * (4 * r) ≤ qb * (4 * pb) := by
            calc pb * (4 * r) = r * (4 * pb) := by ring
              _ ≤ qb * (4 * pb) := Nat.mul_le_mul_right _ (by dsimp only [qb]; omega)
          have hb : qb * (4 * pb) ≤ qb * cfix := Nat.mul_le_mul_left qb hcfix_pb
          have hc : qb * cfix + 4 ≤ 9 * qb * cfix := by
            have hqbc : 1 ≤ qb * cfix := Nat.mul_pos (by omega) (by omega)
            have h9 : 9 * qb * cfix = 9 * (qb * cfix) := by ring
            omega
          linarith
        have h4 : pb * u ≤ pb * (4 * r) := Nat.mul_le_mul_left pb (by omega)
        linarith
  have hred_slope : ∀ p q cc : ℕ, (p = pa ∧ q = r ∨ p = pb ∧ q = qb) →
      2 ≤ cc → 6 * p * cc ≤ M → q ∣ l - cc → c (p * ((l - cc) / q)) = false := by
    intro p q cc hpq hcc2 h6m hdvd
    have hq1 : 1 ≤ q := by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hp_eq : p = 3 * q + 1 := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · dsimp only [pb, qb]; ring
    have hccl : cc < l := by
      have hp1 : 1 ≤ 6 * p := by omega
      have ha : cc ≤ 6 * p * cc := Nat.le_mul_of_pos_left cc hp1
      omega
    have hwn : p * ((l - cc) / q) ≤ N :=
      le_trans (by omega) (hslope_n p q cc hpq (by omega) hccl)
    have hpcc_pos : 1 ≤ p * cc := Nat.mul_pos (by omega) (by omega)
    have h6pcc : 6 * (p * cc) = 6 * p * cc := by ring
    have h3pcc : 3 * (p * cc) ≤ 6 * p * cc := by omega
    have hcb : c (3 * (p * cc)) = true := hblue3m (p * cc) hpcc_pos (by omega)
    set u : ℕ := (l - cc) / q
    have hqu : l - cc = q * u := (Nat.mul_div_cancel' hdvd).symm
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with hz | hpos
      · rw [hz, mul_zero] at hqu; omega
      · exact hpos
    refine force_red_of_blue_two hav (c1 := cc) (c2 := l - cc) (by omega) (by omega) (by omega)
      ⟨by omega, by omega, hcb⟩ (Nat.mul_pos (by omega) hu1) hwn ⟨by omega, by omega, hc3⟩ ?_
    have hccp : (cc : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hup : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hqu]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    rw [hp_eq]
    push_cast
    ring
  exact ⟨hc3, hblue3m, hslope_n, hred_slope⟩

private theorem slope_three_red_two_end {r l cfix N ca cb : ℕ} {c : ℕ → Bool}
    (hav : IsAvoiding 3 l N c) (hr7 : 7 ≤ r) (hcfix_pos : 1 ≤ cfix)
    (hcfix_n : 9 * (r + 1) * cfix ≤ N) (hc1 : c 1 = false) (hc2 : c 2 = false)
    (hc3 : c 3 = true) (hcfix_b : c (9 * (r + 1) * cfix) = true)
    (hcal : ca ≤ l) (hcbl : cb ≤ l) (hdvd_ca : r ∣ l - ca) (hdvd_cb : r + 1 ∣ l - cb)
    (hwa_ge4 : 4 ≤ (3 * r + 1) * ((l - ca) / r))
    (hwb_ge4 : 4 ≤ (3 * r + 4) * ((l - cb) / (r + 1)))
    (hwa_n : (3 * r + 1) * ((l - ca) / r) + 4 ≤ N)
    (hwb_n : (3 * r + 4) * ((l - cb) / (r + 1)) + 4 ≤ N)
    (hwa_red : c ((3 * r + 1) * ((l - ca) / r)) = false)
    (hwb_red : c ((3 * r + 4) * ((l - cb) / (r + 1))) = false)
    (hy9 : ((3 * r + 4) * ((l - cb) / (r + 1)) + 3) % 9 = 0)
    (hsum_c : (3 * r + 1) * ca + 2 * ((3 * r + 4) * cb) =
      9 * (r + 1) * cfix + 6 * (r + 1) + 2 * r) : False := by
  set pa : ℕ := 3 * r + 1
  set pb : ℕ := 3 * r + 4
  set qb : ℕ := r + 1
  set wa : ℕ := pa * ((l - ca) / r)
  set wb : ℕ := pb * ((l - cb) / qb)
  set y : ℕ := wb + 3
  set x : ℕ := wa + 2
  have hcy : c y = true := by
    have hp := shift_blue_pair_two hav (k := 3) (c1 := 1) (c2 := 1) (a1 := 1) (a2 := 2)
      (m := wb) rfl (by omega) (Or.inr ⟨by omega, by omega, hc1⟩)
      (Or.inr ⟨by omega, by omega, hc2⟩) ⟨by omega, by omega, hwb_red⟩ (by omega) (by omega)
    simpa [y] using hp.2
  have hcx : c x = true := by
    have hp := sbp1_fast hav (k := 3) hc1 hwa_red (by omega)
    simpa [x] using hp.2
  obtain ⟨B, h9B⟩ : ∃ B : ℕ, 9 * B = 2 * y := ⟨2 * (y / 9), by omega⟩
  have hB1 : 1 ≤ B := by omega
  have hid_n : 9 * qb * cfix + 9 * qb * B + r * x = 9 * qb * l := by
    have h1 : r * x + pa * ca = pa * l + 2 * r := by
      have hm : r * ((l - ca) / r) = l - ca := Nat.mul_div_cancel' hdvd_ca
      have hsub : pa * (l - ca) + pa * ca = pa * l := by
        rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left pa hcal)]
      calc r * x + pa * ca = pa * (r * ((l - ca) / r)) + pa * ca + 2 * r := by
            dsimp only [x, wa]; ring
        _ = pa * l + 2 * r := by rw [hm, hsub]
    have h2 : qb * y + pb * cb = pb * l + 3 * qb := by
      have hm : qb * ((l - cb) / qb) = l - cb := Nat.mul_div_cancel' hdvd_cb
      have hsub : pb * (l - cb) + pb * cb = pb * l := by
        rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left pb hcbl)]
      calc qb * y + pb * cb = pb * (qb * ((l - cb) / qb)) + pb * cb + 3 * qb := by
            dsimp only [y, wb]; ring
        _ = pb * l + 3 * qb := by rw [hm, hsub]
    have h9By : 9 * qb * B = 2 * (qb * y) := by
      calc 9 * qb * B = qb * (9 * B) := by ring
        _ = 2 * (qb * y) := by rw [h9B]; ring
    have hrel : pa * l + 2 * (pb * l) = 9 * qb * l := by dsimp only [pa, pb, qb]; ring
    refine Nat.add_right_cancel (m := pa * ca + 2 * (pb * cb) + 6 * qb + 2 * r) ?_
    calc (9 * qb * cfix + 9 * qb * B + r * x) + (pa * ca + 2 * (pb * cb) + 6 * qb + 2 * r)
        = (9 * qb * cfix + 6 * qb + 2 * r) + 2 * (qb * y + pb * cb) + (r * x + pa * ca) := by
          rw [h9By]; ring
      _ = (pa * ca + 2 * (pb * cb)) + 2 * (pb * l + 3 * qb) + (pa * l + 2 * r) := by
          rw [← hsum_c, h2, h1]
      _ = (pa * l + 2 * (pb * l)) + (pa * ca + 2 * (pb * cb) + 6 * qb + 2 * r) := by ring
      _ = 9 * qb * l + (pa * ca + 2 * (pb * cb) + 6 * qb + 2 * r) := by rw [hrel]
  have hcfix_B_lt : cfix + B < l := by
    by_contra hc
    have hle : 9 * qb * l ≤ 9 * qb * cfix + 9 * qb * B := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hpos : 1 ≤ r * x := Nat.mul_pos (by omega) (by omega)
    omega
  set A : ℕ := l - cfix - B
  have h9qbA : 9 * qb * A = r * x := by
    have hsum : 9 * qb * cfix + 9 * qb * B + 9 * qb * A = 9 * qb * l := by
      calc 9 * qb * cfix + 9 * qb * B + 9 * qb * A = 9 * qb * (cfix + B + A) := by ring
        _ = 9 * qb * l := by rw [show cfix + B + A = l by omega]
    exact Nat.add_left_cancel (hsum.trans hid_n.symm)
  refine not_blue_three hav (show cfix + A + B = l by omega)
    (Or.inr ⟨Nat.mul_pos (by omega) hcfix_pos, hcfix_n, hcfix_b⟩)
    (Or.inr ⟨by omega, by omega, hcx⟩) (Or.inr ⟨by omega, by omega, hcy⟩)
    (by omega) (by omega) hc3 ?_
  have hcfp : (cfix : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqbp : (qb : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxp : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hyp : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h9qb : (9 : ℚ) * (qb : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hqbp
  have hAx : (A : ℚ) / (x : ℚ) = (r : ℚ) / ((9 : ℚ) * (qb : ℚ)) := by
    rw [div_eq_div_iff hxp h9qb]
    have hc' : (9 : ℚ) * (qb : ℚ) * (A : ℚ) = (r : ℚ) * (x : ℚ) := by exact_mod_cast h9qbA
    rw [← hc']; ring
  have hBy : (B : ℚ) / (y : ℚ) = (2 : ℚ) / 9 := by
    rw [div_eq_div_iff hyp (by norm_num)]
    have hc' : (9 : ℚ) * (B : ℚ) = (2 : ℚ) * (y : ℚ) := by exact_mod_cast h9B
    rw [← hc']; ring
  have hcf : (cfix : ℚ) / ↑(9 * qb * cfix) = (1 : ℚ) / ((9 : ℚ) * (qb : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      div_eq_div_iff (mul_ne_zero h9qb hcfp) h9qb]; ring
  rw [hcf, hAx, hBy, show ((3 : ℕ) : ℚ) = 3 by norm_num, div_add_div _ _ h9qb h9qb,
    div_add_div _ _ (mul_ne_zero h9qb h9qb) (by norm_num),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h9qb h9qb) (by norm_num)) (by norm_num)]
  have hqb_d : (qb : ℚ) = (r : ℚ) + 1 := by dsimp only [qb]; rw [Nat.cast_add, Nat.cast_one]
  rw [hqb_d]; ring

private theorem slope_three_red_two (t l cfix M : ℕ) {c : ℕ → Bool}
    (hav : IsAvoiding 3 l (((3 * (12 * t + 7) + 1) * l) / (12 * t + 7)) c)
    (hle : l % 2 = 0)
    (hcfix : cfix = 4 * (3 * (12 * t + 7) + 4) * ((18 * t + 11) * (12 * t + 7) + 2))
    (hM : M = 60 * (12 * t + 7 + 1) * cfix) (hcfix_pb : 4 * (3 * (12 * t + 7) + 4) ≤ cfix)
    (hcfix_ge : 100 ≤ cfix) (hM_9qb : 9 * (12 * t + 7 + 1) * cfix ≤ M)
    (hM_l : M + 300 ≤ l)
    (hN_ge : 3 * l + M + 6 ≤ ((3 * (12 * t + 7) + 1) * l) / (12 * t + 7))
    (hc1 : c 1 = false) (hc2 : c 2 = false) : False := by
  rcases slope_three_red_setup t l cfix M hav hle hcfix_pb hM_9qb hM_l hN_ge hc1 with
    ⟨hc3, hblue3m, hslope_n, hred_slope⟩
  set r : ℕ := 12 * t + 7
  set pa : ℕ := 3 * r + 1
  set pa2 : ℕ := 18 * t + 11
  set pb : ℕ := 3 * r + 4
  set qb : ℕ := r + 1
  set qb2 : ℕ := 6 * t + 4
  set N : ℕ := (pa * l) / r
  have hpa_eq : pa = 2 * pa2 := by dsimp only [pa, r, pa2]; omega
  have hqb_eq : qb = 2 * qb2 := by dsimp only [qb, r, qb2]; omega
  have hr7 : 7 ≤ r := by dsimp only [r]; omega
  have hpa2_11 : 11 ≤ pa2 := by dsimp only [pa2]; omega
  have hpb25 : 25 ≤ pb := by dsimp only [pb]; omega
  have hqb8 : 8 ≤ qb := by dsimp only [qb]; omega
  have hM_qb : 6000 * qb ≤ M := by
    calc 6000 * qb = 60 * qb * 100 := by rw [Nat.mul_right_comm]
      _ ≤ 60 * qb * cfix := Nat.mul_le_mul_left _ hcfix_ge
      _ = M := hM.symm
  set c_init : ℕ := (l - 2) % qb + 2
  have hdvd_init : qb ∣ l - c_init :=
    ⟨(l - 2) / qb, by have := Nat.div_add_mod (l - 2) qb; dsimp only [c_init]; omega⟩
  set w_init : ℕ := pb * ((l - c_init) / qb)
  rcases exists_mod_mul_solution (M := 18) (s := pb)
    (r := (18 + w_init % 18 - 15) % 18) (by omega) (coprime_pb_18 t) with ⟨s0, hs0_lt, hs0_m⟩
  have hc_init_hi : c_init ≤ qb + 1 := by
    have := Nat.mod_lt (l - 2) (show 0 < qb by omega); omega
  set cb0 : ℕ := c_init + s0 * qb
  have hcb0_hi : cb0 ≤ 19 * qb + 1 := by
    have : s0 * qb ≤ 17 * qb := Nat.mul_le_mul_right qb (by omega)
    omega
  have hdvd_cb0 : qb ∣ l - cb0 := by
    rcases hdvd_init with ⟨u, hu⟩
    have hqbs0 : qb * s0 = s0 * qb := Nat.mul_comm qb s0
    have hug : s0 + 1 ≤ u := by
      by_contra h
      have := Nat.mul_le_mul_left qb (show u ≤ s0 by omega)
      omega
    exact ⟨u - s0, by rw [Nat.mul_sub_left_distrib]; omega⟩
  set wb0 : ℕ := pb * ((l - cb0) / qb)
  have hwb0_18 : (wb0 + 3) % 18 = 0 := by
    have hstep : wb0 + pb * s0 = w_init := by
      rcases hdvd_cb0 with ⟨u, hu⟩
      have h1 : l - c_init = qb * (u + s0) := by
        rw [Nat.mul_add, Nat.mul_comm qb s0]; dsimp only [cb0] at hu; omega
      dsimp only [wb0, w_init]
      rw [h1, hu, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega),
        Nat.mul_add]
    have hm := congrArg (fun z => z % 18) hstep
    rw [Nat.add_mod, hs0_m, Nat.mod_mod, ← Nat.add_mod] at hm
    omega
  set modM : ℕ := pa2 * r
  have hmod_pos : 1 ≤ modM := Nat.mul_pos (by omega) (by omega)
  obtain ⟨baseRhs, hbaseRhs⟩ : ∃ baseRhs : ℕ, baseRhs = 9 * qb2 * cfix + 3 * qb + r := ⟨_, rfl⟩
  have hbase_ge : pb * (cb0 + 18 * qb * modM) + 2 * pa2 ≤ baseRhs := by
    have h1 : 9 * qb2 * cfix = 18 * qb * pb * (modM + 2) := by
      rw [hcfix, ← Nat.mul_assoc, ← Nat.mul_assoc (9 * qb2) 4 pb,
        show 9 * qb2 * 4 = 18 * qb by omega]
    have h2 : pb * (cb0 + 18 * qb * modM) = 18 * qb * pb * modM + pb * cb0 := by
      rw [Nat.mul_add, Nat.add_comm, ← Nat.mul_assoc pb, Nat.mul_comm pb (18 * qb)]
    have h3 : pb * cb0 ≤ 20 * qb * pb :=
      Nat.mul_comm pb (20 * qb) ▸ Nat.mul_le_mul_left pb (by omega)
    have h4 : 2 * pa2 ≤ 16 * qb * pb :=
      (show 2 * pa2 ≤ 16 * qb by omega).trans (Nat.le_mul_of_pos_right (16 * qb) (by omega))
    have h34 : pb * cb0 + 2 * pa2 ≤ 18 * qb * pb * 2 := (Nat.add_le_add h3 h4).trans_eq
      (by rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_right_comm (18 * qb), Nat.mul_right_comm 18])
    rw [h2, hbaseRhs, h1, Nat.mul_add (18 * qb * pb), Nat.add_assoc]
    exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.add_le_add_left h34 _))
  set rem0 : ℕ := (baseRhs - pb * cb0) % modM
  set want : ℕ := (modM + rem0 - (pa2 * l) % modM) % modM
  rcases exists_mod_mul_solution (M := modM) (s := 18 * qb * pb) (r := want)
    hmod_pos (coprime_slope_three t) with ⟨j, hj_lt, hj_mod⟩
  set cb : ℕ := cb0 + 18 * qb * j
  have hcb_ge2 : 2 ≤ cb := by dsimp only [cb, cb0, c_init]; omega
  have h6pb_cb : 6 * pb * cb ≤ M := by
    have h1 : cb ≤ 19 * qb + 1 + 18 * qb * (pa2 * r) := by
      have : 18 * qb * j ≤ 18 * qb * (pa2 * r) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hj_lt)
      exact Nat.add_le_add hcb0_hi this
    have h2 : 6 * pb * cb ≤ 6 * qb * pb * (18 * (pa2 * r) + 20) := by
      calc 6 * pb * cb ≤ 6 * pb * (19 * qb + qb + 18 * qb * (pa2 * r)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 6 * qb * pb * (18 * (pa2 * r) + 20) := by ring
    have h3 : 6 * qb * pb * (18 * (pa2 * r) + 20) ≤ M := by
      have h18_40 : 18 * (pa2 * r) + 20 ≤ 40 * (pa2 * r + 2) :=
        (Nat.add_le_add
          (Nat.mul_le_mul_right (pa2 * r) (show 18 ≤ 40 by omega))
          (show 20 ≤ 40 * 2 by omega)).trans_eq
          (Nat.mul_add 40 (pa2 * r) 2).symm
      calc 6 * qb * pb * (18 * (pa2 * r) + 20)
          ≤ 6 * qb * pb * (40 * (pa2 * r + 2)) := Nat.mul_le_mul_left _ h18_40
        _ = 60 * qb * (4 * pb * (pa2 * r + 2)) := by ring
        _ = M := by dsimp only [qb, pb, pa2, r]; rw [← hcfix, hM]
    exact h2.trans h3
  have hdvd_cb : qb ∣ l - cb := by
    rcases hdvd_cb0 with ⟨u, hu⟩
    have hug : 18 * j + 1 ≤ u := by
      have ha : cb < l := by
        have hb : cb ≤ 6 * pb * cb := Nat.le_mul_of_pos_left cb (by omega)
        omega
      by_contra h
      have := Nat.mul_le_mul_left qb (show u ≤ 18 * j by omega)
      rw [← Nat.mul_assoc, Nat.mul_comm qb 18] at this
      omega
    exact ⟨u - 18 * j, by
      rw [Nat.mul_sub_left_distrib, ← Nat.mul_assoc qb, Nat.mul_comm qb 18]
      dsimp only [cb]; omega⟩
  have hpb_cb_le : pb * cb ≤ pb * (cb0 + 18 * qb * modM) :=
    Nat.mul_le_mul_left pb (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt hj_lt)) cb0)
  have hpb_cb_rhs : pb * cb ≤ baseRhs := hpb_cb_le.trans ((Nat.le_add_right _ _).trans hbase_ge)
  obtain ⟨num2, hnum2⟩ : ∃ num2 : ℕ, num2 = baseRhs - pb * cb := ⟨_, rfl⟩
  have hnum2_ge : pa2 * 2 ≤ num2 := by rw [Nat.mul_comm]; omega
  have hnum2_mod : num2 % modM = (pa2 * l) % modM := by
    have h1 : num2 + 18 * qb * pb * j = baseRhs - pb * cb0 := by
      have hmul : pb * cb = pb * cb0 + 18 * qb * pb * j := by
        dsimp only [cb]; rw [Nat.mul_add, ← Nat.mul_assoc pb, Nat.mul_comm pb (18 * qb)]
      have hle' : pb * cb0 + 18 * qb * pb * j ≤ baseRhs := hmul ▸ hpb_cb_rhs
      rw [hnum2, hmul]; omega
    have h2 := congrArg (fun z => z % modM) h1
    rw [Nat.add_mod, hj_mod, Nat.mod_mod, Nat.add_mod_mod] at h2
    exact mod_eq_of_add_mod hmod_pos h2 (Nat.mod_lt _ hmod_pos) (Nat.mod_lt _ hmod_pos)
  have hdvd_pa2 : pa2 ∣ num2 := by
    have hd : pa2 ∣ modM := ⟨r, rfl⟩
    have h1 : num2 % pa2 = 0 := by
      rw [← Nat.mod_mod_of_dvd num2 hd, hnum2_mod, Nat.mod_mod_of_dvd (pa2 * l) hd,
        Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero h1
  obtain ⟨ca, hpa2_ca⟩ : ∃ ca : ℕ, pa2 * ca = num2 := ⟨num2 / pa2, Nat.mul_div_cancel' hdvd_pa2⟩
  have hca_ge2 : 2 ≤ ca :=
    Nat.le_of_mul_le_mul_left (show pa2 * 2 ≤ pa2 * ca by rw [hpa2_ca]; exact hnum2_ge) (by omega)
  have h6pa_ca : 6 * pa * ca ≤ M := by
    have h1 : 6 * pa * ca = 12 * num2 := by
      rw [hpa_eq, ← Nat.mul_assoc, Nat.mul_assoc 12 pa2 ca, hpa2_ca]
    have h2 : num2 ≤ baseRhs := hnum2 ▸ Nat.sub_le baseRhs (pb * cb)
    have h3 : 12 * baseRhs ≤ M := by
      have h48 : 36 * qb + 12 * r ≤ 6 * 100 * qb :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left 12 (Nat.le_succ r)) _).trans
          ((Nat.add_mul 36 12 qb).symm ▸ Nat.mul_le_mul_right qb (by norm_num))
      have ha : 36 * qb + 12 * r ≤ 6 * qb * cfix :=
        (Nat.mul_right_comm 6 100 qb ▸ h48).trans (Nat.mul_le_mul_left (6 * qb) hcfix_ge)
      calc 12 * baseRhs = 54 * qb * cfix + (36 * qb + 12 * r) := by rw [hbaseRhs, hqb_eq]; ring
        _ ≤ 54 * qb * cfix + 6 * qb * cfix := Nat.add_le_add_left ha _
        _ = 60 * qb * cfix := by rw [← Nat.add_mul (54 * qb), ← Nat.add_mul 54 6]
        _ = M := by dsimp only [qb, r]; exact hM.symm
    exact h1 ▸ (Nat.mul_le_mul_left 12 h2).trans h3
  have hdvd_ca : r ∣ l - ca := by
    have hcal : ca < l := by
      have ha : ca ≤ 6 * pa * ca := Nat.le_mul_of_pos_left ca (by omega)
      omega
    have hd : r ∣ modM := ⟨pa2, Nat.mul_comm pa2 r⟩
    have h1 : (pa2 * ca) % r = (pa2 * l) % r := by
      rw [hpa2_ca, ← Nat.mod_mod_of_dvd num2 hd, hnum2_mod, Nat.mod_mod_of_dvd (pa2 * l) hd]
    have h2 : r ∣ pa2 * (l - ca) := by
      rw [Nat.mul_sub_left_distrib]
      have ha := Nat.div_add_mod (pa2 * ca) r
      have hb := Nat.div_add_mod (pa2 * l) r
      have hc : pa2 * ca / r ≤ pa2 * l / r :=
        Nat.div_le_div_right (Nat.mul_le_mul_left pa2 (by omega))
      exact ⟨pa2 * l / r - pa2 * ca / r, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have hcop : Nat.Coprime pa2 r := by
      refine Nat.coprime_of_dvd' fun p hp hdp hdr => ?_
      have hsub : 2 * pa2 - 3 * r = 1 := by dsimp only [pa2, r]; omega
      have hd1 : p ∣ 1 :=
        hsub ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hdp 2) (dvd_mul_of_dvd_right hdr 3)
      exact absurd (Nat.le_of_dvd (by omega) hd1) (by have := hp.two_le; omega)
    exact hcop.symm.dvd_of_dvd_mul_left h2
  set wb : ℕ := pb * ((l - cb) / qb)
  set wa : ℕ := pa * ((l - ca) / r)
  have hwb_red : c wb = false := hred_slope pb qb cb (Or.inr ⟨rfl, rfl⟩) hcb_ge2 h6pb_cb hdvd_cb
  have hwa_red : c wa = false := hred_slope pa r ca (Or.inl ⟨rfl, rfl⟩) hca_ge2 h6pa_ca hdvd_ca
  clear hM_qb hdvd_init hs0_lt hs0_m hc_init_hi hcb0_hi hmod_pos hbase_ge hj_lt hj_mod hpb_cb_le
    hnum2_ge hnum2_mod hdvd_pa2 hcfix hcfix_pb
  have hwb_n : wb + 4 ≤ N := hslope_n pb qb cb (Or.inr ⟨rfl, rfl⟩) hcb_ge2
    (lt_of_le_of_lt ((Nat.le_mul_of_pos_left cb (by omega)).trans h6pb_cb) (by omega))
  have hwa_n : wa + 4 ≤ N := hslope_n pa r ca (Or.inl ⟨rfl, rfl⟩) hca_ge2
    (lt_of_le_of_lt ((Nat.le_mul_of_pos_left ca (by omega)).trans h6pa_ca) (by omega))
  have hcbl_q : cb + qb < l := lt_of_le_of_lt ((add_le_add
    (Nat.le_mul_of_pos_left cb (show 1 ≤ pb by omega))
    ((show qb ≤ pb by omega).trans (Nat.le_mul_of_pos_right pb (by omega)))).trans
    ((show pb * cb + pb * cb ≤ 6 * pb * cb by rw [Nat.mul_assoc]; omega).trans h6pb_cb)) (by omega)
  have hwb_ge4 : 4 ≤ wb := (show 4 ≤ pb by omega).trans
    (Nat.le_mul_of_pos_right pb (Nat.div_pos (by omega) (by omega)))
  have hcal_r : ca + r < l := lt_of_le_of_lt ((add_le_add
    (Nat.le_mul_of_pos_left ca (show 1 ≤ pa by omega))
    ((show r ≤ pa by omega).trans (Nat.le_mul_of_pos_right pa (by omega)))).trans
    ((show pa * ca + pa * ca ≤ 6 * pa * ca by rw [Nat.mul_assoc]; omega).trans h6pa_ca)) (by omega)
  have hwa_ge4 : 4 ≤ wa := (show 4 ≤ pa by omega).trans
    (Nat.le_mul_of_pos_right pa (Nat.div_pos (by omega) (by omega)))
  have hy9 : (wb + 3) % 9 = 0 := by
    have hstep : wb0 = wb + 18 * pb * j := by
      rcases hdvd_cb with ⟨u, hu⟩
      have h1 : l - cb0 = qb * (u + 18 * j) := by
        have hcbl : cb < l := lt_of_le_of_lt (Nat.le_add_right cb qb) hcbl_q
        rw [Nat.mul_add, ← Nat.mul_assoc qb, Nat.mul_comm qb 18]
        dsimp only [cb] at hu hcbl; omega
      dsimp only [wb0, wb]
      rw [h1, hu, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega),
        Nat.mul_add, ← Nat.mul_assoc pb, Nat.mul_comm pb 18]
    rw [Nat.mul_assoc 18 pb j] at hstep; omega
  have hsum_c : pa * ca + 2 * (pb * cb) = 9 * qb * cfix + 6 * qb + 2 * r := by
    calc pa * ca + 2 * (pb * cb) = 2 * (pa2 * ca + pb * cb) := by rw [hpa_eq]; ring
      _ = 2 * baseRhs := by rw [hpa2_ca, hnum2, Nat.sub_add_cancel hpb_cb_rhs]
      _ = 9 * qb * cfix + 6 * qb + 2 * r := by rw [hbaseRhs, hqb_eq]; ring
  have hcfix_b : c (9 * qb * cfix) = true := by
    have h9 : 9 * qb * cfix = 3 * (3 * qb * cfix) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc 3 3]
    have h18M : 6 * (3 * qb * cfix) ≤ M := by
      rw [← Nat.mul_assoc 6 (3 * qb), ← Nat.mul_assoc 6 3]
      exact hM ▸ Nat.mul_le_mul_right cfix (Nat.mul_le_mul_right qb (by omega))
    exact h9 ▸ hblue3m (3 * qb * cfix) (Nat.mul_pos (by omega) (by omega)) h18M
  exact slope_three_red_two_end hav hr7 (by omega) (show 9 * qb * cfix ≤ N by omega) hc1 hc2 hc3
    hcfix_b (by omega) (by omega) hdvd_ca hdvd_cb hwa_ge4 hwb_ge4 hwa_n hwb_n hwa_red hwb_red hy9
    hsum_c

/-- Effective rational upper bounds achieving slope `3 + 1 / (12 * t + 7)` for `k = 3`: for every
`t : ℕ`, there exists `L ≥ 2` such that for all `l ≥ L`,
`3 * l + 2 ≤ offDiagRado 3 l ≤ ((3 * (12 * t + 7) + 1) * l) / (12 * t + 7)`
(in particular `offDiagRado 3 l ≤ (22 * l) / 7` at `t = 0`). -/
theorem effective_slope_three (t : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ l : ℕ, L ≤ l →
      3 * l + 2 ≤ offDiagRado 3 l ∧
        offDiagRado 3 l ≤ ((3 * (12 * t + 7) + 1) * l) / (12 * t + 7) := by
  set r : ℕ := 12 * t + 7
  set pa : ℕ := 3 * r + 1
  set pa2 : ℕ := 18 * t + 11
  set pb : ℕ := 3 * r + 4
  set qb : ℕ := r + 1
  set qb2 : ℕ := 6 * t + 4
  obtain ⟨cfix, hcfix⟩ : ∃ cfix : ℕ, cfix = 4 * pb * (pa2 * r + 2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 60 * qb * cfix := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = r * (M + 10) + 300 := ⟨_, rfl⟩
  have hpa_eq : pa = 2 * pa2 := by dsimp only [pa, r, pa2]; ring
  have hqb_eq : qb = 2 * qb2 := by dsimp only [qb, r, qb2]; ring
  have hr7 : 7 ≤ r := by dsimp only [r]; omega
  have hpa2_11 : 11 ≤ pa2 := by dsimp only [pa2]; omega
  have hpb25 : 25 ≤ pb := by dsimp only [pb]; omega
  have hqb8 : 8 ≤ qb := by dsimp only [qb]; omega
  have hcfix_pb : 4 * pb ≤ cfix := by
    rw [hcfix]; exact Nat.le_mul_of_pos_right (4 * pb) (Nat.succ_pos _)
  have hcfix_ge : 100 ≤ cfix := by omega
  have hM_qb : 6000 * qb ≤ M := by
    calc 6000 * qb = 60 * qb * 100 := by ring
      _ ≤ 60 * qb * cfix := Nat.mul_le_mul_left _ hcfix_ge
      _ = M := hM.symm
  have hM_ge : 300 ≤ M := by omega
  have hM_9qb : 9 * qb * cfix ≤ M := by
    calc 9 * qb * cfix ≤ 60 * qb * cfix := Nat.mul_le_mul_right cfix (by omega)
      _ = M := hM.symm
  have hL_ge : M + 300 ≤ L := by
    have : M + 10 ≤ r * (M + 10) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨L, by omega, fun l hl => ?_⟩
  have hM_l : M + 300 ≤ l := hL_ge.trans hl
  have hlb := (lower_bound_le 3 l (by omega) (by omega)).1
  refine ⟨hlb, ?_⟩
  set N : ℕ := (pa * l) / r
  have hN_ge : 3 * l + M + 6 ≤ N := by
    have hpal : pa * l = r * (3 * l) + l := by dsimp only [pa]; ring
    have hlg : r * (M + 7) ≤ l := by
      have : r * (M + 7) ≤ r * (M + 10) := Nat.mul_le_mul_left r (by omega)
      omega
    have hmul : (3 * l + M + 6) * r ≤ pa * l := by
      have : r * (M + 6) ≤ r * (M + 7) := Nat.mul_le_mul_left r (by omega)
      calc (3 * l + M + 6) * r = r * (3 * l) + r * (M + 6) := by ring
        _ ≤ r * (3 * l) + l := by omega
        _ = pa * l := hpal.symm
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  by_cases hlo : l % 2 = 1
  · have hub : offDiagRado 3 l ≤ 3 * l + 3 :=
      offDiagRado_le_of_forces (by omega) (forcesMono_three_odd (by omega) hlo)
    omega
  · have hle : l % 2 = 0 := by omega
    refine offDiagRado_le_of_forces (by omega) (forcesMono_of_no_avoiding fun c hav => ?_)
    have hc1 := nfbc_fast hav (k := 3) (by omega)
    cases hc2 : c 2
    · exact slope_three_red_two t l cfix M hav hle hcfix hM hcfix_pb hcfix_ge hM_9qb
        hM_l hN_ge hc1 hc2
    · exact slope_three_blue_two hav (by omega) hle (by omega) hc1 hc2

/-- Exact asymptotic slope of `f(L_k, U_l)` for every integer `k ≥ 2`: as `l → ∞`,
`offDiagRado k l / l → k`, sharpening Open Problem 5.1's `k + 1` bound to the exact lower-bound
constant `k` across all `k ≥ 2`. -/
theorem tendsto_offDiagRado_div (k : ℕ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun l : ℕ => (offDiagRado k l : ℝ) / (l : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  rcases exists_nat_gt ((2 : ℝ) * (k : ℝ) / eps) with ⟨t, ht⟩
  have hkeps : (1 : ℝ) / ((12 * t + 2 : ℕ) : ℝ) < eps := by
    have hpos : (0 : ℝ) < ((12 * t + 2 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (2 : ℝ) * (k : ℝ) < (t : ℝ) * eps := (div_lt_iff₀ heps).mp ht
    have h2 : (4 : ℝ) < (t : ℝ) * eps := by linarith
    have h3 : (0 : ℝ) < eps * (2 : ℝ) := mul_pos heps (by norm_num)
    push_cast
    linarith
  by_cases hk2 : k = 2
  · subst hk2
    rcases effective_slope_two t with ⟨L, hL2, hL⟩
    refine ⟨L, fun l hl => ?_⟩
    have hb := hL l hl
    have hlp : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo : (2 : ℝ) < (offDiagRado 2 l : ℝ) / (l : ℝ) := by
      rw [lt_div_iff₀ hlp]
      have h1 : 2 * l < offDiagRado 2 l := by omega
      exact_mod_cast h1
    have hhi : (offDiagRado 2 l : ℝ) / (l : ℝ) ≤
        (2 : ℝ) + (1 : ℝ) / ((12 * t + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hlp]
      set r : ℕ := 6 * t + 1
      have hmul : offDiagRado 2 l * (2 * r) ≤ (4 * r + 1) * l := by
        have h1 := Nat.mul_le_mul_right (2 * r) hb.2
        have h2 := Nat.div_mul_le_self ((4 * r + 1) * l) (2 * r)
        exact h1.trans h2
      have hmul_r : (offDiagRado 2 l : ℝ) * ((12 * t + 2 : ℕ) : ℝ) ≤
          ((4 * r + 1 : ℕ) : ℝ) * (l : ℝ) := by
        have he : 12 * t + 2 = 2 * r := by dsimp only [r]; omega
        rw [he]
        exact_mod_cast hmul
      have hpos : (0 : ℝ) < ((12 * t + 2 : ℕ) : ℝ) := by positivity
      have hcalc : ((2 : ℝ) + (1 : ℝ) / ((12 * t + 2 : ℕ) : ℝ)) * (l : ℝ) *
          ((12 * t + 2 : ℕ) : ℝ) = ((4 * r + 1 : ℕ) : ℝ) * (l : ℝ) := by
        have hne : ((12 * t + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
        field_simp
        dsimp only [r]
        push_cast
        ring
      exact le_of_mul_le_mul_right (hmul_r.trans_eq hcalc.symm) hpos
    rw [Real.dist_eq, abs_of_nonneg (by push_cast; linarith)]
    push_cast
    linarith
  · by_cases hk3 : k = 3
    · subst hk3
      rcases effective_slope_three t with ⟨L, hL2, hL⟩
      refine ⟨L, fun l hl => ?_⟩
      have hb := hL l hl
      have hlp : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlo : (3 : ℝ) < (offDiagRado 3 l : ℝ) / (l : ℝ) := by
        rw [lt_div_iff₀ hlp]
        exact_mod_cast (show 3 * l < offDiagRado 3 l by omega)
      have hhi : (offDiagRado 3 l : ℝ) / (l : ℝ) ≤
          (3 : ℝ) + (1 : ℝ) / ((12 * t + 7 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hlp]
        set r : ℕ := 12 * t + 7
        have hmul : offDiagRado 3 l * r ≤ (3 * r + 1) * l :=
          (Nat.mul_le_mul_right r hb.2).trans (Nat.div_mul_le_self _ r)
        have hmul_r : (offDiagRado 3 l : ℝ) * ((r : ℕ) : ℝ) ≤
            ((3 * r + 1 : ℕ) : ℝ) * (l : ℝ) := by exact_mod_cast hmul
        have hpos : (0 : ℝ) < (r : ℝ) := by positivity
        have hcalc : ((3 : ℝ) + (1 : ℝ) / (r : ℝ)) * (l : ℝ) * (r : ℝ) =
            ((3 * r + 1 : ℕ) : ℝ) * (l : ℝ) := by
          have hne : (r : ℝ) ≠ 0 := ne_of_gt hpos
          field_simp
          push_cast
          ring
        exact le_of_mul_le_mul_right (hmul_r.trans_eq hcalc.symm) hpos
      have hsub : (1 : ℝ) / ((12 * t + 7 : ℕ) : ℝ) ≤ (1 : ℝ) / ((12 * t + 2 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 12 * t + 2 ≤ 12 * t + 7
          by omega))
      rw [Real.dist_eq, abs_of_nonneg (by push_cast; linarith)]
      push_cast
      linarith
    · have hk4 : 4 ≤ k := by omega
      set L : ℕ := max (2 * k ^ 4) (t + 1)
      refine ⟨L, fun l hl => ?_⟩
      have hl1 : 2 * k ^ 4 ≤ l := (le_max_left _ _).trans hl
      have hl2 : t + 1 ≤ l := (le_max_right _ _).trans hl
      have hb := upper_bound_ge_four k l hk4 hl1
      have hlp : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlo : (k : ℝ) < (offDiagRado k l : ℝ) / (l : ℝ) := by
        rw [lt_div_iff₀ hlp]
        exact_mod_cast (show k * l < offDiagRado k l by omega)
      have hhi : (offDiagRado k l : ℝ) / (l : ℝ) < (k : ℝ) + eps := by
        rw [div_lt_iff₀ hlp]
        have hub_r : (offDiagRado k l : ℝ) ≤ (k : ℝ) * (l : ℝ) + 2 * (k : ℝ) := by
          exact_mod_cast hb.2.1
        have htl : (t : ℝ) < (l : ℝ) := by exact_mod_cast (show t < l by omega)
        have h2k : (2 : ℝ) * (k : ℝ) < eps * (l : ℝ) := by
          have h1 : (2 : ℝ) * (k : ℝ) < (t : ℝ) * eps := (div_lt_iff₀ heps).mp ht
          have h2 : (t : ℝ) * eps < (l : ℝ) * eps := mul_lt_mul_of_pos_right htl heps
          linarith
        linarith
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith

end Arxiv261202949

end
