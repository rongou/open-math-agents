import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H1.R1.H1
-- Adapted from proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H2.lean,
-- which proves the same proposition (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H2).
-- Credit: @joce


/-!
# Non-vanishing of the Hasse-Weil meromorphic continuation from `LFunction 1 = 1` and finite abscissa

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H2`
(`meromorphicOrderAt L 1 ≠ ⊤` for every meromorphic continuation `L` of `E.LSeries` over a
number field `K`) to:
- `H1`: Normalization `E.LFunction 1 = 1`.
- `H2`: Finite abscissa of absolute convergence `LSeries.abscissaOfAbsConv (E.LFunction) < ⊤`.

In `main`, if `meromorphicOrderAt L 1 = ⊤`, the identity principle for meromorphic functions
forces `meromorphicOrderAt L x₀ = ⊤` at every point `x₀ ∈ ℂ`, so `L` vanishes on a punctured
neighborhood of `x₀`. On the other hand, `LSeries.tendsto_atTop` together with `H1` and `H2`
implies `E.LSeries x → 1 ≠ 0` as `x → +∞`, contradicting `L = E.LSeries` on `Re s > 3/2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1

open Filter
open scoped Topology

/-- Normalization of the first coefficient `E.LFunction 1 = 1` over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.LFunction 1 = 1

/-- Finite abscissa of absolute convergence for `E.LSeries` over every number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) < ⊤

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E hE L hL htop
  have htend : Tendsto (fun x : ℝ ↦ E.LSeries (x : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h := LSeries.tendsto_atTop (h2 K E)
    have h1c : ((E.LFunction 1 : ℤ) : ℂ) = 1 := by
      rw [h1 K E]
      simp
    simpa [WeierstrassCurve.LSeries, Function.comp_def, h1c] using h
  have hne_ev : ∀ᶠ x : ℝ in atTop, E.LSeries (x : ℂ) ≠ 0 :=
    htend.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hne_ev
  let x₀ : ℝ := max M 2
  have htop_x₀ : meromorphicOrderAt L (x₀ : ℂ) = ⊤ := by
    by_contra hne
    exact (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨(x₀ : ℂ), hne⟩ 1) htop
  have hzero_ev : ∀ᶠ w in 𝓝[≠] (x₀ : ℂ), L w = 0 :=
    meromorphicOrderAt_eq_top_iff.mp htop_x₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hzero_ev
  obtain ⟨r, hr_pos, hr⟩ := hzero_ev
  let w : ℝ := x₀ + r / 2
  have hw_ne : (w : ℂ) ≠ (x₀ : ℂ) := by
    intro heq
    have hreal : w = x₀ := Complex.ofReal_injective heq
    dsimp only [w] at hreal
    linarith
  have hw_dist : dist (w : ℂ) (x₀ : ℂ) < r := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsub : w - x₀ = r / 2 := by dsimp only [w]; ring
    rw [hsub, abs_of_pos (half_pos hr_pos)]
    linarith
  have hLw : L (w : ℂ) = 0 := hr hw_dist hw_ne
  have hw_re : (3 / 2 : ℝ) < (w : ℂ).re := by
    rw [Complex.ofReal_re]
    have hx2 : (2 : ℝ) ≤ x₀ := le_max_right M 2
    dsimp only [w]
    linarith
  have hLw_eq : L (w : ℂ) = E.LSeries (w : ℂ) := hL.2 (w : ℂ) hw_re
  have hw_ge : M ≤ w := by
    have hxM : M ≤ x₀ := le_max_left M 2
    dsimp only [w]
    linarith
  exact hM w hw_ge (hLw_eq.symm.trans hLw)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1

namespace Hyp1

/-! The coefficient at one is unchanged by taking the Euler product. -/

-- Credit: @joce

open ArithmeticFunction Filter IsDedekindDomain NumberField
open scoped Topology

private theorem eulerProduct_apply_one_of_factors {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ i, f i 1 = 1) : eulerProduct f 1 = 1 := by
  classical
  let : UniformSpace ℤ := ⊥
  let : UniformSpace (ArithmeticFunction ℤ) := .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  have hc : Topology.IsInducing ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) := ⟨rfl⟩
  by_cases h : Multipliable f
  · have ht := (hc.tendsto_nhds_iff.mp h.hasProd).apply_nhds 1
    have hfinite (s : Finset ι) : (∏ i ∈ s, f i) 1 = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.prod_insert hi, hf i, ih]
    have ht' : Tendsto (fun s : Finset ι => (∏ i ∈ s, f i) 1) atTop (𝓝 (1 : ℤ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun s => (hfinite s).symm)
    have hdisc : DiscreteTopology ℤ := ⟨rfl⟩
    exact tendsto_nhds_unique ht ht'
  · rw [eulerProduct, tprod_eq_one_of_not_multipliable h, one_one]

theorem h1_proof : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H1 := by
  intro K _ _ _ E _
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_apply_one_of_factors
  intro p
  simp [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]
end Hyp1

namespace Hyp2

/-!
# Finite Abscissa of Absolute Convergence for Elliptic Curve L-Series over Number Fields

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H2`:
for every number field `K` and every elliptic curve `E` over `K`,
`LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) < ⊤`
(in fact `≤ 3 < ⊤`, using only the elementary point-count bound `1 ≤ |W(F)| ≤ 2|F| + 1`).
-/

/-
# Local Euler Factor `s = 3` Partial-Sum Bounds and Dirichlet Convolution Inequality

Proves elementary point-counting and power-series inverse bounds yielding:
1. `localEulerFactor_s3_sum_le`: for any DVR `R` with finite residue field of cardinality `q ≥ 2`
   and any Weierstrass curve `W` over `Frac(R)`,
   `∑ m ∈ Finset.Icc 1 N, (|localEulerFactor R W m| : ℝ) / (m : ℝ) ^ 3 ≤ Real.exp (2 / (q : ℝ) ^ 2)`.
2. `sum_Icc_finset_prod_div_cube_le`: for any finite family `g : ι → ArithmeticFunction ℤ` and
   `N : ℕ`,
   `∑ n ∈ Finset.Icc 1 N, (|(∏ v ∈ T, g v) n| : ℝ) / (n : ℝ) ^ 3 ≤ ∏ v ∈ T, ∑ m ∈ Finset.Icc 1 N, (|g v m| : ℝ) / (m : ℝ) ^ 3`.
-/

namespace LocalEulerS3

/- ## Section 1: Point-Counting Bounds for Affine Weierstrass Curves over Finite Fields -/

/-- Over a finite field `F`, any affine Weierstrass curve has between `1` and `2 * |F| + 1` points. -/
theorem weierstrass_point_card_bounds {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let P (x : F) : Polynomial F :=
    Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
      Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg1 : ∀ x : F,
      (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
        Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree <
      (Polynomial.X ^ 2 : Polynomial F).natDegree := by
    intro x
    rw [Polynomial.natDegree_X_pow]
    calc (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
            Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree
        ≤ max (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X).natDegree
            (Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max 1 0 := max_le_max (by
          calc (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X).natDegree
              ≤ (Polynomial.C (W.a₁ * x + W.a₃)).natDegree + (Polynomial.X : Polynomial F).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]) (by rw [Polynomial.natDegree_C])
      _ < 2 := by norm_num
  have hP_eq : ∀ x : F, P x = Polynomial.X ^ 2 +
      (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
        Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
    intro x
    simp [P, add_sub_assoc]
  have hP_monic : ∀ x : F, (P x).Monic := by
    intro x
    rw [hP_eq x]
    exact (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree (hdeg1 x))
  have hP_ne : ∀ x : F, P x ≠ 0 := fun x => (hP_monic x).ne_zero
  have hP_deg : ∀ x : F, (P x).natDegree = 2 := by
    intro x
    rw [hP_eq x, Polynomial.natDegree_add_eq_left_of_natDegree_lt (hdeg1 x), Polynomial.natDegree_X_pow]
  have hP_eval : ∀ x y : F, W.Equation x y → (P x).eval y = 0 := by
    intro x y heq
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination heq
  let T := Option (Σ x : F, {y : F // (P x).eval y = 0})
  let f : W.Point → T := fun pt =>
    match pt with
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨x, ⟨y, hP_eval x y h.left⟩⟩
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hp
    cases p₁ with
    | zero =>
      cases p₂ with
      | zero => rfl
      | some _ => simp [f] at hp
    | some h₁ =>
      cases p₂ with
      | zero => simp [f] at hp
      | some h₂ =>
        dsimp only [f] at hp
        injection hp with hp'
        injection hp' with hx hy
        subst hx
        have hy' := eq_of_heq hy
        injection hy' with hy''
        subst hy''
        rfl
  have hT_card : Fintype.card T ≤ 2 * Fintype.card F + 1 := by
    simp only [T, Fintype.card_option, Fintype.card_sigma]
    have hfiber : ∀ x : F, Fintype.card {y : F // (P x).eval y = 0} ≤ 2 := by
      intro x
      have hsub : (Finset.univ.filter (fun y : F => (P x).eval y = 0)) ⊆ (P x).roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne x)]
        exact (Finset.mem_filter.mp hy).2
      calc Fintype.card {y : F // (P x).eval y = 0}
          = (Finset.univ.filter (fun y : F => (P x).eval y = 0)).card := Fintype.card_subtype _
        _ ≤ (P x).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (P x).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P x).natDegree := Polynomial.card_roots' (P x)
        _ = 2 := hP_deg x
    calc (∑ x : F, Fintype.card {y : F // (P x).eval y = 0}) + 1
        ≤ (∑ _x : F, 2) + 1 := Nat.add_le_add_right (Finset.sum_le_sum fun x _ => hfiber x) 1
      _ = 2 * Fintype.card F + 1 := by simp [mul_comm]
  have hfin : Finite W.Point := Finite.of_injective f hf_inj
  have hne : Nonempty W.Point := ⟨.zero⟩
  constructor
  · exact Nat.card_pos
  · calc Nat.card W.Point
        ≤ Nat.card T := Nat.card_le_card_of_injective f hf_inj
      _ = Fintype.card T := Nat.card_eq_fintype_card
      _ ≤ 2 * Fintype.card F + 1 := hT_card
      _ = 2 * Nat.card F + 1 := by rw [Nat.card_eq_fintype_card]

/- ## Section 2: Sharpened Power-Series Inverse Recurrence Bound -/

/-- If `P = 1 - a X + b X^2` over `ℤ` with `|a| ≤ q`, `|b| ≤ q` (`2 ≤ q`), then the inverse power
series `S = (P : PowerSeries ℤ).invOfUnit 1` satisfies `coeff 0 S = 1` and
`|coeff (r + 1) S| ≤ 2 ^ r * q ^ (r + 1)` for all `r : ℕ`. -/
lemma invOfUnit_quadratic_coeff_bound_sharp (a b : ℤ) (q : ℕ) (hq : 2 ≤ q)
    (ha : |a| ≤ (q : ℤ)) (hb : |b| ≤ (q : ℤ)) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let S : PowerSeries ℤ := (P : PowerSeries ℤ).invOfUnit 1
    PowerSeries.coeff 0 S = 1 ∧
    ∀ r : ℕ, |PowerSeries.coeff (r + 1) S| ≤ 2 ^ r * (q : ℤ) ^ (r + 1) := by
  intro P S
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by
    simp [P]
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    simp [S, PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hP0]
  have hP_coeff : ∀ j : ℕ, PowerSeries.coeff j (P : PowerSeries ℤ) =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then b else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    rcases j with _ | _ | _ | j
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        if_neg (show j + 3 ≠ 0 by omega), if_neg (show j + 3 ≠ 1 by omega),
        if_neg (show j + 3 ≠ 2 by omega)]
      simp
  have h0 : PowerSeries.coeff 0 S = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hP_coeff 0] at h
    simpa using h
  have h1 : PowerSeries.coeff 1 S = a := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff j S),
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp [hP_coeff, h0] at h
    linarith
  have hrec : ∀ r : ℕ, PowerSeries.coeff (r + 2) S =
      a * PowerSeries.coeff (r + 1) S - b * PowerSeries.coeff r S := by
    intro r
    have h := congrArg (PowerSeries.coeff (r + 2)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega)] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff j S)] at h
    have hsum_eq : ∑ i ∈ Finset.range (r + 3),
        PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff (r + 2 - i) S =
        PowerSeries.coeff (r + 2) S - a * PowerSeries.coeff (r + 1) S + b * PowerSeries.coeff r S := by
      have h3 : r + 3 = 3 + r := by omega
      rw [h3, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range r,
          PowerSeries.coeff (3 + x) (P : PowerSeries ℤ) * PowerSeries.coeff (r + 2 - (3 + x)) S = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [hP_coeff (3 + x)]
        simp [show 3 + x ≠ 1 by omega, show 3 + x ≠ 2 by omega]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hP_coeff]
      ring
    rw [hsum_eq] at h
    linarith
  refine ⟨h0, ?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r
    · rw [h1]; simpa using ha
    · rw [hrec 0, h1, h0, mul_one]
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      calc |a * a - b|
          ≤ |a * a| + |b| := abs_sub _ _
        _ = |a| * |a| + |b| := by rw [abs_mul]
        _ ≤ (q : ℤ) * (q : ℤ) + (q : ℤ) :=
            add_le_add (mul_le_mul ha ha (abs_nonneg _) hq0) hb
        _ ≤ 2 ^ 1 * (q : ℤ) ^ 2 := by nlinarith
    · rw [hrec (r + 1)]
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      have hbase : (0 : ℤ) ≤ 2 ^ r * (q : ℤ) ^ (r + 1) := by positivity
      calc |a * PowerSeries.coeff (r + 2) S - b * PowerSeries.coeff (r + 1) S|
          ≤ |a * PowerSeries.coeff (r + 2) S| + |b * PowerSeries.coeff (r + 1) S| := abs_sub _ _
        _ = |a| * |PowerSeries.coeff (r + 2) S| + |b| * |PowerSeries.coeff (r + 1) S| := by
            rw [abs_mul, abs_mul]
        _ ≤ (q : ℤ) * (2 ^ (r + 1) * (q : ℤ) ^ (r + 2)) +
            (q : ℤ) * (2 ^ r * (q : ℤ) ^ (r + 1)) := by
            apply add_le_add
            · exact mul_le_mul ha ih1 (abs_nonneg _) hq0
            · exact mul_le_mul hb ih0 (abs_nonneg _) hq0
        _ = (2 * (q : ℤ) ^ 2 + (q : ℤ)) * (2 ^ r * (q : ℤ) ^ (r + 1)) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ (4 * (q : ℤ) ^ 2) * (2 ^ r * (q : ℤ) ^ (r + 1)) := by
            apply mul_le_mul_of_nonneg_right _ hbase
            nlinarith
        _ = 2 ^ (r + 2) * (q : ℤ) ^ (r + 3) := by
            rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring

/- ## Section 3: Local Euler Factor `s = 3` Partial-Sum Exponential Bound -/

/-- For any DVR `R` with finite residue field of cardinality `q ≥ 2`, any Weierstrass curve `W`
over `Frac(R)`, and any `N : ℕ`, the `s = 3` partial sum of `|localEulerFactor R W m| / m^3`
over `1 ≤ m ≤ N` is bounded by `Real.exp (2 / q^2)`. -/
theorem localEulerFactor_s3_sum_le (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (N : ℕ) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    ∑ m ∈ Finset.Icc 1 N, (|(WeierstrassCurve.localEulerFactor R W m : ℝ)|) / (m : ℝ) ^ 3 ≤
      Real.exp (2 / (q : ℝ) ^ 2) := by
  classical
  intro q
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hq2 : 2 ≤ q := by
    change 2 ≤ Nat.card (IsLocalRing.ResidueField R)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hq_gt1 : 1 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hquad : ∃ a b : ℤ, |a| ≤ (q : ℤ) ∧ |b| ≤ (q : ℤ) ∧
      WeierstrassCurve.localPolynomial R W =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs with hgood hsplit hmult
    · refine ⟨(q : ℤ) + 1 - (Nat.card (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine.Point : ℤ),
        (q : ℤ), ?_, ?_, rfl⟩
      · obtain ⟨hlo, hhi⟩ := weierstrass_point_card_bounds
          (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine
        rw [abs_le]
        constructor <;> omega
      · simp
    · refine ⟨1, 0, by norm_num; omega, by norm_num, ?_⟩; simp
    · refine ⟨-1, 0, by norm_num; omega, by norm_num, ?_⟩; simp [sub_neg_eq_add]
    · refine ⟨0, 0, by norm_num, by norm_num, ?_⟩; simp
  obtain ⟨a, b, ha, hb, hpoly_eq⟩ := hquad
  have hps := invOfUnit_quadratic_coeff_bound_sharp a b q hq2 ha hb
  dsimp only at hps
  have hS_eq : WeierstrassCurve.localPowerSeries R W =
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ).invOfUnit 1 := by
    simp [WeierstrassCurve.localPowerSeries, hpoly_eq]
  rw [← hS_eq] at hps
  have heval_pow : ∀ r : ℕ, WeierstrassCurve.localEulerFactor R W (q ^ r) =
      PowerSeries.coeff r (WeierstrassCurve.localPowerSeries R W) :=
    fun r => ArithmeticFunction.ofPowerSeries_apply_pow hq_gt1 _ r
  have heval_nonpow : ∀ m : ℕ, (∀ r : ℕ, m ≠ q ^ r) → WeierstrassCurve.localEulerFactor R W m = 0 := by
    intro m hm
    rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq_gt1]
    exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hm r hr.symm)
  -- Bound the sum over `Icc 1 N` by the sum over `r ∈ range (N + 1)` of terms at `q ^ r`.
  have hsub : Finset.Icc 1 N ∩ (Finset.range (N + 1)).image (fun r => q ^ r) ⊆
      (Finset.range (N + 1)).image (fun r => q ^ r) := Finset.inter_subset_right
  have hsum_le_pow :
      ∑ m ∈ Finset.Icc 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 ≤
        ∑ r ∈ Finset.range (N + 1),
          |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 3 := by
    have h1 :
        ∑ m ∈ Finset.Icc 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 =
          ∑ m ∈ Finset.Icc 1 N ∩ (Finset.range (N + 1)).image (fun r => q ^ r),
            |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro m hm hnot
      have hno : ∀ r : ℕ, m ≠ q ^ r := by
        intro r hr
        apply hnot
        rw [Finset.mem_inter]
        refine ⟨hm, Finset.mem_image.mpr ⟨r, ?_, hr.symm⟩⟩
        rw [Finset.mem_range]
        have hmle : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hrle : r < q ^ r := Nat.lt_pow_self hq_gt1
        omega
      rw [heval_nonpow m hno]; simp
    rw [h1]
    calc ∑ m ∈ Finset.Icc 1 N ∩ (Finset.range (N + 1)).image (fun r => q ^ r),
            |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3
        ≤ ∑ m ∈ (Finset.range (N + 1)).image (fun r => q ^ r),
            |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ r ∈ Finset.range (N + 1),
            |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 3 :=
          Finset.sum_image (fun a _ b _ hab => Nat.pow_right_injective hq_gt1 hab)
  -- Now bound `∑ r ∈ range (N + 1)` by `1 + 2 / q^2 ≤ exp (2 / q^2)`.
  have hgeom : ∑ r ∈ Finset.range (N + 1),
      |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 3 ≤
      1 + 2 / (q : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ']
    have h0 : |(WeierstrassCurve.localEulerFactor R W (q ^ 0) : ℝ)| / ((q ^ 0 : ℕ) : ℝ) ^ 3 = 1 := by
      rw [heval_pow 0, hps.1]; simp
    rw [h0, add_comm]
    apply add_le_add_right
    have hterm : ∀ r : ℕ,
        |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| / ((q ^ (r + 1) : ℕ) : ℝ) ^ 3 ≤
          (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) ^ r := by
      intro r
      rw [heval_pow (r + 1)]
      have hbd : |((PowerSeries.coeff (r + 1) (WeierstrassCurve.localPowerSeries R W) : ℤ) : ℝ)| ≤
          2 ^ r * (q : ℝ) ^ (r + 1) := by
        exact_mod_cast hps.2 r
      have hq2r : (2 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 2 := by
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc |((PowerSeries.coeff (r + 1) (WeierstrassCurve.localPowerSeries R W) : ℤ) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 3
          ≤ (2 ^ r * (q : ℝ) ^ (r + 1)) / ((q : ℝ) ^ (r + 1)) ^ 3 := by
            push_cast
            exact div_le_div_of_nonneg_right hbd (by positivity)
        _ = (1 / (q : ℝ) ^ 2) * ((2 : ℝ) / (q : ℝ) ^ 2) ^ r := by
            have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
            rw [div_pow, ← pow_mul, ← pow_mul]
            field_simp [hqne]
            rw [← pow_add, ← pow_add]
            congr 1
            ring
        _ ≤ (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) ^ r := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hq2r r
    have hsum_half : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
      have hden : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hden, div_neg]
      linarith
    calc ∑ r ∈ Finset.range N,
            |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 3
        ≤ ∑ r ∈ Finset.range N, (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum fun r _ => hterm r
      _ = (1 / (q : ℝ) ^ 2) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (q : ℝ) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hsum_half (by positivity)
      _ = 2 / (q : ℝ) ^ 2 := by ring
  exact hsum_le_pow.trans (hgeom.trans (Real.add_one_le_exp (2 / (q : ℝ) ^ 2) |> fun h => by linarith))

/- ## Section 4: Dirichlet Convolution Partial-Sum Product Inequality -/

/-- For any two arithmetic functions `f, g : ArithmeticFunction ℤ` and any `N : ℕ`,
the `s = 3` partial sum of `|(f * g) n| / n^3` over `1 ≤ n ≤ N` is at most the product of the
corresponding partial sums for `f` and `g`. -/
lemma sum_Icc_mul_div_cube_le (f g : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (|((f * g) n : ℝ)|) / (n : ℝ) ^ 3 ≤
      (∑ d ∈ Finset.Icc 1 N, (|(f d : ℝ)|) / (d : ℝ) ^ 3) *
      (∑ m ∈ Finset.Icc 1 N, (|(g m : ℝ)|) / (m : ℝ) ^ 3) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      |((f * g) n : ℝ)| / (n : ℝ) ^ 3 ≤
        ∑ p ∈ n.divisorsAntidiagonal, (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 3) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 3) := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc |∑ p ∈ n.divisorsAntidiagonal, ((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ 3
        ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ 3 :=
          Finset.sum_div _ _ _
      _ = ∑ p ∈ n.divisorsAntidiagonal,
            (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 3) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 3) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          rw [Int.cast_mul, abs_mul, ← hmul, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  calc ∑ n ∈ Finset.Icc 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ 3
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
          (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 3) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 3) :=
        Finset.sum_le_sum h1
    _ = ∑ x ∈ (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ 3) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ 3) := by
        symm
        apply Finset.sum_biUnion
        intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Nat.mem_divisorsAntidiagonal.mp hp1).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hp2).1)
    _ ≤ ∑ x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ 3) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ 3) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨n, hn, hpn⟩ := hp
          obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
          have hnle : n ≤ N := (Finset.mem_Icc.mp hn).2
          have hp1_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, zero_mul]))
          have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, mul_zero]))
          have hp1_le : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hmul.le.trans hnle)
          have hp2_le : p.2 ≤ N := (Nat.le_mul_of_pos_left p.2 hp1_pos).trans (hmul.le.trans hnle)
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1_pos, hp1_le⟩, Finset.mem_Icc.mpr ⟨hp2_pos, hp2_le⟩⟩
        · intro _ _ _; positivity
    _ = (∑ d ∈ Finset.Icc 1 N, |(f d : ℝ)| / (d : ℝ) ^ 3) *
        (∑ m ∈ Finset.Icc 1 N, |(g m : ℝ)| / (m : ℝ) ^ 3) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]

/-- Iterated Dirichlet convolution partial-sum bound over any finite index set `T`. -/
theorem sum_Icc_finset_prod_div_cube_le {ι : Type*} (T : Finset ι)
    (g : ι → ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (|((∏ v ∈ T, g v) n : ℝ)|) / (n : ℝ) ^ 3 ≤
      ∏ v ∈ T, ∑ m ∈ Finset.Icc 1 N, (|(g v m : ℝ)|) / (m : ℝ) ^ 3 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    by_cases hN : 1 ≤ N
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hn1
        simp [hn1]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h
    · have hN0 : N = 0 := by omega
      subst hN0; simp
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    calc ∑ n ∈ Finset.Icc 1 N, |((g v * ∏ w ∈ T, g w) n : ℝ)| / (n : ℝ) ^ 3
        ≤ (∑ d ∈ Finset.Icc 1 N, |(g v d : ℝ)| / (d : ℝ) ^ 3) *
          (∑ m ∈ Finset.Icc 1 N, |((∏ w ∈ T, g w) m : ℝ)| / (m : ℝ) ^ 3) :=
          sum_Icc_mul_div_cube_le (g v) (∏ w ∈ T, g w) N
      _ ≤ (∑ d ∈ Finset.Icc 1 N, |(g v d : ℝ)| / (d : ℝ) ^ 3) *
          (∏ w ∈ T, ∑ m ∈ Finset.Icc 1 N, |(g w m : ℝ)| / (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)

end LocalEulerS3

namespace GlobalS3Conv

open NumberField IsDedekindDomain Ideal ArithmeticFunction Filter

section ResidueFieldAndPlaces

variable {K : Type*} [Field K] [NumberField K]

/-- Ring isomorphism `(𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)`. -/
noncomputable def residueFieldEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hmem_max : ∀ y : v.adicCompletionIntegers K,
      y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v y.1 < 1 := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hle : Valued.v y.1 ≤ 1 := y.2
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hval : Valued.v (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K) =
        v.intValuation a := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      calc Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K))
          = v.valuation K (algebraMap (𝓞 K) K a) :=
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K a)
        _ = v.intValuation a := HeightOneSpectrum.valuation_of_algebraMap v a
    rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      have h1 : IsOpen {w : v.adicCompletion K | Valued.v w < 1} := by
        simpa using (Valued.isOpen_ball (v.adicCompletion K) 1)
      exact h1.preimage (continuous_id.sub continuous_const)
    have hz_mem : z.1 ∈ {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      simp
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K) v).exists_mem_open
      hopen ⟨z.1, hz_mem⟩
    have hx_le : v.valuation K x ≤ 1 := by
      have h1 : Valued.v (algebraMap K (v.adicCompletion K) x - z.1) < 1 := hx
      have h2 : Valued.v z.1 ≤ 1 := z.2
      have h3 : Valued.v (x : v.adicCompletion K) ≤ 1 := by
        change Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1
        calc Valued.v (algebraMap K (v.adicCompletion K) x)
            = Valued.v ((algebraMap K (v.adicCompletion K) x - z.1) + z.1) := by ring_nf
          _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - z.1)) (Valued.v z.1) :=
              Valued.v.map_add _ _
          _ ≤ 1 := max_le h1.le h2
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h3
    have hx_mem : x ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hx_le
    obtain ⟨⟨a, s⟩, has⟩ :=
      IsLocalization.surj v.asIdeal.primeCompl
        (⟨x, hx_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have hs_not_mem : (s : 𝓞 K) ∉ v.asIdeal := s.2
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hcop : Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal = ⊤ := by
      by_contra hne
      have heq : v.asIdeal = Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := hmax.eq_of_le hne le_sup_right
      have hmem : (s : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal :=
        (le_sup_left : Ideal.span {(s : 𝓞 K)} ≤ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal)
          (Ideal.subset_span (Set.mem_singleton _))
      rw [← heq] at hmem
      exact hs_not_mem hmem
    have h1_mem : (1 : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := by
      rw [hcop]; trivial
    rw [Submodule.mem_sup] at h1_mem
    obtain ⟨u, hu, w, hw, huw⟩ := h1_mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    refine ⟨a * t, ?_⟩
    apply sub_eq_zero.mp
    dsimp only [φ]
    rw [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hsub_eq : (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) - z : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K (a * t) - x : K) : v.adicCompletion K) +
        (algebraMap K (v.adicCompletion K) x - z.1) := by
      change (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t))) - z.1 =
        (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t) - x)) +
        (algebraMap K (v.adicCompletion K) x - z.1)
      rw [map_sub]
      ring
    change Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) : v.adicCompletion K) - z.1) < 1
    rw [hsub_eq]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hx)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxs : x * algebraMap (𝓞 K) K (s : 𝓞 K) = algebraMap (𝓞 K) K a := by
      have h := congr_arg Subtype.val has
      simpa [IsScalarTower.algebraMap_apply (𝓞 K) (HeightOneSpectrum.valuationSubringAtPrime K v) K] using h
    have hdiff : algebraMap (𝓞 K) K (a * t) - x = -(x * algebraMap (𝓞 K) K w) := by
      have hw' : (s : 𝓞 K) * t - 1 = -w := by
        have : (s : 𝓞 K) * t + w = 1 := huw
        linear_combination this
      have : algebraMap (𝓞 K) K (a * t) = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) := by
        rw [map_mul, ← hxs, map_mul]; ring
      rw [this]
      calc x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - x
          = x * (algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - 1) := by ring
        _ = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t - 1) := by rw [map_sub, map_one]
        _ = x * algebraMap (𝓞 K) K (-w) := by rw [hw']
        _ = -(x * algebraMap (𝓞 K) K w) := by rw [map_neg]; ring
    rw [hdiff, Valuation.map_neg, map_mul]
    have hw_lt : v.valuation K (algebraMap (𝓞 K) K w) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hw
    calc v.valuation K x * v.valuation K (algebraMap (𝓞 K) K w)
        ≤ 1 * v.valuation K (algebraMap (𝓞 K) K w) := mul_le_mul_of_nonneg_right hx_le zero_le
      _ = v.valuation K (algebraMap (𝓞 K) K w) := one_mul _
      _ < 1 := hw_lt
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem finite_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (residueFieldEquiv v).toEquiv

theorem card_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv v).toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

theorem one_lt_absNorm_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hnorm]
  exact one_lt_pow₀ hp.one_lt hn.ne'

theorem finite_heightOne_absNorm_le (N : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N} ⊆
      (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) ⁻¹'
        (⋃ k ∈ Finset.range (N + 1), {I : Ideal (𝓞 K) | Ideal.absNorm I = k}) := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨Ideal.absNorm v.asIdeal, Nat.lt_succ_of_le hv, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage ?_ ((Finset.finite_toSet _).biUnion fun k _ =>
    Ideal.finite_setOfPred_absNorm_eq k)
  intro v₁ _ v₂ _ h
  exact HeightOneSpectrum.ext h

theorem finite_heightOne_dvd_absNorm {p : ℕ} (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal} ⊆
      {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℤ (𝓞 K)} := by
    intro v hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, hf, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hpq : p = q := by
      have : p ∣ q ^ f := hnorm ▸ hv
      exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this)
    subst hpq
    have hle : Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal :=
      (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  exact (finite_heightOne_absNorm_le (K := K) (p ^ Module.finrank ℤ (𝓞 K))).subset hsub

theorem card_heightOne_dvd_absNorm_le {p : ℕ} (hp : p.Prime) :
    (finite_heightOne_dvd_absNorm (K := K) hp).toFinset.card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  set S := (finite_heightOne_dvd_absNorm (K := K) hp).toFinset
  have hmem_p : ∀ v ∈ S, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal := by
    intro v hv
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv
      rwa [Set.Finite.mem_toFinset] at hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, _, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hpq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hnorm ▸ hdv))
    subst hpq
    exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
  have hprod_le : Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ S, v.asIdeal := by
    have hcop : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → IsCoprime v.asIdeal w.asIdeal := by
      intro v _ w _ hne
      rw [Ideal.isCoprime_iff_sup_eq]
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : w.asIdeal.IsMaximal := w.isMaximal
      exact Ideal.IsMaximal.coprime_of_ne ‹_› ‹_› (fun h => hne (HeightOneSpectrum.ext h))
    have hprod_eq_inf : ∀ (T : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ v ∈ T, ∀ w ∈ T, v ≠ w → IsCoprime v.asIdeal w.asIdeal) →
        (∀ v ∈ T, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal) →
        Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ T, v.asIdeal := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a T ha ih =>
        intro hcopT hleT
        rw [Finset.prod_insert ha]
        have hcop_a : IsCoprime a.asIdeal (∏ v ∈ T, v.asIdeal) :=
          IsCoprime.prod_right fun v hv =>
            hcopT a (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)
              (fun h => ha (h ▸ hv))
        rw [Ideal.mul_eq_inf_of_isCoprime hcop_a]
        exact le_inf (hleT a (Finset.mem_insert_self _ _))
          (ih (fun v hv w hw => hcopT v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw))
              (fun v hv => hleT v (Finset.mem_insert_of_mem hv)))
    exact hprod_eq_inf S hcop hmem_p
  have hdvd : Ideal.absNorm (∏ v ∈ S, v.asIdeal) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hprod_le
  rw [map_prod, Ideal.absNorm_span_natCast] at hdvd
  have hle_prod : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun v hv => ?_
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv
      rwa [Set.Finite.mem_toFinset] at hv
    have hpos : 0 < Ideal.absNorm v.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    exact Nat.le_of_dvd hpos hdv
  have hle_pow : p ^ S.card ≤ p ^ Module.finrank ℤ (𝓞 K) :=
    hle_prod.trans (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow

/-- Summability of `1 / n^2` over `ℕ`. -/
lemma summable_inv_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr one_lt_two

/-- Uniform bound on `∑ v ∈ S_N, 1 / (absNorm v)^2` independent of `N`. -/
theorem sum_inv_absNorm_sq_le (N : ℕ) :
    ∑ v ∈ (finite_heightOne_absNorm_le (K := K) N).toFinset,
      (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 ≤
    (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
  classical
  set S_N := (finite_heightOne_absNorm_le (K := K) N).toFinset
  have hmaps : ∀ v ∈ S_N, (Ideal.absNorm v.asIdeal).minFac ∈ Finset.Icc 1 N := by
    intro v hv
    have hv_le : Ideal.absNorm v.asIdeal ≤ N := by
      dsimp [S_N] at hv
      rwa [Set.Finite.mem_toFinset] at hv
    have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
    have hp : (Ideal.absNorm v.asIdeal).minFac.Prime := Nat.minFac_prime hgt1.ne'
    have hle : (Ideal.absNorm v.asIdeal).minFac ≤ Ideal.absNorm v.asIdeal :=
      Nat.minFac_le (by omega)
    exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle.trans hv_le⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun v => (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2)
  rw [← hfiber]
  calc ∑ p ∈ Finset.Icc 1 N,
        ∑ v ∈ S_N with (Ideal.absNorm v.asIdeal).minFac = p,
          (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2
      ≤ ∑ p ∈ Finset.Icc 1 N, (Module.finrank ℤ (𝓞 K) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hpI => ?_
        by_cases hp : p.Prime
        · have hsub : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p) ⊆
              (finite_heightOne_dvd_absNorm (K := K) hp).toFinset := by
            intro v hv
            rw [Finset.mem_filter] at hv
            rw [Set.Finite.mem_toFinset]
            exact hv.2 ▸ Nat.minFac_dvd (Ideal.absNorm v.asIdeal)
          have hcard : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p).card ≤
              Module.finrank ℤ (𝓞 K) :=
            (Finset.card_le_card hsub).trans (card_heightOne_dvd_absNorm_le (K := K) hp)
          calc ∑ v ∈ S_N with (Ideal.absNorm v.asIdeal).minFac = p,
                (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2
              ≤ ∑ _v ∈ S_N with (Ideal.absNorm _v.asIdeal).minFac = p,
                  (1 : ℝ) / (p : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun v hv => ?_
                rw [Finset.mem_filter] at hv
                have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
                have hple : p ≤ Ideal.absNorm v.asIdeal := hv.2 ▸ Nat.minFac_le (by omega)
                have hpleR : (p : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hple
                have hppos : (0 : ℝ) < (p : ℝ) ^ 2 := by
                  have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
                  positivity
                exact one_div_le_one_div_of_le hppos (pow_le_pow_left₀ (by positivity) hpleR 2)
            _ = ((S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p).card : ℝ) *
                  ((1 : ℝ) / (p : ℝ) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
                gcongr
        · have hempty : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _ hEq
            have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
            exact hp (hEq ▸ Nat.minFac_prime hgt1.ne')
          rw [hempty, Finset.sum_empty]
          positivity
    _ = (Module.finrank ℤ (𝓞 K) : ℝ) * ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
        gcongr
        exact summable_inv_sq.sum_le_tsum (Finset.Icc 1 N) (fun n _ => by positivity)

end ResidueFieldAndPlaces

section AbscissaBound

lemma finset_prod_eq_one_on_divisors {ι : Type*} (T : Finset ι) (g : ι → ArithmeticFunction ℤ)
    {N : ℕ} (hg : ∀ i ∈ T, ∀ m, m ∣ N → g i m = (1 : ArithmeticFunction ℤ) m) :
    ∀ m, m ∣ N → (∏ i ∈ T, g i) m = (1 : ArithmeticFunction ℤ) m := by
  classical
  induction T using Finset.induction_on with
  | empty => intro m _; simp
  | insert a T ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, ← one_mul (1 : ArithmeticFunction ℤ),
      ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have h1 : x.1 ∣ N := dvd_trans ⟨x.2, hx.1.symm⟩ hm
    have h2 : x.2 ∣ N := dvd_trans ⟨x.1, by linarith [hx.1]⟩ hm
    rw [hg a (Finset.mem_insert_self _ _) x.1 h1,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) x.2 h2]

theorem abscissa_le_three_of_local_s3
    {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (hs3 : ∀ (v : HeightOneSpectrum (𝓞 K)) (N : ℕ),
      ∑ m ∈ Finset.Icc 1 N,
        (|((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) m| : ℝ) /
          (m : ℝ) ^ 3 ≤
        Real.exp (2 / (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) : ℝ) ^ 2))
    (hprod_bd : ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (N : ℕ),
      ∑ n ∈ Finset.Icc 1 N,
        (|(∏ v ∈ T, (E.baseChange (v.adicCompletion K)).localEulerFactor
            (v.adicCompletionIntegers K)) n| : ℝ) / (n : ℝ) ^ 3 ≤
        ∏ v ∈ T, ∑ m ∈ Finset.Icc 1 N,
          (|((E.baseChange (v.adicCompletion K)).localEulerFactor
              (v.adicCompletionIntegers K)) m| : ℝ) / (m : ℝ) ^ 3)
    (hsupp : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      ((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) m ≠ 0 →
        ∃ r : ℕ, m = (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) ^ r)
    (hone : ∀ (v : HeightOneSpectrum (𝓞 K)),
      ((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) 1 = 1) :
    LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3 : ℝ) : EReal) := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  have hf_supp : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      f v m ≠ 0 → ∃ r : ℕ, m = (Ideal.absNorm v.asIdeal) ^ r := by
    intro v m hm
    simpa [card_residueField_adicCompletionIntegers v] using hsupp v m hm
  have hf_tends : ∀ n : ℕ, ∀ᶠ v in cofinite, f v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun v => by simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · exact Eventually.of_forall fun v => by simpa [f] using hone v
      · refine Filter.mem_cofinite.mpr ((finite_heightOne_absNorm_le (K := K) n).subset ?_)
        intro v hv
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
        rw [ArithmeticFunction.one_apply_ne hn1.ne'] at hv
        obtain ⟨r, hr⟩ := hf_supp v n hv
        have hr0 : r ≠ 0 := by
          rintro rfl
          simp at hr
          omega
        exact hr ▸ Nat.le_self_pow hr0 _
  have hL_eq_prod : ∀ (N n : ℕ), n ∈ Finset.Icc 1 N →
      E.LFunction n = (∏ v ∈ (finite_heightOne_absNorm_le (K := K) N).toFinset, f v) n := by
    intro N n hn
    set S_N := (finite_heightOne_absNorm_le (K := K) N).toFinset
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf_tends n
    rw [Filter.eventually_atTop] at hev
    obtain ⟨s₀, hs₀⟩ := hev
    set s := s₀ ∪ S_N
    have hs_eq : (∏ v ∈ s, f v) n = E.LFunction n := hs₀ s Finset.subset_union_left
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, f v = (∏ v ∈ S_N, f v) * (∏ v ∈ s \ S_N, f v) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset Finset.subset_union_right]
    have hrest_one : ∀ v ∈ s \ S_N, ∀ m, m ∣ n → f v m = (1 : ArithmeticFunction ℤ) m := by
      intro v hv m hm
      have hv_gt : N < Ideal.absNorm v.asIdeal := by
        have h1 := (Finset.mem_sdiff.mp hv).2
        dsimp [S_N] at h1
        rw [Set.Finite.mem_toFinset] at h1
        exact Nat.lt_of_not_ge h1
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa [f] using hone v
      · rw [ArithmeticFunction.one_apply_ne hm1]
        by_contra hne
        obtain ⟨r, hr⟩ := hf_supp v m hne
        have hr0 : r ≠ 0 := by
          rintro rfl
          simp at hr
          exact hm1 hr
        have hm_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        have hm_le : m ≤ n := Nat.le_of_dvd hm_pos hm
        have hq_le : Ideal.absNorm v.asIdeal ≤ m := hr ▸ Nat.le_self_pow hr0 _
        omega
    rw [hsplit, ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (∏ v ∈ S_N, f v) x.1 * (∏ v ∈ s \ S_N, f v) x.2 =
        (∏ v ∈ S_N, f v) x.1 * (1 : ArithmeticFunction ℤ) x.2 := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have hx2 : x.2 ∣ n := ⟨x.1, by linarith [hx.1]⟩
      rw [finset_prod_eq_one_on_divisors (s \ S_N) f hrest_one x.2 hx2]
    rw [Finset.sum_congr rfl hterm, ← ArithmeticFunction.mul_apply, mul_one]
  set C : ℝ := Real.exp (2 * (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2)
  have hsum_range : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ ≤ C := by
    intro M
    have hsub : ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ ≤
        ∑ n ∈ Finset.Icc 1 M, (|E.LFunction n| : ℝ) / (n : ℝ) ^ 3 := by
      have hsub_set : Finset.range M ⊆ insert 0 (Finset.Icc 1 M) := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_insert, Finset.mem_Icc]
        omega
      calc ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖
          ≤ ∑ n ∈ insert 0 (Finset.Icc 1 M),
              ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_set (fun _ _ _ => norm_nonneg _)
        _ = ∑ n ∈ Finset.Icc 1 M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ := by
            rw [Finset.sum_insert (by simp)]
            simp [LSeries.term_zero]
        _ = ∑ n ∈ Finset.Icc 1 M, (|E.LFunction n| : ℝ) / (n : ℝ) ^ 3 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : n ≠ 0 := by
              have := (Finset.mem_Icc.mp hn).1
              omega
            rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_intCast,
              show (3 : ℂ) = ((3 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast, norm_pow,
              Complex.norm_natCast]
    set S_M := (finite_heightOne_absNorm_le (K := K) M).toFinset
    calc ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖
        ≤ ∑ n ∈ Finset.Icc 1 M, (|E.LFunction n| : ℝ) / (n : ℝ) ^ 3 := hsub
      _ = ∑ n ∈ Finset.Icc 1 M, (|(∏ v ∈ S_M, f v) n| : ℝ) / (n : ℝ) ^ 3 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hL_eq_prod M n hn]
      _ ≤ ∏ v ∈ S_M, ∑ m ∈ Finset.Icc 1 M, (|f v m| : ℝ) / (m : ℝ) ^ 3 := hprod_bd S_M M
      _ ≤ ∏ v ∈ S_M, Real.exp (2 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2) := by
          refine Finset.prod_le_prod (fun v _ => Finset.sum_nonneg fun m _ => by positivity)
            fun v _ => ?_
          simpa [card_residueField_adicCompletionIntegers v] using hs3 v M
      _ = Real.exp (∑ v ∈ S_M, 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2) :=
          (Real.exp_sum S_M _).symm
      _ ≤ C := by
          apply Real.exp_le_exp.mpr
          have hmul : ∑ v ∈ S_M, 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 =
              2 * ∑ v ∈ S_M, (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hmul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (sum_inv_absNorm_sq_le (K := K) M) (by norm_num)
  have hsummable : LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) :=
    (summable_of_sum_range_le (fun _ => norm_nonneg _) hsum_range).of_norm
  simpa using hsummable.abscissaOfAbsConv_le

end AbscissaBound

end GlobalS3Conv

theorem h2_proof :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H2 := by
  intro K _ _ _ E _
  have hle : LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3 : ℝ) : EReal) := by
    refine GlobalS3Conv.abscissa_le_three_of_local_s3 E ?_ ?_ ?_ ?_
    · intro v N
      have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
        GlobalS3Conv.finite_residueField_adicCompletionIntegers v
      simpa only [Int.cast_abs] using
        LocalEulerS3.localEulerFactor_s3_sum_le (v.adicCompletionIntegers K)
          (E.baseChange (v.adicCompletion K)) N
    · intro T N
      simpa only [Int.cast_abs] using
        LocalEulerS3.sum_Icc_finset_prod_div_cube_le T
          (fun v => (E.baseChange (v.adicCompletion K)).localEulerFactor
            (v.adicCompletionIntegers K)) N
    · intro v m hm
      have hq_gt1 : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
        rw [GlobalS3Conv.card_residueField_adicCompletionIntegers v]
        exact GlobalS3Conv.one_lt_absNorm_heightOne v
      by_contra h
      push Not at h
      apply hm
      rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq_gt1]
      exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => h r hr.symm)
    · intro v
      rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_one,
        WeierstrassCurve.localPowerSeries]
      have hconst : ((E.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K) : PowerSeries ℤ).constantCoeff = 1 := by
        unfold WeierstrassCurve.localPolynomial
        split_ifs <;> simp
      have hmul := PowerSeries.mul_invOfUnit (R := ℤ)
        ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K))
        (1 : ℤˣ) (by simpa using hconst)
      have hc := congrArg PowerSeries.constantCoeff hmul
      simp only [map_mul, hconst, one_mul, map_one] at hc
      exact hc
  exact lt_of_le_of_lt hle (EReal.coe_lt_top (3 : ℝ))
end Hyp2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R1.H1 :=
  OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.main Hyp1.h1_proof Hyp2.h2_proof
