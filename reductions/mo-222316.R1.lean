import OMAStatements.S_mo_222316

/-!
# Reduction of MathOverflow 222316 to the radially symmetric case and the non-radial open case

Credit: @bigdegenenergy

MathOverflow 222316 asks whether for smooth even convex functions `F, G : ℝⁿ → ℝ` with
`f = exp (-F)` and `g = exp (-G)`,
`(∫ ⟨∇f(x), x⟩ g(x) dx) * (∫ ⟨∇g(x), x⟩ f(x) dx) ≤ (∫ ⟨∇f(x), x⟩ ⟨∇g(x), x⟩ dx) * (∫ f(x) g(x) dx)`.

By integration by parts this inequality is equivalent to the functional B-conjecture at `t = 0`, an
open problem in convex geometry for general even log-concave densities in dimension `n ≥ 3`.

We decompose the problem into two independent, substantive hypotheses:
* `H1`: The radially symmetric (`O(n)`-invariant) special case where `F` and `G` depend only on the
  Euclidean norm `‖x‖` (which automatically covers all dimensions `n ≤ 1` by evenness, as well as
  radial log-concave measures in every dimension `n`).
* `H2`: The complementary open non-radial case in dimension `n ≥ 2`, reduced by `F ↔ G` symmetry
  and origin-shift scaling (`F 0 = 0`, `G 0 = 0`) to pairs where `F` is not radially symmetric.

The combination proof establishes three structural reductions:
1. Every even function on `ℝ⁰` or `ℝ¹` is radially symmetric (`even_radial_of_le_one`), so any
   violation of radial symmetry forces `2 ≤ n`.
2. Shifting `F` and `G` by `-F 0` and `-G 0` rescales `lc F` and `rad (lc F)` by `exp (F 0) > 0`
   and scales both sides of the inequality by `exp (2 * (F 0 + G 0)) > 0`.
3. The correlation inequality is symmetric under swapping `F` and `G`, so if at least one of `F, G`
   is non-radial we may assume without loss of generality that `F` is non-radial.
-/

namespace OMA.R_mo_222316_R1

/-- Special case (`O(n)`-invariant / radially symmetric potentials): the correlation inequality
holds whenever both `F` and `G` depend only on `‖x‖`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F G : OMA.S_mo_222316.E n → ℝ),
    ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
    (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
    ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
    (∀ x y, ‖x‖ = ‖y‖ → F x = F y) →
    (∀ x y, ‖x‖ = ‖y‖ → G x = G y) →
    MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) →
    MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) →
    MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) →
    MeasureTheory.Integrable
      (fun x =>
        OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) →
    (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) *
        (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) ≤
      (∫ x,
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) *
        ∫ x, OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x

/-- Complementary open remainder: the correlation inequality in dimension `n ≥ 2` for origin-shifted
potentials (`F 0 = 0`, `G 0 = 0`) where `F` is not radially symmetric. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (F G : OMA.S_mo_222316.E n → ℝ),
      ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
      (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      F 0 = 0 → G 0 = 0 →
      (∃ x y, ‖x‖ = ‖y‖ ∧ F x ≠ F y) →
      MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) →
      MeasureTheory.Integrable
        (fun x =>
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) →
      (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) *
          (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) ≤
        (∫ x,
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
              OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) *
          ∫ x, OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x

/-- In dimension `n ≤ 1`, every even function on `ℝⁿ` is radially symmetric. -/
lemma even_radial_of_le_one {n : ℕ} (hn : n ≤ 1) {F : OMA.S_mo_222316.E n → ℝ}
    (hEven : ∀ x, F (-x) = F x) : ∀ x y, ‖x‖ = ‖y‖ → F x = F y := by
  intro x y hnorm
  interval_cases n
  · have hxy : x = y := by
      ext i
      exact Fin.elim0 i
    rw [hxy]
  · have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [hnorm]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, Fin.sum_univ_one] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
    · congr 1
      ext i
      fin_cases i
      exact h0
    · have hxy : x = -y := by
        ext i
        fin_cases i
        exact h0
      rw [hxy, hEven]

/-- Shifting `F` by a constant `-c` rescales `lc F` by `exp c`. -/
lemma lc_sub_const {n : ℕ} (F : OMA.S_mo_222316.E n → ℝ) (c : ℝ) :
    OMA.S_mo_222316.lc (fun x => F x - c) = fun x => Real.exp c * OMA.S_mo_222316.lc F x := by
  ext x
  simp only [OMA.S_mo_222316.lc]
  rw [neg_sub, sub_eq_add_neg, Real.exp_add]

/-- Shifting `F` by a constant `-c` rescales `rad (lc F)` by `exp c`. -/
lemma rad_lc_sub_const {n : ℕ} (F : OMA.S_mo_222316.E n → ℝ) (c : ℝ) (x : OMA.S_mo_222316.E n) :
    OMA.S_mo_222316.rad (OMA.S_mo_222316.lc (fun y => F y - c)) x =
      Real.exp c * OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x := by
  have hlc : OMA.S_mo_222316.lc (fun y => F y - c) = Real.exp c • OMA.S_mo_222316.lc F := by
    ext y
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun (lc_sub_const F c) y
  rw [OMA.S_mo_222316.rad, OMA.S_mo_222316.rad, hlc, inner_gradient_left, inner_gradient_left,
    fderiv_const_smul_field]
  rfl

/-- Origin-shift reduction: `H2` implies the correlation inequality for any `n ≥ 2` and smooth even
convex `F, G` where `F` is non-radial, without assuming `F 0 = 0` or `G 0 = 0`. -/
lemma nonradial_left_of_H2 (h2 : H2) {n : ℕ} (hn : 2 ≤ n)
    (F G : OMA.S_mo_222316.E n → ℝ)
    (hCF : ConvexOn ℝ Set.univ F) (hCG : ConvexOn ℝ Set.univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hSF : ContDiff ℝ (⊤ : ℕ∞) F) (hSG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hNR : ∃ x y, ‖x‖ = ‖y‖ ∧ F x ≠ F y)
    (hI1 : MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x))
    (hI2 : MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x))
    (hI3 : MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x))
    (hI4 : MeasureTheory.Integrable
      (fun x =>
        OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x)) :
    (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) *
        (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) ≤
      (∫ x,
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) *
        ∫ x, OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x := by
  have hCF' : ConvexOn ℝ Set.univ (fun x => F x - F 0) :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab => by
      have h := hCF.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢
      have h0 : a * F 0 + b * F 0 = F 0 := by linear_combination F 0 * hab
      linarith⟩
  have hCG' : ConvexOn ℝ Set.univ (fun x => G x - G 0) :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab => by
      have h := hCG.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢
      have h0 : a * G 0 + b * G 0 = G 0 := by linear_combination G 0 * hab
      linarith⟩
  have hEF' : ∀ x, F (-x) - F 0 = F x - F 0 := fun x => by rw [hEF]
  have hEG' : ∀ x, G (-x) - G 0 = G x - G 0 := fun x => by rw [hEG]
  have hSF' : ContDiff ℝ (⊤ : ℕ∞) (fun x => F x - F 0) := hSF.sub contDiff_const
  have hSG' : ContDiff ℝ (⊤ : ℕ∞) (fun x => G x - G 0) := hSG.sub contDiff_const
  have hNR' : ∃ x y, ‖x‖ = ‖y‖ ∧ F x - F 0 ≠ F y - F 0 := by
    rcases hNR with ⟨x, y, hxy, hne⟩
    exact ⟨x, y, hxy, fun h => hne (by linarith)⟩
  have hEq1 : (fun x =>
      OMA.S_mo_222316.lc (fun y => F y - F 0) x *
        OMA.S_mo_222316.lc (fun y => G y - G 0) x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) *
        (OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) := by
    ext x
    rw [congr_fun (lc_sub_const F (F 0)) x, congr_fun (lc_sub_const G (G 0)) x]
    ring
  have hEq2 : (fun x =>
      OMA.S_mo_222316.rad (OMA.S_mo_222316.lc (fun y => F y - F 0)) x *
        OMA.S_mo_222316.lc (fun y => G y - G 0) x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) *
        (OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) := by
    ext x
    rw [rad_lc_sub_const F (F 0) x, congr_fun (lc_sub_const G (G 0)) x]
    ring
  have hEq3 : (fun x =>
      OMA.S_mo_222316.rad (OMA.S_mo_222316.lc (fun y => G y - G 0)) x *
        OMA.S_mo_222316.lc (fun y => F y - F 0) x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) *
        (OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) := by
    ext x
    rw [rad_lc_sub_const G (G 0) x, congr_fun (lc_sub_const F (F 0)) x]
    ring
  have hEq4 : (fun x =>
      OMA.S_mo_222316.rad (OMA.S_mo_222316.lc (fun y => F y - F 0)) x *
        OMA.S_mo_222316.rad (OMA.S_mo_222316.lc (fun y => G y - G 0)) x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) *
        (OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) := by
    ext x
    rw [rad_lc_sub_const F (F 0) x, rad_lc_sub_const G (G 0) x]
    ring
  have hScaled := h2 n hn (fun x => F x - F 0) (fun x => G x - G 0)
    hCF' hCG' hEF' hEG' hSF' hSG' (sub_self (F 0)) (sub_self (G 0)) hNR'
    (hEq1 ▸ hI1.const_mul _) (hEq2 ▸ hI2.const_mul _)
    (hEq3 ▸ hI3.const_mul _) (hEq4 ▸ hI4.const_mul _)
  rw [hEq2, hEq3, hEq4, hEq1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hScaled
  have hPos : 0 < (Real.exp (F 0) * Real.exp (G 0)) * (Real.exp (F 0) * Real.exp (G 0)) := by
    positivity
  have hScaled' :
      ((Real.exp (F 0) * Real.exp (G 0)) * (Real.exp (F 0) * Real.exp (G 0))) *
        ((∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) *
          (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x)) ≤
      ((Real.exp (F 0) * Real.exp (G 0)) * (Real.exp (F 0) * Real.exp (G 0))) *
        ((∫ x,
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
              OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) *
          ∫ x, OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) := by
    linarith
  exact le_of_mul_le_mul_left hScaled' hPos

theorem main : H1 → H2 → type_of% @OMA.S_mo_222316.main := by
  intro h1 h2 n F G hCF hCG hEF hEG hSF hSG hI1 hI2 hI3 hI4
  by_cases hRadF : ∀ x y, ‖x‖ = ‖y‖ → F x = F y
  · by_cases hRadG : ∀ x y, ‖x‖ = ‖y‖ → G x = G y
    · exact h1 n F G hCF hCG hEF hEG hSF hSG hRadF hRadG hI1 hI2 hI3 hI4
    · push Not at hRadG
      have hn : 2 ≤ n := by
        by_contra hlt
        have hle : n ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
        rcases hRadG with ⟨x, y, hxy, hne⟩
        exact hne (even_radial_of_le_one hle hEG x y hxy)
      have hI1' : MeasureTheory.Integrable
          (fun x => OMA.S_mo_222316.lc G x * OMA.S_mo_222316.lc F x) := by
        simpa only [mul_comm] using hI1
      have hI4' : MeasureTheory.Integrable
          (fun x =>
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x *
              OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x) := by
        simpa only [mul_comm] using hI4
      have hSymm := nonradial_left_of_H2 h2 hn G F hCG hCF hEG hEF hSG hSF hRadG hI1' hI3 hI2 hI4'
      have hComm1 :
          (∫ x, OMA.S_mo_222316.lc G x * OMA.S_mo_222316.lc F x) =
            ∫ x, OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x := by
        congr 1 with x
        ring
      have hComm4 :
          (∫ x,
              OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x *
                OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x) =
            ∫ x,
              OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
                OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x := by
        congr 1 with x
        ring
      rw [hComm1, hComm4] at hSymm
      linarith
  · push Not at hRadF
    have hn : 2 ≤ n := by
      by_contra hlt
      have hle : n ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
      rcases hRadF with ⟨x, y, hxy, hne⟩
      exact hne (even_radial_of_le_one hle hEF x y hxy)
    exact nonradial_left_of_H2 h2 hn F G hCF hCG hEF hEG hSF hSG hRadF hI1 hI2 hI3 hI4

end OMA.R_mo_222316_R1
