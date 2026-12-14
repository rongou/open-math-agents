import OMAReductions.R_oeis_a234800_R1
import Mathlib

/-!
# Proof of `oeis-a234800.R1.H2`

We prove both unconditional analytic bounds on `riemannZeta` required by `oeis-a234800.R1.H2`:
1. Polynomial growth `‖riemannZeta s‖ ≤ C * |s.im| ^ 1` on `Re s ≥ 1/2, |Im s| ≥ 2`, via
   one-step Euler-Maclaurin analytic continuation on `{s | 1/4 < s.re} \ {1}` using a uniformly
   convergent series of elementary terms bounded by unit-interval integrals.
2. Two-sided functional-equation symmetry `‖riemannZeta (1 - s)‖ = Θ(|s.im| ^ (s.re - 1/2) * ‖riemannZeta s‖)`
   on `1/2 ≤ s.re ≤ 1, 2 ≤ |s.im|`, via `riemannZeta_one_sub`, Euler's reflection formula at
   `1/2 + i t`, and an exact telescoping mean-value estimate on `Complex.GammaSeq`.
-/

namespace OMA.Proof_oeis_a234800_R1_H2

open Complex Filter Metric Set Topology
open scoped BigOperators Real Nat

-- ### Part 1: Euler-Maclaurin analytic continuation and polynomial growth

private noncomputable def J (m : ℕ) (s : ℂ) : ℂ :=
  ((((m + 2 : ℝ) : ℂ) ^ (1 - s) - ((m + 1 : ℝ) : ℂ) ^ (1 - s)) / (1 - s)) +
    ((m + 1 : ℝ) : ℂ) * ((((m + 2 : ℝ) : ℂ) ^ (-s) - ((m + 1 : ℝ) : ℂ) ^ (-s)) / s)

private def stripV : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re} \ {1}

private lemma isOpen_stripV : IsOpen stripV :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

private lemma isPreconnected_stripV : IsPreconnected stripV := by
  let V₁ : Set ℂ := {s : ℂ | (1 : ℝ) < s.re}
  let V₂ : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re ∧ 0 < s.im}
  let V₃ : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re ∧ s.im < 0}
  let V₄ : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re ∧ s.re < 1}
  have h1 : IsPreconnected V₁ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    change (1 : ℝ) < (a • x + b • y).re
    simp only [add_re, smul_re, smul_eq_mul]
    have hx' : (1 : ℝ) < x.re := hx
    have hy' : (1 : ℝ) < y.re := hy
    rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h2 : IsPreconnected V₂ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    obtain ⟨hx1, hx2⟩ : (1 / 4 : ℝ) < x.re ∧ 0 < x.im := hx
    obtain ⟨hy1, hy2⟩ : (1 / 4 : ℝ) < y.re ∧ 0 < y.im := hy
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) < (a • x + b • y).re
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
    · change 0 < (a • x + b • y).im
      simp only [add_im, smul_im, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h3 : IsPreconnected V₃ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    obtain ⟨hx1, hx2⟩ : (1 / 4 : ℝ) < x.re ∧ x.im < 0 := hx
    obtain ⟨hy1, hy2⟩ : (1 / 4 : ℝ) < y.re ∧ y.im < 0 := hy
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) < (a • x + b • y).re
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
    · change (a • x + b • y).im < 0
      simp only [add_im, smul_im, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h4 : IsPreconnected V₄ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    obtain ⟨hx1, hx2⟩ : (1 / 4 : ℝ) < x.re ∧ x.re < 1 := hx
    obtain ⟨hy1, hy2⟩ : (1 / 4 : ℝ) < y.re ∧ y.re < 1 := hy
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) < (a • x + b • y).re
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
    · change (a • x + b • y).re < 1
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h12 : IsPreconnected (V₁ ∪ V₂) :=
    h1.union (2 + I) (by simp [V₁]) (by simp [V₂]; norm_num) h2
  have h123 : IsPreconnected ((V₁ ∪ V₂) ∪ V₃) :=
    h12.union (2 - I) (Or.inl (by simp [V₁])) (by simp [V₃]; norm_num) h3
  have h1234 : IsPreconnected (((V₁ ∪ V₂) ∪ V₃) ∪ V₄) :=
    h123.union ((1 / 2 : ℂ) + I)
      (Or.inl (Or.inr (by simp [V₂]; norm_num)))
      (by simp [V₄]; norm_num) h4
  have heq : stripV = (((V₁ ∪ V₂) ∪ V₃) ∪ V₄) := by
    ext s
    simp only [stripV, V₁, V₂, V₃, V₄, Set.mem_sdiff, Set.mem_setOf_eq, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · have him : s.im ≠ 0 := by
          intro h0; apply hne; apply Complex.ext <;> simp [heq1, h0]
        rcases lt_or_gt_of_ne him with hneg | hpos
        · exact Or.inl (Or.inr ⟨hre, hneg⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hpos⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
    · rintro (((hgt | ⟨hre, hpos⟩) | ⟨hre, hneg⟩) | ⟨hre, hlt⟩)
      · exact ⟨by linarith, fun h => by subst h; simp at hgt⟩
      · exact ⟨hre, fun h => by subst h; simp at hpos⟩
      · exact ⟨hre, fun h => by subst h; simp at hneg⟩
      · exact ⟨hre, fun h => by subst h; simp at hlt⟩
  rw [heq]
  exact h1234

private lemma mem_stripV_ne_zero {s : ℂ} (hs : s ∈ stripV) : s ≠ 0 := by
  intro h; subst h; have := hs.1; simp at this; norm_num at this

private lemma mem_stripV_one_sub_ne_zero {s : ℂ} (hs : s ∈ stripV) : 1 - s ≠ 0 := by
  intro h; exact hs.2 (sub_eq_zero.mp h).symm

private lemma differentiableOn_J (m : ℕ) : DifferentiableOn ℂ (J m) stripV := by
  intro s hs
  have hs0 : s ≠ 0 := mem_stripV_ne_zero hs
  have hs1 : 1 - s ≠ 0 := mem_stripV_one_sub_ne_zero hs
  have hm1 : ((m + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (m + 1 : ℝ) ≠ 0 by positivity)
  have hm2 : ((m + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (m + 2 : ℝ) ≠ 0 by positivity)
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => ((m + 2 : ℝ) : ℂ) ^ (1 - w)) s :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hm2)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => ((m + 1 : ℝ) : ℂ) ^ (1 - w)) s :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hm1)
  have hd3 : DifferentiableAt ℂ (fun w : ℂ => ((m + 2 : ℝ) : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hm2)
  have hd4 : DifferentiableAt ℂ (fun w : ℂ => ((m + 1 : ℝ) : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hm1)
  have h1 : DifferentiableAt ℂ
      (fun w : ℂ => (((m + 2 : ℝ) : ℂ) ^ (1 - w) - ((m + 1 : ℝ) : ℂ) ^ (1 - w)) / (1 - w)) s :=
    (hd1.sub hd2).div ((differentiableAt_const 1).sub differentiableAt_id) hs1
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ => ((m + 1 : ℝ) : ℂ) * ((((m + 2 : ℝ) : ℂ) ^ (-w) - ((m + 1 : ℝ) : ℂ) ^ (-w)) / w)) s :=
    (differentiableAt_const _).mul ((hd3.sub hd4).div differentiableAt_id hs0)
  exact (h1.add h2).differentiableWithinAt

private lemma J_eq_integral (m : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : 1 - s ≠ 0) :
    J m s = ∫ u in (0 : ℝ)..(1 : ℝ),
      (u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
  let P : ℝ → ℂ := fun u =>
    (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (1 - s) / (1 - s) +
      ((m + 1 : ℝ) : ℂ) * ((((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) / s)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt P ((u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 < (m + 1 : ℝ) + u := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) m)]
    have hslit : (((m + 1 : ℝ) + u : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hpos)
    have hne : (((m + 1 : ℝ) + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hlin : HasDerivAt (fun x : ℝ => (m + 1 : ℝ) + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (m + 1 : ℝ)
    have hpow1 : HasDerivAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (1 - s))
        ((1 - s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ ((1 - s) - 1)) u := by
      have hc : HasDerivAt (fun z : ℂ => z ^ (1 - s))
          ((1 - s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ ((1 - s) - 1)) (((m + 1 : ℝ) + u : ℝ) : ℂ) := by
        simpa using (hasDerivAt_id (((m + 1 : ℝ) + u : ℝ) : ℂ)).cpow_const (c := 1 - s) hslit
      simpa [Function.comp_def] using hc.comp_ofReal.scomp u hlin
    have hpow2 : HasDerivAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-s))
        ((-s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)) u := by
      have hc : HasDerivAt (fun z : ℂ => z ^ (-s))
          ((-s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)) (((m + 1 : ℝ) + u : ℝ) : ℂ) := by
        simpa using (hasDerivAt_id (((m + 1 : ℝ) + u : ℝ) : ℂ)).cpow_const (c := -s) hslit
      simpa [Function.comp_def] using hc.comp_ofReal.scomp u hlin
    have ht1 : HasDerivAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s)) u := by
      have heq : ((1 - s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ ((1 - s) - 1)) / (1 - s) =
          (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) := by
        rw [show (1 - s) - 1 = -s by ring]; field_simp [hs1]
      rw [← heq]
      exact hpow1.div_const (1 - s)
    have ht2 : HasDerivAt
        (fun x : ℝ => ((m + 1 : ℝ) : ℂ) * ((((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-s) / s))
        (-((m + 1 : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))) u := by
      have heq : ((m + 1 : ℝ) : ℂ) * (((-s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)) / s) =
          -((m + 1 : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
        rw [show -s - 1 = -(s + 1) by ring]; field_simp [hs0]
      rw [← heq]
      exact (hpow2.div_const s).const_mul ((m + 1 : ℝ) : ℂ)
    have hsplit : (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) +
        (-((m + 1 : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))) =
        (u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
      have h1 : (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) =
          (((m + 1 : ℝ) + u : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
        conv_lhs => rw [show -s = 1 + (-(s + 1)) by ring]
        rw [Complex.cpow_add _ _ hne, Complex.cpow_one]
      rw [h1]
      push_cast
      ring
    rw [← hsplit]
    exact ht1.add ht2
  have hcont : ContinuousOn
      (fun u : ℝ => (u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)))
      (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 < (m + 1 : ℝ) + u := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) m)]
    have hslit : (((m + 1 : ℝ) + u : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hpos)
    have h1 : ContinuousAt (fun x : ℝ => (x : ℂ)) u := Complex.continuous_ofReal.continuousAt
    have hlin : HasDerivAt (fun x : ℝ => (m + 1 : ℝ) + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (m + 1 : ℝ)
    have h3 : ContinuousAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-(s + 1))) u :=
      (((hasDerivAt_id (((m + 1 : ℝ) + u : ℝ) : ℂ)).cpow_const (c := -(s + 1)) hslit).comp_ofReal.scomp u hlin).continuousAt
    exact (h1.mul h3).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  dsimp only [P, J]
  have hadd1 : (m + 1 : ℝ) + 1 = (m + 2 : ℝ) := by ring
  have hadd0 : (m + 1 : ℝ) + 0 = (m + 1 : ℝ) := by ring
  rw [hadd1, hadd0]
  ring

private lemma norm_J_le (m : ℕ) {s : ℂ} (hs : s ∈ stripV) :
    ‖J m s‖ ≤ ((m + 1 : ℝ) ^ (-(s.re + 1))) := by
  rw [J_eq_integral m (mem_stripV_ne_zero hs) (mem_stripV_one_sub_ne_zero hs)]
  have hle : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖(u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))‖ ≤ (m + 1 : ℝ) ^ (-(s.re + 1)) := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 < (m + 1 : ℝ) + u := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) m)]
    have hmpos : 0 < (m + 1 : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hs_re : (1 / 4 : ℝ) < s.re := hs.1
    have hneg : -(s.re + 1) ≤ 0 := by linarith
    have hrpow : ((m + 1 : ℝ) + u) ^ (-(s.re + 1)) ≤ (m + 1 : ℝ) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_nonpos hmpos (by linarith [hu.1]) hneg
    calc u * ((m + 1 : ℝ) + u) ^ (-(s.re + 1))
        ≤ 1 * ((m + 1 : ℝ) + u) ^ (-(s.re + 1)) :=
          mul_le_mul_of_nonneg_right hu.2 (Real.rpow_nonneg hpos.le _)
      _ = ((m + 1 : ℝ) + u) ^ (-(s.re + 1)) := one_mul _
      _ ≤ (m + 1 : ℝ) ^ (-(s.re + 1)) := hrpow
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa using h

private lemma norm_J_le_uniform (m : ℕ) {s : ℂ} (hs : s ∈ stripV) :
    ‖J m s‖ ≤ ((m + 1 : ℝ) ^ (-(5 / 4 : ℝ))) := by
  refine (norm_J_le m hs).trans ?_
  have hge : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs_re : (1 / 4 : ℝ) < s.re := hs.1
  exact Real.rpow_le_rpow_of_exponent_le hge (by linarith)

private lemma summable_rpow_neg_gt_one {p : ℝ} (hp : 1 < p) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have h2 := h1.comp_injective (Nat.succ_injective)
  refine h2.congr fun m => ?_
  simp only [Function.comp_def, Nat.cast_succ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]

private lemma differentiableOn_tsum_J :
    DifferentiableOn ℂ (fun s => ∑' m : ℕ, J m s) stripV :=
  differentiableOn_tsum_of_summable_norm (summable_rpow_neg_gt_one (by norm_num : (1 : ℝ) < 5 / 4))
    differentiableOn_J isOpen_stripV (fun m s hs => norm_J_le_uniform m hs)

private lemma partial_sum_J {s : ℂ} (hs0 : s ≠ 0) (hs1 : 1 - s ≠ 0) (N : ℕ) :
    s / (s - 1) - s * ∑ m ∈ Finset.range N, J m s =
      ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s +
        s / (s - 1) * ((N + 1 : ℝ) : ℂ) ^ (1 - s) -
        (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, Finset.sum_range_succ]
    have hne : s - 1 ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
    have hstep : -s * J N s =
        s / (s - 1) * (((N + 2 : ℝ) : ℂ) ^ (1 - s) - ((N + 1 : ℝ) : ℂ) ^ (1 - s)) +
          ((N + 1 : ℝ) : ℂ) * (((N + 1 : ℝ) : ℂ) ^ (-s) - ((N + 2 : ℝ) : ℂ) ^ (-s)) := by
      dsimp only [J]
      have hdiv : -s / (1 - s) = s / (s - 1) := by field_simp [hs1, hne]; ring
      field_simp [hs0, hs1, hne]
      ring
    have hinv : (1 : ℂ) / ((N + 1 : ℝ) : ℂ) ^ s = ((N + 1 : ℝ) : ℂ) ^ (-s) := by
      rw [Complex.cpow_neg, one_div]
    have hN1 : ((N + 1 : ℕ) : ℝ) + 1 = (N + 2 : ℝ) := by push_cast; ring
    have hN0 : ((N + 1 : ℕ) : ℂ) = ((N + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, hN1, hN0]
    have hNcast : ((N + 1 : ℝ) : ℂ) = (N : ℂ) + 1 := by push_cast; rfl
    rw [hNcast] at hstep ⊢
    linear_combination hstep

private lemma riemannZeta_eq_eulerMaclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * ∑' m : ℕ, J m s := by
  have hsV : s ∈ stripV := ⟨show (1 / 4 : ℝ) < s.re by linarith, fun h => by subst h; simp at hs⟩
  have hs0 : s ≠ 0 := mem_stripV_ne_zero hsV
  have hs1 : 1 - s ≠ 0 := mem_stripV_one_sub_ne_zero hsV
  have hsumJ : Summable (fun m : ℕ => J m s) :=
    Summable.of_norm_bounded (summable_rpow_neg_gt_one (by norm_num : (1 : ℝ) < 5 / 4))
      (fun m => norm_J_le_uniform m hsV)
  have hsumZ : Summable (fun m : ℕ => (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s) := by
    have h1 := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
    refine h1.congr fun m => ?_
    simp
  have hLHS : Tendsto (fun N : ℕ => s / (s - 1) - s * ∑ m ∈ Finset.range N, J m s)
      atTop (𝓝 (s / (s - 1) - s * ∑' m : ℕ, J m s)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hsumJ.hasSum.tendsto_sum_nat)
  have hZ : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have htsum_eq : (∑' m : ℕ, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s) =
        ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + 1) ^ s := by
      congr 1; ext m; push_cast; rfl
    rw [← htsum_eq]
    exact hsumZ.hasSum.tendsto_sum_nat
  have hpow0 : Tendsto (fun N : ℕ => ((N + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : (1 - s).re = 1 - s.re := by simp
    have hneg : 1 - s.re < 0 := by linarith
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine (h1.comp h2).congr fun N => ?_
      simp only [Function.comp_def]
      congr 1; ring
    refine hr.congr fun N => ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
  have htail : Tendsto (fun N : ℕ => (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine (h1.comp h2).congr fun N => ?_
      simp only [Function.comp_def]
      congr 1; ring
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hr
    rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    have hle : (N : ℝ) ≤ (N + 1 : ℝ) := by linarith
    calc (N : ℝ) * (N + 1 : ℝ) ^ (-s.re)
        ≤ (N + 1 : ℝ) * (N + 1 : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
      _ = (N + 1 : ℝ) ^ (1 + (-s.re)) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
      _ = (N + 1 : ℝ) ^ (1 - s.re) := by rw [sub_eq_add_neg]
  have hRHS : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s +
        s / (s - 1) * ((N + 1 : ℝ) : ℂ) ^ (1 - s) -
        (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    simpa using (hZ.add (tendsto_const_nhds.mul hpow0)).sub htail
  have hEq : (fun N : ℕ => s / (s - 1) - s * ∑ m ∈ Finset.range N, J m s) =
      (fun N : ℕ => ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s +
        s / (s - 1) * ((N + 1 : ℝ) : ℂ) ^ (1 - s) -
        (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s)) :=
    funext (partial_sum_J hs0 hs1)
  rw [hEq] at hLHS
  exact tendsto_nhds_unique hRHS hLHS

private lemma riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : s ∈ stripV) :
    riemannZeta s = s / (s - 1) - s * ∑' m : ℕ, J m s := by
  let G : ℂ → ℂ := fun w => w / (w - 1) - w * ∑' m : ℕ, J m w
  have hG_diff : DifferentiableOn ℂ G stripV := by
    have hdiv : DifferentiableOn ℂ (fun w : ℂ => w / (w - 1)) stripV :=
      differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const (1 : ℂ)))
        (fun w hw => sub_ne_zero.mpr hw.2)
    exact hdiv.sub (differentiableOn_id.mul differentiableOn_tsum_J)
  have hG_ana : AnalyticOnNhd ℂ G stripV := hG_diff.analyticOnNhd isOpen_stripV
  have hZ_ana : AnalyticOnNhd ℂ riemannZeta stripV :=
    analyticOn_riemannZeta.mono (fun w hw => hw.2)
  have h2mem : (2 : ℂ) ∈ stripV := ⟨by norm_num, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] G := by
    have hopen : IsOpen {w : ℂ | (1 : ℝ) < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact riemannZeta_eq_eulerMaclaurin_of_one_lt_re hw
  exact hZ_ana.eqOn_of_preconnected_of_eventuallyEq hG_ana isPreconnected_stripV h2mem hev hs

private lemma norm_riemannZeta_le_two_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hmaj : HasSum (fun n : ℕ =>
      if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) 2 := by
    have htele : HasSum (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      · intro k
        have : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by gcongr; norm_num
        linarith
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num]
    exact htele
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤
      if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn1 : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hn1, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hpow : ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) hs
      have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
          1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; push_cast; ring
      rw [hdiff]
      have hmul : ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [show ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]]
        gcongr; norm_num
      exact one_div_le_one_div_of_le (by positivity) (hmul.trans hpow)
  have hns : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) :=
    hmaj.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) :=
        Summable.tsum_le_tsum hle hns hmaj.summable
    _ = 2 := hmaj.tsum_eq

private lemma poly_growth_zeta :
    ∃ C > 0, ∃ A : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A := by
  let S0 : ℝ := ∑' m : ℕ, ((m + 1 : ℝ) ^ (-(3 / 2 : ℝ)))
  have hS0_sum : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_rpow_neg_gt_one (by norm_num : (1 : ℝ) < 3 / 2)
  have hS0_nonneg : 0 ≤ S0 := tsum_nonneg fun m => Real.rpow_nonneg (by positivity) _
  refine ⟨2 + 2 * S0, by linarith, 1, fun s hre him => ?_⟩
  rw [Real.rpow_one]
  by_cases hre2 : 2 ≤ s.re
  · have h2 := norm_riemannZeta_le_two_of_two_le_re hre2
    nlinarith
  · push Not at hre2
    have hsV : s ∈ stripV :=
      ⟨show (1 / 4 : ℝ) < s.re by linarith, fun h => by subst h; simp at him; norm_num at him⟩
    rw [riemannZeta_eq_eulerMaclaurin hsV]
    have hs1_norm : 2 ≤ ‖s - 1‖ := by
      have h1 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at h1
      exact him.trans h1
    have hs1_ne : s - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hs1_norm; linarith
    have hfrac : ‖s / (s - 1)‖ ≤ 3 / 2 := by
      have heq : s / (s - 1) = 1 + 1 / (s - 1) := by field_simp [hs1_ne]; ring
      rw [heq]
      calc ‖(1 : ℂ) + 1 / (s - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
        _ = 1 + 1 / ‖s - 1‖ := by simp
        _ ≤ 1 + 1 / 2 := by gcongr
        _ = 3 / 2 := by norm_num
    have hs_norm : ‖s‖ ≤ 2 * |s.im| := by
      have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have h2 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have htsum_norm : ‖∑' m : ℕ, J m s‖ ≤ S0 := by
      have hle : ∀ m : ℕ, ‖J m s‖ ≤ (m + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := fun m =>
        (norm_J_le m hsV).trans (Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
      have hns : Summable (fun m : ℕ => ‖J m s‖) :=
        hS0_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hle hns hS0_sum)
    calc ‖s / (s - 1) - s * ∑' m : ℕ, J m s‖
        ≤ ‖s / (s - 1)‖ + ‖s * ∑' m : ℕ, J m s‖ := norm_sub_le _ _
      _ = ‖s / (s - 1)‖ + ‖s‖ * ‖∑' m : ℕ, J m s‖ := by rw [norm_mul]
      _ ≤ 3 / 2 + (2 * |s.im|) * S0 := by gcongr
      _ ≤ (2 + 2 * S0) * |s.im| := by nlinarith

-- ### Part 2: Two-sided functional-equation symmetry via GammaSeq and reflection

private lemma norm_cos_pi_div_two_bounds {s : ℂ} (ht : 2 ≤ s.im) :
    (1 / 4 : ℝ) * Real.exp (Real.pi * s.im / 2) ≤ ‖Complex.cos (Real.pi * s / 2)‖ ∧
      ‖Complex.cos (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * s.im / 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdef : Complex.cos (Real.pi * s / 2) =
      (Complex.exp (Real.pi * s / 2 * I) + Complex.exp (-(Real.pi * s / 2 * I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hre1 : (Real.pi * s / 2 * I).re = -(Real.pi * s.im / 2) := by
    simp [mul_re, div_ofNat_re]
  have hre2 : (-(Real.pi * s / 2 * I)).re = Real.pi * s.im / 2 := by
    rw [neg_re, hre1]; ring
  have hn1 : ‖Complex.exp (Real.pi * s / 2 * I)‖ = Real.exp (-(Real.pi * s.im / 2)) := by
    rw [Complex.norm_exp, hre1]
  have hn2 : ‖Complex.exp (-(Real.pi * s / 2 * I))‖ = Real.exp (Real.pi * s.im / 2) := by
    rw [Complex.norm_exp, hre2]
  have hratio : Real.exp (-(Real.pi * s.im / 2)) ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * s.im / 2) := by
    have hgt : (2 : ℝ) ≤ Real.exp (Real.pi * s.im) := by
      have h1 : Real.pi * s.im + 1 ≤ Real.exp (Real.pi * s.im) :=
        Real.add_one_le_exp _
      nlinarith
    have hmul : Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im) =
        Real.exp (Real.pi * s.im / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-(Real.pi * s.im / 2))]
  rw [hdef, norm_div, Complex.norm_ofNat]
  constructor
  · have htri : ‖Complex.exp (-(Real.pi * s / 2 * I))‖ - ‖Complex.exp (Real.pi * s / 2 * I)‖ ≤
        ‖Complex.exp (Real.pi * s / 2 * I) + Complex.exp (-(Real.pi * s / 2 * I))‖ := by
      have := norm_sub_norm_le (Complex.exp (-(Real.pi * s / 2 * I)))
        (-Complex.exp (Real.pi * s / 2 * I))
      simpa [add_comm, sub_neg_eq_add] using this
    rw [hn1, hn2] at htri
    linarith
  · have htri := norm_add_le (Complex.exp (Real.pi * s / 2 * I))
      (Complex.exp (-(Real.pi * s / 2 * I)))
    rw [hn1, hn2] at htri
    linarith [Real.exp_pos (Real.pi * s.im / 2)]

private lemma norm_Gamma_half_bounds {t : ℝ} (ht : 2 ≤ t) :
    Real.sqrt Real.pi * Real.exp (-(Real.pi * t / 2)) ≤ ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ∧
      ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ≤
        Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * t / 2)) := by
  let w : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1w : 1 - w = starRingEnd ℂ w := by
    apply Complex.ext
    · simp [w]; norm_num
    · simp [w]
  have href := Complex.Gamma_mul_Gamma_one_sub w
  rw [h1w, Complex.Gamma_conj] at href
  have hsq : ‖Complex.Gamma w‖ ^ 2 = Real.pi / ‖Complex.sin (Real.pi * w)‖ := by
    have hnorm := congrArg norm href
    simp only [norm_mul, Complex.norm_conj, norm_div, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, ← sq] at hnorm
    exact hnorm
  have hsin : Complex.sin (Real.pi * w) = Complex.cos ((Real.pi * t : ℝ) * I) := by
    have harg : (Real.pi : ℂ) * w = ((Real.pi * t : ℝ) : ℂ) * I + Real.pi / 2 := by
      dsimp [w]; push_cast; ring
    rw [harg, Complex.sin_add_pi_div_two]
  have hsin_norm_lo : (1 / 2 : ℝ) * Real.exp (Real.pi * t) ≤ ‖Complex.sin (Real.pi * w)‖ := by
    rw [hsin, Complex.cos]
    have h1 : ((Real.pi * t : ℝ) : ℂ) * I * I = -((Real.pi * t : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    have h2 : -(((Real.pi * t : ℝ) : ℂ) * I) * I = ((Real.pi * t : ℝ) : ℂ) := by
      rw [neg_mul, h1, neg_neg]
    rw [h1, h2]
    have hpos_sum : (((Real.exp (-(Real.pi * t)) + Real.exp (Real.pi * t)) / 2 : ℝ) : ℂ) =
        (Complex.exp (-((Real.pi * t : ℝ) : ℂ)) + Complex.exp ((Real.pi * t : ℝ) : ℂ)) / 2 := by
      push_cast; rfl
    rw [← hpos_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.exp_pos (-(Real.pi * t))]
  have hsin_norm_hi : ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * t) := by
    rw [hsin, Complex.cos]
    have h1 : ((Real.pi * t : ℝ) : ℂ) * I * I = -((Real.pi * t : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    have h2 : -(((Real.pi * t : ℝ) : ℂ) * I) * I = ((Real.pi * t : ℝ) : ℂ) := by
      rw [neg_mul, h1, neg_neg]
    rw [h1, h2]
    have hpos_sum : (((Real.exp (-(Real.pi * t)) + Real.exp (Real.pi * t)) / 2 : ℝ) : ℂ) =
        (Complex.exp (-((Real.pi * t : ℝ) : ℂ)) + Complex.exp ((Real.pi * t : ℝ) : ℂ)) / 2 := by
      push_cast; rfl
    rw [← hpos_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : Real.exp (-(Real.pi * t)) ≤ Real.exp (Real.pi * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hsin_pos : 0 < ‖Complex.sin (Real.pi * w)‖ := lt_of_lt_of_le (by positivity) hsin_norm_lo
  have hsq_lo : Real.pi * Real.exp (-(Real.pi * t)) ≤ ‖Complex.Gamma w‖ ^ 2 := by
    rw [hsq, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le hsin_pos hsin_norm_hi
  have hsq_hi : ‖Complex.Gamma w‖ ^ 2 ≤ 2 * Real.pi * Real.exp (-(Real.pi * t)) := by
    rw [hsq]
    have h1 : Real.pi / ‖Complex.sin (Real.pi * w)‖ ≤ Real.pi / ((1 / 2 : ℝ) * Real.exp (Real.pi * t)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin_norm_lo
    refine h1.trans_eq ?_
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos (Real.pi * t)).ne']
  have hexp_sq : Real.exp (-(Real.pi * t)) = (Real.exp (-(Real.pi * t / 2))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  constructor
  · have h := Real.sqrt_le_sqrt hsq_lo
    rw [Real.sqrt_sq (norm_nonneg _), hexp_sq, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (Real.exp_pos _).le] at h
    exact h
  · have h := Real.sqrt_le_sqrt hsq_hi
    rw [Real.sqrt_sq (norm_nonneg _), hexp_sq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Real.exp_pos _).le] at h
    exact h

private lemma norm_GammaSeq_sq {z : ℂ} {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq z n‖ ^ 2 =
      (n : ℝ) ^ (2 * z.re) * (n ! : ℝ) ^ 2 /
        ∏ k ∈ Finset.range (n + 1), ((z.re + k) ^ 2 + z.im ^ 2) := by
  rw [Complex.GammaSeq, norm_div, norm_mul, div_pow, mul_pow]
  have h1 : ‖(n : ℂ) ^ z‖ ^ 2 = (n : ℝ) ^ (2 * z.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have h2 : ‖(n ! : ℂ)‖ ^ 2 = (n ! : ℝ) ^ 2 := by
    rw [Complex.norm_natCast]
  have h3 : ‖∏ j ∈ Finset.range (n + 1), (z + j)‖ ^ 2 =
      ∏ k ∈ Finset.range (n + 1), ((z.re + k) ^ 2 + z.im ^ 2) := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [h1, h2, h3]

private noncomputable def logSq (t x : ℝ) : ℝ := Real.log (x ^ 2 + t ^ 2)
private noncomputable def derivLogSq (t x : ℝ) : ℝ := 2 * x / (x ^ 2 + t ^ 2)

private lemma hasDerivAt_logSq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (logSq t) (derivLogSq t x) x := by
  have hpos : x ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (t ^ 2))
  change HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + t ^ 2)) (2 * x / (x ^ 2 + t ^ 2)) x
  exact hd.log hpos

private lemma derivLogSq_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ derivLogSq t x := by
  dsimp [derivLogSq]; positivity

private lemma derivLogSq_le_inv {t x : ℝ} (ht : 0 < t) (_hx : 0 ≤ x) :
    derivLogSq t x ≤ 1 / t := by
  dsimp [derivLogSq]
  rw [div_le_div_iff₀ (by positivity) ht]
  nlinarith [sq_nonneg (x - t)]

private lemma derivLogSq_mono {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    derivLogSq t a ≤ derivLogSq t b := by
  dsimp [derivLogSq]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : a * b ≤ t ^ 2 := by nlinarith
  nlinarith

private lemma derivLogSq_anti {t a b : ℝ} (ht : 0 < t) (ha : t ≤ a) (hab : a ≤ b) :
    derivLogSq t b ≤ derivLogSq t a := by
  dsimp [derivLogSq]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : t ^ 2 ≤ a * b := by nlinarith
  nlinarith

private lemma abs_sum_logSq_diff_le {σ t : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) (ht : 2 ≤ t) (N : ℕ) :
    |(∑ k ∈ Finset.range N, (logSq t (k + σ) - logSq t (k + 1 / 2))) -
      (σ - 1 / 2) * (logSq t N - logSq t 0)| ≤ (σ - 1 / 2) * (3 / t) := by
  have ht0 : 0 < t := by linarith
  have htele : logSq t N - logSq t 0 = ∑ k ∈ Finset.range N, (logSq t (k + 1) - logSq t k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast; ring
  rw [htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let m : ℕ := Nat.floor t
  let B : ℕ → ℝ := fun k =>
    if k < m then derivLogSq t (k + 1) - derivLogSq t k
    else if k = m then 1 / t
    else derivLogSq t k - derivLogSq t (k + 1)
  have hterm : ∀ k : ℕ,
      |(logSq t (k + σ) - logSq t (k + 1 / 2)) - (σ - 1 / 2) * (logSq t (k + 1) - logSq t k)| ≤
        (σ - 1 / 2) * B k := by
    intro k
    rcases eq_or_lt_of_le hσ1 with rfl | hσlt
    · simp
    · obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope (logSq t) (derivLogSq t)
        (by linarith : (k : ℝ) + 1 / 2 < (k : ℝ) + σ)
        (fun x _ => (hasDerivAt_logSq ht0 x).continuousAt.continuousWithinAt)
        (fun x _ => hasDerivAt_logSq ht0 x)
      obtain ⟨v, hv, hdv⟩ := exists_hasDerivAt_eq_slope (logSq t) (derivLogSq t)
        (by linarith : (k : ℝ) < (k : ℝ) + 1)
        (fun x _ => (hasDerivAt_logSq ht0 x).continuousAt.continuousWithinAt)
        (fun x _ => hasDerivAt_logSq ht0 x)
      have h1 : logSq t (k + σ) - logSq t (k + 1 / 2) = (σ - 1 / 2) * derivLogSq t u := by
        have hsub : ((k : ℝ) + σ) - ((k : ℝ) + 1 / 2) = σ - 1 / 2 := by ring
        rw [hsub] at hdu
        have hne : σ - 1 / 2 ≠ 0 := by linarith
        have hdu' := (eq_div_iff hne).mp hdu
        linarith
      have h2 : logSq t (k + 1) - logSq t k = derivLogSq t v := by
        have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
        rw [hsub, div_one] at hdv
        exact hdv.symm
      rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < σ - 1 / 2)]
      gcongr
      have hu_lo : (k : ℝ) ≤ u := by linarith [hu.1]
      have hu_hi : u ≤ (k : ℝ) + 1 := by linarith [hu.2]
      have hv_lo : (k : ℝ) ≤ v := hv.1.le
      have hv_hi : v ≤ (k : ℝ) + 1 := hv.2.le
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp only [B]
      by_cases hkm : k < m
      · rw [if_pos hkm]
        have hk1t : (k : ℝ) + 1 ≤ t := by
          have : (k + 1 : ℕ) ≤ m := hkm
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le ht0.le) |> fun h => by
            simpa [Nat.cast_add] using h
        have hulo : derivLogSq t k ≤ derivLogSq t u :=
          derivLogSq_mono ht0 hk0 hu_lo (hu_hi.trans hk1t)
        have huhi : derivLogSq t u ≤ derivLogSq t (k + 1) :=
          derivLogSq_mono ht0 (by linarith) hu_hi hk1t
        have hvlo : derivLogSq t k ≤ derivLogSq t v :=
          derivLogSq_mono ht0 hk0 hv_lo (hv_hi.trans hk1t)
        have hvhi : derivLogSq t v ≤ derivLogSq t (k + 1) :=
          derivLogSq_mono ht0 (by linarith) hv_hi hk1t
        rw [abs_le]; constructor <;> linarith
      · rw [if_neg hkm]
        by_cases hkeq : k = m
        · rw [if_pos hkeq]
          have h1u := derivLogSq_nonneg ht0 (show (0 : ℝ) ≤ u by linarith)
          have h2u := derivLogSq_le_inv ht0 (show (0 : ℝ) ≤ u by linarith)
          have h1v := derivLogSq_nonneg ht0 (show (0 : ℝ) ≤ v by linarith)
          have h2v := derivLogSq_le_inv ht0 (show (0 : ℝ) ≤ v by linarith)
          rw [abs_le]; constructor <;> linarith
        · rw [if_neg hkeq]
          have htk : t ≤ (k : ℝ) := by
            have hlt : m < k := by omega
            have h1 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
            have h2 : (m + 1 : ℕ) ≤ k := hlt
            have h3 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
            linarith
          have hulo : derivLogSq t (k + 1) ≤ derivLogSq t u :=
            derivLogSq_anti ht0 (htk.trans hu_lo) hu_hi
          have huhi : derivLogSq t u ≤ derivLogSq t k :=
            derivLogSq_anti ht0 htk hu_lo
          have hvlo : derivLogSq t (k + 1) ≤ derivLogSq t v :=
            derivLogSq_anti ht0 (htk.trans hv_lo) hv_hi
          have hvhi : derivLogSq t v ≤ derivLogSq t k :=
            derivLogSq_anti ht0 htk hv_lo
          rw [abs_le]; constructor <;> linarith
  have hsumB : ∑ k ∈ Finset.range N, B k ≤ 3 / t := by
    have hformula : ∀ n : ℕ, ∑ k ∈ Finset.range n, B k =
        if n ≤ m then derivLogSq t n
        else derivLogSq t m + 1 / t + (derivLogSq t (m + 1) - derivLogSq t n) := by
      intro n
      induction n with
      | zero =>
        simp [derivLogSq]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hnm : n < m
        · have hle1 : n ≤ m := hnm.le
          have hle2 : n + 1 ≤ m := hnm
          rw [if_pos hle1, if_pos hle2]
          dsimp only [B]; rw [if_pos hnm]; push_cast; ring
        · by_cases hneq : n = m
          · rw [hneq]
            have hle1 : m ≤ m := le_rfl
            have hle2 : ¬ (m + 1 ≤ m) := by omega
            rw [if_pos hle1, if_neg hle2]
            dsimp only [B]; rw [if_neg (lt_irrefl m), if_pos rfl]; push_cast; ring
          · have hle1 : ¬ (n ≤ m) := by omega
            have hle2 : ¬ (n + 1 ≤ m) := by omega
            rw [if_neg hle1, if_neg hle2]
            dsimp only [B]; rw [if_neg hnm, if_neg hneq]; push_cast; ring
    have h3t : 3 / t = 1 / t + 1 / t + 1 / t := by ring
    rw [hformula N, h3t]
    split_ifs
    · have h1 := derivLogSq_le_inv ht0 (Nat.cast_nonneg N)
      have h2 : (0 : ℝ) < 1 / t := by positivity
      linarith
    · have h1 := derivLogSq_le_inv ht0 (Nat.cast_nonneg m)
      have h2 := derivLogSq_le_inv ht0 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      have h3 := derivLogSq_nonneg ht0 (Nat.cast_nonneg N)
      linarith
  calc |∑ k ∈ Finset.range N,
          ((logSq t (k + σ) - logSq t (k + 1 / 2)) - (σ - 1 / 2) * (logSq t (k + 1) - logSq t k))|
      ≤ ∑ k ∈ Finset.range N,
          |(logSq t (k + σ) - logSq t (k + 1 / 2)) - (σ - 1 / 2) * (logSq t (k + 1) - logSq t k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (σ - 1 / 2) * B k := Finset.sum_le_sum fun k _ => hterm k
    _ = (σ - 1 / 2) * ∑ k ∈ Finset.range N, B k := (Finset.mul_sum _ _ _).symm
    _ ≤ (σ - 1 / 2) * (3 / t) :=
        mul_le_mul_of_nonneg_left hsumB (by linarith)

private lemma norm_Gamma_ratio_bounds {σ t : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) (ht : 2 ≤ t) :
    Real.exp (-3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ≤
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp (3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let w : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have ht0 : 0 < t := by linarith
  have hw_pos : 0 < ‖Complex.Gamma w‖ := by
    have hlo := (norm_Gamma_half_bounds ht).1
    exact lt_of_lt_of_le (by positivity) hlo
  have hlim_s : Tendsto (fun n : ℕ => ‖Complex.GammaSeq s n‖ ^ 2) atTop (𝓝 (‖Complex.Gamma s‖ ^ 2)) :=
    ((Complex.GammaSeq_tendsto_Gamma s).norm).pow 2
  have hlim_w : Tendsto (fun n : ℕ => ‖Complex.GammaSeq w n‖ ^ 2) atTop (𝓝 (‖Complex.Gamma w‖ ^ 2)) :=
    ((Complex.GammaSeq_tendsto_Gamma w).norm).pow 2
  have hlim_rat : Tendsto (fun n : ℕ => ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2)
      atTop (𝓝 (‖Complex.Gamma s‖ ^ 2 / ‖Complex.Gamma w‖ ^ 2)) :=
    hlim_s.div hlim_w (pow_ne_zero 2 hw_pos.ne')
  have hterm_bounds : ∀ n : ℕ, 0 < n →
      Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2) ≤
        ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 ∧
      ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 ≤
        Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2) := by
    intro n hn
    have hfac_ne : (n ! : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hprod_s_pos : 0 < ∏ k ∈ Finset.range (n + 1), ((σ + k) ^ 2 + t ^ 2) :=
      Finset.prod_pos fun k _ => by positivity
    have hprod_w_pos : 0 < ∏ k ∈ Finset.range (n + 1), ((1 / 2 + k) ^ 2 + t ^ 2) :=
      Finset.prod_pos fun k _ => by positivity
    have hrat_eq : ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 =
        (n : ℝ) ^ (2 * (σ - 1 / 2)) *
          (∏ k ∈ Finset.range (n + 1), ((1 / 2 + k) ^ 2 + t ^ 2)) /
          (∏ k ∈ Finset.range (n + 1), ((σ + k) ^ 2 + t ^ 2)) := by
      rw [norm_GammaSeq_sq hn, norm_GammaSeq_sq hn]
      have hsre : s.re = σ := by simp [s]
      have hsim : s.im = t := by simp [s]
      have hwre : w.re = 1 / 2 := by simp [w]
      have hwim : w.im = t := by simp [w]
      rw [hsre, hsim, hwre, hwim]
      have hpow : (n : ℝ) ^ (2 * σ) / (n : ℝ) ^ (2 * (1 / 2 : ℝ)) = (n : ℝ) ^ (2 * (σ - 1 / 2)) := by
        rw [← Real.rpow_sub (by positivity)]; congr 1; ring
      rw [div_div_div_comm, mul_div_mul_right _ _ hfac_ne, hpow, div_div_eq_mul_div]
    have hrat_pos : 0 < ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 := by
      rw [hrat_eq]; positivity
    have hlog_eq : Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2) =
        2 * (σ - 1 / 2) * Real.log n -
          ∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2)) := by
      rw [hrat_eq, Real.log_div (by positivity) hprod_s_pos.ne',
        Real.log_mul (by positivity) hprod_w_pos.ne',
        Real.log_rpow (by positivity),
        Real.log_prod (fun k _ => by positivity),
        Real.log_prod (fun k _ => by positivity),
        add_sub_assoc, ← Finset.sum_sub_distrib]
      have hneg : ∑ k ∈ Finset.range (n + 1),
            (Real.log ((1 / 2 + (k : ℝ)) ^ 2 + t ^ 2) - Real.log ((σ + (k : ℝ)) ^ 2 + t ^ 2)) =
          -∑ k ∈ Finset.range (n + 1), (logSq t ((k : ℝ) + σ) - logSq t ((k : ℝ) + 1 / 2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [logSq, add_comm (k : ℝ)]
        ring
      rw [hneg, ← sub_eq_add_neg]
    have herr := abs_sum_logSq_diff_le hσ1 hσ2 ht (n + 1)
    have herr34 : (σ - 1 / 2) * (3 / t) ≤ 3 / 4 := by
      have h1 : 3 / t ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
      nlinarith
    have habs : |(∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2))) -
        (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0)| ≤ 3 / 4 :=
      herr.trans herr34
    have hlog_target : Real.log (t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2)) =
        2 * (σ - 1 / 2) * Real.log n - (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdenpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2 := by positivity
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_rpow ht0, Real.log_rpow (by positivity),
        Real.log_div (by positivity) hdenpos.ne', Real.log_pow]
      have hl0 : logSq t 0 = 2 * Real.log t := by
        dsimp [logSq]; rw [zero_pow (by norm_num), zero_add, Real.log_pow]; push_cast; ring
      rw [hl0]
      dsimp [logSq]
      push_cast
      ring
    have hdiff_abs : |Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2) -
        Real.log (t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))| ≤ 3 / 4 := by
      rw [hlog_eq, hlog_target]
      have hrew : 2 * (σ - 1 / 2) * Real.log n -
            ∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2)) -
          (2 * (σ - 1 / 2) * Real.log n -
            (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0)) =
          -((∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2))) -
            (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0)) := by ring
      rw [hrew, abs_neg]
      exact habs
    have htarget_pos : 0 < t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2) := by positivity
    rw [abs_le] at hdiff_abs
    constructor
    · have h1 := Real.exp_le_exp.mpr (by linarith [hdiff_abs.1] :
        (-3 / 4 : ℝ) + Real.log (t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2)) ≤
        Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2))
      rw [Real.exp_add, Real.exp_log htarget_pos, Real.exp_log hrat_pos] at h1
      linarith
    · have h1 := Real.exp_le_exp.mpr (by linarith [hdiff_abs.2] :
        Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2) ≤
        (3 / 4 : ℝ) + Real.log (t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2)))
      rw [Real.exp_add, Real.exp_log htarget_pos, Real.exp_log hrat_pos] at h1
      linarith
  have hfrac_lim : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)))
      atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2 + (t / (n : ℝ)) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hinv0
      have h2 : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (h1.pow 2).add (h2.pow 2)
    have hrec : Tendsto (fun n : ℕ => 1 / ((1 + 1 / (n : ℝ)) ^ 2 + (t / (n : ℝ)) ^ 2))
        atTop (𝓝 1) := by
      simpa [one_div] using hden.inv₀ one_ne_zero
    refine hrec.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn0]
  have hrpow_lim : Tendsto
      (fun n : ℕ => ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))
      atTop (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (σ - 1 / 2)) 1 :=
      Real.continuousAt_rpow_const 1 (σ - 1 / 2) (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using hc.tendsto.comp hfrac_lim
  have hlo_sq : Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)) ≤
      ‖Complex.Gamma s‖ ^ 2 / ‖Complex.Gamma w‖ ^ 2 := by
    have hlim_lo : Tendsto (fun n : ℕ => Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))
        atTop (𝓝 (Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)))) := by
      simpa using tendsto_const_nhds.mul hrpow_lim
    exact le_of_tendsto_of_tendsto hlim_lo hlim_rat
      (eventually_gt_atTop 0 |>.mono fun n hn => (hterm_bounds n hn).1)
  have hhi_sq : ‖Complex.Gamma s‖ ^ 2 / ‖Complex.Gamma w‖ ^ 2 ≤
      Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)) := by
    have hlim_hi : Tendsto (fun n : ℕ => Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))
        atTop (𝓝 (Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)))) := by
      simpa using tendsto_const_nhds.mul hrpow_lim
    exact le_of_tendsto_of_tendsto hlim_rat hlim_hi
      (eventually_gt_atTop 0 |>.mono fun n hn => (hterm_bounds n hn).2)
  have hlo_mul : (Real.exp (-3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma w‖) ^ 2 ≤
      ‖Complex.Gamma s‖ ^ 2 := by
    have h1 := (le_div_iff₀ (pow_pos hw_pos 2)).mp hlo_sq
    refine le_trans ?_ h1
    have he1 : (Real.exp (-3 / 8)) ^ 2 = Real.exp (-3 / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : (t ^ (σ - 1 / 2)) ^ 2 = t ^ (2 * (σ - 1 / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, he1, he2]
  have hhi_mul : ‖Complex.Gamma s‖ ^ 2 ≤
      (Real.exp (3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma w‖) ^ 2 := by
    have h1 := (div_le_iff₀ (pow_pos hw_pos 2)).mp hhi_sq
    refine h1.trans ?_
    have he1 : (Real.exp (3 / 8)) ^ 2 = Real.exp (3 / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : (t ^ (σ - 1 / 2)) ^ 2 = t ^ (2 * (σ - 1 / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, he1, he2]
  constructor
  · have h := Real.sqrt_le_sqrt hlo_mul
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
  · have h := Real.sqrt_le_sqrt hhi_mul
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h

private lemma fe_symmetry_pos_im {s : ℂ} (hre1 : 1 / 2 ≤ s.re) (hre2 : s.re ≤ 1) (ht : 2 ≤ s.im) :
    (Real.exp (-3 / 8) * Real.sqrt Real.pi / (4 * Real.pi)) * s.im ^ (s.re - 1 / 2) *
        ‖riemannZeta s‖ ≤ ‖riemannZeta (1 - s)‖ ∧
      ‖riemannZeta (1 - s)‖ ≤
        (2 * Real.exp (3 / 8) * Real.sqrt (2 * Real.pi)) * s.im ^ (s.re - 1 / 2) *
          ‖riemannZeta s‖ := by
  have hne_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hfe := riemannZeta_one_sub hne_neg hne1
  have hnorm_fe : ‖riemannZeta (1 - s)‖ =
      2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖ *
        ‖Complex.cos (Real.pi * s / 2)‖ * ‖riemannZeta s‖ := by
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have h2pi : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) = (((2 * Real.pi : ℝ) : ℂ) ^ (-s)) := by
      push_cast; rfl
    rw [h2pi, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have h2pi_gt1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2pi_lo : (2 * Real.pi) ^ (-1 : ℝ) ≤ (2 * Real.pi) ^ (-s.re) :=
    Real.rpow_le_rpow_of_exponent_le h2pi_gt1.le (by linarith)
  have h2pi_hi : (2 * Real.pi) ^ (-s.re) ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le h2pi_gt1.le (by linarith : -s.re ≤ 0)
    simpa using this
  have h2pi_lo' : 1 / Real.pi ≤ 2 * (2 * Real.pi) ^ (-s.re) := by
    have heq : (2 * Real.pi) ^ (-1 : ℝ) = (2 * Real.pi)⁻¹ := Real.rpow_neg_one _
    rw [heq] at h2pi_lo
    have hcalc : 2 * (2 * Real.pi)⁻¹ = 1 / Real.pi := by field_simp [Real.pi_pos.ne']
    linarith
  have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
  have hG_rat := norm_Gamma_ratio_bounds hre1 hre2 ht
  rw [← hs_eq] at hG_rat
  have hG_half := norm_Gamma_half_bounds ht
  have hcos := norm_cos_pi_div_two_bounds ht
  have hexp_cancel : Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hGcos_lo : Real.exp (-3 / 8) * Real.sqrt Real.pi / 4 * s.im ^ (s.re - 1 / 2) ≤
      ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ := by
    have hG_lo : Real.exp (-3 / 8) * s.im ^ (s.re - 1 / 2) *
        (Real.sqrt Real.pi * Real.exp (-(Real.pi * s.im / 2))) ≤ ‖Complex.Gamma s‖ :=
      le_trans (mul_le_mul_of_nonneg_left hG_half.1 (by positivity)) hG_rat.1
    have hmul := mul_le_mul hG_lo hcos.1 (by positivity) (norm_nonneg _)
    refine le_trans ?_ hmul
    have hrew : Real.exp (-3 / 8) * s.im ^ (s.re - 1 / 2) *
          (Real.sqrt Real.pi * Real.exp (-(Real.pi * s.im / 2))) *
          (1 / 4 * Real.exp (Real.pi * s.im / 2)) =
        Real.exp (-3 / 8) * Real.sqrt Real.pi / 4 * s.im ^ (s.re - 1 / 2) *
          (Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im / 2)) := by ring
    rw [hrew, hexp_cancel, mul_one]
  have hGcos_hi : ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ ≤
      Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2) := by
    have hG_hi : ‖Complex.Gamma s‖ ≤
        Real.exp (3 / 8) * s.im ^ (s.re - 1 / 2) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * s.im / 2))) :=
      hG_rat.2.trans (mul_le_mul_of_nonneg_left hG_half.2 (by positivity))
    have hmul := mul_le_mul hG_hi hcos.2 (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have hrew : Real.exp (3 / 8) * s.im ^ (s.re - 1 / 2) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * s.im / 2))) *
          Real.exp (Real.pi * s.im / 2) =
        Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2) *
          (Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im / 2)) := by ring
    rw [hrew, hexp_cancel, mul_one]
  rw [hnorm_fe]
  constructor
  · have h1 := mul_le_mul h2pi_lo' hGcos_lo (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (riemannZeta s))
    calc Real.exp (-3 / 8) * Real.sqrt Real.pi / (4 * Real.pi) * s.im ^ (s.re - 1 / 2) *
            ‖riemannZeta s‖
        = 1 / Real.pi * (Real.exp (-3 / 8) * Real.sqrt Real.pi / 4 * s.im ^ (s.re - 1 / 2)) *
            ‖riemannZeta s‖ := by ring
      _ ≤ 2 * (2 * Real.pi) ^ (-s.re) * (‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖) *
            ‖riemannZeta s‖ := h2
      _ = 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ *
            ‖riemannZeta s‖ := by ring
  · have h2pi_hi' : 2 * (2 * Real.pi) ^ (-s.re) ≤ 2 := by linarith
    have h1 := mul_le_mul h2pi_hi' hGcos_hi (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (riemannZeta s))
    calc 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ *
            ‖riemannZeta s‖
        = 2 * (2 * Real.pi) ^ (-s.re) * (‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖) *
            ‖riemannZeta s‖ := by ring
      _ ≤ 2 * (Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2)) *
            ‖riemannZeta s‖ := h2
      _ = 2 * Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2) *
            ‖riemannZeta s‖ := by ring

private lemma fe_symmetry :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
      c * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ ≤ ‖riemannZeta (1 - s)‖ ∧
      ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ := by
  refine ⟨Real.exp (-3 / 8) * Real.sqrt Real.pi / (4 * Real.pi),
    2 * Real.exp (3 / 8) * Real.sqrt (2 * Real.pi), by positivity, by positivity, ?_⟩
  intro s hre1 hre2 him
  by_cases hpos : 0 ≤ s.im
  · rw [abs_of_nonneg hpos] at him ⊢
    exact fe_symmetry_pos_im hre1 hre2 him
  · push Not at hpos
    have hneg : |s.im| = -s.im := abs_of_neg hpos
    let s' : ℂ := starRingEnd ℂ s
    have hs'_re : s'.re = s.re := rfl
    have hs'_im : s'.im = |s.im| := by simp [s', hneg]
    have h := fe_symmetry_pos_im (s := s') (by rwa [hs'_re]) (by rwa [hs'_re]) (by rwa [hs'_im])
    have h1 : ‖riemannZeta s'‖ = ‖riemannZeta s‖ := by
      dsimp [s']; rw [riemannZeta_conj, Complex.norm_conj]
    have h2 : ‖riemannZeta (1 - s')‖ = ‖riemannZeta (1 - s)‖ := by
      have hc : 1 - s' = starRingEnd ℂ (1 - s) := by simp [s']
      rw [hc, riemannZeta_conj, Complex.norm_conj]
    rwa [hs'_re, hs'_im, h1, h2] at h

end OMA.Proof_oeis_a234800_R1_H2

theorem OMA.solution : OMA.R_oeis_a234800_R1.H2 :=
  ⟨OMA.Proof_oeis_a234800_R1_H2.poly_growth_zeta, OMA.Proof_oeis_a234800_R1_H2.fe_symmetry⟩
