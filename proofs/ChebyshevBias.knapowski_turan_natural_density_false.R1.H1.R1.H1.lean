import OMAReductions.R_ChebyshevBias_knapowski_turan_natural_density_false_R1_H1_R1
import Mathlib

-- Adapted for step ChebyshevBias.knapowski_turan_natural_density_false.R1.H1.R1.H1
-- from proofs/ChebyshevBias.knapowski_turan_natural_density_false.lean.

/-!
# Conditional refutation of the Knapowski–Turán density conjecture

The target is `ChebyshevBias.knapowski_turan_natural_density_false`

The density reduction is adapted from @tkaiman's Apache-2.0 R1 proof (open-math-agents PR #22748).
Character lemmas are adapted from @mattdorman's Apache-2.0 proof of
`ChebyshevBias.littlewood_mod_four_sign_changes.R1.H1.R1.H2` (open-math-agents PR #11424).
The companion Littlewood proof is @mattdorman’s Apache-2.0 PR #11425.
The parameterized lower bound for zero multiplicities and the exponential change of variables
are adapted from the same author's proof of the Littlewood R1.H2 subproblem (PR #11748).

The local disk factorization and holomorphic logarithm are adapted under Apache-2.0
from @nil-commits' Arithmetica4, commit 023f6441c22a9ca0db1670e351e8ac44f00555ea,
via @marcusbuffett's open-math-agents PR #5370 and its reuse in oeis-a007097.lean.
The rectangular residue theorem is adapted from the Apache-2.0 Zeta23 port of
PrimeNumberTheoremAnd, via riemannZeta.distinct_prop_lt.R1.H3.lean.
Copyright 2026 Anthropic, PBC and the PrimeNumberTheoremAnd contributors.
Source revisions and modification notices are retained below.

The Plancherel identity for integrable square-integrable functions is adapted from
LeanClassics.NymanPlancherel by Sky (@ChironTheCentaur), copyright 2026, Apache-2.0,
commit 80d65168002a5c5903c5808f619f23f21a21f632 of rh-lab-divisor-problem,
via @senamakel's port in DirichletDivisorProblem.divisor_error_hardy.lean.

The contour on the left of the critical line identifies the smoothed prime-power sum
with a spectral series up to an exponentially decaying error at each fixed width.
Moving the inversion line to the right of the zeros and applying Plancherel gives a
second moment uniform in the smoothing width. Removing the smoothing, accounting for
prime powers, and applying Abel summation give a bounded difference for the normalized
prime race and its logarithmic second moment. Reflection and recurrence of a finite
spectral sum then rule out natural density one under the stated hypothesis.
-/


/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/- Module Zeta23.FromPNTPlus.Auxiliary -/
section
namespace Complex

end Complex


end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Rectangle.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
@[blueprint ...] attributes).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

/- Module Zeta23.FromPNTPlus.Rectangle -/
section
open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]


end Rectangle


@[simp] theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp] theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl


end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

/- Module Zeta23.FromPNTPlus.ResidueCalcOnRectangles -/
section
open Complex BigOperators Nat Classical Real Topology Filter

open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂


noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w


noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ


abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s


set_option maxHeartbeats 1600000 in
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)


def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

set_option maxHeartbeats 1600000 in
theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module


set_option maxHeartbeats 1600000 in
theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

set_option maxHeartbeats 1600000 in
theorem RectangleIntegral.const_mul' (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf


end
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/- Module Zeta23.Analytic.RectangleLogDeriv -/
section
open Complex Set Topology Filter Asymptotics Real

noncomputable section

namespace Zeta23

namespace Analytic


end Analytic

end Zeta23

end
end

-- Reduction ChebyshevBias.knapowski_turan_natural_density_false.R1 of Chebyshev's bias — knapowski turan natural density false
-- Credit: @tkaiman

open Filter Finset MeasureTheory Set
open scoped Topology Classical


open Filter Finset Real Complex MeasureTheory Topology
open scoped Nat

namespace OMA.ChebyshevZeroCount

/-- The nontrivial real Dirichlet character modulo 4 valued in complex numbers. -/
noncomputable def χ4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The Dirichlet L-function of χ4. -/
noncomputable def L4 : ℂ → ℂ :=
  DirichletCharacter.LFunction χ4

/-- The completed Dirichlet L-function of χ4. -/
noncomputable def xi4 : ℂ → ℂ :=
  DirichletCharacter.completedLFunction χ4

private lemma χ4_apply_nat (n : ℕ) :
    χ4 (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℝ) : ℂ) := by
  simp [χ4, MulChar.ringHomComp_apply]

private lemma χ4_ne_one : χ4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hval : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  have hunit : IsUnit (3 : ZMod 4) := by decide
  rw [χ4, MulChar.ringHomComp_apply, hval, MulChar.one_apply hunit] at h3
  norm_num at h3

private lemma χ4_odd : χ4.Odd := by
  change χ4 (-1 : ZMod 4) = -1
  have h1 : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  have hval : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [h1, χ4, MulChar.ringHomComp_apply, hval]
  norm_num

private lemma χ4_inv : χ4⁻¹ = χ4 := by
  rw [inv_eq_iff_mul_eq_one]
  apply DFunLike.ext
  intro a
  rw [MulChar.mul_apply]
  by_cases hu : IsUnit a
  · rw [MulChar.one_apply hu]
    fin_cases a
    · change IsUnit (0 : ZMod 4) at hu
      exact absurd hu (by decide)
    · have hv : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      change χ4 (1 : ZMod 4) * χ4 (1 : ZMod 4) = 1
      rw [χ4, MulChar.ringHomComp_apply, hv]; norm_num
    · change IsUnit (2 : ZMod 4) at hu
      exact absurd hu (by decide)
    · have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      change χ4 (3 : ZMod 4) * χ4 (3 : ZMod 4) = 1
      rw [χ4, MulChar.ringHomComp_apply, hv]; norm_num
  · rw [MulChar.map_nonunit χ4 hu, MulChar.map_nonunit (1 : DirichletCharacter ℂ 4) hu, zero_mul]

private lemma χ4_isPrimitive : χ4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : χ4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level χ4
  have hpos : 0 < χ4.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ4)
  have hne1 : χ4.conductor ≠ 1 := by
    intro h1
    exact χ4_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  have hne2 : χ4.conductor ≠ 2 := by
    intro h2
    obtain ⟨hd, χ₀, hχ₀⟩ := DirichletCharacter.factorsThrough_conductor χ4
    have htriv : χ₀ = 1 := by
      have hgen : ∀ (m : ℕ) (ψ : DirichletCharacter ℂ m), m = 2 → ψ = 1 := by
        rintro m ψ rfl
        apply DFunLike.ext
        intro x
        by_cases hu : IsUnit x
        · fin_cases x
          · change IsUnit (0 : ZMod 2) at hu
            exact absurd hu (by decide)
          · change ψ (1 : ZMod 2) = (1 : DirichletCharacter ℂ 2) (1 : ZMod 2)
            simp
        · rw [MulChar.map_nonunit ψ hu, MulChar.map_nonunit (1 : DirichletCharacter ℂ 2) hu]
      exact hgen χ4.conductor χ₀ h2
    rw [htriv, DirichletCharacter.changeLevel_one] at hχ₀
    exact χ4_ne_one hχ₀
  have hle : χ4.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne3 : χ4.conductor ≠ 3 := by
    intro h3; rw [h3] at hdvd; norm_num at hdvd
  omega

private lemma L4_differentiable : Differentiable ℂ L4 :=
  DirichletCharacter.differentiable_LFunction χ4_ne_one


private lemma L4_eq_xi4_div_gammaℝ (s : ℂ) :
    L4 s = xi4 s / Complex.Gammaℝ (s + 1) := by
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ4 s (Or.inr (by norm_num))
  rwa [χ4_odd.gammaFactor_def] at h

private lemma xi4_eq_L4_mul_gammaℝ {s : ℂ} (hs : -1 < s.re) :
    xi4 s = L4 s * Complex.Gammaℝ (s + 1) := by
  have hne : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [L4_eq_xi4_div_gammaℝ, div_mul_cancel₀ _ hne]

/- ### Step 1: Alternating series representation, positivity on (0, ∞), and polynomial bound -/

/-- The k-th grouped term of the alternating Dirichlet series for χ4. -/
noncomputable def altTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)

private lemma altTerm_eq_integral (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    altTerm k s = s * ∫ t in ((4 * k + 1 : ℕ) : ℝ)..((4 * k + 3 : ℕ) : ℝ),
      (t : ℂ) ^ (-(s + 1)) := by
  let a : ℝ := (4 * k + 1 : ℕ)
  let b : ℝ := (4 * k + 3 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; norm_cast; omega
  have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 := (hasDerivAt_ofReal_cpow_const htpos.ne' (neg_ne_zero.mpr hsne)).neg
    have heq : -(-s * (t : ℂ) ^ (-s - 1)) = s * (t : ℂ) ^ (-(s + 1)) := by
      rw [← neg_mul, neg_neg, show (-s - 1 : ℂ) = -(s + 1) by ring]
    exact h1.congr_deriv heq
  have hint : IntervalIntegrable (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((continuousAt_const).mul
      (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr htpos.ne'))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [altTerm]
  calc
    ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)
        = -((b : ℂ) ^ (-s)) - -((a : ℂ) ^ (-s)) := by
          dsimp [a, b]; push_cast; ring
    _ = s * ∫ t in a..b, (t : ℂ) ^ (-(s + 1)) := hftc.symm

private lemma norm_altTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖altTerm k s‖ ≤ 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  rw [altTerm_eq_integral k hs, norm_mul]
  let a : ℝ := (4 * k + 1 : ℕ)
  let b : ℝ := (4 * k + 3 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; norm_cast; omega
  have hba : |b - a| = 2 := by
    dsimp [a, b]; push_cast; rw [show (4 * (k : ℝ) + 3) - (4 * (k : ℝ) + 1) = 2 by ring]; norm_num
  have hbound : ∀ t ∈ Set.uIoc a b,
      ‖(t : ℂ) ^ (-(s + 1))‖ ≤ a ^ (-(s.re + 1)) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1.le (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hba] at hint
  calc
    ‖s‖ * ‖∫ t in a..b, (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * (a ^ (-(s.re + 1)) * 2) := mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = 2 * ‖s‖ * a ^ (-(s.re + 1)) := by ring

private lemma summable_altTerm_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (δ + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsub : Summable (fun k : ℕ => (((4 * k + 1 : ℕ) : ℝ) ^ (δ + 1))⁻¹) :=
    hsum.comp_injective (i := fun k : ℕ => 4 * k + 1) (fun a b h => by dsimp only at h; omega)
  refine hsub.congr fun k => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg (4 * k + 1))]

private lemma differentiableOn_altSum :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, altTerm k s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀pos : 0 < s₀.re := hs₀
  set δ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := half_pos hs₀pos
  have hdiff_ball : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, altTerm k s) (Metric.ball s₀ δ) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => 2 * (‖s₀‖ + δ) * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)))
      ((summable_altTerm_bound hδ).mul_left _)
      (fun k => ?_) Metric.isOpen_ball (fun k w hw => ?_)
    · refine Differentiable.differentiableOn ?_
      have h1 : 0 < (((4 * k + 1 : ℕ) : ℂ)).re := by simp; positivity
      have h2 : 0 < (((4 * k + 3 : ℕ) : ℂ)).re := by simp; positivity
      intro z
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).sub
        ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2))
    · have hwre : δ ≤ w.re := by
        have h1 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
        have h2 : ‖w - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        linarith
      have hwnorm : ‖w‖ ≤ ‖s₀‖ + δ := by
        have h2 : ‖w - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + δ := by linarith
      have h1 := norm_altTerm_le k (lt_of_lt_of_le hδ hwre)
      have hpow : ((4 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) ≤
          ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
      calc
        ‖altTerm k w‖ ≤ 2 * ‖w‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) := h1
        _ ≤ 2 * (‖s₀‖ + δ) * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
          exact mul_le_mul (by linarith) hpow (by positivity) (by positivity)
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).differentiableWithinAt

private lemma L4_eq_altSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    L4 s = ∑' k : ℕ, altTerm k s := by
  rw [L4, DirichletCharacter.LFunction_eq_LSeries χ4 hs]
  have hsumL : LSeriesSummable (fun n : ℕ => χ4 (n : ZMod 4)) s :=
    ZMod.LSeriesSummable_of_one_lt_re χ4 hs
  have hsumAlt : Summable (fun k : ℕ => altTerm k s) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))
      ((summable_altTerm_bound (by linarith)).mul_left _) (fun k => norm_altTerm_le k (by linarith))
  have hpart : ∀ K : ℕ,
      ∑ n ∈ Finset.range (4 * K), LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s n =
      ∑ k ∈ Finset.range K, altTerm k s := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 4 * (K + 1) = 4 * K + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
      have h0 : χ4 ((4 * K : ℕ) : ZMod 4) = 0 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h1 : χ4 ((4 * K + 1 : ℕ) : ZMod 4) = 1 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h2 : χ4 ((4 * K + 2 : ℕ) : ZMod 4) = 0 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h3 : χ4 ((4 * K + 3 : ℕ) : ZMod 4) = -1 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      simp only [LSeries.term_of_ne_zero (show 4 * K + 1 ≠ 0 by omega),
        LSeries.term_of_ne_zero (show 4 * K + 2 ≠ 0 by omega),
        LSeries.term_of_ne_zero (show 4 * K + 3 ≠ 0 by omega)]
      have ht0 : LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s (4 * K) = 0 := by
        by_cases hK : 4 * K = 0
        · simp [hK]
        · rw [LSeries.term_of_ne_zero hK, h0, zero_div]
      rw [ht0, h1, h2, h3]
      simp only [zero_add, altTerm, div_eq_mul_inv, cpow_neg]
      ring
  have ht1 : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (4 * K),
      LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s n) atTop (𝓝 (LSeries (fun n : ℕ => χ4 (n : ZMod 4)) s)) :=
    hsumL.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have ht2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, altTerm k s) atTop
      (𝓝 (∑' k : ℕ, altTerm k s)) :=
    hsumAlt.hasSum.tendsto_sum_nat
  simp_rw [hpart] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma L4_eq_altSum {s : ℂ} (hs : 0 < s.re) :
    L4 s = ∑' k : ℕ, altTerm k s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have han1 : AnalyticOnNhd ℂ L4 {z : ℂ | 0 < z.re} :=
    L4_differentiable.differentiableOn.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => ∑' k : ℕ, altTerm k z) {z : ℂ | 0 < z.re} :=
    differentiableOn_altSum.analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : L4 =ᶠ[𝓝 (2 : ℂ)] (fun z => ∑' k : ℕ, altTerm k z) := by
    refine Filter.eventually_of_mem
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)) ?_
    intro z hz
    exact L4_eq_altSum_of_one_lt_re hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconv.isPreconnected h2 hev hs

private lemma L4_real_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃ x : ℝ, 0 < x ∧ L4 (σ : ℂ) = (x : ℂ) ∧
      ((1 : ℝ) - (3 : ℝ) ^ (-σ) ≤ x) := by
  rw [L4_eq_altSum (by simpa using hσ)]
  have hterm : ∀ k : ℕ, altTerm k (σ : ℂ) =
      (((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) : ℝ) := by
    intro k
    dsimp [altTerm]
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, Complex.ofReal_natCast,
      Complex.ofReal_neg]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum]
  have hsum : Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ)) := by
    have hC : Summable (fun k : ℕ => altTerm k (σ : ℂ)) :=
      Summable.of_norm_bounded
        (g := fun k : ℕ => 2 * ‖(σ : ℂ)‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)))
        ((summable_altTerm_bound hσ).mul_left _)
        (fun k => by simpa using norm_altTerm_le k (s := (σ : ℂ)) (by simpa using hσ))
    have hre := Complex.reCLM.summable hC
    refine hre.congr fun k => ?_
    simp [hterm k]
  have hnn : ∀ k : ℕ, 0 ≤ ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) := by
    intro k
    have hlt : ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) < ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by norm_cast; omega) (by linarith)
    linarith
  have h0pos : 0 < ((4 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * 0 + 3 : ℕ) : ℝ) ^ (-σ) := by
    have hlt : ((4 * 0 + 3 : ℕ) : ℝ) ^ (-σ) < ((4 * 0 + 1 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by norm_cast) (by linarith)
    linarith
  refine ⟨∑' k : ℕ, (((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ)),
    hsum.tsum_pos hnn 0 h0pos, rfl, ?_⟩
  have hle := hsum.le_tsum 0 (fun k _ => hnn k)
  simpa using hle

private lemma L4_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : L4 (σ : ℂ) ≠ 0 := by
  obtain ⟨x, hxpos, hxeq, _⟩ := L4_real_pos hσ
  rw [hxeq, ne_eq, Complex.ofReal_eq_zero]
  exact hxpos.ne'

lemma norm_L4_le_of_re_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, δ ≤ s.re → ‖L4 s‖ ≤ C * ‖s‖ := by
  have hsum : Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))) :=
    summable_altTerm_bound hδ
  let S := ∑' k : ℕ, ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))
  have hSpos : 0 < S := hsum.tsum_pos (fun k => by positivity) 0 (by positivity)
  refine ⟨2 * S, by positivity, fun s hs => ?_⟩
  rw [L4_eq_altSum (by linarith)]
  have hnorm_sum : Summable (fun k : ℕ => 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))) :=
    hsum.mul_left _
  have hle : ∀ k : ℕ, ‖altTerm k s‖ ≤ 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ)) := by
    intro k
    refine (norm_altTerm_le k (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)) (by positivity)
  have h1 := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hnorm_sum hle).norm
  have h2 := Summable.tsum_le_tsum hle (Summable.of_norm_bounded hnorm_sum hle).norm hnorm_sum
  calc
    ‖∑' k : ℕ, altTerm k s‖ ≤ ∑' k : ℕ, ‖altTerm k s‖ := h1
    _ ≤ ∑' k : ℕ, 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ)) := h2
    _ = 2 * ‖s‖ * S := tsum_mul_left
    _ = (2 * S) * ‖s‖ := by ring

private lemma differentiableAt_conj_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ z)) :
    DifferentiableAt ℂ (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) z := by
  have h1 := hf.hasDerivAt
  have h2 : HasDerivAt (fun w => starRingEnd ℂ (f (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv f (starRingEnd ℂ z))) z := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at h1 ⊢
    have hconj0 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
          exact (map_ne_zero (starRingEnd ℂ)).mpr ht
    have hcomp := (Complex.continuous_conj.tendsto _).comp (h1.comp hconj0)
    refine hcomp.congr fun t => ?_
    simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
      Complex.conj_conj]
  exact h2.differentiableAt

private lemma L4_conj (s : ℂ) : L4 (starRingEnd ℂ s) = starRingEnd ℂ (L4 s) := by
  have hopen : IsOpen (Set.univ : Set ℂ) := isOpen_univ
  have hconj_diff : Differentiable ℂ (fun z => starRingEnd ℂ (L4 (starRingEnd ℂ z))) :=
    fun z => differentiableAt_conj_comp (L4_differentiable (starRingEnd ℂ z))
  have han1 : AnalyticOnNhd ℂ L4 Set.univ := L4_differentiable.differentiableOn.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (L4 (starRingEnd ℂ z))) Set.univ :=
    hconj_diff.differentiableOn.analyticOnNhd hopen
  have hev : L4 =ᶠ[𝓝 (2 : ℂ)] (fun z => starRingEnd ℂ (L4 (starRingEnd ℂ z))) := by
    refine Filter.eventually_of_mem
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 0 < (2 : ℂ).re)) ?_
    intro z hz
    dsimp only
    have hzc : 0 < (starRingEnd ℂ z).re := by simpa using hz
    rw [L4_eq_altSum hz, L4_eq_altSum hzc]
    have hsum : Summable (fun k : ℕ => altTerm k (starRingEnd ℂ z)) :=
      Summable.of_norm_bounded
        (g := fun k : ℕ => 2 * ‖starRingEnd ℂ z‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-((starRingEnd ℂ z).re + 1)))
        ((summable_altTerm_bound hzc).mul_left _) (fun k => norm_altTerm_le k hzc)
    have hconj_tsum : ∑' k : ℕ, starRingEnd ℂ (altTerm k (starRingEnd ℂ z)) =
        starRingEnd ℂ (∑' k : ℕ, altTerm k (starRingEnd ℂ z)) :=
      (hsum.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
    rw [← hconj_tsum]
    refine tsum_congr fun k => ?_
    dsimp [altTerm]
    have hnat_conj : ∀ m : ℕ, ((m : ℂ) ^ (-z)) = starRingEnd ℂ ((m : ℂ) ^ (-(starRingEnd ℂ z))) := by
      intro m
      have harg : Complex.arg ((m : ℝ) : ℂ) ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg m)]; exact Real.pi_pos.ne
      have h1 := Complex.cpow_conj ((m : ℝ) : ℂ) (-(starRingEnd ℂ z)) harg
      simp only [Complex.ofReal_natCast, map_natCast, map_neg, Complex.conj_conj] at h1
      exact h1
    rw [map_sub, hnat_conj (4 * k + 1), hnat_conj (4 * k + 3)]
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ (starRingEnd ℂ s))
  simpa using heq


end OMA.ChebyshevZeroCount


open Complex Filter Metric MeromorphicOn


namespace OMA.ChebyshevZeroCount

open scoped ArithmeticFunction.Moebius in
/-- On a line of absolute convergence the Möbius-twisted inverse series is uniformly bounded. -/
lemma norm_LFunction_two_lower (χ : DirichletCharacter ℂ 4) :
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℂ, s.re = 2 → b ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let f : ℕ → ℂ := (fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (μ n : ℂ))
  have hsum : LSeriesSummable f 2 := DirichletCharacter.LSeriesSummable_mul χ
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num))
  let B := 1 + ∑' n, ‖LSeries.term f 2 n‖
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨1 / B, by positivity, fun s hs => ?_⟩
  have h1 : 1 < s.re := by linarith
  have hnorm (n : ℕ) : ‖LSeries.term f s n‖ = ‖LSeries.term f 2 n‖ := by
    simp [LSeries.norm_term_eq, hs]
  have hsum' : Summable (fun n => ‖LSeries.term f s n‖) := by
    simpa only [hnorm] using (hsum.norm : Summable (fun n => ‖LSeries.term f 2 n‖))
  have hbound : ‖LSeries f s‖ ≤ B := by
    calc
      _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum'
      _ ≤ B := by simp only [hnorm, B]; linarith
  have hp := congrArg (fun z : ℂ => ‖z‖) (DirichletCharacter.LSeries.mul_mu_eq_one χ h1)
  change ‖LSeries (fun n : ℕ => (χ n : ℂ)) s * LSeries f s‖ = ‖(1 : ℂ)‖ at hp
  rw [norm_mul, norm_one] at hp
  rw [DirichletCharacter.LFunction_eq_LSeries χ h1, div_le_iff₀ hB, ← hp]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

/-- Jensen's inequality on two concentric disks inside the half-plane of polynomial growth. -/
theorem disk_zero_count {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hgrowth : ∀ z : ℂ, 1/8 ≤ z.re → ‖f z‖ ≤ A * ‖z‖)
    (hlower : ∀ s : ℂ, s.re = 2 → b ≤ ‖f s‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ((∑ᶠ z, divisor f (closedBall (2 + I * (t : ℂ)) (11/6)) z : ℤ) : ℝ)
        ≤ C * Real.log (|t| + 2) := by
  let K := max 1 ((2 * A + 1) / b)
  let D := Real.log ((15/8 : ℝ) / (11/6))
  have hD : 0 < D := Real.log_pos (by norm_num)
  have hK : 1 ≤ K := le_max_left _ _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log K / Real.log 2 + 1) / D, by positivity, fun t => ?_⟩
  let c : ℂ := 2 + I * (t : ℂ)
  have hc : c.re = 2 := by simp [c]
  have hc_bound : ‖c‖ ≤ 2 + |t| := by
    simpa [c] using norm_add_le (2 : ℂ) (I * (t : ℂ))
  let M := (2 * A + 1) * (|t| + 2)
  have ht := abs_nonneg t
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [mul_nonneg hA.le ht]
  have hsphere : ∀ z ∈ sphere c |(15/8 : ℝ)|, ‖f z‖ ≤ M := by
    intro z hz
    have hr : ‖z - c‖ = 15/8 := by simpa [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 15/8)] using hz
    have hdist := Complex.abs_re_le_norm (z - c)
    have hzre : 1/8 ≤ z.re := by
      rw [hr, sub_re, hc] at hdist
      linarith [(abs_le.mp hdist).1]
    have hzle := norm_add_le (z - c) c
    rw [sub_add_cancel, hr] at hzle
    refine (hgrowth z hzre).trans ?_
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_left (hzle.trans (by linarith : 15/8 + ‖c‖ ≤ 15/8 + (2 + |t|))) hA.le,
      mul_nonneg hA.le ht]
  have j := AnalyticOnNhd.sum_divisor_le (f := f) (c := c)
    (r := (11/6 : ℝ)) (R := (15/8 : ℝ)) (by norm_num) (by norm_num) hM
    (fun z _ => hf.analyticAt z) (norm_pos_iff.mp (hb.trans_le (hlower c hc))) hsphere
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 11/6)] at j
  refine j.trans ?_
  have ht2 : 0 < |t| + 2 := by positivity
  have hratio : M / ‖f c‖ ≤ K * (|t| + 2) := by
    calc
      M / ‖f c‖ ≤ M / b := div_le_div_of_nonneg_left (by linarith) hb (hlower c hc)
      _ = (2 * A + 1) / b * (|t| + 2) := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht2.le
  have hratio_pos : 0 < M / ‖f c‖ := div_pos (by linarith) (hb.trans_le (hlower c hc))
  have hlog := Real.log_le_log hratio_pos hratio
  rw [Real.log_mul (by linarith : K ≠ 0) ht2.ne'] at hlog
  have htlog : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hscale := mul_le_mul_of_nonneg_left htlog (div_nonneg hlogK hlog2.le)
  rw [div_mul_cancel₀ _ hlog2.ne'] at hscale
  change Real.log (M / ‖f c‖) / D ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD]
  linarith

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset

/-- The divisor sum on a disk controls the multiplicities in any finite subset. -/
lemma subset_count_le_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {r : ℝ}
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z ∈ closedBall c r) :
    (∑ z ∈ Z, ((analyticOrderAt f z).toNat : ℤ)) ≤ ∑ᶠ z, divisor f (closedBall c r) z := by
  classical
  let B := closedBall c r
  let d := divisor f B
  have hfin := d.finiteSupport (isCompact_closedBall c r)
  let W := Z ∪ hfin.toFinset
  have ha : AnalyticOnNhd ℂ f B := fun z _ => hf.analyticAt z
  have heq (z : ℂ) (hz : z ∈ Z) : ((analyticOrderAt f z).toNat : ℤ) = d z := by
    dsimp [d]
    rw [ha.divisor_apply (hZ z hz)]
    cases analyticOrderAt f z using ENat.recTopCoe <;> rfl
  calc
    _ = ∑ z ∈ Z, d z := sum_congr rfl heq
    _ ≤ ∑ z ∈ W, d z := sum_le_sum_of_subset_of_nonneg (subset_union_left) fun z _ _ =>
      ha.divisor_nonneg z
    _ = _ := (finsum_eq_sum_of_support_subset _ (s := W) (fun z hz =>
      mem_union_right _ (hfin.mem_toFinset.mpr hz))).symm

lemma criticalPoint_mem_disk (t γ : ℝ) (h : |γ - t| ≤ 1) :
    (1/2 + (γ : ℂ) * I : ℂ) ∈ closedBall (2 + I * (t : ℂ)) (11/6) := by
  rw [mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (show 0 ≤ (11/6 : ℝ) by norm_num),
    Complex.norm_def, Real.sqrt_le_sqrt_iff (sq_nonneg _), Complex.normSq_apply]
  simp
  nlinarith [sq_nonneg (γ-t), (abs_le.mp h).1, (abs_le.mp h).2,
    mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (sub_nonneg.mpr (abs_le.mp h).1)]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

/-- Uniform unit-height upper bound for the critical-line zeros of the beta function.
The arbitrary finite set formulation counts multiplicities and permits both signs of the ordinate. -/
theorem critical_line_unit_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (Z : Finset ℝ), (∀ γ ∈ Z, |γ - t| ≤ 1) →
      ∑ γ ∈ Z, ((analyticOrderAt L4 (1/2 + (γ : ℂ) * I)).toNat : ℝ) ≤
        C * Real.log (|t| + 2) := by
  classical
  obtain ⟨A, hA, hg⟩ := norm_L4_le_of_re_ge (by norm_num : (0 : ℝ) < 1/8)
  obtain ⟨b, hb, hl⟩ := norm_LFunction_two_lower χ4
  obtain ⟨C, hC, hc⟩ := disk_zero_count L4_differentiable hA hb hg hl
  refine ⟨C, hC, fun t Z hZ => ?_⟩
  let p : ℝ ↪ ℂ := ⟨fun γ => 1/2 + (γ : ℂ) * I, fun x y h => by
    simpa using congrArg Complex.im h⟩
  have hsub := subset_count_le_disk L4_differentiable (Z.map p)
    (c := 2 + I * (t : ℂ)) (r := 11/6) (by
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hz
      exact criticalPoint_mem_disk t γ (hZ _ hγ))
  rw [Finset.sum_map] at hsub
  refine le_trans ?_ (hc t)
  exact_mod_cast hsub

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset

private lemma log_block_bound {C : ℝ} (hC : 0 < C) (n : ℕ) :
    2*C * (Real.log ((n : ℝ)+3))^2 / (1/4+(n : ℝ)^2) ≤
      2048*C*(1/|(n : ℝ)+3|^(3/2 : ℝ)) := by
  let a := (n : ℝ) + 3
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hap : 0 < a := by linarith
  have hd : a^2 ≤ 64*(1/4+(n : ℝ)^2) := by
    dsimp [a]; nlinarith [sq_nonneg ((n : ℝ)-1/2), sq_nonneg (n : ℝ)]
  have hlog := Real.log_le_rpow_div hap.le (by norm_num : (0 : ℝ) < 1/4)
  have hlog' : (Real.log a)^2 ≤ 16 * a^(1/2 : ℝ) := by
    have h := pow_le_pow_left₀ (Real.log_nonneg ha) hlog 2
    rw [div_pow, ← Real.rpow_mul_natCast hap.le] at h
    norm_num at h
    linarith only [h]
  change 2*C*(Real.log a)^2/(1/4+(n : ℝ)^2) ≤ 2048*C*(1/|a|^(3/2 : ℝ))
  rw [abs_of_pos hap, mul_one_div, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hap _)]
  have hpow : a^(1/2 : ℝ)*a^(3/2 : ℝ) = a^2 := by
    rw [← Real.rpow_add hap]; norm_num
  calc
    _ ≤ (2*C*(16*a^(1/2 : ℝ)))*a^(3/2 : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog' (by positivity)) (Real.rpow_nonneg hap.le _)
    _ = 32*C*a^2 := by rw [← hpow]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd hC.le]


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma pigeonhole_radius {X : ℝ} (hX : 0 < X) (S : Finset ℝ) :
    ∃ R ∈ Set.Icc X (2 * X), ∀ g ∈ S, X / (2 * (S.card + 1 : ℝ)) ≤ |R - g| := by
  let M : ℕ := S.card
  let Rpt : ℕ → ℝ := fun j => X + ((2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ))) * X
  let δ : ℝ := X / (2 * (M + 1 : ℝ))
  have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδpos : 0 < δ := by positivity
  have hmem : ∀ j ∈ Finset.range (M + 1), Rpt j ∈ Set.Icc X (2 * X) := by
    intro j hj
    have hjlt : j < M + 1 := Finset.mem_range.mp hj
    have hjle : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j ≤ M by omega)
    constructor
    · dsimp [Rpt]
      have : 0 ≤ (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) * X := by positivity
      linarith
    · dsimp [Rpt]
      have hfrac : (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
  have hsep : ∀ j1 j2 : ℕ, j1 ≠ j2 → 2 * δ ≤ |Rpt j1 - Rpt j2| := by
    intro j1 j2 hne
    have hdiff : Rpt j1 - Rpt j2 = (((j1 : ℝ) - (j2 : ℝ)) / (M + 1 : ℝ)) * X := by
      dsimp [Rpt]; field_simp [hM1.ne']; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos hM1, abs_of_pos hX]
    have habs : (1 : ℝ) ≤ |(j1 : ℝ) - (j2 : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (j1 : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j2 : ℝ) + 1 ≤ (j1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    dsimp [δ]
    have h2δ : 2 * (X / (2 * (M + 1 : ℝ))) = (1 / (M + 1 : ℝ)) * X := by field_simp [hM1.ne']
    rw [h2δ]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs hM1.le) hX.le
  -- Every g ∈ S is within < δ of at most one j ∈ range (M + 1)
  let bad := (Finset.range (M + 1)).filter (fun j => ∃ g ∈ S, |Rpt j - g| < δ)
  have hbad_card : bad.card ≤ S.card := by
    have hchoose : ∀ j ∈ bad, ∃ g ∈ S, |Rpt j - g| < δ := fun j hj => (Finset.mem_filter.mp hj).2
    classical
    let f : ℕ → ℝ := fun j => if hj : j ∈ bad then (hchoose j hj).choose else 0
    refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun j1 hj1 j2 hj2 heq => ?_)
    · simp only [Finset.mem_coe] at hj ⊢
      dsimp [f]; rw [dif_pos hj]; exact (hchoose j hj).choose_spec.1
    · simp only [Finset.mem_coe] at hj1 hj2
      dsimp [f] at heq
      rw [dif_pos hj1, dif_pos hj2] at heq
      by_contra hne
      have h1 := (hchoose j1 hj1).choose_spec.2
      have h2 := (hchoose j2 hj2).choose_spec.2
      rw [← heq] at h2
      have htri : |Rpt j1 - Rpt j2| ≤ |Rpt j1 - (hchoose j1 hj1).choose| +
          |Rpt j2 - (hchoose j1 hj1).choose| := by
        have := abs_sub_le (Rpt j1) (hchoose j1 hj1).choose (Rpt j2)
        rwa [abs_sub_comm (hchoose j1 hj1).choose (Rpt j2)] at this
      have hs := hsep j1 j2 hne
      linarith
  have hlt : bad.card < (Finset.range (M + 1)).card := by
    rw [Finset.card_range]; dsimp [M]; omega
  obtain ⟨j, hj_mem, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Rpt j, hmem j hj_mem, fun g hg => ?_⟩
  by_contra hlt'
  push Not at hlt'
  exact hj_not (Finset.mem_filter.mpr ⟨hj_mem, g, hg, hlt'⟩)

private lemma finite_zeros_on_Icc (a T : ℝ) :
    Set.Finite {g : ℝ | a ≤ g ∧ g ≤ T ∧ L4 (1 / 2 + (g : ℂ) * Complex.I) = 0} := by
  let K : Set ℂ := (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * Complex.I) '' Set.Icc a T
  have hK_compact : IsCompact K := isCompact_Icc.image (by fun_prop)
  let Z : Set ℂ := {z ∈ K | L4 z = 0}
  have hZ_closed : IsClosed Z :=
    hK_compact.isClosed.inter (isClosed_eq L4_differentiable.continuous continuous_const)
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed (Set.sep_subset K _)
  have hZ_discrete : ∀ z ∈ Z, ∃ U ∈ 𝓝 z, U ∩ Z = {z} := by
    intro z hz
    have hne_all : ¬ Set.EqOn L4 0 Set.univ := fun heq =>
      L4_real_ne_zero (by norm_num : (0 : ℝ) < 1) (heq (Set.mem_univ (1 : ℂ)))
    have han : AnalyticOnNhd ℂ L4 Set.univ :=
      L4_differentiable.differentiableOn.analyticOnNhd isOpen_univ
    have hnotfreq : ¬ ∃ᶠ w in 𝓝[≠] z, L4 w = 0 := fun hfreq =>
      hne_all (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ z) hfreq)
    rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnotfreq
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp hnotfreq
    refine ⟨U, hU_open.mem_nhds hzU, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwU, hwZ⟩
      by_contra hwne
      exact hU_sub w hwU hwne hwZ.2
    · rintro rfl; exact ⟨hzU, hz⟩
  have hZ_fin : Z.Finite := by
    have hopen_cov : Z ⊆ ⋃ z : Z, interior (hZ_discrete z.1 z.2).choose := fun z hz =>
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hZ_discrete z hz).choose_spec.1⟩
    obtain ⟨F, hF⟩ := hZ_compact.elim_finite_subcover
      (fun z : Z => interior (hZ_discrete z.1 z.2).choose)
      (fun z => isOpen_interior) hopen_cov
    have hsub : Z ⊆ F.image Subtype.val := by
      intro w hw
      have hwU := hF hw
      simp only [Set.mem_iUnion] at hwU
      obtain ⟨z, hzF, hwint⟩ := hwU
      have hwmem : w ∈ (hZ_discrete z.1 z.2).choose ∩ Z := ⟨interior_subset hwint, hw⟩
      rw [(hZ_discrete z.1 z.2).choose_spec.2, Set.mem_singleton_iff] at hwmem
      subst hwmem
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hzF)
    exact (F.image Subtype.val).finite_toSet.subset hsub
  have hinj : Set.InjOn (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * Complex.I)
      {g : ℝ | a ≤ g ∧ g ≤ T ∧ L4 (1 / 2 + (g : ℂ) * Complex.I) = 0} := by
    intro g1 _ g2 _ heq
    have := congrArg Complex.im heq
    simpa using this
  refine Set.Finite.of_finite_image (hZ_fin.subset ?_) hinj
  rintro _ ⟨g, ⟨hg0, hgT, hgz⟩, rfl⟩
  exact ⟨⟨g, ⟨hg0, hgT⟩, rfl⟩, hgz⟩

private lemma finite_zeros_on_Ioc (T : ℝ) :
    Set.Finite {g : ℝ | 0 < g ∧ g ≤ T ∧ L4 (1 / 2 + (g : ℂ) * Complex.I) = 0} :=
  (finite_zeros_on_Icc 0 T).subset (fun _ h => ⟨h.1.le,h.2⟩)

private lemma multiplicity_pos_of_zero {z : ℂ} (hz : L4 z = 0) :
    0 < (analyticOrderAt L4 z).toNat := by
  apply ENat.toNat_pos (fun h => (L4_differentiable.analyticAt z).analyticOrderAt_eq_zero.mp h hz)
  rw [ne_eq, analyticOrderAt_eq_top]
  intro hev
  have h := (L4_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hev
  exact L4_real_ne_zero (by norm_num : (0 : ℝ) < 1) (h (Set.mem_univ (1 : ℂ)))

/-- Each unit interval above height two contains a height separated from the ordinates
of all critical-line zeros by a reciprocal logarithm. -/
theorem exists_separated_height :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 2 ≤ T → ∃ t ∈ Set.Icc T (T+1),
      ∀ γ : ℝ, L4 (1/2 + (γ : ℂ) * I) = 0 → c / Real.log (T+2) ≤ |t-γ| := by
  classical
  obtain ⟨C, hC, hcount⟩ := critical_line_unit_count
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := C + 1 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1/(4*K), by positivity, fun T hT => ?_⟩
  let S : Finset ℝ := (finite_zeros_on_Ioc (T+1)).toFinset.filter (T ≤ ·)
  have hmem (γ : ℝ) : γ ∈ S ↔ γ ∈ Set.Icc T (T+1) ∧ L4 (1/2 + (γ : ℂ)*I) = 0 := by
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, hu, hz⟩, hl⟩; exact ⟨⟨hl, hu⟩, hz⟩
    · rintro ⟨⟨hl, hu⟩, hz⟩; exact ⟨⟨by linarith, hu, hz⟩, hl⟩
  have hcnt := hcount T S (by
    intro γ hγ
    obtain ⟨⟨hl, hu⟩, _⟩ := (hmem γ).mp hγ
    exact abs_le.mpr (by constructor <;> linarith))
  rw [abs_of_pos (by linarith : 0 < T)] at hcnt
  have hcard : (S.card : ℝ) ≤ C * Real.log (T+2) := by
    refine le_trans ?_ hcnt
    calc
      _ = ∑ _γ ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun γ hγ => by
        exact_mod_cast (show 1 ≤ (analyticOrderAt L4 (1/2 + (γ : ℂ)*I)).toNat from
          multiplicity_pos_of_zero ((hmem γ).mp hγ).2)
  have hlarge : 1 ≤ 1 / Real.log 2 * Real.log (T+2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ T+2)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2, one_mul]
    exact h
  have hscale : (S.card : ℝ)+1 ≤ K * Real.log (T+2) := by
    dsimp [K]; nlinarith
  let shift : ℝ ↪ ℝ := ⟨fun γ => γ - (T-1/4), fun _ _ h => sub_left_inj.mp h⟩
  obtain ⟨R, ⟨hR1, hR2⟩, hR⟩ := pigeonhole_radius (by norm_num : (0 : ℝ) < 1/2) (S.map shift)
  have hden : 0 < (S.card : ℝ)+1 := by positivity
  have hsep : 1/(4*K) / Real.log (T+2) ≤ (1/2)/(2*((S.card : ℝ)+1)) := by
    rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) (Real.log_pos (by linarith))) (by positivity)]
    linarith
  have hsmall : (1/2 : ℝ)/(2*((S.card : ℝ)+1)) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) S.card]
  refine ⟨T-1/4+R, ⟨by linarith, by linarith⟩, fun γ hγ => ?_⟩
  by_cases hin : γ ∈ Set.Icc T (T+1)
  · have h := hR (shift γ) (Finset.mem_map.mpr ⟨γ, (hmem γ).mpr ⟨hin,hγ⟩, rfl⟩)
    rw [Finset.card_map] at h
    change _ ≤ |R - (γ - (T-1/4))| at h
    rw [show T-1/4+R-γ = R-(γ-(T-1/4)) by ring]
    exact hsep.trans h
  · apply (hsep.trans hsmall).trans
    simp only [Set.mem_Icc, not_and_or, not_le] at hin
    rcases hin with hl | hu
    · rw [abs_of_nonneg (by linarith : 0 ≤ T-1/4+R-γ)]; linarith
    · rw [abs_of_nonpos (by linarith : T-1/4+R-γ ≤ 0)]; linarith

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset MeasureTheory Asymptotics
open scoped ArithmeticFunction

noncomputable def twistedPsi (x : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, χ4 (n : ZMod 4) * (Λ n : ℂ)


private lemma norm_twist_le (n : ℕ) : ‖χ4 (n : ZMod 4) * (Λ n : ℂ)‖ ≤ Λ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ4.norm_le_one _)


/-- Laplace transform on the half-plane of absolute convergence. -/
theorem laplace_twistedPsi {s : ℂ} (hs : 1 < s.re) :
    -deriv L4 s / L4 s = s * ∫ u in Set.Ioi (0 : ℝ),
      twistedPsi (Real.exp u) * Complex.exp (-(s * (u : ℂ))) := by
  let f : ℕ → ℂ := fun n => χ4 (n : ZMod 4) * (Λ n : ℂ)
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n => (n : ℝ)^(1 : ℝ) := by
    refine isBigO_iff.mpr ⟨Real.log 4 + 4, .of_forall fun n => ?_⟩
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    refine (sum_le_sum fun k _ => norm_twist_le k).trans ?_
    convert! Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n) using 1
    simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]
  have hL : -deriv L4 s / L4 s = LSeries f s := by
    rw [L4, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ4 hs,
      DirichletCharacter.LFunction_eq_LSeries χ4 hs]
    exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ4 hs).symm
  rw [hL, LSeries_eq_mul_integral' f zero_le_one hs hO]
  congr 1
  have he : ∀ x : ℝ, ∑ k ∈ Icc 1 ⌊x⌋₊, f k = twistedPsi x := by
    intro x
    simp [twistedPsi, f, ← Finset.Icc_add_one_left_eq_Ioc]
  simp_rw [he]
  have hsub := integral_comp_exp_Ioi (fun t : ℝ => twistedPsi t * (t : ℂ)^(-(s+1))) 0
  rw [Real.exp_zero] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [Complex.real_smul, Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    show Complex.log (Complex.exp (u : ℂ)) = (u : ℂ) by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1
end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset


end OMA.ChebyshevZeroCount


noncomputable section
namespace OMA.ChebyshevLocal
open Complex MeasureTheory Set Filter Topology Metric

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

set_option maxHeartbeats 2000000 in
theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

set_option maxHeartbeats 2000000 in
theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]

private lemma norm_center_prod {c : ℂ} (Z : List ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c (11/6)) :
    ‖(Z.map (fun ρ => blaschkeFactor c (15/8) ρ c)).prod‖ ≤ (44/45 : ℝ)^Z.length := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ]
    rw [mul_comm, blaschkeFactor_norm_center (by norm_num)]
    apply mul_le_mul (ih (fun ρ hρ => hZ _ (List.mem_cons_of_mem _ hρ))) _ (by positivity)
      (by positivity)
    have h := hZ a (List.mem_cons_self ..)
    rw [mem_closedBall, dist_eq_norm] at h
    linarith

private lemma deriv_zero_free_factor {h : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hd : DifferentiableOn ℂ h (ball c (11/6)))
    (hn : ∀ w ∈ ball c (11/6), h w ≠ 0)
    (hA : ∀ w ∈ ball c (11/6), ‖h w‖ ≤ A * ‖h c‖)
    (hz : z ∈ closedBall c (7/4)) :
    ‖deriv h z / h z‖ ≤ 5000 * Real.log A := by
  obtain ⟨L,h0,hL,he⟩ := exists_holomorphic_log_ball (by norm_num) hd hn
  have hLd : DifferentiableOn ℂ L (ball c (11/6)) :=
    fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
  have hc : 0 < ‖h c‖ := norm_pos_iff.mpr (hn _ (mem_ball_self (by norm_num)))
  have hre : ∀ w ∈ ball c (11/6), (L w).re ≤ Real.log A := by
    intro w hw
    have hpos := norm_pos_iff.mpr (div_ne_zero (hn _ hw) (norm_pos_iff.mp hc))
    have hh : ‖h w / h c‖ ≤ A := by rw [norm_div, div_le_iff₀ hc]; exact hA _ hw
    have hh' := Real.log_le_log hpos hh
    rwa [← he w hw, Complex.norm_exp, Real.log_exp] at hh'
  have hsub : closedBall z (1/24) ⊆ ball c (11/6) := by
    intro w hw
    rw [mem_ball]
    linarith [dist_triangle w z c, mem_closedBall.mp hw, mem_closedBall.mp hz]
  have hdiff := hLd.diffContOnCl_ball hsub
  have hbound : ∀ w ∈ sphere z (1/24), ‖L w‖ ≤ 86 * Real.log A := by
    intro w hw
    have hw' : ‖w-c‖ ≤ 43/24 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w z c, mem_sphere.mp hw, mem_closedBall.mp hz]
    have hh := borelCaratheodory_sub_center (by norm_num) (by norm_num) hLd hre hw'
    rw [h0, sub_zero, zero_re, sub_zero] at hh
    norm_num at hh
    linarith
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdiff hbound
  have hz' : z ∈ ball c (11/6) := hsub (mem_closedBall_self (by norm_num))
  rw [(hL _ hz').deriv] at hh
  linarith [hre c (mem_ball_self (by norm_num)), show (L c).re = 0 by simp [h0]]

private def reflectionTerm (c ρ z : ℂ) :=
  starRingEnd ℂ (ρ-c) / ((15/8 : ℂ)^2 - starRingEnd ℂ (ρ-c)*(z-c))

private lemma norm_reflectionTerm {c ρ z : ℂ} (hρ : ρ ∈ closedBall c (11/6))
    (hz : z ∈ closedBall c (7/4)) : ‖reflectionTerm c ρ z‖ ≤ 8 := by
  rw [mem_closedBall, dist_eq_norm] at hρ hz
  have hm := mul_le_mul hρ hz (norm_nonneg _) (by norm_num)
  have h := norm_sub_norm_le ((15/8 : ℂ)^2) (starRingEnd ℂ (ρ-c)*(z-c))
  rw [norm_pow, norm_mul, Complex.norm_conj] at h
  rw [norm_div] at h
  norm_num only [Complex.norm_ofNat, Nat.cast_ofNat] at h
  unfold reflectionTerm
  rw [norm_div, Complex.norm_conj, div_le_iff₀ (by linarith)]
  linarith

private lemma factor_deriv {c ρ z : ℂ} (hρ : ρ ∈ closedBall c (11/6))
    (hz : z ∈ closedBall c (7/4)) (hn : z ≠ ρ) :
    HasDerivAt (blaschkeFactor c (15/8) ρ)
      (blaschkeFactor c (15/8) ρ z * (1/(z-ρ) + reflectionTerm c ρ z)) z := by
  rw [mem_closedBall, dist_eq_norm] at hρ hz
  have hden := blaschkeFactor_denom_ne_zero (R := 15/8) (by norm_num)
    (lt_of_le_of_lt hρ (by norm_num)) (hz.trans (by norm_num))
  push_cast at hden
  have h := ((((hasDerivAt_id z).sub_const ρ).const_mul (15/8 : ℂ)).div
    ((((hasDerivAt_id z).sub_const c).const_mul (starRingEnd ℂ (ρ-c))).const_sub ((15/8 : ℂ)^2))
    hden)
  unfold blaschkeFactor
  push_cast
  apply h.congr_deriv
  let D := (15/8 : ℂ)^2 - starRingEnd ℂ (ρ-c)*(z-c)
  let u := z-ρ
  let v := starRingEnd ℂ (ρ-c)
  change (15/8 * 1 * D - 15/8 * u * -(v*1)) / D^2 = (15/8 * u / D) * (1/u + v/D)
  have hD : D ≠ 0 := hden
  have hu : u ≠ 0 := sub_ne_zero.mpr hn
  field_simp [hD,hu]
  ring

private lemma sum_reflections_bound {c z : ℂ} (Z : List ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c (11/6)) (hz : z ∈ closedBall c (7/4)) :
    ‖(Z.map (fun ρ => reflectionTerm c ρ z)).sum‖ ≤ 8 * Z.length := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h := ih (fun ρ hρ => hZ _ (List.mem_cons_of_mem _ hρ))
    linarith [norm_add_le (reflectionTerm c a z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
      norm_reflectionTerm (hZ _ (List.mem_cons_self ..)) hz]

/-- Removing the nearby zeros leaves a logarithmic derivative controlled by the
logarithm of the maximum modulus relative to its central value. Repeated roots appear
repeatedly in the list of linear fractions. -/
theorem local_poles {f : ℂ → ℂ} {c : ℂ} {A : ℝ} (hA : 1 ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall c (15/8))) (hc : f c ≠ 0)
    (hmax : ∀ w ∈ sphere c (15/8), ‖f w‖ ≤ A * ‖f c‖) :
    ∃ Z : List ℂ,
      (∀ ρ ∈ Z, ρ ∈ closedBall c (11/6) ∧ f ρ = 0) ∧
      (Z.length : ℝ) ≤ Real.log A / Real.log (45/44) ∧
      ∀ z ∈ closedBall c (7/4), f z ≠ 0 →
        ‖deriv f z / f z - (Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤
          (5000 + 8 / Real.log (45/44)) * Real.log A := by
  obtain ⟨Z,h,hZ,_,hhol,hnz,hfac,hbound⟩ := exists_blaschke_factorization
    (r := 11/6) (by norm_num) (by norm_num) hf hc hmax
  let P := fun w => (Z.map (fun ρ => blaschkeFactor c (15/8) ρ w)).prod
  have hcen : f c = h c * P c := hfac _ (mem_closedBall_self (by norm_num))
  have hncen := congrArg norm hcen
  rw [norm_mul] at hncen
  have hZr := fun ρ hρ => (hZ ρ hρ).1
  have hP := norm_center_prod Z hZr
  change ‖P c‖ ≤ _ at hP
  have hP1 : (44/45:ℝ)^Z.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hch : ‖f c‖ ≤ ‖h c‖ := by
    rw [hncen]; exact mul_le_of_le_one_right (norm_nonneg _) (hP.trans hP1)
  have hA' := hbound c (mem_closedBall_self (by norm_num))
  have hunit : 1 ≤ A * (44/45 : ℝ)^Z.length := by
    apply le_of_mul_le_mul_left (a := ‖f c‖) _ (norm_pos_iff.mpr hc)
    rw [mul_one]
    calc
      ‖f c‖ = ‖h c‖ * ‖P c‖ := hncen
      _ ≤ (A * ‖f c‖) * (44/45 : ℝ)^Z.length :=
        mul_le_mul hA' hP (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hlog := Real.log_le_log zero_lt_one hunit
  rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_pow,
    show Real.log (44/45) = -Real.log (45/44) by
      rw [← Real.log_inv]; congr 1; norm_num] at hlog
  have hlength : (Z.length : ℝ) ≤ Real.log A / Real.log (45/44) := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
  refine ⟨Z, fun ρ hρ => ⟨hZr _ hρ,(hZ _ hρ).2.2⟩, hlength, ?_⟩
  intro z hz hfz
  have hsmall : ball c (11/6) ⊆ closedBall c (15/8) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hzbig : z ∈ ball c (15/8) :=
    closedBall_subset_ball (by norm_num : (7/4 : ℝ) < 15/8) hz
  have hhz := hnz z (closedBall_subset_closedBall (by norm_num) hz)
  have hhd := (hhol _ (ball_subset_closedBall hzbig)).differentiableAt
  have hb := deriv_zero_free_factor (hhol.differentiableOn.mono hsmall)
    (fun w hw => hnz w (ball_subset_closedBall hw))
    (fun w hw => (hbound w (hsmall hw)).trans (mul_le_mul_of_nonneg_left hch (by linarith))) hz
  let B := fun ρ => blaschkeFactor c (15/8) ρ
  let d := fun ρ => 1/(z-ρ) + reflectionTerm c ρ z
  have hzp (ρ : ℂ) (hρ : ρ ∈ Z) : z ≠ ρ := fun he => hfz (he ▸ (hZ _ hρ).2.2)
  have hden (ρ : ℂ) (hρ : ρ ∈ Z) : B ρ z ≠ 0 := by
    have hr : ‖ρ-c‖ ≤ 11/6 := by simpa [mem_closedBall,dist_eq_norm] using hZr _ hρ
    have hzB : ‖z-c‖ ≤ 15/8 := by simpa [dist_eq_norm] using (mem_ball.mp hzbig).le
    have hd := blaschkeFactor_denom_ne_zero (R := 15/8) (by norm_num)
      (lt_of_le_of_lt hr (by norm_num)) hzB
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hzp _ hρ))) hd
  have hPd := hasDerivAt_logDeriv_list_prod (L := Z) (s₀ := z) (F := B)
    (F' := fun ρ => B ρ z * d ρ) (fun ρ hρ => factor_deriv (hZr _ hρ) hz (hzp _ hρ)) hden
  have heq : (Z.map (fun ρ => B ρ z * d ρ / B ρ z)) = Z.map d :=
    List.map_congr_left fun ρ hρ => mul_div_cancel_left₀ _ (hden _ hρ)
  rw [heq] at hPd
  have hev : f =ᶠ[𝓝 z] fun w => h w * P w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hzbig) fun w hw => hfac _ (ball_subset_closedBall hw)
  have hd := (hhd.hasDerivAt.mul hPd).congr_of_eventuallyEq hev
  have hfact : f z = h z * P z := hev.eq_of_nhds
  have hpnz : P z ≠ 0 := right_ne_zero_of_mul (hfact ▸ hfz)
  have hsplit : (Z.map d).sum = (Z.map (fun ρ => 1/(z-ρ))).sum +
      (Z.map (fun ρ => reflectionTerm c ρ z)).sum := by
    simp [d, List.sum_map_add]
  have hrewrite : deriv f z / f z - (Z.map (fun ρ => 1/(z-ρ))).sum =
      deriv h z / h z + (Z.map (fun ρ => reflectionTerm c ρ z)).sum := by
    rw [hd.deriv,hfact]
    change (deriv h z * P z + h z * (P z * (Z.map d).sum)) / _ - _ = _
    rw [hsplit]; field_simp; ring
  rw [hrewrite]
  have hn := sum_reflections_bound Z hZr hz
  linarith [norm_add_le (deriv h z / h z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
    show 8 * (Real.log A / Real.log (45/44)) = (8 / Real.log (45/44)) * Real.log A by ring]
end OMA.ChebyshevLocal
end

namespace OMA.ChebyshevZeroCount

/-- A local partial-fraction estimate with a uniform logarithmic error, valid
up to distance seven quarters from the center and away from poles. -/
theorem logDeriv_L4_local_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      let c : ℂ := 2 + I * (t : ℂ)
      ∃ Z : List ℂ, (∀ ρ ∈ Z, ρ ∈ closedBall c (11/6) ∧ L4 ρ = 0) ∧
        (Z.length : ℝ) ≤ C * Real.log (|t|+2) ∧
        ∀ z ∈ closedBall c (7/4), L4 z ≠ 0 →
          ‖deriv L4 z / L4 z - (Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤ C * Real.log (|t|+2) := by
  obtain ⟨a,ha,hgrow⟩ := norm_L4_le_of_re_ge (by norm_num : (0:ℝ)<1/8)
  obtain ⟨b,hb,hlower⟩ := norm_LFunction_two_lower χ4
  let K := max 1 (2*a/b)
  have hK : 1 ≤ K := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < Real.log (45/44) := Real.log_pos (by norm_num)
  let V := Real.log K / Real.log 2 + 1
  have hlogK := Real.log_nonneg hK
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨(5000+8/Real.log (45/44))*V, by positivity, fun t => ?_⟩
  let c : ℂ := 2 + I * (t : ℂ)
  have hc : c.re = 2 := by simp [c]
  have hcsize : ‖c‖ ≤ 2 + |t| := by simpa [c] using norm_add_le (2:ℂ) (I*(t:ℂ))
  have hlow : b ≤ ‖L4 c‖ := hlower _ hc
  let A := K*(|t|+2)
  have ht := abs_nonneg t
  have hA : 1 ≤ A := by
    dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ |t|+2 by positivity)]
  have hmax : ∀ w ∈ sphere c (15/8), ‖L4 w‖ ≤ A*‖L4 c‖ := by
    intro w hw
    have hdist : ‖w-c‖ = 15/8 := by simpa [mem_sphere,dist_eq_norm] using hw
    have hdiff := Complex.abs_re_le_norm (w-c)
    rw [sub_re,hc,hdist] at hdiff
    have hre : 1/8 ≤ w.re := by linarith [(abs_le.mp hdiff).1]
    have hnorm := norm_add_le (w-c) c
    rw [sub_add_cancel,hdist] at hnorm
    have hKb : 2*a ≤ K*b := (div_le_iff₀ hb).mp (le_max_right _ _)
    calc
      ‖L4 w‖ ≤ a*‖w‖ := hgrow w hre
      _ ≤ (2*a)*(|t|+2) := by
        have hwsize : ‖w‖ ≤ 2*(|t|+2) := by linarith
        linarith [mul_le_mul_of_nonneg_left hwsize ha.le]
      _ ≤ K*b*(|t|+2) := mul_le_mul_of_nonneg_right hKb (by positivity)
      _ = A*b := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by linarith)
  obtain ⟨Z,hZ,hlen,happrox⟩ := OMA.ChebyshevLocal.local_poles hA
    (fun w _ => L4_differentiable.analyticAt w) (norm_pos_iff.mp (hb.trans_le hlow)) hmax
  have htlog : Real.log 2 ≤ Real.log (|t|+2) := Real.log_le_log (by norm_num) (by linarith)
  have hlogA : Real.log A ≤ V * Real.log (|t|+2) := by
    rw [show A = K*(|t|+2) by rfl, Real.log_mul (by linarith) (by positivity)]
    have hs := mul_le_mul_of_nonneg_left htlog (div_nonneg hlogK hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hs
    dsimp [V]; linarith
  refine ⟨Z,hZ,?_, fun z hz hn => (happrox z hz hn).trans ?_⟩
  · have hC : 1 / Real.log (45/44) ≤ 5000 + 8/Real.log (45/44) := by
      linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hD.le,
        show 8/Real.log (45/44) = 8*(1/Real.log (45/44)) by ring]
    calc
      (Z.length : ℝ) ≤ _ := hlen
      _ = (1 / Real.log (45/44)) * Real.log A := by ring
      _ ≤ (5000+8/Real.log (45/44))*(V*Real.log (|t|+2)) :=
        mul_le_mul hC hlogA (Real.log_nonneg hA) (by positivity)
      _ = _ := by ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogA (by positivity)

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma norm_poles_sum {z : ℂ} {d : ℝ} (Z : List ℂ)
    (hd : 0 < d) (hZ : ∀ ρ ∈ Z, d ≤ ‖z-ρ‖) :
    ‖(Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤ Z.length / d := by
  induction Z with
  | nil => simp
  | cons ρ Z ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h := ih (fun w hw => hZ w (List.mem_cons_of_mem _ hw))
    have hp : ‖1/(z-ρ)‖ ≤ 1/d := by
      rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hd (hZ _ (List.mem_cons_self ..))
    rw [add_div]
    linarith [norm_add_le (1/(z-ρ)) ((Z.map (fun w => 1/(z-w))).sum)]

/-- Distance to the critical-line zeros controls the logarithmic derivative throughout
the strip used for the rectangular contour. -/
theorem logDeriv_L4_strip_bound
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (d : ℝ), 1/4 ≤ z.re → z.re ≤ 2 → 0 < d →
      (∀ γ : ℝ, L4 (1/2 + (γ:ℂ)*I) = 0 → d ≤ ‖z-(1/2 + (γ:ℂ)*I)‖) →
      ‖deriv L4 z / L4 z‖ ≤ C * Real.log (|z.im|+2) * (1+1/d) := by
  obtain ⟨C,hC,happrox⟩ := logDeriv_L4_local_approx
  refine ⟨C,hC,?_⟩
  intro z d hσ hσ' hd hgap
  by_cases hn : L4 z = 0
  · rw [hn, div_zero, norm_zero]
    have : 0 ≤ Real.log (|z.im|+2) := Real.log_nonneg (by linarith [abs_nonneg z.im])
    positivity
  obtain ⟨Z,hZ,hlen,herr⟩ := happrox z.im
  let c : ℂ := 2+I*(z.im:ℂ)
  have hdist : z ∈ closedBall c (7/4) := by
    rw [mem_closedBall,dist_eq_norm]
    have he : z-c = ((z.re-2 : ℝ):ℂ) := by apply Complex.ext <;> simp [c]
    rw [he,Complex.norm_real,Real.norm_of_nonpos (by linarith)]; linarith
  have hlist : ∀ ρ ∈ Z, d ≤ ‖z-ρ‖ := by
    intro ρ hρ
    obtain ⟨hr,hr0⟩ := hZ ρ hρ
    have hρre := Complex.abs_re_le_norm (ρ-c)
    have hr' : ‖ρ-c‖ ≤ 11/6 := by simpa [c,mem_closedBall,dist_eq_norm] using hr
    have hc : c.re = 2 := by simp [c]
    rw [sub_re,hc] at hρre
    have hp : 0 < ρ.re := by linarith [(abs_le.mp (hρre.trans hr')).1]
    have hlt : ρ.re < 1 := by
      by_contra! h
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h hr0
    have hline : (1/2 + (ρ.im : ℂ)*I) = ρ := by
      apply Complex.ext <;> simp [hGRH _ hp hlt hr0]
    simpa only [hline] using hgap ρ.im (by rw [hline]; exact hr0)
  have he := herr z hdist hn
  have hs := norm_poles_sum Z hd hlist
  have hlen' := div_le_div_of_nonneg_right hlen hd.le
  have htri := norm_add_le (deriv L4 z / L4 z - (Z.map (fun ρ => 1/(z-ρ))).sum)
    ((Z.map (fun ρ => 1/(z-ρ))).sum)
  rw [sub_add_cancel] at htri
  calc
    _ ≤ C * Real.log (|z.im|+2) + C * Real.log (|z.im|+2) / d := by linarith
    _ = _ := by ring


theorem logDeriv_L4_horizontal_bound
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ t ∈ Set.Icc T (T+1),
      ∀ z : ℂ, 1/4 ≤ z.re → z.re ≤ 2 → |z.im| = t →
        L4 z ≠ 0 ∧ ‖deriv L4 z / L4 z‖ ≤ C * Real.log (t+2)^2 := by
  obtain ⟨C,hC,h⟩ := logDeriv_L4_strip_bound hGRH
  obtain ⟨a,ha,hsep⟩ := exists_separated_height
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C*(1/Real.log 2+1/a), by positivity, ?_⟩
  intro T hT
  obtain ⟨t,ht,hgap⟩ := hsep T hT
  refine ⟨t,ht,?_⟩
  intro z hz hz' him
  have hlog : 0 < Real.log (T+2) := Real.log_pos (by linarith)
  have hlog' := Real.log_le_log (by linarith : 0 < T+2) (by linarith [ht.1] : T+2 ≤ t+2)
  have hgap' (γ : ℝ) (hγ : L4 (1/2 + (γ:ℂ)*I) = 0) :
      a/Real.log (T+2) ≤ ‖z-(1/2 + (γ:ℂ)*I)‖ := by
    have hv := Complex.abs_im_le_norm (z-(1/2 + (γ:ℂ)*I))
    simp only [sub_im, add_im, div_ofNat_im, one_im, zero_div, zero_add, mul_I_im, ofReal_re] at hv
    by_cases hs : 0 ≤ z.im
    · rw [abs_of_nonneg hs] at him
      exact (hgap γ hγ).trans (him ▸ hv)
    · rw [abs_of_neg (lt_of_not_ge hs)] at him
      have hg : L4 (1/2 + ((-γ:ℝ):ℂ)*I) = 0 := by
        have he := L4_conj (1/2 + (γ:ℂ)*I)
        rw [hγ,map_zero] at he
        simpa only [map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_ofReal,
          Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg] using he
      have := hgap (-γ) hg
      rw [← him, sub_neg_eq_add] at this
      simpa only [show -z.im + γ = -(z.im-γ) by ring, abs_neg] using this.trans
        (by simpa only [show -z.im + γ = -(z.im-γ) by ring, abs_neg] using hv)
  have hd : 0 < a/Real.log (T+2) := by positivity
  constructor
  · intro hn
    have hlt : z.re < 1 := by
      by_contra! h1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h1 hn
    have he : (1/2 + (z.im:ℂ)*I) = z := by apply Complex.ext <;> simp [hGRH z (by linarith) hlt hn]
    have hh := hgap' z.im (by rw [he]; exact hn)
    rw [he, sub_self, norm_zero] at hh
    linarith
  · have hh := h z _ hz hz' hd hgap'
    rw [him] at hh
    have htl : Real.log 2 ≤ Real.log (t+2) := Real.log_le_log (by norm_num) (by linarith [ht.1])
    have hu : 1 ≤ Real.log (t+2)/Real.log 2 := (one_le_div hl2).mpr htl
    have hh' : 1+1/(a/Real.log (T+2)) ≤
        (1/Real.log 2+1/a)*Real.log (t+2) := by
      rw [one_div_div]
      have hh'' := div_le_div_of_nonneg_right hlog' ha.le
      linarith [show (1/Real.log 2+1/a)*Real.log (t+2) =
        Real.log (t+2)/Real.log 2 + Real.log (t+2)/a by ring]
    exact hh.trans ((mul_le_mul_of_nonneg_left hh' (mul_nonneg hC.le (hl2.le.trans htl))).trans_eq (by ring))

end OMA.ChebyshevZeroCount

noncomputable section
namespace OMA.ChebyshevZeroCount
open Complex MeasureTheory Set Filter Topology Metric

/-- The Mellin transform of the triangle kernel, with the removable singularity filled in. -/
def Khat (M : ℝ) (w : ℂ) : ℂ := (dslope Complex.sinh 0 ((M:ℂ)*w/2))^2

lemma Khat_differentiable (M : ℝ) : Differentiable ℂ (Khat M) := by
  have hd : Differentiable ℂ (dslope Complex.sinh 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
    exact Complex.differentiable_sinh.differentiableOn
  exact (hd.comp (show Differentiable ℂ (fun w : ℂ => (M:ℂ)*w/2) by fun_prop)).pow 2

@[simp] lemma Khat_zero (M : ℝ) : Khat M 0 = 1 := by
  simp [Khat, dslope_same, Complex.deriv_sinh]

lemma Khat_eq {M : ℝ} {w : ℂ} (h : (M:ℂ)*w/2 ≠ 0) :
    Khat M w = (Complex.sinh ((M:ℂ)*w/2) / ((M:ℂ)*w/2))^2 := by
  rw [Khat, dslope_of_ne _ h, slope_def_module]
  simp [div_eq_inv_mul]


private lemma affine_exp_integral (a b w : ℂ) (hw : w ≠ 0) (l r : ℝ) :
    (∫ u in l..r, (a+b*(u:ℂ))*cexp (w*(u:ℂ))) =
      (a+b*(r:ℂ)-b/w)*cexp (w*(r:ℂ))/w -
      (a+b*(l:ℂ)-b/w)*cexp (w*(l:ℂ))/w := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u _
    have hu : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hd := (((hu.const_mul b).const_add a).sub_const (b/w)).mul (hu.const_mul w).cexp
    apply (hd.div_const w).congr_deriv
    field_simp; ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Exact two-sided Laplace transform at a nonzero frequency. -/
lemma triangle_laplace {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w ≠ 0) :
    (∫ u in (-M)..M, (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) = Khat M w := by
  have hMc : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hi (l r : ℝ) : IntervalIntegrable
      (fun u => (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) volume l r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-M) 0) (hi 0 M)]
  have hm : (∫ u in (-M)..0, (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) =
      ∫ u in (-M)..0, (1/(M:ℂ)+(1/(M:ℂ)^2)*(u:ℂ))*cexp (w*(u:ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    dsimp only
    rw [abs_of_nonpos hu.2]
    push_cast
    field_simp; ring
  have hp : (∫ u in (0:ℝ)..M, (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) =
      ∫ u in (0:ℝ)..M, (1/(M:ℂ)+(-1/(M:ℂ)^2)*(u:ℂ))*cexp (w*(u:ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hM.le] at hu
    dsimp only
    rw [abs_of_nonneg hu.1]
    push_cast
    field_simp; ring
  rw [hm,hp,affine_exp_integral _ _ _ hw,affine_exp_integral _ _ _ hw,
    Khat_eq (div_ne_zero (mul_ne_zero hMc hw) two_ne_zero),Complex.sinh]
  let v := (M:ℂ)*w/2
  have hep : cexp (w*(M:ℂ)) = cexp v ^ 2 := by rw [pow_two,← Complex.exp_add]; congr 1; dsimp [v]; ring
  have hem : cexp (w*(-(M:ℂ))) = (cexp v)⁻¹ ^ 2 := by
    rw [← Complex.exp_neg, pow_two, ← Complex.exp_add]; congr 1; dsimp [v]; ring
  simp only [Complex.ofReal_zero,Complex.ofReal_neg,mul_zero,Complex.exp_zero,mul_one,add_zero]
  rw [hep,hem,show (M:ℂ)*w/2 = v from rfl,Complex.exp_neg]
  field_simp [Complex.exp_ne_zero, show v ≠ 0 from div_ne_zero (mul_ne_zero hMc hw) two_ne_zero]
  dsimp [v]
  ring

end OMA.ChebyshevZeroCount
end

namespace OMA.ChebyshevZeroCount
open OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1

noncomputable def normalizedPsi (y : ℝ) : ℝ :=
  Real.exp (-(y/2)) * (twistedPsi (Real.exp y)).re


noncomputable def smoothedPsi (M y : ℝ) : ℝ :=
  ∫ u in (-M)..M, ((1-|u|/M)/M)*normalizedPsi (y-u)


private lemma intervalIntegrable_floor_exp (F : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => F ⌊Real.exp x⌋₊) volume a b := by
  let K := ⌊Real.exp (max a b)⌋₊
  have hm := (measurable_of_countable F).comp (Nat.floor_mono.measurable.comp Real.continuous_exp.measurable)
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable
    (∑ j ∈ Finset.range (K+1), ‖F j‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' : x ≤ max a b := hx.2
  exact Finset.single_le_sum (fun j _ => norm_nonneg (F j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (Real.exp_le_exp.mpr hx'))))

private lemma normalizedPsi_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable normalizedPsi volume a b := by
  let F : ℕ → ℝ := fun n => (twistedPsi (n:ℝ)).re
  have he : normalizedPsi = fun x => Real.exp (-(x/2)) * F ⌊Real.exp x⌋₊ := by
    funext x; simp [normalizedPsi,F,twistedPsi]
  rw [he]
  exact (intervalIntegrable_floor_exp F a b).continuousOn_mul (by fun_prop)


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Complex

private noncomputable def contourMultiplier (M y : ℝ) (s : ℂ) :=
  -cexp ((y:ℂ)*(s-1/2)) * Khat M (s-1/2) / s


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1

lemma norm_Khat_le {M : ℝ} (hM : 0 < M) (w : ℂ) :
    ‖Khat M w‖ ≤ Real.exp (M*|w.re|) := by
  by_cases hw : w = 0
  · simp [hw]
  rw [← triangle_laplace hM hw]
  let K := fun u : ℝ => (1-|u|/M)/M
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hij : -M ≤ M := by linarith
  have hb (u : ℝ) (hu : u ∈ Set.Icc (-M) M) :
      ‖(K u:ℂ)*cexp (w*(u:ℂ))‖ ≤ K u * Real.exp (M*|w.re|) := by
    have hKp : 0 ≤ K u := div_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr hu))) hM.le
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hKp,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply mul_le_mul_of_nonneg_left _ hKp
    apply Real.exp_le_exp.mpr
    calc
      w.re*u ≤ |w.re*u| := le_abs_self _
      _ = |w.re| *|u| := abs_mul .. 
      _ ≤ |w.re| *M := mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg _)
      _ = _ := mul_comm .. 
  change ‖∫ u in (-M)..M, (K u:ℂ)*cexp (w*(u:ℂ))‖ ≤ _
  calc
    _ ≤ ∫ u in (-M)..M, ‖(K u:ℂ)*cexp (w*(u:ℂ))‖ := intervalIntegral.norm_integral_le_integral_norm hij
    _ ≤ ∫ u in (-M)..M, K u * Real.exp (M*|w.re|) := by
      apply intervalIntegral.integral_mono_on hij _ _ hb
      · exact Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _
      · exact (hK.mul continuous_const).intervalIntegrable _ _
    _ = _ := by rw [intervalIntegral.integral_mul_const,show (∫ u in (-M)..M,K u)=1 from
                         triangle_kernel_integral M hM,one_mul]

lemma norm_Khat_decay {M : ℝ} (hM : 0 < M) {w : ℂ} (ht : w.im ≠ 0) :
    ‖Khat M w‖ ≤ (2 * Real.exp (M*|w.re|/2) / (M*|w.im|))^2 := by
  let v := (M:ℂ)*w/2
  have ht0 : 0 < M*|w.im| := mul_pos hM (abs_pos.mpr ht)
  have hre : v.re = M*w.re/2 := by simp [v]
  have him : v.im = M*w.im/2 := by simp [v]
  have hv0 : v ≠ 0 := by
    intro he
    have ht' := congrArg Complex.im he
    rw [him,Complex.zero_im] at ht'
    exact ht ((mul_eq_zero.mp ((div_eq_zero_iff.mp ht').resolve_right two_ne_zero)).resolve_left hM.ne')
  rw [Khat_eq hv0,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖Complex.sinh v / v‖ ≤ _
  rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr hv0) ht0]
  have ha : |v.re| = M*|w.re|/2 := by rw [hre,abs_div,abs_mul,abs_of_pos hM]; norm_num
  have hsin : ‖Complex.sinh v‖ ≤ Real.exp (M*|w.re|/2) := by
    rw [Complex.sinh,norm_div]
    have hh := norm_sub_le (cexp v) (cexp (-v))
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at hh
    have hp := Real.exp_le_exp.mpr (le_abs_self v.re)
    have hn := Real.exp_le_exp.mpr (neg_le_abs v.re)
    rw [ha] at hp hn
    norm_num only [Complex.norm_ofNat]
    linarith
  have hb := Complex.abs_im_le_norm v
  rw [him,abs_div,abs_mul,abs_of_pos hM] at hb
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  nlinarith [mul_le_mul_of_nonneg_right hsin ht0.le,
    mul_le_mul_of_nonneg_left hb (Real.exp_pos (M*|w.re|/2)).le]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform

private noncomputable def dampedTriangle (M u : ℝ) : ℂ :=
  ((max 0 ((1-|u|/M)/M) : ℝ):ℂ) * cexp (-(3/2 : ℂ)*(u:ℂ))

private lemma dampedTriangle_outside {M u : ℝ} (hM : 0 < M) (hu : u ∉ Set.Ioc (-M) M) :
    dampedTriangle M u = 0 := by
  have ha : M ≤ |u| := by
    by_contra! h
    exact hu ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have h : (1-|u|/M)/M ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((one_le_div hM).mpr ha)) hM.le
  simp [dampedTriangle,max_eq_left h]

private lemma continuous_dampedTriangle (M : ℝ) : Continuous (dampedTriangle M) := by
  unfold dampedTriangle; fun_prop

private lemma compactSupport_dampedTriangle {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (dampedTriangle M) := by
  apply HasCompactSupport.intro (K := Set.Icc (-M) M) isCompact_Icc
  intro u hu
  exact dampedTriangle_outside hM (fun h => hu (Set.Ioc_subset_Icc_self h))

private lemma fourier_dampedTriangle {M : ℝ} (hM : 0 < M) (ξ : ℝ) :
    𝓕 (dampedTriangle M) ξ = Khat M (3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) := by
  let s : ℂ := 3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I
  have hs : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [s] at this
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioc (-M) M) (fun u hu => by rw [dampedTriangle_outside hM hu,smul_zero])]
  rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hh := triangle_laplace hM (neg_ne_zero.mpr hs)
  have hMc : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hsym : Khat M (-s) = Khat M s := by
    rw [Khat_eq (div_ne_zero (mul_ne_zero hMc (neg_ne_zero.mpr hs)) two_ne_zero),
        Khat_eq (div_ne_zero (mul_ne_zero hMc hs) two_ne_zero),mul_neg,neg_div,
        Complex.sinh_neg,neg_div_neg_eq]
  change _ = Khat M s
  rw [← hsym,← hh]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by linarith)] at hu
  have hk : 0 ≤ (1-|u|/M)/M := div_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr hu))) hM.le
  simp only [dampedTriangle,smul_eq_mul,max_eq_right hk]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  dsimp [s]; push_cast; ring

private noncomputable def dampedPsi (u : ℝ) : ℂ :=
  (Set.Ioi (0:ℝ)).indicator (fun x => twistedPsi (Real.exp x)*cexp (-2*(x:ℂ))) u

private lemma measurable_twistedPsi_exp : Measurable (fun x => twistedPsi (Real.exp x)) := by
  let F : ℕ → ℂ := fun n => twistedPsi (n:ℝ)
  have he : (fun x => twistedPsi (Real.exp x)) = F ∘ (fun x => ⌊Real.exp x⌋₊) := by
    funext x; simp [F,twistedPsi]
  rw [he]
  exact (measurable_of_countable _).comp (Nat.floor_mono.measurable.comp Real.continuous_exp.measurable)

private lemma norm_twistedPsi_le {x : ℝ} (hx : 0 ≤ x) :
    ‖twistedPsi x‖ ≤ (Real.log 4 + 4)*x := by
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun n _ => norm_twist_le n).trans
    (Chebyshev.psi_le_const_mul_self hx))

private lemma integrable_dampedPsi : Integrable dampedPsi := by
  rw [show dampedPsi = (Set.Ioi (0:ℝ)).indicator (fun x => twistedPsi (Real.exp x)*cexp (-2*(x:ℂ))) by rfl,
    integrable_indicator_iff measurableSet_Ioi]
  have hmeas : Measurable (fun x : ℝ => twistedPsi (Real.exp x)*cexp (-2*(x:ℂ))) :=
    measurable_twistedPsi_exp.mul (by fun_prop)
  have hdom : IntegrableOn (fun x : ℝ => (Real.log 4 + 4)*Real.exp (-x)) (Set.Ioi 0) := by
    exact (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul,Complex.norm_exp]
  have hh := mul_le_mul_of_nonneg_right (norm_twistedPsi_le (Real.exp_pos x).le)
    (Real.exp_pos ((-2:ℂ)*(x:ℂ)).re).le
  refine hh.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp; ring

private lemma fourier_dampedPsi (ξ : ℝ) :
    let s : ℂ := 2 + ((2*Real.pi*ξ:ℝ):ℂ)*I
    𝓕 dampedPsi ξ = -deriv L4 s / L4 s / s := by
  intro s
  have hs : s.re = 2 := by simp [s]
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioi 0) (fun u hu => by simp [dampedPsi,hu])]
  rw [laplace_twistedPsi (by linarith : 1 < s.re), mul_div_cancel_left₀ _ hs0]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp only [dampedPsi,Set.indicator_of_mem hu,smul_eq_mul]
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  dsimp [s]; push_cast; ring

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform
open scoped Convolution
open ContinuousLinearMap

lemma norm_Khat_vertical {M : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ, |w.re| ≤ 2 → ‖Khat M w‖ ≤ B / (1+w.im^2) := by
  let D := 2*Real.exp M/M
  refine ⟨Real.exp (2*M) + D^2,by positivity,?_⟩
  intro w hw
  have hb := (norm_Khat_le hM w).trans (Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hw hM.le] : M*|w.re| ≤ 2*M))
  have hbt : ‖Khat M w‖ * w.im^2 ≤ D^2 := by
    by_cases hi : w.im = 0
    · simp [hi,sq_nonneg]
    have h := norm_Khat_decay hM hi
    have hh : 2*Real.exp (M*|w.re|/2)/(M*|w.im|) ≤ D/|w.im| := by
      dsimp [D]; rw [div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hw hM.le] : M*|w.re|/2 ≤ M)
      linarith
    have hh' := h.trans (pow_le_pow_left₀ (by positivity) hh 2)
    rw [div_pow,sq_abs,le_div_iff₀ (sq_pos_of_ne_zero hi)] at hh'
    exact hh'
  rw [le_div_iff₀ (by positivity)]
  linarith [show ‖Khat M w‖*(1+w.im^2) = ‖Khat M w‖ + ‖Khat M w‖ * w.im^2 by ring]

private lemma integrable_fourier_dampedTriangle {M : ℝ} (hM : 0 < M) :
    Integrable (𝓕 (dampedTriangle M)) := by
  obtain ⟨B,_,hB⟩ := norm_Khat_vertical hM
  have hf : Integrable (dampedTriangle M) := (continuous_dampedTriangle M).integrable_of_hasCompactSupport (compactSupport_dampedTriangle hM)
  have hc : Continuous (𝓕 (dampedTriangle M)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  have hd := (integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹)
    (by positivity : (2*Real.pi) ≠ 0)).mpr integrable_inv_one_add_sq
  refine (hd.const_mul B).mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [fourier_dampedTriangle hM]
  have hh := hB (3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) (by norm_num)
  simpa [div_eq_mul_inv] using hh

private lemma inversion_damped {M : ℝ} (hM : 0 < M) (y : ℝ) :
    ((dampedTriangle M) ⋆[mul ℂ ℂ] dampedPsi) y =
      ∫ ξ : ℝ, cexp (((2*Real.pi*ξ*y:ℝ):ℂ)*I) *
        (Khat M (3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) *
         (-deriv L4 (2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) / L4 (2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) /
          (2 + ((2*Real.pi*ξ:ℝ):ℂ)*I))) := by
  let F := (dampedTriangle M) ⋆[mul ℂ ℂ] dampedPsi
  have hk : Integrable (dampedTriangle M) := (continuous_dampedTriangle M).integrable_of_hasCompactSupport (compactSupport_dampedTriangle hM)
  have hp := integrable_dampedPsi
  have hi : Integrable F := hk.integrable_convolution (mul ℂ ℂ) hp
  have hc : Continuous F := (compactSupport_dampedTriangle hM).continuous_convolution_left
    (mul ℂ ℂ) (continuous_dampedTriangle M) hp.locallyIntegrable
  have hph : Continuous (𝓕 dampedPsi) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hp
  have he : 𝓕 F = fun ξ => 𝓕 (dampedTriangle M) ξ * 𝓕 dampedPsi ξ :=
    funext (Real.fourier_mul_convolution_eq hk hp)
  have hFI : Integrable (𝓕 F) := by
    rw [he]
    exact (integrable_fourier_dampedTriangle hM).mul_bdd hph.aestronglyMeasurable
      (Eventually.of_forall fun ξ => VectorFourier.norm_fourierIntegral_le_integral_norm
        Real.fourierChar volume (innerₗ ℝ) dampedPsi ξ)
  change F y = _
  rw [← hi.fourierInv_fourier_eq hFI hc.continuousAt,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [he]
  simp only [smul_eq_mul, fourier_dampedTriangle hM, fourier_dampedPsi]
  congr 3
  push_cast
  ring

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform
open scoped Convolution
open ContinuousLinearMap

private lemma scaled_convolution_eq_smoothedPsi {M y : ℝ} (hM : 0 < M) (hy : M < y) :
    (cexp (3*(y:ℂ)/2) * ((dampedTriangle M) ⋆[mul ℂ ℂ] dampedPsi) y).re =
      smoothedPsi M y := by
  let c := cexp (3*(y:ℂ)/2)
  let k := fun u => dampedTriangle M u * dampedPsi (y-u)
  have hi : Integrable k := (compactSupport_dampedTriangle hM).convolutionExists_left
    (mul ℂ ℂ) (continuous_dampedTriangle M) integrable_dampedPsi.locallyIntegrable y
  change (c * ∫ u, k u).re = _
  rw [← integral_const_mul]
  change RCLike.re (∫ u, c * k u) = _
  rw [← integral_re (hi.const_mul c)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-M) M)
    (fun u hu => by simp [k,dampedTriangle_outside hM hu])]
  rw [smoothedPsi,intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hpos : y-u ∈ Set.Ioi (0:ℝ) := by exact sub_pos.mpr (hu.2.trans_lt hy)
  have hk : 0 ≤ (1-|u|/M)/M := div_nonneg (sub_nonneg.mpr
    ((div_le_one hM).mpr (abs_le.mpr ⟨hu.1.le,hu.2⟩))) hM.le
  let K := (1-|u|/M)/M
  have he : c*k u =
      ((K*Real.exp (-((y-u)/2)):ℝ):ℂ) * twistedPsi (Real.exp (y-u)) := by
    dsimp [c,k,dampedTriangle,dampedPsi,K]
    rw [max_eq_right hk,Set.indicator_of_mem hpos]
    push_cast
    have he' : cexp (3*(y:ℂ)/2) * cexp (-(3/2:ℂ)*(u:ℂ)) * cexp (-2*((y:ℂ)-(u:ℂ))) =
        cexp (-(((y:ℂ)-(u:ℂ))/2)) := by rw [← Complex.exp_add,← Complex.exp_add]; ring_nf
    rw [← he']; ring
  change (c*k u).re = _
  rw [he]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (K*_)*_ = K*(_*_)
  ring

/-- Inversion on the line of absolute convergence. -/
theorem smoothedPsi_right_vertical {M y : ℝ} (hM : 0 < M) (hy : M < y) :
    smoothedPsi M y =
      (VerticalIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s) 2).re := by
  let c := cexp (3*(y:ℂ)/2)
  let H : ℝ → ℂ := fun t => contourMultiplier M y (2+(t:ℂ)*I) * logDeriv L4 (2+(t:ℂ)*I)
  rw [← scaled_convolution_eq_smoothedPsi hM hy, inversion_damped hM y]
  congr 1
  rw [← integral_const_mul]
  calc
    _ = ∫ ξ : ℝ, H ((2*Real.pi)*ξ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      let t := ((2*Real.pi*ξ:ℝ):ℂ)
      have hv : 2+t*I-1/2 = 3/2+t*I := by ring
      have he : cexp (3*(y:ℂ)/2)*cexp (t*(y:ℂ)*I) = cexp ((y:ℂ)*(2+t*I-1/2)) := by
        rw [← Complex.exp_add]; ring_nf
      change cexp (3*(y:ℂ)/2) * (cexp (((2*Real.pi*ξ*y:ℝ):ℂ)*I) * _) = _
      rw [Complex.ofReal_mul (2*Real.pi*ξ) y]
      dsimp only [H,contourMultiplier,logDeriv_apply]
      change cexp (3*(y:ℂ)/2)*(cexp (t*(y:ℂ)*I)*(Khat M (3/2+t*I)*
        (-deriv L4 (2+t*I)/L4 (2+t*I)/(2+t*I)))) = _
      rw [← he,hv]
      ring
    _ = VerticalIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s) 2 := by
      rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),Complex.real_smul]
      dsimp [VerticalIntegral',VerticalIntegral,H]
      push_cast
      simp
      field_simp
      simp [Complex.I_sq,mul_comm I]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount


private lemma contour_horizontal_decay {M y C : ℝ} (hM : 0 < M) (hy : 0 ≤ y) (hC : 0 < C) :
    ∃ D : ℝ, ∀ t : ℝ, 2 ≤ t →
      (∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 2 → |s.im| = t →
        ‖deriv L4 s / L4 s‖ ≤ C * Real.log (t+2)^2) →
      ∀ v : ℝ, |v| = t → ∀ b : ℝ, 1/4 ≤ b → b ≤ 2 →
      ‖HIntegral (fun s => contourMultiplier M y s * logDeriv L4 s) b 2 v‖ ≤ D/t := by
  obtain ⟨B,hB,hKB⟩ := norm_Khat_vertical hM
  let D := Real.exp (2*y)*B*C*16
  refine ⟨2*D,?_⟩
  intro t ht hlog v hv b hb hb'
  have ht0 : 0 < t := by linarith
  have hpt (σ : ℝ) (hσ : σ ∈ Set.Icc (1/4:ℝ) 2) :
      ‖contourMultiplier M y ((σ:ℂ)+(v:ℂ)*I) * logDeriv L4 ((σ:ℂ)+(v:ℂ)*I)‖ ≤ D/t := by
    let s : ℂ := (σ:ℂ)+(v:ℂ)*I
    have hr : s.re = σ := by simp [s]
    have hi : s.im = v := by simp [s]
    have hd := Complex.abs_im_le_norm s
    rw [hi,hv] at hd
    have hh := hlog s (hr ▸ hσ.1) (hr ▸ hσ.2) (hi ▸ hv)
    have hσ' : (s-1/2).re = σ-1/2 := by simp [hr]
    have ht' : (s-1/2).im = v := by simp [hi]
    have hk := hKB (s-1/2) (by rw [hσ']; exact abs_le.mpr ⟨by linarith [hσ.1],by linarith [hσ.2]⟩)
    have hv2 : v^2 = t^2 := by rw [← hv,sq_abs]
    rw [ht',hv2] at hk
    have he : ‖cexp ((y:ℂ)*(s-1/2))‖ ≤ Real.exp (2*y) := by
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hσ']
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hσ.2 hy])
    have hlog' : Real.log (t+2)^2 ≤ 16*t^2 := by
      have hl : 0 ≤ Real.log (t+2) := Real.log_nonneg (by linarith)
      have hle : Real.log (t+2) ≤ 4*t := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<t+2)]
      nlinarith [pow_le_pow_left₀ hl hle 2]
    have hmul := mul_le_mul hk (hh.trans (mul_le_mul_of_nonneg_left hlog' hC.le))
      (norm_nonneg _) (by positivity)
    have hm : B/(1+t^2)*(C*(16*t^2)) ≤ B*C*16 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hB hC]
    change ‖-cexp ((y:ℂ)*(s-1/2))*Khat M (s-1/2)/s * (deriv L4 s / L4 s)‖ ≤ _
    rw [norm_mul,norm_div,norm_mul,norm_neg,div_mul_eq_mul_div,mul_assoc,
      div_le_div_iff₀ (ht0.trans_le hd) ht0]
    have htotal := mul_le_mul he (hmul.trans hm) (by positivity) (by positivity)
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_right htotal ht0.le,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ Real.exp (2*y)*(B*C*16) by positivity)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := D/t) (a := b) (b := 2)
    (f := fun σ : ℝ => contourMultiplier M y ((σ:ℂ)+(v:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(v:ℂ)*I))
    (fun x hx => hpt x (by rw [Set.uIoc_of_le hb'] at hx; exact ⟨hb.trans hx.1.le,hx.2⟩))
  have hD : 0 ≤ D/t := by dsimp [D]; positivity
  rw [abs_of_nonneg (sub_nonneg.mpr hb')] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (by linarith : 2-b ≤ 2) hD).trans_eq (by ring))

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private lemma contour_vertical_integrable (M σ y C : ℝ)
    (hσ : 1/4 ≤ σ) (hσ' : σ ≤ 2)
    (hlog : ∀ t : ℝ, ‖logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)‖ ≤ C*Real.log (|t|+2))
    (hC : 0 < C) (B : ℝ) (_hB : 0 < B)
    (hKB : ∀ w : ℂ, |w.re| ≤ 2 → ‖Khat M w‖ ≤ B / (1+w.im^2)) :
      Integrable (fun t : ℝ => contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)) ∧
      ‖∫ t : ℝ, contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)‖ ≤
        Real.exp (y*(σ-1/2))*(9*C)*B*Real.pi := by
  let D := Real.exp (y*(σ-1/2))*(9*C)
  let F := fun t : ℝ => contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)
  have hm : Measurable F := by
    have hL := L4_differentiable.continuous.measurable
    have hL' := L4_differentiable.deriv.continuous.measurable
    have hK := (Khat_differentiable M).continuous.measurable
    dsimp [F,contourMultiplier,logDeriv_apply]
    fun_prop
  have hb (t : ℝ) : ‖F t‖ ≤ (D*B)*(1+t^2)⁻¹ := by
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hre : s.re = σ := by simp [s]
    have him : s.im = t := by simp [s]
    have hn := Complex.abs_re_le_norm s
    rw [hre,abs_of_nonneg (by linarith)] at hn
    have hni := Complex.abs_im_le_norm s
    rw [him] at hni
    have hfrac : ‖logDeriv L4 s‖ / ‖s‖ ≤ 9*C := by
      rw [div_le_iff₀ (by linarith)]
      apply (hlog t).trans
      have hl := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < |t|+2)
      have hh : Real.log (|t|+2) ≤ 9*‖s‖ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh hC.le]
    have hK := hKB (s-1/2) (by
      simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.one_re,hre]
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
    have hsi : (s-1/2).im = t := by simp [him]
    rw [hsi] at hK
    have he : ‖cexp ((y:ℂ)*(s-1/2))‖ = Real.exp (y*(σ-1/2)) := by simp [hre,Complex.norm_exp]
    change ‖-cexp ((y:ℂ)*(s-1/2))*Khat M (s-1/2)/s * logDeriv L4 s‖ ≤ _
    rw [norm_mul,norm_div,norm_mul,norm_neg,he]
    calc
      _ = Real.exp (y*(σ-1/2))*(‖logDeriv L4 s‖/‖s‖)*‖Khat M (s-1/2)‖ := by ring
      _ ≤ Real.exp (y*(σ-1/2))*(9*C)*(B/(1+t^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hK (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hi := integrable_inv_one_add_sq.const_mul (D*B)
  have hI := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hI,(norm_integral_le_integral_norm F).trans ?_⟩
  calc
    ∫ t, ‖F t‖ ≤ ∫ t : ℝ, (D*B)*(1+t^2)⁻¹ := integral_mono hI.norm hi hb
    _ = _ := by rw [integral_const_mul,integral_univ_inv_one_add_sq]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private lemma logDeriv_L4_right_bound
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖logDeriv L4 (2+(t:ℂ)*I)‖ ≤ C*Real.log (|t|+2) := by
  obtain ⟨C,hC,h⟩ := logDeriv_L4_strip_bound hGRH
  refine ⟨2*C,by positivity,fun t => ?_⟩
  have hs : (2+(t:ℂ)*I).re = 2 := by simp
  have hi : (2+(t:ℂ)*I).im = t := by simp
  have hh := h (2+(t:ℂ)*I) 1 (by rw [hs]; norm_num) hs.le zero_lt_one (fun γ _ => by
    have hr := Complex.abs_re_le_norm ((2+(t:ℂ)*I)-(1/2+(γ:ℂ)*I))
    norm_num at hr
    linarith)
  rw [hi] at hh
  change ‖deriv L4 _ / L4 _‖ ≤ _
  linarith

private lemma vertical_integral_tendsto (F : ℂ → ℂ) (σ : ℝ) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) (hi : Integrable (fun v : ℝ => F ((σ:ℂ)+(v:ℂ)*I))) :
    Tendsto (fun n => VIntegral F σ (-t n) (t n)) atTop (𝓝 (VerticalIntegral F σ)) :=
  (intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp ht) ht).const_smul I


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma L4_grh_nz_right
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2)
    {z : ℂ} (h : 1/2 < z.re) : L4 z ≠ 0 := by
  by_cases h1 : z.re < 1
  · intro hz
    linarith [hG z (by linarith) h1 hz]
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) (le_of_not_gt h1)

private lemma int_lorentzian_le (a b γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in a..b, (δ^2+(t-γ)^2)⁻¹) ≤ Real.pi/δ := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => (δ^2+t^2)⁻¹),
    integral_inv_sq_add_sq hδ.ne',inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  linarith [Real.arctan_lt_pi_div_two ((b-γ)/δ),Real.neg_pi_div_two_lt_arctan ((a-γ)/δ)]

/-- The integral of the squared logarithmic derivative over a unit window costs
one inverse power of the distance to the line of zeros. -/
theorem logDeriv_L4_unit_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ a δ : ℝ, 0 < δ → δ ≤ 1/2 →
      (∫ t in (a-1/2)..(a+1/2),
        ‖logDeriv L4 (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)‖^2) ≤
        K * (Real.log (|a|+2))^2 / δ := by
  classical
  obtain ⟨C,hC,hp⟩ := logDeriv_L4_local_approx
  refine ⟨(2+2*Real.pi)*C^2,by positivity,?_⟩
  intro a δ hd hd'
  obtain ⟨Z,hZ,hlen,herr⟩ := hp a
  let B := C*Real.log (|a|+2)
  have hB : 0 ≤ B := mul_nonneg hC.le (Real.log_nonneg (by linarith [abs_nonneg a]))
  let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
  let c : ℂ := 2+(a:ℂ)*I
  have hs (t : ℝ) : (s t).re = 1/2+δ ∧ (s t).im = t := by simp [s]
  have hn (t : ℝ) : L4 (s t) ≠ 0 := L4_grh_nz_right hG (by rw [(hs t).1]; linarith)
  have hzre (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re = 1/2 := by
    obtain ⟨hh,hzero⟩ := hZ _ hρ
    have hdist : ‖ρ-c‖ ≤ 11/6 := by simpa only [c,mul_comm I,mem_closedBall,dist_eq_norm] using hh
    have h := Complex.abs_re_le_norm (ρ-c)
    rw [Complex.sub_re,show c.re=2 by simp [c]] at h
    have hr : 0 < ρ.re := by linarith [(abs_le.mp (h.trans hdist)).1]
    have hu : ρ.re < 1 := by
      by_contra! h'
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h' hzero
    exact hG _ hr hu hzero
  let P := fun (i : Fin Z.length) (t : ℝ) => 1/(s t - Z.get i)
  let Q := fun (i : Fin Z.length) (t : ℝ) => (δ^2+(t-(Z.get i).im)^2)⁻¹
  have hQ (i : Fin Z.length) (t : ℝ) : ‖P i t‖^2 = Q i t := by
    dsimp [P,Q]
    rw [norm_div,norm_one,one_div,inv_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,(hs t).1,(hs t).2,hzre _ (List.getElem_mem ..)]
    congr 1; ring
  have hsum (t : ℝ) : (Z.map (fun ρ => 1/(s t-ρ))).sum = ∑ i, P i t := by
    rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl
  have he (t : ℝ) (ht : t ∈ Set.Icc (a-1/2) (a+1/2)) :
      ‖logDeriv L4 (s t)‖^2 ≤ 2*B^2 + 2*(Z.length:ℝ)*(∑ i, Q i t) := by
    have hball : s t ∈ closedBall c (7/4) := by
      rw [mem_closedBall,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        (hs t).1,(hs t).2,show c.re=2 by simp [c],show c.im=a by simp [c]]
      have h1 : (1/2+δ-2)^2 ≤ (3/2:ℝ)^2 := by
        apply sq_le_sq' <;> linarith
      have h2 : (t-a)^2 ≤ (1/2:ℝ)^2 := by
        apply sq_le_sq' <;> linarith [ht.1,ht.2]
      nlinarith
    have hh := herr _ (by simpa [c,mul_comm I] using hball) (hn t)
    rw [hsum] at hh
    have htri := norm_add_le (logDeriv L4 (s t)-∑ i, P i t) (∑ i, P i t)
    rw [sub_add_cancel] at htri
    change ‖logDeriv L4 (s t)-∑ i, P i t‖ ≤ B at hh
    let A := ∑ i, ‖P i t‖
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnorm : ‖logDeriv L4 (s t)‖ ≤ B+A := by
      linarith [show ‖∑ i, P i t‖ ≤ A from norm_sum_le ..]
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖P i t‖)
    simp only [Finset.card_univ,Fintype.card_fin,hQ] at hsq
    change A^2 ≤ _ at hsq
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,sq_nonneg (B-A)]
  let l := a-1/2
  let r := a+1/2
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hQi (i : Fin Z.length) : Continuous (Q i) := by
    dsimp [Q]; fun_prop (disch := intro t; positivity)
  have hQsum : Continuous (fun t => ∑ i, Q i t) := continuous_finsetSum _ fun i _ => hQi i
  have hF : Continuous (fun t : ℝ => ‖logDeriv L4 (s t)‖^2) := by
    have hs' : Continuous s := by dsimp [s]; fun_prop
    unfold logDeriv; exact (((L4_differentiable.deriv.continuous.comp hs').div
      (L4_differentiable.continuous.comp hs') hn).norm.pow 2)
  have hineq := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => ‖logDeriv L4 (s t)‖^2)
    (g := fun t => 2*B^2+2*(Z.length:ℝ)*(∑ i, Q i t)) hlr (hF.intervalIntegrable l r)
    ((continuous_const.add (continuous_const.mul hQsum)).intervalIntegrable l r) he
  have hterm : IntervalIntegrable (fun u => 2*(Z.length:ℝ)*(∑ i, Q i u)) volume l r :=
    (continuous_const.mul hQsum).intervalIntegrable l r
  rw [intervalIntegral.integral_add intervalIntegrable_const hterm,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum] at hineq
  · have hS : (∑ i : Fin Z.length, ∫ t in l..r, Q i t) ≤ (Z.length:ℝ)*(Real.pi/δ) := by
      calc
        _ ≤ ∑ _i : Fin Z.length, Real.pi/δ := Finset.sum_le_sum fun i _ =>
          int_lorentzian_le l r (Z.get i).im hd
        _ = _ := by simp
    have hr' : r-l = 1 := by dsimp [r,l]; ring
    rw [hr',one_smul] at hineq
    have hlen' : (Z.length:ℝ) ≤ B := hlen
    have hmul := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(Z.length:ℝ))
    have hzsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Z.length) hlen' 2
    have hh : 2*B^2+2*(Z.length:ℝ)*((Z.length:ℝ)*(Real.pi/δ)) ≤ (2+2*Real.pi)*B^2/δ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hzsq Real.pi_pos.le,
        mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (sq_nonneg B)]
    change (∫ t in l..r, ‖logDeriv L4 (s t)‖^2) ≤ _
    calc
      _ ≤ 2*B^2+2*(Z.length:ℝ)*((Z.length:ℝ)*(Real.pi/δ)) := by linarith
      _ ≤ _ := hh.trans_eq (by dsimp [B]; ring)
  · exact fun i _ => (hQi i).intervalIntegrable l r

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private noncomputable def windowWeight (a : ℝ) := Real.log (|a|+3)^2 / (1/4+a^2)

private lemma summable_windowWeight : Summable fun n : ℤ => windowWeight n := by
  have h := (Real.summable_one_div_nat_add_rpow 3 (3/2)).mpr (by norm_num)
  have hn : Summable fun n : ℕ => windowWeight n := by
    refine (h.mul_left 1024).of_nonneg_of_le (fun n => by dsimp [windowWeight]; positivity) ?_
    intro n
    have hh := log_block_bound (C := 1/2) (by norm_num) n
    norm_num [windowWeight] at hh ⊢
    exact hh
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using hn,by simpa [windowWeight] using hn⟩

/-- Uniform square-integral estimate on a vertical line at distance δ from the zeros. -/
theorem logDeriv_L4_vertical_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
      let H := fun t => ‖logDeriv L4 (s t)/(s t)‖^2
      Integrable H ∧ (∫ t, H t) ≤ C/δ := by
  obtain ⟨K,hK,hblock⟩ := logDeriv_L4_unit_second_moment hG
  let V := ∑' n : ℤ, windowWeight n
  have hV : 0 ≤ V := tsum_nonneg fun n => by dsimp [windowWeight]; positivity
  refine ⟨3*K*(V+1),by positivity,?_⟩
  intro δ hd hd' s H
  have hs (t : ℝ) : (s t).re = 1/2+δ ∧ (s t).im = t := by simp [s]
  have hn (t : ℝ) : L4 (s t) ≠ 0 := L4_grh_nz_right hG (by rw [(hs t).1]; linarith)
  have hsn (t : ℝ) : s t ≠ 0 := by
    intro e
    have h := (hs t).1; rw [e,Complex.zero_re] at h; linarith
  have hs' : Continuous s := by dsimp [s]; fun_prop
  have hD : Continuous fun t => logDeriv L4 (s t) :=
    (L4_differentiable.deriv.continuous.comp hs').div (L4_differentiable.continuous.comp hs') hn
  have hH : Continuous H := ((hD.div hs' hsn).norm.pow 2)
  let W := fun n : ℤ => Set.Ioc (-1/2+(n:ℝ)) (-1/2+(n:ℝ)+1)
  have hbound (n : ℤ) : (∫ t in W n, H t) ≤ (3*K/δ)*windowWeight n := by
    let a : ℝ := n
    let p := 1/4+a^2
    have hp : 0 < p := by dsimp [p]; positivity
    have he (t : ℝ) (ht : t ∈ Set.Icc (a-1/2) (a+1/2)) :
        H t ≤ (3/p)*‖logDeriv L4 (s t)‖^2 := by
      have hden : ‖s t‖^2 = (1/2+δ)^2+t^2 := by
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,(hs t).1,(hs t).2]; ring
      have hsub : (a-t)^2 ≤ (1/2:ℝ)^2 := sq_le_sq' (by linarith [ht.2]) (by linarith [ht.1])
      have hp' : p ≤ 3*‖s t‖^2 := by
        dsimp [p]; rw [hden]
        nlinarith [sq_nonneg (a-2*t),sq_nonneg δ,sq_nonneg t]
      dsimp only [H]
      rw [norm_div,div_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hsn t)))]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hp' (sq_nonneg ‖logDeriv L4 (s t)‖)]
    have hi := intervalIntegral.integral_mono_on (μ := volume) (show a-1/2 ≤ a+1/2 by linarith)
      (hH.intervalIntegrable _ _) ((hD.norm.pow 2).intervalIntegrable _ _ |>.const_mul (3/p)) he
    rw [intervalIntegral.integral_const_mul] at hi
    have hh := hblock a δ hd hd'
    change (∫ t in (a-1/2)..(a+1/2), ‖logDeriv L4 (s t)‖^2) ≤ _ at hh
    have hlog : Real.log (|a|+2)^2 ≤ Real.log (|a|+3)^2 := pow_le_pow_left₀
      (Real.log_nonneg (by linarith [abs_nonneg a])) (Real.log_le_log (by positivity) (by linarith)) 2
    have hl : (-1/2:ℝ) + n = a-1/2 := by dsimp [a]; ring
    have hr : (-1/2:ℝ)+n+1 = a+1/2 := by dsimp [a]; ring
    rw [intervalIntegral.integral_of_le (by linarith)] at hi
    change ∫ t in Set.Ioc (-1/2+(n:ℝ)) (-1/2+(n:ℝ)+1), H t ≤ _
    rw [hr,hl]
    calc
      _ ≤ (3/p)*(K*Real.log (|a|+2)^2/δ) := hi.trans (mul_le_mul_of_nonneg_left hh (by positivity))
      _ ≤ (3/p)*(K*Real.log (|a|+3)^2/δ) := by gcongr
      _ = _ := by dsimp [windowWeight,p,a]; ring
  have hnn (x : ℝ) : 0 ≤ H x := sq_nonneg _
  have hS : Summable fun n : ℤ => ∫ t in W n, H t :=
    (summable_windowWeight.mul_left (3*K/δ)).of_nonneg_of_le (fun n => integral_nonneg hnn) hbound
  have hcover : ⋃ n : ℤ, W n = Set.univ := iUnion_Ioc_add_intCast (-1/2:ℝ)
  have hi : Integrable H := by
    rw [← integrableOn_univ,← hcover]
    exact integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hH.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (by simpa only [Real.norm_of_nonneg (hnn _)] using hS)
  refine ⟨hi,?_⟩
  have hsum := hi.hasSum_intervalIntegral (-1/2)
  simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one)] at hsum
  change HasSum (fun n => ∫ t in W n, H t) (∫ t, H t) at hsum
  rw [← hsum.tsum_eq]
  calc
    _ ≤ ∑' n : ℤ, (3*K/δ)*windowWeight n :=
      hS.tsum_le_tsum hbound (summable_windowWeight.mul_left _)
    _ = (3*K/δ)*V := tsum_mul_left
    _ ≤ _ := by rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]; nlinarith

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private lemma contour_vertical_right_integrable {M δ : ℝ} (y : ℝ) (hM : 0 < M) (hd : 0 < δ)
    (hd' : δ ≤ 1/2) (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    let σ := 1/2+δ
    Integrable (fun t : ℝ => contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I) *
      logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)) := by
  intro σ
  have hσ : 1/4 ≤ σ := by dsimp [σ]; linarith
  have hσ' : σ ≤ 2 := by dsimp [σ]; linarith
  obtain ⟨B,hB,hKB⟩ := norm_Khat_vertical hM
  obtain ⟨C,hC,hstrip⟩ := logDeriv_L4_strip_bound hG
  have hlog (t : ℝ) : ‖logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)‖ ≤ C*(1+1/δ)*Real.log (|t|+2) := by
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hr : s.re = σ := by simp [s]
    have hi : s.im = t := by simp [s]
    have h := hstrip s δ (hr ▸ hσ) (hr ▸ hσ') hd (fun γ _ => by
      have hh := Complex.abs_re_le_norm (s-(1/2+(γ:ℂ)*I))
      have he : (s-(1/2+(γ:ℂ)*I)).re = δ := by simp [hr,σ]
      rwa [he,abs_of_pos hd] at hh)
    rw [hi] at h
    exact h.trans_eq (by ring)
  exact (contour_vertical_integrable M σ y (C*(1+1/δ)) hσ hσ' hlog
    (by positivity) B hB hKB).1

/-- Moving the inversion line up to, but short of, the critical line crosses no zeros. -/
theorem smoothedPsi_vertical {M y δ : ℝ} (hM : 0 < M) (hy : M < y)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    smoothedPsi M y =
      (VerticalIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s) (1/2+δ)).re := by
  classical
  let σ := 1/2+δ
  have hσ : 1/4 ≤ σ := by dsimp [σ]; linarith
  have hσ' : σ ≤ 2 := by dsimp [σ]; linarith
  let F := fun s => contourMultiplier M y s * logDeriv L4 s
  obtain ⟨B,hB,hKB⟩ := norm_Khat_vertical hM
  have hil := contour_vertical_right_integrable y hM hd hd' hG
  obtain ⟨R,hR,hr⟩ := logDeriv_L4_right_bound hG
  have hir := (contour_vertical_integrable M 2 y R (by norm_num) le_rfl hr hR B hB hKB).1
  obtain ⟨A,hA,hgood⟩ := logDeriv_L4_horizontal_bound hG
  have hex (n : ℕ) := hgood ((n:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose t hI hsep using hex
  have htlo (n : ℕ) : (n:ℝ)+2 ≤ t n := (hI n).1
  have ht2 (n : ℕ) : 2 ≤ t n := by linarith [htlo n,Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => by
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (htlo n)) tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := contour_horizontal_decay hM (hM.trans hy).le hA
  have hor (v : ℕ → ℝ) (hv : ∀ n, |v n| = t n) :
      Tendsto (fun n => HIntegral F σ 2 (v n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hD _ (ht2 n) (fun s h₁ h₂ hi =>
      (hsep n s h₁ h₂ hi).2) _ (hv n) σ hσ hσ') ?_
    exact tendsto_const_nhds.div_atTop ht
  have hb := hor (fun n => -t n) (fun n => by rw [abs_neg,abs_of_nonneg (by linarith [ht2 n])])
  have ht' := hor t (fun n => abs_of_nonneg (by linarith [ht2 n]))
  have hvr := vertical_integral_tendsto F 2 t ht hir
  have hvl := vertical_integral_tendsto F σ t ht hil
  let l := fun n => (σ:ℂ)-(t n:ℂ)*I
  let r := fun n => (2:ℂ)+(t n:ℂ)*I
  have hrec (n : ℕ) : RectangleIntegral F (l n) (r n) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle (l n) (r n)) _ subset_rfl
    intro z hz
    have hre : σ ≤ z.re := by
      have h := hz.1
      change z.re ∈ Set.uIcc (l n).re (r n).re at h
      have hh : z.re ∈ Set.uIcc σ 2 := by simpa [l,r] using h
      rw [Set.uIcc_of_le hσ'] at hh
      exact hh.1
    have hn := L4_grh_nz_right hG (by dsimp [σ] at hre; linarith : 1/2 < z.re)
    have hn0 : z ≠ 0 := by intro h; simp [h] at hre; linarith
    have hk := (Khat_differentiable M).differentiableAt.comp z (differentiableAt_id.sub_const (1/2))
    have hm : DifferentiableAt ℂ (contourMultiplier M y) z := by
      unfold contourMultiplier
      exact (((Complex.differentiableAt_exp.comp z ((differentiableAt_id.sub_const _).const_mul _)).neg).mul hk).div differentiableAt_id hn0
    exact (hm.mul (L4_differentiable.deriv.differentiableAt.div L4_differentiable.differentiableAt hn)).differentiableWithinAt
  have hlim := ((hb.sub ht').add hvr).sub hvl
  have hlim' : Tendsto (fun n => RectangleIntegral F (l n) (r n)) atTop
      (𝓝 (VerticalIntegral F 2 - VerticalIntegral F σ)) := by
    simpa [RectangleIntegral,l,r] using hlim
  have he : VerticalIntegral F 2 = VerticalIntegral F σ := sub_eq_zero.mp
    (tendsto_nhds_unique hlim' (by simpa only [hrec] using (tendsto_const_nhds (x := (0:ℂ)) :
      Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))))
  rw [smoothedPsi_right_vertical hM hy]
  change ((1/(2*(Real.pi:ℂ)*I)) • VerticalIntegral F 2).re =
    ((1/(2*(Real.pi:ℂ)*I)) • VerticalIntegral F σ).re
  rw [he]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform Complex Set
open scoped ContDiff

private lemma norm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- **Plancherel for `L¹ ∩ L²`.** -/
private theorem integral_norm_sq_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f with hF
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hae : (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
    intro g hg hgs
    have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
    have hgcs : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    set G : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgc with hG
    have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
    have h1 : ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x =
        Lp.toTemperedDistribution (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) G := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hGx, Complex.real_smul, smul_eq_mul]
    rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := volume)]
    have h2 : ∫ x, (𝓕 G) x • F x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hF, hx]; rfl
    rw [h2]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (G.integrable (μ := volume)) hf1
    have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
      have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
        ext; simp
      simp only [smul_eq_mul, hflip] at h3 ⊢; exact h3
    rw [h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGx, Complex.real_smul, smul_eq_mul]
  have hnorm : ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 := norm_sq_Lp_eq (𝓕 F)
  have e2 := norm_sq_Lp_eq F
  have e3 : ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have e4 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hF, hx]
  refine ⟨(Lp.memLp _).ae_eq hae, ?_⟩
  rw [← e3, ← e1, hnorm, e2, e4]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform


private lemma measurable_smoothedPsi {M : ℝ} (hM : 0 < M) : Measurable (smoothedPsi M) := by
  have hp : Measurable normalizedPsi := by
    unfold normalizedPsi
    exact (by fun_prop : Measurable fun y : ℝ => Real.exp (-(y/2))).mul
      (Complex.continuous_re.measurable.comp measurable_twistedPsi_exp)
  have hf : Measurable (fun z : ℝ × ℝ => ((1-|z.2|/M)/M)*normalizedPsi (z.1-z.2)) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => (1-|z.2|/M)/M).mul
      (hp.comp (measurable_fst.sub measurable_snd))
  have he (y : ℝ) : smoothedPsi M y = ∫ u in Set.Ioc (-M) M, ((1-|u|/M)/M)*normalizedPsi (y-u) :=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [funext he]
  exact hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (-M) M)) |>.measurable


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1

private lemma smoothedPsi_dist_bound {M : ℝ} (hM : 0 < M) (y c ε : ℝ)
    (h : ∀ u ∈ Set.Icc (-M) M, |normalizedPsi (y-u)-c| ≤ ε) :
    |smoothedPsi M y - c| ≤ ε := by
  let K := fun u : ℝ => (1-|u|/M)/M
  have hcont : Continuous K := by dsimp [K]; fun_prop
  have hi : IntervalIntegrable (fun u => K u * normalizedPsi (y-u)) volume (-M) M := by
    have h' := (normalizedPsi_intervalIntegrable (y-(-M)) (y-M)).comp_sub_left y
    simp only [sub_sub_cancel] at h'
    exact h'.continuousOn_mul hcont.continuousOn
  have hj : IntervalIntegrable (fun u => K u*c) volume (-M) M := (hcont.mul continuous_const).intervalIntegrable _ _
  have hk : (∫ u in (-M)..M, K u) = 1 := triangle_kernel_integral _ hM
  have he : smoothedPsi M y - c = ∫ u in (-M)..M, K u*normalizedPsi (y-u) - K u*c := by
    rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_mul_const,hk,one_mul]; rfl
  rw [he,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u in (-M)..M, ‖K u*normalizedPsi (y-u)-K u*c‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ u in (-M)..M, K u * ε := by
      apply intervalIntegral.integral_mono_on (by linarith) (hi.sub hj).norm ((hcont.mul continuous_const).intervalIntegrable _ _)
      intro u hu
      have hK : 0 ≤ K u := div_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr hu))) hM.le
      change ‖K u*normalizedPsi (y-u)-K u*c‖ ≤ K u*ε
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (h _ hu) hK
    _ = ε := by rw [intervalIntegral.integral_mul_const,hk,one_mul]

private lemma ae_continuousAt_normalizedPsi : ∀ᵐ y : ℝ, ContinuousAt normalizedPsi y := by
  have ha : ∀ᵐ y : ℝ, ∀ n : ℕ, y ≠ Real.log n :=
    ae_all_iff.mpr fun n => volume.ae_ne (Real.log n)
  filter_upwards [ha] with y hy
  let n := ⌊Real.exp y⌋₊
  have hlt : (n:ℝ) < Real.exp y := by
    apply lt_of_le_of_ne (Nat.floor_le (Real.exp_pos y).le)
    intro e
    exact hy n (by rw [e,Real.log_exp])
  have hh := (Real.continuous_exp.tendsto y) (Ioo_mem_nhds hlt (Nat.lt_floor_add_one _))
  have he : (fun v => (twistedPsi (Real.exp v)).re) =ᶠ[𝓝 y] fun _ => (twistedPsi (n:ℝ)).re := by
    filter_upwards [hh] with v hv
    have hn : ⌊Real.exp v⌋₊ = n := Nat.floor_eq_on_Ico _ _ ⟨hv.1.le,hv.2⟩
    simp [twistedPsi,hn]
  exact (show ContinuousAt (fun v : ℝ => Real.exp (-(v/2))) y by fun_prop).mul
    ((continuousAt_congr he).mpr continuousAt_const)

private lemma norm_normalizedPsi_le (x : ℝ) :
    |normalizedPsi x| ≤ (Real.log 4+4)*Real.exp (x/2) := by
  rw [normalizedPsi,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h := (Complex.abs_re_le_norm _).trans (norm_twistedPsi_le (Real.exp_pos x).le)
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add]
  congr 2; ring


end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1

private lemma integral_exp_Ioc (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in Set.Ioc (Real.exp a) (Real.exp b), f x) =
      ∫ t in Set.Ioc a b, Real.exp t * f (Real.exp t) := by
  have he := integral_comp_exp_Ioi ((Set.Iic (Real.exp b)).indicator f) a
  rw [setIntegral_indicator measurableSet_Iic,Set.Ioi_inter_Iic] at he
  rw [← he,← Set.Ioi_inter_Iic,← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  by_cases h : t ≤ b
  · simp [Set.indicator_of_mem,h,smul_eq_mul]
  · simp [Set.indicator_of_notMem,h]
private lemma twistedPsi_im_eq_zero (x : ℝ) : (twistedPsi x).im = 0 := by
  unfold twistedPsi
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [χ4_apply_nat, ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma twistedPsi_re_eq_sum (x : ℝ) :
    (twistedPsi x).re =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n * (ZMod.χ₄ (n : ZMod 4) : ℝ) := by
  unfold twistedPsi
  rw [Complex.re_sum]
  have hI : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hI]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [χ4_apply_nat, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private lemma norm_logDeriv_div_eq (s : ℂ) :
    ‖logDeriv L4 s / s‖ =
      ‖deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) s /
        (s * DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s)‖ := by
  congr 1
  simp only [logDeriv_apply, L4, χ4, div_div, mul_comm]

private lemma lhs_eq_exp_integral (σ X : ℝ) (hX : 1 ≤ X) :
    (∫ x in (1 : ℝ)..X,
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n * (ZMod.χ₄ (n : ZMod 4) : ℝ)) ^ 2 *
        x ^ (-(2 * σ + 1))) =
      ∫ y in Set.Ioc 0 (Real.log X),
        (normalizedPsi y * Real.exp ((1 / 2 - σ) * y)) ^ 2 := by
  rw [intervalIntegral.integral_of_le hX]
  have hset : Set.Ioc (1 : ℝ) X = Set.Ioc (Real.exp 0) (Real.exp (Real.log X)) := by
    rw [Real.exp_zero, Real.exp_log (by linarith : (0 : ℝ) < X)]
  rw [hset, integral_exp_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
  rw [← twistedPsi_re_eq_sum (Real.exp y)]
  unfold normalizedPsi
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hrpow : (Real.exp y) ^ (-(2 * σ + 1)) = Real.exp (-(2 * σ + 1) * y) := by
    rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp]; ring_nf
  rw [hrpow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hcomb : Real.exp y * Real.exp (-(2 * σ + 1) * y) =
      Real.exp (2 * -(y / 2)) * Real.exp (2 * ((1 / 2 - σ) * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc Real.exp y * ((twistedPsi (Real.exp y)).re ^ 2 * Real.exp (-(2 * σ + 1) * y))
      = (twistedPsi (Real.exp y)).re ^ 2 * (Real.exp y * Real.exp (-(2 * σ + 1) * y)) := by ring
    _ = (twistedPsi (Real.exp y)).re ^ 2 * (Real.exp (2 * -(y / 2)) * Real.exp (2 * ((1 / 2 - σ) * y))) := by rw [hcomb]
    _ = (Real.exp (2 * -(y / 2)) * (twistedPsi (Real.exp y)).re ^ 2) * Real.exp (2 * ((1 / 2 - σ) * y)) := by ring

private lemma plancherel_gt_one {σ X : ℝ} (hσ : 1 < σ) (hX : 1 ≤ X) :
    (∫ y in Set.Ioc 0 (Real.log X),
      (normalizedPsi y * Real.exp ((1 / 2 - σ) * y)) ^ 2) ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖logDeriv L4 ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  let g : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun y => twistedPsi (Real.exp y) * cexp (-(σ : ℂ) * (y : ℂ)))
  have hmeas : Measurable (fun y : ℝ => twistedPsi (Real.exp y) * cexp (-(σ : ℂ) * (y : ℂ))) :=
    measurable_twistedPsi_exp.mul (by fun_prop)
  have hnorm_bound (y : ℝ) : ‖twistedPsi (Real.exp y) * cexp (-(σ : ℂ) * (y : ℂ))‖ ≤
      (Real.log 4 + 4) * Real.exp (-(σ - 1) * y) := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(σ : ℂ) * (y : ℂ)).re = -σ * y := by simp
    rw [hre]
    calc ‖twistedPsi (Real.exp y)‖ * Real.exp (-σ * y)
        ≤ ((Real.log 4 + 4) * Real.exp y) * Real.exp (-σ * y) :=
          mul_le_mul_of_nonneg_right (norm_twistedPsi_le (Real.exp_pos y).le) (Real.exp_pos _).le
      _ = (Real.log 4 + 4) * Real.exp (-(σ - 1) * y) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hg1 : Integrable g := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hdom : IntegrableOn (fun y : ℝ => (Real.log 4 + 4) * Real.exp (-(σ - 1) * y)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(σ - 1) < 0) 0).const_mul _
    exact hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hnorm_bound)
  have hg2i : Integrable (fun y : ℝ => ‖g y‖ ^ 2) := by
    have hEq : (fun y : ℝ => ‖g y‖ ^ 2) =
        (Set.Ioi (0 : ℝ)).indicator (fun y => ‖twistedPsi (Real.exp y) * cexp (-(σ : ℂ) * (y : ℂ))‖ ^ 2) := by
      ext y; by_cases hy : y ∈ Set.Ioi (0 : ℝ) <;> simp [g, hy]
    rw [hEq, integrable_indicator_iff measurableSet_Ioi]
    have hdom : IntegrableOn (fun y : ℝ => (Real.log 4 + 4) ^ 2 * Real.exp (-(2 * (σ - 1)) * y)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * (σ - 1)) < 0) 0).const_mul _
    refine hdom.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖twistedPsi (Real.exp y) * cexp (-(σ : ℂ) * (y : ℂ))‖ ^ 2
        ≤ ((Real.log 4 + 4) * Real.exp (-(σ - 1) * y)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm_bound y) 2
      _ = (Real.log 4 + 4) ^ 2 * Real.exp (-(2 * (σ - 1)) * y) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hg2 : MemLp g 2 := (memLp_two_iff_integrable_sq_norm hg1.aestronglyMeasurable).mpr hg2i
  obtain ⟨_, hPlan⟩ := integral_norm_sq_fourier hg1 hg2
  have hFour (ξ : ℝ) :
      FourierTransform.fourier g ξ =
        -(logDeriv L4 ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) /
          ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)) := by
    let s : ℂ := (σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I
    have hsre : s.re = σ := by simp [s]
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hsre; linarith
    rw [Real.fourier_real_eq_integral_exp_smul]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ioi 0) (fun u hu => by simp [g, hu])]
    have hlap := laplace_twistedPsi (s := s) (by rw [hsre]; exact hσ)
    have hdiv : -(logDeriv L4 s / s) = ∫ u in Set.Ioi (0 : ℝ), twistedPsi (Real.exp u) * cexp (-(s * (u : ℂ))) := by
      rw [logDeriv_apply, show -(deriv L4 s / L4 s / s) = (-deriv L4 s / L4 s) / s by ring]
      rw [hlap, mul_div_cancel_left₀ _ hs0]
    rw [hdiv]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [g, Set.indicator_of_mem hu, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; dsimp [s]; push_cast; ring
  have hpt (y : ℝ) (hy : y ∈ Set.Ioc 0 (Real.log X)) :
      (normalizedPsi y * Real.exp ((1 / 2 - σ) * y)) ^ 2 = ‖g y‖ ^ 2 := by
    have hy0 : y ∈ Set.Ioi (0 : ℝ) := hy.1
    simp only [g, Set.indicator_of_mem hy0, norm_mul, Complex.norm_exp,
      show (-(σ : ℂ) * (y : ℂ)).re = -σ * y by simp]
    have hre_norm : ‖twistedPsi (Real.exp y)‖ = |(twistedPsi (Real.exp y)).re| := by
      rw [← Complex.re_add_im (twistedPsi (Real.exp y)), twistedPsi_im_eq_zero]
      simp [Complex.norm_real]
    rw [hre_norm, mul_pow, mul_pow, sq_abs]
    unfold normalizedPsi
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hcomb : Real.exp (2 * -(y / 2)) * Real.exp (2 * ((1 / 2 - σ) * y)) = Real.exp (2 * (-σ * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (2 * -(y / 2)) * (twistedPsi (Real.exp y)).re ^ 2) * Real.exp (2 * ((1 / 2 - σ) * y))
        = (twistedPsi (Real.exp y)).re ^ 2 * (Real.exp (2 * -(y / 2)) * Real.exp (2 * ((1 / 2 - σ) * y))) := by ring
      _ = (twistedPsi (Real.exp y)).re ^ 2 * Real.exp (2 * (-σ * y)) := by rw [hcomb]
  have hp_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc (∫ y in Set.Ioc 0 (Real.log X), (normalizedPsi y * Real.exp ((1 / 2 - σ) * y)) ^ 2)
      = ∫ y in Set.Ioc 0 (Real.log X), ‖g y‖ ^ 2 := setIntegral_congr_fun measurableSet_Ioc hpt
    _ ≤ ∫ y : ℝ, ‖g y‖ ^ 2 := setIntegral_le_integral hg2i (Eventually.of_forall fun _ => sq_nonneg _)
    _ = ∫ ξ : ℝ, ‖FourierTransform.fourier g ξ‖ ^ 2 := hPlan.symm
    _ = ∫ ξ : ℝ, ‖logDeriv L4 ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) /
          ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [hFour ξ, norm_neg]
    _ = (1 / (2 * Real.pi)) *
          ∫ t : ℝ, ‖logDeriv L4 ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        have hch := Measure.integral_comp_mul_left
          (fun t : ℝ => ‖logDeriv L4 ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) (2 * Real.pi)
        rw [abs_of_pos (inv_pos.mpr hp_pos), smul_eq_mul, ← one_div] at hch
        exact hch

private lemma norm_smoothedPsi_fourier_exact {M y δ : ℝ} (hM : 0 < M) (hy : M < y)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1 / 2) :
    let σ := 1 / 2 + δ
    let s := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I
    let F := fun t => contourMultiplier M 0 (s t) * logDeriv L4 (s t)
    |smoothedPsi M y| ≤ (1 / (2 * Real.pi)) * Real.exp (δ * y) * ‖FourierTransform.fourier F (-y / (2 * Real.pi))‖ := by
  intro σ s F
  rw [smoothedPsi_vertical hM hy hd hd' hG]
  let c : ℂ := 1 / (2 * (Real.pi : ℂ) * I)
  have hc : ‖c‖ = 1 / (2 * Real.pi) := by
    dsimp [c]
    simp only [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have he : (∫ t : ℝ, contourMultiplier M y (s t) * logDeriv L4 (s t)) =
      (Real.exp (δ * y) : ℂ) * FourierTransform.fourier F (-y / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae; filter_upwards with t
    have hex : cexp ((y : ℂ) * (s t - 1 / 2)) =
        (Real.exp (δ * y) : ℂ) * cexp (((-2 * Real.pi * t * (-y / (2 * Real.pi)) : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      dsimp [s, σ]; push_cast; field_simp; ring
    dsimp [F, contourMultiplier]
    rw [hex]
    simp only [zero_mul, Complex.exp_zero]
    ring
  change |(c • (I • (∫ t : ℝ, contourMultiplier M y (s t) * logDeriv L4 (s t)))).re| ≤ _
  rw [he]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hc, mul_assoc]

private lemma plancherel_half_to_one
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1 / 2)
    {σ X : ℝ} (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 1) (hX : 1 ≤ X) :
    (∫ y in Set.Ioc 0 (Real.log X),
      (normalizedPsi y * Real.exp ((1 / 2 - σ) * y)) ^ 2) ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖logDeriv L4 ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  let δ := σ - 1 / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  have hσ_eq : 1 / 2 + δ = σ := by dsimp [δ]; ring
  let s : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * I
  let H : ℝ → ℝ := fun t => ‖logDeriv L4 (s t) / (s t)‖ ^ 2
  obtain ⟨A, _, hv⟩ := logDeriv_L4_vertical_second_moment hG
  have hH : Integrable H := by
    have := (hv δ hd hd').1
    simpa only [hσ_eq] using this
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  -- Bound for each fixed M > 0
  have hM_bound (M : ℝ) (hM : 0 < M) :
      (∫ y in Set.Ioc 0 (Real.log X),
        (Set.Ioi M).indicator (fun y => (smoothedPsi M y * Real.exp (-δ * y)) ^ 2) y) ≤
        Real.exp (2 * M * δ) * ((1 / p) * ∫ t : ℝ, H t) := by
    let F : ℝ → ℂ := fun t => contourMultiplier M 0 (s t) * logDeriv L4 (s t)
    have h1 : Integrable F := by
      have := contour_vertical_right_integrable 0 hM hd hd' hG
      simpa only [hσ_eq] using this
    have hf (t : ℝ) : ‖F t‖ ^ 2 ≤ Real.exp (2 * M * δ) * H t := by
      have hr : (s t - 1 / 2).re = δ := by simp [s, δ]
      have hk := norm_Khat_le hM (s t - 1 / 2)
      rw [hr, abs_of_pos hd] at hk
      have he : F t = -(Khat M (s t - 1 / 2)) * (logDeriv L4 (s t) / (s t)) := by
        dsimp [F, contourMultiplier]; simp; ring
      rw [he, norm_mul, norm_neg, mul_pow]
      have hk2 : ‖Khat M (s t - 1 / 2)‖ ^ 2 ≤ Real.exp (2 * M * δ) := by
        calc ‖Khat M (s t - 1 / 2)‖ ^ 2
            ≤ (Real.exp (M * δ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
          _ = Real.exp (2 * M * δ) := by rw [← Real.exp_nat_mul]; congr 1; ring
      exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
    have hf2i : Integrable (fun t => ‖F t‖ ^ 2) := (hH.const_mul (Real.exp (2 * M * δ))).mono'
      (h1.aestronglyMeasurable.norm.pow _)
      (Eventually.of_forall fun t => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hf t)
    have hf2 : MemLp F 2 := (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mpr hf2i
    obtain ⟨hF2, hPlan⟩ := integral_norm_sq_fourier h1 hf2
    have hF2i := (memLp_two_iff_integrable_sq_norm hF2.1).mp hF2
    let f : ℝ → ℝ := fun y => (1 / p) ^ 2 * ‖FourierTransform.fourier F ((-p⁻¹) * y)‖ ^ 2
    have hfi : Integrable f :=
      (hF2i.comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero hp.ne'))).const_mul ((1 / p) ^ 2)
    have hpt (y : ℝ) (hy : y ∈ Set.Ioc 0 (Real.log X)) :
        (Set.Ioi M).indicator (fun y => (smoothedPsi M y * Real.exp (-δ * y)) ^ 2) y ≤ f y := by
      by_cases hyM : M < y
      · rw [Set.indicator_of_mem (show y ∈ Set.Ioi M from hyM)]
        have h := norm_smoothedPsi_fourier_exact hM hyM hd hd' hG
        simp only [hσ_eq] at h
        have hmul : |smoothedPsi M y * Real.exp (-δ * y)| ≤
            (1 / p) * ‖FourierTransform.fourier F ((-p⁻¹) * y)‖ := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hex : Real.exp (δ * y) * Real.exp (-δ * y) = 1 := by
            rw [← Real.exp_add]; simp
          have h1' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-δ * y)).le
          calc |smoothedPsi M y| * Real.exp (-δ * y)
              ≤ (1 / p * Real.exp (δ * y) * ‖FourierTransform.fourier F (-y / p)‖) * Real.exp (-δ * y) := h1'
            _ = (1 / p) * (Real.exp (δ * y) * Real.exp (-δ * y)) * ‖FourierTransform.fourier F (-y / p)‖ := by ring
            _ = (1 / p) * ‖FourierTransform.fourier F ((-p⁻¹) * y)‖ := by
                rw [hex, mul_one, show (-p⁻¹) * y = -y / p by ring]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hmul 2
        simpa only [sq_abs, mul_pow, f] using hsq
      · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi M from hyM)]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hS : IntegrableOn
        (fun y => (Set.Ioi M).indicator (fun y => (smoothedPsi M y * Real.exp (-δ * y)) ^ 2) y)
        (Set.Ioc 0 (Real.log X)) := by
      refine hfi.integrableOn.mono' ?_ ?_
      · exact (((measurable_smoothedPsi hM).mul (by fun_prop)).pow_const 2).indicator measurableSet_Ioi
          |>.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_of_nonneg]
        · exact hpt y hy
        · by_cases hyM : M < y
          · rw [Set.indicator_of_mem (show y ∈ Set.Ioi M from hyM)]; exact sq_nonneg _
          · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi M from hyM)]
    have hscaled : (∫ y : ℝ, f y) = (1 / p) * (∫ t : ℝ, ‖F t‖ ^ 2) := by
      dsimp only [f]
      rw [integral_const_mul,
        Measure.integral_comp_mul_left (fun t : ℝ => ‖FourierTransform.fourier F t‖ ^ 2) (-p⁻¹),
        inv_neg, inv_inv, abs_neg, abs_of_pos hp, smul_eq_mul, hPlan]
      field_simp [hp.ne']
    have htot : (∫ t : ℝ, ‖F t‖ ^ 2) ≤ Real.exp (2 * M * δ) * (∫ t : ℝ, H t) := by
      calc (∫ t : ℝ, ‖F t‖ ^ 2)
          ≤ ∫ t : ℝ, Real.exp (2 * M * δ) * H t := integral_mono hf2i (hH.const_mul _) hf
        _ = Real.exp (2 * M * δ) * (∫ t : ℝ, H t) := integral_const_mul ..
    calc (∫ y in Set.Ioc 0 (Real.log X),
            (Set.Ioi M).indicator (fun y => (smoothedPsi M y * Real.exp (-δ * y)) ^ 2) y)
        ≤ ∫ y in Set.Ioc 0 (Real.log X), f y :=
          setIntegral_mono_on hS hfi.integrableOn measurableSet_Ioc hpt
      _ ≤ ∫ y : ℝ, f y :=
          setIntegral_le_integral hfi (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (1 / p) * (∫ t : ℝ, ‖F t‖ ^ 2) := hscaled
      _ ≤ (1 / p) * (Real.exp (2 * M * δ) * (∫ t : ℝ, H t)) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = Real.exp (2 * M * δ) * ((1 / p) * ∫ t : ℝ, H t) := by ring
  -- Take M_n = 1 / (n + 1) -> 0 via Dominated Convergence
  let M : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hM (n : ℕ) : 0 < M n := by dsimp [M]; positivity
  have hM1 (n : ℕ) : M n ≤ 1 := by
    dsimp [M]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hMlim : Tendsto M atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let D : ℝ := (Real.log 4 + 4) * Real.exp ((Real.log X + 1) / 2)
  have hpos : 0 ≤ Real.log 4 + 4 := by positivity
  have hbd (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioc 0 (Real.log X)) : |smoothedPsi (M n) y| ≤ D := by
    have h := smoothedPsi_dist_bound (hM n) y 0 D (fun u hu => by
      rw [sub_zero]
      apply (norm_normalizedPsi_le _).trans
      apply mul_le_mul_of_nonneg_left _ hpos
      exact Real.exp_le_exp.mpr (by linarith [hu.1, hy.2, hM1 n]))
    rwa [sub_zero] at h
  have hpt (y : ℝ) (hy : 0 < y) (hc : ContinuousAt normalizedPsi y) :
      Tendsto (fun n => (Set.Ioi (M n)).indicator (fun y => (smoothedPsi (M n) y * Real.exp (-δ * y)) ^ 2) y)
        atTop (𝓝 ((normalizedPsi y * Real.exp ((1 / 2 - σ) * y)) ^ 2)) := by
    have hsm : Tendsto (fun n => smoothedPsi (M n) y) atTop (𝓝 (normalizedPsi y)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨r, hr, hδr⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
      filter_upwards [hMlim.eventually_lt_const hr] with n hn
      rw [Real.dist_eq]
      refine (smoothedPsi_dist_bound (hM n) _ _ _ fun u hu => ?_).trans_lt (half_lt_self hε)
      have he : dist (y - u) y < r := by rw [Real.dist_eq]; simpa using (abs_le.mpr hu).trans_lt hn
      exact (hδr he).le
    have hmul := (hsm.mul_const (Real.exp (-δ * y))).pow 2
    have heq_exp : -δ * y = (1 / 2 - σ) * y := by dsimp [δ]; ring
    rw [heq_exp] at hmul
    refine hmul.congr' ?_
    filter_upwards [hMlim.eventually_lt_const hy] with n hn
    rw [Set.indicator_of_mem (show y ∈ Set.Ioi (M n) from hn), heq_exp]
  have ht := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc 0 (Real.log X)))
    (F := fun n y => (Set.Ioi (M n)).indicator (fun y => (smoothedPsi (M n) y * Real.exp (-δ * y)) ^ 2) y)
    (f := fun y => (normalizedPsi y * Real.exp ((1 / 2 - σ) * y)) ^ 2)
    (bound := fun _ => D ^ 2)
    (fun n => ((((measurable_smoothedPsi (hM n)).mul (by fun_prop)).pow_const 2).indicator measurableSet_Ioi).aestronglyMeasurable)
    (by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (Real.log X))) := ⟨by simp⟩
      exact integrable_const _)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      by_cases hyM : M n < y
      · rw [Set.indicator_of_mem (show y ∈ Set.Ioi (M n) from hyM), Real.norm_of_nonneg (sq_nonneg _)]
        have hexp_le : Real.exp (-δ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1, hd])
        have habs : |smoothedPsi (M n) y * Real.exp (-δ * y)| ≤ D := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |smoothedPsi (M n) y| * Real.exp (-δ * y)
              ≤ D * 1 := mul_le_mul (hbd n y hy) hexp_le (Real.exp_pos _).le (by positivity)
            _ = D := mul_one _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (M n) from hyM), norm_zero]
        exact sq_nonneg D)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (μ := volume) ae_continuousAt_normalizedPsi] with y hy hc
      exact hpt y hy.1 hc)
  have hrhs_lim : Tendsto (fun n => Real.exp (2 * M n * δ) * ((1 / p) * ∫ t : ℝ, H t))
      atTop (𝓝 ((1 / p) * ∫ t : ℝ, H t)) := by
    have h1 : Tendsto (fun n => 2 * M n * δ) atTop (𝓝 0) := by
      have := (hMlim.const_mul 2).mul_const δ
      simpa using this
    have h2 : Tendsto (fun n => Real.exp (2 * M n * δ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h1
    simpa using h2.mul_const ((1 / p) * ∫ t : ℝ, H t)
  exact le_of_tendsto_of_tendsto' ht hrhs_lim (fun n => hM_bound (M n) (hM n))

theorem chebyshev_R1_H1_R1_H1 :
    OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1_H1_R1.H1 := by
  intro hG σ X hσ hX
  rw [lhs_eq_exp_integral σ X hX]
  have hrhs_eq :
      (∫ t : ℝ,
        ‖deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)))
            ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) *
            DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
              ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2) =
      ∫ t : ℝ, ‖logDeriv L4 ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_logDeriv_div_eq]
  rw [hrhs_eq]
  by_cases hgt : 1 < σ
  · exact plancherel_gt_one hgt hX
  · exact plancherel_half_to_one hG hσ (not_lt.mp hgt) hX

end OMA.ChebyshevZeroCount

theorem OMA.solution :
    OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1_H1_R1.H1 :=
  OMA.ChebyshevZeroCount.chebyshev_R1_H1_R1_H1
