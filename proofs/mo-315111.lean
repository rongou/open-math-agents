import OMAStatements.S_mo_315111
import Mathlib
open OMA.S_mo_315111

theorem OMA.S_mo_315111.irred_eval (x1 x2 y1 y2 : ℤ) :
    2 * hermEval irredPol ⟨x1, x2⟩ ⟨y1, y2⟩ =
      (2 * x1 - 5 * y2) ^ 2 + 5 * y2 ^ 2 + 5 * (2 * x2 + y1) ^ 2 + y1 ^ 2 := by
  simp only [hermEval, irredPol, zNorm, zMul, zConj]; ring

theorem OMA.S_mo_315111.irred_ne_one (x y : ZSqrtNeg5) : hermEval irredPol x y ≠ 1 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  intro h
  have e := OMA.S_mo_315111.irred_eval x1 x2 y1 y2
  rw [h] at e
  have hy2 : y2 = 0 := by nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg (2 * x2 + y1), sq_nonneg y1, sq_nonneg y2]
  subst hy2
  have hy1 : y1 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * x1), sq_nonneg (2 * x2 + y1)]
  have hb : -1 ≤ y1 ∧ y1 ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases y1
  · have : 5 * (2 * x2 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x1)]
    have : (2 * x2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * x2 - 1)]
    have : 2 * x2 - 1 = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
    omega
  · have : 4 * x1 ^ 2 + 20 * x2 ^ 2 = 2 := by linear_combination -e
    omega
  · have : 5 * (2 * x2 + 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x1)]
    have : (2 * x2 + 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * x2 + 1)]
    have : 2 * x2 + 1 = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
    omega

/-- Künneth/Riemann–Roch numerics are arithmetic; pullback identities are polynomial identities
in the coordinates; the product form is a sum of norms, and twice the irreducible form is
(2x₁−5y₂)²+5y₂²+5(2x₂+y₁)²+y₁², which never equals 2, so no endomorphism carries it to the
product polarization (which represents 1). -/
theorem OMA.solution : type_of% @OMA.S_mo_315111.main := by
  refine ⟨⟨fun m n hm hn => ?_, by decide⟩, ⟨fun g H x y => ?_, fun g H => ?_⟩, ?_⟩
  · have hk : kunnethProduct m n = (m * n, 0, 0) := by simp [kunnethProduct, ellipticCohom]
    refine ⟨hk, ?_, ?_, ?_⟩
    · rw [hk]; simp [eulerChar, productSelfInter]; ring
    · rw [hk]; exact mul_eq_one
    · simp only [productSelfInter]
      constructor
      · intro h
        have h' : (m : ℤ) * n = 1 := by linarith
        have : m * n = 1 := by exact_mod_cast h'
        exact mul_eq_one.mp this
      · rintro ⟨rfl, rfl⟩; norm_num
  · obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := g
    obtain ⟨ha, ⟨h1, h2⟩, hc⟩ := H
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only [hermEval, hermPullback, matAct, zNorm, zMul, zConj, zAdd]
    ring
  · obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := g
    obtain ⟨ha, ⟨h1, h2⟩, hc⟩ := H
    simp only [hermDet, hermEval, hermPullback, matDet, zNorm, zMul, zConj, zAdd, zNeg]
    ring
  · refine ⟨by decide, fun x y => ?_, by decide, by decide, fun x y => ?_,
      OMA.S_mo_315111.irred_ne_one, ?_⟩
    · obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      have e : hermEval prodPol ⟨x1, x2⟩ ⟨y1, y2⟩ = x1 ^ 2 + 5 * x2 ^ 2 + (y1 ^ 2 + 5 * y2 ^ 2) := by
        simp only [hermEval, prodPol, zNorm, zMul, zConj]; ring
      rw [e]
      refine ⟨by positivity, ?_⟩
      simp only [ZSqrtNeg5.mk.injEq]
      constructor
      · intro h
        have : x1 ^ 2 = 0 ∧ x2 ^ 2 = 0 ∧ y1 ^ 2 = 0 ∧ y2 ^ 2 = 0 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg y1, sq_nonneg y2]
        simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at this
        exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; norm_num
    · obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      have e := OMA.S_mo_315111.irred_eval x1 x2 y1 y2
      refine ⟨by nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg (2 * x2 + y1), sq_nonneg y1, sq_nonneg y2], ?_⟩
      simp only [ZSqrtNeg5.mk.injEq]
      constructor
      · intro h
        rw [h] at e
        have hy1 : y1 = 0 := by nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg (2 * x2 + y1), sq_nonneg y1, sq_nonneg y2]
        have hy2 : y2 = 0 := by nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg (2 * x2 + y1), sq_nonneg y1, sq_nonneg y2]
        subst hy1 hy2
        have hx1 : x1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2]
        have hx2 : x2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2]
        exact ⟨⟨hx1, hx2⟩, rfl, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; decide
    · rintro ⟨g, hg⟩
      have h1 : hermEval (hermPullback g irredPol) ⟨1, 0⟩ ⟨0, 0⟩ = 1 := by rw [hg]; decide
      have h2 : hermEval (hermPullback g irredPol) ⟨1, 0⟩ ⟨0, 0⟩ =
          hermEval irredPol (matAct g ⟨1, 0⟩ ⟨0, 0⟩).1 (matAct g ⟨1, 0⟩ ⟨0, 0⟩).2 := by
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := g
        simp only [hermEval, hermPullback, matAct, irredPol, zNorm, zMul, zConj, zAdd]
        ring
      exact OMA.S_mo_315111.irred_ne_one _ _ (h2 ▸ h1)
