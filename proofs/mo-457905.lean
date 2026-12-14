import OMAStatements.S_mo_457905
import Mathlib

namespace OMA.Helper
open OMA.S_mo_457905

variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma J_neg {J : V → V} (h : IsLinearEndo J) (x : V) : J (-x) = -J x := by
  have := h.2 (-1) x
  simpa using this

lemma J_sub {J : V → V} (h : IsLinearEndo J) (x y : V) : J (x - y) = J x - J y := by
  rw [sub_eq_add_neg, h.1, J_neg h, ← sub_eq_add_neg]

lemma J_zero {J : V → V} (h : IsLinearEndo J) : J 0 = 0 := by
  have := h.2 0 0
  simpa using this

lemma bneg1 {br : V → V → V} (h : IsLieBracket br) (x y : V) : br (-x) y = -br x y := by
  have := h.2.1 (-1) x y
  simpa using this

lemma bneg2 {br : V → V → V} (h : IsLieBracket br) (x y : V) : br x (-y) = -br x y := by
  have := h.2.2.2.1 (-1) x y
  simpa using this

lemma bskew {br : V → V → V} (h : IsLieBracket br) (x y : V) : br y x = -br x y := by
  have := h.2.2.2.2.1 (x + y)
  rw [h.1, h.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.1] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa using this

lemma nskew {br : V → V → V} {J : V → V} (hb : IsLieBracket br) (hJ : IsAlmostComplex J)
    (x y : V) : nijenhuis br J x y = -nijenhuis br J y x := by
  simp only [nijenhuis]
  rw [bskew hb (J x) (J y), bskew hb (J x) y, bskew hb x (J y), bskew hb x y,
    J_neg hJ.1, J_neg hJ.1]
  abel

lemma nanti {br : V → V → V} {J : V → V} (hb : IsLieBracket br) (hJ : IsAlmostComplex J)
    (x y : V) : nijenhuis br J (J x) y = -J (nijenhuis br J x y) := by
  simp only [nijenhuis, hJ.2, bneg1 hb, J_sub hJ.1, J_neg hJ.1]
  abel

lemma nself {br : V → V → V} {J : V → V} (hb : IsLieBracket br) (hJ : IsAlmostComplex J)
    (x : V) : nijenhuis br J x x = 0 := by
  simp only [nijenhuis, hb.2.2.2.2.1]
  rw [bskew hb x (J x), J_neg hJ.1]
  simp

lemma nadd {br : V → V → V} {J : V → V} (hb : IsLieBracket br) (hJ : IsAlmostComplex J)
    (x y z : V) : nijenhuis br J x (y + z) = nijenhuis br J x y + nijenhuis br J x z := by
  simp only [nijenhuis, hJ.1.1, hb.2.2.1]
  abel

lemma nsmul {br : V → V → V} {J : V → V} (hb : IsLieBracket br) (hJ : IsAlmostComplex J)
    (x y : V) (c : ℝ) : nijenhuis br J x (c • y) = c • nijenhuis br J x y := by
  simp only [nijenhuis, hJ.1.2, hb.2.2.2.1, smul_sub]

lemma odd (k : ℕ) (J : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ))
    (h : IsAlmostComplex J) : False := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  let L : (Fin (2*k+1) → ℝ) →ₗ[ℝ] (Fin (2*k+1) → ℝ) := ⟨⟨J, h1⟩, h2⟩
  have hL : L.comp L = (-1 : ℝ) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [L, h3]
  have := congrArg LinearMap.det hL
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun,
    Odd.neg_one_pow ⟨k, rfl⟩] at this
  nlinarith [mul_self_nonneg (LinearMap.det L)]

end OMA.Helper

open OMA.S_mo_457905 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_457905.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro V _ _ J hJ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y hxy
      have := congrArg J hxy
      rw [hJ.2, hJ.2] at this
      exact neg_inj.mp this
    · intro y
      exact ⟨-J y, by rw [J_neg hJ.1, hJ.2, neg_neg]⟩
    · intro x
      exact ⟨by rw [J_neg hJ.1, hJ.2, neg_neg], by rw [hJ.2, neg_neg]⟩
    · intro c v hv
      have e : (c * c + 1) • v = 0 := by
        rw [add_smul, one_smul, mul_smul, ← hv, ← hJ.1.2, ← hv, hJ.2, neg_add_cancel]
      have hc : c * c + 1 ≠ 0 := by nlinarith [mul_self_nonneg c]
      exact (smul_eq_zero.mp e).resolve_left hc
  · intro k J h
    exact odd k J h
  · intro V _ _ br J hb hJ
    refine ⟨nskew hb hJ, nself hb hJ, nanti hb hJ, ?_, ?_⟩
    · intro x y
      rw [nskew hb hJ, nanti hb hJ, nskew hb hJ y x, J_neg hJ.1, neg_neg]
    · intro x a b
      rw [nadd hb hJ, nsmul hb hJ, nsmul hb hJ, nskew hb hJ x (J x), nanti hb hJ, nself hb hJ,
        J_zero hJ.1]
      simp
  · intro V _ _ br J hb hJ x y
    simp only [complexBracketParts, nijenhuis, hJ.1.1]
    abel
  · intro V _ _ J hJ
    refine ⟨?_, ?_⟩
    · intro u v
      simp [diffNijenhuis, J_zero hJ.1]
    · intro A Ainv hA hAi h1 h2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x y
        simp only [hAi.1, hJ.1.1, hA.1]
      · intro c x
        simp only [hAi.2, hJ.1.2, hA.2]
      · intro x
        simp only [h2, hJ.2, J_neg hA, h1]
  · intro r h0 h1 N
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 h1
    rw [← Finset.range_eq_Ico, pow_zero] at this
    exact this
  · intro M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    exact ⟨N, by simpa [schauderPartialSum] using hN⟩
  · intro n J hJ
    refine ⟨?_, ?_⟩
    · intro u v
      simp only [symmetrizedDot, euclDot, hJ.2, Pi.neg_apply, neg_mul_neg]
      ring
    · intro u
      simp only [symmetrizedDot, euclDot, hJ.2, Pi.neg_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      ring
