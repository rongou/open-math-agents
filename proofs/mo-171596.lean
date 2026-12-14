import OMAStatements.S_mo_171596
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

theorem OMA.solution : type_of% @OMA.S_mo_171596.main := by
  dsimp only
  let I : Ideal (Polynomial ℤ) := Ideal.span ({2 * Polynomial.X, Polynomial.X ^ 4} : Set (Polynomial ℤ))
  let J : Ideal (Polynomial ℤ) := Ideal.span ({Polynomial.X ^ 2 + 2 * Polynomial.X, Polynomial.X ^ 4} : Set (Polynomial ℤ))
  let x : OMA.S_mo_171596.CohomRP7 := Ideal.Quotient.mk I Polynomial.X
  let y : OMA.S_mo_171596.KTheoryRP7 := Ideal.Quotient.mk J Polynomial.X
  have h2x : 2 * x = 0 := by
    have hmem : (2 * Polynomial.X : Polynomial ℤ) ∈ I := Ideal.subset_span (by simp)
    have h0 : Ideal.Quotient.mk I (2 * Polynomial.X) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [x, map_ofNat] using h0
  have hx4 : x ^ 4 = 0 := by
    have hmem : (Polynomial.X ^ 4 : Polynomial ℤ) ∈ I := Ideal.subset_span (by simp)
    have h0 : Ideal.Quotient.mk I (Polynomial.X ^ 4) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [x] using h0
  have hy2 : y ^ 2 = -2 * y := by
    have hmem : (Polynomial.X ^ 2 + 2 * Polynomial.X : Polynomial ℤ) ∈ J := Ideal.subset_span (by simp)
    have h0 : Ideal.Quotient.mk J (Polynomial.X ^ 2 + 2 * Polynomial.X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have h0' : y ^ 2 + 2 * y = 0 := by simpa [y, map_ofNat] using h0
    linear_combination h0'
  have hy4 : y ^ 4 = 0 := by
    have hmem : (Polynomial.X ^ 4 : Polynomial ℤ) ∈ J := Ideal.subset_span (by simp)
    have h0 : Ideal.Quotient.mk J (Polynomial.X ^ 4) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [y] using h0
  refine ⟨?_, ?_, hy2, hy4, ?_, ?_⟩
  · intro hx0
    change x = 0 at hx0
    let φ : Polynomial ℤ →+* ZMod 4 :=
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) (2 : ZMod 4)
    have hker : ∀ p ∈ I, φ p = 0 := by
      intro p hp
      refine Submodule.span_induction (p := fun p _ => φ p = 0) ?_ ?_ ?_ ?_ hp
      · rintro q (rfl | rfl)
        · simp [φ]; decide
        · simp [φ]; decide
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro a b _ hb; simp [smul_eq_mul, hb]
    let ψ : OMA.S_mo_171596.CohomRP7 →+* ZMod 4 := Ideal.Quotient.lift I φ hker
    have hval : ψ x = (2 : ZMod 4) := by
      change φ Polynomial.X = 2
      simp [φ]
    rw [hx0, map_zero] at hval
    exact absurd hval (by decide)
  · linear_combination (2 + 3 * x + 2 * x ^ 2) * h2x + hx4
  · calc 8 * y = -((-2) * ((-2) * (-2 * y))) := by ring
      _ = -((-2) * ((-2) * y ^ 2)) := by rw [← hy2]
      _ = -((-2) * (y * (-2 * y))) := by ring
      _ = -((-2) * (y * y ^ 2)) := by rw [← hy2]
      _ = -(y ^ 2 * (-2 * y)) := by ring
      _ = -(y ^ 2 * y ^ 2) := by rw [← hy2]
      _ = -(y ^ 4) := by ring
      _ = 0 := by rw [hy4, neg_zero]
  · intro h4y
    change 4 * y = 0 at h4y
    let φ : Polynomial ℤ →+* ZMod 16 :=
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod 16)) (-2 : ZMod 16)
    have hker : ∀ p ∈ J, φ p = 0 := by
      intro p hp
      refine Submodule.span_induction (p := fun p _ => φ p = 0) ?_ ?_ ?_ ?_ hp
      · rintro q (rfl | rfl)
        · simp [φ]; decide
        · simp [φ]; decide
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro a b _ hb; simp [smul_eq_mul, hb]
    let ψ : OMA.S_mo_171596.KTheoryRP7 →+* ZMod 16 := Ideal.Quotient.lift J φ hker
    have hval : ψ (4 * y) = 4 * (-2 : ZMod 16) := by
      rw [map_mul, map_ofNat]
      change 4 * φ Polynomial.X = 4 * (-2 : ZMod 16)
      simp [φ]
    rw [h4y, map_zero] at hval
    exact absurd hval (by decide)
