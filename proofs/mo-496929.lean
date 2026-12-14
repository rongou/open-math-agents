import OMAStatements.S_mo_496929
import Mathlib

namespace OMA.Sol496929
open OMA.S_mo_496929

theorem e1 {A : Type} [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A) :
    c1Form (conjU2 U Ω) =
      -((cxAdd (mat2Mul (skewHerm2ToMat Ω) (mat2Mul (mat2Adj U) U)).m00
        (mat2Mul (skewHerm2ToMat Ω) (mat2Mul (mat2Adj U) U)).m11).im) := by
  obtain ⟨⟨pr, pi⟩, ⟨qr, qi⟩, ⟨rr, ri⟩, ⟨sr, si⟩⟩ := U
  obtain ⟨a, b, c, d⟩ := Ω
  simp only [c1Form, conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
  ring

theorem e2 {A : Type} [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A) :
    c2Form (conjU2 U Ω) = c2Form Ω *
      ((cxMul (mat2Mul (mat2Adj U) U).m00 (mat2Mul (mat2Adj U) U).m11).re -
        (cxMul (mat2Mul (mat2Adj U) U).m01 (mat2Mul (mat2Adj U) U).m10).re) := by
  obtain ⟨⟨pr, pi⟩, ⟨qr, qi⟩, ⟨rr, ri⟩, ⟨sr, si⟩⟩ := U
  obtain ⟨a, b, c, d⟩ := Ω
  simp only [c2Form, conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
  ring

theorem p1 {A : Type} [CommRing A] (Ω : SkewHerm2 A) :
    c2Form Ω = pfaffian4 (realifyU2 Ω) ∧
      2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) = negTraceSq4 (realifyU2 Ω) := by
  obtain ⟨a, b, c, d⟩ := Ω
  simp only [c2Form, c1Form, pfaffian4, negTraceSq4, realifyU2]
  constructor <;> ring

end OMA.Sol496929

/-- The Chern forms equal the Pfaffian / trace-square of the realification by `ring`;
for unitary `U`, `c₁(UΩU*)` and `c₂(UΩU*)` are expressed through `U*U = 1` (trace and
determinant identities), so they are invariant, and then so are Pfaffian and trace-square;
the η facts are rational arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_496929.main := by
  open OMA.S_mo_496929 OMA.Sol496929 in
  refine ⟨fun A _ Ω => p1 Ω, ?_, ?_, ?_⟩
  · intro K _ _ Ω
    obtain ⟨a, b, c, d⟩ := Ω
    simp only [c2Form, c1Form, pfaffian4, p1Form, realifyU2]
    ring
  · intro A _ U Ω hU
    have hc1 : c1Form (conjU2 U Ω) = c1Form Ω := by
      rw [e1, hU.1]
      obtain ⟨a, b, c, d⟩ := Ω
      simp only [c1Form, mat2Mul, mat2One, skewHerm2ToMat, cxAdd, cxMul]
      ring
    have hc2 : c2Form (conjU2 U Ω) = c2Form Ω := by
      rw [e2, hU.1]
      simp only [mat2One, cxMul]
      ring
    refine ⟨?_, hc1, hc2, ?_, ?_⟩
    · obtain ⟨⟨pr, pi⟩, ⟨qr, qi⟩, ⟨rr, ri⟩, ⟨sr, si⟩⟩ := U
      obtain ⟨a, b, c, d⟩ := Ω
      simp only [conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj, Mat2Cx.mk.injEq,
        Cx.mk.injEq]
      and_intros
      all_goals first | trivial | ring
    · rw [← (p1 _).1, ← (p1 _).1, hc2]
    · rw [← (p1 _).2, ← (p1 _).2, hc1, hc2]
  · refine ⟨?_, ?_, ?_⟩
    · intro σ χ η h
      have : η = 0 := by linarith
      subst this; simp [apsC1Sq]
    · intro σ₁ σ₂ χ₁ χ₂ η₁ η₂ h
      simp only [apsC1Sq]; push_cast; linarith
    · intro σ χ n h
      simp only [apsC1Sq] at h
      have h' : ((9 * σ * 3 + 18 * χ - 9 * n : ℤ) : ℚ) = 6 := by
        push_cast; linarith
      have h'' : 9 * σ * 3 + 18 * χ - 9 * n = 6 := by exact_mod_cast h'
      omega
