import OMAStatements.S_mo_465841
import Mathlib

namespace OMA.MO465841

open OMA.S_mo_465841

open OMA.S_mo_465841

theorem m2ext (A B : Rat × Rat × Rat × Rat) (h1 : A.1 = B.1) (h2 : A.2.1 = B.2.1)
    (h3 : A.2.2.1 = B.2.2.1) (h4 : A.2.2.2 = B.2.2.2) : A = B :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

theorem kill (u v : Rat × Rat × Rat) :
    killingSL2 u v = 4 * tr2 (mul2 (sl2 u.1 u.2.1 u.2.2) (sl2 v.1 v.2.1 v.2.2)) := by
  obtain ⟨h1, x1, y1⟩ := u
  obtain ⟨h2, x2, y2⟩ := v
  simp only [killingSL2, tr2, mul2, sl2]
  ring

theorem part2 (a b ap bp : Rat) :
    mul2 matJ (symMat a b) = smul2 (-1) (mul2 (symMat a b) matJ) ∧
    mul2 (mul2 matJ (symMat a b)) (mul2 matJ (symMat ap bp)) =
      mul2 (symMat a b) (symMat ap bp) ∧
    comm2 (smul2 (-1) matJ) (symMat ap bp) = smul2 (-2) (mul2 matJ (symMat ap bp)) ∧
    tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) =
      -tr2 (mul2 (symMat a b) (mul2 matJ (symMat ap bp))) ∧
    tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) = 2 * (a * bp - ap * b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply m2ext <;> simp only [mul2, smul2, matJ, symMat, sl2] <;> ring
  · apply m2ext <;> simp only [mul2, matJ, symMat, sl2] <;> ring
  · apply m2ext <;> simp only [comm2, sub2, mul2, smul2, matJ, symMat, sl2] <;> ring
  · simp only [tr2, mul2, matJ, symMat, sl2]
    ring
  · simp only [tr2, mul2, matJ, symMat, sl2]
    ring

theorem main' : 
    (comm2 (sl2 1 0 0) (sl2 0 1 0) = smul2 (-2) (sl2 0 0 1) ∧
     comm2 (sl2 1 0 0) (sl2 0 0 1) = smul2 (-2) (sl2 0 1 0) ∧
     comm2 (sl2 0 1 0) (sl2 0 0 1) = smul2 2 (sl2 1 0 0) ∧
     mul2 matJ matJ = (-1, 0, 0, -1) ∧
     ∀ u v : Rat × Rat × Rat,
       killingSL2 u v = 4 * tr2 (mul2 (sl2 u.1 u.2.1 u.2.2) (sl2 v.1 v.2.1 v.2.2))) ∧
    (∀ a b ap bp : Rat,
      mul2 matJ (symMat a b) = smul2 (-1) (mul2 (symMat a b) matJ) ∧
      mul2 (mul2 matJ (symMat a b)) (mul2 matJ (symMat ap bp)) =
        mul2 (symMat a b) (symMat ap bp) ∧
      comm2 (smul2 (-1) matJ) (symMat ap bp) = smul2 (-2) (mul2 matJ (symMat ap bp)) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) =
        -tr2 (mul2 (symMat a b) (mul2 matJ (symMat ap bp))) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) = 2 * (a * bp - ap * b)) ∧
    (∀ a b ap bp : Rat,
      wpIntegrand a b ap bp = (1 / 2) * (a * bp - ap * b) ∧
      coframeWedgeTr a b ap bp = (1 / 2) * wpIntegrand a b ap bp ∧
      4 * coframeWedgeTr a b ap bp = 2 * wpIntegrand a b ap bp ∧
      lcBochnerIntegrand a b ap bp = -2 * wpIntegrand a b ap bp ∧
      4 * lcBochnerIntegrand a b ap bp = -8 * wpIntegrand a b ap bp)
    := by
  refine ⟨⟨?_, ?_, ?_, ?_, kill⟩, part2, ?_⟩
  · apply m2ext <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> ring
  · apply m2ext <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> ring
  · apply m2ext <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> ring
  · apply m2ext <;> simp only [mul2, matJ, sl2] <;> ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [wpIntegrand, tr2, mul2, matJ, symMat, sl2]
      ring
    · simp only [coframeWedgeTr, wpIntegrand, tr2, sub2, mul2, smul2, matJ, symMat, sl2]
      ring
    · simp only [coframeWedgeTr, wpIntegrand, tr2, sub2, mul2, smul2, matJ, symMat, sl2]
      ring
    · simp only [lcBochnerIntegrand, wpIntegrand, tr2, comm2, sub2, mul2, smul2, matJ, symMat,
        sl2]
      ring
    · simp only [lcBochnerIntegrand, wpIntegrand, tr2, comm2, sub2, mul2, smul2, matJ, symMat,
        sl2]
      ring

end OMA.MO465841

theorem OMA.solution : type_of% @OMA.S_mo_465841.main := by
  exact OMA.MO465841.main'
