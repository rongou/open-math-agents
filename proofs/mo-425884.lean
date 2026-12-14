import OMAStatements.S_mo_425884
import Mathlib

namespace OMA.MO425884

open OMA.S_mo_425884

open OMA.S_mo_425884

theorem partA (d ω11 ω12 ω21 ω22 : Rat) (z m1 n1 n2 : Rat × Rat) :
    thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
        thetaExp d ω11 ω12 ω21 ω22 z n1 -
        thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
        2 * d * dot2 n2 m1 =
      d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
  simp only [thetaExp, bilin2, dot2, latticeShift]
  ring

theorem partB (d ω11 ω12 ω21 ω22 : Rat) (hd : d ≠ 0) :
    (∀ z m1 n1 n2 : Rat × Rat,
      thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
        thetaExp d ω11 ω12 ω21 ω22 z n1 -
        thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
        2 * d * dot2 n2 m1 = 0) ↔ ω12 = ω21 := by
  constructor
  · intro h
    have h1 := h (0, 0) (0, 0) (1, 0) (0, 1)
    have e := partA d ω11 ω12 ω21 ω22 (0, 0) (0, 0) (1, 0) (0, 1)
    have e2 : d * (ω12 - ω21) * ((1 : Rat) * 1 - 0 * 0) = 0 := e.symm.trans h1
    have h2 : d * (ω12 - ω21) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hd
    · linarith
  · intro h z m1 n1 n2
    rw [partA, h]
    ring

theorem dim1 (g : Nat) : thetaDim 1 g = 1 := one_pow g

theorem dim3 (d g : Nat) (hd : 3 ≤ d) (hg : 1 ≤ g) : 3 ≤ thetaDim d g := by
  have h1 : d ^ 1 ≤ d ^ g := Nat.pow_le_pow_right (by omega) hg
  rw [pow_one] at h1
  exact le_trans hd h1

theorem main' : 
    ((∀ d ω11 ω12 ω21 ω22 : Rat, ∀ z m1 n1 n2 : Rat × Rat,
        thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
          thetaExp d ω11 ω12 ω21 ω22 z n1 -
          thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
          2 * d * dot2 n2 m1 =
        d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1)) ∧
     (∀ d ω11 ω12 ω21 ω22 : Rat, d ≠ 0 →
        ((∀ z m1 n1 n2 : Rat × Rat,
          thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
            thetaExp d ω11 ω12 ω21 ω22 z n1 -
            thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
            2 * d * dot2 n2 m1 = 0) ↔ ω12 = ω21))) ∧
    ((∀ g : Nat, thetaDim 1 g = 1) ∧
     (∀ d g : Nat, 3 ≤ d → 1 ≤ g → 3 ≤ thetaDim d g) ∧
     thetaDim 3 1 - 1 = 2 ∧ thetaDim 3 2 - 1 = 8) ∧
    (∀ ell sp g : Nat,
      (ell : Int) - (sp : Int) = (g : Int) + 1 - (g : Int) →
      1 ≤ ell ∧ (ell = 1 ↔ sp = 0)) ∧
    (theta4Coeff 0 = 1 ∧
     theta4Coeff 1 = 8 * sumDivNot4 1 ∧
     theta4Coeff 2 = 8 * sumDivNot4 2 ∧
     theta4Coeff 3 = 8 * sumDivNot4 3 ∧
     theta4Coeff 4 = 8 * sumDivNot4 4 ∧
     theta4Coeff 5 = 8 * sumDivNot4 5)
    := by
  refine ⟨⟨partA, partB⟩, ⟨dim1, dim3, by decide, by decide⟩, ?_, ?_⟩
  · intro ell sp g h
    omega
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end OMA.MO425884

theorem OMA.solution : type_of% @OMA.S_mo_425884.main := by
  exact OMA.MO425884.main'
