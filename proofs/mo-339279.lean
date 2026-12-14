import OMAStatements.S_mo_339279
import Mathlib

-- Problem: mo-339279
-- Upstream: https://mathoverflow.net/questions/339279
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_339279
open OMA.S_mo_339279

theorem sumInt_eq (n : Nat) (f : Nat → Int) : sumInt n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem sumInt_fin (n : Nat) (g : Fin n → Int) :
    sumInt n (fun k => if hk : k < n then g ⟨k, hk⟩ else 0) = ∑ k : Fin n, g k := by
  rw [sumInt_eq, ← Fin.sum_univ_eq_sum_range (fun k => if hk : k < n then g ⟨k, hk⟩ else 0) n]
  apply Finset.sum_congr rfl
  intro k _
  simp

end OMA.Aux_mo_339279

open OMA.S_mo_339279 in
theorem OMA.solution : type_of% @OMA.S_mo_339279.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n A v
    constructor
    · have key : ∀ i j : Fin n, splitForm n (ogRow n A v i) (ogRow n A v j) = A i j + A j i := by
        intro i j
        have h := OMA.Aux_mo_339279.sumInt_fin n (fun k : Fin n =>
          (ogRow n A v i).1 k * (ogRow n A v j).2.2 k + (ogRow n A v i).2.2 k * (ogRow n A v j).1 k)
        unfold splitForm
        rw [h]
        simp [ogRow, Finset.sum_add_distrib, Finset.sum_ite_eq']
        ring
      simp only [key, IsSkewSymm]
    · intro c hc j
      have h := OMA.Aux_mo_339279.sumInt_fin n (fun k : Fin n => c k * (ogRow n A v k).1 j)
      have h2 := hc j
      rw [h] at h2
      simpa [ogRow, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h2
  · intro a01 a02 a12 v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [matC3, skew3, det2, det3, sub2of3, augPfaff3, pfaff4] <;> ring
  · intro a01 a02 a03 a12 a13 a23 v
    simp [det4, det3, matC4, skew4, pfaff4]
    ring
