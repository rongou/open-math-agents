import OMAStatements.S_arxiv_2604_15288
import Mathlib

open OMA.S_arxiv_2604_15288 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  intro U X Z Y _ _ _ _ pU pX pZ pY hU0 hU1 hX0 hX1 hZ0 hZ1 hY0 hY1 hpos xs y
  have hobs : ∀ x z w, obs pU pX pZ pY x z w = pZ x z * ∑ u, pU u * pX u x * pY z u w := by
    intro x z w
    unfold obs
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hXZ : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * ∑ u, pU u * pX u x := by
    intro x z
    unfold obsXZ
    simp_rw [hobs, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, hY1, mul_one]
  have hXm : ∀ x, obsX pU pX pZ pY x = ∑ u, pU u * pX u x := by
    intro x
    unfold obsX
    simp_rw [hXZ, ← Finset.sum_mul, hZ1, one_mul]
  have hposXZ : ∀ x z, 0 < obsXZ pU pX pZ pY x z := by
    intro x z
    unfold obsXZ
    exact Finset.sum_pos (fun w _ => hpos x z w) ⟨y, Finset.mem_univ _⟩
  have hne : ∀ x z, pZ x z ≠ 0 ∧ (∑ u, pU u * pX u x) ≠ 0 := by
    intro x z
    have h := (hposXZ x z).ne'
    rw [hXZ] at h
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  unfold frontDoor doEffect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hXm, hXZ]
  obtain ⟨h1, h2⟩ := hne xs z
  have e1 : pZ xs z * (∑ u, pU u * pX u xs) / (∑ u, pU u * pX u xs) = pZ xs z := by
    field_simp
  rw [e1]
  have e2 : ∀ x, obs pU pX pZ pY x z y / obsXZ pU pX pZ pY x z * obsX pU pX pZ pY x
      = ∑ u, pU u * pX u x * pY z u y := by
    intro x
    obtain ⟨h3, h4⟩ := hne x z
    rw [hobs, hXZ, hXm]
    field_simp
  simp_rw [e2]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ∑ x, pU u * pX u x * pY z u y = pU u * pY z u y * ∑ x, pX u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hX1]
  ring
