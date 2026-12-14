import OMAStatements.S_mo_204450
import Mathlib
open OMA.S_mo_204450

theorem OMA.solution : type_of% @OMA.S_mo_204450.main := by
  intro k _
  let d : FreeAbelianGroup (Rep k) →+ ℤ :=
    FreeAbelianGroup.lift (fun A => (Module.finrank k A.V : ℤ))
  have hd : relations k ≤ d.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨A, B, C, ⟨i, p, _, _, hi, he, hp⟩, rfl⟩
    have h := p.finrank_range_add_finrank_ker
    rw [LinearMap.exact_iff.mp he, LinearMap.finrank_range_of_inj hi,
      LinearMap.range_eq_top.mpr hp, finrank_top] at h
    change d (_ - _ - _) = 0
    simp [d]
    omega
  let length : (FreeAbelianGroup (Rep k) ⧸ relations k) →+ ℤ := QuotientAddGroup.lift (relations k) d hd
  intro h
  have h' := congrArg length h
  change d (FreeAbelianGroup.of (regular k)) = d (FreeAbelianGroup.of (residue k)) at h'
  simp only [d, FreeAbelianGroup.lift_apply_of] at h'
  change (Module.finrank k (k × k) : ℤ) = (Module.finrank k k : ℤ) at h'
  simp [Module.finrank_prod] at h'
