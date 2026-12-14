import OMAStatements.S_mo_337578

open OMA.S_mo_337578

namespace OMA.P_mo_337578
end OMA.P_mo_337578

theorem OMA.solution : type_of% @OMA.S_mo_337578.main := by
  intro h
  obtain ⟨s, hs⟩ := h (fun n => Finsupp.single n (1 : ℚ))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset s.support
  have h1 := DFunLike.congr_fun (congrFun hs c) c
  have h0 : s c = 0 := Finsupp.notMem_support_iff.mp hc
  simp [componentComparison, Finsupp.mapRange_apply, h0] at h1
