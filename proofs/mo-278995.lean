import OMAStatements.S_mo_278995

open OMA.S_mo_278995

theorem OMA.solution : type_of% @OMA.S_mo_278995.main := by
  intro K _ V _ _ d curv hcurv
  have hcurv_apply (k : ℕ) (x : V k) :
      curv k x = d (k + 1) (d k x) := by
    rw [hcurv k]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k x hx
    have hx' : d (k + 1) (d k x) = 0 := by
      rw [← hcurv_apply k x]
      exact LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    rw [hcurv_apply (k + 1) (d k x), hx', map_zero]
  · intro k x hx
    rw [← hcurv_apply k x]
    exact LinearMap.mem_ker.mp hx
  · intro S _ hdd k x hx
    apply LinearMap.mem_ker.mpr
    rw [hcurv_apply k x]
    exact hdd k x hx
