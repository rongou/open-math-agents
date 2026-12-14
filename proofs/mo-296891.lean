import OMAStatements.S_mo_296891

open OMA.S_mo_296891

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296891.main) := by
  rintro ⟨k, hk, U, hcompl, hinv⟩
  letI : Field k := hk
  have hv : (0, 1) ∈ weightSubspace k ⊔ U := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨w, hw, u, hu, heq⟩ := Submodule.mem_sup.mp hv
  change w.2 = 0 at hw
  have hu₂ : u.2 = 1 := by
    have h := congrArg Prod.snd heq
    change w.2 + u.2 = 1 at h
    simpa only [hw, zero_add] using h
  have hd : unipotentAct k 1 u - u ∈ weightSubspace k ⊓ U := by
    apply Submodule.mem_inf.mpr
    refine ⟨?_, U.sub_mem (hinv 1 u hu) hu⟩
    change u.2 - u.2 = 0
    exact sub_self _
  rw [hcompl.inf_eq_bot] at hd
  have h := congrArg Prod.fst ((Submodule.mem_bot k).mp hd)
  change (u.1 + ((1 : ℤ) : k) * u.2) - u.1 = 0 at h
  exact (one_ne_zero : (1 : k) ≠ 0) (by simpa [hu₂] using h)
