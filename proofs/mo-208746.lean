import OMAStatements.S_mo_208746

open OMA.S_mo_208746

namespace OMA.P_mo_208746

theorem no_rep_zero (E : Type) [Group E] : ¬ HasNontrivialRep E 0 := by
  rintro ⟨ρ, g, v, h⟩
  exact h (Subsingleton.elim _ _)

def signRep (G : Type) [Group G] :
    Representation ℂ (G × Equiv.Perm (Fin 3)) (Fin 1 → ℂ) where
  toFun e := (((Equiv.Perm.sign e.2 : ℤˣ) : ℤ) : ℂ) • LinearMap.id
  map_one' := by
    ext v i
    simp
  map_mul' := by
    intro a b
    ext v i
    simp [Module.End.mul_apply, mul_smul]
    ring

end OMA.P_mo_208746

open OMA.P_mo_208746 in
theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d _hd
  constructor
  · rintro ⟨E, _, _, π, _, _, k, hk, hrep⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact no_rep_zero E hrep
    omega
  · intro h1
    refine ⟨G × Equiv.Perm (Fin 3), inferInstance, inferInstance, MonoidHom.fst G _,
      fun g => ⟨(g, 1), rfl⟩, ?_, 1, h1, ?_⟩
    · intro hc
      have hm : ((1 : G), Equiv.swap (0 : Fin 3) 1) ∈ (MonoidHom.fst G (Equiv.Perm (Fin 3))).ker := by
        rw [MonoidHom.mem_ker]
        rfl
      have := Subgroup.mem_center_iff.mp (hc hm) ((1 : G), Equiv.swap (1 : Fin 3) 2)
      have h2 := congrArg (fun p => p.2 (0 : Fin 3)) this
      simp only [Prod.snd_mul, Equiv.Perm.mul_apply] at h2
      revert h2
      decide
    · refine ⟨signRep G, ((1 : G), Equiv.swap (0 : Fin 3) 1), fun _ => 1, ?_⟩
      intro h
      have h2 := congrFun h 0
      simp [signRep] at h2 <;> norm_num at h2
