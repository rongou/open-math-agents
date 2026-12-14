import OMAStatements.S_mo_192276

open OMA.S_mo_192276

theorem OMA.solution : type_of% @OMA.S_mo_192276.main := by
  intro G _ ρ hinj htr g hg
  have hρ : ρ g ≠ 1 := by
    intro h
    apply hg
    apply hinj
    rw [h, map_one]
  obtain ⟨x, hx⟩ : ∃ x, ρ g x ≠ x := by
    by_contra hcon
    push_neg at hcon
    exact hρ (Equiv.ext hcon)
  intro hS
  have hfin := hS.image (fun k : G => ρ k 0)
  apply (Set.finite_singleton (0:ℤ)).infinite_compl
  apply hfin.subset
  intro d hd
  have hd' : (0:ℤ) ≠ d := by
    rintro rfl
    exact hd (Set.mem_singleton _)
  obtain ⟨h, h1, h2⟩ := htr x (ρ g x) 0 d (Ne.symm hx) hd'
  refine ⟨h * g * h⁻¹, ⟨h, rfl⟩, ?_⟩
  show ρ (h * g * h⁻¹) 0 = d
  rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← h1
    ]
  simpa using h2
