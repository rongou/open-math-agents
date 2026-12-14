import OMAStatements.S_mo_498671

-- The maps x ↦ p x 0 and x ↦ p x 1 agree on singles, hence everywhere (Finsupp.lhom_ext');
-- but the preimage of n ↦ n (second difference zero) separates them.
theorem OMA.solution : type_of% @OMA.S_mo_498671.main := fun ⟨p, hp, hs⟩ =>
  have ⟨a, ha⟩ := hs (↑) ⟨2, by ext; simp [OMA.S_mo_498671.diff]⟩
  by simpa [ha] using LinearMap.congr_fun (Finsupp.lhom_ext' (φ := .proj 0 ∘ₗ p) (ψ := .proj 1 ∘ₗ p) fun _ => by ext; simp [hp]) a
