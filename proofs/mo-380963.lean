import OMAStatements.S_mo_380963

-- The map s ↦ ℓ (x * s) on the kernel of the last coordinate ℓ has a nonzero kernel element s
-- (dimension at least 2 > 1), and then x * s and s are both short.
theorem OMA.solution : type_of% @OMA.S_mo_380963.main := by
  intro F L _ _ _ _ pb hd x
  have := Module.Finite.of_basis pb.basis
  let i : Fin pb.dim := ⟨pb.dim - 1, by omega⟩
  let ℓ := pb.basis.coord i
  have := ℓ.finrank_range_add_finrank_ker
  have := (LinearMap.range ℓ).finrank_le
  have := pb.finrank
  obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (ℓ.comp (LinearMap.mulLeft F x)).domRestrict (LinearMap.ker ℓ)) (by simp at *; omega))
  have c (w : L) (hw : ℓ w = 0) j (hj : j.val = i.val) : pb.basis.repr w j = 0 := Fin.ext hj ▸ hw
  exact ⟨x * s, s, fun hz => hs0 (Subtype.ext hz), c _ hs, c _ s.2, rfl⟩
