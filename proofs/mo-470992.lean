import OMAStatements.S_mo_470992

open Set

theorem OMA.solution : type_of% @OMA.S_mo_470992.main := by
  let p : Fin 3 → Bool := fun x => decide (x ≠ 0)
  let r : Fin 3 → Bool := fun x => decide (x = 0)
  refine ⟨p, id, CompleteLatticeHom.setPreimage r, ?_, Function.surjective_id,
    (Set.preimage_injective (f := r)).mpr ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · intro b
    cases b
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · rintro ⟨k, hk, hfactor⟩
    let e := OrderEmbedding.ofMapLEIff k (fun A B => by
      constructor
      · intro h
        apply inf_eq_left.mp (hk ?_)
        rw [map_inf, inf_eq_left.mpr h]
      · exact fun h => OrderHomClass.mono k h)
    let iso := OrderIso.ofSurjective e (Finite.surjective_of_injective hk)
    have hatom : IsAtom (k ({0} : Set (Fin 3))) :=
      (iso.isAtom_iff _).2 (Set.isAtom_singleton _)
    obtain ⟨a, ha⟩ := Set.isAtom_iff.mp hatom
    have hr : r ⁻¹' ({true} : Set Bool) = ({0} : Set (Fin 3)) := by
      ext x
      simp [r]
    have hzero := hfactor ({true} : Set Bool)
    change k (r ⁻¹' {true}) = p ⁻¹' {true} at hzero
    rw [hr, ha] at hzero
    have hmem {x : Fin 3} (hx : x ≠ 0) : x = a := by
      have : x ∈ p ⁻¹' ({true} : Set Bool) := by simpa [p] using hx
      rwa [← hzero, Set.mem_singleton_iff] at this
    exact (by decide : (1 : Fin 3) ≠ 2) ((hmem (x := 1) (by decide)).trans
      (hmem (x := 2) (by decide)).symm)
