import OMAStatements.S_mo_87146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87146.main := by
  classical
  intro R _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨v,hv,hx⟩ := SetLike.exists_of_lt h
    let f := LinearMap.toSpanSingleton R (ℕ →₀ R) v
    let P := fun I : Submodule R R => ¬ I.map f ≤ x
    have hp : P ⊤ := fun hh => hx (hh (show v ∈ (⊤ : Submodule R R).map f from ⟨1,trivial,by simp [f]⟩))
    obtain ⟨I,hI,hm⟩ := ((isArtinian_iff R R).mp inferInstance).has_min (setOf P) ⟨⊤,hp⟩
    refine ⟨I.map f, ⟨?_,hI⟩, ?_⟩
    · rintro _ ⟨r,_,rfl⟩
      exact y.smul_mem r hv
    · intro t ht hle
      let J := I ⊓ t.comap f
      have eqt : J.map f = t := by
        apply le_antisymm
        · exact Submodule.map_le_iff_le_comap.mpr inf_le_right
        · intro a ha
          obtain ⟨b,hb,rfl⟩ := hle ha
          exact ⟨b,⟨hb,ha⟩,rfl⟩
      have hj : P J := by simpa [P,eqt] using ht.2
      have e : J = I := (eq_or_lt_of_le (show J ≤ I from inf_le_left)).resolve_right (hm J hj)
      rw [← e, eqt]
  · let m : ℕ →₀ R := Finsupp.single 0 1
    refine ⟨m, Infinite.of_injective (fun r : R => (⟨r • m, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton m))⟩ : R ∙ m)) ?_⟩
    intro a b h
    simpa [m] using congrArg (fun z : R ∙ m => z.val 0) h
  · refine ⟨⊥, ?_⟩
    intro h
    unfold IsCompactElement at h
    let T (n : ℕ) : Submodule R (ℕ →₀ R) :=
      { carrier := {v | ∀ i < n, v i = 0}
        zero_mem' := by simp
        add_mem' := by intro a b ha hb i hi; simp [ha i hi,hb i hi]
        smul_mem' := by intro r a ha i hi; simp [ha i hi] }
    let D := fun n => OrderDual.toDual (T n)
    have hd : DirectedOn (· ≤ ·) (Set.range D) := by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      exact ⟨D (max a b),⟨_,rfl⟩,(fun v hv i hi => hv i (lt_of_lt_of_le hi (le_max_left ..))),(fun v hv i hi => hv i (lt_of_lt_of_le hi (le_max_right ..)))⟩
    have hl : IsLUB (Set.range D) (OrderDual.toDual ⊥) := by
      refine ⟨fun x _ => show (⊥ : Submodule R (ℕ →₀ R)) ≤ x from bot_le, ?_⟩
      intro u hu v hv
      apply (Submodule.mem_bot R).mpr
      ext i
      exact (hu (Set.mem_range_self (i+1)) hv) i (by omega)
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := h _ _ ⟨_,Set.mem_range_self 0⟩ hd hl le_rfl
    have hs : Finsupp.single n (1:R) ∈ T n := by
      intro i hi
      simp [Finsupp.single_apply, ne_of_gt hi]
    have hz := (Submodule.mem_bot R).mp (hn hs)
    simpa using congrArg (fun v : ℕ →₀ R => v n) hz
