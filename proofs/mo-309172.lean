import OMAStatements.S_mo_309172

open OMA.S_mo_309172

private theorem noCross_transpose {V E : Type} (R : Inc V E) (B : Set V) (C : Set E) :
    NoCross (tr R) C B ↔ NoCross R B C :=
  ⟨fun h v hv e he => h e he v hv, fun h e he v hv => h v hv e he⟩

private theorem cut_transpose {V E : Type} (R : Inc V E) (A B : Set V) (C D : Set E) :
    cut (tr R) D C B A = (cut R A B C D).map (fun p => (tr p.2, tr p.1)) := by
  classical
  by_cases h : NoCross R B C
  · have ht := (noCross_transpose R B C).2 h
    simp only [cut, if_pos h, if_pos ht, Option.map_some]
    rfl
  · have ht : ¬ NoCross (tr R) C B := fun h' => h ((noCross_transpose R B C).1 h')
    simp only [cut, if_neg h, if_neg ht, Option.map_none]

private theorem noCross_iff_subset_inside {V E : Type} (R : Inc V E) (A : Set V) (C : Set E) :
    NoCross R Aᶜ C ↔ C ⊆ inside R A := by
  classical
  constructor
  · intro h e he v hv
    exact Classical.byContradiction fun hA => h v hA e he hv
  · intro h v hv e he hve
    exact hv (h he v hve)

theorem OMA.solution : type_of% @OMA.S_mo_309172.main := by
  classical
  refine ⟨?_, ?_, @cut_transpose, @noCross_iff_subset_inside, ?_⟩
  · intro V E R
    rfl
  · intro V E W F R Q
    funext e v
    cases e <;> cases v <;> rfl
  · intro V E R A
    let C := inside R A
    have h : NoCross R Aᶜ C := (noCross_iff_subset_inside R A C).2 (fun _ he => he)
    have hcut : cut R A Aᶜ C Cᶜ = some (part R A C, part R Aᶜ Cᶜ) := by
      simp only [cut, if_pos h]
    refine ⟨hcut, ?_, ?_, ?_⟩
    · apply Set.ext
      intro e
      change (¬ ∀ v, R v e → v ∈ A) ↔ ∃ v ∈ Aᶜ, R v e
      constructor
      · intro he
        by_contra hn
        apply he
        intro v hv
        exact Classical.byContradiction fun hA => hn ⟨v, hA, hv⟩
      · rintro ⟨v, hv, hve⟩ he
        exact hv (he v hve)
    · intro D
      constructor
      · rintro hD e ⟨v, hv, hve⟩
        exact Classical.byContradiction fun he => hD e he v hv hve
      · intro hD e he v hv hve
        exact he (hD ⟨v, hv, hve⟩)
    · rw [cut_transpose, hcut]
      rfl
