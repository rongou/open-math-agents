import OMAStatements.S_mo_413182
open OMA.S_mo_413182
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_413182.main := by
  classical
  intro C _ _ _ X n
  let P := ∏ᶜ fun _ : Fin n => X
  refine ⟨?_, ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    simp [perm]
  · intro σ τ
    apply Pi.hom_ext
    intro i
    simp [perm, Category.assoc]
  · let a := Sigma.desc (fun σ : Equiv.Perm (Fin n) => perm X n σ)
    let b := Sigma.desc (fun _ : Equiv.Perm (Fin n) => 𝟙 P)
    refine ⟨coequalizer a b, coequalizer.π a b, ?_, ?_⟩
    · intro σ
      have h := congrArg (fun k => Sigma.ι (fun _ : Equiv.Perm (Fin n) => P) σ ≫ k)
        (coequalizer.condition a b)
      simpa [a, b, P, ← Category.assoc] using h
    · intro Y f hf
      have h : a ≫ f = b ≫ f := by
        apply Sigma.hom_ext
        intro σ
        simpa [a, b, P, ← Category.assoc] using hf σ
      refine ⟨coequalizer.desc f h, by simp, ?_⟩
      intro g hg
      apply coequalizer.hom_ext
      simpa using hg
