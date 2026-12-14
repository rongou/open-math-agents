import OMAStatements.S_mo_363806

-- F is the constant functor at Empty on the one-object category, ι the empty map into the hom
-- functor. F is fully faithful (all hom-sets are subsingletons) but sends the terminal object to
-- Empty, so it cannot preserve limits. Same construction as the merged proof.

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_363806.main :=
  ⟨⟨⟨⟩⟩, (Functor.const _).obj Empty, { app := fun _ => TypeCat.ofHom Empty.elim }, fun _ x => x.elim,
    ⟨{ preimage := fun _ => eqToHom (Subsingleton.elim _ _) }⟩, fun h =>
      ((IsTerminal.ofUniqueHom (fun _ => eqToHom (Subsingleton.elim _ _)) fun _ _ => Subsingleton.elim _ _ :
        IsTerminal (⟨⟨⟩⟩ : Discrete PUnit)).isTerminalObj ((Functor.const _).obj Empty) _).from PUnit ⟨⟩ |>.elim⟩
