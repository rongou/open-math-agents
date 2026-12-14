import OMAStatements.S_arxiv_1912_11002

open OMA.S_arxiv_1912_11002

theorem rename_inj {d r : ℕ} (p : Equiv.Perm (Fin d)) :
    Function.Injective (rename (r := r) p) := by
  intro a b h
  have hexp := congrArg (fun t : Atom d r => t.1.val) h
  refine Prod.ext ?_ (p.injective (congrArg Prod.snd h))
  apply Subtype.ext
  funext j
  simpa [rename] using congrFun hexp (p j)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_11002.main) := by
  intro h
  have witness : tetrahedronBasis 3 false false false := by
    let B := Pi.basisFun ℝ (Atom 3 3)
    refine ⟨Atom 3 3, B, ⟨B.linearIndependent, ?_⟩, ?_⟩
    · intro v
      simp [B.span_eq, tetSpace]
    · intro p e _ i
      refine ⟨rename p i, signBit false p e i, ?_⟩
      intro u
      by_cases hu : u = i
      · subst u
        simp [B, Pi.basisFun_apply]
      · have hne : rename p u ≠ rename p i := fun eq => hu (rename_inj p eq)
        simp [B, Pi.basisFun_apply, Pi.single_apply, hu, hne, Ne.symm hu, Ne.symm hne]
  simpa [tetrahedronDegrees] using h.2 3 false false false witness

