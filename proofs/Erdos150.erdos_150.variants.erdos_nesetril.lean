import FormalConjectures.ErdosProblems.«150»

/-! Following @malikfassi and @jacklarmer, use the five-cycle as a counterexample.
Count its diagonal pairs via the injective map from their starting vertices to minimal cuts. -/
open SimpleGraph Erdos150 Set

theorem OMA.solution : type_of% @Erdos150.erdos_150.variants.erdos_nesetril := by
  intro h
  let G := cycleGraph 5
  let pair (i : Fin 5) : Finset (Fin 5) := {i, i + 2}
  have cert : ∀ i, ¬ (G.induce (pair i : Set _)ᶜ).Preconnected ∧
      ∀ S : Finset (Fin 5), S ⊂ pair i → (G.induce (S : Set _)ᶜ).Preconnected := by
    decide +kernel
  have inj : Function.Injective pair := by unfold Function.Injective; decide
  have hit (i) : IsMinimalCut G (pair i) := by
    refine ⟨(cert i).1, fun S hS => ?_⟩
    lift S to Finset (Fin 5) using S.toFinite
    exact (cert i).2 S (Finset.coe_ssubset.mp hS)
  have lower : 5 ≤ maxMinimalCuts 5 := by
    unfold maxMinimalCuts
    refine le_csSup_of_le ⟨(univ : Set (Set (Fin 5))).ncard, ?_⟩ ⟨G, rfl⟩ ?_
    · rintro k ⟨F, rfl⟩
      exact ncard_le_ncard (subset_univ _)
    · simpa using ncard_le_ncard_of_injOn (s := univ)
        (fun i => (pair i : Set _)) (fun i _ => hit i) (Finset.coe_injective.comp inj).injOn
  have : maxMinimalCuts 5 = 3 := by simpa using h 1
  omega
