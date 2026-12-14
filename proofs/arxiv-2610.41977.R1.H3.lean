import OMAReductions.R_arxiv_2610_41977_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2610_41977_R1.H3 := by
  classical
  intro n G
  have hex : ∃ m, ∃ K : SimpleGraph (Fin m), Nonempty (G →g K) ∧ Nonempty (K →g G) :=
    ⟨n, G, ⟨SimpleGraph.Hom.id⟩, ⟨SimpleGraph.Hom.id⟩⟩
  obtain ⟨K, ⟨φ⟩, ⟨ψ⟩⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, K, ⟨φ⟩, ⟨ψ⟩, ?_⟩
  intro f
  by_contra hf
  have hle : (Finset.univ.image f).card ≤ Nat.find hex := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin (Nat.find hex))).card :=
          Finset.card_image_le
      _ = Nat.find hex := Finset.card_fin _
  have hne : (Finset.univ.image f).card ≠ Nat.find hex := by
    intro h
    apply hf
    have hinj := Finset.card_image_iff.mp (h.trans (Finset.card_fin _).symm)
    intro x y hxy
    exact hinj (by simp) (by simp) hxy
  have hlt : (Finset.univ.image f).card < Nat.find hex := lt_of_le_of_ne hle hne
  apply Nat.find_min hex hlt
  let S : Finset (Fin (Nat.find hex)) := Finset.univ.image f
  let g : Fin S.card → Fin (Nat.find hex) := fun i => ((S.equivFin.symm i : S) : Fin (Nat.find hex))
  let hom : K →g K.comap g :=
    { toFun := fun x => S.equivFin ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
      map_rel' := fun {a b} h => by
        show K.Adj (g _) (g _)
        simp only [g, Equiv.symm_apply_apply]
        exact f.map_rel h }
  exact ⟨K.comap g, ⟨hom.comp φ⟩, ⟨ψ.comp (SimpleGraph.Hom.comap g K)⟩⟩
