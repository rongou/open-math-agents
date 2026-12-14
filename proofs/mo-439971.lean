import OMAStatements.S_mo_439971
import Mathlib.Logic.Equiv.List

open OMA.S_mo_439971

private lemma biInter_finset_mem {α β : Type*} (F : Filter α) (A : Finset β) (f : β → Set α)
    (hf : ∀ b ∈ A, f b ∈ F) : (⋂ b ∈ A, f b) ∈ F := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using Filter.univ_mem
  | insert a s ha ih =>
    have h1 : f a ∈ F := hf a (Finset.mem_insert_self a s)
    have h2 : (⋂ b ∈ s, f b) ∈ F := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simpa [Set.biInter_insert] using Filter.inter_mem h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_439971.main := by
  intro F
  constructor
  · refine ⟨Finset ℕ, inferInstance, fun s => {p : Mathias F | p.stem = s},
      fun p => ⟨p.stem, rfl⟩, fun s A hA => ?_⟩
    by_cases hne : A.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      refine ⟨⟨s, ⋂ p ∈ A, p.reservoir,
        biInter_finset_mem F A (fun p => p.reservoir) (fun p _ => p.mem_filter),
        fun a ha b hb => ?_⟩, fun p hp => ?_⟩
      · have hbp₀ : b ∈ p₀.reservoir := Set.mem_iInter₂.mp hb p₀ hp₀
        have hs : p₀.stem = s := hA p₀ hp₀
        exact p₀.above a (hs.symm ▸ ha) b hbp₀
      · have hps : p.stem = s := hA p hp
        refine ⟨hps.le, fun b hb => Set.mem_iInter₂.mp hb p hp, fun a ha hna => (hna (hps.symm ▸ ha)).elim⟩
    · refine ⟨⟨∅, Set.univ, Filter.univ_mem, fun _ h => (Finset.notMem_empty _ h).elim⟩,
        fun p hp => (hne ⟨p, hp⟩).elim⟩
  · intro S hS
    have hinj : Function.Injective (fun p : S => p.1.stem) := by
      intro p q heq
      dsimp only at heq
      apply Subtype.ext
      by_contra hne
      apply hS p.1 p.2 q.1 q.2 hne
      refine ⟨⟨p.1.stem, p.1.reservoir ∩ q.1.reservoir,
        Filter.inter_mem p.1.mem_filter q.1.mem_filter,
        fun a ha b hb => p.1.above a ha b hb.1⟩, ?_, ?_⟩
      · exact ⟨Finset.Subset.rfl, Set.inter_subset_left, fun _ ha hna => (hna ha).elim⟩
      · refine ⟨heq.symm.le, Set.inter_subset_right, fun a ha hna => ?_⟩
        dsimp only at ha
        rw [heq] at ha
        exact (hna ha).elim
    have : Countable S := hinj.countable
    exact Set.countable_coe_iff.mp this
