import OMAReductions.R_Erdos643_erdos_643_parts_ii_R3
import Mathlib
open Finset

-- Step H1 of reduction Erdos643.erdos_643.parts.ii.R3: the star lower bound.
-- Credit: @Salofe

namespace OMA.Helpers

/-- The star at vertex `v`: all `t`-sets of `Fin n` through `v`, built from `(t-1)`-subsets of
the other vertices. -/
def erdos643Star (n t : ℕ) (v : Fin n) : Finset (Finset (Fin n)) :=
  ((univ.erase v).powersetCard (t - 1)).image (insert v)

lemma erdos643Star_mem {n t : ℕ} {v : Fin n} {A : Finset (Fin n)}
    (hA : A ∈ erdos643Star n t v) : v ∈ A := by
  unfold erdos643Star at hA
  obtain ⟨s, _, rfl⟩ := mem_image.1 hA
  exact mem_insert_self v s

lemma erdos643Star_card_mem {n t : ℕ} (ht : 1 ≤ t) {v : Fin n} {A : Finset (Fin n)}
    (hA : A ∈ erdos643Star n t v) : A.card = t := by
  unfold erdos643Star at hA
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hA
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hs
  have hv : v ∉ s := fun h => by simpa using hsub h
  rw [card_insert_of_notMem hv]
  omega

lemma erdos643Star_card (n t : ℕ) (v : Fin n) :
    (erdos643Star n t v).card = (n - 1).choose (t - 1) := by
  unfold erdos643Star
  rw [card_image_of_injOn, card_powersetCard, card_erase_of_mem
    (mem_univ v), card_univ, Fintype.card_fin]
  intro s hs s' hs' heq
  have hv : v ∉ s := fun h => by
    simpa using (mem_powersetCard.1 (mem_coe.1 hs)).1 h
  have hv' : v ∉ s' := fun h => by
    simpa using (mem_powersetCard.1 (mem_coe.1 hs')).1 h
  have := congrArg (fun A => erase A v) heq
  simpa [erase_insert hv, erase_insert hv'] using this

lemma erdos643Star_noRepeat (n t : ℕ) (v : Fin n) :
    ¬ (erdos643Star n t v).HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, _, D, _, hAB, _⟩
  exact disjoint_left.1 hAB (erdos643Star_mem hA) (erdos643Star_mem hB)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R3.H1 := by
  intro t n ht htn
  have hn : 0 < n := by omega
  let v : Fin n := ⟨0, hn⟩
  rw [← erdos643Star_card n t v]
  unfold Hypergraph.extremalNumber
  apply le_sup (f := card)
  simp only [mem_filter, mem_powerset]
  refine ⟨?_, erdos643Star_noRepeat n t v⟩
  intro A hA
  exact mem_powersetCard.2 ⟨subset_univ _, erdos643Star_card_mem ht hA⟩
-- Re-run after the statement or reduction merged upstream.
