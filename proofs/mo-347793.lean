import OMAStatements.S_mo_347793
import Mathlib
open Finset

lemma pm_eq_pair {r : ℕ} (hr : 1 ≤ r) {H S : Finset (Finset (Fin (2 * r)))}
    (hu : ∀ e ∈ H, e.card = r) (hS : OMA.S_mo_347793.IsPM H S)
    {e : Finset (Fin (2 * r))} (he : e ∈ S) : S = {e, eᶜ} := by
  obtain ⟨hSH, hd, hsup⟩ := hS
  have hc : eᶜ.card = r := by
    rw [card_compl, Fintype.card_fin, hu e (hSH he)]; omega
  have key : ∀ g ∈ S, g ≠ e → g = eᶜ := by
    intro g hg hne
    have hdis : Disjoint g e := hd hg he hne
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_compl.2 (disjoint_left.1 hdis hy)
    · rw [hc, hu g (hSH hg)]
  obtain ⟨y, hy⟩ : eᶜ.Nonempty := card_pos.1 (by omega)
  have h1 : y ∈ S.sup id := by
    rw [hsup]; exact mem_univ y
  obtain ⟨f, hf, hyf⟩ := mem_sup.1 h1
  have hfe : f ≠ e := by
    intro h
    rw [h] at hyf
    exact mem_compl.1 hy hyf
  have hmem : eᶜ ∈ S := by
    rw [← key f hf hfe]; exact hf
  ext g
  rw [mem_insert, mem_singleton]
  constructor
  · intro hg
    by_cases h : g = e
    · exact Or.inl h
    · exact Or.inr (key g hg h)
  · rintro (h | h)
    · rw [h]; exact he
    · rw [h]; exact hmem

theorem OMA.solution : type_of% @OMA.S_mo_347793.main := by
  intro r hr
  classical
  let x : Fin (2 * r) := ⟨0, by omega⟩
  let P : Finset (Finset (Fin (2 * r))) := univ.powersetCard r
  let A : Finset (Finset (Fin (2 * r))) := P.filter (fun e => x ∈ e)
  have hPm : ∀ e, e ∈ P ↔ e.card = r := fun e => mem_powersetCard_univ
  have hAm : ∀ e, e ∈ A ↔ e.card = r ∧ x ∈ e := fun e =>
    mem_filter.trans (and_congr_left' (hPm e))
  have hu : ∀ e ∈ P, e.card = r := fun e he => (hPm e).1 he
  have hc : ∀ e : Finset (Fin (2 * r)), e.card = r → eᶜ.card = r := by
    intro e h
    rw [card_compl, Fintype.card_fin, h]; omega
  have hAc : A.card = Nat.choose (2 * r) r / 2 := by
    have h1 : A.card = (P \ A).card := by
      refine card_nbij' (fun e => eᶜ) (fun e => eᶜ) ?_ ?_ ?_ ?_
      · intro e he
        have h := (hAm e).1 he
        exact mem_sdiff.2 ⟨(hPm _).2 (hc e h.1),
          fun h' => mem_compl.1 ((hAm _).1 h').2 h.2⟩
      · intro e he
        have he' : e ∈ P \ A := he
        have h := mem_sdiff.1 he'
        have h1 := hu e h.1
        exact (hAm _).2 ⟨hc e h1,
          mem_compl.2 fun hx => h.2 ((hAm e).2 ⟨h1, hx⟩)⟩
      · intro e _
        exact compl_compl e
      · intro e _
        exact compl_compl e
    have h2 := card_sdiff_add_card_eq_card (show A ⊆ P from filter_subset _ _)
    have h3 : P.card = Nat.choose (2 * r) r :=
      (card_powersetCard _ _).trans (by rw [card_univ, Fintype.card_fin])
    omega
  rw [← hAc]
  constructor
  · refine ⟨P, ⟨hu, ?_⟩, ?_⟩
    · intro S T hS hT hne
      rw [disjoint_left]
      intro e heS heT
      exact hne ((pm_eq_pair hr hu hS heS).trans (pm_eq_pair hr hu hT heT).symm)
    · unfold OMA.S_mo_347793.pmCount
      symm
      refine card_bij (fun e _ => {e, eᶜ}) ?_ ?_ ?_
      · intro e he
        have h := (hAm e).1 he
        change ({e, eᶜ} : Finset (Finset (Fin (2 * r)))) ∈ _
        have hsub : ({e, eᶜ} : Finset (Finset (Fin (2 * r)))) ⊆ P := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨(hPm _).2 h.1, (hPm _).2 (hc e h.1)⟩
        rw [mem_filter, mem_powerset]
        refine ⟨hsub, hsub, ?_, ?_⟩
        · simp only [coe_insert, coe_singleton]
          exact Set.pairwise_pair.2 fun _ =>
            ⟨(disjoint_compl_right : Disjoint e eᶜ), (disjoint_compl_left : Disjoint eᶜ e)⟩
        · rw [sup_insert, sup_singleton]
          exact sup_compl_eq_top
      · intro a ha b hb hab
        change ({a, aᶜ} : Finset (Finset (Fin (2 * r)))) = {b, bᶜ} at hab
        have h1 : a ∈ ({b, bᶜ} : Finset (Finset (Fin (2 * r)))) := by
          rw [← hab]; exact mem_insert_self _ _
        rcases mem_insert.1 h1 with h | h
        · exact h
        · rw [mem_singleton] at h
          have h2 := ((hAm a).1 ha).2
          rw [h] at h2
          exact absurd ((hAm b).1 hb).2 (mem_compl.1 h2)
      · intro S hS
        rw [mem_filter] at hS
        have hpm := hS.2
        obtain ⟨e, he, hxe⟩ := mem_sup.1
          (show x ∈ S.sup id by rw [hpm.2.2]; exact mem_univ x)
        exact ⟨e, (hAm e).2 ⟨hu e (hpm.1 he), hxe⟩, (pm_eq_pair hr hu hpm he).symm⟩
  · rintro m ⟨H, ⟨hH, _⟩, rfl⟩
    unfold OMA.S_mo_347793.pmCount
    refine le_trans (card_le_card (t := A.image fun e => {e, eᶜ}) ?_) card_image_le
    intro S hS
    rw [mem_filter] at hS
    have hpm := hS.2
    obtain ⟨e, he, hxe⟩ := mem_sup.1
      (show x ∈ S.sup id by rw [hpm.2.2]; exact mem_univ x)
    exact mem_image.2
      ⟨e, (hAm e).2 ⟨hH e (hpm.1 he), hxe⟩, (pm_eq_pair hr hH hpm he).symm⟩

