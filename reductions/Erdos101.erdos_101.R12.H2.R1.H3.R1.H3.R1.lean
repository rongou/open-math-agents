import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1

namespace OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H3_R1

open scoped Classical

/-- The pair graph of a linear system of four-element blocks contains one
edge-disjoint clique per block. Minimum degree gives quadratically many
blocks. Clique removal then gives positive density of four-cliques, while
those using three vertices of one block contribute only cubically many. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ,
    ∀ (α β : Type) [DecidableEq α] (L : Finset α) (V : Finset β) (B : β → Finset α),
    M ≤ L.card → V.Nonempty →
    (∀ z ∈ V, B z ⊆ L ∧ (B z).card = 4) →
    (∀ z ∈ V, ∀ w ∈ V, 2 ≤ (B z ∩ B w).card → z = w) →
    (∀ z ∈ V, ∀ l ∈ B z, δ * (L.card : ℝ) ≤ (V.filter (fun w => l ∈ B w)).card) →
    ∃ C : Finset (Finset α), ε * (L.card : ℝ) ^ 4 ≤ C.card ∧
      ∀ T ∈ C, T ⊆ L ∧ T.card = 4 ∧
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ z ∈ V, a ∈ B z ∧ b ∈ B z) ∧
        ∀ z ∈ V, (T ∩ B z).card ≤ 2

/-- Bound complete quadrilaterals whose six distinct vertices are selected
transversal fourfold crossings. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (L V : Finset (ℝ × ℝ)) (A : Fin 4 → Finset (ℝ × ℝ)),
    N ≤ L.card → V.Nonempty → Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) →
    (∀ z : ℝ × ℝ, (L.filter (fun l => z.2 = l.1 * z.1 + l.2)).card ≤ 4) →
    (∀ i, A i ⊆ L) →
    (∀ i j, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a.1 < b.1) →
    (∀ z ∈ V, ∀ i, ∃ l ∈ A i, z.2 = l.1 * z.1 + l.2) →
    ∀ C : Finset (Finset (ℝ × ℝ)),
    (∀ T ∈ C, T ⊆ L ∧ T.card = 4 ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ z ∈ V,
        z.2 = a.1 * z.1 + a.2 ∧ z.2 = b.1 * z.1 + b.2) ∧
      ∀ z ∈ V, (T.filter (fun l => z.2 = l.1 * z.1 + l.2)).card ≤ 2) →
    (C.card : ℝ) < ε * (L.card : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1.H3 := by
  intro count sparse δ hδ
  classical
  obtain ⟨ε, hε, M, hM⟩ := count δ hδ
  obtain ⟨N, hN⟩ := sparse ε hε
  refine ⟨max M N, ?_⟩
  intro L V A hn hv hs cap sub sep meet
  by_contra! heavy
  let B (z : ℝ × ℝ) := L.filter (fun l => z.2 = l.1 * z.1 + l.2)
  have cover (z) (hz : z ∈ V) :
      ∃ f : Fin 4 → ℝ × ℝ, (∀ i, f i ∈ A i) ∧ Finset.univ.image f = B z := by
    choose f hf hi using meet z hz
    have hmono : StrictMono (fun i => (f i).1) := fun i j h => sep i j h _ (hf i) _ (hf j)
    have inj : Function.Injective f := fun i j e => hmono.injective (congrArg Prod.fst e)
    refine ⟨f, hf, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro l hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_filter.mpr ⟨sub i (hf i), hi i⟩
    · simpa [Finset.card_image_of_injective _ inj, B] using cap z
  obtain ⟨C, hc, props⟩ := hM _ _ L V B ((le_max_left ..).trans hn) hv (by
    intro z hz
    obtain ⟨f, hf, he⟩ := cover z hz
    have mono : StrictMono (fun i => (f i).1) := fun i j h => sep i j h _ (hf i) _ (hf j)
    have inj : Function.Injective f := fun i j e => mono.injective (congrArg Prod.fst e)
    exact ⟨Finset.filter_subset .., by rw [← he, Finset.card_image_of_injective _ inj]; decide⟩)
    (fun z _ w _ => OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1.unique_crossing L hs z w) (by
      intro z hz l hl
      obtain ⟨f, hf, he⟩ := cover z hz
      rw [← he] at hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      simpa [B, sub i (hf i)] using heavy i (f i) (hf i))
  apply (not_lt_of_ge hc)
  apply hN L V A ((le_max_right ..).trans hn) hv hs cap sub sep meet C
  intro T hT
  obtain ⟨ht, hfour, pairs, two⟩ := props T hT
  refine ⟨ht, hfour, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨z, hz, ainc, binc⟩ := pairs a ha b hb hab
    exact ⟨z, hz, (Finset.mem_filter.mp ainc).2, (Finset.mem_filter.mp binc).2⟩
  · intro z hz
    exact (Finset.card_le_card (show T.filter _ ⊆ T ∩ B z from by
      intro l hl
      obtain ⟨hl, hi⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_inter.mpr ⟨hl, Finset.mem_filter.mpr ⟨ht hl, hi⟩⟩)).trans (two z hz)

end OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H3_R1
