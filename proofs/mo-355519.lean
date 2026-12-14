import OMAStatements.S_mo_355519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    simp only [OMA.S_mo_355519.Face, Finset.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · rintro i ⟨p, hp, rfl⟩
        exact (hx p hp).1
      · rintro j ⟨p, hp, rfl⟩
        exact (hx p hp).2
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, fun p hp => ⟨h1 _ ⟨p, hp, rfl⟩, h2 _ ⟨p, hp, rfl⟩⟩⟩
  · intro s t
    simp only [OMA.S_mo_355519.Face, Finset.mem_disjSum]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (Sum.inl i) (Or.inl ⟨i, hi, rfl⟩),
        fun j hj => hx (Sum.inr j) (Or.inr ⟨j, hj, rfl⟩)⟩
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, ?_⟩
      rintro (i | j) h
      · rcases h with ⟨a, ha, hai⟩ | ⟨b, hb, hb'⟩
        · cases hai
          exact h1 _ ha
        · cases hb'
      · rcases h with ⟨a, ha, hai⟩ | ⟨b, hb, hb'⟩
        · cases hai
        · cases hb'
          exact h2 _ hb
  · intro s
    exact Finset.subset_product
  · intro s t hs ht
    exact ⟨Finset.product_image_fst ht, Finset.product_image_snd hs⟩
