import OMAStatements.S_oeis_a225973
import Mathlib

open OMA.S_oeis_a225973

theorem OMA.solution : type_of% @OMA.S_oeis_a225973.main := by
  classical
  intro n
  suffices h : {p | Realized n p} = ↑(enumerate n) by
    exact ⟨h, h ▸ Set.ncard_coe_finset _⟩
  ext p
  change Realized n p ↔ p ∈ enumerate n
  simp [enumerate]
  constructor
  · rintro ⟨hs,k,F,hn,hc,rfl⟩
    let U := F.biUnion id
    have hu : U.card ≤ n := by
      rw [← hs]; exact Finset.card_biUnion_le
    let e : U ↪ Fin n := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb (by simpa using hu))
    let g := fun A : Finset (Fin k) => (A.subtype (· ∈ U)).map e
    have hh (A) (ha : A ∈ F) : (A.subtype (· ∈ U)).map (Function.Embedding.subtype _) = A := by
      ext x
      simp [U, Finset.mem_biUnion]
      aesop
    have inj : Set.InjOn g (↑F) := by
      intro A ha B hb h
      rw [← hh A ha, ← hh B hb, Finset.map_injective e h]
    have card (A) (ha : A ∈ F) : (g A).card = A.card := by simpa [g] using congrArg Finset.card (hh A ha)
    have hp : profile (F.image g) = profile F := by
      unfold profile
      rw [Finset.image_val_of_injOn inj, Multiset.map_map]
      apply Multiset.map_congr rfl
      exact card
    refine ⟨F.image g, ⟨?_, ?_, hp ▸ hs⟩, hp⟩
    · intro hem
      obtain ⟨A, ha, he⟩ := Finset.mem_image.mp hem
      have hz := card A ha
      rw [he, Finset.card_empty, eq_comm, Finset.card_eq_zero] at hz
      exact hn (hz ▸ ha)
    · rintro _ ha _ hb
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
      apply Finset.mem_image.mpr
      refine ⟨A ∪ B, hc A hA B hB, ?_⟩
      dsimp [g]
      rw [← Finset.map_union]
      congr 1
      ext x
      simp
  · rintro ⟨F, ⟨hn,hc,hs⟩, rfl⟩
    exact ⟨hs, n, F, hn, hc, rfl⟩

