import OMAStatements.S_arxiv_1804_07146
import Mathlib

open OMA.S_arxiv_1804_07146

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  set f : Fin k ⊕ Fin k → G := Sum.elim g (fun j => (g j)⁻¹) with hf
  have hsub : wordProducts g ℓ ⊆ Finset.univ.image
      (fun s : Sym (Fin k ⊕ Fin k) ℓ => ((s : Multiset (Fin k ⊕ Fin k)).map f).prod) := by
    intro x hx
    unfold wordProducts at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨w, rfl⟩ := hx
    refine ⟨⟨Finset.univ.val.map w, by simp⟩, ?_⟩
    simp [hf, Finset.prod_eq_multiset_prod]
    rfl
  calc (wordProducts g ℓ).card ≤ _ := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (2 * k + ℓ - 1).choose ℓ := by
      rw [Finset.card_univ, Sym.card_sym_eq_choose]
      simp [two_mul]
