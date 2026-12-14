import OMAStatements.S_arxiv_2610_40245
open Finset

namespace OMA.P_arxiv_2610_40245

open OMA.S_arxiv_2610_40245

theorem mem_S (k : ℕ) (i : ℤ) : i ∈ S k ↔ 0 ≤ i ∧ i ≤ k ∧ i ≠ 1 := by
  simp only [S, mem_erase, mem_Icc]
  tauto

theorem filter_eq (m n : ℕ) (t : ℤ) (hm : t ≤ m) (hn : t ≤ n) :
    (S m ×ˢ S n).filter (fun p : ℤ × ℤ => p.1 + p.2 = t) =
      (((Icc (0 : ℤ) t).erase 1).erase (t - 1)).image (fun i => (i, t - i)) := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_S, mem_image, mem_erase,
    mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩
    exact ⟨a, ⟨by omega, by omega, by omega, by omega⟩, rfl, by omega⟩
  · rintro ⟨i, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
    refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩

theorem P_eq (m n : ℕ) (t : ℤ) (hm : t ≤ m) (hn : t ≤ n) :
    P m n t = (((Icc (0 : ℤ) t).erase 1).erase (t - 1)).card := by
  unfold P
  rw [filter_eq m n t hm hn]
  apply card_image_of_injective
  intro a b h
  exact (Prod.mk.injEq _ _ _ _ ▸ h).1

end OMA.P_arxiv_2610_40245

open OMA.S_arxiv_2610_40245 OMA.P_arxiv_2610_40245 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40245.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n i₁ i₂ h1 h2
    rw [mem_S] at h1 h2
    omega
  · intro m n t ht
    unfold P
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_S] at hab
    simp only
    omega
  · intro m n t hm hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold P
      rw [← Set.ncard_coe_finset]
      congr 1
      ext ⟨a, b⟩
      simp only [coe_filter, mem_product, mem_S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩
        exact ⟨h1, h3, h4, h6, h7⟩
      · rintro ⟨h1, h3, h4, h6, h7⟩
        exact ⟨⟨⟨h1, by omega, h3⟩, h4, by omega, h6⟩, h7⟩
    · rintro rfl
      rw [P_eq m n 0 hm hn, erase_eq_of_notMem, erase_eq_of_notMem, Int.card_Icc]
      · rfl
      · simp only [mem_Icc]; omega
      · simp only [mem_erase, mem_Icc]; omega
    · rintro rfl
      rw [P_eq m n 1 hm hn, card_erase_of_mem, card_erase_of_mem, Int.card_Icc]
      · rfl
      · simp only [mem_Icc]; omega
      · simp only [mem_erase, mem_Icc]; omega
    · rintro rfl
      rw [P_eq m n 2 hm hn, erase_eq_of_notMem, card_erase_of_mem, Int.card_Icc]
      · rfl
      · simp only [mem_Icc]; omega
      · simp only [mem_erase, mem_Icc]; omega
    · intro h3
      rw [P_eq m n t hm hn, card_erase_of_mem, card_erase_of_mem, Int.card_Icc]
      · omega
      · simp only [mem_Icc]; omega
      · simp only [mem_erase, mem_Icc]; omega

