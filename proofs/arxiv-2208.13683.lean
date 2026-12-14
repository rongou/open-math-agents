import OMAStatements.S_arxiv_2208_13683
open Finset

-- Credit: @Oceanswave
/-! Direct proof of `arxiv-2208.13683`: fiberwise counting by subset cardinalities and the binomial theorem evaluate the H-triangle. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13683.main := by
  intro m n R _ q t
  have hfib : ∀ {α : Type} [DecidableEq α] (S : Finset α) (f : ℕ → R),
      ∑ T ∈ S.powerset, f T.card = ∑ a ∈ range (S.card + 1), (S.card.choose a : R) * f a := fun S f => by
    rw [← sum_fiberwise_of_maps_to' (g := card) (t := range (S.card + 1))
      (fun T hT => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hT)))) f]
    exact sum_congr rfl fun a _ => by
      rw [sum_const, nsmul_eq_mul, ← powersetCard_eq_filter, card_powersetCard]
  have hL : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
      ∑ L ∈ (OMA.S_arxiv_2208_13683.unused A B).powerset, (q * t) ^ L.card = (q * t + 1) ^ ((m - A.card) + (n - B.card)) := fun A B => by
    have hcard : (OMA.S_arxiv_2208_13683.unused A B).card = (m - A.card) + (n - B.card) := by
      rw [OMA.S_arxiv_2208_13683.unused, card_disjSum, card_sdiff_of_subset (subset_univ A),
        card_sdiff_of_subset (subset_univ B), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [hfib _ (fun k => (q * t) ^ k), hcard, add_pow]
    exact sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]
  have hinner : ∀ A : Finset (Fin m),
      (∑ B ∈ (univ : Finset (Fin n)).powerset,
        if A.card = B.card then q ^ A.card * (q * t + 1) ^ ((m - A.card) + (n - B.card)) else 0) =
      if A.card < n + 1 then (n.choose A.card : R) * (q ^ A.card * (q * t + 1) ^ ((m - A.card) + (n - A.card))) else 0 := fun A => by
    rw [hfib (univ : Finset (Fin n)) (fun b => if A.card = b then q ^ A.card * (q * t + 1) ^ ((m - A.card) + (n - b)) else 0)]
    simp only [card_univ, Fintype.card_fin, mul_ite, mul_zero, sum_ite_eq, mem_range]
  unfold OMA.S_arxiv_2208_13683.hTriangle
  simp_rw [hL, hinner]
  rw [hfib (univ : Finset (Fin m)) (fun a => if a < n + 1 then (n.choose a : R) * (q ^ a * (q * t + 1) ^ ((m - a) + (n - a))) else 0)]
  simp only [card_univ, Fintype.card_fin, mul_ite, mul_zero, ← sum_filter]
  have hfilt : (range (m + 1)).filter (fun a => a < n + 1) = range (min m n + 1) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [hfilt]
  refine sum_congr rfl fun a ha => ?_
  have hlt : a < min m n + 1 := mem_range.mp ha
  rw [show m - a + (n - a) = m + n - 2 * a by omega]
  simp only [mul_assoc]
