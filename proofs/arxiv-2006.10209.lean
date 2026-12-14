import OMAStatements.S_arxiv_2006_10209

open Finset
open scoped BigOperators

private theorem signs {α R : Type} [DecidableEq α] [CommRing R]
    (s : Finset α) (hs : s.Nonempty) :
    (∑ t ∈ s.powerset, (-1 : R) ^ (s.card - t.card)) = 0 := by
  obtain ⟨a, ha⟩ := hs
  have hna : a ∉ s.erase a := notMem_erase a s
  rw [← insert_erase ha, sum_powerset_insert hna, ← sum_add_distrib]
  apply sum_eq_zero
  intro t ht
  have hsub := mem_powerset.mp ht
  have htna : a ∉ t := fun h => hna (hsub h)
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hna, card_insert_of_notMem htna]
  have h1 : (s.erase a).card + 1 - t.card = (s.erase a).card - t.card + 1 := by omega
  have h2 : (s.erase a).card + 1 - (t.card + 1) = (s.erase a).card - t.card := by omega
  rw [h1, h2, pow_succ]
  ring

private theorem weighted {α R : Type} [DecidableEq α] [CommRing R]
    (s : Finset α) (hs : 2 ≤ s.card) (x g h : R) :
    (∑ t ∈ s.powerset, (-1 : R) ^ (s.card - t.card) * x *
      (g - (t.card : R) * h)) = 0 := by
  have hsne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hsne
  have hna : a ∉ s.erase a := notMem_erase a s
  have hcard := card_erase_of_mem ha
  have hne : (s.erase a).Nonempty := card_pos.mp (by omega)
  rw [← insert_erase ha, sum_powerset_insert hna, ← sum_add_distrib]
  calc
    _ = ∑ t ∈ (s.erase a).powerset, (-1 : R) ^ ((s.erase a).card - t.card) * (-x * h) := by
      apply sum_congr rfl
      intro t ht
      have hsub := mem_powerset.mp ht
      have htna : a ∉ t := fun h => hna (hsub h)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hna, card_insert_of_notMem htna]
      have h1 : (s.erase a).card + 1 - t.card = (s.erase a).card - t.card + 1 := by omega
      have h2 : (s.erase a).card + 1 - (t.card + 1) = (s.erase a).card - t.card := by omega
      rw [h1, h2, pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    _ = 0 := by rw [← sum_mul, signs _ hne, zero_mul]

private theorem filtered {α R : Type} [DecidableEq α] [CommRing R]
    (s : Finset α) (hs : 2 ≤ s.card) (x g h : R) :
    (∑ t ∈ s.powerset.filter (fun t => t.Nonempty),
      (-1 : R) ^ (s.card - t.card) * x * (g - (t.card : R) * h)) =
      -((-1 : R) ^ s.card * x * g) := by
  have he : (∅ : Finset α) ∈ s.powerset := by simp
  have hfilter : s.powerset.filter (fun t => t.Nonempty) = s.powerset.erase ∅ := by
    ext t
    simp [and_comm, Finset.nonempty_iff_ne_empty]
  rw [hfilter]
  have hh := sum_erase_add (f := fun t : Finset α =>
    (-1 : R) ^ (s.card - t.card) * x * (g - (t.card : R) * h)) _ he
  rw [weighted s hs x g h] at hh
  simp only [card_empty, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10209.main := by
  classical
  intro R _ c i x g h
  let A := (univ : Finset (Finset (Fin c))).filter (fun I => I.Nonempty)
  let B := (univ : Finset (Finset (Fin c))).filter (fun J => 2 ≤ J.card)
  let F := fun (I J : Finset (Fin c)) =>
    (-1 : R) ^ (J.card - I.card) * x J *
      ∑ k ∈ range (i + 1), (g k - (I.card : R) * h k)
  change -(∑ J ∈ B, (-1 : R) ^ J.card * x J * ∑ k ∈ range (i + 1), g k) =
    ∑ I ∈ A, ∑ J ∈ univ.filter (fun J => I ⊆ J ∧ 2 ≤ J.card), F I J
  symm
  calc
    _ = ∑ I ∈ A, ∑ J ∈ B, if I ⊆ J then F I J else 0 := by
      apply sum_congr rfl
      intro I hI
      rw [← sum_filter]
      congr 1
      ext J
      simp [B, and_comm]
    _ = ∑ J ∈ B, ∑ I ∈ A, if I ⊆ J then F I J else 0 := sum_comm
    _ = ∑ J ∈ B, ∑ I ∈ J.powerset.filter (fun I => I.Nonempty), F I J := by
      apply sum_congr rfl
      intro J hJ
      rw [← sum_filter]
      congr 1
      ext I
      simp [A, and_comm]
    _ = ∑ J ∈ B, -((-1 : R) ^ J.card * x J * ∑ k ∈ range (i + 1), g k) := by
      apply sum_congr rfl
      intro J hJ
      simp only [F, sum_sub_distrib, ← mul_sum]
      exact filtered J (mem_filter.mp hJ).2 (x J) _ _
    _ = _ := sum_neg_distrib _
