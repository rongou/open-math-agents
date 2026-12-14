import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1
import Mathlib

/-! A weight-twelve word in the binary incidence code meets every line in at most two points. -/

open Finset

private lemma sum_binary_eq_card {P : Type*} (T : Finset P) (w : P → ZMod 2) :
    (∑ p ∈ T, w p) = ((T.filter fun p => w p ≠ 0).card : ZMod 2) := by
  have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  calc
    _ = ∑ p ∈ T, if w p ≠ 0 then (1 : ZMod 2) else 0 := by
      apply sum_congr rfl
      intro p _
      rcases binary (w p) with h | h <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1.H2
  intro incidence rowSize columnSize rowPairs columnPairs
  dsimp only
  rintro ⟨a, weight, l, heavy⟩
  let row (m : Fin 111) := univ.filter fun p => incidence m p = true
  let b (m p : Fin 111) : ZMod 2 := if incidence m p = true then 1 else 0
  let w (p : Fin 111) : ZMod 2 := ∑ m, a m * b m p
  let S := univ.filter fun p => w p ≠ 0
  let cut (m : Fin 111) := (row m).filter fun p => w p ≠ 0
  have size : S.card = 12 := by simpa [S, hammingNorm, w, b] using weight
  have hHeavy : 3 ≤ (cut l).card := by
    simpa only [cut, row, filter_filter, w, b] using heavy
  have sum_row (T : Finset (Fin 111)) (m : Fin 111) :
      (∑ p ∈ T, b m p) = ((T.filter fun p => incidence m p = true).card : ZMod 2) := by
    simp only [b, ← sum_filter]
    simp
  -- Summing over all points or any one line gives the same sum of coefficients.
  have sum_word (T : Finset (Fin 111)) (hT : ∀ m, (∑ p ∈ T, b m p) = 1) :
      (∑ p ∈ T, w p) = ∑ m, a m := by
    simp only [w]
    rw [sum_comm]
    simp [← mul_sum, hT]
  have sum_all : (∑ p, w p) = ∑ m, a m := by
    apply sum_word
    intro m
    rw [sum_row, rowSize]
    decide
  have sum_line (i : Fin 111) : (∑ p ∈ row i, w p) = ∑ m, a m := by
    apply sum_word
    intro m
    rw [sum_row]
    by_cases h : i = m
    · subst m
      have filter_row : (row i).filter (fun p => incidence i p = true) = row i := by
        ext p
        simp [row]
      rw [filter_row, show (row i).card = 11 from rowSize i]
      decide
    · obtain ⟨q, hq, unique⟩ := rowPairs i m h
      have singleton : (row i).filter (fun p => incidence m p = true) = {q} := by
        ext p
        simp only [row, mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨unique p, fun hp => hp.symm ▸ hq⟩
      simp [singleton]
  have even (m : Fin 111) : 2 ∣ (cut m).card := by
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    change (((row m).filter fun p => w p ≠ 0).card : ZMod 2) = 0
    rw [← sum_binary_eq_card, sum_line, ← sum_all, sum_binary_eq_card]
    change (S.card : ZMod 2) = 0
    rw [size]
    decide
  -- Count the other support points on the lines through a fixed support point.
  -- This pencil count follows Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H3.R1.H1.
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (cut l).card)
  have hpS : p ∈ S := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  let L := univ.filter fun m => incidence m p = true
  have hl : l ∈ L := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2⟩
  have hL : L.card = 11 := columnSize p
  let k (m : Fin 111) := ((S.erase p).filter fun q => incidence m q = true).card
  have total : (∑ m ∈ L, k m) = 11 := by
    calc
      _ = ∑ m ∈ L, ∑ q ∈ S.erase p, if incidence m q = true then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro m _
        rw [← sum_filter]
        simp [k]
      _ = ∑ q ∈ S.erase p, (1 : ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q hq
        have hqp : q ≠ p := (mem_erase.mp hq).1
        obtain ⟨m, hm, unique⟩ := columnPairs p q hqp.symm
        have singleton : L.filter (fun i => incidence i q = true) = {m} := by
          ext i
          simp only [L, mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨unique i, fun hi => hi.symm ▸ hm⟩
        rw [← sum_filter, singleton]
        simp
      _ = 11 := by simp [card_erase_of_mem hpS, size]
  have cut_size (m : Fin 111) (hm : m ∈ L) : (cut m).card = k m + 1 := by
    have pm : p ∈ cut m := by
      have on_m := (mem_filter.mp hm).2
      have wp := (mem_filter.mp hpS).2
      simp [cut, row, on_m, wp]
    have erase_eq : (S.erase p).filter (fun q => incidence m q = true) = (cut m).erase p := by
      ext q
      simp [S, cut, row, and_left_comm, and_comm]
    dsimp only [k]
    rw [erase_eq, card_erase_of_mem pm]
    have := card_pos.mpr ⟨p, pm⟩
    omega
  have lower (m : Fin 111) (hm : m ∈ L) : 1 ≤ k m := by
    have hmEven := even m
    rw [cut_size m hm] at hmEven
    omega
  have excess : 1 < k l := by
    rw [cut_size l hl] at hHeavy
    omega
  have strict := sum_lt_sum (s := L) (f := fun _ => (1 : ℕ)) (g := k) lower ⟨l, hl, excess⟩
  simp [hL, total] at strict
