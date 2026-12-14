import OMAReductions.R_Erdos39_erdos_39_R1_H1_R1_H1_R1
import Mathlib

-- Turan bound via Caro-Wei: greedy minimum-degree independent set, then Cauchy-Schwarz.

namespace OMA.P_E39R1H1R1H1R1H2

open Finset

/-- Caro-Wei: an independent set at least as large as the sum of `1 / (deg + 1)`. -/
theorem caro_wei : ∀ (n : ℕ) (C : Finset ℕ) (P : Finset (ℕ × ℕ)), C.card = n →
    (∀ e ∈ P, e.1 ∈ C ∧ e.2 ∈ C ∧ e.2 < e.1) →
    ∃ S ⊆ C, (∀ e ∈ P, e.1 ∈ S → e.2 ∉ S) ∧
      (∑ u ∈ C, (1 : ℝ) / ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card + 1)) ≤ S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C P hn hP
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC
    exact ⟨∅, empty_subset _, fun e he => absurd (hP e he).1 (notMem_empty _), by simp⟩
  classical
  set deg : ℕ → ℕ := fun u => (P.filter (fun e => e.1 = u ∨ e.2 = u)).card with hdeg
  obtain ⟨v, hvC, hvmin⟩ := exists_min_image C deg hC
  set nb : ℕ × ℕ → ℕ := fun e => if e.1 = v then e.2 else e.1 with hnb
  set N : Finset ℕ := insert v ((P.filter (fun e => e.1 = v ∨ e.2 = v)).image nb) with hN
  have hNcard : N.card ≤ deg v + 1 := by
    refine (card_insert_le _ _).trans ?_
    exact Nat.add_le_add_right card_image_le 1
  have hNC : N ⊆ C := by
    intro u hu
    rw [hN, mem_insert] at hu
    rcases hu with rfl | hu
    · exact hvC
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hu
      have he' := (hP e (mem_filter.mp he).1)
      simp only [hnb]
      split_ifs
      · exact he'.2.1
      · exact he'.1
  have hnbr : ∀ e ∈ P, e.1 = v → e.2 ∈ N := by
    intro e he h1
    rw [hN, mem_insert]
    right
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨he, Or.inl h1⟩, ?_⟩
    simp [hnb, h1]
  have hnbr2 : ∀ e ∈ P, e.2 = v → e.1 ∈ N := by
    intro e he h2
    rw [hN, mem_insert]
    right
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨he, Or.inr h2⟩, ?_⟩
    have h1 : e.1 ≠ v := by
      have := (hP e he).2.2
      omega
    simp [hnb, h1]
  set C' := C \ N with hC'
  set P' := P.filter (fun e => e.1 ∈ C' ∧ e.2 ∈ C') with hP'
  have hvN : v ∈ N := mem_insert_self _ _
  have hlt : C'.card < n := by
    rw [← hn]
    exact card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hvC)).2 hvN⟩
  obtain ⟨S', hS'C, hS'ind, hS'w⟩ := ih C'.card hlt C' P' rfl (by
    intro e he
    obtain ⟨he, h1, h2⟩ := mem_filter.mp he
    exact ⟨h1, h2, (hP e he).2.2⟩)
  have hvS' : v ∉ S' := fun h => (mem_sdiff.mp (hS'C h)).2 hvN
  refine ⟨insert v S', ?_, ?_, ?_⟩
  · exact insert_subset hvC (hS'C.trans sdiff_subset)
  · intro e he h1 h2
    rw [mem_insert] at h1 h2
    have hlt' := (hP e he).2.2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · omega
      · exact (mem_sdiff.mp (hS'C h2)).2 (hnbr e he h1)
    · rcases h2 with h2 | h2
      · exact (mem_sdiff.mp (hS'C h1)).2 (hnbr2 e he h2)
      · exact hS'ind e (mem_filter.mpr ⟨he, hS'C h1, hS'C h2⟩) h1 h2
  · rw [card_insert_of_notMem hvS']
    push_cast
    have hsplit := sum_sdiff hNC (f := fun u => (1 : ℝ) / ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card + 1))
    rw [← hsplit]
    have hA : (∑ u ∈ N, (1 : ℝ) / ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card + 1)) ≤ 1 := by
      calc (∑ u ∈ N, (1 : ℝ) / ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card + 1))
          ≤ ∑ _u ∈ N, (1 : ℝ) / ((deg v : ℝ) + 1) := by
            refine sum_le_sum fun u hu => ?_
            have hmin := hvmin u (hNC hu)
            apply one_div_le_one_div_of_le (by positivity)
            have : ((deg v : ℕ) : ℝ) ≤ (deg u : ℝ) := by exact_mod_cast hmin
            simp only [hdeg] at this
            linarith
        _ = (N.card : ℝ) / ((deg v : ℝ) + 1) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast hNcard
    have hB : (∑ u ∈ C', (1 : ℝ) / ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card + 1)) ≤
        ∑ u ∈ C', (1 : ℝ) / ((P'.filter (fun e => e.1 = u ∨ e.2 = u)).card + 1) := by
      refine sum_le_sum fun u _ => ?_
      apply one_div_le_one_div_of_le (by positivity)
      have : (P'.filter (fun e => e.1 = u ∨ e.2 = u)).card ≤
          (P.filter (fun e => e.1 = u ∨ e.2 = u)).card :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      have : ((P'.filter (fun e => e.1 = u ∨ e.2 = u)).card : ℝ) ≤
          ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card : ℝ) := by exact_mod_cast this
      linarith
    linarith

theorem h2 : OMA.R_Erdos39_erdos_39_R1_H1_R1_H1_R1.H2 := by
  intro C P hP
  classical
  obtain ⟨S, hSC, hind, hw⟩ := caro_wei C.card C P rfl hP
  refine ⟨S, hSC, ?_, hind⟩
  have hdeg : ∑ u ∈ C, (P.filter (fun e => e.1 = u ∨ e.2 = u)).card = 2 * P.card := by
    have h1 : ∀ u, (P.filter (fun e => e.1 = u ∨ e.2 = u)).card =
        ∑ e ∈ P, if e.1 = u ∨ e.2 = u then 1 else 0 := fun u => card_filter _ _
    rw [sum_congr rfl fun u _ => h1 u, sum_comm]
    have h2 : ∀ e ∈ P, (∑ u ∈ C, if e.1 = u ∨ e.2 = u then 1 else 0) = 2 := by
      intro e he
      obtain ⟨ha, hb, hc⟩ := hP e he
      rw [← card_filter]
      have : C.filter (fun u => e.1 = u ∨ e.2 = u) = {e.1, e.2} := by
        ext u
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rintro (h | h)
          · exact ⟨h ▸ ha, Or.inl h.symm⟩
          · exact ⟨h ▸ hb, Or.inr h.symm⟩
      rw [this, card_pair (ne_of_gt hc)]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hdegR : ∑ u ∈ C, (((P.filter (fun e => e.1 = u ∨ e.2 = u)).card : ℝ) + 1) =
      (C.card : ℝ) + 2 * P.card := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have : (∑ u ∈ C, ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card : ℝ)) = 2 * P.card := by
      exact_mod_cast hdeg
    rw [this]
    ring
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul C (r := fun _ => (1 : ℝ))
    (f := fun u => (1 : ℝ) / ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card + 1))
    (g := fun u => ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card : ℝ) + 1)
    (fun u _ => by positivity) (fun u _ => by positivity)
    (fun u _ => by
      have hpos : (0 : ℝ) < ((P.filter (fun e => e.1 = u ∨ e.2 = u)).card : ℝ) + 1 := by positivity
      rw [one_div_mul_cancel hpos.ne']
      norm_num)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hdegR] at hcs
  have hnn : (0 : ℝ) ≤ (C.card : ℝ) + 2 * P.card := by positivity
  have key : ((C.card : ℝ)) ^ 2 ≤ (S.card : ℝ) * ((C.card : ℝ) + 2 * P.card) :=
    hcs.trans (mul_le_mul_of_nonneg_right hw hnn)
  exact_mod_cast key

end OMA.P_E39R1H1R1H1R1H2

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R1_H1_R1_H1_R1.H2 := OMA.P_E39R1H1R1H1R1H2.h2
