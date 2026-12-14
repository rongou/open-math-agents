import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H3.R1.H2.R1 of step H2
-- (planted repair: in at least 1 % of the formulas in which the all-true assignment has the clause
-- profile (9, 126, 81, 24) n / 40, two parallel rounds of the repair rule leave at most 997n/6000
-- clauses unsatisfied).
-- Credit: @MK-Henry
-- Method: the hypotheses bound, for each clause type t (number of true literals under all-true),
-- the fraction of type-t clauses that are unsatisfied after the two rounds. On paper: the
-- radius-4 neighbourhood of a clause converges to a Poisson tree (each variable has Poisson
-- many further occurrences of each sign class, with means 27/40, 63/20, 63/10, 81/40, 81/20, 9/5),
-- on which the limits are 0.573830, 0.0102453, 0.000958360, 0.0000518075 for t = 0, 1, 2, 3
-- (exact tree recursion; a simulation of the exact rule at n = 2 10^6 agrees).
-- main: summing over the clauses and the types, the expected number of unsatisfied clauses is
-- at most 6579315 n / (4 10^7) < 0.99 * 997n/6000, and Markov's inequality gives the claim.

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1

open Finset

/-- Clauses with no true literal under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `577200/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 0 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 577200 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 0))

/-- Clauses with one true literal under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `10350/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 1 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 10350 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 1))

/-- Clauses with two true literals under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `975/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 2 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 975 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 2))

/-- Clauses with three true literals under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `60/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H4 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 3 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 60 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 3))
/-! ## Markov's inequality over the clause types, as a counting statement -/

theorem markov_types {α : Type*} [Fintype α] (n : ℕ) (hn : 0 < n)
    (P : α → Prop) [DecidablePred P]
    (T : α → Fin (6*n) → ℕ) (O : α → Fin (6*n) → Prop) [∀ I j, Decidable (O I j)]
    (hT : ∀ I j, T I j ≤ 3)
    (hprof : ∀ I, P I → ∀ t : Fin 4,
      40 * #(univ.filter (fun i : Fin (6*n) => T I i = (t:ℕ))) = (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)
    (h0 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 0 ∧ O I j)) ≤
      577200 * #(univ.filter (fun I => P I ∧ T I j = 0)))
    (h1 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 1 ∧ O I j)) ≤
      10350 * #(univ.filter (fun I => P I ∧ T I j = 1)))
    (h2 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 2 ∧ O I j)) ≤
      975 * #(univ.filter (fun I => P I ∧ T I j = 2)))
    (h3 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 3 ∧ O I j)) ≤
      60 * #(univ.filter (fun I => P I ∧ T I j = 3))) :
    100 * #(univ.filter (fun I => P I ∧ 997 * n < 6000 * #(univ.filter (fun j => O I j)))) ≤
      99 * #(univ.filter P) := by
  set PP := univ.filter P with hPP
  -- the number of clauses of type t, summed over the profile formulas
  have hsumT : ∀ t : Fin 4, ∀ c : ℕ, c = (t : ℕ) →
      40 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ T I j = c)) =
        (![9, 126, 81, 24] : Fin 4 → ℕ) t * n * #PP := by
    intro t c hc
    have e : ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ T I j = c)) =
        ∑ I ∈ PP, #(univ.filter (fun i : Fin (6*n) => T I i = c)) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, hPP, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I _
      split_ifs with hI
      · apply Finset.sum_congr rfl
        intro j _
        by_cases h : T I j = c <;> simp [hI, h]
      · apply Finset.sum_eq_zero
        intro j _
        simp [hI]
    rw [e, Finset.mul_sum, Finset.card_eq_sum_ones PP, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    have hPI : P I := (Finset.mem_filter.mp hI).2
    rw [hc, hprof I hPI t]
    ring
  -- split the open clauses by type
  have hsplit : ∀ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) =
      #(univ.filter (fun I => P I ∧ T I j = 0 ∧ O I j)) +
      #(univ.filter (fun I => P I ∧ T I j = 1 ∧ O I j)) +
      #(univ.filter (fun I => P I ∧ T I j = 2 ∧ O I j)) +
      #(univ.filter (fun I => P I ∧ T I j = 3 ∧ O I j)) := by
    intro j
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    have := hT I j
    by_cases hP : P I <;> by_cases hO : O I j <;> simp only [hP, hO, true_and, and_true,
      false_and, and_false, if_false, if_true] <;>
      rcases (show T I j = 0 ∨ T I j = 1 ∨ T I j = 2 ∨ T I j = 3 by omega) with h | h | h | h <;>
      simp [h]
  have hopen : 40 * 1000000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) ≤
      6579315 * n * #PP := by
    have a0 := hsumT 0 0 rfl
    have a1 := hsumT 1 1 rfl
    have a2 := hsumT 2 2 rfl
    have a3 := hsumT 3 3 rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1
    have e2 : (![9, 126, 81, 24] : Fin 4 → ℕ) 2 = 81 := rfl
    have e3 : (![9, 126, 81, 24] : Fin 4 → ℕ) 3 = 24 := rfl
    rw [e2] at a2
    rw [e3] at a3
    have hle : ∀ j : Fin (6*n), 1000000 * #(univ.filter (fun I => P I ∧ O I j)) ≤
        577200 * #(univ.filter (fun I => P I ∧ T I j = 0)) +
        10350 * #(univ.filter (fun I => P I ∧ T I j = 1)) +
        975 * #(univ.filter (fun I => P I ∧ T I j = 2)) +
        60 * #(univ.filter (fun I => P I ∧ T I j = 3)) := by
      intro j
      rw [hsplit j]
      have := h0 j; have := h1 j; have := h2 j; have := h3 j
      omega
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin (6*n)))) => hle j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    nlinarith [hs, a0, a1, a2, a3]
  -- Markov
  set B := univ.filter (fun I => P I ∧ 997 * n < 6000 * #(univ.filter (fun j => O I j))) with hB
  have hBP : B ⊆ PP := by
    intro I hI
    simp only [hB, hPP, mem_filter, mem_univ, true_and] at hI ⊢
    exact hI.1
  have hsum : ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) =
      ∑ I ∈ PP, #(univ.filter (fun j => O I j)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, hPP, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    split_ifs with hI
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : O I j <;> simp [hI, h]
    · apply Finset.sum_eq_zero
      intro j _
      simp [hI]
  have hlow : #B * (997 * n + 1) ≤ ∑ I ∈ B, 6000 * #(univ.filter (fun j => O I j)) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro I hI
    simp only [hB, mem_filter, mem_univ, true_and] at hI
    omega
  have hup : ∑ I ∈ B, 6000 * #(univ.filter (fun j => O I j)) ≤
      6000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) := by
    rw [← Finset.mul_sum, hsum]
    apply Nat.mul_le_mul_left
    exact Finset.sum_le_sum_of_subset_of_nonneg hBP (fun _ _ _ => Nat.zero_le _)
  have key : #B * (997 * n + 1) * (40 * 1000000) ≤ 6000 * (6579315 * n * #PP) := by
    calc #B * (997 * n + 1) * (40 * 1000000)
        ≤ (6000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j))) * (40 * 1000000) :=
          Nat.mul_le_mul_right _ (le_trans hlow hup)
      _ = 6000 * (40 * 1000000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j))) := by ring
      _ ≤ 6000 * (6579315 * n * #PP) := Nat.mul_le_mul_left _ hopen
  have key2 : n * (39880000000 * #B) ≤ n * (39475890000 * #PP) := by nlinarith [key]
  have key3 := Nat.le_of_mul_le_mul_left key2 hn
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1.H2
  filter_upwards [h1, h2, h3, h4, Filter.eventually_ge_atTop 1] with n e1 e2 e3 e4 hn
  have hm := markov_types (α := Fin (6*n) → Fin 3 → Fin n × Bool) n (by omega)
    (fun I => ∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)
    (fun I j => #(univ.filter (fun k : Fin 3 => true = (I j k).2)))
    (fun I j => (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v))
    (fun I j => (Finset.card_le_univ _).trans (by simp))
    (fun I hI => hI) e1 e2 e3 e4
  exact hm

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1



-- Step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H3.R1.H2.R1
-- Credit: @MK-Henry
-- H1 := ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),     1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>       (∀ t : Fin 4,         40 * #(univ.filter (fun i : Fin (6*n) =>           #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =             (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧       #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 0 ∧       (fun r : (Fin n → Bool) → Fin n → Bool =>         ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)       (fun b v => if           #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧             ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <           #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧             ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))         then !b v else b v)))     ≤ 577200 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>       (∀ t : Fin 4,         40 * #(univ.filter (fun i : Fin (6*n) =>           #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =             (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧       #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 0))
-- Method: fix the signs S (profiled) and the clause j; the variables are uniform. Labelled
-- tree-like configurations around j (root variables, further occurrences by class, their mates on
-- fresh variables, mate counts) are disjoint up to the labelling factor; on each one the clause is
-- satisfied or not exactly as in the Poisson tree (locality). Lower bounds for their numbers converge
-- to the Poisson weights, and a certified fixed-point evaluation shows the tree mass of satisfied
-- configurations exceeds 1 - 577200/10^6 for every sign pattern of type 0.

open Finset

namespace FeigeH3b

/-! ## The limiting tree model

A position (occurrence of a variable in a clause) has a class `c = (s, o)`: `s` is its own sign
(= truth under the all-true assignment) and `o ∈ {0,1,2}` the number of true signs among the two
other positions of its clause. The two other positions (mates) are ordered true sign first. -/

abbrev Cls := Bool × Fin 3

/-- Poisson means `N_c / n` of the six classes for the profile `(9, 126, 81, 24) n / 40`. -/
noncomputable def lam : Cls → ℝ
  | (false, 0) => 27 / 40
  | (true, 0) => 63 / 20
  | (false, 1) => 63 / 10
  | (true, 1) => 81 / 20
  | (false, 2) => 81 / 40
  | (true, 2) => 9 / 5

/-- sign of mate `e` (mates ordered true first) of a position of class `c` -/
def msign (c : Cls) (e : Fin 2) : Bool :=
  if e = 0 then decide (1 ≤ c.2.val) else decide (c.2.val = 2)

/-- class of mate `e` of a position of class `c` -/
def mcls (c : Cls) (e : Fin 2) : Cls :=
  (msign c e, ⟨(if c.1 then 1 else 0) + (if msign c (1 - e) then 1 else 0), by
    split_ifs <;> omega⟩)

/-- first-round decision at a variable with `x` further occurrences of class `(false,0)` and
`y` further occurrences of class `(true,0)`, one more occurrence being of class `δ`:
flip iff (critical count) < (unsatisfied count). -/
def flipR (δ : Cls) (x y : ℕ) : Bool :=
  decide (y + (if δ = (true, 0) then 1 else 0) < x + (if δ = (false, 0) then 1 else 0))

noncomputable def poi (l : ℝ) (k : ℕ) : ℝ := Real.exp (-l) * l ^ k / (k.factorial : ℝ)

/-- truncated probability that a mate of class `δ` has first-round flip `b` -/
noncomputable def qt (K : ℕ) (δ : Cls) (b : Bool) : ℝ :=
  ∑ x ∈ range (K + 1), ∑ y ∈ range (K + 1),
    if flipR δ x y = b then poi (lam (false, 0)) x * poi (lam (true, 0)) y else 0

/-- flip bit of mate `e` encoded in a pattern `f : Fin 4` -/
def fb (f : Fin 4) (e : Fin 2) : Bool := Nat.testBit f.val e.val

/-- weight of a position of class `c` whose mates have flip pattern `f` -/
noncomputable def wt (K : ℕ) (c : Cls) (f : Fin 4) : ℝ :=
  qt K (mcls c 0) (fb f 0) * qt K (mcls c 1) (fb f 1)

/-- class of root position `k` of a root clause with sign pattern `κ` -/
def rcls (κ : Fin 3 → Bool) (k : Fin 3) : Cls :=
  (κ k, ⟨#(univ.filter (fun k' : Fin 3 => k' ≠ k ∧ κ k' = true)), by
    have : #(univ.filter (fun k' : Fin 3 => k' ≠ k ∧ κ k' = true)) ≤ #(univ.filter (fun k' : Fin 3 => k' ≠ k)) :=
      Finset.card_le_card (fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)
    have h2 : #(univ.filter (fun k' : Fin 3 => k' ≠ k)) = 2 := by
      rw [Finset.filter_ne' univ k, Finset.card_erase_of_mem (mem_univ _)]; simp
    omega⟩)

/-- Whether the root clause (sign pattern `κ`) is unsatisfied after the two rounds, when root
variable `k` has `m k c f` further occurrences of class `c` whose mates have flip pattern `f`. -/
def openTree (κ : Fin 3 → Bool) (m : Fin 3 → Cls → Fin 4 → ℕ) : Prop :=
  let a : Fin 3 → Cls → ℕ := fun k c => ∑ f, m k c f
  -- value of root variable k after round 1 (start all true)
  let b1 : Fin 3 → Bool := fun k => !(flipR (rcls κ k) (a k (false, 0)) (a k (true, 0)))
  let sat1 : Fin 3 → Bool := fun k => b1 k == κ k
  -- satisfaction after round 1 of an occurrence of class c (pattern f) at root variable k
  let own : Fin 3 → Cls → Bool := fun k c => b1 k == c.1
  let mt : Cls → Fin 4 → Fin 2 → Bool := fun c f e => (!(fb f e)) == msign c e
  let critA : Fin 3 → ℕ := fun k => ∑ c, ∑ f,
    if own k c = true ∧ mt c f 0 = false ∧ mt c f 1 = false then m k c f else 0
  let unsA : Fin 3 → ℕ := fun k => ∑ c, ∑ f,
    if own k c = false ∧ mt c f 0 = false ∧ mt c f 1 = false then m k c f else 0
  let critR : Fin 3 → ℕ := fun k =>
    if sat1 k = true ∧ ∀ k', k' ≠ k → sat1 k' = false then 1 else 0
  let unsR : ℕ := if ∀ k', sat1 k' = false then 1 else 0
  let b2 : Fin 3 → Bool := fun k =>
    if critA k + critR k < unsA k + unsR then !b1 k else b1 k
  ∀ k, b2 k ≠ κ k

instance (κ : Fin 3 → Bool) (m : Fin 3 → Cls → Fin 4 → ℕ) : Decidable (openTree κ m) := by
  unfold openTree; infer_instance

/-- Poisson weight of a configuration `m` (box truncation `K` for the mates' counts). -/
noncomputable def Qw (K : ℕ) (m : Fin 3 → Cls → Fin 4 → ℕ) : ℝ :=
  ∏ k, ∏ c, (Real.exp (-lam c) * ∏ f, (lam c * wt K c f) ^ (m k c f) / ((m k c f).factorial : ℝ))





open Filter

/-! ## Multinomial count of functions with prescribed fibre sizes -/

/-- Exponent vector of a function on a finite type. -/
noncomputable def expV {C : Type*} [Fintype C] (k : C → ℕ) : C →₀ ℕ := ∑ c, Finsupp.single c (k c)

lemma expV_apply {C : Type*} [Fintype C] (k : C → ℕ) (c : C) : expV k c = k c := by
  classical
  simp [expV, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma expV_inj {C : Type*} [Fintype C] {k l : C → ℕ} : expV k = expV l ↔ k = l := by
  constructor
  · intro h
    funext s
    rw [← expV_apply k s, ← expV_apply l s, h]
  · intro h
    rw [h]

/-- Number of functions `D → C` with prescribed fibre sizes is a multinomial coefficient. -/
theorem card_fibre_eq_multinomial {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C]
    [DecidableEq C] (K : C → ℕ) (hK : ∑ c, K c = Fintype.card D) :
    #(univ.filter (fun τ : D → C => ∀ c, #(univ.filter (fun d => τ d = c)) = K c)) =
      Nat.multinomial univ K := by
  have hexp : (∑ c, (MvPolynomial.X c : MvPolynomial C ℕ)) ^ Fintype.card D =
      ∑ τ : D → C, ∏ d, (MvPolynomial.X (τ d) : MvPolynomial C ℕ) := by
    have h := Finset.sum_prod_piFinset (ι := D) (univ : Finset C)
      (fun _ c => (MvPolynomial.X c : MvPolynomial C ℕ))
    rw [Fintype.piFinset_univ] at h
    rw [h, prod_const, card_univ]
  have h1 : ((∑ c, (MvPolynomial.X c : MvPolynomial C ℕ)) ^ Fintype.card D).coeff (expV K) =
      #(univ.filter (fun τ : D → C => ∀ c, #(univ.filter (fun d => τ d = c)) = K c)) := by
    rw [hexp, MvPolynomial.coeff_sum, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro τ _
    have hX : ∀ d, (MvPolynomial.X (τ d) : MvPolynomial C ℕ) =
        MvPolynomial.monomial (Finsupp.single (τ d) 1) 1 := fun d => rfl
    simp_rw [hX]
    rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
    congr 1
    apply propext
    rw [Finsupp.ext_iff]
    apply forall_congr'
    intro c
    rw [expV_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have h2 : ((∑ c, (MvPolynomial.X c : MvPolynomial C ℕ)) ^ Fintype.card D).coeff (expV K) =
      Nat.multinomial univ K := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hterm : ∀ k : C → ℕ,
        MvPolynomial.coeff (expV K)
          (((Nat.multinomial univ k : ℕ) : MvPolynomial C ℕ) *
            ∏ c, (MvPolynomial.X c : MvPolynomial C ℕ) ^ k c) =
          if k = K then Nat.multinomial univ k else 0 := by
      intro k
      rw [← nsmul_eq_mul, MvPolynomial.coeff_smul]
      simp_rw [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
      have : (∑ c, Finsupp.single c (k c)) = expV k := rfl
      rw [this]
      by_cases hk : k = K
      · subst hk
        simp
      · simp [hk, expV_inj]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq']
    rw [if_pos]
    rw [mem_piAntidiag]
    exact ⟨hK, fun i _ => mem_univ i⟩
  rw [← h1, h2]

/-! ## 1. Fibre count with an avoided set -/

/-- Label of a value: the index `i` with `u i = v`, if any. -/
noncomputable def labOf {V : Type*} {r : ℕ} (u : Fin r → V) (v : V) : Option (Fin r) :=
  @dite _ (∃ i, u i = v) (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

lemma labOf_eq_some {V : Type*} {r : ℕ} {u : Fin r → V} (hu : Function.Injective u) (v : V)
    (i : Fin r) : labOf u v = some i ↔ u i = v := by
  unfold labOf
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hi
      exact hu (h.choose_spec.trans hi.symm)
  · constructor
    · intro h'
      cases h'
    · intro hi
      exact absurd ⟨i, hi⟩ h

lemma labOf_eq_none {V : Type*} {r : ℕ} (u : Fin r → V) (v : V) :
    labOf u v = none ↔ ∀ i, u i ≠ v := by
  unfold labOf
  split_ifs with h
  · constructor
    · intro h'
      cases h'
    · intro hn
      exact absurd h.choose_spec (hn _)
  · exact ⟨fun _ i hi => h ⟨i, hi⟩, fun _ => rfl⟩

lemma card_option_fibres {D : Type*} [Fintype D] {r : ℕ} (τ : D → Option (Fin r)) :
    #(univ.filter (fun d => τ d = none)) + ∑ i, #(univ.filter (fun d => τ d = some i)) =
      Fintype.card D := by
  have e : ∑ o : Option (Fin r), #(univ.filter (fun d => τ d = o)) =
      #(univ.filter (fun d => τ d = none)) + ∑ i, #(univ.filter (fun d => τ d = some i)) :=
    Fintype.sum_option _
  rw [← e, ← card_univ]
  exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (τ x))).symm

/-- Lemma 1: fibre count (multinomial with an avoided set). -/
theorem card_fibre_avoid {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    {r : ℕ} (B : Finset V) (u : Fin r → V) (hu : Function.Injective u) (huB : ∀ i, u i ∉ B)
    (t : Fin r → ℕ) (ht : ∑ i, t i ≤ Fintype.card D) :
    #(univ.filter (fun Y : D → V => (∀ d, Y d ∉ B) ∧
        ∀ i, #(univ.filter (fun d => Y d = u i)) = t i)) * ∏ i, (t i).factorial =
      (Fintype.card D).descFactorial (∑ i, t i) *
        (Fintype.card V - #B - r) ^ (Fintype.card D - ∑ i, t i) := by
  set W : Finset V := (B ∪ univ.image u)ᶜ with hW
  have hmemW : ∀ v, v ∈ W ↔ v ∉ B ∧ ∀ i, u i ≠ v := by
    intro v
    simp [hW]
  have hcardW : #W = Fintype.card V - #B - r := by
    rw [hW, card_compl, card_union_of_disjoint, card_image_of_injective _ hu, card_univ,
      Fintype.card_fin, Nat.sub_sub]
    rw [disjoint_left]
    intro v hvB hvI
    rw [mem_image] at hvI
    obtain ⟨i, _, rfl⟩ := hvI
    exact huB i hvB
  set K : Option (Fin r) → ℕ := fun o => Option.elim o (Fintype.card D - ∑ i, t i) t with hK
  set L := univ.filter (fun τ : D → Option (Fin r) =>
    ∀ o, #(univ.filter (fun d => τ d = o)) = K o) with hL
  set Z := univ.filter (fun Y : D → V => (∀ d, Y d ∉ B) ∧
    ∀ i, #(univ.filter (fun d => Y d = u i)) = t i) with hZ
  have hfib : ∀ Y : D → V, ∀ i, #(univ.filter (fun d => labOf u (Y d) = some i)) =
      #(univ.filter (fun d => Y d = u i)) := by
    intro Y i
    congr 1
    apply filter_congr
    intro d _
    rw [labOf_eq_some hu]
    exact eq_comm
  have hmaps : ∀ Y ∈ Z, (fun d => labOf u (Y d)) ∈ L := by
    intro Y hY
    rw [hZ, mem_filter] at hY
    simp only [hL, mem_filter, mem_univ, true_and]
    have hs : ∀ i, #(univ.filter (fun d => labOf u (Y d) = some i)) = t i :=
      fun i => (hfib Y i).trans (hY.2.2 i)
    have ho : #(univ.filter (fun d => labOf u (Y d) = none)) +
        ∑ i, #(univ.filter (fun d => labOf u (Y d) = some i)) = Fintype.card D :=
      card_option_fibres (fun d => labOf u (Y d))
    intro o
    cases o with
    | none =>
      show #(univ.filter (fun d => labOf u (Y d) = none)) = Fintype.card D - ∑ i, t i
      rw [Finset.sum_congr rfl (fun i _ => hs i)] at ho
      exact Nat.eq_sub_of_add_eq ho
    | some i =>
      exact hs i
  have hfibre : ∀ τ ∈ L, #(Z.filter (fun Y => (fun d => labOf u (Y d)) = τ)) =
      #W ^ (Fintype.card D - ∑ i, t i) := by
    intro τ hτ
    rw [hL, mem_filter] at hτ
    have hτ2 := hτ.2
    have hset : Z.filter (fun Y => (fun d => labOf u (Y d)) = τ) =
        Fintype.piFinset (fun d => Option.elim (τ d) W (fun i => ({u i} : Finset V))) := by
      ext Y
      rw [mem_filter, Fintype.mem_piFinset, hZ, mem_filter]
      constructor
      · rintro ⟨⟨_, hB, _⟩, hlab⟩ d
        have hd : labOf u (Y d) = τ d := congrFun hlab d
        cases hτd : τ d with
        | none =>
          rw [hτd] at hd
          show Y d ∈ W
          rw [hmemW]
          exact ⟨hB d, (labOf_eq_none u (Y d)).mp hd⟩
        | some i =>
          rw [hτd] at hd
          show Y d ∈ ({u i} : Finset V)
          rw [mem_singleton]
          exact ((labOf_eq_some hu (Y d) i).mp hd).symm
      · intro hS
        have hlab : ∀ d, labOf u (Y d) = τ d := by
          intro d
          have hd := hS d
          cases hτd : τ d with
          | none =>
            rw [hτd] at hd
            change Y d ∈ W at hd
            exact (labOf_eq_none u (Y d)).mpr ((hmemW _).mp hd).2
          | some i =>
            rw [hτd] at hd
            change Y d ∈ ({u i} : Finset V) at hd
            exact (labOf_eq_some hu (Y d) i).mpr (mem_singleton.mp hd).symm
        refine ⟨⟨mem_univ _, ?_, ?_⟩, funext hlab⟩
        · intro d
          have hd := hS d
          cases hτd : τ d with
          | none =>
            rw [hτd] at hd
            change Y d ∈ W at hd
            exact ((hmemW _).mp hd).1
          | some i =>
            rw [hτd] at hd
            change Y d ∈ ({u i} : Finset V) at hd
            rw [mem_singleton.mp hd]
            exact huB i
        · intro i
          rw [← hfib Y i]
          have hc : univ.filter (fun d => labOf u (Y d) = some i) =
              univ.filter (fun d => τ d = some i) :=
            filter_congr (fun d _ => by rw [hlab d])
          rw [hc]
          exact hτ2 (some i)
    rw [hset, Fintype.card_piFinset]
    have hc : ∀ d, #(Option.elim (τ d) W (fun i => ({u i} : Finset V))) =
        if τ d = none then #W else 1 := by
      intro d
      cases τ d with
      | none => simp
      | some i => simp
    rw [Finset.prod_congr rfl (fun d _ => hc d), prod_ite, prod_const, prod_const_one, mul_one]
    congr 1
    exact hτ2 none
  have hZcard : #Z = #L * #W ^ (Fintype.card D - ∑ i, t i) := by
    rw [card_eq_sum_card_fiberwise (f := fun Y : D → V => fun d => labOf u (Y d)) (s := Z)
      (t := L) (fun Y hY => hmaps Y hY)]
    rw [Finset.sum_congr rfl hfibre, sum_const, smul_eq_mul]
  have hKsum : ∑ o, K o = Fintype.card D := by
    rw [Fintype.sum_option]
    show (Fintype.card D - ∑ i, t i) + ∑ i, t i = Fintype.card D
    omega
  have hLcard : #L = Nat.multinomial univ K := card_fibre_eq_multinomial K hKsum
  have hspec := Nat.multinomial_spec (univ : Finset (Option (Fin r))) K
  rw [Fintype.prod_option, hKsum] at hspec
  have hspec2 : ((Fintype.card D - ∑ i, t i).factorial * ∏ i, (t i).factorial) *
      Nat.multinomial univ K = (Fintype.card D).factorial := hspec
  have hdesc := Nat.factorial_mul_descFactorial ht
  have key : (∏ i, (t i).factorial) * Nat.multinomial univ K =
      (Fintype.card D).descFactorial (∑ i, t i) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (Fintype.card D - ∑ i, t i))
    rw [hdesc, ← hspec2, Nat.mul_assoc]
  rw [hZcard, hLcard, hcardW, ← key]
  ring

/-! ## 2. Product split -/

/-- Lemma 2: counting functions on `D` that split along a predicate. -/
theorem card_filter_split {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (p : D → Prop) [DecidablePred p]
    (P : ({d // p d} → V) → Prop) [DecidablePred P]
    (Q : ({d // ¬ p d} → V) → Prop) [DecidablePred Q] :
    #(univ.filter (fun Y : D → V => P (fun d => Y d.1) ∧ Q (fun d => Y d.1))) =
      #(univ.filter P) * #(univ.filter Q) := by
  rw [← card_product]
  apply Finset.card_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => V))
  intro Y
  simp only [mem_filter, mem_univ, true_and, mem_product]
  rfl

/-! ## 3. Tree-like injective maps: greedy lower bound -/

/-- Functions satisfying the constraints on `S`, avoiding the blocks in `F`, and equal to `f0`
outside `S`. -/
def greedySet {P β γ ι : Type*} [Fintype P] [DecidableEq P] [DecidableEq β] [DecidableEq γ]
    [Fintype ι] [DecidableEq ι] (blk : P → β) (cl : P → γ) (cs : ι → γ) (f0 : ι → P)
    (S : Finset ι) (F : Finset β) : Finset (ι → P) :=
  univ.filter (fun φ : ι → P => (∀ i ∈ S, cl (φ i) = cs i ∧ blk (φ i) ∉ F) ∧
    (∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → blk (φ i) ≠ blk (φ i')) ∧ ∀ i, i ∉ S → φ i = f0 i)

lemma mem_greedySet {P β γ ι : Type*} [Fintype P] [DecidableEq P] [DecidableEq β] [DecidableEq γ]
    [Fintype ι] [DecidableEq ι] (blk : P → β) (cl : P → γ) (cs : ι → γ) (f0 : ι → P)
    (S : Finset ι) (F : Finset β) (φ : ι → P) :
    φ ∈ greedySet blk cl cs f0 S F ↔ (∀ i ∈ S, cl (φ i) = cs i ∧ blk (φ i) ∉ F) ∧
      (∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → blk (φ i) ≠ blk (φ i')) ∧ ∀ i, i ∉ S → φ i = f0 i := by
  unfold greedySet
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma card_blk_mem_le {P β : Type*} [Fintype P] [DecidableEq β] (blk : P → β)
    (hblk : ∀ b, #(univ.filter (fun p => blk p = b)) ≤ 3) (F : Finset β) :
    #(univ.filter (fun p => blk p ∈ F)) ≤ 3 * #F := by
  apply card_le_mul_card_image_of_maps_to (f := blk)
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro b _
    refine le_trans (card_le_card ?_) (hblk b)
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.2

lemma greedy_aux {P β γ ι : Type*} [Fintype P] [DecidableEq P] [DecidableEq β] [DecidableEq γ]
    [Fintype ι] [DecidableEq ι] (blk : P → β)
    (hblk : ∀ b, #(univ.filter (fun p => blk p = b)) ≤ 3)
    (cl : P → γ) (cs : ι → γ) (f0 : ι → P) (S : Finset ι) :
    ∀ F : Finset β, ∏ i ∈ S, (#(univ.filter (fun p => cl p = cs i)) - 3 * (#S + #F)) ≤
      #(greedySet blk cl cs f0 S F) := by
  induction S using Finset.induction_on with
  | empty =>
    intro F
    rw [prod_empty]
    exact card_pos.mpr ⟨f0, by simp [greedySet]⟩
  | insert a S haS ih =>
    intro F
    set A := univ.filter (fun p => cl p = cs a ∧ blk p ∉ F) with hA
    have hAc : #(univ.filter (fun p => cl p = cs a)) - 3 * #F ≤ #A := by
      have h1 : univ.filter (fun p => cl p = cs a) ⊆ A ∪ univ.filter (fun p => blk p ∈ F) := by
        intro p hp
        simp only [hA, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
        by_cases hb : blk p ∈ F
        · exact Or.inr hb
        · exact Or.inl ⟨hp, hb⟩
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := card_blk_mem_le blk hblk F
      omega
    rw [prod_insert haS, card_insert_of_notMem haS]
    have hprod : ∀ p0 ∈ A,
        ∏ i ∈ S, (#(univ.filter (fun p => cl p = cs i)) - 3 * (#S + 1 + #F)) ≤
          #(greedySet blk cl cs f0 S (insert (blk p0) F)) := by
      intro p0 _
      refine le_trans (prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => ?_))
        (ih (insert (blk p0) F))
      have := card_insert_le (blk p0) F
      omega
    have hsig : #(A.sigma (fun p0 => greedySet blk cl cs f0 S (insert (blk p0) F))) ≤
        #(greedySet blk cl cs f0 (insert a S) F) := by
      apply card_le_card_of_injOn (fun x => Function.update x.2 a x.1)
      · rintro ⟨p0, ψ⟩ hx
        simp only [mem_coe, mem_sigma, hA, mem_filter, mem_univ, true_and, mem_greedySet]
          at hx ⊢
        obtain ⟨⟨hp0c, hp0F⟩, h1, h2, h3⟩ := hx
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          rw [mem_insert] at hi
          by_cases hia : i = a
          · rw [hia, Function.update_self]
            exact ⟨hp0c, hp0F⟩
          · have hiS : i ∈ S := hi.resolve_left hia
            rw [Function.update_of_ne hia]
            obtain ⟨hc, hF⟩ := h1 i hiS
            exact ⟨hc, fun h => hF (mem_insert_of_mem h)⟩
        · intro i hi i' hi' hii'
          rw [mem_insert] at hi hi'
          by_cases hia : i = a <;> by_cases hia' : i' = a
          · exact absurd (hia.trans hia'.symm) hii'
          · have hiS' : i' ∈ S := hi'.resolve_left hia'
            rw [hia, Function.update_self, Function.update_of_ne hia']
            intro h
            apply (h1 i' hiS').2
            rw [← h]
            exact mem_insert_self _ _
          · have hiS : i ∈ S := hi.resolve_left hia
            rw [hia', Function.update_self, Function.update_of_ne hia]
            intro h
            apply (h1 i hiS).2
            rw [h]
            exact mem_insert_self _ _
          · have hiS : i ∈ S := hi.resolve_left hia
            have hiS' : i' ∈ S := hi'.resolve_left hia'
            rw [Function.update_of_ne hia, Function.update_of_ne hia']
            exact h2 i hiS i' hiS' hii'
        · intro i hi
          rw [mem_insert, not_or] at hi
          rw [Function.update_of_ne hi.1]
          exact h3 i hi.2
      · rintro ⟨p0, ψ⟩ hx ⟨p1, ψ'⟩ hy hxy
        simp only [mem_coe, mem_sigma, mem_greedySet] at hx hy
        have hxy' : Function.update ψ a p0 = Function.update ψ' a p1 := hxy
        have e1 : p0 = p1 := by
          have := congrFun hxy' a
          rwa [Function.update_self, Function.update_self] at this
        subst e1
        have e2 : ψ = ψ' := by
          funext i
          by_cases hia : i = a
          · rw [hia, hx.2.2.2 a haS, hy.2.2.2 a haS]
          · have := congrFun hxy' i
            rwa [Function.update_of_ne hia, Function.update_of_ne hia] at this
        rw [e2]
    rw [card_sigma] at hsig
    calc (#(univ.filter (fun p => cl p = cs a)) - 3 * (#S + 1 + #F)) *
          ∏ i ∈ S, (#(univ.filter (fun p => cl p = cs i)) - 3 * (#S + 1 + #F))
        ≤ #A * ∏ i ∈ S, (#(univ.filter (fun p => cl p = cs i)) - 3 * (#S + 1 + #F)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _p0 ∈ A, ∏ i ∈ S, (#(univ.filter (fun p => cl p = cs i)) - 3 * (#S + 1 + #F)) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p0 ∈ A, #(greedySet blk cl cs f0 S (insert (blk p0) F)) := sum_le_sum hprod
      _ ≤ _ := hsig

/-- Lemma 3: greedy lower bound for tree-like injective maps. -/
theorem card_tree_inj_ge {P β γ ι : Type*} [Fintype P] [DecidableEq P] [DecidableEq β]
    [DecidableEq γ] [Fintype ι] [DecidableEq ι] (blk : P → β)
    (hblk : ∀ b, #(univ.filter (fun p => blk p = b)) ≤ 3)
    (cl : P → γ) (b0 : β) (cs : ι → γ) :
    ∏ i, (#(univ.filter (fun p => cl p = cs i)) - 3 * (Fintype.card ι + 1)) ≤
      #(univ.filter (fun φ : ι → P => (∀ i, cl (φ i) = cs i) ∧ (∀ i, blk (φ i) ≠ b0) ∧
        ∀ i i', i ≠ i' → blk (φ i) ≠ blk (φ i'))) := by
  by_cases hne : Nonempty (ι → P)
  · obtain ⟨f0⟩ := hne
    have h := greedy_aux blk hblk cl cs f0 univ {b0}
    rw [card_univ, card_singleton] at h
    refine h.trans (card_le_card ?_)
    intro φ hφ
    rw [mem_greedySet] at hφ
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun i => (hφ.1 i (mem_univ i)).1, fun i => ?_,
      fun i i' h => hφ.2.1 i (mem_univ i) i' (mem_univ i') h⟩
    have := (hφ.1 i (mem_univ i)).2
    simpa using this
  · have hP : IsEmpty P := by
      rw [← not_nonempty_iff]
      rintro ⟨p⟩
      exact hne ⟨fun _ => p⟩
    have hι : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hne ⟨fun i => isEmptyElim i⟩
    obtain ⟨i0⟩ := hι
    rw [Finset.prod_eq_zero (mem_univ i0) (by simp [Finset.univ_eq_empty])]
    exact Nat.zero_le _

/-! ## 4. Bound by factorials -/

/-- Lemma 4: injections that map each block `g` into a set of size `a g`. -/
theorem card_inj_sigma_le {G P : Type*} [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
    (a : G → ℕ) (T : G → Finset P) (hT : ∀ g, #(T g) = a g) :
    #(univ.filter (fun φ : (Σ g, Fin (a g)) → P => Function.Injective φ ∧ ∀ s, φ s ∈ T s.1)) ≤
      ∏ g, (a g).factorial := by
  calc _ ≤ #((univ : Finset (∀ g, Fin (a g) ↪ T g)).image
        (fun e => fun s : (Σ g, Fin (a g)) => ((e s.1 s.2 : T s.1) : P))) := by
        apply card_le_card
        intro φ hφ
        simp only [mem_filter, mem_univ, true_and] at hφ
        rw [mem_image]
        refine ⟨fun g => ⟨fun j => ⟨φ ⟨g, j⟩, hφ.2 ⟨g, j⟩⟩, ?_⟩, mem_univ _, ?_⟩
        · intro j j' h
          have h' : φ ⟨g, j⟩ = φ ⟨g, j'⟩ := congrArg Subtype.val h
          exact eq_of_heq (Sigma.mk.inj (hφ.1 h')).2
        · funext s
          rfl
    _ ≤ #(univ : Finset (∀ g, Fin (a g) ↪ T g)) := card_image_le
    _ = ∏ g, (a g).factorial := by
        rw [card_univ, Fintype.card_pi]
        apply prod_congr rfl
        intro g _
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hT,
          Nat.descFactorial_self]

/-! ## 5. Limits -/

lemma cast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
    exact_mod_cast h

/-- Lemma 5 (a). -/
theorem lim_a (α s : ℕ) :
    Tendsto (fun q : ℕ => ((α * q - s : ℕ) : ℝ) / (40 * (q : ℝ))) atTop
      (nhds ((α : ℝ) / 40)) := by
  have hlow : Tendsto (fun q : ℕ => (α : ℝ) / 40 - ((s : ℝ) / 40) / (q : ℝ)) atTop
      (nhds ((α : ℝ) / 40)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (α : ℝ) / 40) atTop
      (nhds ((α : ℝ) / 40))).sub (tendsto_const_div_atTop_nhds_zero_nat ((s : ℝ) / 40))
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hq0 : (q : ℝ) ≠ 0 := hq'.ne'
    have h1 := cast_sub_ge (α * q) s
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    have e : ((α : ℝ) / 40 - (s : ℝ) / 40 / q) * (40 * q) = α * q - s := by
      field_simp
    rw [e]
    exact h1
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h2 : ((α * q - s : ℕ) : ℝ) ≤ (α : ℝ) * q := by
      have : α * q - s ≤ α * q := Nat.sub_le _ _
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    have e : (α : ℝ) / 40 * (40 * q) = α * q := by ring
    rw [e]
    exact h2

/-- Lemma 5 (b). -/
theorem lim_b (α s t : ℕ) :
    Tendsto (fun q : ℕ => (1 - (t : ℝ) / (40 * (q : ℝ))) ^ (α * q - s)) atTop
      (nhds (Real.exp (-((t : ℝ) * α) / 40))) := by
  have h1 := lim_a α s
  have h40 : Tendsto (fun q : ℕ => 40 * (q : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun q : ℕ => 40 * (q : ℝ) * Real.log (1 + (-(t : ℝ)) / (40 * (q : ℝ))))
      atTop (nhds (-(t : ℝ))) :=
    (Real.tendsto_mul_log_one_add_div_atTop (-(t : ℝ))).comp h40
  have h3 := (Real.continuous_exp.tendsto _).comp (h1.mul h2)
  have e : (α : ℝ) / 40 * (-(t : ℝ)) = -((t : ℝ) * α) / 40 := by ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop t] with q hq
  have hq1 : (t : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (Nat.cast_nonneg t) hq1
  have h40q : (0 : ℝ) < 40 * q := by positivity
  have h40ne : (40 : ℝ) * q ≠ 0 := h40q.ne'
  have hpos : 0 < 1 - (t : ℝ) / (40 * q) := by
    rw [sub_pos, div_lt_one h40q]
    linarith
  rw [Function.comp_apply]
  conv_rhs => rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
  congr 1
  rw [neg_div, ← sub_eq_add_neg]
  field_simp

/-- Lemma 5 (c). -/
theorem lim_c (α s r : ℕ) :
    Tendsto (fun q : ℕ => (((α * q - s).descFactorial r : ℕ) : ℝ) / (40 * (q : ℝ)) ^ r) atTop
      (nhds (((α : ℝ) / 40) ^ r)) := by
  have hp : Tendsto (fun q : ℕ => ∏ j ∈ range r, ((α * q - (s + j) : ℕ) : ℝ) / (40 * (q : ℝ)))
      atTop (nhds (∏ _j ∈ range r, (α : ℝ) / 40)) :=
    tendsto_finsetProd _ (fun j _ => lim_a α (s + j))
  rw [prod_const, card_range] at hp
  refine hp.congr (fun q => ?_)
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, prod_div_distrib, prod_const, card_range]
  simp only [Nat.sub_sub]

/-- Lemma 5 (d). -/
theorem lim_d (s r : ℕ) :
    Tendsto (fun q : ℕ => (((40 * q - s).descFactorial r : ℕ) : ℝ) / (40 * (q : ℝ)) ^ r) atTop
      (nhds 1) := by
  have h := lim_c 40 s r
  rwa [show ((40 : ℕ) : ℝ) / 40 = 1 by norm_num, one_pow] at h


/-! ## Finite model: positions, classes, mates -/

section Local

variable {n m : ℕ}

def ruleR (I : Fin m → Fin 3 → Fin n × Bool) (b : Fin n → Bool) (v : Fin n) : Bool :=
  if #(univ.filter (fun p : Fin m × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
        ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
     #(univ.filter (fun p : Fin m × Fin 3 => (I p.1 p.2).1 = v ∧
        ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
  then !b v else b v

def mkI (X : Fin m → Fin 3 → Fin n) (S : Fin m → Fin 3 → Bool) : Fin m → Fin 3 → Fin n × Bool :=
  fun j k => (X j k, S j k)

def ocount (r : Fin 3 → Bool) (k : Fin 3) : ℕ := #(univ.filter (fun k' : Fin 3 => k' ≠ k ∧ r k' = true))

lemma ocount_le (r : Fin 3 → Bool) (k : Fin 3) : ocount r k ≤ 2 := by
  revert r k; decide

def rowCls (r : Fin 3 → Bool) (k : Fin 3) : Cls :=
  (r k, ⟨ocount r k, by have := ocount_le r k; omega⟩)

lemma rcls_eq (κ : Fin 3 → Bool) (k : Fin 3) : rcls κ k = rowCls κ k := rfl

def cls (S : Fin m → Fin 3 → Bool) (p : Fin m × Fin 3) : Cls := rowCls (S p.1) p.2

def mIdx (r : Fin 3 → Bool) (k0 : Fin 3) (e : Fin 2) : Fin 3 :=
  if r (if k0 = 2 then 1 else 2) = true ∧ r (if k0 = 0 then 1 else 0) = false then
    (if e = 0 then (if k0 = 2 then 1 else 2) else (if k0 = 0 then 1 else 0))
  else (if e = 0 then (if k0 = 0 then 1 else 0) else (if k0 = 2 then 1 else 2))

lemma mIdx_ne (r : Fin 3 → Bool) (k0 : Fin 3) (e : Fin 2) : mIdx r k0 e ≠ k0 := by
  revert r k0 e; decide

lemma mIdx_inj (r : Fin 3 → Bool) (k0 : Fin 3) : mIdx r k0 0 ≠ mIdx r k0 1 := by
  revert r k0; decide

lemma mIdx_cover (r : Fin 3 → Bool) (k0 k : Fin 3) (h : k ≠ k0) :
    k = mIdx r k0 0 ∨ k = mIdx r k0 1 := by
  revert r k0 k; decide

lemma mIdx_sign (r : Fin 3 → Bool) (k0 : Fin 3) (e : Fin 2) :
    r (mIdx r k0 e) = msign (rowCls r k0) e := by
  revert r k0 e; decide

lemma mIdx_cls (r : Fin 3 → Bool) (k0 : Fin 3) (e : Fin 2) :
    rowCls r (mIdx r k0 e) = mcls (rowCls r k0) e := by
  revert r k0 e; decide

lemma rowCls_10 (r : Fin 3 → Bool) (k0 : Fin 3) :
    rowCls r k0 = (true, 0) ↔ (true = r k0 ∧ ∀ k, k ≠ k0 → true ≠ r k) := by
  revert r k0; decide

lemma rowCls_00 (r : Fin 3 → Bool) (k0 : Fin 3) :
    rowCls r k0 = (false, 0) ↔ (∀ k, true ≠ r k) := by
  revert r k0; decide

def mate (S : Fin m → Fin 3 → Bool) (p : Fin m × Fin 3) (e : Fin 2) : Fin m × Fin 3 :=
  (p.1, mIdx (S p.1) p.2 e)

def bits (b0 b1 : Bool) : Fin 4 := ⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩

lemma fb_bits (b0 b1 : Bool) (e : Fin 2) : fb (bits b0 b1) e = if e = 0 then b0 else b1 := by
  revert b0 b1 e; decide

end Local

/-! ## Labelled configurations and the event `InE` -/

section Config

variable {n m : ℕ} (S : Fin m → Fin 3 → Bool) (j : Fin m) {a : Fin 3 × Cls → ℕ}

abbrev Slot (a : Fin 3 × Cls → ℕ) := Σ g : Fin 3 × Cls, Fin (a g)

/-- positions outside the root clause and outside the clauses of the slots -/
def inR (φ : Slot a → Fin m × Fin 3) (p : Fin m × Fin 3) : Prop :=
  p.1 ≠ j ∧ ∀ s, p.1 ≠ (φ s).1

instance (φ : Slot a → Fin m × Fin 3) (p : Fin m × Fin 3) : Decidable (inR j φ p) := by
  unfold inR; infer_instance

def TreeOK (v : Fin 3 → Fin n) (φ : Slot a → Fin m × Fin 3) (u : Slot a × Fin 2 → Fin n) : Prop :=
  Function.Injective v ∧ (∀ s, cls S (φ s) = s.1.2) ∧ (∀ s, (φ s).1 ≠ j) ∧
  (∀ s s', s ≠ s' → (φ s).1 ≠ (φ s').1) ∧ Function.Injective u ∧ ∀ x k, u x ≠ v k

def InE (v : Fin 3 → Fin n) (φ : Slot a → Fin m × Fin 3) (u : Slot a × Fin 2 → Fin n)
    (cc : Slot a × Fin 2 → ℕ × ℕ) (X : Fin m → Fin 3 → Fin n) : Prop :=
  (∀ k, X j k = v k) ∧ (∀ s, X (φ s).1 (φ s).2 = v s.1.1) ∧
  (∀ s e, X (mate S (φ s) e).1 (mate S (φ s) e).2 = u (s, e)) ∧
  (∀ p, inR j φ p → ∀ k, X p.1 p.2 ≠ v k) ∧
  (∀ x, #(univ.filter (fun p : Fin m × Fin 3 => inR j φ p ∧ cls S p = (false, 0) ∧ X p.1 p.2 = u x)) = (cc x).1 ∧
        #(univ.filter (fun p : Fin m × Fin 3 => inR j φ p ∧ cls S p = (true, 0) ∧ X p.1 p.2 = u x)) = (cc x).2)

def pat (cc : Slot a × Fin 2 → ℕ × ℕ) (s : Slot a) : Fin 4 :=
  bits (flipR (mcls s.1.2 0) (cc (s, 0)).1 (cc (s, 0)).2) (flipR (mcls s.1.2 1) (cc (s, 1)).1 (cc (s, 1)).2)

def mcount (cc : Slot a × Fin 2 → ℕ × ℕ) : Fin 3 → Cls → Fin 4 → ℕ :=
  fun k c f => #(univ.filter (fun i : Fin (a (k, c)) => pat cc ⟨(k, c), i⟩ = f))

variable {S j}

lemma phi_inj {v : Fin 3 → Fin n} {φ : Slot a → Fin m × Fin 3} {u : Slot a × Fin 2 → Fin n}
    (hT : TreeOK S j v φ u) : Function.Injective φ := by
  intro s s' h
  by_contra hne
  exact hT.2.2.2.1 s s' hne (by rw [h])

lemma pos_cases (φ : Slot a → Fin m × Fin 3) (p : Fin m × Fin 3) :
    p.1 = j ∨ (∃ s, p = φ s) ∨ (∃ s e, p = mate S (φ s) e) ∨ inR j φ p := by
  by_cases h1 : p.1 = j
  · exact Or.inl h1
  by_cases h2 : ∃ s, p.1 = (φ s).1
  · obtain ⟨s, hs⟩ := h2
    by_cases h3 : p.2 = (φ s).2
    · exact Or.inr (Or.inl ⟨s, Prod.ext hs h3⟩)
    · rcases mIdx_cover (S (φ s).1) (φ s).2 p.2 h3 with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨s, 0, Prod.ext hs h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨s, 1, Prod.ext hs h⟩))
  · push_neg at h2
    exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

variable {v : Fin 3 → Fin n} {φ : Slot a → Fin m × Fin 3} {u : Slot a × Fin 2 → Fin n}
  {cc : Slot a × Fin 2 → ℕ × ℕ} {X : Fin m → Fin 3 → Fin n}

lemma fib_v (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (k : Fin 3) (p : Fin m × Fin 3) :
    X p.1 p.2 = v k ↔ (p = (j, k) ∨ ∃ s, s.1.1 = k ∧ p = φ s) := by
  constructor
  · intro h
    rcases pos_cases (S := S) (j := j) φ p with h1 | ⟨s, hs⟩ | ⟨s, e, hs⟩ | h1
    · left
      have : X j p.2 = v k := by rw [← h1]; exact h
      rw [hX.1 p.2] at this
      exact Prod.ext h1 (hT.1 this)
    · right
      refine ⟨s, ?_, hs⟩
      have : X (φ s).1 (φ s).2 = v k := by rw [← hs]; exact h
      rw [hX.2.1 s] at this
      exact hT.1 this
    · exfalso
      have : X (mate S (φ s) e).1 (mate S (φ s) e).2 = v k := by rw [← hs]; exact h
      rw [hX.2.2.1 s e] at this
      exact hT.2.2.2.2.2 _ _ this
    · exact absurd h (hX.2.2.2.1 p h1 k)
  · rintro (h | ⟨s, hs, h⟩)
    · rw [h]; exact hX.1 k
    · rw [h, hX.2.1 s, hs]

lemma mate_not_inR (s : Slot a) (e : Fin 2) : ¬ inR j φ (mate S (φ s) e) := by
  intro h; exact h.2 s rfl

lemma fib_u (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (x : Slot a × Fin 2) (p : Fin m × Fin 3) :
    X p.1 p.2 = u x ↔ (p = mate S (φ x.1) x.2 ∨ (inR j φ p ∧ X p.1 p.2 = u x)) := by
  constructor
  · intro h
    rcases pos_cases (S := S) (j := j) φ p with h1 | ⟨s, hs⟩ | ⟨s, e, hs⟩ | h1
    · exfalso
      have : X j p.2 = u x := by rw [← h1]; exact h
      rw [hX.1 p.2] at this
      exact hT.2.2.2.2.2 x p.2 this.symm
    · exfalso
      have : X (φ s).1 (φ s).2 = u x := by rw [← hs]; exact h
      rw [hX.2.1 s] at this
      exact hT.2.2.2.2.2 x _ this.symm
    · left
      have : X (mate S (φ s) e).1 (mate S (φ s) e).2 = u x := by rw [← hs]; exact h
      rw [hX.2.2.1 s e] at this
      have hx := hT.2.2.2.2.1 this
      rw [hs, ← hx]
    · exact Or.inr ⟨h1, h⟩
  · rintro (h | ⟨_, h⟩)
    · rw [h]; exact hX.2.2.1 x.1 x.2
    · exact h

lemma card_filter_eq_and {α : Type*} [Fintype α] [DecidableEq α] (a0 : α) (Q : α → Prop)
    [DecidablePred Q] : #(univ.filter (fun p => p = a0 ∧ Q p)) = if Q a0 then 1 else 0 := by
  split_ifs with hq
  · rw [Finset.card_eq_one]
    refine ⟨a0, ?_⟩
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; subst h; exact ⟨rfl, hq⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨rfl, h⟩
    exact hq h

/-- cardinality of a filter over the fibre of a root variable -/
lemma card_fib_v (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (k : Fin 3)
    (Q : Fin m × Fin 3 → Prop) [DecidablePred Q] :
    #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = v k ∧ Q p)) =
      (if Q (j, k) then 1 else 0) + #(univ.filter (fun s : Slot a => s.1.1 = k ∧ Q (φ s))) := by
  have hφ := phi_inj hT
  have e1 : univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = v k ∧ Q p) =
      (univ.filter (fun p : Fin m × Fin 3 => p = (j, k) ∧ Q p)) ∪
        (univ.filter (fun s : Slot a => s.1.1 = k ∧ Q (φ s))).image φ := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    rw [fib_v hT hX k p]
    constructor
    · rintro ⟨h | ⟨s, hs, h⟩, hq⟩
      · exact Or.inl ⟨h, hq⟩
      · exact Or.inr ⟨s, ⟨hs, h ▸ hq⟩, h.symm⟩
    · rintro (⟨h, hq⟩ | ⟨s, ⟨hs, hq⟩, h⟩)
      · exact ⟨Or.inl h, hq⟩
      · exact ⟨Or.inr ⟨s, hs, h.symm⟩, h ▸ hq⟩
  have hdisj : Disjoint (univ.filter (fun p : Fin m × Fin 3 => p = (j, k) ∧ Q p))
      ((univ.filter (fun s : Slot a => s.1.1 = k ∧ Q (φ s))).image φ) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [mem_filter, mem_univ, true_and, mem_image] at hp hp'
    obtain ⟨s, _, hs⟩ := hp'
    apply hT.2.2.1 s
    rw [hs, hp.1]
  rw [e1, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hφ]
  congr 1
  exact card_filter_eq_and _ _

/-- cardinality of a filter over the fibre of a mate variable -/
lemma card_fib_u (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (x : Slot a × Fin 2)
    (Q : Fin m × Fin 3 → Prop) [DecidablePred Q] :
    #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = u x ∧ Q p)) =
      (if Q (mate S (φ x.1) x.2) then 1 else 0) +
        #(univ.filter (fun p : Fin m × Fin 3 => inR j φ p ∧ Q p ∧ X p.1 p.2 = u x)) := by
  have e1 : univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = u x ∧ Q p) =
      (univ.filter (fun p : Fin m × Fin 3 => p = mate S (φ x.1) x.2 ∧ Q p)) ∪
        univ.filter (fun p : Fin m × Fin 3 => inR j φ p ∧ Q p ∧ X p.1 p.2 = u x) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h, hq⟩
      rcases (fib_u hT hX x p).1 h with h' | ⟨h1, h2⟩
      · exact Or.inl ⟨h', hq⟩
      · exact Or.inr ⟨h1, hq, h2⟩
    · rintro (⟨h, hq⟩ | ⟨h1, hq, h2⟩)
      · exact ⟨(fib_u hT hX x p).2 (Or.inl h), hq⟩
      · exact ⟨h2, hq⟩
  have hdisj : Disjoint (univ.filter (fun p : Fin m × Fin 3 => p = mate S (φ x.1) x.2 ∧ Q p))
      (univ.filter (fun p : Fin m × Fin 3 => inR j φ p ∧ Q p ∧ X p.1 p.2 = u x)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [mem_filter, mem_univ, true_and] at hp hp'
    rw [hp.1] at hp'
    exact mate_not_inR x.1 x.2 hp'.1
  rw [e1, Finset.card_union_of_disjoint hdisj]
  congr 1
  exact card_filter_eq_and _ _

end Config

/-! ## The two rounds on the event `InE` -/

section Rounds

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m} {a : Fin 3 × Cls → ℕ}
  {v : Fin 3 → Fin n} {φ : Slot a → Fin m × Fin 3} {u : Slot a × Fin 2 → Fin n}
  {cc : Slot a × Fin 2 → ℕ × ℕ} {X : Fin m → Fin 3 → Fin n}

lemma rowCls_10' (r : Fin 3 → Bool) (k0 : Fin 3) :
    (true = r k0 ∧ ∀ k, k ≠ k0 → true ≠ r k) ↔ rowCls r k0 = (true, 0) := (rowCls_10 r k0).symm

lemma rowCls_00' (r : Fin 3 → Bool) (k0 : Fin 3) :
    (∀ k, true ≠ r k) ↔ rowCls r k0 = (false, 0) := (rowCls_00 r k0).symm

lemma rule1_eq (w : Fin n) :
    ruleR (mkI X S) (fun _ => true) w =
      !(decide (#(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = w ∧ cls S p = (true, 0))) <
        #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = w ∧ cls S p = (false, 0))))) := by
  unfold ruleR
  have e1 : #(univ.filter (fun p : Fin m × Fin 3 => (mkI X S p.1 p.2).1 = w ∧
      (fun _ => true) (mkI X S p.1 p.2).1 = (mkI X S p.1 p.2).2 ∧
        ∀ k : Fin 3, k ≠ p.2 → (fun _ => true) (mkI X S p.1 k).1 ≠ (mkI X S p.1 k).2)) =
      #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = w ∧ cls S p = (true, 0))) := by
    congr 1
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, mkI, cls]
    rw [← rowCls_10']
  have e2 : #(univ.filter (fun p : Fin m × Fin 3 => (mkI X S p.1 p.2).1 = w ∧
        ∀ k : Fin 3, (fun _ => true) (mkI X S p.1 k).1 ≠ (mkI X S p.1 k).2)) =
      #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = w ∧ cls S p = (false, 0))) := by
    congr 1
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, mkI, cls]
    rw [← rowCls_00' (S p.1) p.2]
  rw [e1, e2]
  split_ifs with h <;> simp [h]

lemma card_slot_fib (g0 : Fin 3 × Cls) : #(univ.filter (fun s : Slot a => s.1 = g0)) = a g0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  rw [Finset.sum_eq_single g0]
  · simp
  · intro g _ hg; simp [hg]
  · simp

lemma sum_mcount (k : Fin 3) (c : Cls) : ∑ f, mcount (a := a) cc k c f = a (k, c) := by
  unfold mcount
  rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ _)]
  simp

lemma flipR_eq (δ : Cls) (x y : ℕ) :
    flipR δ x y = decide ((if δ = (true, 0) then 1 else 0) + y < (if δ = (false, 0) then 1 else 0) + x) := by
  unfold flipR
  apply decide_eq_decide.mpr
  omega

lemma b1_v (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (k : Fin 3) :
    ruleR (mkI X S) (fun _ => true) (v k) =
      !(flipR (rcls (S j) k) (∑ f, mcount cc k (false, 0) f) (∑ f, mcount cc k (true, 0) f)) := by
  rw [rule1_eq, card_fib_v hT hX k (fun p => cls S p = (true, 0)),
    card_fib_v hT hX k (fun p => cls S p = (false, 0)), sum_mcount, sum_mcount]
  have e : ∀ c : Cls, #(univ.filter (fun s : Slot a => s.1.1 = k ∧ cls S (φ s) = c)) = a (k, c) := by
    intro c
    rw [← card_slot_fib (a := a) (k, c)]
    congr 1
    apply Finset.filter_congr
    intro s _
    rw [hT.2.1 s]
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
  rw [e, e, flipR_eq]
  rfl

lemma cls_mate (hT : TreeOK S j v φ u) (s : Slot a) (e : Fin 2) :
    cls S (mate S (φ s) e) = mcls s.1.2 e := by
  unfold cls mate
  rw [mIdx_cls]
  congr 1
  exact hT.2.1 s

lemma b1_u (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (x : Slot a × Fin 2) :
    ruleR (mkI X S) (fun _ => true) (u x) = !(flipR (mcls x.1.1.2 x.2) (cc x).1 (cc x).2) := by
  rw [rule1_eq, card_fib_u hT hX x (fun p => cls S p = (true, 0)),
    card_fib_u hT hX x (fun p => cls S p = (false, 0)), (hX.2.2.2.2 x).1, (hX.2.2.2.2 x).2,
    cls_mate hT, flipR_eq]

lemma b1_u' (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (s : Slot a) (e : Fin 2) :
    ruleR (mkI X S) (fun _ => true) (u (s, e)) = !(fb (pat cc s) e) := by
  rw [b1_u hT hX (s, e)]
  unfold pat
  rw [fb_bits]
  fin_cases e <;> rfl

lemma forall_ne_mIdx (r : Fin 3 → Bool) (k0 : Fin 3) (P : Fin 3 → Prop) :
    (∀ k, k ≠ k0 → P k) ↔ (P (mIdx r k0 0) ∧ P (mIdx r k0 1)) := by
  constructor
  · intro h; exact ⟨h _ (mIdx_ne r k0 0), h _ (mIdx_ne r k0 1)⟩
  · intro h k hk
    rcases mIdx_cover r k0 k hk with e | e <;> rw [e]
    · exact h.1
    · exact h.2

lemma card_slot_split (k : Fin 3) (P : Cls → Fin 4 → Prop) [∀ c f, Decidable (P c f)] :
    #(univ.filter (fun s : Slot a => s.1.1 = k ∧ P s.1.2 (pat cc s))) =
      ∑ c, ∑ f, if P c f then mcount cc k c f else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl
    intro c _
    simp only [true_and]
    unfold mcount
    rw [← Finset.sum_fiberwise (univ : Finset (Fin (a (k, c)))) (fun i => pat cc ⟨(k, c), i⟩)]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs with hP
    · rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [if_pos (by rw [hi]; exact hP)]
    · apply Finset.sum_eq_zero
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [if_neg (by rw [hi]; exact hP)]
  · intro k' _ hk'
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨h, _⟩
    exact hk' h
  · intro h; exact absurd (Finset.mem_univ k) h

lemma beq_true_iff' (x y : Bool) : x = y ↔ (x == y) = true := by revert x y; decide
lemma beq_false_iff' (x y : Bool) : x ≠ y ↔ (x == y) = false := by revert x y; decide

end Rounds

/-! ## Round two and locality -/

section Locality

def tb1 (κ : Fin 3 → Bool) (m : Fin 3 → Cls → Fin 4 → ℕ) (k : Fin 3) : Bool :=
  !(flipR (rcls κ k) (∑ f, m k (false, 0) f) (∑ f, m k (true, 0) f))

def tb2 (κ : Fin 3 → Bool) (m : Fin 3 → Cls → Fin 4 → ℕ) (k : Fin 3) : Bool :=
  if (∑ c, ∑ f, if (tb1 κ m k == c.1) = true ∧ ((!(fb f 0)) == msign c 0) = false ∧
        ((!(fb f 1)) == msign c 1) = false then m k c f else 0) +
      (if (tb1 κ m k == κ k) = true ∧ ∀ k', k' ≠ k → (tb1 κ m k' == κ k') = false then 1 else 0) <
     (∑ c, ∑ f, if (tb1 κ m k == c.1) = false ∧ ((!(fb f 0)) == msign c 0) = false ∧
        ((!(fb f 1)) == msign c 1) = false then m k c f else 0) +
      (if ∀ k', (tb1 κ m k' == κ k') = false then 1 else 0)
  then !tb1 κ m k else tb1 κ m k

lemma openTree_iff (κ : Fin 3 → Bool) (m : Fin 3 → Cls → Fin 4 → ℕ) :
    openTree κ m ↔ ∀ k, tb2 κ m k ≠ κ k := Iff.rfl

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m} {a : Fin 3 × Cls → ℕ}
  {v : Fin 3 → Fin n} {φ : Slot a → Fin m × Fin 3} {u : Slot a × Fin 2 → Fin n}
  {cc : Slot a × Fin 2 → ℕ × ℕ} {X : Fin m → Fin 3 → Fin n}

lemma S_phi (hT : TreeOK S j v φ u) (s : Slot a) : S (φ s).1 (φ s).2 = s.1.2.1 := by
  have := hT.2.1 s
  unfold cls rowCls at this
  rw [← this]

lemma S_mate (hT : TreeOK S j v φ u) (s : Slot a) (e : Fin 2) :
    S (φ s).1 (mIdx (S (φ s).1) (φ s).2 e) = msign s.1.2 e := by
  rw [mIdx_sign (S (φ s).1) (φ s).2 e]
  congr 1
  exact hT.2.1 s

lemma round2 (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (b : Fin n → Bool)
    (hb : ∀ s e, b (u (s, e)) = !(fb (pat cc s) e)) (k : Fin 3) :
    ruleR (mkI X S) b (v k) =
      if (∑ c, ∑ f, if b (v k) = c.1 ∧ (!(fb f 0)) ≠ msign c 0 ∧ (!(fb f 1)) ≠ msign c 1
            then mcount cc k c f else 0) +
          (if b (v k) = S j k ∧ ∀ k', k' ≠ k → b (v k') ≠ S j k' then 1 else 0) <
        (∑ c, ∑ f, if b (v k) ≠ c.1 ∧ (!(fb f 0)) ≠ msign c 0 ∧ (!(fb f 1)) ≠ msign c 1
            then mcount cc k c f else 0) +
          (if ∀ k', b (v k') ≠ S j k' then 1 else 0)
      then !b (v k) else b (v k) := by
  unfold ruleR
  have e1 : #(univ.filter (fun p : Fin m × Fin 3 => (mkI X S p.1 p.2).1 = v k ∧
      b (mkI X S p.1 p.2).1 = (mkI X S p.1 p.2).2 ∧
        ∀ k' : Fin 3, k' ≠ p.2 → b (mkI X S p.1 k').1 ≠ (mkI X S p.1 k').2)) =
      #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = v k ∧
        (b (X p.1 p.2) = S p.1 p.2 ∧ ∀ k' : Fin 3, k' ≠ p.2 → b (X p.1 k') ≠ S p.1 k'))) := by
    congr 1
  have e2 : #(univ.filter (fun p : Fin m × Fin 3 => (mkI X S p.1 p.2).1 = v k ∧
        ∀ k' : Fin 3, b (mkI X S p.1 k').1 ≠ (mkI X S p.1 k').2)) =
      #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = v k ∧
        (∀ k' : Fin 3, b (X p.1 k') ≠ S p.1 k'))) := by
    congr 1
  rw [e1, e2, card_fib_v hT hX k (fun p => b (X p.1 p.2) = S p.1 p.2 ∧
      ∀ k' : Fin 3, k' ≠ p.2 → b (X p.1 k') ≠ S p.1 k'),
    card_fib_v hT hX k (fun p => ∀ k' : Fin 3, b (X p.1 k') ≠ S p.1 k')]
  have ec : #(univ.filter (fun s : Slot a => s.1.1 = k ∧
      (b (X (φ s).1 (φ s).2) = S (φ s).1 (φ s).2 ∧
        ∀ k' : Fin 3, k' ≠ (φ s).2 → b (X (φ s).1 k') ≠ S (φ s).1 k'))) =
      ∑ c, ∑ f, if b (v k) = c.1 ∧ (!(fb f 0)) ≠ msign c 0 ∧ (!(fb f 1)) ≠ msign c 1
            then mcount cc k c f else 0 := by
    rw [← card_slot_split (a := a) (cc := cc) k
      (fun c f => b (v k) = c.1 ∧ (!(fb f 0)) ≠ msign c 0 ∧ (!(fb f 1)) ≠ msign c 1)]
    congr 1
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨hk, h1, h2⟩
      refine ⟨hk, ?_⟩
      rw [forall_ne_mIdx (S (φ s).1)] at h2
      have m0 := hX.2.2.1 s 0
      have m1 := hX.2.2.1 s 1
      simp only [mate] at m0 m1
      rw [m0, m1, hb, hb, S_mate hT, S_mate hT] at h2
      rw [hX.2.1 s, hk, S_phi hT] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨hk, h1, h2⟩
      refine ⟨hk, ?_, ?_⟩
      · rw [hX.2.1 s, hk, S_phi hT]; exact h1
      · rw [forall_ne_mIdx (S (φ s).1)]
        have m0 := hX.2.2.1 s 0
        have m1 := hX.2.2.1 s 1
        simp only [mate] at m0 m1
        rw [m0, m1, hb, hb, S_mate hT, S_mate hT]
        exact h2
  have eu : #(univ.filter (fun s : Slot a => s.1.1 = k ∧
      (∀ k' : Fin 3, b (X (φ s).1 k') ≠ S (φ s).1 k'))) =
      ∑ c, ∑ f, if b (v k) ≠ c.1 ∧ (!(fb f 0)) ≠ msign c 0 ∧ (!(fb f 1)) ≠ msign c 1
            then mcount cc k c f else 0 := by
    rw [← card_slot_split (a := a) (cc := cc) k
      (fun c f => b (v k) ≠ c.1 ∧ (!(fb f 0)) ≠ msign c 0 ∧ (!(fb f 1)) ≠ msign c 1)]
    congr 1
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and]
    have hsplit : (∀ k' : Fin 3, b (X (φ s).1 k') ≠ S (φ s).1 k') ↔
        (b (X (φ s).1 (φ s).2) ≠ S (φ s).1 (φ s).2 ∧
          ∀ k' : Fin 3, k' ≠ (φ s).2 → b (X (φ s).1 k') ≠ S (φ s).1 k') := by
      constructor
      · intro h; exact ⟨h _, fun k' _ => h k'⟩
      · intro h k'
        by_cases hk : k' = (φ s).2
        · rw [hk]; exact h.1
        · exact h.2 k' hk
    rw [hsplit, forall_ne_mIdx (S (φ s).1)]
    have m0 := hX.2.2.1 s 0
    have m1 := hX.2.2.1 s 1
    simp only [mate] at m0 m1
    rw [m0, m1, hb, hb, S_mate hT, S_mate hT, hX.2.1 s, S_phi hT]
    obtain ⟨⟨k0, c⟩, i⟩ := s
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  rw [ec, eu]
  simp only [hX.1]
  simp only [Nat.add_comm]

theorem locality (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) :
    (∀ k : Fin 3, ruleR (mkI X S) (ruleR (mkI X S) (fun _ => true)) (mkI X S j k).1 ≠ (mkI X S j k).2) ↔
      openTree (S j) (mcount cc) := by
  rw [openTree_iff]
  apply forall_congr'
  intro k
  have hk : (mkI X S j k).1 = v k := hX.1 k
  have hs : (mkI X S j k).2 = S j k := rfl
  rw [hk, hs, round2 hT hX _ (b1_u' hT hX) k]
  simp only [b1_v hT hX, tb2, tb1, beq_iff_eq, beq_eq_false_iff_ne]

end Locality

/-! ## Double counting: labelled configurations give a lower bound for the satisfied clauses -/

section DoubleCount

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m} {a : Fin 3 × Cls → ℕ}

instance instDecTreeOK (S : Fin m → Fin 3 → Bool) (j : Fin m) (v : Fin 3 → Fin n)
    (φ : Slot a → Fin m × Fin 3) (u : Slot a × Fin 2 → Fin n) : Decidable (TreeOK S j v φ u) := by
  unfold TreeOK; infer_instance

instance instDecInE (S : Fin m → Fin 3 → Bool) (j : Fin m) (v : Fin 3 → Fin n)
    (φ : Slot a → Fin m × Fin 3) (u : Slot a × Fin 2 → Fin n) (cc : Slot a × Fin 2 → ℕ × ℕ)
    (X : Fin m → Fin 3 → Fin n) : Decidable (InE S j v φ u cc X) := by
  unfold InE; infer_instance

abbrev Idx (n m : ℕ) (a : Fin 3 × Cls → ℕ) :=
  (Fin 3 → Fin n) × (Slot a → Fin m × Fin 3) × (Slot a × Fin 2 → Fin n) × (Slot a × Fin 2 → Fin 41 × Fin 41)

def ccN (cc : Slot a × Fin 2 → Fin 41 × Fin 41) : Slot a × Fin 2 → ℕ × ℕ :=
  fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ))

lemma shape_of_InE {v : Fin 3 → Fin n} {φ : Slot a → Fin m × Fin 3} {u : Slot a × Fin 2 → Fin n}
    {cc : Slot a × Fin 2 → ℕ × ℕ} {X : Fin m → Fin 3 → Fin n}
    (hT : TreeOK S j v φ u) (hX : InE S j v φ u cc X) (g : Fin 3 × Cls) :
    #(univ.filter (fun p : Fin m × Fin 3 => p.1 ≠ j ∧ X p.1 p.2 = X j g.1 ∧ cls S p = g.2)) = a g := by
  have e1 : #(univ.filter (fun p : Fin m × Fin 3 => p.1 ≠ j ∧ X p.1 p.2 = X j g.1 ∧ cls S p = g.2)) =
      #(univ.filter (fun p : Fin m × Fin 3 => X p.1 p.2 = v g.1 ∧ (p.1 ≠ j ∧ cls S p = g.2))) := by
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, hX.1 g.1]
    tauto
  rw [e1, card_fib_v hT hX g.1 (fun p => p.1 ≠ j ∧ cls S p = g.2)]
  rw [if_neg (by simp), zero_add, ← card_slot_fib (a := a) g]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  rw [hT.2.1 s]
  constructor
  · rintro ⟨h1, _, h3⟩; exact Prod.ext h1 h3
  · intro h; rw [h]; exact ⟨rfl, hT.2.2.1 s, rfl⟩

/-- the configurations containing a fixed `X` are at most `∏ a!` -/
lemma per_X (X : Fin m → Fin 3 → Fin n) :
    #(univ.filter (fun idx : Idx n m a => TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧
      InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) ≤ ∏ g, (a g).factorial := by
  set F := univ.filter (fun idx : Idx n m a => TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧
      InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X) with hF
  rcases F.eq_empty_or_nonempty with h | ⟨idx0, h0⟩
  · rw [h]; simp
  have h0' := (Finset.mem_filter.mp h0).2
  let T : Fin 3 × Cls → Finset (Fin m × Fin 3) := fun g =>
    univ.filter (fun p : Fin m × Fin 3 => p.1 ≠ j ∧ X p.1 p.2 = X j g.1 ∧ cls S p = g.2)
  have hTc : ∀ g, #(T g) = a g := fun g => shape_of_InE h0'.1 h0'.2 g
  refine le_trans ?_ (card_inj_sigma_le a T hTc)
  apply Finset.card_le_card_of_injOn (fun idx => idx.2.1)
  · intro idx hidx
    have hi := (Finset.mem_filter.mp hidx).2
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, phi_inj hi.1, fun s => ?_⟩
    simp only [T, mem_filter, mem_univ, true_and]
    refine ⟨hi.1.2.2.1 s, ?_, hi.1.2.1 s⟩
    rw [hi.2.2.1 s, hi.2.1 s.1.1]
  · intro idx hidx idx' hidx' heq
    have hi := (Finset.mem_filter.mp hidx).2
    have hi' := (Finset.mem_filter.mp hidx').2
    simp only at heq
    obtain ⟨v, φ, u, cc⟩ := idx
    obtain ⟨v', φ', u', cc'⟩ := idx'
    simp only at heq hi hi'
    subst heq
    have hv : v = v' := by funext k; rw [← hi.2.1 k, ← hi'.2.1 k]
    have hu : u = u' := by
      funext x; rw [← hi.2.2.2.1 x.1 x.2, ← hi'.2.2.2.1 x.1 x.2]
    subst hv; subst hu
    have hc : cc = cc' := by
      funext x
      have h1 := (hi.2.2.2.2.2 x).1
      have h2 := (hi.2.2.2.2.2 x).2
      have h1' := (hi'.2.2.2.2.2 x).1
      have h2' := (hi'.2.2.2.2.2 x).2
      simp only [ccN] at h1 h2 h1' h2'
      exact Prod.ext (Fin.ext (h1.symm.trans h1')) (Fin.ext (h2.symm.trans h2'))
    rw [hc]

/-- Summed over the shapes, the labelled configurations with a satisfied root clause count at
most the formulas with a satisfied root clause. -/
theorem double_count (A : Finset (Fin 3 × Cls → Fin 161)) :
    ∑ b ∈ A, ((∏ g, ((b g : ℕ).factorial : ℝ))⁻¹ *
      ∑ idx : Idx n m (fun g => (b g : ℕ)),
        if TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧ ¬ openTree (S j) (mcount (ccN idx.2.2.2)) then
          (#(univ.filter (fun X : Fin m → Fin 3 → Fin n =>
            InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) : ℝ) else 0) ≤
      (#(univ.filter (fun X : Fin m → Fin 3 → Fin n =>
        ¬ ∀ k : Fin 3, ruleR (mkI X S) (ruleR (mkI X S) (fun _ => true)) (mkI X S j k).1 ≠
          (mkI X S j k).2)) : ℝ) := by
  -- swap the sums
  have hswap : ∀ b : Fin 3 × Cls → Fin 161,
      (∑ idx : Idx n m (fun g => (b g : ℕ)),
        if TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧ ¬ openTree (S j) (mcount (ccN idx.2.2.2)) then
          (#(univ.filter (fun X : Fin m → Fin 3 → Fin n =>
            InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) : ℝ) else 0) =
      ∑ X : Fin m → Fin 3 → Fin n, (#(univ.filter (fun idx : Idx n m (fun g => (b g : ℕ)) =>
        (TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧ ¬ openTree (S j) (mcount (ccN idx.2.2.2))) ∧
          InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) : ℝ) := by
    intro b
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro idx _
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro X _
      by_cases hx : InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X <;> simp [h, hx]
    · symm
      apply Finset.sum_eq_zero
      intro X _
      simp [h]
  simp only [hswap, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_le_sum
  intro X _
  -- for fixed X at most one shape contributes, with weight at most 1
  set f : (Fin 3 × Cls → Fin 161) → ℝ := fun b =>
    (∏ g, ((b g : ℕ).factorial : ℝ))⁻¹ *
      (#(univ.filter (fun idx : Idx n m (fun g => (b g : ℕ)) =>
        (TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧ ¬ openTree (S j) (mcount (ccN idx.2.2.2))) ∧
          InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) : ℝ) with hf
  have hf' : ∀ b, (∏ g, ((b g : ℕ).factorial : ℝ))⁻¹ *
      (∑ idx : Idx n m (fun g => (b g : ℕ)), if (TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧
        ¬ openTree (S j) (mcount (ccN idx.2.2.2))) ∧
          InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X then (1 : ℝ) else 0) = f b := by
    intro b
    simp only [hf, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [hf']
  have hf_le : ∀ b, f b ≤ 1 := by
    intro b
    simp only [hf]
    have hpos : (0 : ℝ) < ∏ g, ((b g : ℕ).factorial : ℝ) :=
      Finset.prod_pos (fun g _ => by exact_mod_cast Nat.factorial_pos _)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    have := per_X (S := S) (j := j) (a := fun g => (b g : ℕ)) X
    have h2 : #(univ.filter (fun idx : Idx n m (fun g => (b g : ℕ)) =>
        (TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧ ¬ openTree (S j) (mcount (ccN idx.2.2.2))) ∧
          InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) ≤ ∏ g, ((b g : ℕ)).factorial := by
      refine le_trans (Finset.card_le_card ?_) this
      intro idx hidx
      simp only [mem_filter, mem_univ, true_and] at hidx ⊢
      exact ⟨hidx.1.1, hidx.2⟩
    exact_mod_cast h2
  have hf_nz : ∀ b, f b ≠ 0 → (∀ g, (b g : ℕ) = #(univ.filter (fun p : Fin m × Fin 3 =>
      p.1 ≠ j ∧ X p.1 p.2 = X j g.1 ∧ cls S p = g.2))) ∧
      ¬ ∀ k : Fin 3, ruleR (mkI X S) (ruleR (mkI X S) (fun _ => true)) (mkI X S j k).1 ≠
          (mkI X S j k).2 := by
    intro b hb
    have hne : (univ.filter (fun idx : Idx n m (fun g => (b g : ℕ)) =>
        (TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧ ¬ openTree (S j) (mcount (ccN idx.2.2.2))) ∧
          InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hb
      simp only [hf, he, Finset.card_empty, Nat.cast_zero, mul_zero]
    obtain ⟨idx, hidx⟩ := hne
    have hi := (Finset.mem_filter.mp hidx).2
    refine ⟨fun g => (shape_of_InE hi.1.1 hi.2 g).symm, ?_⟩
    rw [locality hi.1.1 hi.2]
    exact hi.1.2
  by_cases hex : ∃ b ∈ A, f b ≠ 0
  · obtain ⟨b0, hb0A, hb0⟩ := hex
    obtain ⟨hs0, hopen⟩ := hf_nz b0 hb0
    rw [Finset.sum_eq_single_of_mem b0 hb0A]
    · rw [if_pos hopen]; exact hf_le b0
    · intro b _ hb
      by_contra hfb
      obtain ⟨hs, _⟩ := hf_nz b hfb
      apply hb
      funext g
      exact Fin.ext ((hs g).trans (hs0 g).symm)
  · push_neg at hex
    rw [Finset.sum_eq_zero hex]
    split_ifs <;> norm_num

end DoubleCount

/-! ## Lower bound for the number of formulas in a configuration event -/

section CountE

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m} {a : Fin 3 × Cls → ℕ}
  {v : Fin 3 → Fin n} {φ : Slot a → Fin m × Fin 3} {u : Slot a × Fin 2 → Fin n}

lemma eq_of_row (hT : TreeOK S j v φ u) {s s' : Slot a} (h : (φ s).1 = (φ s').1) : s = s' := by
  by_contra hne; exact hT.2.2.2.1 s s' hne h

lemma phi_ne_mate (hT : TreeOK S j v φ u) (s s' : Slot a) (e : Fin 2) : φ s ≠ mate S (φ s') e := by
  intro h
  have hr0 : (φ s).1 = (mate S (φ s') e).1 := congrArg Prod.fst h
  have hr : (φ s).1 = (φ s').1 := hr0
  have hs : s = s' := eq_of_row hT hr
  subst hs
  exact mIdx_ne (S (φ s).1) (φ s).2 e (congrArg Prod.snd h).symm

lemma mate_inj (hT : TreeOK S j v φ u) {x y : Slot a × Fin 2}
    (h : mate S (φ x.1) x.2 = mate S (φ y.1) y.2) : x = y := by
  obtain ⟨s, e⟩ := x
  obtain ⟨s', e'⟩ := y
  have hr0 : (mate S (φ s) e).1 = (mate S (φ s') e').1 := congrArg Prod.fst h
  have hr : (φ s).1 = (φ s').1 := hr0
  have hs : s = s' := eq_of_row hT hr
  subst hs
  have h2 : mIdx (S (φ s).1) (φ s).2 e = mIdx (S (φ s).1) (φ s).2 e' := congrArg Prod.snd h
  have he : e = e' := by
    have h01 := mIdx_inj (S (φ s).1) (φ s).2
    fin_cases e <;> fin_cases e'
    · rfl
    · exact absurd h2 h01
    · exact absurd h2.symm h01
    · rfl
  rw [he]

/-- a fixed assignment of the tree positions -/
noncomputable def fixVal (S : Fin m → Fin 3 → Bool) (j : Fin m) (v : Fin 3 → Fin n)
    (φ : Slot a → Fin m × Fin 3) (u : Slot a × Fin 2 → Fin n) (p : Fin m × Fin 3) : Fin n :=
  if p.1 = j then v p.2 else
  if h : ∃ s, φ s = p then v h.choose.1.1 else
  if h' : ∃ x : Slot a × Fin 2, mate S (φ x.1) x.2 = p then u h'.choose else v 0

lemma fix_root (k : Fin 3) : fixVal S j v φ u (j, k) = v k := by
  unfold fixVal
  rw [if_pos rfl]

lemma fix_phi (hT : TreeOK S j v φ u) (s : Slot a) : fixVal S j v φ u (φ s) = v s.1.1 := by
  have h0 : ∃ s', φ s' = φ s := ⟨s, rfl⟩
  unfold fixVal
  have hc : h0.choose = s := phi_inj hT h0.choose_spec
  rw [if_neg (hT.2.2.1 s), dif_pos h0, hc]

lemma fix_mate (hT : TreeOK S j v φ u) (s : Slot a) (e : Fin 2) :
    fixVal S j v φ u (mate S (φ s) e) = u (s, e) := by
  have h1 : ¬ ∃ s', φ s' = mate S (φ s) e := by
    rintro ⟨s', h⟩; exact phi_ne_mate hT s' s e h
  have h2 : ∃ x : Slot a × Fin 2, mate S (φ x.1) x.2 = mate S (φ s) e := ⟨(s, e), rfl⟩
  have hr : (mate S (φ s) e).1 ≠ j := hT.2.2.1 s
  unfold fixVal
  have hc : h2.choose = (s, e) := mate_inj hT h2.choose_spec
  rw [if_neg hr, dif_neg h1, dif_pos h2, hc]

lemma card_sub {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (r : α → Prop)
    [DecidablePred r] :
    #(univ.filter (fun d : {p // P p} => r d.1)) = #(univ.filter (fun p => P p ∧ r p)) := by
  rw [← Finset.card_map (Function.Embedding.subtype P)]
  congr 1
  ext p
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨d.2, hd⟩
  · rintro ⟨hp, hr⟩; exact ⟨⟨p, hp⟩, hr, rfl⟩

variable (S j φ) in
abbrev D0 := {p : Fin m × Fin 3 // inR j φ p ∧ cls S p = (false, 0)}
variable (S j φ) in
abbrev D1 := {p : Fin m × Fin 3 // inR j φ p ∧ cls S p = (true, 0)}
variable (S j φ) in
abbrev D2 := {p : Fin m × Fin 3 // inR j φ p ∧ cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0)}

/-- glue the three parts of the free positions to the fixed tree positions -/
noncomputable def glue (Z0 : D0 S j φ → Fin n) (Z1 : D1 S j φ → Fin n) (Z2 : D2 S j φ → Fin n)
    (p : Fin m × Fin 3) : Fin n :=
  if h : inR j φ p then
    (if h0 : cls S p = (false, 0) then Z0 ⟨p, h, h0⟩
     else if h1 : cls S p = (true, 0) then Z1 ⟨p, h, h1⟩ else Z2 ⟨p, h, h0, h1⟩)
  else fixVal S j v φ u p

variable {Z0 : D0 S j φ → Fin n} {Z1 : D1 S j φ → Fin n} {Z2 : D2 S j φ → Fin n}

lemma glue_out (p : Fin m × Fin 3) (h : ¬ inR j φ p) :
    glue (v := v) (u := u) Z0 Z1 Z2 p = fixVal S j v φ u p := by
  unfold glue; rw [dif_neg h]

lemma glue_0 (d : D0 S j φ) : glue (v := v) (u := u) Z0 Z1 Z2 d.1 = Z0 d := by
  unfold glue; rw [dif_pos d.2.1, dif_pos d.2.2]

lemma glue_1 (d : D1 S j φ) : glue (v := v) (u := u) Z0 Z1 Z2 d.1 = Z1 d := by
  have h0 : cls S d.1 ≠ (false, 0) := by rw [d.2.2]; decide
  unfold glue; rw [dif_pos d.2.1, dif_neg h0, dif_pos d.2.2]

lemma glue_2 (d : D2 S j φ) : glue (v := v) (u := u) Z0 Z1 Z2 d.1 = Z2 d := by
  unfold glue; rw [dif_pos d.2.1, dif_neg d.2.2.1, dif_neg d.2.2.2]


lemma glue_InE (hT : TreeOK S j v φ u) {cc : Slot a × Fin 2 → ℕ × ℕ}
    (h0v : ∀ d, Z0 d ∉ univ.image v) (h0c : ∀ x, #(univ.filter (fun d => Z0 d = u x)) = (cc x).1)
    (h1v : ∀ d, Z1 d ∉ univ.image v) (h1c : ∀ x, #(univ.filter (fun d => Z1 d = u x)) = (cc x).2)
    (h2v : ∀ d, Z2 d ∉ univ.image v) :
    InE S j v φ u cc (fun r k => glue (v := v) (u := u) Z0 Z1 Z2 (r, k)) := by
  refine ⟨fun k => ?_, fun s => ?_, fun s e => ?_, fun p hp k => ?_, fun x => ⟨?_, ?_⟩⟩
  · show glue (v := v) (u := u) Z0 Z1 Z2 (j, k) = v k
    rw [glue_out (j, k) (fun h => h.1 rfl), fix_root]
  · show glue (v := v) (u := u) Z0 Z1 Z2 (φ s) = v s.1.1
    rw [glue_out (φ s) (fun h => h.2 s rfl), fix_phi hT]
  · show glue (v := v) (u := u) Z0 Z1 Z2 (mate S (φ s) e) = u (s, e)
    rw [glue_out (mate S (φ s) e) (mate_not_inR s e), fix_mate hT]
  · show glue (v := v) (u := u) Z0 Z1 Z2 p ≠ v k
    intro hk
    have hmem : v k ∈ univ.image v := mem_image.mpr ⟨k, mem_univ _, rfl⟩
    by_cases c0 : cls S p = (false, 0)
    · apply h0v ⟨p, hp, c0⟩
      rw [← glue_0 (v := v) (u := u) (Z0 := Z0) (Z1 := Z1) (Z2 := Z2) ⟨p, hp, c0⟩]
      exact hk ▸ hmem
    by_cases c1 : cls S p = (true, 0)
    · apply h1v ⟨p, hp, c1⟩
      rw [← glue_1 (v := v) (u := u) (Z0 := Z0) (Z1 := Z1) (Z2 := Z2) ⟨p, hp, c1⟩]
      exact hk ▸ hmem
    · apply h2v ⟨p, hp, c0, c1⟩
      rw [← glue_2 (v := v) (u := u) (Z0 := Z0) (Z1 := Z1) (Z2 := Z2) ⟨p, hp, c0, c1⟩]
      exact hk ▸ hmem
  · rw [← h0c x]
    calc #(univ.filter (fun p : Fin m × Fin 3 => inR j φ p ∧ cls S p = (false, 0) ∧
            glue (v := v) (u := u) Z0 Z1 Z2 (p.1, p.2) = u x))
        = #(univ.filter (fun p : Fin m × Fin 3 => (inR j φ p ∧ cls S p = (false, 0)) ∧
            glue (v := v) (u := u) Z0 Z1 Z2 p = u x)) := by
          congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; exact and_assoc.symm
      _ = #(univ.filter (fun d : D0 S j φ => glue (v := v) (u := u) Z0 Z1 Z2 d.1 = u x)) :=
          (card_sub _ _).symm
      _ = #(univ.filter (fun d => Z0 d = u x)) := by
          congr 1; ext d; simp only [mem_filter, mem_univ, true_and, glue_0]
  · rw [← h1c x]
    calc #(univ.filter (fun p : Fin m × Fin 3 => inR j φ p ∧ cls S p = (true, 0) ∧
            glue (v := v) (u := u) Z0 Z1 Z2 (p.1, p.2) = u x))
        = #(univ.filter (fun p : Fin m × Fin 3 => (inR j φ p ∧ cls S p = (true, 0)) ∧
            glue (v := v) (u := u) Z0 Z1 Z2 p = u x)) := by
          congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; exact and_assoc.symm
      _ = #(univ.filter (fun d : D1 S j φ => glue (v := v) (u := u) Z0 Z1 Z2 d.1 = u x)) :=
          (card_sub _ _).symm
      _ = #(univ.filter (fun d => Z1 d = u x)) := by
          congr 1; ext d; simp only [mem_filter, mem_univ, true_and, glue_1]

theorem card_E_ge (hT : TreeOK S j v φ u) (cc : Slot a × Fin 2 → ℕ × ℕ) :
    #(univ.filter (fun Z : D0 S j φ → Fin n => (∀ d, Z d ∉ univ.image v) ∧
        ∀ x, #(univ.filter (fun d => Z d = u x)) = (cc x).1)) *
      #(univ.filter (fun Z : D1 S j φ → Fin n => (∀ d, Z d ∉ univ.image v) ∧
        ∀ x, #(univ.filter (fun d => Z d = u x)) = (cc x).2)) *
      #(univ.filter (fun Z : D2 S j φ → Fin n => ∀ d, Z d ∉ univ.image v)) ≤
    #(univ.filter (fun X : Fin m → Fin 3 → Fin n => InE S j v φ u cc X)) := by
  rw [← card_product, ← card_product]
  apply Finset.card_le_card_of_injOn
    (fun z => fun r k => glue (v := v) (u := u) z.1.1 z.1.2 z.2 (r, k))
  · intro z hz
    obtain ⟨⟨Z0, Z1⟩, Z2⟩ := z
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_filter, mem_univ,
      true_and] at hz
    apply Finset.mem_filter.mpr
    exact ⟨mem_univ _, glue_InE hT hz.1.1.1 hz.1.1.2 hz.1.2.1 hz.1.2.2 hz.2⟩
  · intro z _ z' _ h
    obtain ⟨⟨Z0, Z1⟩, Z2⟩ := z
    obtain ⟨⟨Z0', Z1'⟩, Z2'⟩ := z'
    have hp : ∀ p : Fin m × Fin 3, glue (v := v) (u := u) Z0 Z1 Z2 p =
        glue (v := v) (u := u) Z0' Z1' Z2' p := fun p => congrFun (congrFun h p.1) p.2
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext d; have := hp d.1; rwa [glue_0, glue_0] at this
    · funext d; have := hp d.1; rwa [glue_1, glue_1] at this
    · funext d; have := hp d.1; rwa [glue_2, glue_2] at this

end CountE

/-! ## Counting lemmas for the event bound -/

section CountE2

lemma card_fibre_avoid_ge {D V ι : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (B : Finset V) (u : ι → V) (hu : Function.Injective u)
    (huB : ∀ i, u i ∉ B) (t : ι → ℕ) :
    (Fintype.card D).descFactorial (∑ i, t i) *
        (Fintype.card V - #B - Fintype.card ι) ^ (Fintype.card D - ∑ i, t i) ≤
      #(univ.filter (fun Y : D → V => (∀ d, Y d ∉ B) ∧
        ∀ i, #(univ.filter (fun d => Y d = u i)) = t i)) * ∏ i, (t i).factorial := by
  by_cases ht : ∑ i, t i ≤ Fintype.card D
  swap
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), zero_mul]; exact Nat.zero_le _
  set e := (Fintype.equivFin ι).symm with he
  have hs : ∑ i, t (e i) = ∑ i, t i := Equiv.sum_comp e t
  have hp : ∏ i, (t (e i)).factorial = ∏ i, (t i).factorial :=
    Equiv.prod_comp e (fun i => (t i).factorial)
  have h := card_fibre_avoid B (fun i => u (e i)) (hu.comp e.injective) (fun i => huB _)
    (fun i => t (e i)) (by rw [hs]; exact ht)
  beta_reduce at h
  rw [hs, hp] at h
  rw [← h]
  apply le_of_eq
  congr 2
  ext Y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    have := h2 (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => h2 (e i)⟩

lemma card_avoid {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (B : Finset V) :
    #(univ.filter (fun Y : D → V => ∀ d, Y d ∉ B)) = (Fintype.card V - #B) ^ Fintype.card D := by
  have : univ.filter (fun Y : D → V => ∀ d, Y d ∉ B) = Fintype.piFinset (fun _ => Bᶜ) := by
    ext Y; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_compl, card_univ]

lemma desc_mono {a b : ℕ} (h : a ≤ b) (T : ℕ) : a.descFactorial T ≤ b.descFactorial T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

lemma norm_bound (D N s T w n : ℕ) (hn : 0 < n) (hw : w ≤ n) (hD1 : N - s ≤ D) (hD2 : D ≤ N) :
    (((N - s).descFactorial T : ℕ) : ℝ) / (n : ℝ) ^ T * ((w : ℝ) / n) ^ N ≤
      ((D.descFactorial T * w ^ (D - T) : ℕ) : ℝ) / (n : ℝ) ^ D := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) ≤ (w : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hq1 : (w : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hw)
  by_cases hT : T ≤ D
  · have hsplit : (n : ℝ) ^ D = (n : ℝ) ^ T * (n : ℝ) ^ (D - T) := by
      rw [← pow_add]; congr 1; omega
    have hre : ((D.descFactorial T * w ^ (D - T) : ℕ) : ℝ) / (n : ℝ) ^ D =
        ((D.descFactorial T : ℕ) : ℝ) / (n : ℝ) ^ T * ((w : ℝ) / n) ^ (D - T) := by
      rw [hsplit, Nat.cast_mul, Nat.cast_pow, div_pow, mul_div_mul_comm]
    rw [hre]
    apply mul_le_mul
    · apply div_le_div_of_nonneg_right _ (pow_nonneg hn'.le _)
      exact_mod_cast desc_mono hD1 T
    · exact pow_le_pow_of_le_one hq0 hq1 (by omega)
    · exact pow_nonneg hq0 _
    · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hn'.le _)
  · have h0 : (N - s).descFactorial T = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h0, Nat.cast_zero, zero_div, zero_mul]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hn'.le _)

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m} {a : Fin 3 × Cls → ℕ}

lemma card_nonR_le (φ : Slot a → Fin m × Fin 3) :
    #(univ.filter (fun p => ¬ inR j φ p)) ≤ 3 * (Fintype.card (Slot a) + 1) := by
  have hsub : univ.filter (fun p => ¬ inR j φ p) ⊆
      (insert j (univ.image (fun s => (φ s).1))) ×ˢ (univ : Finset (Fin 3)) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, inR, not_and, not_forall, not_not] at hp
    simp only [mem_product, mem_insert, mem_image, mem_univ, true_and, and_true]
    by_cases h : p.1 = j
    · exact Or.inl h
    · obtain ⟨s, hs⟩ := hp h; exact Or.inr ⟨s, hs.symm⟩
  have h1 : #(insert j (univ.image (fun s => (φ s).1))) ≤ Fintype.card (Slot a) + 1 :=
    (card_insert_le _ _).trans (by
      have := card_image_le (s := (univ : Finset (Slot a))) (f := fun s => (φ s).1)
      rw [card_univ] at this; omega)
  have h2 := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_fin] at h2
  omega

lemma card_cls_inR_ge (φ : Slot a → Fin m × Fin 3) (c : Cls) :
    #(univ.filter (fun p => cls S p = c)) - 3 * (Fintype.card (Slot a) + 1) ≤
      #(univ.filter (fun p => inR j φ p ∧ cls S p = c)) := by
  have hsub : univ.filter (fun p => cls S p = c) ⊆
      univ.filter (fun p => inR j φ p ∧ cls S p = c) ∪ univ.filter (fun p => ¬ inR j φ p) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    by_cases h : inR j φ p
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr h
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_nonR_le (j := j) φ
  omega

lemma card_cls_inR_le (φ : Slot a → Fin m × Fin 3) (c : Cls) :
    #(univ.filter (fun p => inR j φ p ∧ cls S p = c)) ≤ #(univ.filter (fun p => cls S p = c)) := by
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  exact hp.2

lemma card_cover (φ : Slot a → Fin m × Fin 3) :
    m * 3 ≤ #(univ.filter (fun p => ¬ inR j φ p)) + Fintype.card (D0 S j φ) +
      Fintype.card (D1 S j φ) + Fintype.card (D2 S j φ) := by
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  have hsub : (univ : Finset (Fin m × Fin 3)) ⊆
      univ.filter (fun p => ¬ inR j φ p) ∪
      univ.filter (fun p => inR j φ p ∧ cls S p = (false, 0)) ∪
      univ.filter (fun p => inR j φ p ∧ cls S p = (true, 0)) ∪
      univ.filter (fun p => inR j φ p ∧ cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0)) := by
    intro p _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h : inR j φ p <;> by_cases h0 : cls S p = (false, 0) <;>
      by_cases h1 : cls S p = (true, 0) <;> tauto
  have hc : (univ : Finset (Fin m × Fin 3)).card = m * 3 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h1 := card_le_card hsub
  have h2 := card_union_le (univ.filter (fun p => ¬ inR j φ p) ∪
      univ.filter (fun p => inR j φ p ∧ cls S p = (false, 0)) ∪
      univ.filter (fun p => inR j φ p ∧ cls S p = (true, 0)))
      (univ.filter (fun p => inR j φ p ∧ cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0)))
  have h3 := card_union_le (univ.filter (fun p => ¬ inR j φ p) ∪
      univ.filter (fun p => inR j φ p ∧ cls S p = (false, 0)))
      (univ.filter (fun p => inR j φ p ∧ cls S p = (true, 0)))
  have h4 := card_union_le (univ.filter (fun p => ¬ inR j φ p))
      (univ.filter (fun p => inR j φ p ∧ cls S p = (false, 0)))
  omega

end CountE2

/-! ## Normalised lower bound for one labelled configuration -/

section CountE3

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m} {a : Fin 3 × Cls → ℕ}
  {v : Fin 3 → Fin n} {φ : Slot a → Fin m × Fin 3} {u : Slot a × Fin 2 → Fin n}

/-- the class factor: from the fibre count to its normalised lower bound -/
lemma class_factor (A P d N s T w : ℕ) (hn : 0 < n) (hw : w ≤ n) (hd1 : N - s ≤ d) (hd2 : d ≤ N)
    (hP : 0 < P) (hA : d.descFactorial T * w ^ (d - T) ≤ A * P) :
    (P : ℝ)⁻¹ * ((((N - s).descFactorial T : ℕ) : ℝ) / (n : ℝ) ^ T * ((w : ℝ) / n) ^ N) ≤
      (A : ℝ) / (n : ℝ) ^ d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 := norm_bound d N s T w n hn hw hd1 hd2
  have h2 : ((d.descFactorial T * w ^ (d - T) : ℕ) : ℝ) ≤ (A : ℝ) * P := by exact_mod_cast hA
  calc (P : ℝ)⁻¹ * ((((N - s).descFactorial T : ℕ) : ℝ) / (n : ℝ) ^ T * ((w : ℝ) / n) ^ N)
      ≤ (P : ℝ)⁻¹ * (((d.descFactorial T * w ^ (d - T) : ℕ) : ℝ) / (n : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hP'.le)
    _ ≤ (P : ℝ)⁻¹ * ((A : ℝ) * P / (n : ℝ) ^ d) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hP'.le)
        exact div_le_div_of_nonneg_right h2 (pow_nonneg hn'.le _)
    _ = (A : ℝ) / (n : ℝ) ^ d := by field_simp

lemma comb_bound (F0 F1 G2 A0 A1 A2 E P Pc N0 N1 N2 Q : ℝ) (hF0 : F0 ≤ A0 / N0)
    (hF1 : F1 ≤ A1 / N1) (hG : G2 ≤ A2 / N2) (h1 : 0 ≤ F1) (h2 : 0 ≤ G2) (hA0 : 0 ≤ A0)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hN0 : 0 < N0) (hN1 : 0 < N1) (hN2 : 0 < N2) (hPc : 0 < Pc)
    (hP : Pc ≤ P) (hE : A0 * A1 * A2 ≤ E) (hQ : 0 < Q) (hQ' : Q ≤ Pc * N0 * N1 * N2) :
    F0 * F1 * G2 / P ≤ E / Q := by
  have ha0 : 0 ≤ A0 / N0 := div_nonneg hA0 hN0.le
  have ha1 : 0 ≤ A1 / N1 := div_nonneg hA1 hN1.le
  have ha2 : 0 ≤ A2 / N2 := div_nonneg hA2 hN2.le
  have hx : F0 * F1 * G2 ≤ A0 / N0 * (A1 / N1) * (A2 / N2) :=
    mul_le_mul (mul_le_mul hF0 hF1 h1 ha0) hG h2 (mul_nonneg ha0 ha1)
  have hy : 0 ≤ A0 / N0 * (A1 / N1) * (A2 / N2) := mul_nonneg (mul_nonneg ha0 ha1) ha2
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg hA0 hA1) hA2) hE
  calc F0 * F1 * G2 / P ≤ A0 / N0 * (A1 / N1) * (A2 / N2) / P :=
        div_le_div_of_nonneg_right hx (hPc.le.trans hP)
    _ ≤ A0 / N0 * (A1 / N1) * (A2 / N2) / Pc := div_le_div_of_nonneg_left hy hPc hP
    _ = A0 * A1 * A2 / (Pc * N0 * N1 * N2) := by field_simp
    _ ≤ E / (Pc * N0 * N1 * N2) := div_le_div_of_nonneg_right hE (by positivity)
    _ ≤ E / Q := div_le_div_of_nonneg_left hE0 hQ hQ'

theorem E_bound_real (hT : TreeOK S j v φ u) (cc : Slot a × Fin 2 → ℕ × ℕ) (hn : 0 < n)
    (N0 N1 N2 : ℕ)
    (hN0 : #(univ.filter (fun p : Fin m × Fin 3 => cls S p = (false, 0))) = N0)
    (hN1 : #(univ.filter (fun p : Fin m × Fin 3 => cls S p = (true, 0))) = N1)
    (hN2 : #(univ.filter (fun p : Fin m × Fin 3 => cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0))) ≤ N2) :
    ((∏ x, (((cc x).1).factorial : ℝ))⁻¹ *
      ((((N0 - 3 * (Fintype.card (Slot a) + 1)).descFactorial (∑ x, (cc x).1) : ℕ) : ℝ) /
        (n : ℝ) ^ (∑ x, (cc x).1) *
        (((n - 3 - 2 * Fintype.card (Slot a) : ℕ) : ℝ) / n) ^ N0)) *
    ((∏ x, (((cc x).2).factorial : ℝ))⁻¹ *
      ((((N1 - 3 * (Fintype.card (Slot a) + 1)).descFactorial (∑ x, (cc x).2) : ℕ) : ℝ) /
        (n : ℝ) ^ (∑ x, (cc x).2) *
        (((n - 3 - 2 * Fintype.card (Slot a) : ℕ) : ℝ) / n) ^ N1)) *
    (((n - 3 : ℕ) : ℝ) / n) ^ N2 / (n : ℝ) ^ (3 * (Fintype.card (Slot a) + 1)) ≤
    (#(univ.filter (fun X : Fin m → Fin 3 → Fin n => InE S j v φ u cc X)) : ℝ) / (n : ℝ) ^ (m * 3) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Fintype.card (Slot a) with hL
  have huB : ∀ x, u x ∉ univ.image v := by
    intro x hx
    obtain ⟨k, _, hk⟩ := mem_image.mp hx
    exact hT.2.2.2.2.2 x k hk.symm
  have hB : #(univ.image v) = 3 := by
    rw [card_image_of_injective _ hT.1, card_univ, Fintype.card_fin]
  have hV : Fintype.card (Fin n) - #(univ.image v) - Fintype.card (Slot a × Fin 2) = n - 3 - 2 * L := by
    rw [hB, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, mul_comm]
  -- the three parts
  set A0 := #(univ.filter (fun Z : D0 S j φ → Fin n => (∀ d, Z d ∉ univ.image v) ∧
        ∀ x, #(univ.filter (fun d => Z d = u x)) = (cc x).1)) with hA0
  set A1 := #(univ.filter (fun Z : D1 S j φ → Fin n => (∀ d, Z d ∉ univ.image v) ∧
        ∀ x, #(univ.filter (fun d => Z d = u x)) = (cc x).2)) with hA1
  set A2 := #(univ.filter (fun Z : D2 S j φ → Fin n => ∀ d, Z d ∉ univ.image v)) with hA2
  have e0 := card_fibre_avoid_ge (D := D0 S j φ) (univ.image v) u hT.2.2.2.2.1 huB (fun x => (cc x).1)
  have e1 := card_fibre_avoid_ge (D := D1 S j φ) (univ.image v) u hT.2.2.2.2.1 huB (fun x => (cc x).2)
  rw [hV] at e0 e1
  have e2 : A2 = (n - 3) ^ Fintype.card (D2 S j φ) := by
    rw [hA2, card_avoid, hB, Fintype.card_fin]
  have hE := card_E_ge (v := v) (u := u) hT cc
  have hd0e : Fintype.card (D0 S j φ) = #(univ.filter (fun p => inR j φ p ∧ cls S p = (false, 0))) :=
    Fintype.card_subtype _
  have hd1e : Fintype.card (D1 S j φ) = #(univ.filter (fun p => inR j φ p ∧ cls S p = (true, 0))) :=
    Fintype.card_subtype _
  have hd2e : Fintype.card (D2 S j φ) = #(univ.filter (fun p => inR j φ p ∧
      cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0))) := Fintype.card_subtype _
  rw [← hA0, ← hA1, ← hA2] at hE
  set d0 := Fintype.card (D0 S j φ)
  set d1 := Fintype.card (D1 S j φ)
  set d2 := Fintype.card (D2 S j φ)
  set c := #(univ.filter (fun p => ¬ inR j φ p))
  have hc : c ≤ 3 * (L + 1) := card_nonR_le φ
  have hcov : m * 3 ≤ c + d0 + d1 + d2 := card_cover φ
  have hd0a : N0 - 3 * (L + 1) ≤ d0 := by
    rw [hd0e, ← hN0]; exact card_cls_inR_ge φ _
  have hd0b : d0 ≤ N0 := by rw [hd0e, ← hN0]; exact card_cls_inR_le φ _
  have hd1a : N1 - 3 * (L + 1) ≤ d1 := by
    rw [hd1e, ← hN1]; exact card_cls_inR_ge φ _
  have hd1b : d1 ≤ N1 := by rw [hd1e, ← hN1]; exact card_cls_inR_le φ _
  have hd2 : d2 ≤ N2 := by
    refine le_trans ?_ hN2
    rw [hd2e]
    apply card_le_card
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.2
  have f0 := class_factor (n := n) A0 (∏ x, ((cc x).1).factorial) d0 N0 (3 * (L + 1))
    (∑ x, (cc x).1) (n - 3 - 2 * L) hn (by omega) hd0a hd0b
    (Finset.prod_pos (fun x _ => Nat.factorial_pos _)) e0
  have f1 := class_factor (n := n) A1 (∏ x, ((cc x).2).factorial) d1 N1 (3 * (L + 1))
    (∑ x, (cc x).2) (n - 3 - 2 * L) hn (by omega) hd1a hd1b
    (Finset.prod_pos (fun x _ => Nat.factorial_pos _)) e1
  have f2 : (((n - 3 : ℕ) : ℝ) / n) ^ N2 ≤ (A2 : ℝ) / (n : ℝ) ^ d2 := by
    rw [e2, Nat.cast_pow, ← div_pow]
    have hq0 : (0 : ℝ) ≤ ((n - 3 : ℕ) : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
    have hq1 : ((n - 3 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast Nat.sub_le n 3)
    exact pow_le_pow_of_le_one hq0 hq1 hd2
  rw [Nat.cast_prod] at f0 f1
  have f3 : (n : ℝ) ^ c ≤ (n : ℝ) ^ (3 * (L + 1)) :=
    pow_le_pow_right₀ (by exact_mod_cast hn) hc
  have hE' : (A0 : ℝ) * A1 * A2 ≤ (#(univ.filter (fun X : Fin m → Fin 3 → Fin n =>
      InE S j v φ u cc X)) : ℝ) := by exact_mod_cast hE
  have f4 : (n : ℝ) ^ (m * 3) ≤ (n : ℝ) ^ c * (n : ℝ) ^ d0 * (n : ℝ) ^ d1 * (n : ℝ) ^ d2 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast hn) hcov
  have g0 : (0 : ℝ) ≤ (((n - 3 : ℕ) : ℝ) / n) ^ N2 :=
    pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn'.le) _
  have g1 : 0 ≤ (∏ x, (((cc x).2).factorial : ℝ))⁻¹ *
      ((((N1 - 3 * (L + 1)).descFactorial (∑ x, (cc x).2) : ℕ) : ℝ) / (n : ℝ) ^ (∑ x, (cc x).2) *
        (((n - 3 - 2 * L : ℕ) : ℝ) / n) ^ N1) := by positivity
  exact comb_bound _ _ _ (A0 : ℝ) A1 A2 _ _ _ _ _ _ _ f0 f1 f2 g1 g0 (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (pow_pos hn' _) (pow_pos hn' _) (pow_pos hn' _)
    (pow_pos hn' _) f3 hE' (pow_pos hn' _) f4

end CountE3

/-! ## Counting tree-like triples -/

section Triples

lemma card_inj_avoid {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (B : Finset V) :
    (Fintype.card V - #B).descFactorial (Fintype.card ι) ≤
      #(univ.filter (fun u : ι → V => Function.Injective u ∧ ∀ x, u x ∉ B)) := by
  have hc : Fintype.card {y // y ∉ B} = Fintype.card V - #B := by
    rw [Fintype.card_subtype]
    have : univ.filter (fun y => y ∉ B) = Bᶜ := by ext y; simp
    rw [this, card_compl]
  rw [← hc, ← Fintype.card_embedding_eq, ← card_univ]
  apply Finset.card_le_card_of_injOn (fun (e : ι ↪ {y // y ∉ B}) => fun x => (e x).1)
  · intro e _
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, fun x y h => e.injective (Subtype.ext h), fun x => (e x).2⟩
  · intro e _ e' _ h
    apply Function.Embedding.ext
    intro x
    exact Subtype.ext (congrFun h x)

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m} {a : Fin 3 × Cls → ℕ}

variable (S j a) in
/-- the admissible slot maps -/
def PhiOK (φ : Slot a → Fin m × Fin 3) : Prop :=
  (∀ s, cls S (φ s) = s.1.2) ∧ (∀ s, (φ s).1 ≠ j) ∧ ∀ s s', s ≠ s' → (φ s).1 ≠ (φ s').1

instance instDecPhiOK (φ : Slot a → Fin m × Fin 3) : Decidable (PhiOK S j a φ) := by
  unfold PhiOK; infer_instance

lemma card_phi_ge :
    ∏ s : Slot a, (#(univ.filter (fun p : Fin m × Fin 3 => cls S p = s.1.2)) -
      3 * (Fintype.card (Slot a) + 1)) ≤ #(univ.filter (fun φ => PhiOK S j a φ)) := by
  have hblk : ∀ b : Fin m, #(univ.filter (fun p : Fin m × Fin 3 => p.1 = b)) ≤ 3 := by
    intro b
    have hsub : univ.filter (fun p : Fin m × Fin 3 => p.1 = b) ⊆ {b} ×ˢ (univ : Finset (Fin 3)) := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      simp only [mem_product, mem_singleton, mem_univ, and_true]
      exact hp
    have := card_le_card hsub
    rw [card_product, card_singleton, card_univ, Fintype.card_fin] at this
    omega
  have h := card_tree_inj_ge (P := Fin m × Fin 3) (ι := Slot a) Prod.fst hblk (cls S) j
    (fun s => s.1.2)
  refine h.trans (le_of_eq ?_)
  rfl

lemma treeOK_iff (v : Fin 3 → Fin n) (φ : Slot a → Fin m × Fin 3) (u : Slot a × Fin 2 → Fin n) :
    TreeOK S j v φ u ↔ Function.Injective v ∧ PhiOK S j a φ ∧
      (Function.Injective u ∧ ∀ x, u x ∉ univ.image v) := by
  unfold TreeOK PhiOK
  simp only [mem_image, mem_univ, true_and, not_exists]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, ⟨h2, h3, h4⟩, h5, fun x k hk => h6 x k hk.symm⟩
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, fun x k hk => h6 x k hk.symm⟩

/-- sum over tree-like triples of a bounded-below quantity -/
theorem sum_triples_ge (B0 : ℝ) (hB0 : 0 ≤ B0)
    (f : (Fin 3 → Fin n) → (Slot a → Fin m × Fin 3) → (Slot a × Fin 2 → Fin n) → ℝ)
    (hf : ∀ v φ u, TreeOK S j v φ u → B0 ≤ f v φ u) :
    ((n.descFactorial 3 * #(univ.filter (fun φ => PhiOK S j a φ)) *
      (n - 3).descFactorial (2 * Fintype.card (Slot a)) : ℕ) : ℝ) * B0 ≤
    ∑ v, ∑ φ, ∑ u, if TreeOK S j v φ u then f v φ u else 0 := by
  have step1 : ∀ v φ u, (if TreeOK S j v φ u then B0 else 0) ≤
      (if TreeOK S j v φ u then f v φ u else 0) := by
    intro v φ u
    split_ifs with h
    · exact hf v φ u h
    · exact le_refl _
  refine le_trans ?_ (Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun φ _ =>
    Finset.sum_le_sum (fun u _ => step1 v φ u))))
  -- evaluate the sum of the indicator
  have hU : ∀ v : Fin 3 → Fin n, Function.Injective v →
      (n - 3).descFactorial (2 * Fintype.card (Slot a)) ≤
        #(univ.filter (fun u : Slot a × Fin 2 → Fin n =>
          Function.Injective u ∧ ∀ x, u x ∉ univ.image v)) := by
    intro v hv
    have := card_inj_avoid (ι := Slot a × Fin 2) (V := Fin n) (univ.image v)
    rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_fin, mul_comm] at this
    exact this
  have hV : n.descFactorial 3 ≤ #(univ.filter (fun v : Fin 3 → Fin n => Function.Injective v)) := by
    have := card_inj_avoid (ι := Fin 3) (V := Fin n) ∅
    rw [card_empty, Nat.sub_zero, Fintype.card_fin, Fintype.card_fin] at this
    refine this.trans (le_of_eq ?_)
    congr 1; ext v; simp
  have hrow : ∀ v : Fin 3 → Fin n, (∑ φ : Slot a → Fin m × Fin 3, ∑ u : Slot a × Fin 2 → Fin n,
      if TreeOK S j v φ u then B0 else 0) =
      (if Function.Injective v then
        (#(univ.filter (fun φ => PhiOK S j a φ)) : ℝ) *
          #(univ.filter (fun u : Slot a × Fin 2 → Fin n =>
            Function.Injective u ∧ ∀ x, u x ∉ univ.image v)) * B0 else 0) := by
    intro v
    simp only [treeOK_iff]
    split_ifs with hv
    · simp only [hv, true_and]
      have : ∀ φ, (∑ u : Slot a × Fin 2 → Fin n, if PhiOK S j a φ ∧
          (Function.Injective u ∧ ∀ x, u x ∉ univ.image v) then B0 else 0) =
          if PhiOK S j a φ then (#(univ.filter (fun u : Slot a × Fin 2 → Fin n =>
            Function.Injective u ∧ ∀ x, u x ∉ univ.image v)) : ℝ) * B0 else 0 := by
        intro φ
        split_ifs with hφ
        · simp only [hφ, true_and]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        · simp [hφ]
      rw [Finset.sum_congr rfl (fun φ _ => this φ), Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · simp [hv]
  rw [Finset.sum_congr rfl (fun v _ => hrow v)]
  calc ((n.descFactorial 3 * #(univ.filter (fun φ => PhiOK S j a φ)) *
        (n - 3).descFactorial (2 * Fintype.card (Slot a)) : ℕ) : ℝ) * B0
      ≤ ∑ v : Fin 3 → Fin n, if Function.Injective v then
          (#(univ.filter (fun φ => PhiOK S j a φ)) : ℝ) *
            ((n - 3).descFactorial (2 * Fintype.card (Slot a)) : ℕ) * B0 else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        push_cast
        have h1 : (n.descFactorial 3 : ℝ) ≤
            (#(univ.filter (fun v : Fin 3 → Fin n => Function.Injective v)) : ℝ) := by
          exact_mod_cast hV
        have h2 : (0 : ℝ) ≤ (#(univ.filter (fun φ => PhiOK S j a φ)) : ℝ) *
            ((n - 3).descFactorial (2 * Fintype.card (Slot a)) : ℝ) * B0 := by positivity
        nlinarith
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs with hv
        · apply mul_le_mul_of_nonneg_right _ hB0
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact_mod_cast hU v hv
        · exact le_refl _

end Triples

/-! ## Counting lemmas: splitting instances, class counts from the profile -/

section Counts

/-- Instances split into signs and variables. -/
def splitEquiv (n m : ℕ) :
    (Fin m → Fin 3 → Bool) × (Fin m → Fin 3 → Fin n) ≃ (Fin m → Fin 3 → Fin n × Bool) where
  toFun p := mkI p.2 p.1
  invFun I := (fun j k => (I j k).2, fun j k => (I j k).1)
  left_inv p := by rcases p with ⟨S, X⟩; rfl
  right_inv I := by funext j k; rfl

theorem card_split_signs {n m : ℕ} (P : (Fin m → Fin 3 → Bool) → Prop) [DecidablePred P]
    (Q : (Fin m → Fin 3 → Fin n × Bool) → Prop) [DecidablePred Q] :
    #(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool => P (fun j k => (I j k).2) ∧ Q I)) =
      ∑ S ∈ univ.filter P, #(univ.filter (fun X : Fin m → Fin 3 → Fin n => Q (mkI X S))) := by
  rw [Finset.card_filter, ← Fintype.sum_equiv (splitEquiv n m) _ _ (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.card_filter]
  by_cases hP : P S
  · simp only [hP, if_true]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    have : (fun j k => ((splitEquiv n m) (S, X) j k).2) = S := rfl
    simp only [this, hP, true_and]
    rfl
  · simp only [hP, if_false]
    refine Finset.sum_eq_zero (fun X _ => ?_)
    have : (fun j k => ((splitEquiv n m) (S, X) j k).2) = S := rfl
    simp [this, hP]

theorem card_vars (n m : ℕ) : Fintype.card (Fin m → Fin 3 → Fin n) = n ^ (3 * m) := by
  simp [Fintype.card_fin, ← pow_mul, mul_comm]

/-- Number of positions of class `c` among the six classes, per clause with `t` true signs. -/
def betaC (c : Cls) (t : ℕ) : ℕ :=
  match c.1, c.2.val, t with
  | false, 0, 0 => 3
  | true, 0, 1 => 1
  | false, 1, 1 => 2
  | true, 1, 2 => 2
  | false, 2, 2 => 1
  | true, 2, 3 => 3
  | _, _, _ => 0

/-- Class weights for the profile `(9, 126, 81, 24) n / 40`, times 40. -/
def alpha (c : Cls) : ℕ :=
  match c.1, c.2.val with
  | false, 0 => 27
  | true, 0 => 126
  | false, 1 => 252
  | true, 1 => 162
  | false, 2 => 81
  | true, 2 => 72
  | _, _ => 0

lemma rowCls_count (r : Fin 3 → Bool) (c : Cls) :
    #(univ.filter (fun k : Fin 3 => rowCls r k = c)) =
      betaC c #(univ.filter (fun k : Fin 3 => true = r k)) := by
  revert r c; decide

lemma tcount_le (r : Fin 3 → Bool) : #(univ.filter (fun k : Fin 3 => true = r k)) < 4 := by
  revert r; decide

theorem card_cls_profile {n : ℕ} (S : Fin (6 * n) → Fin 3 → Bool)
    (hS : ∀ t : Fin 4, 40 * #(univ.filter (fun i : Fin (6 * n) =>
      #(univ.filter (fun k : Fin 3 => true = S i k)) = (t : ℕ))) =
        (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)
    (c : Cls) :
    40 * #(univ.filter (fun p : Fin (6 * n) × Fin 3 => cls S p = c)) = alpha c * n := by
  set T : Fin (6 * n) → ℕ := fun i => #(univ.filter (fun k : Fin 3 => true = S i k)) with hT
  have h1 : #(univ.filter (fun p : Fin (6 * n) × Fin 3 => cls S p = c)) =
      ∑ i, betaC c (T i) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← rowCls_count (S i) c, Finset.card_filter]
    rfl
  have h2 : ∑ i, betaC c (T i) =
      ∑ t ∈ range 4, ∑ i ∈ univ.filter (fun i => T i = t), betaC c (T i) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro i _
    simpa [hT] using tcount_le (S i)
  have h3 : ∀ t : ℕ, ∑ i ∈ univ.filter (fun i => T i = t), betaC c (T i) =
      betaC c t * #(univ.filter (fun i => T i = t)) := by
    intro t
    rw [Finset.sum_congr rfl (g := fun _ => betaC c t)
      (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h3, h3, h3, h3]
  have e0 : 40 * #(univ.filter (fun i => T i = 0)) = 9 * n := hS 0
  have e1 : 40 * #(univ.filter (fun i => T i = 1)) = 126 * n := hS 1
  have e2 : 40 * #(univ.filter (fun i => T i = 2)) = 81 * n := hS 2
  have e3 : 40 * #(univ.filter (fun i => T i = 3)) = 24 * n := hS 3
  rcases c with ⟨b, k⟩
  fin_cases k <;> cases b <;> simp only [betaC, alpha] <;> omega

end Counts

/-! ## Limit weight of a labelled configuration -/

/-- limit (n → ∞) of the probability weight of a labelled configuration of shape `a` with mate
counts `cc`, divided by the number `∏ a!` of labellings. -/
noncomputable def Tinf (a : Fin 3 × Cls → ℕ) (cc : Slot a × Fin 2 → ℕ × ℕ) : ℝ :=
  (∏ g, ((a g).factorial : ℝ))⁻¹ * (∏ g : Fin 3 × Cls, lam g.2 ^ (a g)) *
    Real.exp (-(3 * ∑ c, lam c)) *
    ∏ x, (poi (lam (false, 0)) (cc x).1 * poi (lam (true, 0)) (cc x).2)

/-! ## Finite-n weight of a labelled configuration (n = 40 q) -/

section Tq

/-- lower bound (normalised by `n^(3m)`, `n = 40 q`) for the configurations of shape `a` with
mate counts `cc`, divided by the number `∏ a!` of labellings -/
noncomputable def Tq (q : ℕ) (a : Fin 3 × Cls → ℕ) (cc : Slot a × Fin 2 → ℕ × ℕ) : ℝ :=
  (∏ g, ((a g).factorial : ℝ))⁻¹ *
  (((40 * q).descFactorial 3 : ℕ) : ℝ) / (40 * (q : ℝ)) ^ 3 *
  (∏ s : Slot a, (((alpha s.1.2 * q - 3 * (Fintype.card (Slot a) + 1) : ℕ) : ℝ) / (40 * (q : ℝ)))) *
  ((((40 * q - 3).descFactorial (2 * Fintype.card (Slot a)) : ℕ) : ℝ) /
    (40 * (q : ℝ)) ^ (2 * Fintype.card (Slot a))) *
  ((∏ x, (((cc x).1).factorial : ℝ))⁻¹ *
    ((((alpha (false, 0) * q - 3 * (Fintype.card (Slot a) + 1)).descFactorial (∑ x, (cc x).1) : ℕ) : ℝ) /
      (40 * (q : ℝ)) ^ (∑ x, (cc x).1)) *
    (((40 * q - 3 - 2 * Fintype.card (Slot a) : ℕ) : ℝ) / (40 * (q : ℝ))) ^ (alpha (false, 0) * q)) *
  ((∏ x, (((cc x).2).factorial : ℝ))⁻¹ *
    ((((alpha (true, 0) * q - 3 * (Fintype.card (Slot a) + 1)).descFactorial (∑ x, (cc x).2) : ℕ) : ℝ) /
      (40 * (q : ℝ)) ^ (∑ x, (cc x).2)) *
    (((40 * q - 3 - 2 * Fintype.card (Slot a) : ℕ) : ℝ) / (40 * (q : ℝ))) ^ (alpha (true, 0) * q)) *
  (((40 * q - 3 : ℕ) : ℝ) / (40 * (q : ℝ))) ^ (567 * q)

end Tq

/-! ## `Tq` as the product of the triple count and the per-configuration bound -/

section TqEq

lemma Tq_eq (q : ℕ) (hq : 0 < q) (a : Fin 3 × Cls → ℕ) (cc : Slot a × Fin 2 → ℕ × ℕ) :
    Tq q a cc = (∏ g, ((a g).factorial : ℝ))⁻¹ *
      (((40 * q).descFactorial 3 * (∏ s : Slot a, (alpha s.1.2 * q - 3 * (Fintype.card (Slot a) + 1))) *
        (40 * q - 3).descFactorial (2 * Fintype.card (Slot a)) : ℕ) : ℝ) *
      (((∏ x, (((cc x).1).factorial : ℝ))⁻¹ *
        ((((alpha (false, 0) * q - 3 * (Fintype.card (Slot a) + 1)).descFactorial (∑ x, (cc x).1) : ℕ) : ℝ) /
          ((40 * q : ℕ) : ℝ) ^ (∑ x, (cc x).1) *
          (((40 * q - 3 - 2 * Fintype.card (Slot a) : ℕ) : ℝ) / ((40 * q : ℕ) : ℝ)) ^ (alpha (false, 0) * q))) *
      ((∏ x, (((cc x).2).factorial : ℝ))⁻¹ *
        ((((alpha (true, 0) * q - 3 * (Fintype.card (Slot a) + 1)).descFactorial (∑ x, (cc x).2) : ℕ) : ℝ) /
          ((40 * q : ℕ) : ℝ) ^ (∑ x, (cc x).2) *
          (((40 * q - 3 - 2 * Fintype.card (Slot a) : ℕ) : ℝ) / ((40 * q : ℕ) : ℝ)) ^ (alpha (true, 0) * q))) *
      (((40 * q - 3 : ℕ) : ℝ) / ((40 * q : ℕ) : ℝ)) ^ (567 * q) /
        ((40 * q : ℕ) : ℝ) ^ (3 * (Fintype.card (Slot a) + 1))) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h40 : ((40 * q : ℕ) : ℝ) = 40 * (q : ℝ) := by push_cast; ring
  rw [h40]
  unfold Tq
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  set L := Fintype.card (Slot a)
  have hpow : (40 * (q : ℝ)) ^ (3 * (L + 1)) = (40 * (q : ℝ)) ^ 3 * (40 * (q : ℝ)) ^ L *
      (40 * (q : ℝ)) ^ (2 * L) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [hpow]
  simp only [Nat.cast_mul, Nat.cast_prod]
  have hne : (40 * (q : ℝ)) ≠ 0 := by positivity
  ring

end TqEq

/-! ## The probability of a satisfied root clause, for one sign pattern -/

section PerS

def reorderEquiv (A B C D : Type*) : (A × B × C × D) ≃ (D × (A × B × C)) where
  toFun x := (x.2.2.2, (x.1, x.2.1, x.2.2.1))
  invFun y := (y.2.1, y.2.2.1, y.2.2.2, y.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {n m : ℕ} {S : Fin m → Fin 3 → Bool} {j : Fin m}

set_option synthInstance.maxSize 2048 in
lemma idx_sum_eq (a : Fin 3 × Cls → ℕ) :
    (∑ idx : Idx n m a, if TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧
        ¬ openTree (S j) (mcount (ccN idx.2.2.2)) then
      (#(univ.filter (fun X : Fin m → Fin 3 → Fin n =>
        InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) : ℝ) else 0) =
    ∑ cc : Slot a × Fin 2 → Fin 41 × Fin 41, if openTree (S j) (mcount (ccN cc)) then 0 else
      ∑ v : Fin 3 → Fin n, ∑ φ : Slot a → Fin m × Fin 3, ∑ u : Slot a × Fin 2 → Fin n,
        if TreeOK S j v φ u then
          (#(univ.filter (fun X : Fin m → Fin 3 → Fin n => InE S j v φ u (ccN cc) X)) : ℝ) else 0 := by
  rw [Fintype.sum_equiv (reorderEquiv (Fin 3 → Fin n) (Slot a → Fin m × Fin 3) (Slot a × Fin 2 → Fin n)
      (Slot a × Fin 2 → Fin 41 × Fin 41)) (fun idx : Idx n m a =>
      if TreeOK S j idx.1 idx.2.1 idx.2.2.1 ∧ ¬ openTree (S j) (mcount (ccN idx.2.2.2)) then
      (#(univ.filter (fun X : Fin m → Fin 3 → Fin n =>
        InE S j idx.1 idx.2.1 idx.2.2.1 (ccN idx.2.2.2) X)) : ℝ) else 0)
    (fun y => if TreeOK S j y.2.1 y.2.2.1 y.2.2.2 ∧ ¬ openTree (S j) (mcount (ccN y.1)) then
      (#(univ.filter (fun X : Fin m → Fin 3 → Fin n =>
        InE S j y.2.1 y.2.2.1 y.2.2.2 (ccN y.1) X)) : ℝ) else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun cc _ => ?_)
  by_cases hO : openTree (S j) (mcount (ccN cc))
  · rw [if_pos hO]
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    intro h
    exact h.2 hO
  · rw [if_neg hO, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun φ _ => Finset.sum_congr rfl (fun u _ => ?_))
    by_cases hT : TreeOK S j v φ u
    · rw [if_pos ⟨hT, hO⟩, if_pos hT]
    · rw [if_neg (fun h => hT h.1), if_neg hT]


lemma card_cls_q {q : ℕ} (S : Fin (6 * (40 * q)) → Fin 3 → Bool)
    (hS : ∀ t : Fin 4, 40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
      #(univ.filter (fun k : Fin 3 => true = S i k)) = (t : ℕ))) =
        (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) (c : Cls) :
    #(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => cls S p = c)) = alpha c * q := by
  have h := card_cls_profile S hS c
  have : 40 * #(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => cls S p = c)) =
      40 * (alpha c * q) := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

lemma card_oth_q {q : ℕ} (S : Fin (6 * (40 * q)) → Fin 3 → Bool)
    (hS : ∀ t : Fin 4, 40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
      #(univ.filter (fun k : Fin 3 => true = S i k)) = (t : ℕ))) =
        (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) :
    #(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0)))
      ≤ 567 * q := by
  have h0 := card_cls_q S hS (false, 0)
  have h1 := card_cls_q S hS (true, 0)
  have a0 : alpha (false, 0) = 27 := rfl
  have a1 : alpha (true, 0) = 126 := rfl
  have htot : #(univ : Finset (Fin (6 * (40 * q)) × Fin 3)) = 720 * q := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hsub : (univ : Finset (Fin (6 * (40 * q)) × Fin 3)) =
      univ.filter (fun p => cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0)) ∪
      (univ.filter (fun p => cls S p = (false, 0)) ∪ univ.filter (fun p => cls S p = (true, 0))) := by
    ext p; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; tauto
  have hd1 : Disjoint (univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => cls S p = (false, 0)))
      (univ.filter (fun p => cls S p = (true, 0))) := by
    rw [Finset.disjoint_filter]; intro p _ h h'; rw [h] at h'; exact absurd h' (by decide)
  have hd2 : Disjoint (univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 =>
      cls S p ≠ (false, 0) ∧ cls S p ≠ (true, 0)))
      (univ.filter (fun p => cls S p = (false, 0)) ∪ univ.filter (fun p => cls S p = (true, 0))) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_filter, Finset.disjoint_filter]
    exact ⟨fun p _ h h' => h.1 h', fun p _ h h' => h.2 h'⟩
  have := congrArg Finset.card hsub
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, htot, h0, h1, a0, a1] at this
  omega


theorem perS_bound (q : ℕ) (hq : 0 < q) (S : Fin (6 * (40 * q)) → Fin 3 → Bool)
    (hS : ∀ t : Fin 4, 40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
      #(univ.filter (fun k : Fin 3 => true = S i k)) = (t : ℕ))) =
        (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) (j : Fin (6 * (40 * q))) :
    (∑ b : Fin 3 × Cls → Fin 161, ∑ cc : Slot (fun g => (b g : ℕ)) × Fin 2 → Fin 41 × Fin 41,
      if openTree (S j) (mcount (ccN cc)) then 0 else Tq q (fun g => (b g : ℕ)) (ccN cc)) ≤
    (#(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) =>
      ¬ ∀ k : Fin 3, ruleR (mkI X S) (ruleR (mkI X S) (fun _ => true)) (mkI X S j k).1 ≠
        (mkI X S j k).2)) : ℝ) / ((40 * q : ℕ) : ℝ) ^ (6 * (40 * q) * 3) := by
  have hn : 0 < 40 * q := by omega
  have hNpos : (0 : ℝ) < ((40 * q : ℕ) : ℝ) ^ (6 * (40 * q) * 3) := by positivity
  have hdc := double_count (n := 40 * q) (m := 6 * (40 * q)) (S := S) (j := j) univ
  refine le_trans ?_ (div_le_div_of_nonneg_right hdc hNpos.le)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro b _
  set a : Fin 3 × Cls → ℕ := fun g => (b g : ℕ) with ha
  set L := Fintype.card (Slot a) with hL
  rw [idx_sum_eq a, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro cc _
  by_cases hO : openTree (S j) (mcount (ccN cc))
  · rw [if_pos hO, if_pos hO, mul_zero, zero_div]
  rw [if_neg hO, if_neg hO, Tq_eq q hq _ (ccN cc)]
  have hdiv : (∏ g, ((a g).factorial : ℝ))⁻¹ * (∑ v : Fin 3 → Fin (40 * q), ∑ φ : Slot a → Fin (6 * (40 * q)) × Fin 3,
      ∑ u : Slot a × Fin 2 → Fin (40 * q), if TreeOK S j v φ u then
        (#(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) =>
          InE S j v φ u (ccN cc) X)) : ℝ) else 0) / ((40 * q : ℕ) : ℝ) ^ (6 * (40 * q) * 3) =
      (∏ g, ((a g).factorial : ℝ))⁻¹ * ∑ v : Fin 3 → Fin (40 * q), ∑ φ : Slot a → Fin (6 * (40 * q)) × Fin 3,
      ∑ u : Slot a × Fin 2 → Fin (40 * q), if TreeOK S j v φ u then
        (#(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) =>
          InE S j v φ u (ccN cc) X)) : ℝ) / ((40 * q : ℕ) : ℝ) ^ (6 * (40 * q) * 3) else 0 := by
    rw [mul_div_assoc]
    simp only [Finset.sum_div, ite_div, zero_div]
  rw [hdiv, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Finset.prod_nonneg (fun g _ => Nat.cast_nonneg _)))
  have hB := fun (v : Fin 3 → Fin (40 * q)) (φ : Slot a → Fin (6 * (40 * q)) × Fin 3)
      (u : Slot a × Fin 2 → Fin (40 * q)) (hT : TreeOK S j v φ u) =>
    E_bound_real hT (ccN cc) hn (alpha (false, 0) * q) (alpha (true, 0) * q) (567 * q)
      (card_cls_q S hS _) (card_cls_q S hS _) (card_oth_q S hS)
  have hsum := sum_triples_ge _ (by positivity) _ hB
  refine le_trans ?_ hsum
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hphi := card_phi_ge (S := S) (j := j) (a := a)
  have hprod : ∏ s : Slot a, (#(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => cls S p = s.1.2)) -
      3 * (Fintype.card (Slot a) + 1)) = ∏ s : Slot a, (alpha s.1.2 * q - 3 * (L + 1)) :=
    Finset.prod_congr rfl (fun s _ => by rw [card_cls_q S hS])
  rw [hprod] at hphi
  have : (40 * q).descFactorial 3 * (∏ s : Slot a, (alpha s.1.2 * q - 3 * (L + 1))) *
      (40 * q - 3).descFactorial (2 * L) ≤ (40 * q).descFactorial 3 *
        #(univ.filter (fun φ => PhiOK S j a φ)) * (40 * q - 3).descFactorial (2 * L) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hphi)
  exact_mod_cast this

end PerS

/-! ## Limit of the finite-n weight -/

section TqLim

lemma lam_eq_alpha (c : Cls) : lam c = (alpha c : ℝ) / 40 := by
  rcases c with ⟨_ | _, i⟩ <;> fin_cases i <;> norm_num [lam, alpha]

lemma lam_sum_univ : ∑ c : Cls, lam c = 18 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, lam]
  norm_num

lemma lim_e (α t : ℕ) :
    Tendsto (fun q : ℕ => (((40 * q - t : ℕ) : ℝ) / (40 * (q : ℝ))) ^ (α * q)) atTop
      (nhds (Real.exp (-((t : ℝ) * α) / 40))) := by
  have h := lim_b α 0 t
  simp only [Nat.sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (t + 1)] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp

lemma exp_alpha_pow (t : ℕ) (c : Cls) :
    Real.exp (-((t : ℝ) * (alpha c : ℝ)) / 40) = Real.exp (-lam c) ^ t := by
  rw [← Real.exp_nat_mul, lam_eq_alpha]
  congr 1
  ring

theorem tq_tendsto (a : Fin 3 × Cls → ℕ) (cc : Slot a × Fin 2 → ℕ × ℕ) :
    Filter.Tendsto (fun q : ℕ => Tq q a cc) Filter.atTop (nhds (Tinf a cc)) := by
  set L := Fintype.card (Slot a) with hL
  have h1 : Tendsto (fun q : ℕ => (((40 * q).descFactorial 3 : ℕ) : ℝ) / (40 * (q : ℝ)) ^ 3)
      atTop (nhds 1) := by
    have h := lim_d 0 3
    simp only [Nat.sub_zero] at h
    exact h
  have h2 : Tendsto (fun q : ℕ => ∏ s : Slot a,
      (((alpha s.1.2 * q - 3 * (L + 1) : ℕ) : ℝ) / (40 * (q : ℝ)))) atTop
      (nhds (∏ s : Slot a, ((alpha s.1.2 : ℝ) / 40))) :=
    tendsto_finsetProd _ (fun s _ => lim_a _ _)
  have h3 := lim_d 3 (2 * L)
  have h4 := lim_c (alpha (false, 0)) (3 * (L + 1)) (∑ x, (cc x).1)
  have h5 := lim_c (alpha (true, 0)) (3 * (L + 1)) (∑ x, (cc x).2)
  have h6 : Tendsto (fun q : ℕ => (((40 * q - 3 - 2 * L : ℕ) : ℝ) / (40 * (q : ℝ))) ^
      (alpha (false, 0) * q)) atTop
      (nhds (Real.exp (-(((3 + 2 * L : ℕ) : ℝ) * (alpha (false, 0) : ℝ)) / 40))) := by
    simpa only [Nat.sub_sub] using lim_e (alpha (false, 0)) (3 + 2 * L)
  have h7 : Tendsto (fun q : ℕ => (((40 * q - 3 - 2 * L : ℕ) : ℝ) / (40 * (q : ℝ))) ^
      (alpha (true, 0) * q)) atTop
      (nhds (Real.exp (-(((3 + 2 * L : ℕ) : ℝ) * (alpha (true, 0) : ℝ)) / 40))) := by
    simpa only [Nat.sub_sub] using lim_e (alpha (true, 0)) (3 + 2 * L)
  have h8 := lim_e 567 3
  have hF := ((((((tendsto_const_nhds (x := (∏ g, ((a g).factorial : ℝ))⁻¹)).mul h1).mul h2).mul
    h3).mul (((tendsto_const_nhds (x := (∏ x, (((cc x).1).factorial : ℝ))⁻¹)).mul h4).mul h6)).mul
    (((tendsto_const_nhds (x := (∏ x, (((cc x).2).factorial : ℝ))⁻¹)).mul h5).mul h7)).mul h8
  convert hF using 2
  · simp only [Tq]
    ring
  · have hprod : ∏ s : Slot a, ((alpha s.1.2 : ℝ) / 40) = ∏ g : Fin 3 × Cls, lam g.2 ^ (a g) := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl (fun g _ => ?_)
      show ∏ _y : Fin (a g), (alpha g.2 : ℝ) / 40 = _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, lam_eq_alpha]
    have hcard : Fintype.card (Slot a × Fin 2) = 2 * L := by
      rw [Fintype.card_prod, Fintype.card_fin, hL, mul_comm]
    have hsum : Real.exp (-(3 * ∑ c, lam c)) = Real.exp (-lam (false, 0)) ^ 3 *
        Real.exp (-lam (true, 0)) ^ 3 * Real.exp (-((3 : ℕ) : ℝ) * ((567 : ℕ) : ℝ) / 40) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, lam_sum_univ]
      congr 1
      norm_num [lam]
    rw [exp_alpha_pow, exp_alpha_pow, hprod, Tinf, hsum, ← lam_eq_alpha, ← lam_eq_alpha]
    simp only [poi, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum, Finset.card_univ, hcard]
    push_cast
    ring
end TqLim

/-! ## Regrouping the configuration sum: from labelled mate counts to pattern counts -/

section AlgE

/-- Exponent vector of a function on a finite type. -/
noncomputable def expVE {C : Type*} [Fintype C] (k : C → ℕ) : C →₀ ℕ :=
  ∑ c, Finsupp.single c (k c)

lemma expVE_apply {C : Type*} [Fintype C] (k : C → ℕ) (c : C) : expVE k c = k c := by
  classical
  simp [expVE, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma expVE_inj {C : Type*} [Fintype C] {k l : C → ℕ} : expVE k = expVE l ↔ k = l := by
  constructor
  · intro h
    funext s
    rw [← expVE_apply k s, ← expVE_apply l s, h]
  · intro h
    rw [h]

/-- Number of functions `D → C` with prescribed fibre sizes is a multinomial coefficient. -/
theorem card_fibre_multE {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C]
    [DecidableEq C] (K : C → ℕ) (hK : ∑ c, K c = Fintype.card D) :
    #(univ.filter (fun τ : D → C => ∀ c, #(univ.filter (fun d => τ d = c)) = K c)) =
      Nat.multinomial univ K := by
  have hexp : (∑ c, (MvPolynomial.X c : MvPolynomial C ℕ)) ^ Fintype.card D =
      ∑ τ : D → C, ∏ d, (MvPolynomial.X (τ d) : MvPolynomial C ℕ) := by
    have h := Finset.sum_prod_piFinset (ι := D) (univ : Finset C)
      (fun _ c => (MvPolynomial.X c : MvPolynomial C ℕ))
    rw [Fintype.piFinset_univ] at h
    rw [h, prod_const, card_univ]
  have h1 : ((∑ c, (MvPolynomial.X c : MvPolynomial C ℕ)) ^ Fintype.card D).coeff (expVE K) =
      #(univ.filter (fun τ : D → C => ∀ c, #(univ.filter (fun d => τ d = c)) = K c)) := by
    rw [hexp, MvPolynomial.coeff_sum, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro τ _
    have hX : ∀ d, (MvPolynomial.X (τ d) : MvPolynomial C ℕ) =
        MvPolynomial.monomial (Finsupp.single (τ d) 1) 1 := fun d => rfl
    simp_rw [hX]
    rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
    congr 1
    apply propext
    rw [Finsupp.ext_iff]
    apply forall_congr'
    intro c
    rw [expVE_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have h2 : ((∑ c, (MvPolynomial.X c : MvPolynomial C ℕ)) ^ Fintype.card D).coeff (expVE K) =
      Nat.multinomial univ K := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hterm : ∀ k : C → ℕ,
        MvPolynomial.coeff (expVE K)
          (((Nat.multinomial univ k : ℕ) : MvPolynomial C ℕ) *
            ∏ c, (MvPolynomial.X c : MvPolynomial C ℕ) ^ k c) =
          if k = K then Nat.multinomial univ k else 0 := by
      intro k
      rw [← nsmul_eq_mul, MvPolynomial.coeff_smul]
      simp_rw [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
      have : (∑ c, Finsupp.single c (k c)) = expVE k := rfl
      rw [this]
      by_cases hk : k = K
      · subst hk
        simp
      · simp [hk, expVE_inj]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq']
    rw [if_pos]
    rw [mem_piAntidiag]
    exact ⟨hK, fun i _ => mem_univ i⟩
  rw [← h1, h2]

/-- pattern counts of a pattern map on the slots -/
def cntE {a : Fin 3 × Cls → ℕ} (G : Slot a → Fin 4) : Fin 3 → Cls → Fin 4 → ℕ :=
  fun k c f => #(univ.filter (fun i : Fin (a (k, c)) => G ⟨(k, c), i⟩ = f))

/-- the prefactor of `Tinf` -/
noncomputable def ApreE (a : Fin 3 × Cls → ℕ) : ℝ :=
  (∏ g, ((a g).factorial : ℝ))⁻¹ * (∏ g : Fin 3 × Cls, lam g.2 ^ (a g)) *
    Real.exp (-(3 * ∑ c, lam c))

/-- row sums of a bounded count array -/
def rowE (m : Fin 3 → Cls → Fin 4 → Fin 41) : Fin 3 × Cls → Fin 161 := fun g =>
  ⟨∑ f, (m g.1 g.2 f : ℕ), by
    have h : ∑ f, (m g.1 g.2 f : ℕ) ≤ ∑ _f : Fin 4, 40 :=
      Finset.sum_le_sum (fun f _ => by have := (m g.1 g.2 f).isLt; omega)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega⟩

lemma lam_pos (c : Cls) : 0 < lam c := by
  rcases c with ⟨b, i⟩
  fin_cases i <;> cases b <;> simp [lam]

lemma poi_nonneg (l : ℝ) (hl : 0 ≤ l) (k : ℕ) : 0 ≤ poi l k := by
  unfold poi
  positivity

lemma qt_nonneg (K : ℕ) (δ : Cls) (b : Bool) : 0 ≤ qt K δ b := by
  unfold qt
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro y _
  split_ifs
  · exact mul_nonneg (poi_nonneg _ (lam_pos _).le _) (poi_nonneg _ (lam_pos _).le _)
  · exact le_refl _

lemma wt_nonneg (K : ℕ) (c : Cls) (f : Fin 4) : 0 ≤ wt K c f :=
  mul_nonneg (qt_nonneg _ _ _) (qt_nonneg _ _ _)

lemma ApreE_nonneg (a : Fin 3 × Cls → ℕ) : 0 ≤ ApreE a := by
  unfold ApreE
  have h1 : 0 ≤ ∏ g : Fin 3 × Cls, lam g.2 ^ (a g) :=
    Finset.prod_nonneg (fun g _ => pow_nonneg (lam_pos _).le _)
  have h2 : 0 ≤ (∏ g, ((a g).factorial : ℝ))⁻¹ := by positivity
  have h3 := (Real.exp_pos (-(3 * ∑ c, lam c))).le
  exact mul_nonneg (mul_nonneg h2 h1) h3

lemma bits_eq_iffE (b0 b1 : Bool) (f : Fin 4) : bits b0 b1 = f ↔ b0 = fb f 0 ∧ b1 = fb f 1 := by
  revert b0 b1 f; decide

lemma qt_finE (δ : Cls) (b : Bool) :
    ∑ p : Fin 41 × Fin 41, (if flipR δ (p.1 : ℕ) (p.2 : ℕ) = b then
      poi (lam (false, 0)) (p.1 : ℕ) * poi (lam (true, 0)) (p.2 : ℕ) else 0) = qt 40 δ b := by
  rw [Fintype.sum_prod_type]
  unfold qt
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro x _
  exact Fin.sum_univ_eq_sum_range (fun y => if flipR δ (x : ℕ) y = b then
      poi (lam (false, 0)) (x : ℕ) * poi (lam (true, 0)) y else 0) 41

/-- Step 1: summing the mate-count weights over all mate counts with a given pattern map. -/
lemma sum_pat_eqE (a : Fin 3 × Cls → ℕ) (G : Slot a → Fin 4) :
    ∑ cc : Slot a × Fin 2 → Fin 41 × Fin 41,
      (if pat (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ))) = G then
        ∏ x, (poi (lam (false, 0)) ((cc x).1 : ℕ) * poi (lam (true, 0)) ((cc x).2 : ℕ)) else 0) =
      ∏ s, wt 40 s.1.2 (G s) := by
  have hterm : ∀ cc : Slot a × Fin 2 → Fin 41 × Fin 41,
      (if pat (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ))) = G then
        ∏ x, (poi (lam (false, 0)) ((cc x).1 : ℕ) * poi (lam (true, 0)) ((cc x).2 : ℕ)) else 0) =
      ∏ x, (if flipR (mcls x.1.1.2 x.2) ((cc x).1 : ℕ) ((cc x).2 : ℕ) = fb (G x.1) x.2 then
        poi (lam (false, 0)) ((cc x).1 : ℕ) * poi (lam (true, 0)) ((cc x).2 : ℕ) else 0) := by
    intro cc
    rw [Fintype.prod_ite_zero]
    congr 1
    apply propext
    rw [funext_iff]
    constructor
    · intro h x
      have h1 := (bits_eq_iffE _ _ _).1 (h x.1)
      rcases x with ⟨s, e⟩
      fin_cases e
      · exact h1.1
      · exact h1.2
    · intro h s
      exact (bits_eq_iffE _ _ _).2 ⟨h (s, 0), h (s, 1)⟩
  rw [Finset.sum_congr rfl (fun cc _ => hterm cc)]
  rw [← Fintype.prod_sum (fun (x : Slot a × Fin 2) (p : Fin 41 × Fin 41) =>
    if flipR (mcls x.1.1.2 x.2) (p.1 : ℕ) (p.2 : ℕ) = fb (G x.1) x.2 then
        poi (lam (false, 0)) (p.1 : ℕ) * poi (lam (true, 0)) (p.2 : ℕ) else 0)]
  simp only [qt_finE]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro s _
  rw [Fin.prod_univ_two]
  rfl

lemma tinf_eqE (a : Fin 3 × Cls → ℕ) (cc : Slot a × Fin 2 → ℕ × ℕ) :
    Tinf a cc = ApreE a * ∏ x, (poi (lam (false, 0)) (cc x).1 * poi (lam (true, 0)) (cc x).2) :=
  rfl

lemma mcount_eqE {a : Fin 3 × Cls → ℕ} (cc : Slot a × Fin 2 → ℕ × ℕ) :
    mcount cc = cntE (pat cc) := rfl

/-- The inner sum over mate counts, regrouped by pattern maps. -/
lemma inner_eqE (κ : Fin 3 → Bool) (a : Fin 3 × Cls → ℕ) :
    ∑ cc : Slot a × Fin 2 → Fin 41 × Fin 41,
      (if openTree κ (mcount (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ)))) then 0
        else Tinf a (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ)))) =
    ∑ G : Slot a → Fin 4,
      (if openTree κ (cntE G) then 0 else ApreE a * ∏ s, wt 40 s.1.2 (G s)) := by
  have h1 : ∀ cc : Slot a × Fin 2 → Fin 41 × Fin 41,
      (if openTree κ (mcount (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ)))) then 0
        else Tinf a (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ)))) =
      ∑ G : Slot a → Fin 4,
        (if pat (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ))) = G then
          (if openTree κ (cntE G) then 0 else ApreE a *
            ∏ x, (poi (lam (false, 0)) ((cc x).1 : ℕ) * poi (lam (true, 0)) ((cc x).2 : ℕ)))
          else 0) := by
    intro cc
    rw [Finset.sum_ite_eq]
    rw [if_pos (mem_univ _), mcount_eqE, tinf_eqE]
  rw [Finset.sum_congr rfl (fun cc _ => h1 cc), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  by_cases ho : openTree κ (cntE G)
  · rw [if_pos ho]
    apply Finset.sum_eq_zero
    intro cc _
    split_ifs <;> rfl
  · rw [if_neg ho]
    rw [← sum_pat_eqE a G, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro cc _
    split_ifs <;> simp

lemma prod_comp_fin4E {ι : Type*} [Fintype ι] (H : ι → Fin 4) (h : Fin 4 → ℝ) :
    ∏ i, h (H i) = ∏ f, h f ^ #(univ.filter (fun i => H i = f)) := by
  rw [← Finset.prod_fiberwise univ H (fun i => h (H i))]
  apply Finset.prod_congr rfl
  intro f _
  rw [Finset.prod_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), prod_const]

lemma prod_wt_eqE {a : Fin 3 × Cls → ℕ} (G : Slot a → Fin 4) :
    ∏ s, wt 40 s.1.2 (G s) = ∏ g : Fin 3 × Cls, ∏ f, wt 40 g.2 f ^ cntE G g.1 g.2 f := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro g _
  exact prod_comp_fin4E (fun i => G ⟨g, i⟩) (wt 40 g.2)

lemma card_cntE (a : Fin 3 × Cls → ℕ) (m : Fin 3 → Cls → Fin 4 → ℕ)
    (hm : ∀ g : Fin 3 × Cls, ∑ f, m g.1 g.2 f = a g) :
    #(univ.filter (fun G : Slot a → Fin 4 => cntE G = m)) =
      ∏ g : Fin 3 × Cls, Nat.multinomial univ (m g.1 g.2) := by
  have h1 : #(univ.filter (fun G : Slot a → Fin 4 => cntE G = m)) =
      #(univ.filter (fun H : (g : Fin 3 × Cls) → Fin (a g) → Fin 4 =>
        ∀ g, ∀ f, #(univ.filter (fun i => H g i = f)) = m g.1 g.2 f)) := by
    apply Finset.card_equiv (Equiv.piCurry (fun _ _ => Fin 4))
    intro G
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h g f
      rw [← h]
      rfl
    · intro h
      funext k c f
      exact h (k, c) f
  have h2 : univ.filter (fun H : (g : Fin 3 × Cls) → Fin (a g) → Fin 4 =>
        ∀ g, ∀ f, #(univ.filter (fun i => H g i = f)) = m g.1 g.2 f) =
      Fintype.piFinset (fun g => univ.filter (fun τ : Fin (a g) → Fin 4 =>
        ∀ f, #(univ.filter (fun i => τ i = f)) = m g.1 g.2 f)) := by
    ext H
    simp [Fintype.mem_piFinset]
  rw [h1, h2, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro g _
  have hc := card_fibre_multE (D := Fin (a g)) (C := Fin 4) (m g.1 g.2)
    (by rw [hm g, Fintype.card_fin])
  convert hc

lemma row_identE (a : ℕ) (m : Fin 4 → ℕ) (hm : ∑ f, m f = a) (l e : ℝ) (w : Fin 4 → ℝ) :
    ((a.factorial : ℝ))⁻¹ * l ^ a * (Nat.multinomial univ m : ℝ) * e * ∏ f, w f ^ m f =
      e * ∏ f, (l * w f) ^ m f / ((m f).factorial : ℝ) := by
  have hspec := Nat.multinomial_spec (univ : Finset (Fin 4)) m
  rw [hm] at hspec
  have hc : (∏ f, ((m f).factorial : ℝ)) * (Nat.multinomial univ m : ℝ) = a.factorial := by
    exact_mod_cast hspec
  have hP : (∏ f, ((m f).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun f _ => by positivity)
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum, hm]
  have hmult : (Nat.multinomial univ m : ℝ) = a.factorial * (∏ f, ((m f).factorial : ℝ))⁻¹ := by
    rw [← hc]
    field_simp
  rw [hmult]
  field_simp

/-- Step 2: the pattern maps with given counts contribute exactly `Qw`. -/
lemma fibre_eqE (κ : Fin 3 → Bool) (a : Fin 3 × Cls → ℕ) (m : Fin 3 → Cls → Fin 4 → ℕ)
    (hm : ∀ g : Fin 3 × Cls, ∑ f, m g.1 g.2 f = a g) :
    ∑ G ∈ univ.filter (fun G : Slot a → Fin 4 => cntE G = m),
      (if openTree κ (cntE G) then 0 else ApreE a * ∏ s, wt 40 s.1.2 (G s)) =
    if openTree κ m then 0 else Qw 40 m := by
  have h1 : ∀ G ∈ univ.filter (fun G : Slot a → Fin 4 => cntE G = m),
      (if openTree κ (cntE G) then 0 else ApreE a * ∏ s, wt 40 s.1.2 (G s)) =
      (if openTree κ m then 0 else
        ApreE a * ∏ g : Fin 3 × Cls, ∏ f, wt 40 g.2 f ^ m g.1 g.2 f) := by
    intro G hG
    have hG' := (mem_filter.1 hG).2
    rw [prod_wt_eqE, hG']
  rw [Finset.sum_congr rfl h1, sum_const, card_cntE a m hm, nsmul_eq_mul]
  by_cases ho : openTree κ m
  · rw [if_pos ho, if_pos ho, mul_zero]
  · rw [if_neg ho, if_neg ho]
    have hexp : Real.exp (-(3 * ∑ c, lam c)) = ∏ g : Fin 3 × Cls, Real.exp (-lam g.2) := by
      rw [← Real.exp_sum]
      congr 1
      have hs : ∑ g : Fin 3 × Cls, -lam g.2 = ∑ _k : Fin 3, ∑ c : Cls, -lam c :=
        Fintype.sum_prod_type _
      rw [hs]
      simp only [Finset.sum_neg_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hQ : Qw 40 m = ∏ g : Fin 3 × Cls, (Real.exp (-lam g.2) *
        ∏ f, (lam g.2 * wt 40 g.2 f) ^ (m g.1 g.2 f) / ((m g.1 g.2 f).factorial : ℝ)) := by
      rw [Qw, Fintype.prod_prod_type]
    rw [hQ, ApreE, hexp, Nat.cast_prod]
    rw [← Finset.prod_congr rfl (fun g _ => row_identE (a g) (m g.1 g.2) (hm g) (lam g.2)
      (Real.exp (-lam g.2)) (wt 40 g.2))]
    simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    ring

/-- For a fixed shape `a`, the bounded count arrays with row sums `a` are dominated. -/
lemma fibre_leE (κ : Fin 3 → Bool) (a : Fin 3 × Cls → Fin 161) :
    ∑ m : Fin 3 → Cls → Fin 4 → Fin 41, (if rowE m = a then
      (if openTree κ (fun k c f => (m k c f : ℕ)) then 0
        else Qw 40 (fun k c f => (m k c f : ℕ))) else 0) ≤
    ∑ G : Slot (fun g => (a g : ℕ)) → Fin 4,
      (if openTree κ (cntE G) then 0
        else ApreE (fun g => (a g : ℕ)) * ∏ s, wt 40 s.1.2 (G s)) := by
  have hinj : Function.Injective (fun (m : Fin 3 → Cls → Fin 4 → Fin 41) (k : Fin 3) (c : Cls)
      (f : Fin 4) => (m k c f : ℕ)) := by
    intro m m' h
    funext k c f
    exact Fin.ext (congrFun (congrFun (congrFun h k) c) f)
  have hF : ∀ G : Slot (fun g => (a g : ℕ)) → Fin 4, 0 ≤ (if openTree κ (cntE G) then 0
        else ApreE (fun g => (a g : ℕ)) * ∏ s, wt 40 s.1.2 (G s)) := by
    intro G
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (ApreE_nonneg _) (Finset.prod_nonneg (fun s _ => wt_nonneg _ _ _))
  have h1 : ∀ m : Fin 3 → Cls → Fin 4 → Fin 41, (if rowE m = a then
      (if openTree κ (fun k c f => (m k c f : ℕ)) then 0
        else Qw 40 (fun k c f => (m k c f : ℕ))) else 0) ≤
      ∑ G ∈ univ.filter (fun G : Slot (fun g => (a g : ℕ)) → Fin 4 =>
          cntE G = (fun k c f => (m k c f : ℕ))),
        (if openTree κ (cntE G) then 0
          else ApreE (fun g => (a g : ℕ)) * ∏ s, wt 40 s.1.2 (G s)) := by
    intro m
    by_cases hr : rowE m = a
    · rw [if_pos hr]
      have hsum : ∀ g : Fin 3 × Cls, ∑ f, (m g.1 g.2 f : ℕ) = (a g : ℕ) := by
        intro g
        have := congrArg (fun r : Fin 3 × Cls → Fin 161 => ((r g : Fin 161) : ℕ)) hr
        exact this
      exact (fibre_eqE κ (fun g => (a g : ℕ)) (fun k c f => (m k c f : ℕ)) hsum).ge
    · rw [if_neg hr]
      exact Finset.sum_nonneg (fun G _ => hF G)
  refine (Finset.sum_le_sum (fun m _ => h1 m)).trans ?_
  rw [← Finset.sum_image (f := fun μ => ∑ G ∈ univ.filter (fun G : Slot (fun g => (a g : ℕ)) → Fin 4 =>
          cntE G = μ), (if openTree κ (cntE G) then 0
          else ApreE (fun g => (a g : ℕ)) * ∏ s, wt 40 s.1.2 (G s)))
    (fun x _ y _ h => hinj h)]
  apply Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
  intro y _
  exact Finset.sum_nonneg (fun G _ => hF G)

theorem sum_Qw_le_Tinf (κ : Fin 3 → Bool) :
    (∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
        if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ))) ≤
      ∑ a : Fin 3 × Cls → Fin 161, ∑ cc : Slot (fun g => (a g : ℕ)) × Fin 2 → Fin 41 × Fin 41,
        if openTree κ (mcount (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ)))) then 0
        else Tinf (fun g => (a g : ℕ)) (fun x => (((cc x).1 : ℕ), ((cc x).2 : ℕ))) := by
  have h0 : ∀ m : Fin 3 → Cls → Fin 4 → Fin 41,
      (if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ))) =
      ∑ a : Fin 3 × Cls → Fin 161, (if rowE m = a then
        (if openTree κ (fun k c f => (m k c f : ℕ)) then 0
          else Qw 40 (fun k c f => (m k c f : ℕ))) else 0) := by
    intro m
    rw [Finset.sum_ite_eq, if_pos (mem_univ _)]
  rw [Finset.sum_congr rfl (fun m _ => h0 m), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  rw [inner_eqE κ (fun g => (a g : ℕ))]
  exact fibre_leE κ a

end AlgE


/-! ## Generic machinery: pairing of a monoid algebra element with a test function,
fixed-point tables, convolution steps. -/

abbrev G2 := ℤ × ℤ
abbrev R2 := AddMonoidAlgebra ℝ G2

noncomputable def pr (P : R2) (Φ : G2 → ℝ) : ℝ := P.coeff.sum (fun g r => r * Φ g)

lemma pr_zero (Φ : G2 → ℝ) : pr 0 Φ = 0 := by
  simp [pr]

lemma pr_add (P Q : R2) (Φ : G2 → ℝ) : pr (P + Q) Φ = pr P Φ + pr Q Φ := by
  unfold pr
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma pr_sum {ι : Type*} (s : Finset ι) (P : ι → R2) (Φ : G2 → ℝ) :
    pr (∑ i ∈ s, P i) Φ = ∑ i ∈ s, pr (P i) Φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pr_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, pr_add, ih]

lemma pr_single (g : G2) (r : ℝ) (Φ : G2 → ℝ) : pr (AddMonoidAlgebra.single g r) Φ = r * Φ g := by
  unfold pr
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma pr_single_mul (g : G2) (r : ℝ) (P : R2) (Φ : G2 → ℝ) :
    pr (AddMonoidAlgebra.single g r * P) Φ = r * pr P (fun g' => Φ (g + g')) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [pr_zero]
  | add x y hx hy => rw [mul_add, pr_add, pr_add, hx, hy]; ring
  | single m r' =>
    rw [AddMonoidAlgebra.single_mul_single, pr_single, pr_single]; ring

/-- the generating polynomial of one coordinate with step `δ` and weights `h` -/
noncomputable def Qc (δ : G2) (h : ℕ → ℝ) : R2 :=
  ∑ j : Fin 41, AddMonoidAlgebra.single (((j : ℕ) : ℤ) • δ) (h j)

lemma pr_Qc_mul (δ : G2) (h : ℕ → ℝ) (P : R2) (Φ : G2 → ℝ) :
    pr (Qc δ h * P) Φ = ∑ j : Fin 41, h j * pr P (fun g => Φ (((j : ℕ) : ℤ) • δ + g)) := by
  unfold Qc
  rw [Finset.sum_mul, pr_sum]
  exact Finset.sum_congr rfl (fun j _ => pr_single_mul _ _ _ _)

/-! ### tables -/

abbrev Tab := ℤ × List ℕ

def tv (T : Tab) (v : ℤ) : ℕ := if T.1 ≤ v then T.2.getD (v - T.1).toNat 0 else 0

noncomputable def meas (T : Tab) (ψ : ℤ → ℝ) : ℝ :=
  ∑ i ∈ range T.2.length, (T.2.getD i 0 : ℝ) * ψ (T.1 + i)

lemma meas_nonneg (T : Tab) (ψ : ℤ → ℝ) (hψ : ∀ v, 0 ≤ ψ v) : 0 ≤ meas T ψ :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hψ _))

lemma meas_mono (T : Tab) (ψ φ : ℤ → ℝ) (h : ∀ v, ψ v ≤ φ v) : meas T ψ ≤ meas T φ :=
  Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _))

lemma meas_const_mul (T : Tab) (c : ℝ) (ψ : ℤ → ℝ) :
    meas T (fun v => c * ψ v) = c * meas T ψ := by
  unfold meas; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)

lemma meas_sum {ι : Type*} (s : Finset ι) (T : Tab) (c : ι → ℝ) (F : ι → ℤ → ℝ) :
    meas T (fun v => ∑ j ∈ s, c j * F j v) = ∑ j ∈ s, c j * meas T (F j) := by
  unfold meas
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

lemma tv_self (T : Tab) (i : ℕ) : tv T (T.1 + i) = T.2.getD i 0 := by
  unfold tv
  rw [if_pos (by omega)]
  congr 1
  omega

lemma tv_mem (T : Tab) (v : ℤ) (h : tv T v ≠ 0) :
    v ∈ (range T.2.length).map ⟨fun i : ℕ => T.1 + (i : ℤ), fun a b h => by simpa using h⟩ := by
  unfold tv at h
  split_ifs at h with h1
  · rw [Finset.mem_map]
    refine ⟨(v - T.1).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      by_contra hc
      push Not at hc
      exact h (List.getD_eq_default _ _ hc)
    · show T.1 + ((v - T.1).toNat : ℤ) = v; omega
  · exact absurd rfl h

lemma tv_shift (T : Tab) (a : ℤ) (n : ℕ) (F : ℤ → ℝ) (hF : ∀ v, 0 ≤ F v) :
    ∑ i ∈ range n, (tv T (a + i) : ℝ) * F (a + i) ≤
      ∑ i ∈ range T.2.length, (T.2.getD i 0 : ℝ) * F (T.1 + i) := by
  set f : ℤ → ℝ := fun v => (tv T v : ℝ) * F v with hf
  let ea : ℕ ↪ ℤ := ⟨fun i : ℕ => a + (i : ℤ), fun x y h => by simpa using h⟩
  let el : ℕ ↪ ℤ := ⟨fun i : ℕ => T.1 + (i : ℤ), fun x y h => by simpa using h⟩
  have e1 : ∑ i ∈ range n, (tv T (a + i) : ℝ) * F (a + i) = ∑ v ∈ (range n).map ea, f v := by
    rw [Finset.sum_map]; rfl
  have e2 : ∑ i ∈ range T.2.length, (T.2.getD i 0 : ℝ) * F (T.1 + i) =
      ∑ v ∈ (range T.2.length).map el, f v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun i _ => by
      show _ = (tv T (T.1 + i) : ℝ) * F (T.1 + i); rw [tv_self])
  rw [e1, e2]
  have hf0 : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (hF v)
  rw [← Finset.sum_filter_of_ne (s := (range n).map ea) (f := f)
    (p := fun v => v ∈ (range T.2.length).map el)
    (fun v _ hv => by
      have : tv T v ≠ 0 := by
        intro h0; apply hv; simp [hf, h0]
      exact tv_mem T v this)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.1 hv).2)
    (fun v _ _ => hf0 v)

/-- convolution check: `T'(u) * D ≤ ∑_j H[j] * T(u - s j)` on the range of `T'` -/
def convOK (T T' : Tab) (H : List ℕ) (s : ℤ) (D : ℕ) : Bool :=
  (List.range T'.2.length).all fun i =>
    decide (T'.2.getD i 0 * D ≤ ∑ j ∈ range H.length, H.getD j 0 * tv T (T'.1 + i - s * j))

lemma conv_le (T T' : Tab) (H : List ℕ) (s : ℤ) (D : ℕ) (hc : convOK T T' H s D = true)
    (ψ : ℤ → ℝ) (hψ : ∀ v, 0 ≤ ψ v) :
    (D : ℝ) * meas T' ψ ≤ ∑ j ∈ range H.length, (H.getD j 0 : ℝ) * meas T (fun v => ψ (v + s * j)) := by
  unfold convOK at hc
  rw [List.all_eq_true] at hc
  have key : ∀ i ∈ range T'.2.length, (D : ℝ) * ((T'.2.getD i 0 : ℝ) * ψ (T'.1 + i)) ≤
      ∑ j ∈ range H.length, (H.getD j 0 : ℝ) * ((tv T (T'.1 + i - s * j) : ℝ) * ψ (T'.1 + i)) := by
    intro i hi
    have h1 := hc i (List.mem_range.2 (Finset.mem_range.1 hi))
    rw [decide_eq_true_eq] at h1
    have h2 : ((T'.2.getD i 0 * D : ℕ) : ℝ) ≤
        ((∑ j ∈ range H.length, H.getD j 0 * tv T (T'.1 + i - s * j) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    calc (D : ℝ) * ((T'.2.getD i 0 : ℝ) * ψ (T'.1 + i))
        = ((T'.2.getD i 0 : ℝ) * D) * ψ (T'.1 + i) := by ring
      _ ≤ (∑ j ∈ range H.length, (H.getD j 0 : ℝ) * (tv T (T'.1 + i - s * j) : ℝ)) * ψ (T'.1 + i) :=
          mul_le_mul_of_nonneg_right h2 (hψ _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have hj : ∀ j : ℕ, ∑ i ∈ range T'.2.length, (tv T (T'.1 + i - s * j) : ℝ) * ψ (T'.1 + i) ≤
      meas T (fun v => ψ (v + s * j)) := by
    intro j
    have h1 := tv_shift T (T'.1 - s * j) T'.2.length (fun v => ψ (v + s * j)) (fun v => hψ _)
    calc ∑ i ∈ range T'.2.length, (tv T (T'.1 + i - s * j) : ℝ) * ψ (T'.1 + i)
        = ∑ i ∈ range T'.2.length, (tv T (T'.1 - s * j + i) : ℝ) * ψ (T'.1 - s * j + i + s * j) :=
          Finset.sum_congr rfl (fun i _ => by
            rw [show T'.1 - s * j + (i : ℤ) + s * j = T'.1 + i by ring,
              show T'.1 - s * (j : ℤ) + (i : ℤ) = T'.1 + i - s * j by ring])
      _ ≤ meas T (fun v => ψ (v + s * j)) := h1
  rw [show (D : ℝ) * meas T' ψ = ∑ i ∈ range T'.2.length, (D : ℝ) * ((T'.2.getD i 0 : ℝ) * ψ (T'.1 + i))
    by unfold meas; rw [Finset.mul_sum]]
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hj j) (Nat.cast_nonneg _)

noncomputable def SCr : ℝ := ((2 : ℕ) ^ 64 : ℕ)

def SC : ℕ := 2 ^ 64

/-- one coordinate absorbed into a one-dimensional table -/
lemma inner_bound (T T' : Tab) (H : List ℕ) (s : ℤ) (D : ℕ) (hc : convOK T T' H s D = true)
    (h : ℕ → ℝ) (h0 : ∀ j, 0 ≤ h j) (hH : H.length ≤ 41)
    (hlb : ∀ j < H.length, (H.getD j 0 : ℝ) / SC ≤ h j)
    (G : ℤ → ℝ) (hG : ∀ v, 0 ≤ G v) :
    (D : ℝ) / SC * meas T' G ≤ ∑ j : Fin 41, h j * meas T (fun v => G (v + s * (j : ℕ))) := by
  have hS : (0 : ℝ) < SC := by unfold SC; positivity
  have e1 := conv_le T T' H s D hc G hG
  have hr := Fin.sum_univ_eq_sum_range (fun j => h j * meas T (fun v => G (v + s * (j : ℕ)))) 41
  beta_reduce at hr
  rw [hr]
  calc (D : ℝ) / SC * meas T' G = ((D : ℝ) * meas T' G) / SC := by ring
    _ ≤ (∑ j ∈ range H.length, (H.getD j 0 : ℝ) * meas T (fun v => G (v + s * j))) / SC :=
        div_le_div_of_nonneg_right e1 hS.le
    _ = ∑ j ∈ range H.length, ((H.getD j 0 : ℝ) / SC) * meas T (fun v => G (v + s * j)) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ ∑ j ∈ range H.length, h j * meas T (fun v => G (v + s * j)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact mul_le_mul_of_nonneg_right (hlb j (Finset.mem_range.1 hj))
          (meas_nonneg _ _ (fun v => hG _))
    _ ≤ ∑ j ∈ range 41, h j * meas T (fun v => G (v + s * j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hH)
          (fun j _ _ => mul_nonneg (h0 j) (meas_nonneg _ _ (fun v => hG _)))

/-! ### the three-table domination predicate -/

noncomputable def meas3 (A B C : Tab) (Φ : G2 → ℝ) : ℝ :=
  meas A (fun v => meas B (fun p => meas C (fun q => Φ (v + p, v + q))))

lemma meas3_nonneg (A B C : Tab) (Φ : G2 → ℝ) (hΦ : ∀ g, 0 ≤ Φ g) : 0 ≤ meas3 A B C Φ :=
  meas_nonneg _ _ (fun _ => meas_nonneg _ _ (fun _ => meas_nonneg _ _ (fun _ => hΦ _)))

def Dom3 (P : R2) (A B C : Tab) (kn kd : ℕ) : Prop :=
  ∀ Φ : G2 → ℝ, (∀ g, 0 ≤ Φ g) → (kn : ℝ) / kd * meas3 A B C Φ ≤ pr P Φ

lemma dom3_base : Dom3 1 (0, [1]) (0, [1]) (0, [1]) 1 1 := by
  intro Φ _
  rw [AddMonoidAlgebra.one_def, pr_single]
  simp [meas3, meas]
  exact le_rfl

lemma stepA {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (s : ℤ) (h : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ h j) (H : List ℕ) (hH : H.length ≤ 41)
    (hlb : ∀ j < H.length, (H.getD j 0 : ℝ) / SC ≤ h j) (A' : Tab) (D : ℕ)
    (hc : convOK A A' H s D = true) :
    Dom3 (Qc (s, s) h * P) A' B C (kn * D) (kd * SC) := by
  intro Φ hΦ
  rw [pr_Qc_mul]
  set G : ℤ → ℝ := fun v => meas B (fun p => meas C (fun q => Φ (v + p, v + q))) with hG
  have hG0 : ∀ v, 0 ≤ G v := fun v => meas_nonneg _ _ (fun p => meas_nonneg _ _ (fun q => hΦ _))
  have hk : (0 : ℝ) ≤ (kn : ℝ) / kd := by positivity
  have e : ∀ j : Fin 41, meas3 A B C (fun g => Φ (((j : ℕ) : ℤ) • (s, s) + g)) =
      meas A (fun v => G (v + s * (j : ℕ))) := by
    intro j
    simp only [meas3, hG]
    congr 1; funext v; congr 1; funext p; congr 1; funext q
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  calc ((kn * D : ℕ) : ℝ) / ((kd * SC : ℕ) : ℝ) * meas3 A' B C Φ
      = (kn : ℝ) / kd * ((D : ℝ) / SC * meas A' G) := by
        push_cast; rw [mul_div_mul_comm, mul_assoc]; rfl
    _ ≤ (kn : ℝ) / kd * ∑ j : Fin 41, h j * meas A (fun v => G (v + s * (j : ℕ))) :=
        mul_le_mul_of_nonneg_left (inner_bound A A' H s D hc h h0 hH hlb G hG0) hk
    _ = ∑ j : Fin 41, h j * ((kn : ℝ) / kd * meas3 A B C (fun g => Φ (((j : ℕ) : ℤ) • (s, s) + g))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [e]; ring)
    _ ≤ _ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hP _ (fun g => hΦ _)) (h0 j))

lemma stepB {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (s : ℤ) (h : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ h j) (H : List ℕ) (hH : H.length ≤ 41)
    (hlb : ∀ j < H.length, (H.getD j 0 : ℝ) / SC ≤ h j) (B' : Tab) (D : ℕ)
    (hc : convOK B B' H s D = true) :
    Dom3 (Qc (s, 0) h * P) A B' C (kn * D) (kd * SC) := by
  intro Φ hΦ
  rw [pr_Qc_mul]
  set G : ℤ → ℤ → ℝ := fun v p => meas C (fun q => Φ (v + p, v + q)) with hG
  have hG0 : ∀ v p, 0 ≤ G v p := fun v p => meas_nonneg _ _ (fun q => hΦ _)
  have hk : (0 : ℝ) ≤ (kn : ℝ) / kd := by positivity
  have e : ∀ j : Fin 41, meas3 A B C (fun g => Φ (((j : ℕ) : ℤ) • (s, 0) + g)) =
      meas A (fun v => meas B (fun p => G v (p + s * (j : ℕ)))) := by
    intro j
    simp only [meas3, hG]
    congr 1; funext v; congr 1; funext p; congr 1; funext q
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  calc ((kn * D : ℕ) : ℝ) / ((kd * SC : ℕ) : ℝ) * meas3 A B' C Φ
      = (kn : ℝ) / kd * meas A (fun v => (D : ℝ) / SC * meas B' (G v)) := by
        rw [meas_const_mul]; push_cast; rw [mul_div_mul_comm, mul_assoc]; rfl
    _ ≤ (kn : ℝ) / kd * meas A (fun v => ∑ j : Fin 41, h j * meas B (fun p => G v (p + s * (j : ℕ)))) :=
        mul_le_mul_of_nonneg_left (meas_mono _ _ _ (fun v =>
          inner_bound B B' H s D hc h h0 hH hlb (G v) (hG0 v))) hk
    _ = ∑ j : Fin 41, h j * ((kn : ℝ) / kd * meas3 A B C (fun g => Φ (((j : ℕ) : ℤ) • (s, 0) + g))) := by
        rw [meas_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [e]; ring)
    _ ≤ _ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hP _ (fun g => hΦ _)) (h0 j))

lemma stepC {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (s : ℤ) (h : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ h j) (H : List ℕ) (hH : H.length ≤ 41)
    (hlb : ∀ j < H.length, (H.getD j 0 : ℝ) / SC ≤ h j) (C' : Tab) (D : ℕ)
    (hc : convOK C C' H s D = true) :
    Dom3 (Qc (0, s) h * P) A B C' (kn * D) (kd * SC) := by
  intro Φ hΦ
  rw [pr_Qc_mul]
  set G : ℤ → ℤ → ℤ → ℝ := fun v p q => Φ (v + p, v + q) with hG
  have hk : (0 : ℝ) ≤ (kn : ℝ) / kd := by positivity
  have e : ∀ j : Fin 41, meas3 A B C (fun g => Φ (((j : ℕ) : ℤ) • (0, s) + g)) =
      meas A (fun v => meas B (fun p => meas C (fun q => G v p (q + s * (j : ℕ))))) := by
    intro j
    simp only [meas3, hG]
    congr 1; funext v; congr 1; funext p; congr 1; funext q
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  calc ((kn * D : ℕ) : ℝ) / ((kd * SC : ℕ) : ℝ) * meas3 A B C' Φ
      = (kn : ℝ) / kd * meas A (fun v => meas B (fun p => (D : ℝ) / SC * meas C' (G v p))) := by
        simp_rw [meas_const_mul]; push_cast; rw [mul_div_mul_comm, mul_assoc]; rfl
    _ ≤ (kn : ℝ) / kd * meas A (fun v => meas B (fun p =>
          ∑ j : Fin 41, h j * meas C (fun q => G v p (q + s * (j : ℕ))))) :=
        mul_le_mul_of_nonneg_left (meas_mono _ _ _ (fun v => meas_mono _ _ _ (fun p =>
          inner_bound C C' H s D hc h h0 hH hlb (G v p) (fun q => hΦ _)))) hk
    _ = ∑ j : Fin 41, h j * ((kn : ℝ) / kd * meas3 A B C (fun g => Φ (((j : ℕ) : ℤ) • (0, s) + g))) := by
        simp_rw [meas_sum]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [e]; ring)
    _ ≤ _ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hP _ (fun g => hΦ _)) (h0 j))

lemma step0 {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (h : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ h j) (H : List ℕ) (hH : H.length ≤ 41)
    (hlb : ∀ j < H.length, (H.getD j 0 : ℝ) / SC ≤ h j) (cc : ℕ)
    (hc : cc ≤ ∑ j ∈ range H.length, H.getD j 0) :
    Dom3 (Qc 0 h * P) A B C (kn * cc) (kd * SC) := by
  intro Φ hΦ
  rw [pr_Qc_mul]
  have hS : (0 : ℝ) < SC := by unfold SC; positivity
  have hk : (0 : ℝ) ≤ (kn : ℝ) / kd := by positivity
  have hm := meas3_nonneg A B C Φ hΦ
  have e : ∀ j : Fin 41, pr P (fun g => Φ (((j : ℕ) : ℤ) • (0 : G2) + g)) = pr P Φ := by
    intro j; simp
  simp_rw [e]
  rw [← Finset.sum_mul]
  have hsum : (cc : ℝ) / SC ≤ ∑ j : Fin 41, h j := by
    have hr := Fin.sum_univ_eq_sum_range (fun j => h j) 41
    beta_reduce at hr
    rw [hr]
    calc (cc : ℝ) / SC ≤ (∑ j ∈ range H.length, (H.getD j 0 : ℝ)) / SC := by
          refine div_le_div_of_nonneg_right ?_ hS.le
          exact_mod_cast hc
      _ = ∑ j ∈ range H.length, (H.getD j 0 : ℝ) / SC := by rw [Finset.sum_div]
      _ ≤ ∑ j ∈ range H.length, h j :=
          Finset.sum_le_sum (fun j hj => hlb j (Finset.mem_range.1 hj))
      _ ≤ ∑ j ∈ range 41, h j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hH)
            (fun j _ _ => h0 j)
  have hsum0 : 0 ≤ ∑ j : Fin 41, h j := Finset.sum_nonneg (fun j _ => h0 j)
  calc ((kn * cc : ℕ) : ℝ) / ((kd * SC : ℕ) : ℝ) * meas3 A B C Φ
      = (cc : ℝ) / SC * ((kn : ℝ) / kd * meas3 A B C Φ) := by
        push_cast; rw [mul_div_mul_comm]; ring
    _ ≤ (∑ j : Fin 41, h j) * ((kn : ℝ) / kd * meas3 A B C Φ) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg hk hm)
    _ ≤ (∑ j : Fin 41, h j) * pr P Φ := mul_le_mul_of_nonneg_left (hP Φ hΦ) hsum0


def clipE (v : ℤ) : ℤ := max (-1) (min v 2)
def clipD (v : ℤ) : ℤ := max (-2) (min v 2)

def thr (δ : Cls) : ℤ := (if δ = (true, 0) then 1 else 0) - (if δ = (false, 0) then 1 else 0)

lemma clipE_lt (t v : ℤ) (h1 : -1 ≤ t) (h2 : t ≤ 1) : t < clipE v ↔ t < v := by
  unfold clipE; simp only [max_def, min_def]; split_ifs <;> omega

lemma flipR_eqC (δ : Cls) (x y : ℕ) : flipR δ x y = decide (thr δ < clipE ((x : ℤ) - y)) := by
  have h1 : -1 ≤ thr δ := by unfold thr; split_ifs <;> omega
  have h2 : thr δ ≤ 1 := by unfold thr; split_ifs <;> omega
  rw [Bool.eq_iff_iff, decide_eq_true_iff, clipE_lt _ _ h1 h2]
  unfold flipR thr
  rw [decide_eq_true_iff]
  split_ifs <;> omega

/-- the open predicate in terms of the statistics `e k = a00 - a10` and `d k` -/
def openZ (κ : Fin 3 → Bool) (e d : Fin 3 → ℤ) : Prop :=
  let b1 : Fin 3 → Bool := fun k => !(decide (thr (rcls κ k) < clipE (e k)))
  let sat1 : Fin 3 → Bool := fun k => b1 k == κ k
  let critR : Fin 3 → ℕ := fun k =>
    if sat1 k = true ∧ ∀ k', k' ≠ k → sat1 k' = false then 1 else 0
  let unsR : ℕ := if ∀ k', sat1 k' = false then 1 else 0
  let b2 : Fin 3 → Bool := fun k =>
    if ((critR k : ℕ) : ℤ) - ((unsR : ℕ) : ℤ) < (if b1 k then clipD (d k) else -clipD (d k))
    then !b1 k else b1 k
  ∀ k, b2 k ≠ κ k

instance (κ : Fin 3 → Bool) (e d : Fin 3 → ℤ) : Decidable (openZ κ e d) := by
  unfold openZ; infer_instance

def Tc (y : Cls → Fin 4 → ℕ) : ℕ := y (true, 0) 0 + y (true, 1) 1 + y (true, 2) 3
def Fc (y : Cls → Fin 4 → ℕ) : ℕ := y (false, 0) 0 + y (false, 1) 1 + y (false, 2) 3
def eS (y : Cls → Fin 4 → ℕ) : ℤ := ((∑ f, y (false, 0) f : ℕ) : ℤ) - ((∑ f, y (true, 0) f : ℕ) : ℤ)
def dS (y : Cls → Fin 4 → ℕ) : ℤ := (Fc y : ℤ) - (Tc y : ℤ)

lemma fb00 : fb 0 0 = false := by decide
lemma fb01 : fb 0 1 = false := by decide
lemma fb10 : fb 1 0 = true := by decide
lemma fb11 : fb 1 1 = false := by decide
lemma fb20 : fb 2 0 = false := by decide
lemma fb21 : fb 2 1 = true := by decide
lemma fb30 : fb 3 0 = true := by decide
lemma fb31 : fb 3 1 = true := by decide

lemma crit_eq (y : Cls → Fin 4 → ℕ) (b : Bool) :
    (∑ c : Cls, ∑ f : Fin 4, if (b == c.1) = true ∧ ((!(fb f 0)) == msign c 0) = false ∧
      ((!(fb f 1)) == msign c 1) = false then y c f else 0) = if b then Tc y else Fc y := by
  cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, msign,
    fb00, fb01, fb10, fb11, fb20, fb21, fb30, fb31, Tc, Fc]

lemma uns_eq (y : Cls → Fin 4 → ℕ) (b : Bool) :
    (∑ c : Cls, ∑ f : Fin 4, if (b == c.1) = false ∧ ((!(fb f 0)) == msign c 0) = false ∧
      ((!(fb f 1)) == msign c 1) = false then y c f else 0) = if b then Fc y else Tc y := by
  cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, msign,
    fb00, fb01, fb10, fb11, fb20, fb21, fb30, fb31, Tc, Fc]

lemma b2_eq (B : Bool) (y : Cls → Fin 4 → ℕ) (p q : Prop) [Decidable p] [Decidable q] :
    (if (if B = true then Tc y else Fc y) + (if p then 1 else 0) <
        (if B = true then Fc y else Tc y) + (if q then 1 else 0) then !B else B) =
      (if (((if p then 1 else 0 : ℕ) : ℤ) - ((if q then 1 else 0 : ℕ) : ℤ)) <
        (if B = true then clipD (dS y) else -clipD (dS y)) then !B else B) := by
  have key : ((if B = true then Tc y else Fc y) + (if p then 1 else 0) <
        (if B = true then Fc y else Tc y) + (if q then 1 else 0)) ↔
      ((((if p then 1 else 0 : ℕ) : ℤ) - ((if q then 1 else 0 : ℕ) : ℤ)) <
        (if B = true then clipD (dS y) else -clipD (dS y))) := by
    unfold dS clipD
    generalize Tc y = a
    generalize Fc y = b
    cases B <;> by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, if_true, if_false] <;>
      (try simp) <;> omega
  by_cases h : ((if B = true then Tc y else Fc y) + (if p then 1 else 0) <
        (if B = true then Fc y else Tc y) + (if q then 1 else 0))
  · rw [if_pos h, if_pos (key.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]

lemma openTree_iffC (κ : Fin 3 → Bool) (m : Fin 3 → Cls → Fin 4 → ℕ) :
    openTree κ m ↔ openZ κ (fun k => eS (m k)) (fun k => dS (m k)) := by
  have hb : ∀ k, flipR (rcls κ k) (∑ f, m k (false, 0) f) (∑ f, m k (true, 0) f) =
      decide (thr (rcls κ k) < clipE (eS (m k))) := fun k => flipR_eqC _ _ _
  unfold openTree openZ
  simp only [hb, crit_eq, uns_eq, b2_eq]


def l9 : ℕ := 14730024326160498351

def pzL : List ℕ := [9392278184433475225, 6339787774492595777, 2139678373891251074, 481427634125531491, 81240913258683439, 10967523289922264, 1233846370116254, 118978042832638, 10038772364003, 752907927300, 50821285092, 3118578857, 175420060, 9108349, 439152, 19761, 833, 33, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def puL : List ℕ := [790482217330423293, 2490018984590833373, 3921779900730562563, 4117868895767090692, 3242821755416583920, 2042977705912447869, 1072563295604035131, 482653483021815809, 190044808939839974, 66515683128943991, 20952440185617357, 6000016962244970, 1575004452589304, 381635694281254, 85868031213282, 18032286554789, 3550106415474, 657813835808, 115117421266, 19085256683, 3005927927, 450889189, 64559133, 8841794, 1160485, 146221, 17715, 2066, 232, 25]

def qnL : List ℕ := [15710656016814729240, 2736088056894822335, 18229897573547611008, 216846500161940567, 17546842563140130922, 899901510569420653]

def hnAll : List (List ℕ) := [
  [18446744073709551616, 9031766270371586135, 2211035227590111313, 360850552837532980, 44169283190846281, 4325171320375497, 352943372995383, 24686524925354, 1510855535417, 82192728608, 4024263094, 179121059, 7308333, 275250, 9626, 314, 9],
  [18446744073709551616, 1572926540978356078, 67060558042875446, 1906051481261873, 40631546566811, 692918357196, 9847353643, 119952751, 1278524, 12113, 103],
  [18446744073709551616, 1572926540978356078, 67060558042875446, 1906051481261873, 40631546566811, 692918357196, 9847353643, 119952751, 1278524, 12113, 103],
  [18446744073709551616, 273932897425648993, 2033942466816072, 10067969192931, 37377164788, 111009672, 274747, 582, 1],
  [18446744073709551616, 109245620296914115212, 323488131736668623136, 638588964879148213201, 945465596858549512363, 1119850475352029527360, 1105332909796845792308, 935145898011247495471, 692267110174971326938, 455528445441680056837, 269773827762320863575, 145241739414356930258, 71679424166141387485, 32653930789445076335, 13813118726965763713, 5453619050720778608, 2018594696435398103, 703209159548479196, 231364288842571806, 72115237441774942, 21354104051386848, 6022077943627561, 1621093274088657, 417411567566387, 103000077402293, 24399552140977, 5557670811209, 1219027120069, 257833680874, 52653344598, 10394150982, 1985690872, 367490379, 65950234, 11487399, 1943739, 319756, 51180, 7976, 1211, 179],
  [18446744073709551616, 1299487850868709350, 45771456139028924, 1074795836265556, 18928599619131, 266686469338, 3131138170, 31510601, 277472, 2171, 15],
  [18446744073709551616, 5602734416435833882, 850844810761286789, 86140901708722036, 6540782925401368, 397319651209458, 20112641335353, 872672685409, 33131546611, 1118097081, 33959385, 937664, 23732, 554, 12],
  [18446744073709551616, 66645100151516218, 120388979118970, 144981964269, 130949091, 94619, 56],
  [18446744073709551616, 33798954302089145115, 30963982243967494635, 18911200384789654504, 8662488012100180940, 3174360042004873925, 969367544116824725, 253731260065779632, 58112228570712612, 11830648812638325, 2167664694564265, 361062978530263, 55129652613118, 7770079190441, 1016906330197, 124214768187, 14224492872, 1533103277, 156056710, 15049164, 1378687, 120290, 10018, 798, 60, 4],
  [18446744073709551616, 1733401888269619922, 81442071680795449, 2550980275470940, 59927567824041, 1126253595870, 17638615085, 236780528, 2781221, 29038, 272, 2],
  [18446744073709551616, 1733401888269619922, 81442071680795449, 2550980275470940, 59927567824041, 1126253595870, 17638615085, 236780528, 2781221, 29038, 272, 2],
  [18446744073709551616, 88898670633456896, 214210529750321, 344108265653, 414582205, 399591, 320],
  [18446744073709551616, 52576151136583114624, 74925191602686777141, 71182899665106737943, 50720643114287540161, 28912378113621387565, 13734145127416251240, 5592070782367416892, 1992286263672166719, 630925817150043650, 179823881037789224, 46593329866144994, 11066532677395539, 2426259708153886, 493944686710730, 93854721815570, 16718804207872, 2803014588896, 443835382050, 66579018335, 9488038963, 1287734207, 166829412, 20673492, 2455114, 279898, 30682, 3238, 329, 32, 3],
  [18446744073709551616, 2696402937308297656, 197069704314023556, 9602043725503785, 350888194715499, 10258026621035, 249906550820, 5218487764, 95349792, 1548610, 22636, 300, 3],
  [18446744073709551616, 2696402937308297656, 197069704314023556, 9602043725503785, 350888194715499, 10258026621035, 249906550820, 5218487764, 95349792, 1548610, 22636, 300, 3],
  [18446744073709551616, 138286820985377394, 518336590506950, 1295244281144, 2427463802, 3639517, 4547, 4],
  [18446744073709551616, 67597908604178290231, 123855928975869978540, 151289603078317236036, 138599808193602895043, 101579521344155965630, 62039522823476782423, 32477601288419793022, 14876730514102428901, 6057292192070822750, 2219688647233808289, 739456980029979827, 225811057103334362, 63652488728095103, 16660993313962231, 4070269523957826, 932216364902464, 200946912787226, 40909330336156, 7890096348572, 1445658945876, 252266795457, 42019506421, 6694785206, 1022207217, 149834723, 21117993, 2866173, 375109, 47399, 5789, 684, 78, 8],
  [18446744073709551616, 3466803776539239844, 325768286723181796, 20407842203767520, 958841085184669, 36040115067859, 1128871365455, 30307907666, 711992644, 14867657, 279416, 4773, 74, 1],
  [18446744073709551616, 3466803776539239844, 325768286723181796, 20407842203767520, 958841085184669, 36040115067859, 1128871365455, 30307907666, 711992644, 14867657, 279416, 4773, 74, 1],
  [18446744073709551616, 177797341266913792, 856842119001285, 2752866125230, 6633315288, 12786926, 20540, 28],
  [18446744073709551616, 30043514935190351214, 24465368686591600699, 13281940462293968595, 5407948620265560300, 1761544308225638178, 478160107114356816, 111251613696319145, 22648912352051548, 4098603066907526, 667523992104104, 98833736266769, 13413897595182, 1680516005883, 195499493491, 21226842450, 2160709755, 207003901, 18729968, 1605515, 130742, 10139, 750, 53, 3],
  [18446744073709551616, 1540801678461884375, 64349291204579120, 1791634980852018, 37412485567333, 624990733619, 8700602913, 103819355, 1083965, 10060, 84],
  [18446744073709551616, 1540801678461884375, 64349291204579120, 1791634980852018, 37412485567333, 624990733619, 8700602913, 103819355, 1083965, 10060, 84],
  [18446744073709551616, 79021040563072796, 169252764247167, 241678233216, 258821629, 221744, 158]]

def NL : List ℕ := [253956474598762990641051242643946824206324125879365432300448, 54584809875748077840570925392570833633484830453140668782824, 10628627718494504404584711961514636331022573579141067848111, 944953474642522856701414280194983746405878832090088100129, 52483972775785006550471706296291726753965402923454281568, 2660962123876196624235926440708230227316646029579475848034, 10396413741248377674619018609039540000526740009158500885276, 20778402110331504839502174199697643940968762368631396995942, 3326207633935521986360886994266463179487743593353465482274, 257647242731982686898733292215789617358222344929380881778, 258229794850139820037332554355836018488682613528285223326, 1401106422015640195533354922004806648991986231020672081331, 4831719036323303732120362630136272623946010337433872041563, 6533576368859716102429540973720355150570581793249392145062, 895341682251283253520536430216541536654225605211952171013, 19167441398671493584881268984008697682032305185142461728, 130021637450897539550813040129468355375151375478346681976, 616566139061154036641344605002483415030632442463117107335, 1544593692194023475395362316402343698454069273797597453703, 2108764394085689090552499155865959756830080908960599836335]


/-! ## Numeric lower bounds for the weights -/

def lamN (c : Cls) : ℕ :=
  if c = (false, 0) then 27 else if c = (true, 0) then 126 else if c = (false, 1) then 252
  else if c = (true, 1) then 162 else if c = (false, 2) then 81 else 72

lemma lam_eq (c : Cls) : lam c = (lamN c : ℝ) / 40 := by
  match c with
  | (false, 0) => simp [lam, lamN]
  | (true, 0) => simp [lam, lamN]; norm_num
  | (false, 1) => simp [lam, lamN]; norm_num
  | (true, 1) => simp [lam, lamN]; norm_num
  | (false, 2) => simp [lam, lamN]
  | (true, 2) => simp [lam, lamN]; norm_num

lemma lam_nonneg (c : Cls) : 0 ≤ lam c := by rw [lam_eq]; positivity

lemma SC_pos : (0 : ℝ) < SC := by unfold SC; positivity

lemma exp9 : (l9 : ℝ) / SC ≤ Real.exp (-(9 / 40)) := by
  have h := Real.exp_bound' (x := 9 / 40) (by norm_num) (by norm_num) (n := 14) (by norm_num)
  have h2 : (∑ m ∈ range 14, (9 / 40 : ℝ) ^ m / (m.factorial : ℝ)) +
      (9 / 40 : ℝ) ^ 14 * ((14 : ℕ) + 1) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) ≤ (SC : ℝ) / l9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, SC, l9]
    norm_num
  have h3 : Real.exp (9 / 40) ≤ (SC : ℝ) / l9 := h.trans h2
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ (Real.exp_pos _) h3

lemma exp_mul9 (q : ℕ) : ((l9 : ℝ) / SC) ^ q ≤ Real.exp (-(q * (9 / 40))) := by
  rw [show -((q : ℝ) * (9 / 40)) = q * (-(9 / 40)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) exp9 q

lemma poi_lb (l : ℝ) (a q : ℕ) (hl : l = (a : ℝ) / 40) (hq : l = q * (9 / 40)) (p x : ℕ)
    (h : p * (SC ^ q * 40 ^ x * x.factorial) ≤ SC * l9 ^ q * a ^ x) :
    (p : ℝ) / SC ≤ poi l x := by
  unfold poi
  have hS := SC_pos
  have hf : (0 : ℝ) < x.factorial := by exact_mod_cast Nat.factorial_pos x
  have h' : (p : ℝ) * ((SC : ℝ) ^ q * 40 ^ x * x.factorial) ≤ SC * (l9 : ℝ) ^ q * (a : ℝ) ^ x := by
    exact_mod_cast h
  have he : ((l9 : ℝ) / SC) ^ q ≤ Real.exp (-l) := by rw [hq]; exact exp_mul9 q
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  calc (p : ℝ) / SC = (p * ((SC : ℝ) ^ q * 40 ^ x * x.factorial)) /
        ((SC : ℝ) ^ (q + 1) * 40 ^ x * x.factorial) := by
        field_simp; ring
    _ ≤ (SC * (l9 : ℝ) ^ q * (a : ℝ) ^ x) / ((SC : ℝ) ^ (q + 1) * 40 ^ x * x.factorial) := by
        gcongr
    _ = ((l9 : ℝ) / SC) ^ q * l ^ x / x.factorial := by
        have hS' : (SC : ℝ) ≠ 0 := hS.ne'
        rw [hl, div_pow, div_pow, pow_succ]
        field_simp
    _ ≤ Real.exp (-l) * l ^ x / x.factorial := by gcongr

lemma poi_nonnegC (l : ℝ) (hl : 0 ≤ l) (x : ℕ) : 0 ≤ poi l x := by
  unfold poi; positivity

def chkPz : Bool := (List.range pzL.length).all fun x =>
  decide (pzL.getD x 0 * (SC ^ 3 * 40 ^ x * x.factorial) ≤ SC * l9 ^ 3 * 27 ^ x)
def chkPu : Bool := (List.range puL.length).all fun x =>
  decide (puL.getD x 0 * (SC ^ 14 * 40 ^ x * x.factorial) ≤ SC * l9 ^ 14 * 126 ^ x)

lemma chkPz_ok : chkPz = true := by decide +kernel
lemma chkPu_ok : chkPu = true := by decide +kernel

lemma pz_lb (x : ℕ) (hx : x < pzL.length) : (pzL.getD x 0 : ℝ) / SC ≤ poi (lam (false, 0)) x := by
  have h := chkPz_ok
  unfold chkPz at h
  rw [List.all_eq_true] at h
  have h1 := h x (List.mem_range.2 hx)
  rw [decide_eq_true_eq] at h1
  exact poi_lb _ 27 3 (by rw [lam_eq]; simp [lamN]) (by rw [lam_eq]; simp [lamN]; norm_num) _ _ h1

lemma pu_lb (x : ℕ) (hx : x < puL.length) : (puL.getD x 0 : ℝ) / SC ≤ poi (lam (true, 0)) x := by
  have h := chkPu_ok
  unfold chkPu at h
  rw [List.all_eq_true] at h
  have h1 := h x (List.mem_range.2 hx)
  rw [decide_eq_true_eq] at h1
  exact poi_lb _ 126 14 (by rw [lam_eq]; simp [lamN]) (by rw [lam_eq]; simp [lamN]; norm_num) _ _ h1

def kindIdx (δ : Cls) : ℕ := if δ = (false, 0) then 0 else if δ = (true, 0) then 1 else 2

def qnf (δ : Cls) (b : Bool) : ℕ := qnL.getD (kindIdx δ * 2 + if b then 1 else 0) 0

def qsum (δ : Cls) (b : Bool) : ℕ :=
  ∑ x ∈ range pzL.length, ∑ y ∈ range puL.length,
    if flipR δ x y = b then pzL.getD x 0 * puL.getD y 0 else 0

lemma chkQ : ∀ δ : Cls, ∀ b : Bool, qnf δ b * SC ≤ qsum δ b := by decide +kernel

lemma len_pz : pzL.length ≤ 41 := by decide
lemma len_pu : puL.length ≤ 41 := by decide

lemma qt_nonnegC (δ : Cls) (b : Bool) : 0 ≤ qt 40 δ b := by
  unfold qt
  refine Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => ?_))
  split_ifs
  · exact mul_nonneg (poi_nonnegC _ (lam_nonneg _) _) (poi_nonnegC _ (lam_nonneg _) _)
  · exact le_rfl

lemma qt_lb (δ : Cls) (b : Bool) : (qnf δ b : ℝ) / SC ≤ qt 40 δ b := by
  have hS := SC_pos
  set F : ℕ → ℕ → ℝ := fun x y =>
    if flipR δ x y = b then poi (lam (false, 0)) x * poi (lam (true, 0)) y else 0 with hF
  have hF0 : ∀ x y, 0 ≤ F x y := by
    intro x y; simp only [hF]; split_ifs
    · exact mul_nonneg (poi_nonnegC _ (lam_nonneg _) _) (poi_nonnegC _ (lam_nonneg _) _)
    · exact le_rfl
  have hsub : ∑ x ∈ range pzL.length, ∑ y ∈ range puL.length, F x y ≤ qt 40 δ b := by
    unfold qt
    calc ∑ x ∈ range pzL.length, ∑ y ∈ range puL.length, F x y
        ≤ ∑ x ∈ range pzL.length, ∑ y ∈ range 41, F x y :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 len_pu) (fun y _ _ => hF0 x y))
      _ ≤ ∑ x ∈ range 41, ∑ y ∈ range 41, F x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 len_pz)
            (fun x _ _ => Finset.sum_nonneg (fun y _ => hF0 x y))
  have hlow : ∑ x ∈ range pzL.length, ∑ y ∈ range puL.length,
      (if flipR δ x y = b then (pzL.getD x 0 : ℝ) / SC * ((puL.getD y 0 : ℝ) / SC) else 0) ≤
      ∑ x ∈ range pzL.length, ∑ y ∈ range puL.length, F x y := by
    refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
    simp only [hF]
    split_ifs
    · exact mul_le_mul (pz_lb x (Finset.mem_range.1 hx)) (pu_lb y (Finset.mem_range.1 hy))
        (by positivity) (poi_nonnegC _ (lam_nonneg _) _)
    · exact le_rfl
  have hcast : ∑ x ∈ range pzL.length, ∑ y ∈ range puL.length,
      (if flipR δ x y = b then (pzL.getD x 0 : ℝ) / SC * ((puL.getD y 0 : ℝ) / SC) else 0) =
      (qsum δ b : ℝ) / ((SC : ℝ) * SC) := by
    unfold qsum
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs
    · field_simp
    · simp
  have hq : ((qnf δ b * SC : ℕ) : ℝ) ≤ qsum δ b := by exact_mod_cast chkQ δ b
  push_cast at hq
  calc (qnf δ b : ℝ) / SC = ((qnf δ b : ℝ) * SC) / ((SC : ℝ) * SC) := by field_simp
    _ ≤ (qsum δ b : ℝ) / ((SC : ℝ) * SC) := div_le_div_of_nonneg_right hq (by positivity)
    _ ≤ qt 40 δ b := by rw [← hcast]; exact hlow.trans hsub

def aN (c : Cls) (f : Fin 4) : ℕ :=
  lamN c * qnf (mcls c 0) (fb f 0) * qnf (mcls c 1) (fb f 1)

lemma mu_lb (c : Cls) (f : Fin 4) : (aN c f : ℝ) / (40 * SC ^ 2) ≤ lam c * wt 40 c f := by
  have hS := SC_pos
  have h1 := qt_lb (mcls c 0) (fb f 0)
  have h2 := qt_lb (mcls c 1) (fb f 1)
  unfold wt
  rw [lam_eq]
  calc (aN c f : ℝ) / (40 * SC ^ 2) =
      (lamN c : ℝ) / 40 * ((qnf (mcls c 0) (fb f 0) : ℝ) / SC * ((qnf (mcls c 1) (fb f 1) : ℝ) / SC)) := by
        unfold aN; push_cast; field_simp
    _ ≤ (lamN c : ℝ) / 40 * (qt 40 (mcls c 0) (fb f 0) * qt 40 (mcls c 1) (fb f 1)) := by
        gcongr
        exact qt_nonnegC _ _

noncomputable def hw (c : Cls) (f : Fin 4) (j : ℕ) : ℝ := (lam c * wt 40 c f) ^ j / (j.factorial : ℝ)

lemma hw_nonneg (c : Cls) (f : Fin 4) (j : ℕ) : 0 ≤ hw c f j := by
  unfold hw wt
  have := lam_nonneg c
  have := qt_nonnegC (mcls c 0) (fb f 0)
  have := qt_nonnegC (mcls c 1) (fb f 1)
  positivity

def hnT (c : Cls) (f : Fin 4) : List ℕ :=
  hnAll.getD (((if c.1 then 3 else 0) + c.2.val) * 4 + f.val) []

def chkH : Bool := (List.finRange 6).all fun ci => (List.finRange 4).all fun f =>
  let c : Cls := (decide (3 ≤ ci.val), ⟨ci.val % 3, Nat.mod_lt _ (by norm_num)⟩)
  decide ((hnT c f).length ≤ 41) && (List.range (hnT c f).length).all fun j =>
    decide ((hnT c f).getD j 0 * ((40 * SC ^ 2) ^ j * j.factorial) ≤ SC * (aN c f) ^ j)

lemma chkH_ok : chkH = true := by decide +kernel

lemma chkH_at (c : Cls) (f : Fin 4) : (hnT c f).length ≤ 41 ∧ ∀ j < (hnT c f).length,
    (hnT c f).getD j 0 * ((40 * SC ^ 2) ^ j * j.factorial) ≤ SC * (aN c f) ^ j := by
  have h := chkH_ok
  unfold chkH at h
  rw [List.all_eq_true] at h
  have hc : c = (decide (3 ≤ ((if c.1 then 3 else 0) + c.2.val)),
      ⟨((if c.1 then 3 else 0) + c.2.val) % 3, Nat.mod_lt _ (by norm_num)⟩) := by
    rcases c with ⟨_ | _, i⟩ <;> ext <;> simp <;> omega
  have h1 := h ⟨(if c.1 then 3 else 0) + c.2.val, by split_ifs <;> omega⟩ (List.mem_finRange _)
  rw [List.all_eq_true] at h1
  have h2 := h1 f (List.mem_finRange _)
  simp only at h2
  rw [← hc] at h2
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
  refine ⟨h2.1, fun j hj => ?_⟩
  have h3 := h2.2 j (List.mem_range.2 hj)
  rwa [decide_eq_true_eq] at h3

lemma hlen (c : Cls) (f : Fin 4) : (hnT c f).length ≤ 41 := (chkH_at c f).1

lemma hlb (c : Cls) (f : Fin 4) : ∀ j < (hnT c f).length, ((hnT c f).getD j 0 : ℝ) / SC ≤ hw c f j := by
  intro j hj
  have hS := SC_pos
  have h := (chkH_at c f).2 j hj
  have h' : ((hnT c f).getD j 0 : ℝ) * (((40 : ℝ) * SC ^ 2) ^ j * j.factorial) ≤ SC * (aN c f : ℝ) ^ j := by
    exact_mod_cast h
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hmu := mu_lb c f
  unfold hw
  calc ((hnT c f).getD j 0 : ℝ) / SC =
      (((hnT c f).getD j 0 : ℝ) * (((40 : ℝ) * SC ^ 2) ^ j * j.factorial)) /
        (SC * ((40 : ℝ) * SC ^ 2) ^ j * j.factorial) := by field_simp
    _ ≤ (SC * (aN c f : ℝ) ^ j) / (SC * ((40 : ℝ) * SC ^ 2) ^ j * j.factorial) := by gcongr
    _ = ((aN c f : ℝ) / (40 * SC ^ 2)) ^ j / j.factorial := by
        have hS' : (SC : ℝ) ≠ 0 := hS.ne'
        rw [div_pow]
        field_simp
    _ ≤ (lam c * wt 40 c f) ^ j / j.factorial := by gcongr

/-! ## The generating polynomial of one root variable -/

def dl (c : Cls) (f : Fin 4) : ℤ × ℤ :=
  if c = (false, 0) then (if f = 0 then (1, 1) else (1, 0))
  else if c = (true, 0) then (if f = 0 then (-1, -1) else (-1, 0))
  else if c = (false, 1) then (if f = 1 then (0, 1) else 0)
  else if c = (true, 1) then (if f = 1 then (0, -1) else 0)
  else if c = (false, 2) then (if f = 3 then (0, 1) else 0)
  else (if f = 3 then (0, -1) else 0)

noncomputable def Qcf (c : Cls) (f : Fin 4) : R2 := Qc (dl c f) (hw c f)

noncomputable def Wv (y : Cls → Fin 4 → ℕ) : ℝ :=
  ∏ c, (Real.exp (-lam c) * ∏ f, (lam c * wt 40 c f) ^ (y c f) / ((y c f).factorial : ℝ))

lemma stat_eq (y : Cls → Fin 4 → ℕ) : ∑ c, ∑ f, ((y c f : ℕ) : ℤ) • dl c f = (eS y, dS y) := by
  apply Prod.ext <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four,
      dl, eS, dS, Tc, Fc] <;> ring

lemma sum_lam : ∑ c, lam c = 18 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, lam]; norm_num

lemma sum_eq (Ψ : ℤ → ℤ → ℝ) :
    ∑ x : Cls → Fin 4 → Fin 41, Wv (fun c f => (x c f : ℕ)) *
      Ψ (eS (fun c f => (x c f : ℕ))) (dS (fun c f => (x c f : ℕ))) =
    Real.exp (-18) * pr (∏ c, ∏ f, Qcf c f) (fun g => Ψ g.1 g.2) := by
  have hP : ∏ c, ∏ f, Qcf c f = ∑ x : Cls → Fin 4 → Fin 41,
      AddMonoidAlgebra.single (∑ c, ∑ f, (((x c f : ℕ) : ℤ)) • dl c f)
        (∏ c, ∏ f, hw c f (x c f)) := by
    simp only [Qcf, Qc, Fintype.prod_sum, AddMonoidAlgebra.prod_single]
  rw [hP, pr_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pr_single, stat_eq]
  unfold Wv
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, sum_lam]
  simp only [hw]
  ring

/-! ## Chain steps specialised to the coordinates of one root variable -/

lemma dom3_congr {P : R2} {A B C : Tab} {kn kd kn' kd' : ℕ} (h : Dom3 P A B C kn kd)
    (h1 : kn = kn') (h2 : kd = kd') : Dom3 P A B C kn' kd' := by
  subst h1 h2; exact h

lemma stepA' {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (c : Cls) (f : Fin 4)
    (s : ℤ) (hd : dl c f = (s, s)) (A' : Tab) (D : ℕ) (hc : convOK A A' (hnT c f) s D = true) :
    Dom3 (Qcf c f * P) A' B C (kn * D) (kd * SC) := by
  unfold Qcf; rw [hd]
  exact stepA hP s (hw c f) (hw_nonneg c f) (hnT c f) (hlen c f) (hlb c f) A' D hc

lemma stepB' {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (c : Cls) (f : Fin 4)
    (s : ℤ) (hd : dl c f = (s, 0)) (B' : Tab) (D : ℕ) (hc : convOK B B' (hnT c f) s D = true) :
    Dom3 (Qcf c f * P) A B' C (kn * D) (kd * SC) := by
  unfold Qcf; rw [hd]
  exact stepB hP s (hw c f) (hw_nonneg c f) (hnT c f) (hlen c f) (hlb c f) B' D hc

lemma stepC' {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (c : Cls) (f : Fin 4)
    (s : ℤ) (hd : dl c f = (0, s)) (C' : Tab) (D : ℕ) (hc : convOK C C' (hnT c f) s D = true) :
    Dom3 (Qcf c f * P) A B C' (kn * D) (kd * SC) := by
  unfold Qcf; rw [hd]
  exact stepC hP s (hw c f) (hw_nonneg c f) (hnT c f) (hlen c f) (hlb c f) C' D hc

lemma step0' {P : R2} {A B C : Tab} {kn kd : ℕ} (hP : Dom3 P A B C kn kd) (c : Cls) (f : Fin 4)
    (hd : dl c f = 0) (cc : ℕ) (hc : cc ≤ ∑ j ∈ range (hnT c f).length, (hnT c f).getD j 0) :
    Dom3 (Qcf c f * P) A B C (kn * cc) (kd * SC) := by
  unfold Qcf; rw [hd]
  exact step0 hP (hw c f) (hw_nonneg c f) (hnT c f) (hlen c f) (hlb c f) cc hc

def TA : Tab := ((-20 : ℤ), [9488038963, 71224485845, 477570577703, 3028487969761, 18145720108834, 102385280667810, 541957015439631, 2679684799252702, 12315542143438791, 52312352196115181, 204011689096037837, 724777038301919099, 2323688061521901025, 6646775031600695949, 16723675923651622671, 36347589080536731709, 66637013621394157718, 99764371490058506237, 116456478560646172679, 98857259128266449895, 54690238669773512644, 16982141888944793239, 3436619527702986852, 505739844471712890, 58029806897431393, 5437447906848770, 429769056218326, 29342578782834, 1762174961669, 94419028017, 4565559954])

def TB : Tab := ((-8 : ℤ), [29747932052, 803009203947, 18766418900689, 376023840175551, 6281987513072481, 84036701319968397, 844696315193824007, 5686250937488022540, 19486474432795242812, 3515717833970414203, 322906346454372619, 19862456928826927, 918013422345264, 33974566010019, 1048338399739, 27365363206])

def TC : Tab := ((-7 : ℤ), [35486935991, 1294993668741, 40436421125929, 1052337136372936, 21914488192404128, 342434829792545185, 3571536036754979429, 18714585898932608623, 1398453885982496624, 52500586907435966, 1315560040047919, 24735470691209, 372138200431, 4665844748])

def knF : ℕ := 420989797050799342638156991051037802530220785885000787547925181850612429547839265670543798875332385232704041075112374075264945134817520393769010034600694021676432480444803760502048090343588611278112768458252165772952189356616531312433746005286508988590676215424544242576304650229883682961807978039412888045804655943159387359984385481523431788581030229597402091955891332292745514685782006705178454120411955200000

def kdF : ℕ := 2410312426921032588580116606028314112912093247945688951359675039065257391591803200669085024107346049663448766280888004787862416978794958324969612987890774651455213339381625224770782077917681499676845543137387820057597345857904599109461387122099507964997815641342300677629473355281617428411794163967785870370368969109221591943054232011562758450080579587850900993714892283476646631181515063804873375182260506246992837898705971012525843324401232986857004760339316736

noncomputable def Pch : R2 := Qcf (false, 0) 0 * (Qcf (false, 0) 1 * (Qcf (false, 0) 2 * (Qcf (false, 0) 3 * (Qcf (false, 1) 0 * (Qcf (false, 1) 1 * (Qcf (false, 1) 2 * (Qcf (false, 1) 3 * (Qcf (false, 2) 0 * (Qcf (false, 2) 1 * (Qcf (false, 2) 2 * (Qcf (false, 2) 3 * (Qcf (true, 0) 0 * (Qcf (true, 0) 1 * (Qcf (true, 0) 2 * (Qcf (true, 0) 3 * (Qcf (true, 1) 0 * (Qcf (true, 1) 1 * (Qcf (true, 1) 2 * (Qcf (true, 1) 3 * (Qcf (true, 2) 0 * (Qcf (true, 2) 1 * (Qcf (true, 2) 2 * (Qcf (true, 2) 3 * 1)))))))))))))))))))))))

theorem chainD : Dom3 Pch TA TB TC knF kdF := by
  have d0 := dom3_base
  have d1 := stepC' d0 (true, 2) 3 (-1) (by decide) ((-3 : ℤ), [241678233216, 169252764247167, 79021040563072796, 18446744073709551616]) 1 (by decide +kernel)
  have d2 := step0' d1 (true, 2) 2 (by decide) 20053724724638684458 (by decide +kernel)
  have d3 := step0' d2 (true, 2) 1 (by decide) 20053724724638684458 (by decide +kernel)
  have d4 := step0' d3 (true, 2) 0 (by decide) 94024001993762804342 (by decide +kernel)
  have d5 := step0' d4 (true, 1) 3 (by decide) 18625401016607714705 (by decide +kernel)
  have d6 := step0' d5 (true, 1) 2 (by decide) 22260720020282410990 (by decide +kernel)
  have d7 := stepC' d6 (true, 1) 1 (-1) (by decide) ((-7 : ℤ), [35486935991, 1292322759262, 40339054478430, 1049297371343613, 21835398914745284, 340788422697792227, 3545824817102312640, 18446744073709551616]) SC (by decide +kernel)
  have d8 := step0' d7 (true, 1) 0 (by decide) 720091185234377744381 (by decide +kernel)
  have d9 := stepB' d8 (true, 0) 3 (-1) (by decide) ((-4 : ℤ), [2427463802, 1295244281144, 518336590506950, 138286820985377394, 18446744073709551616]) 1 (by decide +kernel)
  have d10 := stepB' d9 (true, 0) 2 (-1) (by decide) ((-7 : ℤ), [7406065549, 337366074671, 13172476032176, 428599568275434, 11156447047437713, 217801743051969393, 2834689758293675050, 18446744073709551616]) SC (by decide +kernel)
  have d11 := stepB' d10 (true, 0) 1 (-1) (by decide) ((-8 : ℤ), [29747932052, 797494324980, 18618062651308, 372558558101295, 6212599226882202, 82878544459721209, 829224558141478948, 5531092695601972706, 18446744073709551616]) SC (by decide +kernel)
  have d12 := stepA' d11 (true, 0) 0 (-1) (by decide) ((-20 : ℤ), [9488038963, 66579018335, 443835382050, 2803014588896, 16718804207872, 93854721815570, 493944686710730, 2426259708153886, 11066532677395539, 46593329866144994, 179823881037789224, 630925817150043650, 1992286263672166719, 5592070782367416892, 13734145127416251240, 28912378113621387565, 50720643114287540161, 71182899665106737943, 74925191602686777141, 52576151136583114624, 18446744073709551616]) 1 (by decide +kernel)
  have d13 := stepC' d12 (false, 2) 3 1 (by decide) ((-7 : ℤ), [35486935991, 1292493778137, 40345282860877, 1049491788588453, 21840456164010184, 340893664181760460, 3547467400495755390, 18463836093811440927, 88939852442376882, 214276681745317, 344187963839]) SC (by decide +kernel)
  have d14 := step0' d13 (false, 2) 2 (by decide) 20264200085635063984 (by decide +kernel)
  have d15 := step0' d14 (false, 2) 1 (by decide) 20264200085635063984 (by decide +kernel)
  have d16 := step0' d15 (false, 2) 0 (by decide) 115253363524683064380 (by decide +kernel)
  have d17 := step0' d16 (false, 1) 3 (by decide) 18513509707953194839 (by decide +kernel)
  have d18 := step0' d17 (false, 1) 2 (by decide) 24993423324790590950 (by decide +kernel)
  have d19 := stepC' d18 (false, 1) 1 1 (by decide) TC SC (by decide +kernel)
  have d20 := step0' d19 (false, 1) 0 (by decide) 6885030389100461501843 (by decide +kernel)
  have d21 := stepB' d20 (false, 0) 3 1 (by decide) ((-8 : ℤ), [29747932052, 797936079751, 18629908667918, 372835123016123, 6218133749450087, 82970842225121409, 830455984107411199, 5543415765606805011, 18528971900564487596, 274543209792007812, 2036962938824840, 10079181395856, 37410462407]) SC (by decide +kernel)
  have d22 := stepB' d21 (false, 0) 2 1 (by decide) ((-8 : ℤ), [29747932052, 800472641849, 18698055639857, 374426571589505, 6249992657029668, 83502410595349568, 837553428635277403, 5614529789387955576, 19004678344567213524, 1874719500177001926, 93380959814506409, 3108620682581368, 77691075315268, 1553996912990, 25904221216]) SC (by decide +kernel)
  have d23 := stepB' d22 (false, 0) 1 1 (by decide) TB SC (by decide +kernel)
  have d24 := stepA' d23 (false, 0) 0 1 (by decide) TA SC (by decide +kernel)
  exact dom3_congr d24 (by decide +kernel) (by decide +kernel)

/-! ## From the three tables to the twenty cells -/

def ei (x : ℤ) : Fin 4 := ⟨(clipE x + 1).toNat, by unfold clipE; omega⟩
def dj (x : ℤ) : Fin 5 := ⟨(clipD x + 2).toNat, by unfold clipD; omega⟩
def repE (i : Fin 4) : ℤ := (i.val : ℤ) - 1
def repD (j : Fin 5) : ℤ := (j.val : ℤ) - 2

lemma repE_ei (x : ℤ) : repE (ei x) = clipE x := by
  unfold repE ei; simp only; unfold clipE; omega
lemma repD_dj (x : ℤ) : repD (dj x) = clipD x := by
  unfold repD dj; simp only; unfold clipD; omega

def Bi (A B : Tab) (a : ℕ) (i : Fin 4) : ℕ :=
  ∑ b ∈ (range B.2.length).filter (fun b : ℕ => ei (A.1 + a + (B.1 + (b : ℤ))) = i), B.2.getD b 0
def Cj (A C : Tab) (a : ℕ) (j : Fin 5) : ℕ :=
  ∑ c ∈ (range C.2.length).filter (fun c : ℕ => dj (A.1 + a + (C.1 + (c : ℤ))) = j), C.2.getD c 0
def Ncell (A B C : Tab) (i : Fin 4) (j : Fin 5) : ℕ :=
  ∑ a ∈ range A.2.length, A.2.getD a 0 * Bi A B a i * Cj A C a j

lemma fib {κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset ℕ) (w : ℕ → ℕ) (g : ℕ → κ)
    (F : κ → ℝ) :
    ∑ i ∈ s, (w i : ℝ) * F (g i) = ∑ k, ((∑ i ∈ s.filter (fun i => g i = k), w i : ℕ) : ℝ) * F k := by
  rw [← Finset.sum_fiberwise s g (fun i => (w i : ℝ) * F (g i))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])

lemma meas3_cells (A B C : Tab) (Ψ : Fin 4 → Fin 5 → ℝ) :
    meas3 A B C (fun g => Ψ (ei g.1) (dj g.2)) =
      ∑ i : Fin 4, ∑ j : Fin 5, (Ncell A B C i j : ℝ) * Ψ i j := by
  calc meas3 A B C (fun g => Ψ (ei g.1) (dj g.2))
      = ∑ a ∈ range A.2.length, (A.2.getD a 0 : ℝ) * ∑ b ∈ range B.2.length, (B.2.getD b 0 : ℝ) *
          ∑ j, (Cj A C a j : ℝ) * Ψ (ei (A.1 + a + (B.1 + b))) j := by
        simp only [meas3, meas]
        refine Finset.sum_congr rfl (fun a _ => ?_); congr 1
        refine Finset.sum_congr rfl (fun b _ => ?_); congr 1
        exact fib (range C.2.length) (fun c => C.2.getD c 0) (fun c : ℕ => dj (A.1 + a + (C.1 + (c : ℤ))))
          (fun j => Ψ (ei (A.1 + a + (B.1 + b))) j)
    _ = ∑ a ∈ range A.2.length, (A.2.getD a 0 : ℝ) * ∑ j, (Cj A C a j : ℝ) *
          ∑ i, (Bi A B a i : ℝ) * Ψ i j := by
        refine Finset.sum_congr rfl (fun a _ => ?_); congr 1
        have hB : ∀ j, ∑ b ∈ range B.2.length, (B.2.getD b 0 : ℝ) * Ψ (ei (A.1 + a + (B.1 + b))) j =
            ∑ i, (Bi A B a i : ℝ) * Ψ i j := fun j =>
          fib (range B.2.length) (fun b => B.2.getD b 0) (fun b : ℕ => ei (A.1 + a + (B.1 + (b : ℤ))))
            (fun i => Ψ i j)
        calc ∑ b ∈ range B.2.length, (B.2.getD b 0 : ℝ) *
              ∑ j, (Cj A C a j : ℝ) * Ψ (ei (A.1 + a + (B.1 + b))) j
            = ∑ b ∈ range B.2.length, ∑ j, (Cj A C a j : ℝ) *
                ((B.2.getD b 0 : ℝ) * Ψ (ei (A.1 + a + (B.1 + b))) j) :=
              Finset.sum_congr rfl (fun b _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring))
          _ = ∑ j, ∑ b ∈ range B.2.length, (Cj A C a j : ℝ) *
                ((B.2.getD b 0 : ℝ) * Ψ (ei (A.1 + a + (B.1 + b))) j) := Finset.sum_comm
          _ = ∑ j, (Cj A C a j : ℝ) * ∑ i, (Bi A B a i : ℝ) * Ψ i j :=
              Finset.sum_congr rfl (fun j _ => by rw [← Finset.mul_sum, hB j])
    _ = ∑ a ∈ range A.2.length, ∑ i, ∑ j,
          (A.2.getD a 0 : ℝ) * (Bi A B a i : ℝ) * (Cj A C a j : ℝ) * Ψ i j := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    _ = ∑ i, ∑ a ∈ range A.2.length, ∑ j,
          (A.2.getD a 0 : ℝ) * (Bi A B a i : ℝ) * (Cj A C a j : ℝ) * Ψ i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a ∈ range A.2.length,
          (A.2.getD a 0 : ℝ) * (Bi A B a i : ℝ) * (Cj A C a j : ℝ) * Ψ i j :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin 4, ∑ j : Fin 5, (Ncell A B C i j : ℝ) * Ψ i j := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        unfold Ncell
        push_cast
        rw [Finset.sum_mul]

def Nc (i : Fin 4) (j : Fin 5) : ℕ := NL.getD (i.val * 5 + j.val) 0

lemma chkN : ∀ i : Fin 4, ∀ j : Fin 5, Nc i j ≤ Ncell TA TB TC i j := by decide +kernel

noncomputable def cs (Ψ : ℤ → ℤ → ℝ) : ℝ := ∑ i : Fin 4, ∑ j : Fin 5, (Nc i j : ℝ) * Ψ (repE i) (repD j)

lemma cs_nonneg (Ψ : ℤ → ℤ → ℝ) (h0 : ∀ a b, 0 ≤ Ψ a b) : 0 ≤ cs Ψ :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _ _)))

lemma prod_chain : ∏ c, ∏ f, Qcf c f = Pch := by
  unfold Pch
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, Fin.prod_univ_three, Fin.prod_univ_four]
  ring

def e18 : ℕ := SC * l9 ^ 80 / SC ^ 80

lemma exp18 : (e18 : ℝ) / SC ≤ Real.exp (-18) := by
  have h := exp_mul9 80
  rw [show -((80 : ℕ) * (9 / 40 : ℝ)) = -18 by norm_num] at h
  refine le_trans ?_ h
  have hS := SC_pos
  have hn : e18 * SC ^ 80 ≤ SC * l9 ^ 80 := by decide +kernel
  have hr : (e18 : ℝ) * (SC : ℝ) ^ 80 ≤ SC * (l9 : ℝ) ^ 80 := by exact_mod_cast hn
  rw [div_pow, div_le_div_iff₀ hS (by positivity)]
  nlinarith

def KN : ℕ := e18 * knF
def KD : ℕ := SC * kdF

lemma var_main (Ψ : ℤ → ℤ → ℝ) (h0 : ∀ a b, 0 ≤ Ψ a b)
    (hc : ∀ a b, Ψ a b = Ψ (clipE a) (clipD b)) :
    (KN : ℝ) / KD * cs Ψ ≤ ∑ x : Cls → Fin 4 → Fin 41, Wv (fun c f => (x c f : ℕ)) *
      Ψ (eS (fun c f => (x c f : ℕ))) (dS (fun c f => (x c f : ℕ))) := by
  rw [sum_eq, prod_chain]
  set Ψ' : Fin 4 → Fin 5 → ℝ := fun i j => Ψ (repE i) (repD j) with hΨ'
  have hΦ : (fun g : G2 => Ψ g.1 g.2) = fun g => Ψ' (ei g.1) (dj g.2) := by
    funext g; simp only [hΨ', repE_ei, repD_dj]; exact hc _ _
  have hD := chainD (fun g => Ψ g.1 g.2) (fun g => h0 _ _)
  have hm : meas3 TA TB TC (fun g => Ψ g.1 g.2) = ∑ i : Fin 4, ∑ j : Fin 5,
      (Ncell TA TB TC i j : ℝ) * Ψ' i j := by
    rw [hΦ]; exact meas3_cells TA TB TC Ψ'
  have hN : cs Ψ ≤ ∑ i : Fin 4, ∑ j : Fin 5, (Ncell TA TB TC i j : ℝ) * Ψ' i j := by
    unfold cs
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast chkN i j) (h0 _ _)
  have he := exp18
  have hS := SC_pos
  have hcs := cs_nonneg Ψ h0
  have hk : (0 : ℝ) ≤ (knF : ℝ) / kdF := by positivity
  calc (KN : ℝ) / KD * cs Ψ = ((e18 : ℝ) / SC) * ((knF : ℝ) / kdF * cs Ψ) := by
        unfold KN KD; push_cast; rw [mul_div_mul_comm]; ring
    _ ≤ Real.exp (-18) * ((knF : ℝ) / kdF * meas3 TA TB TC (fun g => Ψ g.1 g.2)) := by
        refine mul_le_mul he (mul_le_mul_of_nonneg_left (hm ▸ hN) hk) (mul_nonneg hk hcs)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-18) * pr Pch (fun g => Ψ g.1 g.2) :=
        mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le

/-! ## Three root variables -/

lemma clipE_idem (x : ℤ) : clipE (clipE x) = clipE x := by unfold clipE; omega
lemma clipD_idem (x : ℤ) : clipD (clipD x) = clipD x := by unfold clipD; omega

lemma openZ_congr (κ : Fin 3 → Bool) (e d e' d' : Fin 3 → ℤ)
    (he : ∀ k, clipE (e k) = clipE (e' k)) (hd : ∀ k, clipD (d k) = clipD (d' k)) :
    openZ κ e d ↔ openZ κ e' d' := by
  unfold openZ; simp only [he, hd]

noncomputable def Psi3 (κ : Fin 3 → Bool) (e0 d0 e1 d1 e2 d2 : ℤ) : ℝ :=
  if openZ κ ![e0, e1, e2] ![d0, d1, d2] then 0 else 1

lemma Psi3_nonneg (κ : Fin 3 → Bool) (e0 d0 e1 d1 e2 d2 : ℤ) : 0 ≤ Psi3 κ e0 d0 e1 d1 e2 d2 := by
  unfold Psi3; split_ifs <;> norm_num

lemma Psi3_c0 (κ : Fin 3 → Bool) (e0 d0 e1 d1 e2 d2 : ℤ) :
    Psi3 κ e0 d0 e1 d1 e2 d2 = Psi3 κ (clipE e0) (clipD d0) e1 d1 e2 d2 := by
  unfold Psi3
  have h := openZ_congr κ ![e0, e1, e2] ![d0, d1, d2] ![clipE e0, e1, e2] ![clipD d0, d1, d2]
    (fun k => by fin_cases k <;> simp [clipE_idem]) (fun k => by fin_cases k <;> simp [clipD_idem])
  by_cases h1 : openZ κ ![e0, e1, e2] ![d0, d1, d2]
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]

lemma Psi3_c1 (κ : Fin 3 → Bool) (e0 d0 e1 d1 e2 d2 : ℤ) :
    Psi3 κ e0 d0 e1 d1 e2 d2 = Psi3 κ e0 d0 (clipE e1) (clipD d1) e2 d2 := by
  unfold Psi3
  have h := openZ_congr κ ![e0, e1, e2] ![d0, d1, d2] ![e0, clipE e1, e2] ![d0, clipD d1, d2]
    (fun k => by fin_cases k <;> simp [clipE_idem]) (fun k => by fin_cases k <;> simp [clipD_idem])
  by_cases h1 : openZ κ ![e0, e1, e2] ![d0, d1, d2]
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]

lemma Psi3_c2 (κ : Fin 3 → Bool) (e0 d0 e1 d1 e2 d2 : ℤ) :
    Psi3 κ e0 d0 e1 d1 e2 d2 = Psi3 κ e0 d0 e1 d1 (clipE e2) (clipD d2) := by
  unfold Psi3
  have h := openZ_congr κ ![e0, e1, e2] ![d0, d1, d2] ![e0, e1, clipE e2] ![d0, d1, clipD d2]
    (fun k => by fin_cases k <;> simp [clipE_idem]) (fun k => by fin_cases k <;> simp [clipD_idem])
  by_cases h1 : openZ κ ![e0, e1, e2] ![d0, d1, d2]
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]

lemma Wv_nonneg (y : Cls → Fin 4 → ℕ) : 0 ≤ Wv y := by
  unfold Wv
  refine Finset.prod_nonneg (fun c _ => mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg (fun f _ => ?_)))
  have := lam_nonneg c
  have : 0 ≤ wt 40 c f := mul_nonneg (qt_nonnegC _ _) (qt_nonnegC _ _)
  positivity

lemma sum_fin3 {X : Type*} [Fintype X] (F : X → X → X → ℝ) :
    ∑ m : Fin 3 → X, F (m 0) (m 1) (m 2) = ∑ a, ∑ b, ∑ c, F a b c := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => X)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← (Fin.consEquiv (fun _ : Fin 2 => X)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun u => rfl)

lemma summand (κ : Fin 3 → Bool) (m : Fin 3 → Cls → Fin 4 → Fin 41) :
    (if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ))) =
    Wv (fun c f => (m 0 c f : ℕ)) * (Wv (fun c f => (m 1 c f : ℕ)) * (Wv (fun c f => (m 2 c f : ℕ)) *
      Psi3 κ (eS (fun c f => (m 0 c f : ℕ))) (dS (fun c f => (m 0 c f : ℕ)))
        (eS (fun c f => (m 1 c f : ℕ))) (dS (fun c f => (m 1 c f : ℕ)))
        (eS (fun c f => (m 2 c f : ℕ))) (dS (fun c f => (m 2 c f : ℕ))))) := by
  have hiff : openTree κ (fun k c f => (m k c f : ℕ)) ↔ openZ κ ![eS (fun c f => (m 0 c f : ℕ)),
      eS (fun c f => (m 1 c f : ℕ)), eS (fun c f => (m 2 c f : ℕ))] ![dS (fun c f => (m 0 c f : ℕ)),
      dS (fun c f => (m 1 c f : ℕ)), dS (fun c f => (m 2 c f : ℕ))] := by
    rw [openTree_iffC]
    exact openZ_congr _ _ _ _ _ (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl)
  have hQ : Qw 40 (fun k c f => (m k c f : ℕ)) = Wv (fun c f => (m 0 c f : ℕ)) *
      Wv (fun c f => (m 1 c f : ℕ)) * Wv (fun c f => (m 2 c f : ℕ)) := by
    unfold Qw Wv; rw [Fin.prod_univ_three]
  unfold Psi3
  by_cases h1 : openTree κ (fun k c f => (m k c f : ℕ))
  · rw [if_pos h1, if_pos (hiff.1 h1)]; ring
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h)), hQ]; ring

lemma three_generic (K : ℝ) (hK0 : 0 ≤ K)
    (hv : ∀ Ψ : ℤ → ℤ → ℝ, (∀ a b, 0 ≤ Ψ a b) → (∀ a b, Ψ a b = Ψ (clipE a) (clipD b)) →
      K * cs Ψ ≤ ∑ x : Cls → Fin 4 → Fin 41, Wv (fun c f => (x c f : ℕ)) *
        Ψ (eS (fun c f => (x c f : ℕ))) (dS (fun c f => (x c f : ℕ))))
    (κ : Fin 3 → Bool) :
    K ^ 3 * cs (fun e0 d0 => cs (fun e1 d1 => cs (fun e2 d2 =>
      Psi3 κ e0 d0 e1 d1 e2 d2))) ≤
    ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
      if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ)) := by
  simp only [summand]
  have hs := sum_fin3 (fun x0 x1 x2 : Cls → Fin 4 → Fin 41 => Wv (fun c f => (x0 c f : ℕ)) * (Wv (fun c f => (x1 c f : ℕ)) *
    (Wv (fun c f => (x2 c f : ℕ)) *
      Psi3 κ (eS (fun c f => (x0 c f : ℕ))) (dS (fun c f => (x0 c f : ℕ)))
        (eS (fun c f => (x1 c f : ℕ))) (dS (fun c f => (x1 c f : ℕ)))
        (eS (fun c f => (x2 c f : ℕ))) (dS (fun c f => (x2 c f : ℕ))))))
  beta_reduce at hs
  rw [hs]
  simp only [← Finset.mul_sum]
  -- innermost variable
  have h2 : ∀ e0 d0 e1 d1 : ℤ, K * cs (fun e2 d2 => Psi3 κ e0 d0 e1 d1 e2 d2) ≤
      ∑ x2 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x2 c f : ℕ)) *
        Psi3 κ e0 d0 e1 d1 (eS (fun c f => (x2 c f : ℕ))) (dS (fun c f => (x2 c f : ℕ))) :=
    fun e0 d0 e1 d1 => hv (fun e d => Psi3 κ e0 d0 e1 d1 e d) (fun a b => Psi3_nonneg _ _ _ _ _ _ _)
      (fun a b => Psi3_c2 κ e0 d0 e1 d1 a b)
  have h1 : ∀ e0 d0 : ℤ, K * cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ e0 d0 e1 d1 e2 d2)) ≤
      ∑ x1 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x1 c f : ℕ)) *
        cs (fun e2 d2 => Psi3 κ e0 d0 (eS (fun c f => (x1 c f : ℕ))) (dS (fun c f => (x1 c f : ℕ)))
          e2 d2) :=
    fun e0 d0 => hv (fun e1 d1 => cs (fun e2 d2 => Psi3 κ e0 d0 e1 d1 e2 d2)) (fun a b => cs_nonneg _ (fun _ _ => Psi3_nonneg _ _ _ _ _ _ _))
      (fun a b => by unfold cs; simp only [Psi3_c1 κ e0 d0 a b])
  have h0 : K * cs (fun e0 d0 => cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ e0 d0 e1 d1 e2 d2))) ≤
      ∑ x0 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x0 c f : ℕ)) *
        cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ (eS (fun c f => (x0 c f : ℕ)))
          (dS (fun c f => (x0 c f : ℕ))) e1 d1 e2 d2)) :=
    hv (fun e0 d0 => cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ e0 d0 e1 d1 e2 d2)))
      (fun a b => cs_nonneg _ (fun _ _ => cs_nonneg _ (fun _ _ => Psi3_nonneg _ _ _ _ _ _ _)))
      (fun a b => by unfold cs; simp only [Psi3_c0 κ a b])
  calc K ^ 3 * cs (fun e0 d0 => cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ e0 d0 e1 d1 e2 d2)))
      = K * (K * (K * cs (fun e0 d0 => cs (fun e1 d1 => cs (fun e2 d2 =>
          Psi3 κ e0 d0 e1 d1 e2 d2))))) := by ring
    _ ≤ K * (K * ∑ x0 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x0 c f : ℕ)) *
          cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ (eS (fun c f => (x0 c f : ℕ)))
            (dS (fun c f => (x0 c f : ℕ))) e1 d1 e2 d2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hK0) hK0
    _ = ∑ x0 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x0 c f : ℕ)) *
          (K * (K * cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ (eS (fun c f => (x0 c f : ℕ)))
            (dS (fun c f => (x0 c f : ℕ))) e1 d1 e2 d2)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x0 _ => by ring)
    _ ≤ ∑ x0 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x0 c f : ℕ)) *
          (K * ∑ x1 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x1 c f : ℕ)) *
            cs (fun e2 d2 => Psi3 κ (eS (fun c f => (x0 c f : ℕ))) (dS (fun c f => (x0 c f : ℕ)))
              (eS (fun c f => (x1 c f : ℕ))) (dS (fun c f => (x1 c f : ℕ))) e2 d2)) := by
        refine Finset.sum_le_sum (fun x0 _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Wv_nonneg _)
        exact mul_le_mul_of_nonneg_left (h1 _ _) hK0
    _ = ∑ x0 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x0 c f : ℕ)) *
          ∑ x1 : Cls → Fin 4 → Fin 41, Wv (fun c f => (x1 c f : ℕ)) *
            (K * cs (fun e2 d2 => Psi3 κ (eS (fun c f => (x0 c f : ℕ))) (dS (fun c f => (x0 c f : ℕ)))
              (eS (fun c f => (x1 c f : ℕ))) (dS (fun c f => (x1 c f : ℕ))) e2 d2)) := by
        refine Finset.sum_congr rfl (fun x0 _ => ?_)
        rw [Finset.mul_sum]
        exact congrArg (fun t => Wv (fun c f => (x0 c f : ℕ)) * t)
          (Finset.sum_congr rfl (fun x1 _ => by ring))
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun x0 _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Wv_nonneg _)
        refine Finset.sum_le_sum (fun x1 _ => ?_)
        exact mul_le_mul_of_nonneg_left (h2 _ _ _ _) (Wv_nonneg _)

lemma three_main (κ : Fin 3 → Bool) :
    ((KN : ℝ) / KD) ^ 3 * cs (fun e0 d0 => cs (fun e1 d1 => cs (fun e2 d2 =>
      Psi3 κ e0 d0 e1 d1 e2 d2))) ≤
    ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
      if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ)) :=
  three_generic _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) var_main κ

def Sig (κ : Fin 3 → Bool) : ℕ :=
  ∑ i0 : Fin 4, ∑ j0 : Fin 5, Nc i0 j0 * ∑ i1 : Fin 4, ∑ j1 : Fin 5, Nc i1 j1 *
    ∑ i2 : Fin 4, ∑ j2 : Fin 5, Nc i2 j2 *
      (if openZ κ ![repE i0, repE i1, repE i2] ![repD j0, repD j1, repD j2] then 0 else 1)

lemma Sig_eq (κ : Fin 3 → Bool) : (Sig κ : ℝ) =
    cs (fun e0 d0 => cs (fun e1 d1 => cs (fun e2 d2 => Psi3 κ e0 d0 e1 d1 e2 d2))) := by
  unfold Sig cs Psi3
  push_cast
  rfl

lemma final_aux (a D N S : ℕ) (hD : 0 < D) (h : a * D ^ 3 < N ^ 3 * S * 1000000) (T : ℝ)
    (hT : ((N : ℝ) / D) ^ 3 * S ≤ T) : (a : ℝ) / 1000000 < T := by
  refine lt_of_lt_of_le ?_ hT
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h' : (a : ℝ) * (D : ℝ) ^ 3 < (N : ℝ) ^ 3 * S * 1000000 := by exact_mod_cast h
  rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), div_mul_eq_mul_div,
    div_lt_iff₀ (by norm_num)]
  linarith

lemma KD_pos : 0 < KD := by unfold KD SC kdF; positivity

lemma final_bound (κ : Fin 3 → Bool) (a : ℕ) (h : a * KD ^ 3 < KN ^ 3 * Sig κ * 1000000) :
    (a : ℝ) / 1000000 < ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
      if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ)) :=
  final_aux a KD KN (Sig κ) KD_pos h _ (by rw [Sig_eq]; exact three_main κ)

lemma num0 : ∀ κ : Fin 3 → Bool, #(univ.filter (fun k : Fin 3 => true = κ k)) = 0 →
    422800 * KD ^ 3 < KN ^ 3 * Sig κ * 1000000 := by decide +kernel
lemma num1 : ∀ κ : Fin 3 → Bool, #(univ.filter (fun k : Fin 3 => true = κ k)) = 1 →
    989650 * KD ^ 3 < KN ^ 3 * Sig κ * 1000000 := by decide +kernel
lemma num2 : ∀ κ : Fin 3 → Bool, #(univ.filter (fun k : Fin 3 => true = κ k)) = 2 →
    999025 * KD ^ 3 < KN ^ 3 * Sig κ * 1000000 := by decide +kernel
lemma num3 : ∀ κ : Fin 3 → Bool, #(univ.filter (fun k : Fin 3 => true = κ k)) = 3 →
    999940 * KD ^ 3 < KN ^ 3 * Sig κ * 1000000 := by decide +kernel

theorem cert0 (κ : Fin 3 → Bool) (hκ : #(univ.filter (fun k : Fin 3 => true = κ k)) = 0) :
    (1 : ℝ) - 577200 / 1000000 < ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
      if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ)) := by
  have := final_bound κ 422800 (num0 κ hκ)
  norm_num at this ⊢; linarith

theorem cert1 (κ : Fin 3 → Bool) (hκ : #(univ.filter (fun k : Fin 3 => true = κ k)) = 1) :
    (1 : ℝ) - 10350 / 1000000 < ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
      if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ)) := by
  have := final_bound κ 989650 (num1 κ hκ)
  norm_num at this ⊢; linarith

theorem cert2 (κ : Fin 3 → Bool) (hκ : #(univ.filter (fun k : Fin 3 => true = κ k)) = 2) :
    (1 : ℝ) - 975 / 1000000 < ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
      if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ)) := by
  have := final_bound κ 999025 (num2 κ hκ)
  norm_num at this ⊢; linarith

theorem cert3 (κ : Fin 3 → Bool) (hκ : #(univ.filter (fun k : Fin 3 => true = κ k)) = 3) :
    (1 : ℝ) - 60 / 1000000 < ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
      if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ)) := by
  have := final_bound κ 999940 (num3 κ hκ)
  norm_num at this ⊢; linarith

/-! ## Assembly: one step for the clauses of type `t` -/

section Step

lemma tendsto_F (κ : Fin 3 → Bool) :
    Tendsto (fun q : ℕ => ∑ b : Fin 3 × Cls → Fin 161,
      ∑ cc : Slot (fun g => (b g : ℕ)) × Fin 2 → Fin 41 × Fin 41,
        if openTree κ (mcount (ccN cc)) then 0 else Tq q (fun g => (b g : ℕ)) (ccN cc)) atTop
    (nhds (∑ b : Fin 3 × Cls → Fin 161, ∑ cc : Slot (fun g => (b g : ℕ)) × Fin 2 → Fin 41 × Fin 41,
      if openTree κ (mcount (ccN cc)) then 0 else Tinf (fun g => (b g : ℕ)) (ccN cc))) := by
  apply tendsto_finsetSum
  intro b _
  apply tendsto_finsetSum
  intro cc _
  by_cases hO : openTree κ (mcount (ccN cc))
  · have e : (fun q : ℕ => if openTree κ (mcount (ccN cc)) then (0 : ℝ) else
        Tq q (fun g => (b g : ℕ)) (ccN cc)) = fun _ => 0 := funext (fun q => if_pos hO)
    rw [e, if_pos hO]
    exact tendsto_const_nhds
  · have e : (fun q : ℕ => if openTree κ (mcount (ccN cc)) then (0 : ℝ) else
        Tq q (fun g => (b g : ℕ)) (ccN cc)) = fun q => Tq q (fun g => (b g : ℕ)) (ccN cc) :=
      funext (fun q => if_neg hO)
    rw [e, if_neg hO]
    exact tq_tendsto _ _

theorem step_at (t C q : ℕ) (hq : 0 < q) (j : Fin (6 * (40 * q)))
    (hyp : ∀ κ : Fin 3 → Bool, #(univ.filter (fun k : Fin 3 => true = κ k)) = t →
      (1 : ℝ) - (C : ℝ) / 1000000 < ∑ b : Fin 3 × Cls → Fin 161,
        ∑ cc : Slot (fun g => (b g : ℕ)) × Fin 2 → Fin 41 × Fin 41,
          if openTree κ (mcount (ccN cc)) then 0 else Tq q (fun g => (b g : ℕ)) (ccN cc)) :
    1000000 * #(univ.filter (fun I : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t : ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = t ∧
      (fun r : (Fin (40 * q) → Bool) → Fin (40 * q) → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => (I p.1 p.2).1 = v ∧
            b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ C * #(univ.filter (fun I : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t : ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = t)) := by
  set P : (Fin (6 * (40 * q)) → Fin 3 → Bool) → Prop := fun S =>
    (∀ t : Fin 4, 40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
      #(univ.filter (fun k : Fin 3 => true = S i k)) = (t : ℕ))) =
        (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) ∧
    #(univ.filter (fun k : Fin 3 => true = S j k)) = t with hP
  set Q : (Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) × Bool) → Prop := fun I =>
    ∀ k : Fin 3, ruleR I (ruleR I (fun _ => true)) (I j k).1 ≠ (I j k).2 with hQ
  have eL := card_split_signs P Q
  have eR := card_split_signs P (fun _ : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) × Bool => True)
  have eL' : univ.filter (fun I : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t : ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = t ∧
      (fun r : (Fin (40 * q) → Bool) → Fin (40 * q) → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => (I p.1 p.2).1 = v ∧
            b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6 * (40 * q)) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)) =
      univ.filter (fun I => P (fun j k => (I j k).2) ∧ Q I) := by
    ext I
    simp only [mem_filter, mem_univ, true_and]
    exact and_assoc.symm
  have eR' : univ.filter (fun I : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6 * (40 * q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t : ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40 * q)) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = t) =
      univ.filter (fun I => P (fun j k => (I j k).2) ∧ True) := by
    ext I
    simp only [mem_filter, mem_univ, true_and, and_true]
    exact Iff.rfl
  rw [eL', eR', eL, eR, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have hS' := (Finset.mem_filter.mp hS).2
  have hb := perS_bound q hq S hS'.1 j
  have hF := hyp (S j) hS'.2
  have htot : #(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) => Q (mkI X S))) +
      #(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) =>
        ¬ ∀ k : Fin 3, ruleR (mkI X S) (ruleR (mkI X S) (fun _ => true)) (mkI X S j k).1 ≠
          (mkI X S j k).2)) = (40 * q) ^ (6 * (40 * q) * 3) := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, card_vars, mul_comm 3]
  have hall : #(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) => True)) =
      (40 * q) ^ (6 * (40 * q) * 3) := by
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), card_univ, card_vars, mul_comm 3]
  rw [hall]
  set A := #(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) => Q (mkI X S)))
  set B := #(univ.filter (fun X : Fin (6 * (40 * q)) → Fin 3 → Fin (40 * q) =>
        ¬ ∀ k : Fin 3, ruleR (mkI X S) (ruleR (mkI X S) (fun _ => true)) (mkI X S j k).1 ≠
          (mkI X S j k).2))
  set N := (40 * q) ^ (6 * (40 * q) * 3) with hNdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (1 : ℝ) - (C : ℝ) / 1000000 < (B : ℝ) / (N : ℝ) := by
    refine lt_of_lt_of_le hF ?_
    have : ((40 * q : ℕ) : ℝ) ^ (6 * (40 * q) * 3) = (N : ℝ) := by rw [hNdef, Nat.cast_pow]
    rw [← this]; exact hb
  have h2 : (A : ℝ) + B = N := by exact_mod_cast htot
  have h3 : (1000000 : ℝ) * A < C * N := by
    rw [lt_div_iff₀ hNpos] at h1
    nlinarith
  have h4 : 1000000 * A < C * N := by exact_mod_cast h3
  exact h4.le


theorem step_generic (t C : ℕ)
    (hcert : ∀ κ : Fin 3 → Bool, #(univ.filter (fun k : Fin 3 => true = κ k)) = t →
      (1 : ℝ) - (C : ℝ) / 1000000 < ∑ m : Fin 3 → Cls → Fin 4 → Fin 41,
        if openTree κ (fun k c f => (m k c f : ℕ)) then 0 else Qw 40 (fun k c f => (m k c f : ℕ))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = t ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ C * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = t)) := by
  have hlim : ∀ᶠ q : ℕ in atTop, ∀ κ : Fin 3 → Bool,
      #(univ.filter (fun k : Fin 3 => true = κ k)) = t →
      (1 : ℝ) - (C : ℝ) / 1000000 < ∑ b : Fin 3 × Cls → Fin 161,
        ∑ cc : Slot (fun g => (b g : ℕ)) × Fin 2 → Fin 41 × Fin 41,
          if openTree κ (mcount (ccN cc)) then 0 else Tq q (fun g => (b g : ℕ)) (ccN cc) := by
    rw [Filter.eventually_all]
    intro κ
    by_cases hκ : #(univ.filter (fun k : Fin 3 => true = κ k)) = t
    · have h3 := lt_of_lt_of_le (hcert κ hκ) (sum_Qw_le_Tinf κ)
      filter_upwards [(tendsto_F κ).eventually (lt_mem_nhds h3)] with q hq _
      exact hq
    · exact Filter.Eventually.of_forall (fun q h => absurd h hκ)
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.mp hlim
  rw [Filter.eventually_atTop]
  refine ⟨40 * (Q0 + 1), fun n hn j => ?_⟩
  by_cases hdiv : n % 40 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, n = 40 * q := ⟨n / 40, by omega⟩
    exact step_at t C q (by omega) j (hQ0 q (by omega))
  · have hempty : ∀ I : Fin (6*n) → Fin 3 → Fin n × Bool, ¬ (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) := by
      intro I hI
      have h0 := hI 0
      simp only [Fin.val_zero, Matrix.cons_val_zero] at h0
      omega
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun I _ h => hempty I h.1)),
      mul_zero]
    exact Nat.zero_le _

end Step

end FeigeH3b



theorem opg3satCase1Proof : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1.H1 :=
  FeigeH3b.step_generic 0 577200 (fun κ hκ => by exact_mod_cast FeigeH3b.cert0 κ hκ)


theorem opg3satCase2Proof : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1.H2 :=
  FeigeH3b.step_generic 1 10350 (fun κ hκ => by exact_mod_cast FeigeH3b.cert1 κ hκ)


theorem opg3satCase3Proof : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1.H3 :=
  FeigeH3b.step_generic 2 975 (fun κ hκ => by exact_mod_cast FeigeH3b.cert2 κ hκ)


theorem opg3satCase4Proof : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1.H4 :=
  FeigeH3b.step_generic 3 60 (fun κ hκ => by exact_mod_cast FeigeH3b.cert3 κ hκ)


theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1.H2 :=
  OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1.main opg3satCase1Proof opg3satCase2Proof opg3satCase3Proof opg3satCase4Proof
