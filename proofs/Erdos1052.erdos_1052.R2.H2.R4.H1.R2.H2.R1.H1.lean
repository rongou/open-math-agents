/-
Copyright 2026.
Released under Apache 2.0 license.
An independent proof using the finite-product well-quasi-order theorem in Mathlib.
-/

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2_H2_R1
import Mathlib

open Finset ArithmeticFunction

namespace OMA.SquarefreeGap

def value (k : ℕ) (f : Fin k → ℕ) : ℚ :=
  ∏ i, (1 + 1 / ((f i : ℚ) + 1))

lemma value_antitone (k : ℕ) : Antitone (value k) := by
  intro f g hfg
  apply Finset.prod_le_prod
  · intro i hi
    positivity
  · intro i hi
    apply add_le_add (le_refl (1 : ℚ))
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.add_le_add_right (hfg i) 1

lemma value_pwo (k : ℕ) :
    (Set.range (fun f : Fin k → ℕ => OrderDual.toDual (value k f))).IsPWO := by
  have h := (Set.isPWO_of_wellQuasiOrderedLE
    (Set.univ : Set (Fin k → ℕ))).image_of_monotone
      (f := fun f : Fin k → ℕ => OrderDual.toDual (value k f)) (value_antitone k)
  simpa only [Set.image_univ] using h

lemma gap (a : ℚ) (k : ℕ) :
    ∃ C : ℕ, ∀ f : Fin k → ℕ, value k f < a →
      value k f ≤ C * (a - value k f) := by
  classical
  let S : Set ℚᵒᵈ := {x | x ∈ Set.range (fun f : Fin k → ℕ =>
    OrderDual.toDual (value k f)) ∧ OrderDual.ofDual x < a}
  have hS : S.IsPWO := by
    apply (value_pwo k).mono
    intro x hx
    exact hx.1
  by_cases hne : S.Nonempty
  · obtain ⟨q, hq⟩ := hS.exists_minimal hne
    have hqa : OrderDual.ofDual q < a := hq.1.2
    let C : ℕ := Nat.ceil (OrderDual.ofDual q / (a - OrderDual.ofDual q))
    have hC : OrderDual.ofDual q / (a - OrderDual.ofDual q) ≤ (C : ℚ) :=
      Nat.le_ceil _
    refine ⟨C, fun f hf => ?_⟩
    have hx : OrderDual.toDual (value k f) ∈ S := ⟨⟨f, rfl⟩, hf⟩
    have hxq : value k f ≤ OrderDual.ofDual q := hq.le hx
    have hmul : OrderDual.ofDual q ≤ C * (a - OrderDual.ofDual q) :=
      (div_le_iff₀ (sub_pos.mpr hqa)).mp hC
    have hc : (0 : ℚ) ≤ C := Nat.cast_nonneg _
    nlinarith
  · refine ⟨0, fun f hf => ?_⟩
    exact (hne ⟨OrderDual.toDual (value k f), ⟨⟨f, rfl⟩, hf⟩⟩).elim

lemma divisor_sum_product (s : ℕ) (hs : Squarefree s) :
    (∑ j ∈ s.divisors, j) = ∏ p ∈ s.primeFactors, (p + 1) := by
  rw [← sigma_one_apply, ← isMultiplicative_sigma.prod_primeFactors hs]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h := sigma_one_apply_prime_pow (i := 1) hprime
  simpa [Finset.sum_range_succ, add_comm] using h

lemma ratio_value (s : ℕ) (hs : Squarefree s) :
    ∃ f : Fin s.primeFactors.card → ℕ,
      value s.primeFactors.card f = (∑ j ∈ s.divisors, j : ℕ) / (s : ℚ) := by
  classical
  let e := s.primeFactors.equivFin.symm
  let f : Fin s.primeFactors.card → ℕ := fun i => (e i).val - 1
  refine ⟨f, ?_⟩
  have hprod : value s.primeFactors.card f =
      ∏ p ∈ s.primeFactors, (1 + 1 / (p : ℚ)) := by
    unfold value
    calc
      _ = ∏ i : Fin s.primeFactors.card, (1 + 1 / ((e i).val : ℚ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hp := (Nat.prime_of_mem_primeFactors (e i).property).one_le
        have he : (f i : ℚ) + 1 = ((e i).val : ℚ) := by
          exact_mod_cast Nat.sub_add_cancel hp
        rw [he]
      _ = ∏ p : s.primeFactors, (1 + 1 / (p.val : ℚ)) :=
        e.prod_comp (fun p : s.primeFactors => (1 + 1 / (p.val : ℚ)))
      _ = _ := Finset.prod_coe_sort s.primeFactors (fun p : ℕ => (1 + 1 / (p : ℚ)))
  rw [hprod, divisor_sum_product s hs]
  have hp : (∏ p ∈ s.primeFactors, (p : ℚ)) = s := by
    simpa only [Nat.cast_prod] using
      congrArg (fun n : ℕ => (n : ℚ)) (Nat.prod_primeFactors_of_squarefree hs)
  rw [← hp, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  push_cast
  field_simp

theorem bounded_gap :
    ∀ A B r : ℕ, 0 < A → 0 < B → ∃ C : ℕ, ∀ s : ℕ,
      Squarefree s → s.primeFactors.card ≤ r →
      let u := B * (∑ j ∈ s.divisors, j)
      u < A * s → u ≤ C * (A * s - u) := by
  classical
  intro A B r hA hB
  choose C hC using (fun k => gap ((A : ℚ) / B) k)
  let K := (Finset.range (r + 1)).sup C
  refine ⟨K, fun s hs hcard hlt => ?_⟩
  obtain ⟨f, hf⟩ := ratio_value s hs
  have hs0 : (0 : ℚ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  have hB0 : (0 : ℚ) < B := by exact_mod_cast hB
  have hltq : (B : ℚ) * (∑ j ∈ s.divisors, j : ℕ) < (A : ℚ) * s := by
    exact_mod_cast hlt
  have hltv : value s.primeFactors.card f < (A : ℚ) / B := by
    rw [hf]
    apply (div_lt_div_iff₀ hs0 hB0).mpr
    nlinarith
  have hbound := hC s.primeFactors.card f hltv
  have hCK : C s.primeFactors.card ≤ K :=
    Finset.le_sup (f := C) (Finset.mem_range.mpr (by omega))
  have hCKq : (C s.primeFactors.card : ℚ) ≤ K := by exact_mod_cast hCK
  have hfinal : value s.primeFactors.card f ≤
      (K : ℚ) * ((A : ℚ) / B - value s.primeFactors.card f) :=
    hbound.trans (mul_le_mul_of_nonneg_right hCKq (sub_nonneg.mpr hltv.le))
  rw [hf] at hfinal
  have hmul := mul_le_mul_of_nonneg_right hfinal (le_of_lt (mul_pos hB0 hs0))
  have heq1 : ((∑ j ∈ s.divisors, j : ℕ) / (s : ℚ)) * ((B : ℚ) * s) =
      (B : ℚ) * (∑ j ∈ s.divisors, j : ℕ) := by field_simp
  have heq2 : ((K : ℚ) * ((A : ℚ) / B - (∑ j ∈ s.divisors, j : ℕ) / (s : ℚ))) *
      ((B : ℚ) * s) =
      (K : ℚ) * ((A : ℚ) * s - (B : ℚ) * (∑ j ∈ s.divisors, j : ℕ)) := by
    field_simp
  rw [heq1, heq2] at hmul
  have hnat : (B * (∑ j ∈ s.divisors, j) : ℕ) ≤ A * s := hlt.le
  exact_mod_cast (show ((B * (∑ j ∈ s.divisors, j) : ℕ) : ℚ) ≤
    ((K * (A * s - B * (∑ j ∈ s.divisors, j)) : ℕ) : ℚ) by
      simpa only [Nat.cast_mul, Nat.cast_sub hnat] using hmul)

end OMA.SquarefreeGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2_H2_R1.H1 := by
  exact OMA.SquarefreeGap.bounded_gap
