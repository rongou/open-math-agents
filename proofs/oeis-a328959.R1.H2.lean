import OMAReductions.R_oeis_a328959_R1

-- Step oeis-a328959.R1.H2: hypothesis H2 of reduction oeis-a328959.R1
-- Credit: @damred
-- H2 := ∀ n : ℕ, 2 ≤ n → 0 ≤ a n

/-!
Write `n = ∏ pᵢ^eᵢ` with `k` distinct primes and `S = ∑ eᵢ`. Then `d(n) = ∏ (eᵢ + 1)`, `Ω(n) = S`,
`ω(n) = k`, and the claim is `∏ (eᵢ + 1) ≥ 2 + k (S - 1)`. By induction on the primes: adding an
exponent `y ≥ 1` to a nonempty family, it suffices that `y (P - k - 1) ≥ S - 1`, which follows from
`P ≥ ∑ (eᵢ + 1) = S + k` (a product of numbers `≥ 2` is at least their sum).
-/

namespace OMA.H_oeis_a328959_R1_H2

theorem prod_ge_sum {ι : Type*} [DecidableEq ι] (f : ι → ℕ) :
    ∀ s : Finset ι, (∀ i ∈ s, 1 ≤ f i) → s.Nonempty →
      ∑ i ∈ s, ((f i : ℤ) + 1) ≤ ∏ i ∈ s, ((f i : ℤ) + 1) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro hf _
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha1 : (1:ℤ) ≤ f a := by exact_mod_cast hf a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with hs0 | hne
    · subst hs0; simp
    · have hf' : ∀ i ∈ s, 1 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h1 := ih hf' hne
      obtain ⟨b, hb⟩ := hne
      have hb1 : (1:ℤ) ≤ f b := by exact_mod_cast hf' b hb
      have hS : (f b : ℤ) + 1 ≤ ∑ i ∈ s, ((f i : ℤ) + 1) :=
        Finset.single_le_sum (f := fun i => (f i : ℤ) + 1) (fun i _ => by positivity) hb
      nlinarith

theorem key {ι : Type*} [DecidableEq ι] (f : ι → ℕ) :
    ∀ s : Finset ι, (∀ i ∈ s, 1 ≤ f i) → s.Nonempty →
      (2:ℤ) + s.card * ((∑ i ∈ s, (f i : ℤ)) - 1) ≤ ∏ i ∈ s, ((f i : ℤ) + 1) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro hf _
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have ha1 : (1:ℤ) ≤ f a := by exact_mod_cast hf a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with hs0 | hne
    · subst hs0; simp; linarith
    · have hf' : ∀ i ∈ s, 1 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h1 := ih hf' hne
      have h2 := prod_ge_sum f s hf' hne
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      obtain ⟨b, hb⟩ := hne
      have hb1 : (1:ℤ) ≤ f b := by exact_mod_cast hf' b hb
      have hS1 : (f b : ℤ) ≤ ∑ i ∈ s, (f i : ℤ) :=
        Finset.single_le_sum (f := fun i => (f i : ℤ)) (fun i _ => by positivity) hb
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1)
        (show (0:ℤ) ≤ (∏ i ∈ s, ((f i : ℤ) + 1)) - s.card - 1 by linarith)]

end OMA.H_oeis_a328959_R1_H2

open OMA.H_oeis_a328959_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a328959_R1.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hd : (n.divisors.card : ℤ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℤ) + 1) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hO : (ArithmeticFunction.cardFactors n : ℤ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℤ) := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    push_cast; rfl
  have hw : (ArithmeticFunction.cardDistinctFactors n : ℤ) = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
  have hf : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    have := Nat.mem_primeFactors.mp hp
    exact Nat.Prime.factorization_pos_of_dvd this.1 hn0 this.2.1
  have := key n.factorization n.primeFactors hf hne
  unfold OMA.S_oeis_a328959.a
  rw [hd, hO, hw]
  nlinarith
