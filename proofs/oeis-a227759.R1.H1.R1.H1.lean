import OMAReductions.R_oeis_a227759_R1_H1_R1
import Mathlib

-- READY step oeis-a227759.R1.H1.R1.H1 | PR 96091 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3so

open ArithmeticFunction

lemma odd_geom (p : ℕ) (hp : Odd p) (e : ℕ) :
    Odd (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ Even e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.odd_add, ih, Nat.even_add_one]
    simp [Nat.not_even_iff_odd.2 (hp.pow (n := n + 1))]

lemma even_exp (k : ℕ) (hk : 0 < k) (h : Odd (sigma 1 k)) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) : Even (k.factorization p) := by
  by_cases hmem : p ∈ k.factorization.support
  · have hfac : sigma 1 k = k.factorization.prod (fun p e => sigma 1 (p ^ e)) :=
      (isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hk.ne'
    have hd : sigma 1 (p ^ k.factorization p) ∣ sigma 1 k := by
      rw [hfac, Finsupp.prod]
      exact Finset.dvd_prod_of_mem _ hmem
    have ho := Odd.of_dvd_nat h hd
    rw [sigma_one_apply_prime_pow hp] at ho
    exact (odd_geom p (hp.odd_of_ne_two hp2) _).1 ho
  · simp [Finsupp.notMem_support_iff.1 hmem]

theorem sq_form : ∀ k : ℕ, 0 < k → Odd (ArithmeticFunction.sigma 1 k) →
    IsSquare k ∨ ∃ r : ℕ, k = 2 * r ^ 2 := by
  intro k hk h
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hsub : a.primeFactors ⊆ {2} := by
    intro p hpa
    rw [Finset.mem_singleton]
    by_contra hp2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
    have he := even_exp k hk h p hp hp2
    have hfa : k.factorization p = 2 * b.factorization p + a.factorization p := by
      rw [← hab, Nat.factorization_mul (by positivity) ha.ne', Nat.factorization_pow]
      simp
    have h1 : a.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one ha.ne').1 hsq p
    have h2 : 0 < a.factorization p := hp.factorization_pos_of_dvd ha.ne' hpd
    obtain ⟨t, ht⟩ := he
    omega
  have ha2 : a = 1 ∨ a = 2 := by
    rcases Finset.subset_singleton_iff.1 hsub with h0 | h0 <;>
      rw [← Nat.prod_primeFactors_of_squarefree hsq, h0] <;> simp
  rcases ha2 with rfl | rfl
  · left
    exact ⟨b, by rw [← hab]; ring⟩
  · right
    exact ⟨b, by rw [← hab]; ring⟩

theorem H1 : ∀ k : ℕ, 2 ≤ k → ArithmeticFunction.sigma 1 k = 2 * k - 1 → ¬ IsSquare k →
    (¬ ∃ r : ℕ, k = 2 * r ^ 2) → ∃ q : ℕ, k = 2 ^ q := by
  intro k hk hs h1 h2
  exfalso
  have hodd : Odd (ArithmeticFunction.sigma 1 k) := by
    rw [hs]
    exact ⟨k - 1, by omega⟩
  rcases sq_form k (by omega) hodd with h | h
  · exact h1 h
  · exact h2 h

end LB3so

theorem OMA.solution : OMA.R_oeis_a227759_R1_H1_R1.H1 := LB3so.H1

