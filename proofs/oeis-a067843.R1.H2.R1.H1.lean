import OMAReductions.R_oeis_a067843_R1_H2_R1

/-!
For the q = 3 branch of A067843, the balance K = 2φ(K) + 1 would
make K squarefree. Since K is prime to three, its totient is then a
product of factors each congruent to zero or one modulo three.
The proposed totient 3^m − 1 is congruent to two.

MarvinRem's reduction (#115004) identifies this branch. Its author's
desk note #490592 observes that all prime divisors of a counterexample
would be two modulo three. For @follperson, OpenAI Codex (gpt-6.2-astra)
supplied the final product obstruction and its Lean proof. OpenAI Codex
(gpt-6.1-sol) formalized the classical squarefreeness argument.
-/

namespace TotientThree

/-- A repeated prime factor would divide both sides of `n - 2φ(n) = 1`. -/
lemma squarefree_of_balance {n : ℕ} (h : n = 2 * n.totient + 1) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have hpt : p ∣ n.totient := by
    have ht := Nat.totient_dvd_of_dvd hpp
    rw [← pow_two, Nat.totient_prime_pow hp (by decide : 0 < 2)] at ht
    exact (show p ∣ p ^ (2 - 1) * (p - 1) by simp).trans ht
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpt 2)).mp (h ▸ hpn))

/-- A product of numbers congruent to zero or one modulo three has the same property. -/
private theorem product_residue (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ p ∈ s, f p % 3 ≠ 2) : (∏ p ∈ s, f p) % 3 ≠ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.mul_mod]
    have right := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have left := h p (Finset.mem_insert_self p s)
    rcases (show f p % 3 = 0 ∨ f p % 3 = 1 by omega) with h0 | h1
    · simp [h0]
    · simpa [h1] using right

/-- For squarefree n prime to three, the totient is zero or one modulo three. -/
theorem totient_residue {n : ℕ} (sq : Squarefree n) (hn : ¬3 ∣ n) :
    n.totient % 3 ≠ 2 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
  apply product_residue
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdiv := Nat.dvd_of_mem_primeFactors hp
  have h3 : ¬3 ∣ p := fun h => hn (h.trans hpdiv)
  have hpos := hprime.pos
  omega

end TotientThree

/-- No number two modulo three can have n = 2φ(n) + 1. -/
theorem TotientThree.no_balance {n : ℕ} (hn : n % 3 = 2) : n ≠ 2 * n.totient + 1 := by
  intro e
  have hr := totient_residue (squarefree_of_balance e) (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1.H1 := by
  intro m hm he
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have pos : 0 < 3 ^ j := pow_pos (by decide) _
  have hn : (2 * 3 ^ (j + 1) - 1) % 3 = 2 := by rw [pow_succ]; omega
  apply TotientThree.no_balance hn
  rw [he, pow_succ]
  omega
