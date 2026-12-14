import OMAStatements.S_oeis_a156903

-- Giovanni Resta's parity argument, adapted from @Heart-galaxy's proof in #8338.

open Finset OMA.S_oeis_a156903
open scoped ArithmeticFunction.sigma

private lemma pt (p e : ℕ) (q : p.Prime) :
    (∑ j ∈ range (e + 1), (p : ZMod 2) ^ j) ≠ 0 ↔ p = 2 ∨ Even e := by
  by_cases h : p = 2
  · subst p
    have z : ((2 : ℕ) : ZMod 2) = 0 := by decide +kernel
    rw [z, sum_range_succ']
    simp [pow_succ]
  · rw [(q.odd_of_ne_two h).natCast_zmod_two]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, h, false_or,
      ZMod.natCast_ne_zero_iff_odd, Nat.odd_add_one, Nat.not_odd_iff_even]

private lemma so (n : ℕ) (o : n ≠ 0) :
    Odd (σ 1 n) ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → Even (n.factorization p) := by
  rw [← ZMod.natCast_ne_zero_iff_odd, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors o]
  push_cast
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro x p q w
    by_cases y : p ∈ n.primeFactors
    · exact ((pt _ _ q).mp (x p y)).resolve_left w
    · have z : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using y)
      simp [z]
  · intro x p q
    have r := Nat.prime_of_mem_primeFactors q
    exact (pt _ _ r).2 (or_iff_not_imp_left.2 (x p r))

private lemma pr (m n : ℕ) (a : m ≠ 0)
    (v : ∀ p : ℕ, p.Prime → p ≠ 2 → Even (m.factorization p))
    (o : InSequence n) : InSequence (m * n) := by
  have z : n ≠ 0 := by
    rintro rfl
    simpa using o.2
  refine ⟨o.1.mul_left a, (so _ (mul_ne_zero a z)).mpr ?_⟩
  intro p q w
  rw [Nat.factorization_mul a z, Finsupp.add_apply]
  exact (v p q w).add ((so n z).mp o.2 p q w)

private lemma se (t p : ℕ) : Even ((t ^ 2).factorization p) := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  exact even_two_mul _

private lemma b (n : ℕ) (o : InSequence n) (t : ℕ) (u : 0 < t) :
    InSequence (t ^ 2 * n) ∧ InSequence (2 * t ^ 2 * n) := by
  have z := pow_ne_zero 2 u.ne'
  refine ⟨pr _ n z (fun p _ _ => se t p) o, ?_⟩
  apply pr _ n (mul_ne_zero (by decide) z) _ o
  intro p _ w
  rw [Nat.factorization_mul (by decide) z, Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne w, zero_add]
  exact se t p

theorem OMA.solution : type_of% @OMA.S_oeis_a156903.main :=
  ⟨fun n o => (b n o 10 (by decide)).1, b⟩
