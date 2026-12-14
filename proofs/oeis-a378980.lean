import OMAStatements.S_oeis_a378980

/-!
Cole Dexter's counterexample to A378980 is the product of five distinct primes.
The certificate below follows each prime to its successor and multiplies the
corresponding contributions to A003961 and to the sum of divisors.
Original proof: https://github.com/lefttosolve2/open-math-agents/pull/123462
-/

open OMA.S_oeis_a378980

private theorem next_prime {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (gap : ∀ i : Fin (q - p - 1), ¬ (p + 1 + i.val).Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting p) = q := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 1)) = q
  rw [Nat.nth_count_eq_sInf]
  refine IsLeast.csInf_eq ⟨⟨hq, hpq⟩, ?_⟩
  rintro x ⟨hx, hpx⟩
  by_contra! hlt
  exact gap ⟨x - (p + 1), by omega⟩ (by simpa [Nat.add_sub_of_le hpx] using hx)

private def Values (n shifted total : ℕ) : Prop :=
  A003961 n = shifted ∧ ArithmeticFunction.sigma 1 n = total

private theorem add_prime {n a s : ℕ} (p q : ℕ) (v : Values n a s)
    (hn : n ≠ 0 := by decide) (hp : p.Prime := by norm_num)
    (hc : n.Coprime p := by decide) (hpq : p < q := by decide)
    (hq : q.Prime := by norm_num)
    (gap : ∀ i : Fin (q - p - 1), ¬ (p + 1 + i.val).Prime := by decide +kernel) :
    Values (n * p) (a * q) (s * (1 + p)) := by
  obtain ⟨ha, hs⟩ := v
  constructor
  · unfold A003961 at ha ⊢
    rw [Nat.factorization_mul hn hp.ne_zero,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ i j => pow_add _ i j),
      ha, hp.factorization, Finsupp.prod_single_index (h := fun r e =>
        Nat.nth Nat.Prime (Nat.primeCounting r) ^ e) (pow_zero _),
      pow_one, next_prime hpq hq gap]
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hs]
    congr 1
    simpa [Finset.sum_range_succ] using
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378980.main) := by
  intro claim
  have base : Values 1 1 1 := by simp [Values, A003961]
  obtain ⟨hshift, hsum⟩ : Values 25734745255498 51479730046137 40943248386048 :=
    add_prime 5191247 5191253
      (add_prime 2161 2179 (add_prime 37 41 (add_prime 31 37 (add_prime 2 3 base))))
      (gap := by intro i; fin_cases i <;> norm_num)
  have term : IsTerm 25734745255498 := by
    refine ⟨by decide, 1029, ?_⟩
    rw [hshift, hsum]
    decide
  have hg := claim _ term (by decide)
  rw [hshift] at hg
  exact absurd hg (by decide)

