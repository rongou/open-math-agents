import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step
--   Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.H2.R1.H2
-- (the odd SQUARE tail `n > 640` of the merged odd-square chain of Erdős 409).
-- Credit: @MBimrose wrote the parent chain; this file reuses its `step`/`step_eq` kernel-evaluation
-- pattern and its window method, and extends the kernel-checked window from `640` to `9801`.

/-!
# Erdős 409 (σ-prime termination): a wide kernel-checked window of the odd SQUARE tail

The parent step asks: every odd square `n > 640` reaches a prime under `m ↦ σ m - 1`.

This file proves outright, with no `sorry`, no extra axiom and no `native_decide`, the window
`640 < n ≤ 9801` — all 37 odd squares `27^2 … 99^2` — and leaves the strictly narrower residual
tail `n > 9801` as `H2`:

* `H1` — the window `640 < n ≤ 9801` for odd squares (proved below, `window`);
* `H2` — the open tail `n > 9801` for odd squares;
* `main` — `H1 → H2 →` the parent step.

Method. Each case carries its explicit stopping index and its endpoint prime, so nothing searches.
The iterate `step^[… ] ((27 + 2 i)^2)` is evaluated by the *kernel* (`decide +kernel`, from the
factorization formula for `σ`, never the noncomputable divisor set) and the endpoint primality is
checked by `norm_num` (trial division), which is far cheaper in the kernel than `decide` on
`Nat.Prime`, whose decision procedure recurses to depth `~ n`. Largest endpoint here: 53759.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- The window `640 < n ≤ 9801` of the odd square tail, proved below. -/
def H1 : Prop := ∀ n : ℕ, 640 < n → n ≤ 9801 → Odd n → IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The open odd square tail `n > 9801`. -/
def H2 : Prop := ∀ n : ℕ, 9801 < n → Odd n → IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- `σ n - 1`, evaluated from the factorization formula so that the kernel never unfolds the
noncomputable divisor set. Reused from the merged reductions of this problem. -/
private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

private theorem step_pow (k n : ℕ) :
    step^[k] n = (fun m => ArithmeticFunction.sigma 1 m - 1)^[k] n := by
  rw [step_eq]

/-- The stopping index of the odd square `(27 + 2 i)^2`. -/
private def idx : List ℕ := [7, 10, 3, 4, 3, 4, 2, 4, 6, 2, 7, 2, 2, 4, 2, 4, 2, 7, 6, 8, 3, 4, 4, 10, 3, 2, 2, 2, 3, 5, 6, 2, 2, 5, 7, 3, 2]

/-- The endpoint prime reached by the odd square `(27 + 2 i)^2`. -/
private def val : List ℕ := [9743, 6719, 2687, 8431, 2903, 3119, 3779, 5039, 7823, 9371, 11423, 7687, 11519, 8783, 8969, 11279, 10079, 11423, 17159, 24623, 9239, 17327, 14519, 23831, 29759, 15959, 14879, 31247, 23327, 38639, 53759, 21059, 21599, 35279, 39503, 18059, 41999]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Odd squares `640 < k^2 ≤ 9801` (`k = 27, 29, …, 99`) reach their listed prime at their
listed index. -/
private theorem table (i : Fin 37) :
    (step^[idx.getD i.val 0] ((27 + 2 * i.val) ^ 2)) = val.getD i.val 0 ∧
      Nat.Prime (val.getD i.val 0) := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> (simp only [val, List.getD_cons_zero, List.getD_cons_succ]; norm_num)

/-- The reduction: the kernel-checked window plus the strictly narrower open tail. -/
theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hodd hsq
  by_cases hw : n ≤ 9801
  · exact h1 n (by omega) hw hodd hsq
  · exact h2 n (by omega) hodd hsq

/-- The window: odd squares `640 < n ≤ 9801` reach a prime. -/
theorem window : H1 := by
  intro n h640 hB hodd hsq
  obtain ⟨k, hk⟩ := hsq.exists_sq
  have hko : Odd k := by
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      obtain ⟨r, hr⟩ := he
      have h2 : Even (k ^ 2) := ⟨2 * (r * r), by rw [hr]; ring⟩
      rw [hk] at hodd
      exact (Nat.not_odd_iff_even.mpr h2) hodd
    · exact ho
  obtain ⟨u, hu⟩ := hko
  have hk27 : 27 ≤ k := by
    by_contra! h
    have hle : k ≤ 25 := by omega
    have hle' : k ^ 2 ≤ 25 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hk] at hle'
    omega
  have hkB : k ≤ 99 := by
    by_contra! h
    have hge : 101 ≤ k := by omega
    have hge' : 101 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hk] at hge'
    omega
  set i : Fin 37 := ⟨(k - 27) / 2, by omega⟩ with hi
  have hival : i.val = (k - 27) / 2 := by rw [hi]
  obtain ⟨hval, hprime⟩ := table i
  refine ⟨idx.getD i.val 0, ?_⟩
  have hidx : 27 + 2 * i.val = k := by omega
  rw [← step_pow, hk, ← hidx, hval]
  exact hprime

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1_H2_R1

