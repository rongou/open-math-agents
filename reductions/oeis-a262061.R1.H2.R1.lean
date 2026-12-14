import OMAReductions.R_oeis_a262061_R1
import Mathlib

/-!
# Reduction oeis-a262061.R1.H2.R1: the open tail from Firoozbakht's conjecture and Euler's bound

The step `H2` of `reductions/oeis-a262061.R1.lean` is the weak form of Firoozbakht's conjecture
`(log p_(n+1) / log p_n)^n < e` restricted to the open tail `n > 50`. This reduction splits the
tail into two independent published statements:

* `H1`: Firoozbakht's conjecture (Firoozbakht 1982; see also the OEIS A262061 entry and
  Nicholson 1961), in its standard whole-class form `p_(n+1)^n < p_n^(n+1)`, i.e.
  `p_(n+1) < p_n^(1 + 1/n)`, for every `n ≥ 1`. This is the genuinely open ingredient.
* `H2`: Euler's bound, the classical inequality `(1 + 1/n)^n < e` for every `n ≥ 1`
  (the sequence `(1 + 1/n)^n` increases to `e`; Euler, 1731).

`main` instantiates both at the primes of the target: Firoozbakht gives, after casting to the
reals and taking logarithms, `n * log p_(n+1) < (n + 1) * log p_n`, i.e.
`log p_(n+1) / log p_n < 1 + 1/n`; raising this to the `n`-th power and applying Euler's bound
closes the tail inequality for every `n > 50`.
-/

namespace OMA.R_oeis_a262061_R1_H2_R1

/-- Firoozbakht's conjecture (1982), whole-class standard form: `p_(n+1)^n < p_n^(n+1)`,
equivalently `p_(n+1) < p_n^(1 + 1/n)`, for every `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a262061.prime (n + 1) ^ n < OMA.S_oeis_a262061.prime n ^ (n + 1)

/-- Euler's bound: every term of the classical sequence `(1 + 1/n)^n` is below `e`,
for every `n ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 + 1 / (n : ℝ)) ^ n < Real.exp 1

theorem main : H1 → H2 → OMA.R_oeis_a262061_R1.H2 := by
  intro hf hb n hn
  have hn1 : 1 ≤ n := by omega
  set p := OMA.S_oeis_a262061.prime n
  set q := OMA.S_oeis_a262061.prime (n + 1)
  have hpn : Nat.Prime p := Nat.prime_nth_prime (n - 1)
  have hqn : Nat.Prime q := Nat.prime_nth_prime n
  have hp2 : 2 ≤ p := Nat.Prime.two_le hpn
  have hq2 : 2 ≤ q := Nat.Prime.two_le hqn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Firoozbakht, cast to the reals and taken under `log`
  have hfrob : q ^ n < p ^ (n + 1) := hf n hn1
  have hpow : (q : ℝ) ^ n < (p : ℝ) ^ (n + 1) := by exact_mod_cast hfrob
  have hlog : Real.log ((q : ℝ) ^ n) < Real.log ((p : ℝ) ^ (n + 1)) :=
    Real.log_lt_log (pow_pos hq0 n) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  -- so the log ratio is below `1 + 1/n`
  have hlt : Real.log (q : ℝ) / Real.log (p : ℝ) < 1 + 1 / (n : ℝ) := by
    rw [div_lt_iff₀ hlp]
    have hmul : (1 + 1 / (n : ℝ)) * Real.log (p : ℝ)
        = ((n : ℝ) + 1) * Real.log (p : ℝ) / n := by
      field_simp [hn0.ne']
    rw [hmul, lt_div_iff₀ hn0, mul_comm]
    exact hlog
  -- raise to the n-th power and apply Euler's bound
  have hstep : (Real.log (q : ℝ) / Real.log (p : ℝ)) ^ n < (1 + 1 / (n : ℝ)) ^ n :=
    pow_lt_pow_left₀ (n := n) hlt (le_of_lt (div_pos hlogq hlp)) (by omega)
  exact lt_trans hstep (hb n hn1)

end OMA.R_oeis_a262061_R1_H2_R1