import OMAReductions.R_oeis_a217564_R1

/-!
# The number of primes in `(x/2, x]` is unbounded

Suppose `π x - π (x / 2) ≤ C` for every `x`. Since `2 ^ (k + 1) / 2 = 2 ^ k`, telescoping
gives `π (2 ^ k) ≤ C * k` for all `k`. On the other hand Chebyshev's elementary bounds in
Mathlib give `2 ^ k * log 2 - log (2 ^ k + 1) ≤ ψ (2 ^ k) ≤ π (2 ^ k) * log (2 ^ k)`, and
`log (2 ^ k + 1) ≤ (k + 1) * log 2`. Dividing by `log 2` yields
`2 ^ k ≤ k + 1 + C * k * k`, which fails for `k = 16 * (C + 2)`, because
`2 ^ k = (2 ^ j) ^ 4 > j ^ 4` with `j = 4 * (C + 2)`.
-/

theorem telescope (C : ℕ)
    (h : ∀ x : ℕ, Nat.primeCounting x - Nat.primeCounting (x / 2) ≤ C) (k : ℕ) :
    Nat.primeCounting (2 ^ k) ≤ C * k := by
  induction k with
  | zero => simp [Nat.primeCounting_one]
  | succ k ih =>
    have h1 := h (2 ^ (k + 1))
    have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ]; simp
    rw [h2] at h1
    rw [Nat.mul_succ]
    omega

theorem pow_bound (C k : ℕ) (hkdef : k = 4 * (4 * (C + 2))) :
    k + 1 + C * k * k < 2 ^ k := by
  set j := 4 * (C + 2) with hj
  have hjk : k = 4 * j := hkdef
  have hlt : j < 2 ^ j := j.lt_two_pow_self
  have h4 : j ^ 4 < (2 ^ j) ^ 4 := Nat.pow_lt_pow_left hlt (by norm_num)
  have hpow : 2 ^ k = (2 ^ j) ^ 4 := by
    rw [hjk, mul_comm, pow_mul]
  have hpoly : k + 1 + C * k * k ≤ j ^ 4 := by
    rw [hjk, hj]
    ring_nf
    nlinarith [Nat.zero_le C, sq_nonneg C, Nat.zero_le (C ^ 3), Nat.zero_le (C ^ 4)]
  rw [hpow]
  exact lt_of_le_of_lt hpoly h4

theorem real_bound (C k : ℕ) (hk : Nat.primeCounting (2 ^ k) ≤ C * k) :
    2 ^ k ≤ k + 1 + C * k * k := by
  have A := Chebyshev.psi_ge (2 ^ k)
  have B := Chebyshev.psi_le_primeCounting_mul_log (2 ^ k)
  have hc : (Nat.primeCounting (2 ^ k) : ℝ) ≤ (C : ℝ) * k := by exact_mod_cast hk
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have hlog1 : Real.log (((2 ^ k : ℕ) : ℝ) + 1) ≤ (k + 1) * Real.log 2 := by
    have hle : (((2 ^ k : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h' : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      rw [pow_succ]
      linarith
    calc Real.log (((2 ^ k : ℕ) : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
          Real.log_le_log (by positivity) hle
      _ = (k + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  rw [hlog] at B
  have hk0 : (0 : ℝ) ≤ k * Real.log 2 := by positivity
  have hB2 : (Nat.primeCounting (2 ^ k) : ℝ) * (k * Real.log 2) ≤ ((C : ℝ) * k) * (k * Real.log 2) :=
    mul_le_mul_of_nonneg_right hc hk0
  have hmain : (((2 ^ k : ℕ) : ℝ)) * Real.log 2 ≤ ((k : ℝ) + 1 + C * k * k) * Real.log 2 := by
    nlinarith
  have hreal : (((2 ^ k : ℕ) : ℝ)) ≤ (k : ℝ) + 1 + C * k * k := le_of_mul_le_mul_right hmain l2
  exact_mod_cast hreal

theorem OMA.solution : OMA.R_oeis_a217564_R1.H2 := by
  intro C
  by_contra hcon
  push Not at hcon
  have h1 := real_bound C (4 * (4 * (C + 2))) (telescope C hcon _)
  have h2 := pow_bound C (4 * (4 * (C + 2))) rfl
  omega

