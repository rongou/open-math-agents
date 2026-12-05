import OMAStatements.S_mo_277662
import Mathlib

open OMA.S_mo_277662 in
theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp0 hp1
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - p := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = q ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; nlinarith
  have gq : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0.le hq1
  have gr : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0.le hr1
  have nq : HasSum (fun n : ℕ => (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1)
  have nr : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  have hlq : ∀ n : ℕ, Real.log (q ^ n * p) = n * Real.log q + Real.log p := fun n => by
    rw [Real.log_mul (pow_pos hq0 n).ne' hp0.ne', Real.log_pow]
  have hD : HasSum (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i))
      (2 * p ^ 2 * Real.log p * (1 - r)⁻¹ + 2 * p ^ 2 * Real.log q * (r / (1 - r) ^ 2)) := by
    have e : (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i))
        = fun i : ℕ => 2 * p ^ 2 * Real.log p * r ^ i
          + 2 * p ^ 2 * Real.log q * ((i : ℝ) * r ^ i) := by
      funext i
      unfold Pdiag
      rw [← hq, Real.log_pow, hlq, hr]
      push_cast
      ring
    rw [e]
    exact (gr.mul_left _).add (nr.mul_left _)
  have s0 : HasSum (fun x : ℕ × ℕ => r ^ x.1 * q ^ x.2) ((1 - r)⁻¹ * (1 - q)⁻¹) :=
    gr.mul gq (gr.summable.mul_of_nonneg gq.summable
      (fun n => pow_nonneg hr0.le n) (fun n => pow_nonneg hq0.le n))
  have s1 : HasSum (fun x : ℕ × ℕ => ((x.1 : ℝ) * r ^ x.1) * q ^ x.2)
      (r / (1 - r) ^ 2 * (1 - q)⁻¹) :=
    nr.mul gq (nr.summable.mul_of_nonneg gq.summable
      (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0.le n))
      (fun n => pow_nonneg hq0.le n))
  have s2 : HasSum (fun x : ℕ × ℕ => r ^ x.1 * ((x.2 : ℝ) * q ^ x.2))
      ((1 - r)⁻¹ * (q / (1 - q) ^ 2)) :=
    gr.mul nq (gr.summable.mul_of_nonneg nq.summable
      (fun n => pow_nonneg hr0.le n)
      (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0.le n)))
  have hO : HasSum (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x))
      (2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q) * ((1 - r)⁻¹ * (1 - q)⁻¹)
        + 4 * p ^ 2 * q * Real.log q * (r / (1 - r) ^ 2 * (1 - q)⁻¹)
        + 2 * p ^ 2 * q * Real.log q * ((1 - r)⁻¹ * (q / (1 - q) ^ 2))) := by
    have e : (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x))
        = fun x : ℕ × ℕ =>
          2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q) * (r ^ x.1 * q ^ x.2)
          + 4 * p ^ 2 * q * Real.log q * (((x.1 : ℝ) * r ^ x.1) * q ^ x.2)
          + 2 * p ^ 2 * q * Real.log q * (r ^ x.1 * ((x.2 : ℝ) * q ^ x.2)) := by
      funext x
      unfold Poff
      rw [← hq]
      have hA : 0 < q ^ x.1 * p := by positivity
      have hB : 0 < q ^ (x.1 + x.2 + 1) * p := by positivity
      rw [Real.log_mul (mul_pos two_pos hA).ne' hB.ne', Real.log_mul two_ne_zero hA.ne',
        hlq, hlq, hr]
      push_cast
      ring
    rw [e]
    exact ((s0.mul_left _).add (s1.mul_left _)).add (s2.mul_left _)
  unfold entropy2
  rw [hD.tsum_eq, hO.tsum_eq, hr, hq]
  have h1 : (2 - p) ≠ 0 := by linarith
  have h2 : 1 - (1 - p) ^ 2 ≠ 0 := by
    have : 0 < p * (2 - p) := mul_pos hp0 (by linarith)
    intro h
    nlinarith
  have h3 : 1 - (1 - p) = p := by ring
  rw [h3]
  field_simp
  ring
