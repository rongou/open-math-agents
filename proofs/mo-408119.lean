import OMAStatements.S_mo_408119
open Finset
open scoped Real

-- Problem: generalization of Pompeiu's theorem (MathOverflow 408119)
-- Credit: @yhay81
-- |X - A_j| = 2 r sin(π j / n - t / 2); expanding (2 sin β)^k into exponentials, every
-- alternating sum over j is a geometric sum of an n-th root of unity different from 1.

namespace OMA.P408119

open Complex

theorem geom_zero (n m : ℕ) (hn : 0 < n) (hm0 : 0 < m) (hm : m < 2 * n) (he : Even m) :
    ∑ j ∈ range n, exp (π * I * m / n) ^ j = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨q, rfl⟩ := he
  have hw1 : exp (π * I * ((q + q : ℕ) : ℂ) / n) ^ n = 1 := by
    rw [← exp_nat_mul]
    rw [show (n : ℂ) * (π * I * ((q + q : ℕ) : ℂ) / n) = q * (2 * π * I) by
      field_simp; push_cast; ring]
    exact exp_nat_mul_two_pi_mul_I q
  have hwne : exp (π * I * ((q + q : ℕ) : ℂ) / n) ≠ 1 := by
    intro h
    rw [exp_eq_one_iff] at h
    obtain ⟨N, hN⟩ := h
    have hπI : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
    rw [div_eq_iff hn0] at hN
    have h2 : ((q + q : ℕ) : ℂ) = 2 * n * N := by
      apply mul_left_cancel₀ hπI
      linear_combination hN
    have h3 : ((q + q : ℕ) : ℤ) = 2 * n * N := by exact_mod_cast h2
    push_cast at h3
    have hm0' : (0 : ℤ) < q + q := by exact_mod_cast hm0
    have hm' : (q + q : ℤ) < 2 * n := by exact_mod_cast hm
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    rcases le_or_gt N 0 with hN0 | hN0
    · nlinarith
    · have : (1 : ℤ) ≤ N := hN0
      nlinarith
  rw [geom_sum_eq hwne, hw1]
  simp

theorem inner_zero (n k l : ℕ) (hn : Odd n) (hk : Odd k) (hkn : k + 2 ≤ n) (hl : l ≤ k)
    (t : ℝ) :
    ∑ j ∈ range n, (-1 : ℂ) ^ j *
        exp ((π * ((j : ℂ) + 1) / n - t / 2) * I * ((k : ℂ) - 2 * l)) = 0 := by
  have hnpos : 0 < n := hn.pos
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hmc : ((k + n - 2 * l : ℕ) : ℂ) = (k : ℂ) - 2 * l + n := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsum : ∀ j ∈ range n, (-1 : ℂ) ^ j *
        exp ((π * ((j : ℂ) + 1) / n - t / 2) * I * ((k : ℂ) - 2 * l)) =
      exp ((π / n - t / 2) * I * ((k : ℂ) - 2 * l)) *
        exp (π * I * ((k + n - 2 * l : ℕ) : ℂ) / n) ^ j := by
    intro j _
    rw [← exp_pi_mul_I, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, hmc]
    congr 1
    field_simp
    ring
  rw [sum_congr rfl hsum, ← mul_sum]
  rw [geom_zero n (k + n - 2 * l) hnpos (by omega) (by omega)]
  · simp
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hk
    exact ⟨a + b + 1 - l, by omega⟩

theorem key (n k : ℕ) (hn : Odd n) (hk : Odd k) (hkn : k + 2 ≤ n) (t : ℝ) :
    ∑ j ∈ range n,
      (-1 : ℝ) ^ j * (2 * Real.sin (π * ((j : ℝ) + 1) / n - t / 2)) ^ k = 0 := by
  rw [← Complex.ofReal_inj]
  push_cast
  have hpt : ∀ j ∈ range n,
      (-1 : ℂ) ^ j * (2 * sin (π * ((j : ℂ) + 1) / n - t / 2)) ^ k =
        ∑ l ∈ range (k + 1), (I ^ k * (-1) ^ (k - l) * (k.choose l : ℂ)) *
          ((-1 : ℂ) ^ j *
            exp ((π * ((j : ℂ) + 1) / n - t / 2) * I * ((k : ℂ) - 2 * l))) := by
    intro j _
    set β : ℂ := π * ((j : ℂ) + 1) / n - t / 2
    rw [two_sin, mul_pow, show exp (-β * I) - exp (β * I) = exp (-β * I) + -exp (β * I) by ring,
      add_pow, sum_mul, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [neg_pow (exp (β * I)), ← exp_nat_mul, ← exp_nat_mul]
    have he : exp (l * (-β * I)) * exp (((k - l : ℕ) : ℂ) * (β * I)) =
        exp (β * I * ((k : ℂ) - 2 * l)) := by
      rw [← exp_add, Nat.cast_sub hl']
      congr 1
      ring
    rw [← he]
    ring
  rw [sum_congr rfl hpt, sum_comm]
  refine sum_eq_zero fun l hl => ?_
  have hl' : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [← mul_sum, inner_zero n k l hn hk hkn hl' t, mul_zero]

theorem dist_eq (n : ℕ) (hn : 0 < n) (c : ℂ) (r α ε : ℝ) (hr : 0 < r) (hε : ε = 1 ∨ ε = -1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * π / n) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    dist (c + r * exp (I * (α + ε * t))) (c + r * exp (I * (α + ε * (2 * π * j / n))))
      = r * (2 * Real.sin (π * (j : ℝ) / n - t / 2)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 ≤ π * (j : ℝ) / n - t / 2 := by
    have : π / n ≤ π * (j : ℝ) / n := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      gcongr
      nlinarith [Real.pi_pos]
    have : t / 2 ≤ π / n := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc t ≤ 2 * π / n := ht
        _ = π / n * 2 := by ring
    linarith
  have hbpi : π * (j : ℝ) / n - t / 2 ≤ π := by
    have : π * (j : ℝ) / n ≤ π := by
      rw [div_le_iff₀ hnr]
      have : (j : ℝ) ≤ n := by exact_mod_cast hjn
      nlinarith [Real.pi_pos]
    linarith
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hb0 hbpi
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
  have hsplit : exp (I * (α + ε * t)) - exp (I * (α + ε * (2 * π * j / n))) =
      exp (I * ((α + ε * (2 * π * j / n) : ℝ) : ℂ)) *
        (exp (I * ((ε * (t - 2 * π * j / n) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub_one, ← exp_add]
    congr 2 <;> (push_cast; ring)
  rw [hsplit, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_exp_I_mul_ofReal_sub_one]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos hr]
  congr 1
  rcases hε with rfl | rfl
  · rw [show 1 * (t - 2 * π * j / n) / 2 = -(π * (j : ℝ) / n - t / 2) by ring,
      Real.sin_neg, mul_neg, abs_neg, abs_of_nonneg (by linarith)]
  · rw [show -1 * (t - 2 * π * j / n) / 2 = π * (j : ℝ) / n - t / 2 by ring,
      abs_of_nonneg (by linarith)]

end OMA.P408119

open OMA.P408119 in
theorem OMA.solution : type_of% @OMA.S_mo_408119.main := by
  intro n hn c r α ε hr hε t ht0 ht k hk hkn
  have hnpos : 0 < n := hn.pos
  have hk2 : k + 2 ≤ n := by
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hk
    omega
  show ∑ j ∈ Icc 1 n, (-1 : ℝ) ^ (j + 1) *
      dist (c + r * Complex.exp (Complex.I * (α + ε * t)))
        (c + r * Complex.exp (Complex.I * (α + ε * (2 * π * j / n)))) ^ k = 0
  have hd : ∀ j ∈ Icc 1 n, (-1 : ℝ) ^ (j + 1) *
      dist (c + r * Complex.exp (Complex.I * (α + ε * t)))
        (c + r * Complex.exp (Complex.I * (α + ε * (2 * π * j / n)))) ^ k =
      r ^ k * ((-1 : ℝ) ^ (j + 1) * (2 * Real.sin (π * (j : ℝ) / n - t / 2)) ^ k) := by
    intro j hj
    rw [mem_Icc] at hj
    rw [dist_eq n hnpos c r α ε hr hε t ht0 ht j hj.1 hj.2]
    ring
  rw [sum_congr rfl hd, ← mul_sum]
  have hsh : ∑ j ∈ Icc 1 n,
      (-1 : ℝ) ^ (j + 1) * (2 * Real.sin (π * (j : ℝ) / n - t / 2)) ^ k =
      ∑ j ∈ range n,
        (-1 : ℝ) ^ j * (2 * Real.sin (π * ((j : ℝ) + 1) / n - t / 2)) ^ k := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun j _ => ?_
    push_cast
    ring_nf
  rw [hsh, key n k hn hk hk2 t, mul_zero]

