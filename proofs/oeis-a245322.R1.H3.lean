import OMAReductions.R_oeis_a245322_R1
import Mathlib

/-! Bala's periodicity congruences for A245322. The explicit formula
`2^m * m! * partOdd n m = ∑ k, (-1)^k * C(m,k) * (m - 2k)^n` (from the recursion of `partOdd`),
Fermat's little theorem termwise, and `p ∣ m!` for `m ≥ p` give `a (n + T) ≡ a n [ZMOD p]`
whenever `p - 1 ∣ T` and `4 ∣ T`. -/

open OMA.S_oeis_a245322 Finset

namespace OMA.P_a245322b

theorem p0 (x : ℕ) : partOdd x 0 = if x = 0 then 1 else 0 := by
  cases x with
  | zero => simp [partOdd]
  | succ x => simp [partOdd]

theorem pzs (m : ℕ) : partOdd 0 (m + 1) = 0 := by simp [partOdd]

theorem pss (n m : ℕ) : partOdd (n + 1) (m + 1) =
    ∑ j ∈ range (n / 2 + 1), n.choose (2 * j) * partOdd (n - 2 * j) m := by
  rw [partOdd]

theorem lt_zero : ∀ m n, n < m → partOdd n m = 0
  | 0, n, h => by omega
  | m + 1, 0, _ => pzs m
  | m + 1, n + 1, h => by
    rw [pss]
    apply Finset.sum_eq_zero
    intro j hj
    rw [lt_zero m (n - 2 * j) (by omega), mul_zero]

theorem par_zero : ∀ m n, Odd (n + m) → partOdd n m = 0
  | 0, n, h => by
    rw [p0, if_neg]
    rintro rfl
    simp at h
  | m + 1, 0, _ => pzs m
  | m + 1, n + 1, h => by
    rw [pss]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : 2 * j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    rw [par_zero m (n - 2 * j) ?_, mul_zero]
    obtain ⟨r, hr⟩ := h
    exact ⟨r - j - 1, by omega⟩

def F (n m : ℕ) : ℤ :=
  ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) * ((m : ℤ) - 2 * k) ^ n

theorem evsum : ∀ n (g : ℕ → ℤ), ∑ i ∈ range (n + 1), (1 + (-1 : ℤ) ^ i) * g i =
    2 * ∑ j ∈ range (n / 2 + 1), g (2 * j)
  | 0, g => by simp
  | 1, g => by simp [Finset.sum_range_succ]
  | n + 2, g => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, evsum n g,
      show (n + 2) / 2 + 1 = (n / 2 + 1) + 1 by omega, Finset.sum_range_succ _ (n / 2 + 1)]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have e1 : (k + k) / 2 + 1 = k + 1 := by omega
      rw [e1, show 2 * (k + 1) = k + k + 2 by ring]
      have h1 : (-1 : ℤ) ^ (k + k + 1) = -1 := by
        rw [pow_succ, ← two_mul, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ (k + k + 2) = 1 := by
        rw [pow_succ, h1]; ring
      rw [h1, h2]; ring
    · have e1 : (2 * k + 1) / 2 + 1 = k + 1 := by omega
      rw [e1, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      have h1 : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ (2 * k + 1 + 2) = -1 := by
        rw [show 2 * k + 1 + 2 = 2 * k + 1 + 1 + 1 by ring, pow_succ, h1]; ring
      rw [h1, h2]; ring

theorem binev (n : ℕ) (y : ℤ) : (y + 1) ^ n + (y - 1) ^ n =
    2 * ∑ j ∈ range (n / 2 + 1), (n.choose (2 * j) : ℤ) * y ^ (n - 2 * j) := by
  rw [← evsum n (fun i => (n.choose i : ℤ) * y ^ (n - i))]
  have h1 : (y + 1) ^ n = ∑ i ∈ range (n + 1), (n.choose i : ℤ) * y ^ (n - i) := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp; ring
  have h2 : (y - 1) ^ n = ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n.choose i : ℤ) * y ^ (n - i)) := by
    rw [sub_eq_neg_add, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem stepB (n m : ℕ) : F (n + 1) (m + 1) = ((m : ℤ) + 1) *
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
      (((m : ℤ) - 2 * k + 1) ^ n + ((m : ℤ) - 2 * k - 1) ^ n) := by
  have h1 : ∀ k ∈ range (m + 2), (-1 : ℤ) ^ k * ((m + 1).choose k : ℤ) * (((m + 1 : ℕ) : ℤ) - 2 * k) ^ (n + 1)
      = ((m : ℤ) + 1) * ((-1 : ℤ) ^ k * (m.choose k : ℤ) * ((m : ℤ) - 2 * k + 1) ^ n) -
        (-1 : ℤ) ^ k * (((k * (m + 1).choose k : ℕ)) : ℤ) * ((m : ℤ) + 1 - 2 * k) ^ n := by
    intro k hk
    have hk' : k ≤ m + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have e1 : ((m.choose k * (m + 1) : ℕ) : ℤ) = (((m + 1).choose k * (m + 1 - k) : ℕ) : ℤ) := by
      rw [Nat.choose_mul_succ_eq]
    push_cast [Nat.cast_sub hk'] at e1 ⊢
    rw [pow_succ]
    linear_combination (-(-1 : ℤ) ^ k * ((m : ℤ) + 1 - 2 * k) ^ n) * e1
  rw [F, Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_succ,
    Finset.sum_range_succ' (fun k => (-1 : ℤ) ^ k * (((k * (m + 1).choose k : ℕ)) : ℤ) * ((m : ℤ) + 1 - 2 * k) ^ n)]
  simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_mul]
  try simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e2 : (((m + 1) * m.choose j : ℕ) : ℤ) = (((m + 1).choose (j + 1) * (j + 1) : ℕ) : ℤ) := by
    rw [Nat.add_one_mul_choose_eq]
  push_cast at e2 ⊢
  rw [pow_succ]
  linear_combination (-(-1 : ℤ) ^ j * ((m : ℤ) - 2 * j - 1) ^ n) * e2

theorem closed : ∀ m n, (2 : ℤ) ^ m * (m.factorial : ℤ) * (partOdd n m : ℤ) = F n m
  | 0, n => by
    rw [p0]
    cases n <;> simp [F]
  | m + 1, 0 => by
    rw [pzs]
    have := Int.alternating_sum_range_choose (n := m + 1)
    simp only [F, pow_zero, mul_one, Nat.cast_zero, mul_zero]
    rw [this]; simp
  | m + 1, n + 1 => by
    rw [stepB, pss]
    simp_rw [binev]
    have hc : ∀ j, (2 : ℤ) ^ m * (m.factorial : ℤ) * (partOdd (n - 2 * j) m : ℤ) = F (n - 2 * j) m :=
      fun j => closed m (n - 2 * j)
    calc (2 : ℤ) ^ (m + 1) * ((m + 1).factorial : ℤ) *
          ((∑ j ∈ range (n / 2 + 1), n.choose (2 * j) * partOdd (n - 2 * j) m : ℕ) : ℤ)
        = ∑ j ∈ range (n / 2 + 1), 2 * ((m : ℤ) + 1) * (n.choose (2 * j) : ℤ) * F (n - 2 * j) m := by
          push_cast
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [← hc j, Nat.factorial_succ]
          push_cast
          ring
      _ = ∑ j ∈ range (n / 2 + 1), ∑ k ∈ range (m + 1), ((m : ℤ) + 1) * ((-1 : ℤ) ^ k *
            (m.choose k : ℤ) * (2 * ((n.choose (2 * j) : ℤ) * ((m : ℤ) - 2 * k) ^ (n - 2 * j)))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [F, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]

theorem ferm (p : ℕ) (hp : p.Prime) (T : ℕ) (hT : (p - 1) ∣ T) (n : ℕ) (hn : 1 ≤ n) (x : ℤ) :
    (p : ℤ) ∣ x ^ (n + T) - x ^ n := by
  by_cases hx : (p : ℤ) ∣ x
  · exact dvd_sub (dvd_pow hx (by omega)) (dvd_pow hx (by omega))
  · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hc : IsCoprime x p := (hpz.irreducible.coprime_iff_not_dvd.mpr hx).symm
    obtain ⟨c, rfl⟩ := hT
    have h1 := Int.ModEq.pow_card_sub_one_eq_one hp hc
    have h2 : x ^ ((p - 1) * c) ≡ 1 [ZMOD p] := by
      rw [pow_mul]; simpa using h1.pow c
    have h3 : x ^ (n + (p - 1) * c) ≡ x ^ n [ZMOD p] := by
      rw [pow_add]; simpa using (Int.ModEq.refl (x ^ n)).mul h2
    exact Int.ModEq.dvd h3.symm

theorem key2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (T : ℕ) (hT : (p - 1) ∣ T) (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) : (p : ℤ) ∣ (((m ^ (n + T) * m.factorial * partOdd (n + T) m : ℕ) : ℤ) -
      ((m ^ n * m.factorial * partOdd n m : ℕ) : ℤ)) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have e : ∀ N, (2 : ℤ) ^ m * ((m ^ N * m.factorial * partOdd N m : ℕ) : ℤ) =
      ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) * (((m : ℤ) * ((m : ℤ) - 2 * k)) ^ N) := by
    intro N
    have hc := closed m N
    push_cast
    calc (2 : ℤ) ^ m * ((m : ℤ) ^ N * (m.factorial : ℤ) * (partOdd N m : ℤ))
        = (m : ℤ) ^ N * ((2 : ℤ) ^ m * (m.factorial : ℤ) * (partOdd N m : ℤ)) := by ring
      _ = (m : ℤ) ^ N * F N m := by rw [hc]
      _ = _ := by
        rw [F, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_pow]; ring
  have hd : (p : ℤ) ∣ (2 : ℤ) ^ m * ((((m ^ (n + T) * m.factorial * partOdd (n + T) m : ℕ) : ℤ) -
      ((m ^ n * m.factorial * partOdd n m : ℕ) : ℤ))) := by
    rw [mul_sub, e, e, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    exact Dvd.dvd.mul_left (ferm p hp T hT n hn _) _
  rcases hpz.dvd_or_dvd hd with h2 | h2
  · exfalso
    have h22 : (p : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow h2
    have h23 : p ∣ 2 := by exact_mod_cast h22
    have := Nat.le_of_dvd (by norm_num) h23
    have := hp.two_le
    omega
  · exact h2

theorem aext (n T : ℕ) : a n = ∑ m ∈ range (n + T + 1),
    (-1 : ℤ) ^ ((n - m) / 2) * ((m ^ n * m.factorial * partOdd n m : ℕ) : ℤ) := by
  rw [a, show n + T + 1 = (n + 1) + T by omega, Finset.sum_range_add _ (n + 1) T]
  have h0 : ∑ x ∈ range T, (-1 : ℤ) ^ ((n - (n + 1 + x)) / 2) *
      (((n + 1 + x) ^ n * (n + 1 + x).factorial * partOdd n (n + 1 + x) : ℕ) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [lt_zero (n + 1 + x) n (by omega)]
    simp
  rw [h0, add_zero]

theorem period (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (T : ℕ) (hT : (p - 1) ∣ T) (hT4 : 4 ∣ T)
    (n : ℕ) (hn : 1 ≤ n) : (p : ℤ) ∣ a (n + T) - a n := by
  rw [aext n T, a, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro m _
  by_cases hmp : p ≤ m
  · have hf : (p : ℤ) ∣ (m.factorial : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hmp)
    apply dvd_sub
    · apply Dvd.dvd.mul_left; push_cast; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hf _) _
    · apply Dvd.dvd.mul_left; push_cast; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hf _) _
  · by_cases hpar : Odd (n + m)
    · have hpar' : Odd (n + T + m) := by
        obtain ⟨r, hr⟩ := hpar
        obtain ⟨c, hc⟩ := hT4
        exact ⟨r + 2 * c, by omega⟩
      rw [par_zero m n hpar, par_zero m (n + T) hpar']
      simp
    · have hk := key2 p hp hp2 T hT n hn m
      by_cases hnm : m ≤ n
      · have hev : Even (n + m) := Nat.not_odd_iff_even.mp hpar
        obtain ⟨r, hr⟩ := hev
        obtain ⟨c, hc⟩ := hT4
        have hs : (n + T - m) / 2 = (n - m) / 2 + 2 * c := by omega
        rw [hs, pow_add (-1 : ℤ) ((n - m) / 2) (2 * c), pow_mul (-1 : ℤ) 2 c]
        simp only [neg_one_sq, one_pow, mul_one]
        rw [← mul_sub]
        exact Dvd.dvd.mul_left hk _
      · have h0 : partOdd n m = 0 := lt_zero m n (by omega)
        rw [h0] at hk ⊢
        simp only [mul_zero, Nat.cast_zero, sub_zero] at hk ⊢
        exact Dvd.dvd.mul_left hk _

end OMA.P_a245322b

open OMA.P_a245322b

theorem OMA.solution : OMA.R_oeis_a245322_R1.H3 := by
  intro p n hp hp4 hn
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  exact (Int.modEq_iff_dvd.mpr
    (period p hp hp2 (2 * (p - 1)) (dvd_mul_left _ _) (by omega) n hn)).symm
