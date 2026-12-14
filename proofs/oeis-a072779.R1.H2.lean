import OMAReductions.R_oeis_a072779_R1
import Mathlib

open OMA.S_oeis_a072779

namespace OMA.P_a072779

/-- `S n = σ₂ n` and `T n = φ n * σ₁ n`, as integers. Both are multiplicative. -/
def S (n : ℕ) : ℤ := (ArithmeticFunction.sigma 2 n : ℤ)
def T (n : ℕ) : ℤ := ((n.totient * ArithmeticFunction.sigma 1 n : ℕ) : ℤ)

theorem a_eq (n : ℕ) : (a n : ℤ) = S n + T n := by
  unfold a sigma S T
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  push_cast; ring

theorem T_nonneg (n : ℕ) : 0 ≤ T n := by unfold T; positivity

theorem S_mul {a b : ℕ} (h : a.Coprime b) : S (a * b) = S a * S b := by
  unfold S; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]; push_cast; ring

theorem T_mul {a b : ℕ} (h : a.Coprime b) : T (a * b) = T a * T b := by
  unfold T
  rw [Nat.totient_mul h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast; ring

theorem S_pp {p k : ℕ} (hp : p.Prime) :
    S (p ^ k) = ∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ (j * 2) := by
  unfold S; rw [ArithmeticFunction.sigma_apply_prime_pow hp]; push_cast; rfl

theorem T_pp {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    T (p ^ k) = (p : ℤ) ^ (k - 1) * ((p : ℤ) ^ (k + 1) - 1) := by
  unfold T
  rw [Nat.totient_prime_pow hp hk, ArithmeticFunction.sigma_apply_prime_pow hp]
  push_cast [Nat.cast_sub hp.one_le]
  simp only [mul_one]
  rw [← geom_sum_mul]
  ring

/-- The invariant proved over the multiplicative structure of `n`. -/
def P (n : ℕ) : Prop :=
  0 < n →
    (1 < n → (n : ℤ) ^ 2 + 1 ≤ S n) ∧ (n : ℤ) ^ 2 ≤ S n ∧ T n ≤ (n : ℤ) ^ 2 ∧
    2 * (n : ℤ) ^ 2 ≤ S n + T n ∧
    (S n + T n = 2 * (n : ℤ) ^ 2 → n = 1 ∨ n.Prime) ∧
    (S n + T n = 2 * (n : ℤ) ^ 2 + 2 → IsProductOfTwoDistinctPrimes n)

theorem P_one : P 1 := by
  intro _
  have hS : S 1 = 1 := by simp [S]
  have hT : T 1 = 1 := by simp [T]
  rw [hS, hT]
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, fun _ => Or.inl rfl, ?_⟩
  intro h; norm_num at h

theorem P_pp (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : P (p ^ k) := by
  intro _
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hS := S_pp (k := m + 1) hp
  have hT := T_pp (k := m + 1) hp hk
  rw [Finset.sum_range_succ] at hS
  simp only [Nat.add_sub_cancel] at hT
  set x : ℤ := (p : ℤ) with hx
  have hx2 : 2 ≤ x := by rw [hx]; exact_mod_cast hp.two_le
  have hn : ((p ^ (m + 1) : ℕ) : ℤ) = x ^ (m + 1) := by push_cast; rfl
  rw [hn, hS, hT]
  set R : ℤ := ∑ j ∈ Finset.range (m + 1), x ^ (j * 2) with hR
  have hR1 : 1 ≤ R := by
    rw [hR, Finset.sum_range_succ']
    simp only [zero_mul, pow_zero]
    have : 0 ≤ ∑ j ∈ Finset.range m, x ^ ((j + 1) * 2) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  have hxm : 0 ≤ x ^ m := by positivity
  have e1 : x ^ ((m + 1) * 2) = (x ^ (m + 1)) ^ 2 := by ring
  have e2 : x ^ m * (x ^ (m + 1 + 1) - 1) = (x ^ (m + 1)) ^ 2 - x ^ m := by ring
  rw [e1, e2]
  -- the excess `R - x^m` is `0` for `m = 0` and at least `3` for `m ≥ 1`
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hR0 : R = 1 := by rw [hR]; simp
    rw [hR0]
    refine ⟨fun _ => by simp, by simp, by simp, le_of_eq (by ring),
      fun _ => Or.inr (by simpa using hp), ?_⟩
    intro h; exfalso; ring_nf at h; linarith
  · have hRm : 1 + x ^ (m * 2) ≤ R := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hR, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [zero_mul, pow_zero]
      have : 0 ≤ ∑ j ∈ Finset.range m', x ^ ((j + 1) * 2) :=
        Finset.sum_nonneg (fun j _ => by positivity)
      linarith
    have hy : 2 ≤ x ^ m := by
      calc (2 : ℤ) ≤ x := hx2
        _ = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ m := pow_le_pow_right₀ (by linarith) hm
    have e3 : x ^ (m * 2) = (x ^ m) ^ 2 := by ring
    rw [e3] at hRm
    have h3 : 3 ≤ R - x ^ m := by nlinarith
    refine ⟨fun _ => by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · intro h; exfalso; linarith
    · intro h; exfalso; linarith

theorem P_mul (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b) (hPa : P a) (hPb : P b) :
    P (a * b) := by
  intro _
  obtain ⟨sa1, sa, ta, da, za, -⟩ := hPa (by omega)
  obtain ⟨sb1, sb, tb, db, zb, -⟩ := hPb (by omega)
  have sa1 := sa1 ha
  have sb1 := sb1 hb
  rw [S_mul hab, T_mul hab]
  have hTa := T_nonneg a
  have hTb := T_nonneg b
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  push_cast
  set A : ℤ := (a : ℤ) with hA
  set B : ℤ := (b : ℤ) with hB
  have key : S a * S b + T a * T b - 2 * (A * B) ^ 2 =
      A ^ 2 * (S b + T b - 2 * B ^ 2) + B ^ 2 * (S a + T a - 2 * A ^ 2) +
        (S a - A ^ 2) * (S b - B ^ 2) + (A ^ 2 - T a) * (B ^ 2 - T b) := by ring
  have p1 : 0 ≤ A ^ 2 * (S b + T b - 2 * B ^ 2) := mul_nonneg (by positivity) (by linarith)
  have p2 : 0 ≤ B ^ 2 * (S a + T a - 2 * A ^ 2) := mul_nonneg (by positivity) (by linarith)
  have p3 : 1 ≤ (S a - A ^ 2) * (S b - B ^ 2) := by nlinarith
  have p4 : 0 ≤ (A ^ 2 - T a) * (B ^ 2 - T b) := mul_nonneg (by linarith) (by linarith)
  refine ⟨fun _ => by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_⟩
  · intro h; exfalso; linarith
  · intro h
    have hsum : A ^ 2 * (S b + T b - 2 * B ^ 2) + B ^ 2 * (S a + T a - 2 * A ^ 2) ≤ 1 := by
      linarith
    have hDb : S b + T b - 2 * B ^ 2 = 0 := by
      by_contra hne
      have : 1 ≤ S b + T b - 2 * B ^ 2 := by omega
      nlinarith
    have hDa : S a + T a - 2 * A ^ 2 = 0 := by
      by_contra hne
      have : 1 ≤ S a + T a - 2 * A ^ 2 := by omega
      nlinarith
    have pa : a.Prime := (za (by linarith)).resolve_left (by omega)
    have pb : b.Prime := (zb (by linarith)).resolve_left (by omega)
    refine ⟨a, b, pa, pb, ?_, rfl⟩
    rintro rfl
    have : a = 1 := by simpa [Nat.Coprime, Nat.gcd_self] using hab
    omega

theorem P_all (n : ℕ) : P n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact P_pp p k hp hk
  | zero => intro h; omega
  | one => exact P_one
  | coprime a b ha hb hab hPa hPb => exact P_mul a b ha hb hab hPa hPb

end OMA.P_a072779

open OMA.P_a072779 in
theorem OMA.solution : OMA.R_oeis_a072779_R1.H2 := by
  intro n hn
  constructor
  · intro h
    have h' : S n + T n = 2 * (n : ℤ) ^ 2 + 2 := by
      rw [← a_eq]; exact_mod_cast (by omega : a n = 2 * n ^ 2 + 2)
    exact (P_all n hn).2.2.2.2.2 h'
  · rintro ⟨p, q, hp, hq, hne, rfl⟩
    have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
    have hSp : S p = 1 + (p : ℤ) ^ 2 := by
      have := S_pp (k := 1) hp; rw [pow_one] at this; rw [this]; simp [Finset.sum_range_succ]
    have hSq : S q = 1 + (q : ℤ) ^ 2 := by
      have := S_pp (k := 1) hq; rw [pow_one] at this; rw [this]; simp [Finset.sum_range_succ]
    have hTp : T p = (p : ℤ) ^ 2 - 1 := by
      have := T_pp (k := 1) hp one_pos; rw [pow_one] at this; rw [this]; ring
    have hTq : T q = (q : ℤ) ^ 2 - 1 := by
      have := T_pp (k := 1) hq one_pos; rw [pow_one] at this; rw [this]; ring
    have : (a (p * q) : ℤ) = 2 + 2 * ((p * q : ℕ) : ℤ) ^ 2 := by
      rw [a_eq, S_mul hcop, T_mul hcop, hSp, hSq, hTp, hTq]; push_cast; ring
    exact_mod_cast this
