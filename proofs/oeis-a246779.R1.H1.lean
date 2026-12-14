import OMAReductions.R_oeis_a246779_R1
import Mathlib

-- Step oeis-a246779.R1.H1: hypothesis H1 of reduction oeis-a246779.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a246779


namespace OMA.AuxStep
open OMA.S_oeis_a246779

lemma prime_ge (n : ℕ) (hn : 1 ≤ n) : n + 1 ≤ prime n := by
  unfold prime
  have := Nat.add_two_le_nth_prime (n-1)
  omega

lemma pi_prime (n : ℕ) (hn : 1 ≤ n) : Nat.primeCounting (prime n) = n := by
  unfold prime
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
    Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime _)]
  omega

lemma upper (n : ℕ) (hn : 1 ≤ n) (hbig : 36 ≤ prime n) :
    (prime n : ℝ) ≤ 64 * (n:ℝ)^2 := by
  have h := Chebyshev.pi_ge (prime n)
  rw [pi_prime n hn] at h
  have hp36 : (36:ℝ) ≤ (prime n : ℝ) := by exact_mod_cast hbig
  set p : ℝ := (prime n : ℝ) with hp
  set s := Real.sqrt p
  have hs : s * s = p := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs6 : 6 ≤ s := by nlinarith
  have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hlogp : Real.log p = 2 * Real.log s := by
    rw [← hs, Real.log_mul hs0.ne' hs0.ne']; ring
  have hlogp1 : Real.log (p+1) ≤ Real.log 2 + Real.log p := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogpos : 0 < Real.log p := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlogpos] at h
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hn0 : (0:ℝ) ≤ n := by positivity
  have key : s ≤ 8 * n := by
    by_contra hc
    push Not at hc
    have A : (n:ℝ) * Real.log p ≤ n * (2 * (s - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    have B : (8 * n) * s < s * s := mul_lt_mul_of_pos_right hc hs0
    nlinarith
  have := mul_le_mul key key hs0.le (by positivity)
  nlinarith

lemma growth (n v : ℕ) (hn : 1 ≤ n) (hb : b n ≤ v)
    (hlog : (v:ℝ) + 7 ≤ Real.log (prime n)) :
    (prime n : ℝ) * (n + 6) < (prime (n+1) : ℝ) * n := by
  have hP : (n:ℝ) + 1 ≤ prime n := by exact_mod_cast prime_ge n hn
  unfold b at hb
  have h2 : ⌊((prime n : ℝ) ^ ((1:ℝ) + 1/(n:ℝ)))⌋ ≤ (v:ℤ) + (prime (n+1) : ℤ) := by omega
  have h3 : ((⌊((prime n : ℝ) ^ ((1:ℝ) + 1/(n:ℝ)))⌋ : ℤ) : ℝ) ≤ (v:ℝ) + (prime (n+1) : ℝ) := by
    exact_mod_cast h2
  have h1 := Int.lt_floor_add_one ((prime n : ℝ) ^ ((1:ℝ) + 1/(n:ℝ)))
  set P : ℝ := (prime n : ℝ)
  set Q : ℝ := (prime (n+1) : ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hP0 : 0 < P := by linarith
  have hexp : P ^ ((1:ℝ) + 1/(n:ℝ)) = P * Real.exp (Real.log P / n) := by
    rw [Real.rpow_add hP0, Real.rpow_one, Real.rpow_def_of_pos hP0, mul_one_div]
  have he := Real.add_one_le_exp (Real.log P / n)
  have hmul : P * (Real.log P / n + 1) ≤ P * Real.exp (Real.log P / n) :=
    mul_le_mul_of_nonneg_left he hP0.le
  have hn0 : (0:ℝ) < n := by linarith
  have e : P * (Real.log P / n + 1) * n = P * Real.log P + P * n := by
    field_simp
  have lt1 : P * (Real.log P / n + 1) < (v:ℝ) + Q + 1 := by linarith
  have lt2 := mul_lt_mul_of_pos_right lt1 hn0
  have A : P * ((v:ℝ) + 7) ≤ P * Real.log P := mul_le_mul_of_nonneg_left hlog hP0.le
  have B : 0 ≤ ((v:ℝ) + 1) * (P - n) := mul_nonneg (by positivity) (by linarith)
  nlinarith

lemma cubic (M : ℕ) (hM : 2 ≤ M)
    (hstep : ∀ n, M ≤ n → (prime n : ℝ) * (n+6) < (prime (n+1) : ℝ) * n) :
    ∀ k : ℕ, (prime M : ℝ) * ((M+k:ℕ):ℝ)^3 ≤ (prime (M+k) : ℝ) * (M:ℝ)^3 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep (M+k) (by omega)
    rw [show M + (k+1) = M+k+1 by omega]
    push_cast at ih h ⊢
    have hPM : (0:ℝ) ≤ prime M := by positivity
    have hm : (2:ℝ) ≤ (M:ℝ) + k := by
      have : (2:ℝ) ≤ M := by exact_mod_cast hM
      have : (0:ℝ) ≤ k := by positivity
      linarith
    have hM3 : (0:ℝ) < (M:ℝ)^3 := by
      have : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      positivity
    have A := mul_lt_mul_of_pos_right h hM3
    have B := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ (M:ℝ) + k + 6 by linarith)
    have C : (prime M : ℝ) * (((M:ℝ) + k + 1)^3 * ((M:ℝ) + k))
        ≤ (prime M : ℝ) * (((M:ℝ) + k)^3 * ((M:ℝ) + k + 6)) :=
      mul_le_mul_of_nonneg_left (by
        have h2 : (0:ℝ) ≤ (M:ℝ) + k - 2 := by linarith
        have h0 : (0:ℝ) ≤ (M:ℝ) + k := by linarith
        nlinarith [mul_nonneg (mul_nonneg h0 h0) h2, mul_nonneg h0 h0]) hPM
    have D : (prime M : ℝ) * ((M:ℝ) + k + 1)^3 * ((M:ℝ) + k)
        ≤ (prime (M+k+1) : ℝ) * (M:ℝ)^3 * ((M:ℝ) + k) := by
      nlinarith
    exact le_of_mul_le_mul_right D (by linarith)

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a246779_R1.H1 := by
  unfold OMA.R_oeis_a246779_R1.H1
  intro v N
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ n, N ≤ n → OMA.S_oeis_a246779.b n ≤ (v:ℤ) := hcon
  let M := N + 1 + ⌈Real.exp ((v:ℝ) + 7)⌉₊ + 36
  have hM : 2 ≤ M := by omega
  have hstep : ∀ n, M ≤ n → (OMA.S_oeis_a246779.prime n : ℝ) * (n+6)
      < (OMA.S_oeis_a246779.prime (n+1) : ℝ) * n := by
    intro n hn
    apply OMA.AuxStep.growth n v (by omega) (hcon' n (by omega))
    have hp := OMA.AuxStep.prime_ge n (by omega)
    have hc := Nat.le_ceil (Real.exp ((v:ℝ) + 7))
    have h1 : (⌈Real.exp ((v:ℝ) + 7)⌉₊ : ℝ) ≤ (OMA.S_oeis_a246779.prime n : ℝ) := by
      exact_mod_cast (show ⌈Real.exp ((v:ℝ) + 7)⌉₊ ≤ OMA.S_oeis_a246779.prime n by omega)
    have := Real.log_le_log (Real.exp_pos _) (hc.trans h1)
    rwa [Real.log_exp] at this
  have hc := OMA.AuxStep.cubic M hM hstep (64 * M^3 + 1)
  have hpn := OMA.AuxStep.prime_ge (M + (64 * M^3 + 1)) (by omega)
  have up := OMA.AuxStep.upper (M + (64 * M^3 + 1)) (by omega) (by omega)
  have hPM : (1:ℝ) ≤ (OMA.S_oeis_a246779.prime M : ℝ) := by
    have := OMA.AuxStep.prime_ge M (by omega)
    exact_mod_cast (show 1 ≤ OMA.S_oeis_a246779.prime M by omega)
  set n : ℝ := ((M + (64 * M^3 + 1) : ℕ) : ℝ) with hn
  set Pn : ℝ := (OMA.S_oeis_a246779.prime (M + (64 * M^3 + 1)) : ℝ)
  have hn1 : n = (M:ℝ) + 64 * (M:ℝ)^3 + 1 := by rw [hn]; push_cast; ring
  have hM0 : (0:ℝ) ≤ M := by positivity
  have hnpos : 0 < n := by rw [hn1]; positivity
  have A : (OMA.S_oeis_a246779.prime M : ℝ) * n^3 ≤ 64 * n^2 * (M:ℝ)^3 :=
    le_trans hc (mul_le_mul_of_nonneg_right up (by positivity))
  have B : n^3 ≤ (OMA.S_oeis_a246779.prime M : ℝ) * n^3 := by
    have : 0 ≤ n^3 := by positivity
    nlinarith
  have C : n * n^2 ≤ (64 * (M:ℝ)^3) * n^2 := by nlinarith
  have D := le_of_mul_le_mul_right C (by positivity)
  rw [hn1] at D
  linarith
