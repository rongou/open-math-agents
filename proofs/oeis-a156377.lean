import OMAStatements.S_oeis_a156377
import Mathlib

namespace OMA.P_oeis_a156377

open OMA.S_oeis_a156377 Finset

/-! ### Part 1: Formal power series inverse lemmas -/

private lemma q0 (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma q3 (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [q0]; simp

private lemma q2 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [q0, Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; rw [PowerSeries.coeff_X, if_neg hb, zero_mul]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

private lemma q6 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (invOneSub f) = invOneSubAux f n := by
  unfold invOneSub; simp

private lemma r7 (f : PowerSeries ℚ) :
    (1 - PowerSeries.X * f) * invOneSub f = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [mul_assoc, q3, PowerSeries.coeff_one, if_pos rfl, q6]
    simp [invOneSubAux]
  | succ m =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), q6, invOneSubAux,
      mul_assoc, q2, q0]
    have hsum : ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * PowerSeries.coeff (m - i) (invOneSub f) =
        ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * invOneSubAux f (m - i) :=
      Finset.sum_congr rfl (fun i _ => by rw [q6])
    rw [hsum, sub_self]

private lemma r0 (f : PowerSeries ℚ) (hc0 : PowerSeries.coeff 0 f = 1) :
    f * invUnit1 f = 1 := by
  have h1 : 1 - PowerSeries.X * PowerSeries.mk (fun n => -PowerSeries.coeff (n + 1) f) = f := by
    apply PowerSeries.ext; intro n
    rw [map_sub]
    cases n with
    | zero => rw [PowerSeries.coeff_one, if_pos rfl, q3, sub_zero, hc0]
    | succ m =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), q2,
        PowerSeries.coeff_mk, zero_sub, neg_neg]
  unfold invUnit1
  conv_lhs => arg 1; rw [← h1]
  exact r7 _

private lemma r2 (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (invUnit1 f) = 1 := by
  unfold invUnit1; rw [q6]; simp [invOneSubAux]



private lemma s3 (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ i < m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ n ≤ m, PowerSeries.coeff n (invOneSub f) = PowerSeries.coeff n (invOneSub g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnm
    rw [q6, q6]
    cases n with
    | zero => simp [invOneSubAux]
    | succ k =>
      simp only [invOneSubAux]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < k + 1 := Finset.mem_range.mp hi
      rw [h i (by omega)]
      congr 1
      rw [← q6, ← q6]
      exact ih (k - i) (by omega) (by omega)

private lemma s0 (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ n ≤ m, PowerSeries.coeff n f = PowerSeries.coeff n g) :
    ∀ n ≤ m, PowerSeries.coeff n (invUnit1 f) = PowerSeries.coeff n (invUnit1 g) := by
  unfold invUnit1
  refine s3 _ _ m (fun i hi => ?_)
  simp only [PowerSeries.coeff_mk]
  rw [h (i + 1) (by omega)]

private lemma s4 (f₁ f₂ g₁ g₂ : PowerSeries ℚ) (m : ℕ)
    (hf : ∀ n ≤ m, PowerSeries.coeff n f₁ = PowerSeries.coeff n f₂)
    (hg : ∀ n ≤ m, PowerSeries.coeff n g₁ = PowerSeries.coeff n g₂) :
    ∀ n ≤ m, PowerSeries.coeff n (f₁ * g₁) = PowerSeries.coeff n (f₂ * g₂) := by
  intro n hn
  rw [q0, q0]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hilt : i < n + 1 := Finset.mem_range.mp hi
  rw [hf i (by omega), hg (n - i) (by omega)]

private lemma t6 (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ n ≤ m, PowerSeries.coeff n f = PowerSeries.coeff n g) :
    ∀ n ≤ m + 2, PowerSeries.coeff n (PowerSeries.X ^ 2 * f) =
      PowerSeries.coeff n (PowerSeries.X ^ 2 * g) := by
  intro n hn
  have hsq : PowerSeries.X ^ 2 = (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X := sq _
  rw [hsq, mul_assoc, mul_assoc]
  cases n with
  | zero => rw [q3, q3]
  | succ n1 =>
    rw [q2, q2]
    cases n1 with
    | zero => rw [q3, q3]
    | succ n2 =>
      rw [q2, q2]
      exact h n2 (by omega)

private lemma t7 (k : ℕ) (t₁ t₂ : PowerSeries ℚ) (m : ℕ)
    (ht : ∀ n ≤ m, PowerSeries.coeff n t₁ = PowerSeries.coeff n t₂) :
    ∀ n ≤ m + 2, PowerSeries.coeff n (gladStep k t₁) = PowerSeries.coeff n (gladStep k t₂) := by
  intro n hn
  unfold gladStep
  dsimp only
  rw [map_sub, map_sub]
  congr 1
  have hinv_t : ∀ i ≤ m, PowerSeries.coeff i (invUnit1 t₁) = PowerSeries.coeff i (invUnit1 t₂) :=
    s0 t₁ t₂ m ht
  have hden : ∀ i ≤ m, PowerSeries.coeff i
        (PowerSeries.C ((64 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 +
          (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 t₁) =
      PowerSeries.coeff i
        (PowerSeries.C ((64 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 +
          (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 t₂) := by
    intro i hi
    rw [map_add, map_add]
    congr 1
    exact s4 _ _ _ _ m (fun _ _ => rfl) hinv_t i hi
  have hinv_den := s0 _ _ m hden
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1
  exact t6 _ _ m hinv_den n hn

private lemma t8 (k d : ℕ) (t₁ t₂ : PowerSeries ℚ)
    (hc0 : PowerSeries.coeff 0 t₁ = PowerSeries.coeff 0 t₂) :
    ∀ n ≤ 2 * d, PowerSeries.coeff n (gladFold k d t₁) = PowerSeries.coeff n (gladFold k d t₂) := by
  induction d generalizing k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simpa [gladFold] using hc0
  | succ d ih =>
    intro n hn
    simp only [gladFold]
    exact t7 k _ _ (2 * d) (ih (k + 1)) n (by omega)

/-! ### Part 2: Exact numerator formula `(oeis_a156377Val n : ℚ) = 16^n * eulerVal (1/16) n` -/

/-- Integer scaled Euler value `a(n) = 16^n * E_n(1/16)`. -/
private def q1 : ℕ → ℤ
  | 0 => 1
  | n + 1 => 1 - ∑ k : Fin (n + 1),
      ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * ((2 : ℤ) ^ (n - k.val) * (8 : ℤ) ^ (n + 1 - k.val)) * q1 k.val

private lemma t9 (n : ℕ) :
    (q1 n : ℚ) = (16 : ℚ) ^ n * eulerVal (1 / 16 : ℚ) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [q1, eulerVal]
    | succ n =>
      simp only [q1, eulerVal, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul,
        Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      rw [mul_sub, ← mul_pow]
      have h1 : ((16 : ℚ) * (1 / 16 : ℚ)) ^ (n + 1) = 1 := by norm_num
      rw [h1]
      congr 1
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hklt : k.val < n + 1 := k.isLt
      rw [ih k.val hklt]
      have hpow : (16 : ℚ) ^ (n + 1) * (1 / 2 : ℚ) =
          (2 : ℚ) ^ (n - k.val) * (8 : ℚ) ^ (n + 1 - k.val) * (16 : ℚ) ^ k.val := by
        have hsplit : (16 : ℚ) ^ (n + 1) = (16 : ℚ) ^ (n + 1 - k.val) * (16 : ℚ) ^ k.val := by
          rw [← pow_add, show n + 1 - k.val + k.val = n + 1 by omega]
        have h2m : (16 : ℚ) = 2 * 8 := by norm_num
        have h2s : (2 : ℚ) ^ (n + 1 - k.val) = (2 : ℚ) ^ (n - k.val) * 2 := by
          rw [← pow_succ, show n - k.val + 1 = n + 1 - k.val by omega]
        rw [hsplit, h2m, mul_pow, h2s]
        ring
      linear_combination (Nat.choose (n + 1) k.val : ℚ) * eulerVal (1 / 16 : ℚ) k.val * hpow.symm

private lemma t2 (n : ℕ) : q1 n % (8 : ℤ) = 1 := by
  cases n with
  | zero => simp [q1]
  | succ n =>
    simp only [q1]
    have hdvd : (8 : ℤ) ∣ ∑ k : Fin (n + 1),
        ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * ((2 : ℤ) ^ (n - k.val) * (8 : ℤ) ^ (n + 1 - k.val)) * q1 k.val := by
      refine Finset.dvd_sum (fun k _ => ?_)
      have hklt : k.val < n + 1 := k.isLt
      have hm1 : (8 : ℤ) ∣ (8 : ℤ) ^ (n + 1 - k.val) := dvd_pow_self (8 : ℤ) (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm1 _) _) _
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    omega

private lemma s5 (n : ℕ) :
    Nat.Coprime (q1 n).natAbs (16 ^ n) := by
  refine Nat.Coprime.pow_right n ?_
  have hm_cop : Nat.Coprime (q1 n).natAbs 8 := by
    have hmod := t2 n
    have hgcd_z : (Nat.gcd (q1 n).natAbs 8 : ℤ) ∣ 1 := by
      have hd1 : (Nat.gcd (q1 n).natAbs 8 : ℤ) ∣ q1 n := by
        have := Int.natCast_dvd.mpr (Nat.gcd_dvd_left (q1 n).natAbs 8)
        exact this
      have hd2 : (Nat.gcd (q1 n).natAbs 8 : ℤ) ∣ (8 : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hsub : q1 n - (8 : ℤ) * (q1 n / (8 : ℤ)) = 1 := by omega
      rw [← hsub]
      exact dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
    have hgcd_n : Nat.gcd (q1 n).natAbs 8 ∣ 1 := Int.natCast_dvd_natCast.mp hgcd_z
    exact Nat.eq_one_of_dvd_one hgcd_n
  have h2_cop : Nat.Coprime (q1 n).natAbs 2 :=
    hm_cop.coprime_dvd_right (by decide : 2 ∣ 8)
  have hmul : Nat.Coprime (q1 n).natAbs (2 * 8) := h2_cop.mul_right hm_cop
  simpa using hmul

private lemma s7 (n : ℕ) : oeis_a156377Val n = q1 n := by
  unfold oeis_a156377Val
  have hq : eulerVal (1 / 16 : ℚ) n = (q1 n : ℚ) / ((16 ^ n : ℕ) : ℚ) := by
    have hc := t9 n
    have hne : (16 : ℚ) ^ n ≠ 0 := by positivity
    rw [eq_div_iff (by exact_mod_cast hne)]
    push_cast; linarith
  rw [hq]
  have hpos : 0 < (16 : ℕ) ^ n := by positivity
  have hcop := s5 n
  let r : ℚ := { num := q1 n, den := 16 ^ n, den_nz := hpos.ne', reduced := hcop }
  have hrat : ((q1 n : ℚ) / ((16 ^ n : ℕ) : ℚ)) = r := Rat.num_div_den r
  rw [hrat]

/-! ### Part 3: Formal exponential/hyperbolic series and Laplace transform ODE -/

private noncomputable def expPS (r : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => r ^ n / (n.factorial : ℚ))

private lemma q8 (r : ℚ) (n : ℕ) :
    PowerSeries.coeff n (expPS r) = r ^ n / (n.factorial : ℚ) := by
  unfold expPS; simp

private lemma u9 : expPS 0 = 1 := by
  ext n
  cases n with
  | zero => simp [q8]
  | succ m => simp [q8]

private lemma s8 (r s : ℚ) : expPS r * expPS s = expPS (r + s) := by
  ext n
  rw [q0, q8]
  simp_rw [q8]
  have hbin : (r + s) ^ n = ∑ i ∈ Finset.range (n + 1), r ^ i * s ^ (n - i) * (Nat.choose n i : ℚ) :=
    add_pow r s n
  rw [hbin, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (Nat.choose n i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hile
  have hne1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have hne2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  have hne3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  rw [← hch]; ring

/-- Formal derivative on `PowerSeries ℚ`. -/
private noncomputable def q5 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f)

private lemma u6 (f g : PowerSeries ℚ) :
    q5 (f + g) = q5 f + q5 g := by
  ext n; simp [q5]; ring

private lemma u7 (f g : PowerSeries ℚ) :
    q5 (f - g) = q5 f - q5 g := by
  ext n; simp [q5]; ring

private lemma s2 (a : ℚ) (f : PowerSeries ℚ) :
    q5 (PowerSeries.C a * f) = PowerSeries.C a * q5 f := by
  ext n; simp [q5]; ring

private lemma r5 (f g : PowerSeries ℚ) :
    q5 (f * g) = q5 f * g + f * q5 g := by
  ext n
  simp only [q5, PowerSeries.coeff_mk, map_add]
  rw [q0, q0, q0]
  simp only [PowerSeries.coeff_mk]
  have hsum : ((n + 1 : ℕ) : ℚ) *
        ∑ i ∈ Finset.range (n + 2), PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g =
      (∑ i ∈ Finset.range (n + 2),
        ((i : ℚ) * PowerSeries.coeff i f) * PowerSeries.coeff (n + 1 - i) g) +
      (∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * (((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - i) g)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : i + (n + 1 - i) = n + 1)
    linear_combination -(PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) * hadd
  rw [hsum]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hidx : n + 1 - (i + 1) = n - i := by omega
    rw [hidx]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hidx : n + 1 - i = (n - i) + 1 := by omega
    rw [hidx]

private lemma t0 (f : PowerSeries ℚ) (k : ℕ) :
    q5 (f ^ k) = PowerSeries.C (k : ℚ) * f ^ (k - 1) * q5 f := by
  induction k with
  | zero =>
    ext n; simp [q5, PowerSeries.coeff_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [pow_succ, r5, ih]
      simp only [Nat.add_sub_cancel]
      have hpow : f ^ k' * f = f ^ (k' + 1) := (pow_succ f k').symm
      have hcast : PowerSeries.C ((k' + 2 : ℕ) : ℚ) =
          PowerSeries.C ((k' + 1 : ℕ) : ℚ) + 1 := by
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]; ring
      rw [hcast]
      linear_combination PowerSeries.C ((k' + 1 : ℕ) : ℚ) * q5 f * hpow

private lemma r3 (r : ℚ) : q5 (expPS r) = PowerSeries.C r * expPS r := by
  ext n
  simp only [q5, q8, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    pow_succ, Nat.factorial_succ]
  have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private noncomputable def coshM : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (expPS 8 + expPS (-8))

private noncomputable def sinhM : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (expPS 8 - expPS (-8))

private noncomputable def sechM : PowerSeries ℚ :=
  invUnit1 coshM

private lemma s9 : PowerSeries.coeff 0 coshM = 1 := by
  simp only [coshM, PowerSeries.coeff_C_mul, map_add, q8]; norm_num

private lemma r8 : PowerSeries.coeff 0 sinhM = 0 := by
  simp only [sinhM, PowerSeries.coeff_C_mul, map_sub, q8]; norm_num

private lemma t3 : PowerSeries.coeff 1 sinhM = 8 := by
  simp [sinhM, q8]; norm_num

private lemma r4 : coshM * sechM = 1 :=
  r0 coshM s9



private lemma u1 : q5 coshM = PowerSeries.C (8 : ℚ) * sinhM := by
  unfold coshM sinhM
  rw [s2, u6, r3, r3]
  rw [map_neg]
  ring

private lemma u2 : q5 sinhM = PowerSeries.C (8 : ℚ) * coshM := by
  unfold coshM sinhM
  rw [s2, u7, r3, r3]
  rw [map_neg]
  ring

private lemma u3 : q5 sechM = -PowerSeries.C (8 : ℚ) * sinhM * sechM ^ 2 := by
  have h0 : q5 (coshM * sechM) = 0 := by
    rw [r4]
    ext n; simp [q5, PowerSeries.coeff_one]
  rw [r5, u1] at h0
  calc
    q5 sechM = 1 * q5 sechM := (one_mul _).symm
    _ = (coshM * sechM) * q5 sechM := by rw [r4]
    _ = sechM * (coshM * q5 sechM) := by ring
    _ = sechM * (-(PowerSeries.C (8 : ℚ) * sinhM * sechM)) := by
        have : coshM * q5 sechM = -(PowerSeries.C (8 : ℚ) * sinhM * sechM) := by
          linear_combination h0
        rw [this]
    _ = -PowerSeries.C (8 : ℚ) * sinhM * sechM ^ 2 := by ring

/-- Auxiliary E.G.F. `uPS k = exp(-7 * t) * sinh(8 * t)^k * sech(8 * t)^(k + 1)`. -/
private noncomputable def uPS (k : ℕ) : PowerSeries ℚ :=
  expPS (-7) * sinhM ^ k * sechM ^ (k + 1)

private lemma r9 (n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (uPS 0) = (q1 n : ℚ) := by
  have hrel : (expPS (16 : ℚ) + 1) * uPS 0 = PowerSeries.C 2 * expPS 1 := by
    unfold uPS
    simp only [pow_zero, mul_one, zero_add, pow_one]
    have hexp : expPS (16 : ℚ) + 1 = PowerSeries.C 2 * expPS (8 : ℚ) * coshM := by
      unfold coshM
      have h1 : expPS (8 : ℚ) * expPS (8 : ℚ) = expPS (16 : ℚ) := by
        rw [s8]; norm_num
      have h2 : expPS (8 : ℚ) * expPS (-8 : ℚ) = 1 := by
        rw [s8]; simp [u9]
      have hc : PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
        rw [← map_mul]; norm_num
      calc
        expPS (16 : ℚ) + 1 = expPS 8 * expPS 8 + expPS 8 * expPS (-8) := by rw [h1, h2]
        _ = 1 * (expPS 8 * (expPS 8 + expPS (-8))) := by ring
        _ = (PowerSeries.C 2 * PowerSeries.C (1 / 2 : ℚ)) * (expPS 8 * (expPS 8 + expPS (-8))) := by rw [hc]
        _ = PowerSeries.C 2 * expPS 8 * (PowerSeries.C (1 / 2 : ℚ) * (expPS 8 + expPS (-8))) := by ring
    have hprod : expPS (8 : ℚ) * expPS (-7 : ℚ) = expPS 1 := by
      rw [s8]; norm_num
    calc
      (expPS 16 + 1) * (expPS (-7) * sechM)
        = PowerSeries.C 2 * (expPS 8 * expPS (-7)) * (coshM * sechM) := by rw [hexp]; ring
      _ = PowerSeries.C 2 * expPS 1 * 1 := by rw [hprod, r4]
      _ = PowerSeries.C 2 * expPS 1 := mul_one _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcoeff := congr_arg (PowerSeries.coeff n) hrel
    rw [add_mul, one_mul, mul_comm (expPS 16) (uPS 0), map_add, q0, PowerSeries.coeff_C_mul, q8] at hcoeff
    simp_rw [q8] at hcoeff
    cases n with
    | zero =>
      rw [Finset.sum_range_one] at hcoeff
      simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one] at hcoeff
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, q1, Int.cast_one]
      linarith
    | succ n =>
      rw [Finset.sum_range_succ] at hcoeff
      simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_pow] at hcoeff
      have hmul := congr_arg (fun x : ℚ => (((n + 1).factorial : ℚ) / 2) * x) hcoeff
      have hrhs : (((n + 1).factorial : ℚ) / 2) * (2 * (1 / ((n + 1).factorial : ℚ))) = 1 := by
        have hne : (((n + 1).factorial : ℚ)) ≠ 0 := by positivity
        field_simp
      rw [hrhs] at hmul
      have hsum_eq : (((n + 1).factorial : ℚ) / 2) *
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (uPS 0) * ((16 : ℚ) ^ (n + 1 - k) / ((n + 1 - k).factorial : ℚ)) =
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (8 : ℚ) ^ (n + 1 - k)) *
              (q1 k : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        have hih := ih k hklt
        have hch : (Nat.choose (n + 1) k : ℚ) * (k.factorial : ℚ) * ((n + 1 - k).factorial : ℚ) =
            ((n + 1).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
        have hpow : (16 : ℚ) ^ (n + 1 - k) = 2 * ((2 : ℚ) ^ (n - k) * (8 : ℚ) ^ (n + 1 - k)) := by
          have h2m : (16 : ℚ) = 2 * 8 := by norm_num
          have h2s : (2 : ℚ) ^ (n + 1 - k) = 2 * (2 : ℚ) ^ (n - k) := by
            rw [← pow_succ', show n - k + 1 = n + 1 - k by omega]
          rw [h2m, mul_pow, h2s]; ring
        have hne1 : (k.factorial : ℚ) ≠ 0 := by positivity
        have hne2 : ((n + 1 - k).factorial : ℚ) ≠ 0 := by positivity
        rw [← hih, hpow]
        field_simp [hne1, hne2]
        rw [← hch]; ring
      have hlhs : (((n + 1).factorial : ℚ) / 2) *
            ((∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (uPS 0) * ((16 : ℚ) ^ (n + 1 - k) / ((n + 1 - k).factorial : ℚ))) +
              PowerSeries.coeff (n + 1) (uPS 0) + PowerSeries.coeff (n + 1) (uPS 0)) =
          (∑ k ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (8 : ℚ) ^ (n + 1 - k)) *
              (q1 k : ℚ)) +
            ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (uPS 0) := by
        rw [← hsum_eq]; ring
      rw [hlhs] at hmul
      simp only [q1, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul,
        Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      have hfin : ∑ k : Fin (n + 1),
            ((Nat.choose (n + 1) k.val : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k.val) * (8 : ℚ) ^ (n + 1 - k.val)) *
              (q1 k.val : ℚ) =
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (8 : ℚ) ^ (n + 1 - k)) *
              (q1 k : ℚ) :=
        Fin.sum_univ_eq_sum_range (fun k =>
          ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (8 : ℚ) ^ (n + 1 - k)) *
            (q1 k : ℚ)) (n + 1)
      rw [hfin]
      linarith

private lemma t1 (k : ℕ) :
    q5 (uPS k) =
      (if k = 0 then 0 else PowerSeries.C (((k * 8 : ℕ) : ℚ)) * uPS (k - 1)) -
        PowerSeries.C (7 : ℚ) * uPS k -
        PowerSeries.C ((((k + 1) * 8 : ℕ) : ℚ)) * uPS (k + 1) := by
  unfold uPS
  rw [r5, r5, r3, t0, t0, u2, u3]
  simp only [Nat.add_sub_cancel]
  have hcs : coshM * sechM = 1 := r4
  cases k with
  | zero =>
    simp only [ite_true, pow_zero, Nat.cast_zero, map_zero, zero_mul, mul_one, one_mul,
      pow_one, zero_sub, Nat.zero_add, Nat.cast_one, map_one]
    rw [map_neg]
    ring
  | succ k' =>
    rw [if_neg (by omega : k' + 1 ≠ 0), Nat.add_sub_cancel]
    have hmid : expPS (-7) * (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * sinhM ^ k' *
          (PowerSeries.C (8 : ℚ) * coshM)) * sechM ^ (k' + 2) =
        PowerSeries.C ((((k' + 1) * 8 : ℕ) : ℚ)) * (expPS (-7) * sinhM ^ k' * sechM ^ (k' + 1)) := by
      have hpow : coshM * sechM ^ (k' + 2) = sechM ^ (k' + 1) := by
        rw [pow_succ', ← mul_assoc, hcs, one_mul]
      have hcm : PowerSeries.C ((k' + 1 : ℕ) : ℚ) * PowerSeries.C (8 : ℚ) =
          PowerSeries.C ((((k' + 1) * 8 : ℕ) : ℚ)) := by
        rw [← map_mul]; push_cast; rfl
      calc
        expPS (-7) * (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * sinhM ^ k' *
            (PowerSeries.C (8 : ℚ) * coshM)) * sechM ^ (k' + 2)
          = (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * PowerSeries.C (8 : ℚ)) *
              (expPS (-7) * sinhM ^ k' * (coshM * sechM ^ (k' + 2))) := by ring
        _ = PowerSeries.C ((((k' + 1) * 8 : ℕ) : ℚ)) *
              (expPS (-7) * sinhM ^ k' * sechM ^ (k' + 1)) := by rw [hcm, hpow]
    have hlast : expPS (-7) * sinhM ^ (k' + 1) *
          (PowerSeries.C ((k' + 2 : ℕ) : ℚ) * sechM ^ (k' + 1) *
            (-PowerSeries.C (8 : ℚ) * sinhM * sechM ^ 2)) =
        -PowerSeries.C ((((k' + 2) * 8 : ℕ) : ℚ)) *
          (expPS (-7) * sinhM ^ (k' + 2) * sechM ^ (k' + 3)) := by
      have hcm : PowerSeries.C ((k' + 2 : ℕ) : ℚ) * PowerSeries.C (8 : ℚ) =
          PowerSeries.C ((((k' + 2) * 8 : ℕ) : ℚ)) := by
        rw [← map_mul]; push_cast; rfl
      have hps1 : sinhM ^ (k' + 1) * sinhM = sinhM ^ (k' + 2) := (pow_succ sinhM (k' + 1)).symm
      have hps2 : sechM ^ (k' + 1) * sechM ^ 2 = sechM ^ (k' + 3) := by rw [← pow_add]
      calc
        expPS (-7) * sinhM ^ (k' + 1) *
            (PowerSeries.C ((k' + 2 : ℕ) : ℚ) * sechM ^ (k' + 1) *
              (-PowerSeries.C (8 : ℚ) * sinhM * sechM ^ 2))
          = -(PowerSeries.C ((k' + 2 : ℕ) : ℚ) * PowerSeries.C (8 : ℚ)) *
              (expPS (-7) * (sinhM ^ (k' + 1) * sinhM) * (sechM ^ (k' + 1) * sechM ^ 2)) := by ring
        _ = -PowerSeries.C ((((k' + 2) * 8 : ℕ) : ℚ)) *
              (expPS (-7) * sinhM ^ (k' + 2) * sechM ^ (k' + 3)) := by rw [hcm, hps1, hps2]
    rw [add_mul, hmid, hlast, map_neg]
    ring

private lemma r1 (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n (sinhM ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, q0]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases heq : i = n
    · subst heq; simp [r8]
    · rw [ih i (by omega), zero_mul]

private lemma s1 (k : ℕ) :
    PowerSeries.coeff k (sinhM ^ k) = (8 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, q0, Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range k, PowerSeries.coeff i (sinhM ^ k) * PowerSeries.coeff (k + 1 - i) sinhM = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [r1 k i (Finset.mem_range.mp hi), zero_mul])
    rw [h0, zero_add, Nat.sub_self, r8, mul_zero, add_zero,
      show k + 1 - k = 1 by omega, t3, ih, pow_succ]

private lemma s6 (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n (uPS k) = 0 := by
  unfold uPS
  rw [mul_assoc, q0]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2 : PowerSeries.coeff (n - i) (sinhM ^ k * sechM ^ (k + 1)) = 0 := by
    rw [q0]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjle : j ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [r1 k j (by omega), zero_mul]
  rw [h2, mul_zero]

private lemma u0 (k : ℕ) :
    PowerSeries.coeff k (uPS k) = (8 : ℚ) ^ k := by
  unfold uPS
  have hc0_e : PowerSeries.coeff 0 (expPS (-7)) = 1 := by simp [q8]
  have hc0_s : PowerSeries.coeff 0 (sechM ^ (k + 1)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      sechM, r2, one_pow]
  have hprod : PowerSeries.coeff k (sinhM ^ k * sechM ^ (k + 1)) = (8 : ℚ) ^ k := by
    rw [q0, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range k, PowerSeries.coeff i (sinhM ^ k) * PowerSeries.coeff (k - i) (sechM ^ (k + 1)) = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [r1 k i (Finset.mem_range.mp hi), zero_mul])
    rw [h0, zero_add, Nat.sub_self, s1 k, hc0_s, mul_one]
  rw [mul_assoc, q0, Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range k,
        PowerSeries.coeff (i + 1) (expPS (-7)) *
          PowerSeries.coeff (k - (i + 1)) (sinhM ^ k * sechM ^ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hilt : i < k := Finset.mem_range.mp hi
    have h2 : PowerSeries.coeff (k - (i + 1)) (sinhM ^ k * sechM ^ (k + 1)) = 0 := by
      rw [q0]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjle : j ≤ k - (i + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [r1 k j (by omega), zero_mul]
    rw [h2, mul_zero]
  rw [htail, zero_add, Nat.sub_zero, hc0_e, one_mul, hprod]

/-- Normalized Laplace transform `Uhat k`:
`coeff n (Uhat k) = ((n + k)! / (k! * 8^k)) * coeff (n + k) (uPS k)`. -/
private noncomputable def Uhat (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (((k.factorial : ℚ) * (8 : ℚ) ^ k)⁻¹) *
    (((n + k).factorial : ℚ) * PowerSeries.coeff (n + k) (uPS k)))

private lemma q7 (k : ℕ) : PowerSeries.coeff 0 (Uhat k) = 1 := by
  simp only [Uhat, PowerSeries.coeff_mk, zero_add, u0]
  have hne : (k.factorial : ℚ) * (8 : ℚ) ^ k ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne

private lemma t4 (n : ℕ) :
    PowerSeries.coeff n (Uhat 0) = (q1 n : ℚ) := by
  simp only [Uhat, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
    Nat.cast_one, mul_one, inv_one, one_mul]
  exact r9 n

private lemma u4 :
    (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat 0 +
      PowerSeries.C (64 : ℚ) * PowerSeries.X ^ 2 * Uhat 1 = 1 := by
  ext n
  have hode := t1 0
  rw [if_pos rfl, zero_sub] at hode
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul, q3,
      mul_zero, add_zero, sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, q3, mul_zero, add_zero,
      q7, PowerSeries.coeff_one, if_pos rfl]
  | succ n' =>
    have hc := congr_arg (PowerSeries.coeff n') hode
    simp only [q5, PowerSeries.coeff_mk, map_sub, map_neg, PowerSeries.coeff_C_mul] at hc
    rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n')]
    have hx1 : PowerSeries.coeff (n' + 1) (PowerSeries.C (7 : ℚ) * PowerSeries.X * Uhat 0) =
        (7 : ℚ) * PowerSeries.coeff n' (Uhat 0) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, q2]
    rw [hx1]
    cases n' with
    | zero =>
      have hx2 : PowerSeries.coeff 1 (PowerSeries.C (64 : ℚ) * PowerSeries.X ^ 2 * Uhat 1) = 0 := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q2, q3, mul_zero]
      rw [hx2, add_zero]
      simp only [Uhat, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
        Nat.cast_one, mul_one, inv_one, one_mul]
      have hu10 : PowerSeries.coeff 0 (uPS 1) = 0 := s6 1 0 (by omega)
      rw [hu10, mul_zero, sub_zero] at hc
      norm_num at hc ⊢
      linarith
    | succ r =>
      have hx2 : PowerSeries.coeff (r + 2) (PowerSeries.C (64 : ℚ) * PowerSeries.X ^ 2 * Uhat 1) =
          (64 : ℚ) * PowerSeries.coeff r (Uhat 1) := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q2, q2]
      rw [hx2]
      simp only [Uhat, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
        Nat.cast_one, mul_one, inv_one, one_mul, Nat.factorial_one, pow_one]
      have hfac : ((r + 2).factorial : ℚ) = ((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : (8 : ℚ) ≠ 0 := by norm_num
      have hc' : ((r + 2 : ℕ) : ℚ) * PowerSeries.coeff (r + 2) (uPS 0) =
          -(7 : ℚ) * PowerSeries.coeff (r + 1) (uPS 0) -
            (8 : ℚ) * PowerSeries.coeff (r + 1) (uPS 1) := by
        push_cast at hc ⊢; linarith
      have hidx : r + 1 + 1 = r + 2 := rfl
      rw [hidx, hfac, show ((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) * PowerSeries.coeff (r + 2) (uPS 0) =
        ((r + 1).factorial : ℚ) * (((r + 2 : ℕ) : ℚ) * PowerSeries.coeff (r + 2) (uPS 0)) by ring, hc']
      field_simp [hne]
      ring

private lemma u5 (k : ℕ) :
    (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat (k + 1) +
      PowerSeries.C ((64 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k + 2) =
      Uhat k := by
  ext n
  have hode := t1 (k + 1)
  rw [if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hode
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul, q3,
      mul_zero, add_zero, sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, q3, mul_zero, add_zero,
      q7, q7]
  | succ n' =>
    have hc := congr_arg (PowerSeries.coeff (n' + (k + 1))) hode
    simp only [q5, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul] at hc
    rw [add_mul, one_mul, map_add, map_add]
    have hx1 : PowerSeries.coeff (n' + 1) (PowerSeries.C (7 : ℚ) * PowerSeries.X * Uhat (k + 1)) =
        (7 : ℚ) * PowerSeries.coeff n' (Uhat (k + 1)) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, q2]
    rw [hx1]
    have hne_fac : (k.factorial : ℚ) ≠ 0 := by positivity
    have hne_k1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne_k2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne_m : (8 : ℚ) ≠ 0 := by norm_num
    have hne_mk : (8 : ℚ) ^ k ≠ 0 := by positivity
    cases n' with
    | zero =>
      have hx2 : PowerSeries.coeff 1
          (PowerSeries.C ((64 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k + 2)) = 0 := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q2, q3, mul_zero]
      rw [hx2, add_zero]
      simp only [Uhat, PowerSeries.coeff_mk, zero_add]
      have hu2 : PowerSeries.coeff (k + 1) (uPS (k + 2)) = 0 := s6 (k + 2) (k + 1) (by omega)
      simp only [zero_add] at hc
      rw [hu2, mul_zero, sub_zero] at hc
      have hidx : 1 + (k + 1) = (k + 1) + 1 := by omega
      have hidx2 : 1 + k = k + 1 := by omega
      rw [hidx, hidx2, Nat.factorial_succ (k + 1), Nat.factorial_succ k, pow_succ (8 : ℚ) k]
      push_cast at hc ⊢
      have hc2 : (((k : ℚ) + 1 + 1) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) =
          ((k : ℚ) + 1) * 8 * PowerSeries.coeff (k + 1) (uPS k) -
            7 * PowerSeries.coeff (k + 1) (uPS (k + 1)) := by
        linear_combination hc
      have hmul_lhs : ((k : ℚ) + 1 + 1) * ((k + 1).factorial : ℚ) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1)) =
          ((k + 1).factorial : ℚ) * (((k : ℚ) + 1 + 1) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) := by ring
      rw [Nat.factorial_succ k] at hmul_lhs
      push_cast at hmul_lhs
      have heq1 : (((k : ℚ) + 1 + 1) * (((k : ℚ) + 1) * (k.factorial : ℚ)) *
            PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) =
          (((k : ℚ) + 1) * (k.factorial : ℚ)) *
            (((k : ℚ) + 1) * 8 * PowerSeries.coeff (k + 1) (uPS k) -
              7 * PowerSeries.coeff (k + 1) (uPS (k + 1))) := by
        rw [← hc2]; ring
      rw [heq1]
      field_simp [hne_fac, hne_k1, hne_m, hne_mk]
      ring
    | succ r =>
      have hx2 : PowerSeries.coeff (r + 2)
          (PowerSeries.C ((64 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k + 2)) =
          ((64 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.coeff r (Uhat (k + 2)) := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q2, q2]
      rw [hx2]
      simp only [Uhat, PowerSeries.coeff_mk]
      have hidx1 : r + 2 + (k + 1) = (r + 1 + (k + 1)) + 1 := by omega
      have hidx2 : r + 2 + k = r + 1 + (k + 1) := by omega
      have hidx3 : r + (k + 2) = r + 1 + (k + 1) := by omega
      rw [hidx1, hidx2, hidx3, Nat.factorial_succ (r + 1 + (k + 1)),
        Nat.factorial_succ (k + 1), Nat.factorial_succ k,
        pow_succ (8 : ℚ) (k + 1), pow_succ (8 : ℚ) k]
      push_cast at hc ⊢
      have hrep : (((r : ℚ) + 1 + ((k : ℚ) + 1) + 1) * PowerSeries.coeff (r + 1 + (k + 1) + 1) (uPS (k + 1))) =
          ((k : ℚ) + 1) * 8 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS k) -
            7 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 1)) -
            ((k : ℚ) + 2) * 8 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 2)) := by
        linear_combination hc
      have heq1 : (((r : ℚ) + 1 + ((k : ℚ) + 1) + 1) * ((r + 1 + (k + 1)).factorial : ℚ) *
            PowerSeries.coeff (r + 1 + (k + 1) + 1) (uPS (k + 1))) =
          ((r + 1 + (k + 1)).factorial : ℚ) *
            (((k : ℚ) + 1) * 8 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS k) -
              7 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 1)) -
              ((k : ℚ) + 2) * 8 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 2))) := by
        rw [← hrep]; ring
      rw [heq1]
      field_simp [hne_fac, hne_k1, hne_k2, hne_m, hne_mk]
      ring

/-! ### Part 4: Exact Gladkovskii tails `q4 k` and proof of main theorem -/

private noncomputable def q4 : ℕ → PowerSeries ℚ
  | 0 => (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat 0
  | k + 1 => (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat (k + 1) * invUnit1 (Uhat k)

private lemma q9 :
    PowerSeries.coeff 0 (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) = 1 := by
  simp

private lemma r6 (k : ℕ) : PowerSeries.coeff 0 (q4 k) = 1 := by
  cases k with
  | zero =>
    unfold q4
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      q9, q7, mul_one]
  | succ k' =>
    unfold q4
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      q9, q7, r2, mul_one, mul_one]

private lemma u8 (k : ℕ) : q4 k = gladStep k (q4 (k + 1)) := by
  set a : PowerSeries ℚ := PowerSeries.C ((64 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2
  set b : PowerSeries ℚ := (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2
  have hb0 : PowerSeries.coeff 0 b = 1 := by
    dsimp only [b]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      q9, one_pow]
  have ha0 : PowerSeries.coeff 0 a = 0 := by
    dsimp only [a]; rw [sq (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_C_mul, q3, mul_zero]
  have hden0 : PowerSeries.coeff 0 (a + b * invUnit1 (q4 (k + 1))) = 1 := by
    rw [map_add, ha0, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      hb0, r2, mul_one]
  have hinv_den := r0 (a + b * invUnit1 (q4 (k + 1))) hden0
  have hinv_tk1 := r0 (q4 (k + 1)) (r6 (k + 1))
  have hkey : q4 k * (b + a * q4 (k + 1)) = b := by
    cases k with
    | zero =>
      dsimp only [a, b, q4]
      have hrec := u4
      have hinv0 := r0 (Uhat 0) (q7 0)
      have hm1 : ((64 * (0 + 1) ^ 2 : ℕ) : ℚ) = (64 : ℚ) := by norm_num
      rw [hm1]
      calc
        (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat 0 *
            ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 +
              PowerSeries.C (64 : ℚ) * PowerSeries.X ^ 2 *
                ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat 1 * invUnit1 (Uhat 0)))
          = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 *
              ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat 0 +
                PowerSeries.C (64 : ℚ) * PowerSeries.X ^ 2 * Uhat 1 * (Uhat 0 * invUnit1 (Uhat 0))) := by ring
        _ = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 *
              ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat 0 +
                PowerSeries.C (64 : ℚ) * PowerSeries.X ^ 2 * Uhat 1 * 1) := by rw [hinv0]
        _ = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 * 1 := by rw [mul_one, hrec]
        _ = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 := mul_one _
    | succ k' =>
      dsimp only [a, b, q4]
      have hrec := u5 k'
      have hinv0 := r0 (Uhat k') (q7 k')
      have hinv1 := r0 (Uhat (k' + 1)) (q7 (k' + 1))
      calc
        (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat (k' + 1) * invUnit1 (Uhat k') *
            ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 +
              PowerSeries.C ((64 * (k' + 1 + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 *
                ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat (k' + 2) * invUnit1 (Uhat (k' + 1))))
          = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 (Uhat k') *
              ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat (k' + 1) +
                PowerSeries.C ((64 * (k' + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k' + 2) *
                  (Uhat (k' + 1) * invUnit1 (Uhat (k' + 1)))) := by ring
        _ = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 (Uhat k') *
              ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat (k' + 1) +
                PowerSeries.C ((64 * (k' + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k' + 2) * 1) := by rw [hinv1]
        _ = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 * (Uhat k' * invUnit1 (Uhat k')) := by
              rw [mul_one, hrec]; ring
        _ = (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) ^ 2 := by rw [hinv0, mul_one]
  -- Now deduce `q4 k = 1 - a * invUnit1 (a + b * invUnit1 (q4 (k + 1)))`!
  have hmul_den : q4 k * (a + b * invUnit1 (q4 (k + 1))) = b * invUnit1 (q4 (k + 1)) := by
    calc
      q4 k * (a + b * invUnit1 (q4 (k + 1)))
        = q4 k * (b + a * q4 (k + 1)) * invUnit1 (q4 (k + 1)) := by
            linear_combination -q4 k * a * hinv_tk1
      _ = b * invUnit1 (q4 (k + 1)) := by rw [hkey]
  unfold gladStep
  dsimp only
  change q4 k = 1 - a * invUnit1 (a + b * invUnit1 (q4 (k + 1)))
  calc
    q4 k = q4 k * 1 := (mul_one _).symm
    _ = q4 k * ((a + b * invUnit1 (q4 (k + 1))) *
          invUnit1 (a + b * invUnit1 (q4 (k + 1)))) := by rw [hinv_den]
    _ = (q4 k * (a + b * invUnit1 (q4 (k + 1)))) *
          invUnit1 (a + b * invUnit1 (q4 (k + 1))) := by ring
    _ = (b * invUnit1 (q4 (k + 1))) *
          invUnit1 (a + b * invUnit1 (q4 (k + 1))) := by rw [hmul_den]
    _ = (a + b * invUnit1 (q4 (k + 1))) * invUnit1 (a + b * invUnit1 (q4 (k + 1))) -
          a * invUnit1 (a + b * invUnit1 (q4 (k + 1))) := by ring
    _ = 1 - a * invUnit1 (a + b * invUnit1 (q4 (k + 1))) := by rw [hinv_den]

private lemma t5 (k d : ℕ) :
    gladFold k d (q4 (k + d)) = q4 k := by
  induction d generalizing k with
  | zero => simp [gladFold]
  | succ d ih =>
    simp only [gladFold]
    have hidx : k + 1 + d = k + (d + 1) := by omega
    rw [← hidx, ih (k + 1)]
    exact (u8 k).symm

lemma solve_oeis_a156377 :
    ∀ n N : ℕ, n ≤ 2 * N → PowerSeries.coeff n (gladGF N) = (oeis_a156377Val n : ℚ) := by
  intro n N hn
  unfold gladGF
  have hc0 : PowerSeries.coeff 0 (1 : PowerSeries ℚ) = PowerSeries.coeff 0 (q4 N) := by
    rw [PowerSeries.coeff_one, if_pos rfl, r6]
  have hcongr := t8 0 N 1 (q4 N) hc0
  let invC := invUnit1 (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X)
  have hmul := s4 (gladFold 0 N 1) (gladFold 0 N (q4 N)) invC invC (2 * N)
    hcongr (fun _ _ => rfl) n hn
  rw [hmul]
  have hfold := t5 0 N
  rw [Nat.zero_add] at hfold
  rw [hfold]
  have hU0 : q4 0 * invUnit1 (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) = Uhat 0 := by
    unfold q4
    have hinv := r0 (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) q9
    calc
      (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) * Uhat 0 *
          invUnit1 (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X)
        = Uhat 0 * ((1 + PowerSeries.C (7 : ℚ) * PowerSeries.X) *
            invUnit1 (1 + PowerSeries.C (7 : ℚ) * PowerSeries.X)) := by ring
      _ = Uhat 0 * 1 := by rw [hinv]
      _ = Uhat 0 := mul_one _
  rw [hU0, t4, s7]

end OMA.P_oeis_a156377

theorem OMA.solution : type_of% @OMA.S_oeis_a156377.main :=
  OMA.P_oeis_a156377.solve_oeis_a156377
