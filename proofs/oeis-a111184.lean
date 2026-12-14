import OMAStatements.S_oeis_a111184
import Mathlib

namespace OMA.S_oeis_a111184

open Polynomial PowerSeries BigOperators

private abbrev q0 := Polynomial ℚ
private abbrev q1 := PowerSeries q0

private lemma q2 {R : Type*} [Semiring R] (f g : PowerSeries R) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- `risingFact a n` evaluated via a ring homomorphism `f`. -/
private lemma q3 {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (a : R) : ∀ n : ℕ, f (risingFact a n) = risingFact (f a) n
  | 0 => by simp [risingFact]
  | n + 1 => by simp [risingFact, q3 f a n]

/-- Rising factorial shift identity: `a * risingFact (a + 1) n = risingFact a (n + 1)`. -/
private lemma q4 {R : Type*} [CommSemiring R] (a : R) :
    ∀ n : ℕ, a * risingFact (a + 1) n = risingFact a (n + 1)
  | 0 => by simp [risingFact]
  | n + 1 => by
      simp only [risingFact]
      rw [← mul_assoc, q4 a n]
      congr 1
      push_cast
      ring

/-- Rising factorial difference identity:
`risingFact (a + 1) (n + 1) - risingFact a (n + 1) = (n + 1) * risingFact (a + 1) n`. -/
private lemma q5 {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    risingFact (a + 1) (n + 1) - risingFact a (n + 1) =
      ((n + 1 : ℕ) : R) * risingFact (a + 1) n := by
  rw [← q4 a n]
  simp only [risingFact]
  push_cast
  ring

/-- Rising factorial at `1` is factorial: `risingFact (1 : R) n = (n! : R)`. -/
private lemma q6 {R : Type*} [CommSemiring R] :
    ∀ n : ℕ, risingFact (1 : R) n = (Nat.factorial n : R)
  | 0 => by simp [risingFact]
  | n + 1 => by
      simp only [risingFact, q6 n, Nat.factorial_succ]
      push_cast
      ring

/-- Rising factorial at `2` is `(n + 1)!`. -/
private lemma q7 {R : Type*} [CommSemiring R] (n : ℕ) :
    risingFact (2 : R) n = (Nat.factorial (n + 1) : R) := by
  have h := q4 (1 : R) n
  have h1 : (1 : R) + 1 = 2 := by ring
  rw [h1, one_mul, q6] at h
  exact h

/-- Hypergeometric formal power series `H_{a, b}(t) = ∑_{n ≥ 0} (a)_n * (b)_n / n! * t^n` over `q0 = ℚ[X]`. -/
private noncomputable def q8 (a b : q0) : q1 :=
  PowerSeries.mk fun n =>
    Polynomial.C ((Nat.factorial n : ℚ)⁻¹) * risingFact a n * risingFact b n

private lemma q9 (a b : q0) (n : ℕ) :
    PowerSeries.coeff n (q8 a b) =
      Polynomial.C ((Nat.factorial n : ℚ)⁻¹) * risingFact a n * risingFact b n :=
  PowerSeries.coeff_mk n _

private lemma q10 (a b : q0) : q8 a b = q8 b a := by
  apply PowerSeries.ext; intro n
  simp only [q9]; ring

private lemma q11 (a b : q0) : PowerSeries.coeff 0 (q8 a b) = 1 := by
  simp [q9, risingFact]

/-- Contiguous relation 1: `H_{a, b+1} - H_{a, b} = a * t * H_{a+1, b+1}`. -/
private lemma q12 (a b : q0) :
    q8 a (b + 1) - q8 a b =
      PowerSeries.C a * PowerSeries.X * q8 (a + 1) (b + 1) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [map_sub, q11, q11, sub_self,
          mul_assoc (PowerSeries.C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ n =>
      rw [map_sub, q9, q9, mul_assoc (PowerSeries.C a),
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, q9]
      have hfac : ((Nat.factorial (n + 1) : ℚ)⁻¹) =
          ((Nat.factorial n : ℚ)⁻¹) * (((n + 1 : ℕ) : ℚ)⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
      have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hsub := q5 b n
      have hmul := q4 a n
      calc
        Polynomial.C ((Nat.factorial (n + 1) : ℚ)⁻¹) * risingFact a (n + 1) * risingFact (b + 1) (n + 1) -
            Polynomial.C ((Nat.factorial (n + 1) : ℚ)⁻¹) * risingFact a (n + 1) * risingFact b (n + 1)
          = Polynomial.C ((Nat.factorial (n + 1) : ℚ)⁻¹) * risingFact a (n + 1) *
              (risingFact (b + 1) (n + 1) - risingFact b (n + 1)) := by ring
        _ = Polynomial.C ((Nat.factorial (n + 1) : ℚ)⁻¹) * risingFact a (n + 1) *
              (((n + 1 : ℕ) : q0) * risingFact (b + 1) n) := by rw [hsub]
        _ = Polynomial.C ((Nat.factorial n : ℚ)⁻¹) *
              Polynomial.C (((n + 1 : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ)) *
              (a * risingFact (a + 1) n) * risingFact (b + 1) n := by
              rw [hfac, ← hmul, map_mul, map_mul]
              simp only [Polynomial.C_eq_natCast]
              ring
        _ = a * (Polynomial.C ((Nat.factorial n : ℚ)⁻¹) * risingFact (a + 1) n * risingFact (b + 1) n) := by
              rw [inv_mul_cancel₀ hpos, map_one, mul_one]; ring

/-- Contiguous relation 2: `H_{a+1, b} - H_{a, b} = b * t * H_{a+1, b+1}`. -/
private lemma q13 (a b : q0) :
    q8 (a + 1) b - q8 a b =
      PowerSeries.C b * PowerSeries.X * q8 (a + 1) (b + 1) := by
  rw [q10 (a + 1) b, q10 a b, q10 (a + 1) (b + 1)]
  exact q12 b a

/-- Alternating hypergeometric sequence `A_k(t)`:
`A_{2j} = H_{X + j, j + 1}`, `A_{2j+1} = H_{X + j, j + 2}`. -/
private noncomputable def q14 (k : ℕ) : q1 :=
  if k % 2 = 0 then
    q8 (Polynomial.X + Polynomial.C ((k / 2 : ℕ) : ℚ)) (Polynomial.C ((k / 2 + 1 : ℕ) : ℚ))
  else
    q8 (Polynomial.X + Polynomial.C ((k / 2 : ℕ) : ℚ)) (Polynomial.C ((k / 2 + 2 : ℕ) : ℚ))

private lemma q15 (k : ℕ) : PowerSeries.coeff 0 (q14 k) = 1 := by
  unfold q14; split_ifs <;> exact q11 _ _

/-- Uniform recurrence for `q14`: `q14 (k + 1) - q14 k = deltaC k * X * q14 (k + 2)`. -/
private lemma q16 (k : ℕ) :
    q14 (k + 1) - q14 k = PowerSeries.C (deltaC k) * PowerSeries.X * q14 (k + 2) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h0 : (j + j) % 2 = 0 := by omega
    have h1 : (j + j + 1) % 2 = 1 := by omega
    have h2 : (j + j + 2) % 2 = 0 := by omega
    have hd0 : (j + j) / 2 = j := by omega
    have hd1 : (j + j + 1) / 2 = j := by omega
    have hd2 : (j + j + 2) / 2 = j + 1 := by omega
    simp only [q14, deltaC, h0, h1, h2, hd0, hd1, hd2, ↓reduceIte, Nat.one_ne_zero]
    have ha : Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ) =
        (Polynomial.X + Polynomial.C (j : ℚ)) + 1 := by
      push_cast; simp only [map_add, map_one]; ring
    have hb : Polynomial.C ((j + 2 : ℕ) : ℚ) = Polynomial.C ((j + 1 : ℕ) : ℚ) + 1 := by
      push_cast; simp only [map_add, map_one, map_ofNat]; ring
    have hc : Polynomial.C (j : ℚ) + Polynomial.X = Polynomial.X + Polynomial.C (j : ℚ) := by ring
    rw [ha, hb, hc]
    exact q12 (Polynomial.X + Polynomial.C (j : ℚ)) (Polynomial.C ((j + 1 : ℕ) : ℚ))
  · have h0 : (2 * j + 1) % 2 = 1 := by omega
    have h1 : (2 * j + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * j + 1 + 2) % 2 = 1 := by omega
    have hd0 : (2 * j + 1) / 2 = j := by omega
    have hd1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have hd2 : (2 * j + 1 + 2) / 2 = j + 1 := by omega
    simp only [q14, deltaC, h0, h1, h2, hd0, hd1, hd2, ↓reduceIte, Nat.one_ne_zero]
    have ha : Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ) =
        (Polynomial.X + Polynomial.C (j : ℚ)) + 1 := by
      push_cast; simp only [map_add, map_one]; ring
    have hb : Polynomial.C ((j + 1 + 2 : ℕ) : ℚ) = Polynomial.C ((j + 2 : ℕ) : ℚ) + 1 := by
      push_cast; simp only [map_add, map_one, map_ofNat]; ring
    have hb1 : Polynomial.C ((j + 1 + 1 : ℕ) : ℚ) = Polynomial.C ((j + 2 : ℕ) : ℚ) := by
      push_cast; simp only [map_add, map_one, map_ofNat]; ring
    rw [ha, hb, hb1]
    exact q13 (Polynomial.X + Polynomial.C (j : ℚ)) (Polynomial.C ((j + 2 : ℕ) : ℚ))

/-- `W_0(t) = q14 0 = ∑_{n ≥ 0} (X)_n t^n`. -/
private noncomputable def q17 : q1 :=
  PowerSeries.mk fun n => risingFact Polynomial.X n

private lemma q18 : q14 0 = q17 := by
  apply PowerSeries.ext; intro n
  simp only [q14, Nat.zero_mod, ↓reduceIte, q9, q17, PowerSeries.coeff_mk]
  have h1 : Polynomial.X + Polynomial.C ((0 / 2 : ℕ) : ℚ) = Polynomial.X := by simp
  have h2 : Polynomial.C ((0 / 2 + 1 : ℕ) : ℚ) = (1 : q0) := by simp
  rw [h1, h2, q6]
  have hpos : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  calc
    Polynomial.C ((Nat.factorial n : ℚ)⁻¹) * risingFact Polynomial.X n * (Nat.factorial n : q0)
      = Polynomial.C ((Nat.factorial n : ℚ)⁻¹ * (Nat.factorial n : ℚ)) * risingFact Polynomial.X n := by
          rw [map_mul]; simp only [Polynomial.C_eq_natCast]; ring
    _ = risingFact Polynomial.X n := by rw [inv_mul_cancel₀ hpos, map_one, one_mul]

private lemma q19 (n : ℕ) :
    PowerSeries.coeff n (q14 1) = ((n + 1 : ℕ) : q0) * risingFact Polynomial.X n := by
  have h1mod : 1 % 2 ≠ 0 := by decide
  simp only [q14, h1mod, ↓reduceIte, q9]
  have h1 : Polynomial.X + Polynomial.C ((1 / 2 : ℕ) : ℚ) = Polynomial.X := by simp
  have h2 : Polynomial.C ((1 / 2 + 2 : ℕ) : ℚ) = (2 : q0) := by
    have : ((1 / 2 + 2 : ℕ) : ℚ) = (2 : ℚ) := by norm_num
    rw [this, map_ofNat]
  rw [h1, h2, q7, Nat.factorial_succ]
  have hpos : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  calc
    Polynomial.C ((Nat.factorial n : ℚ)⁻¹) * risingFact Polynomial.X n * (((n + 1) * Nat.factorial n : ℕ) : q0)
      = Polynomial.C ((Nat.factorial n : ℚ)⁻¹ * (Nat.factorial n : ℚ)) *
          ((n + 1 : ℕ) : q0) * risingFact Polynomial.X n := by
          rw [map_mul]; push_cast; simp only [Polynomial.C_eq_natCast]; ring
    _ = ((n + 1 : ℕ) : q0) * risingFact Polynomial.X n := by
          rw [inv_mul_cancel₀ hpos, map_one, one_mul]

/-- `q17` is a unit in `q1 = PowerSeries (Polynomial ℚ)` since its constant term is `1`. -/
private lemma q20 : IsUnit q17 := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have : PowerSeries.constantCoeff q17 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, q17, PowerSeries.coeff_mk, risingFact]
  rw [this]
  exact isUnit_one

/-- `q21 * q17 = 1`. -/
private noncomputable def q21 : q1 :=
  ((q20.unit⁻¹ : q1ˣ) : q1)

private lemma q22 : q21 * q17 = 1 := by
  simp [q21]

private lemma q23 : q17 * q21 = 1 := by
  simp [q21]

private lemma q24 : PowerSeries.coeff 0 q21 = 1 := by
  have h := congr_arg (PowerSeries.coeff 0) q22
  rw [q2, PowerSeries.coeff_one] at h
  have hw0 : PowerSeries.coeff 0 q17 = 1 := by simp [q17, risingFact]
  simpa [hw0] using h

/-- `q25 k = q14 (k + 1) * q21`. -/
private noncomputable def q25 (k : ℕ) : q1 :=
  q14 (k + 1) * q21

private lemma q26 (k : ℕ) : PowerSeries.coeff 0 (q25 k) = 1 := by
  rw [q25, q2, q15, q24, mul_one]

private lemma q27 :
    q25 0 = 1 + PowerSeries.C (deltaC 0) * PowerSeries.X * q25 1 := by
  have h := congr_arg (· * q21) (q16 0)
  simp only [sub_mul] at h
  rw [q18, q23] at h
  have h' : q25 0 - 1 = PowerSeries.C (deltaC 0) * PowerSeries.X * q25 1 := by
    simpa [q25, mul_assoc] using h
  exact eq_add_of_sub_eq' (by rw [sub_eq_add_neg]; simpa [sub_eq_add_neg, add_comm] using h')

private lemma q28 (k : ℕ) :
    q25 (k + 1) = q25 k + PowerSeries.C (deltaC (k + 1)) * PowerSeries.X * q25 (k + 2) := by
  have h := congr_arg (· * q21) (q16 (k + 1))
  simp only [sub_mul] at h
  have h' : q25 (k + 1) - q25 k =
      PowerSeries.C (deltaC (k + 1)) * PowerSeries.X * q25 (k + 2) := by
    simpa [q25, mul_assoc] using h
  rw [← h']; ring

/-- `deltaDyck k k = 1` for all `k`. -/
private lemma q29 : ∀ k : ℕ, deltaDyck k k = 1
  | 0 => rfl
  | k + 1 => by
      have hvan : ∀ m j : ℕ, m < j → deltaDyck m j = 0 := by
        intro m
        induction m with
        | zero =>
            intro j hj
            cases j with
            | zero => omega
            | succ j => rfl
        | succ m ih =>
            intro j hj
            simp only [deltaDyck]
            have h1 : (if j = 0 then 0 else deltaDyck m (j - 1)) = 0 := by
              split_ifs with h
              · rfl
              · exact ih (j - 1) (by omega)
            have h2 : deltaDyck m (j + 1) = 0 := ih (j + 1) (by omega)
            rw [h1, h2, mul_zero, add_zero]
      simp only [deltaDyck, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hvan k (k + 2) (by omega), mul_zero, add_zero, q29 k]

/-- Key Bridge Theorem 1: `deltaDyck (2 * n + k) k = coeff n (q25 k)` for all `n, k`. -/
private lemma q30 :
    ∀ n k : ℕ, deltaDyck (2 * n + k) k = PowerSeries.coeff n (q25 k)
  | 0, k => by
      simp only [Nat.mul_zero, zero_add, q29, q26]
  | n + 1, 0 => by
      have hlhs : deltaDyck (2 * (n + 1) + 0) 0 = deltaC 0 * deltaDyck (2 * n + 1) 1 := by
        have : 2 * (n + 1) + 0 = (2 * n + 1) + 1 := by omega
        rw [this, deltaDyck]
        simp
      have hrhs : PowerSeries.coeff (n + 1) (q25 0) =
          deltaC 0 * PowerSeries.coeff n (q25 1) := by
        rw [q27, map_add, PowerSeries.coeff_one]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      rw [hlhs, hrhs, q30 n 1]
  | n + 1, k + 1 => by
      have hlhs : deltaDyck (2 * (n + 1) + (k + 1)) (k + 1) =
          deltaDyck (2 * (n + 1) + k) k + deltaC (k + 1) * deltaDyck (2 * n + (k + 2)) (k + 2) := by
        have h1 : 2 * (n + 1) + (k + 1) = (2 * (n + 1) + k) + 1 := by omega
        have h2 : 2 * (n + 1) + k = 2 * n + (k + 2) := by omega
        rw [h1, deltaDyck]
        simp [h2]
      have hrhs : PowerSeries.coeff (n + 1) (q25 (k + 1)) =
          PowerSeries.coeff (n + 1) (q25 k) +
            deltaC (k + 1) * PowerSeries.coeff n (q25 (k + 2)) := by
        rw [q28 k, map_add, mul_assoc, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul]
      rw [hlhs, hrhs, q30 (n + 1) k, q30 n (k + 2)]

/-- Corollary: `a111184Poly n = coeff n (q25 0) = coeff n (q14 1 * q21)`. -/
private lemma q31 (n : ℕ) :
    a111184Poly n = PowerSeries.coeff n (q25 0) := by
  simpa [a111184Poly] using q30 n 0

/-- `Z_d(t) = ∑_{n ≥ 0} (n + 1) * (X + d + 1)_n * t^n` for Kurkov's Conjecture 3. -/
private noncomputable def q32 (d : ℕ) : q1 :=
  PowerSeries.mk fun n =>
    ((n + 1 : ℕ) : q0) * risingFact (Polynomial.X + Polynomial.C ((d + 1 : ℕ) : ℚ)) n

private lemma q33 (d n : ℕ) :
    PowerSeries.coeff n (q32 d) =
      ((n + 1 : ℕ) : q0) * risingFact (Polynomial.X + Polynomial.C ((d + 1 : ℕ) : ℚ)) n :=
  PowerSeries.coeff_mk n _

/-- `q14 1 = q17 + X * t * Z_0`. -/
private lemma q34 :
    q14 1 = q17 + PowerSeries.C Polynomial.X * PowerSeries.X * q32 0 := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [q19, map_add, q17, PowerSeries.coeff_mk, mul_assoc (PowerSeries.C Polynomial.X),
          PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
      simp [risingFact]
  | succ n =>
      rw [q19, map_add, q17, PowerSeries.coeff_mk, mul_assoc (PowerSeries.C Polynomial.X),
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, q33]
      have h1 : Polynomial.X + Polynomial.C ((0 + 1 : ℕ) : ℚ) = Polynomial.X + 1 := by simp
      rw [h1, mul_left_comm Polynomial.X, q4 Polynomial.X n]
      push_cast
      ring

/-- `S_d(t) = Z_d(t) * q21`. -/
private noncomputable def q35 (d : ℕ) : q1 :=
  q32 d * q21

private lemma q36 (d : ℕ) : PowerSeries.coeff 0 (q35 d) = 1 := by
  rw [q35, q2, q33, q24]
  simp [risingFact]

/-- `q25 0 = 1 + X * t * q35 0`. -/
private lemma q37 :
    q25 0 = 1 + PowerSeries.C Polynomial.X * PowerSeries.X * q35 0 := by
  have h := congr_arg (· * q21) q34
  simp only [add_mul, q23] at h
  simpa [q25, q35, mul_assoc] using h

/-- For `n ≥ 1`, `a111184Poly n = X * coeff (n - 1) (q35 0)`. -/
private lemma q38 {n : ℕ} (hn : 0 < n) :
    a111184Poly n = Polynomial.X * PowerSeries.coeff (n - 1) (q35 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [q31, q37, map_add, PowerSeries.coeff_one]
  simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, Nat.succ_sub_one]

/-- Key Z-recurrence at `d = 0`: `Z_0 - W_0 = t * ((X + 1) * Z_1 + Z_0)`. -/
private lemma q39 :
    q32 0 - q17 =
      PowerSeries.X * (PowerSeries.C (Polynomial.X + 1) * q32 1 + q32 0) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [map_sub, q33, q17, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul]
      simp [risingFact]
  | succ n =>
      rw [map_sub, q33, q17, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
          map_add, PowerSeries.coeff_C_mul, q33, q33]
      have h0 : Polynomial.X + Polynomial.C ((0 + 1 : ℕ) : ℚ) = Polynomial.X + 1 := by simp
      have h1 : Polynomial.X + Polynomial.C ((1 + 1 : ℕ) : ℚ) = (Polynomial.X + 1) + 1 := by
        have : ((1 + 1 : ℕ) : ℚ) = 2 := by norm_num
        rw [this, map_ofNat]; ring
      rw [h0, h1, mul_left_comm (Polynomial.X + 1), q4 (Polynomial.X + 1) n,
          ← q4 Polynomial.X n]
      simp only [risingFact]
      push_cast
      ring

/-- Key Z-recurrence at `d + 1`:
`Z_{d+1} - Z_d = t * ((X + d + 2) * Z_{d+2} - (X + d) * Z_{d+1})`. -/
private lemma q40 (d : ℕ) :
    q32 (d + 1) - q32 d =
      PowerSeries.X *
        (PowerSeries.C (Polynomial.X + Polynomial.C ((d + 2 : ℕ) : ℚ)) * q32 (d + 2) -
         PowerSeries.C (Polynomial.X + Polynomial.C (d : ℚ)) * q32 (d + 1)) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [map_sub, q33, q33, PowerSeries.coeff_zero_X_mul]
      simp [risingFact]
  | succ n =>
      rw [map_sub, q33, q33, PowerSeries.coeff_succ_X_mul,
          map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, q33, q33]
      set a : q0 := Polynomial.X + Polynomial.C ((d + 1 : ℕ) : ℚ)
      have ha1 : Polynomial.X + Polynomial.C ((d + 1 + 1 : ℕ) : ℚ) = a + 1 := by
        simp only [a]; push_cast; simp only [map_add, map_one]; ring
      have ha2 : Polynomial.X + Polynomial.C ((d + 2 + 1 : ℕ) : ℚ) = (a + 1) + 1 := by
        simp only [a]; push_cast; simp only [map_add, map_one, map_ofNat]; ring
      have hc0 : Polynomial.X + Polynomial.C (d : ℚ) = a - 1 := by
        simp only [a]; push_cast; simp only [map_add, map_one]; ring
      rw [ha1, ha2, hc0, ← mul_sub, q5 a n, mul_left_comm (a + 1),
          q4 (a + 1) n]
      simp only [risingFact]
      push_cast
      ring

/-- Coefficient recurrence for `q35 0`:
`coeff (i + 1) (q35 0) = (X + 1) * coeff i (q35 1) + coeff i (q35 0)`. -/
private lemma q41 (i : ℕ) :
    PowerSeries.coeff (i + 1) (q35 0) =
      (Polynomial.X + 1) * PowerSeries.coeff i (q35 1) + PowerSeries.coeff i (q35 0) := by
  have h := congr_arg (· * q21) q39
  simp only [sub_mul, q23, mul_assoc, add_mul] at h
  have h' : q35 0 - 1 =
      PowerSeries.X * (PowerSeries.C (Polynomial.X + 1) * q35 1 + q35 0) := by
    simpa [q35, mul_assoc, mul_add] using h
  have hc := congr_arg (PowerSeries.coeff (i + 1)) h'
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul,
      map_add, PowerSeries.coeff_C_mul] at hc
  simpa using hc

/-- Coefficient difference recurrence for `q35 (d + 1)`:
`coeff (i + 1) (q35 (d + 1)) - coeff (i + 1) (q35 d) =
  (X + d + 2) * coeff i (q35 (d + 2)) - (X + d) * coeff i (q35 (d + 1))`. -/
private lemma q42 (i d : ℕ) :
    PowerSeries.coeff (i + 1) (q35 (d + 1)) - PowerSeries.coeff (i + 1) (q35 d) =
      (Polynomial.X + Polynomial.C ((d + 2 : ℕ) : ℚ)) * PowerSeries.coeff i (q35 (d + 2)) -
      (Polynomial.X + Polynomial.C (d : ℚ)) * PowerSeries.coeff i (q35 (d + 1)) := by
  have h := congr_arg (· * q21) (q40 d)
  simp only [sub_mul, mul_assoc] at h
  have h' : q35 (d + 1) - q35 d =
      PowerSeries.X *
        (PowerSeries.C (Polynomial.X + Polynomial.C ((d + 2 : ℕ) : ℚ)) * q35 (d + 2) -
         PowerSeries.C (Polynomial.X + Polynomial.C (d : ℚ)) * q35 (d + 1)) := by
    simpa [q35, mul_assoc, mul_sub] using h
  have hc := congr_arg (PowerSeries.coeff (i + 1)) h'
  rw [map_sub, PowerSeries.coeff_succ_X_mul, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
  exact hc

/-- Cumulative sum form matching Kurkov's Conjecture 3 inner loop:
`coeff (i + 1) (q35 d) = (X + d) * coeff i (q35 (d + 1)) + ∑_{r=0}^{d+1} coeff i (q35 r)`. -/
private lemma q43 (i : ℕ) :
    ∀ d : ℕ,
      PowerSeries.coeff (i + 1) (q35 d) =
        (Polynomial.X + Polynomial.C (d : ℚ)) * PowerSeries.coeff i (q35 (d + 1)) +
          ∑ r ∈ Finset.range (d + 2), PowerSeries.coeff i (q35 r)
  | 0 => by
      rw [q41, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, map_zero, add_zero]
      ring
  | d + 1 => by
      have hsub := q42 i d
      have hprev := q43 i d
      rw [Finset.sum_range_succ]
      have hadd : PowerSeries.coeff (i + 1) (q35 (d + 1)) =
          PowerSeries.coeff (i + 1) (q35 d) +
            ((Polynomial.X + Polynomial.C ((d + 2 : ℕ) : ℚ)) * PowerSeries.coeff i (q35 (d + 2)) -
             (Polynomial.X + Polynomial.C (d : ℚ)) * PowerSeries.coeff i (q35 (d + 1))) := by
        rw [← hsub]; ring
      rw [hadd, hprev]
      push_cast
      simp only [map_add, map_one, map_ofNat]
      ring

/-- Invariant of `kurkovInner`: starting from a vector `v` matching `q35` at step `i`,
running `kurkovInner m i rem A v` produces `q35` at step `i + 1` on `j ∈ [m - rem, m)`
and leaves indices `< m - rem` untouched. -/
private lemma q44 (m i : ℕ) :
    ∀ (rem : ℕ) (_hrem : rem ≤ m - (i + 1)) (A : q0) (v : ℕ → q0),
      (∀ k, m - rem ≤ k → k < m → v k = PowerSeries.coeff i (q35 (k - i))) →
      A = ∑ r ∈ Finset.range (m - rem - i), PowerSeries.coeff i (q35 r) →
      (∀ k, k < m - rem → kurkovInner m i rem A v k = v k) ∧
      (∀ k, m - rem ≤ k → k < m →
        kurkovInner m i rem A v k = PowerSeries.coeff (i + 1) (q35 (k - (i + 1))))
  | 0, _, _, v, _, _ => by
      simp only [kurkovInner, Nat.sub_zero]
      exact ⟨fun _ _ => trivial, fun k hk1 hk2 => by omega⟩
  | rem + 1, _hrem, A, v, hv, hA => by
      simp only [kurkovInner]
      set j := m - (rem + 1)
      set A' := A + v j
      set vj' := (Polynomial.C (((j - i : ℕ) : ℚ) - 1) + Polynomial.X) * v j + A'
      have hj_gt : i < j := by omega
      have hj_lt : j < m := by omega
      have hmj : m - rem = j + 1 := by omega
      have hA' : A' = ∑ r ∈ Finset.range (m - rem - i), PowerSeries.coeff i (q35 r) := by
        have hlen : m - rem - i = (j - i) + 1 := by omega
        rw [hlen, Finset.sum_range_succ, ← hA]
        have hvj : v j = PowerSeries.coeff i (q35 (j - i)) := hv j (le_refl j) hj_lt
        rw [← hvj]
      have hv' : ∀ k, m - rem ≤ k → k < m →
          Function.update v j vj' k = PowerSeries.coeff i (q35 (k - i)) := by
        intro k hk1 hk2
        have hne : k ≠ j := by omega
        rw [Function.update_of_ne hne]
        exact hv k (by omega) hk2
      have ih := q44 m i rem (by omega) A' (Function.update v j vj') hv' hA'
      refine ⟨?_, ?_⟩
      · intro k hk
        have hne : k ≠ j := by omega
        rw [ih.1 k (by omega), Function.update_of_ne hne]
      · intro k hk1 hk2
        by_cases hkj : k = j
        · subst hkj
          rw [ih.1 j (by omega), Function.update_self]
          set d := j - (i + 1)
          have hji : j - i = d + 1 := by omega
          have hlen2 : m - rem - i = d + 2 := by omega
          have hvj : v j = PowerSeries.coeff i (q35 (d + 1)) := by
            rw [← hji]; exact hv j (le_refl j) hj_lt
          rw [q43 i d]
          simp only [vj']
          rw [hA', hlen2, hvj, hji]
          push_cast
          simp only [map_sub, map_add, map_one]
          ring
        · exact ih.2 k (by omega) hk2

/-- Invariant of `kurkovOuter`: after `t` outer steps (from `i = 0` to `t - 1`),
for `k < t`, `v k = coeff k (q35 0)`, and for `t ≤ k < m`, `v k = coeff t (q35 (k - t))`. -/
private lemma q45 (m : ℕ) (hm : 1 < m) :
    ∀ (steps : ℕ) (_hsteps : steps ≤ m - 1) (v : ℕ → q0),
      let t := (m - 1) - steps
      (∀ k, k < t → v k = PowerSeries.coeff k (q35 0)) →
      (∀ k, t ≤ k → k < m → v k = PowerSeries.coeff t (q35 (k - t))) →
      ∀ k, k < m → kurkovOuter m steps v k = PowerSeries.coeff k (q35 0)
  | 0, _, v, hv1, hv2, k, hk => by
      simp only [kurkovOuter]
      by_cases hkt : k < m - 1
      · exact hv1 k (by omega)
      · have hkeq : k = m - 1 := by omega
        subst hkeq
        simpa using hv2 (m - 1) (by omega) hk
  | steps + 1, _hsteps, v, hv1, hv2, k, hk => by
      simp only [kurkovOuter]
      set t := (m - 1) - (steps + 1)
      have ht_lt : t < m - 1 := by omega
      have hrem_eq : m - (m - (t + 1)) = t + 1 := by omega
      have hA : v t = ∑ r ∈ Finset.range (m - (m - (t + 1)) - t), PowerSeries.coeff t (q35 r) := by
        rw [hrem_eq, Nat.add_sub_cancel_left, Finset.sum_range_one]
        simpa using hv2 t (le_refl t) (by omega)
      have hv_inner : ∀ k', m - (m - (t + 1)) ≤ k' → k' < m →
          v k' = PowerSeries.coeff t (q35 (k' - t)) := by
        intro k' hk1 hk2
        exact hv2 k' (by omega) hk2
      have hspec := q44 m t (m - (t + 1)) (le_refl _) (v t) v hv_inner hA
      have ht_next : (m - 1) - steps = t + 1 := by omega
      apply q45 m hm steps (by omega) (kurkovInner m t (m - (t + 1)) (v t) v)
      · intro k' hk'
        rw [ht_next] at hk'
        by_cases hlt : k' < t
        · rw [hspec.1 k' (by omega)]
          exact hv1 k' hlt
        · have heq : k' = t := by omega
          subst heq
          rw [hspec.1 t (by omega)]
          simpa using hv2 t (le_refl t) (by omega)
      · intro k' hk1 hk2
        rw [ht_next] at hk1 ⊢
        exact hspec.2 k' (by omega) hk2
      · exact hk

/-- Proof of Conjecture 3: `a111184Poly n = X * kurkovVec m (n - 1)` for `0 < n ≤ m`. -/
private lemma q46 (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) :
    a111184Poly n = Polynomial.X * kurkovVec m (n - 1) := by
  rw [q38 hn]
  congr 1
  unfold kurkovVec
  by_cases hm1 : m ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [hm1, q36]
  · simp only [hm1, ↓reduceIte]
    have hm : 1 < m := by omega
    have h := q45 m hm (m - 1) (le_refl _) (fun _ => 1)
      (fun k hk => by omega)
      (fun k _ _ => by simp [q36])
      (n - 1) (by omega)
    exact h.symm

/-- Evaluation of `a111184Poly n` at `q : ℚ` as `∑_{k=1}^n T(n, k) q^k`. -/
private lemma q47 (n : ℕ) (hn : 0 < n) (q : ℚ) :
    (a111184Poly n).eval q = q * ∑ k ∈ Finset.Icc 1 n, a111184 n k * q ^ (k - 1) := by
  have hdeg : (a111184Poly n).natDegree ≤ n := by
    have hvan_lt : ∀ m' j', m' < j' → deltaDyck m' j' = 0 := by
      intro m'
      induction m' with
      | zero =>
          intro j' hj'
          cases j' with
          | zero => omega
          | succ j' => rfl
      | succ m' ihm' =>
          intro j' hj'
          simp only [deltaDyck]
          have h1 : (if j' = 0 then 0 else deltaDyck m' (j' - 1)) = 0 := by
            split_ifs with hz
            · rfl
            · exact ihm' (j' - 1) (by omega)
          have h2 : deltaDyck m' (j' + 1) = 0 := ihm' (j' + 1) (by omega)
          rw [h1, h2, mul_zero, add_zero]
    have hdeg_dyck : ∀ m k, (deltaDyck m k).natDegree ≤ (m - k) / 2 := by
      intro m
      induction m with
      | zero =>
          intro k
          cases k <;> simp [deltaDyck]
      | succ m ih =>
          intro k
          simp only [deltaDyck]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · split_ifs with hk
            · simp
            · exact le_trans (ih (k - 1)) (by omega)
          · by_cases hlt : m < k + 1
            · rw [hvan_lt m (k + 1) hlt, mul_zero]; simp
            · refine le_trans (Polynomial.natDegree_mul_le) ?_
              have hdc : (deltaC k).natDegree ≤ if k % 2 = 0 then 1 else 0 := by
                unfold deltaC
                split_ifs
                · exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
                · simp
              have hih := ih (k + 1)
              by_cases hk : k % 2 = 0
              · simp only [hk, ↓reduceIte] at hdc
                omega
              · simp only [hk, ↓reduceIte] at hdc
                omega
    simpa [a111184Poly] using hdeg_dyck (2 * n) 0
  have hzero : (a111184Poly n).coeff 0 = 0 := by
    rw [q38 hn, Polynomial.coeff_X_mul_zero]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [Finset.sum_range_succ', hzero, pow_zero, mul_one, add_zero, Finset.mul_sum]
  rw [show Finset.Icc 1 n = (Finset.range n).image (· + 1) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega]
  rw [Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [a111184, Nat.add_sub_cancel]
  ring

/-- `q17` satisfies `X * t * Z_0 = t * W0'`, i.e., `q14 1 = q17 + t * W0'`. -/
private lemma q48 :
    q14 1 = q17 + PowerSeries.X * PowerSeries.derivative q0 q17 := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      simp [q19, q17, risingFact]
  | succ n =>
      rw [q19, map_add, q17, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      push_cast
      ring

/-- Evaluation ring homomorphism `PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ` at `X = q`. -/
private noncomputable def q49 (q : ℚ) : q1 →+* PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom q)

private lemma q50 (q : ℚ) : q49 q q17 = risingSeries q := by
  apply PowerSeries.ext; intro n
  simp only [q49, PowerSeries.coeff_map, q17, risingSeries, PowerSeries.coeff_mk,
    Polynomial.coe_evalRingHom]
  have h := q3 (Polynomial.evalRingHom q) Polynomial.X n
  simpa using h

private lemma q51 (q : ℚ) (f : q1) :
    q49 q (PowerSeries.derivative q0 f) = PowerSeries.derivative ℚ (q49 q f) := by
  apply PowerSeries.ext; intro n
  simp [q49, PowerSeries.coeff_map, PowerSeries.coeff_derivative]

private lemma q52 (q : ℚ) : q49 q q21 = (risingSeries q)⁻¹ := by
  have hmul : q49 q q21 * risingSeries q = 1 := by
    rw [← q50 q, ← map_mul, q22, map_one]
  have hunit : IsUnit (risingSeries q) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff (risingSeries q) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, risingSeries, PowerSeries.coeff_mk, risingFact]
    rw [this]; exact isUnit_one
  calc
    q49 q q21 = q49 q q21 * (risingSeries q * (risingSeries q)⁻¹) := by
      have hc0 : PowerSeries.constantCoeff (risingSeries q) ≠ 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, risingSeries, PowerSeries.coeff_mk, risingFact]
        exact one_ne_zero
      rw [PowerSeries.mul_inv_cancel _ hc0, mul_one]
    _ = (q49 q q21 * risingSeries q) * (risingSeries q)⁻¹ := by ring
    _ = (risingSeries q)⁻¹ := by rw [hmul, one_mul]

/-- Proof of Conjecture 1: `∑_{k=1}^n T(n, k) q^(k-1) = a111528 q n` for `n > 0`, `q : ℕ`. -/
private lemma q53 (n : ℕ) (hn : 0 < n) (q : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, a111184 n k * (q : ℚ) ^ (k - 1) = a111528 q n := by
  unfold a111528
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte, Nat.cast_zero]
    have hsum : ∑ k ∈ Finset.Icc 1 n, a111184 n k * (0 : ℚ) ^ (k - 1) = a111184 n 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k hk hne
        have hk2 : 1 ≤ k - 1 := by simp only [Finset.mem_Icc] at hk; omega
        rw [zero_pow (by omega), mul_zero]
      · intro h1; exfalso; exact h1 (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩)
    rw [hsum]
    have h1 : a111184 n 1 = (PowerSeries.coeff (n - 1) (q35 0)).eval 0 := by
      rw [a111184, q38 hn, Polynomial.coeff_X_mul,
          Polynomial.coeff_zero_eq_eval_zero]
    rw [h1]
    have hW0_eval0 : q49 0 q17 = 1 := by
      apply PowerSeries.ext; intro m
      rw [q50, risingSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      cases m with
      | zero => simp [risingFact]
      | succ m =>
          have : risingFact (0 : ℚ) (m + 1) = 0 := by
            rw [← q4 (0 : ℚ) m, zero_mul]
          simp [this]
    have hinv0 : q49 0 q21 = 1 := by
      have h := congr_arg (q49 0) q22
      rw [map_mul, map_one, hW0_eval0, mul_one] at h
      exact h
    have hS0 : q49 0 (q35 0) = q49 0 (q32 0) := by
      rw [q35, map_mul, hinv0, mul_one]
    have hcoeff := congr_arg (PowerSeries.coeff (n - 1)) hS0
    simp only [q49, PowerSeries.coeff_map, Polynomial.coe_evalRingHom] at hcoeff
    rw [hcoeff, q33]
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast]
    have hrf := q3 (Polynomial.evalRingHom (0 : ℚ))
      (Polynomial.X + Polynomial.C ((0 + 1 : ℕ) : ℚ)) (n - 1)
    simp only [Polynomial.coe_evalRingHom, map_add, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_one, zero_add] at hrf
    simp only [zero_add, Nat.cast_one]
    rw [hrf, q6]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    simp only [Nat.factorial_succ]
    push_cast
    ring
  · simp only [hq, ↓reduceIte]
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hev := q47 n hn (q : ℚ)
    have hrat : (a111184Poly n).eval (q : ℚ) =
        PowerSeries.coeff n (q49 (q : ℚ) (q25 0)) := by
      rw [q31]
      simp [q49, PowerSeries.coeff_map]
    have hratio_eval : q49 (q : ℚ) (q25 0) =
        1 + (PowerSeries.X * PowerSeries.derivative ℚ (risingSeries (q : ℚ))) *
          (risingSeries (q : ℚ))⁻¹ := by
      rw [q25, q48, add_mul, q23, map_add, map_one,
          map_mul, map_mul, q51, q50, q52]
      simp [q49]
    rw [hratio_eval, map_add, PowerSeries.coeff_one] at hrat
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    simp only [hn0, ↓reduceIte, zero_add] at hrat
    rw [hrat] at hev
    exact eq_div_of_mul_eq hq_ne (by linarith)

/-- Exact second-order linear ODE for `risingSeries a`:
`W' = a * W + (a + 2) * t * W' + t^2 * W''`. -/
private lemma q54 (a : ℚ) :
    PowerSeries.derivative ℚ (risingSeries a) =
      PowerSeries.C a * risingSeries a +
      PowerSeries.C (a + 2) * PowerSeries.X * PowerSeries.derivative ℚ (risingSeries a) +
      PowerSeries.X * PowerSeries.X *
        PowerSeries.derivative ℚ (PowerSeries.derivative ℚ (risingSeries a)) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [PowerSeries.coeff_derivative, risingSeries, PowerSeries.coeff_mk, map_add, map_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc (PowerSeries.C (a + 2)),
          PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero,
          mul_assoc PowerSeries.X, PowerSeries.coeff_zero_X_mul, add_zero]
      simp [risingFact]
  | succ n =>
      rw [PowerSeries.coeff_derivative, risingSeries, PowerSeries.coeff_mk]
      rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      rw [mul_assoc (PowerSeries.C (a + 2)), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      rw [mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul]
      cases n with
      | zero =>
          simp only [PowerSeries.coeff_zero_X_mul, risingFact]
          push_cast; ring
      | succ n =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
              PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
          simp only [risingFact]
          push_cast
          ring

/-- Riccati ODE for `F_a = 1 + t * W_a' * W_a⁻¹`:
`F_a - 1 = (a - 1) * t * F_a + t * F_a^2 + t^2 * F_a'`. -/
private lemma q55 (a : ℚ) :
    let W := risingSeries a
    let F := 1 + PowerSeries.X * PowerSeries.derivative ℚ W * W⁻¹
    F - 1 = PowerSeries.C (a - 1) * PowerSeries.X * F +
      PowerSeries.X * (F * F) + PowerSeries.X * PowerSeries.X * PowerSeries.derivative ℚ F := by
  intro W F
  have hcW : PowerSeries.constantCoeff W = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [W]
    rw [risingSeries, PowerSeries.coeff_mk, risingFact]
  have hW_inv : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel W (by rw [hcW]; exact one_ne_zero)
  have hinv_W : W⁻¹ * W = 1 := by rw [mul_comm]; exact hW_inv
  have hFW : F * W = W + PowerSeries.X * PowerSeries.derivative ℚ W := by
    simp only [F, add_mul, one_mul, mul_assoc, hinv_W, mul_one]
  have hdFW := congr_arg (PowerSeries.derivative ℚ) hFW
  simp only [Derivation.leibniz, map_add, PowerSeries.derivative_X, smul_eq_mul] at hdFW
  have hode := q54 a
  have hW_ne : IsUnit W := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcW]
    exact isUnit_one
  apply hW_ne.mul_right_cancel
  apply hW_ne.mul_right_cancel
  set W' := PowerSeries.derivative ℚ W
  set W'' := PowerSeries.derivative ℚ W'
  set F' := PowerSeries.derivative ℚ F
  have hFW' : F * W = W + PowerSeries.X * W' := hFW
  have hWF' : W * F' = W' + W' + PowerSeries.X * W'' - F * W' := by
    have : W' * F + W * F' = W' + (PowerSeries.X * W'' + W') := by
      simpa [mul_comm] using hdFW
    linear_combination this
  have hC1 : PowerSeries.C (a - 1) = PowerSeries.C a - 1 := by rw [map_sub, map_one]
  have hC2 : PowerSeries.C (a + 2) = PowerSeries.C a + 2 := by
    have h2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]; ring
    rw [map_add, h2]
  rw [hC2] at hode
  rw [hC1]
  have hode' : W' = PowerSeries.C a * W + (PowerSeries.C a + 2) * PowerSeries.X * W' +
      PowerSeries.X * PowerSeries.X * W'' := hode
  linear_combination
    W * PowerSeries.X * hode'
    - PowerSeries.X * PowerSeries.X * W * hWF'
    - (PowerSeries.C a - 1) * PowerSeries.X * W * hFW'
    - PowerSeries.X * (F * W + W + PowerSeries.X * W') * hFW'
    - PowerSeries.X * PowerSeries.X * W' * hFW'
    + W * hFW'
    + 2 * PowerSeries.X ^ 3 * W' ^ 2 * hinv_W

/-- Proof of Conjecture 2: for `q > 0`, `(1 + t + q * t * S)' = (1 + t + q * t * S) * L'`. -/
private lemma q56 (q : ℚ) (hq : 0 < q) :
    let S : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else kurkovR k q
    let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else kurkovR k q / (k : ℚ)
    let G : PowerSeries ℚ := 1 + PowerSeries.X + PowerSeries.C q * PowerSeries.X * S
    PowerSeries.derivative ℚ G = G * PowerSeries.derivative ℚ L := by
  intro S L G
  have hq_ne : q ≠ 0 := ne_of_gt hq
  -- First, relate `S` to `F_a = 1 + t * W_a' * W_a⁻¹` at `a = -1/q` with scaling `t ↦ q * t`!
  set a : ℚ := -1 / q
  have hqa : q * a = -1 := by simp only [a]; field_simp
  set W := risingSeries a
  set F := 1 + PowerSeries.X * PowerSeries.derivative ℚ W * W⁻¹
  -- Note: for `n ≥ 1`, `coeff n F = (a111184Poly n).eval a = a * ∑_{k=1}^n T(n,k) a^(k-1)`.
  have hF_coeff : ∀ n : ℕ, 0 < n → PowerSeries.coeff n F = a * (kurkovR n q / q ^ (n - 1)) := by
    intro n hn
    have hev := q47 n hn a
    have hrat : (a111184Poly n).eval a = PowerSeries.coeff n F := by
      have h1 : (a111184Poly n).eval a = PowerSeries.coeff n (q49 a (q25 0)) := by
        rw [q31]; simp [q49, PowerSeries.coeff_map]
      rw [h1, q25, q48, add_mul, q23, map_add, map_one,
          map_mul, map_mul, q51, q50, q52]
      simp [q49, F, W]
    rw [← hrat, hev, kurkovR]
    have hqp : q ^ (n - 1) ≠ 0 := pow_ne_zero _ hq_ne
    rw [mul_div_cancel_left₀ _ hqp]
  -- Hence `coeff n S = - q^n * coeff n F` for all `n ≥ 1`, and `0` for `n = 0`!
  have hS_coeff : ∀ n : ℕ, PowerSeries.coeff n S =
      if n = 0 then 0 else -(q ^ n) * PowerSeries.coeff n F := by
    intro n
    simp only [S, PowerSeries.coeff_mk]
    split_ifs with hn
    · rfl
    · rw [hF_coeff n (Nat.pos_of_ne_zero hn)]
      have hqn : q ^ n = q * q ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [pow_succ']
      have hqp : q ^ (n - 1) ≠ 0 := pow_ne_zero _ hq_ne
      rw [hqn]
      calc
        kurkovR n q = -(-1) * kurkovR n q := by ring
        _ = -(q * a) * kurkovR n q := by rw [hqa]
        _ = -(q * q ^ (n - 1)) * (a * (kurkovR n q / q ^ (n - 1))) := by
            field_simp [hqp]
  -- Also `PowerSeries.X * L' = S`!
  have hXL' : PowerSeries.X * PowerSeries.derivative ℚ L = S := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
        simp [S, PowerSeries.coeff_zero_X_mul]
    | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        simp only [L, S, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hn1]
        push_cast; ring
  -- So it suffices to prove `X * G' = G * S` (since multiplying by `X` is injective on `PowerSeries ℚ`)!
  have hXG' : PowerSeries.X * PowerSeries.derivative ℚ G = G * S := by
    have hric : F - 1 = PowerSeries.C (a - 1) * PowerSeries.X * F +
        PowerSeries.X * (F * F) + PowerSeries.X * PowerSeries.X * PowerSeries.derivative ℚ F :=
      q55 a
    have hF0 : PowerSeries.coeff 0 F = 1 := by
      simp [F, mul_assoc]
    set Fq : PowerSeries ℚ := PowerSeries.mk fun k => q ^ k * PowerSeries.coeff k F
    have hS_eq_Fq : S = 1 - Fq := by
      apply PowerSeries.ext; intro k
      rw [hS_coeff k, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
      split_ifs with hk
      · subst hk; simp [hF0]
      · ring
    have hFq_mul : ∀ n : ℕ, PowerSeries.coeff n (Fq * Fq) = q ^ n * PowerSeries.coeff n (F * F) := by
      intro n
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hadd : p.1 + p.2 = n := by simpa using hp
      rw [← hadd, pow_add]; ring
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
        rw [PowerSeries.coeff_zero_X_mul, q2]
        simp [S]
    | succ n =>
        have hric_n := congr_arg (PowerSeries.coeff (n + 1)) hric
        rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero] at hric_n
        conv_rhs at hric_n =>
          rw [map_add, map_add, mul_assoc (PowerSeries.C (a - 1)), PowerSeries.coeff_C_mul,
              PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
              mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul]
        have hlhs : PowerSeries.coeff (n + 1) (PowerSeries.X * PowerSeries.derivative ℚ G) =
            ((n + 1 : ℕ) : ℚ) * (if n = 0 then 1 else 0) +
              ((n + 1 : ℕ) : ℚ) * q * PowerSeries.coeff n S := by
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          simp only [G, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
            PowerSeries.coeff_X, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
          have h1 : (if n + 1 = 1 then (1 : ℚ) else 0) = if n = 0 then 1 else 0 := by
            by_cases hn0 : n = 0 <;> simp [hn0]
          rw [h1]; push_cast; ring
        have hrhs : PowerSeries.coeff (n + 1) (G * S) =
            PowerSeries.coeff (n + 1) S + PowerSeries.coeff n S +
              q * PowerSeries.coeff n (S * S) := by
          have hGS : G * S = S + PowerSeries.X * S + PowerSeries.C q * (PowerSeries.X * (S * S)) := by
            simp only [G]; ring
          rw [hGS, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_succ_X_mul]
        rw [hlhs, hrhs]
        have hSS : PowerSeries.coeff n (S * S) =
            q ^ n * (PowerSeries.coeff n (F * F) - 2 * PowerSeries.coeff n F +
              if n = 0 then 1 else 0) := by
          have hsq : S * S = 1 - PowerSeries.C 2 * Fq + Fq * Fq := by
            rw [hS_eq_Fq]
            have h2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := by
              rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]; ring
            rw [h2]; ring
          rw [hsq, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_mk, hFq_mul n]
          split_ifs with hn0
          · subst hn0; simp; ring
          · ring
        rw [hSS, hS_coeff (n + 1), hS_coeff n]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        cases n with
        | zero =>
            rw [PowerSeries.coeff_zero_X_mul, q2, hF0] at hric_n
            simp only [↓reduceIte, pow_zero, mul_zero, add_zero, one_mul,
              q2, hF0] at hric_n ⊢
            rw [hric_n]
            simp only [a]
            field_simp [hq_ne]
            ring
        | succ n =>
            rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hric_n
            simp only [Nat.succ_ne_zero, ↓reduceIte] at hric_n ⊢
            rw [hric_n]
            have hqn : q ^ (n + 2) = q * q ^ (n + 1) := by ring
            rw [hqn]
            simp only [a]
            push_cast
            field_simp [hq_ne]
            ring
  -- Cancel `PowerSeries.X` from `X * G' = G * S = X * (G * L')`!
  apply PowerSeries.ext; intro n
  have h := congr_arg (PowerSeries.coeff (n + 1)) hXG'
  rw [PowerSeries.coeff_succ_X_mul] at h
  have h2 : G * S = PowerSeries.X * (G * PowerSeries.derivative ℚ L) := by
    rw [← hXL']; ring
  rw [h2, PowerSeries.coeff_succ_X_mul] at h
  exact h

theorem q57 :
    (∀ n : ℕ, 0 < n → ∀ q : ℕ,
      ∑ k ∈ Finset.Icc 1 n, a111184 n k * (q : ℚ) ^ (k - 1) = a111528 q n) ∧
    (∀ q : ℚ, 0 < q →
      let S : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else kurkovR k q
      let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else kurkovR k q / (k : ℚ)
      let G : PowerSeries ℚ := 1 + PowerSeries.X + PowerSeries.C q * PowerSeries.X * S
      PowerSeries.derivative ℚ G = G * PowerSeries.derivative ℚ L) ∧
    (∀ n m : ℕ, 0 < n → n ≤ m →
      a111184Poly n = Polynomial.X * kurkovVec m (n - 1)) :=
  ⟨q53, q56, q46⟩

end OMA.S_oeis_a111184

theorem OMA.solution : type_of% @OMA.S_oeis_a111184.main :=
  OMA.S_oeis_a111184.q57
