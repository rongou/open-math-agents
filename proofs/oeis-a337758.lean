import OMAStatements.S_oeis_a337758

-- Problem: A337758, parity and residue two modulo four.
-- Source: https://oeis.org/A337758
-- Statement credit: @RiverMint78.
-- The prior public PLAN suggested a direct modulo-four q5 and an integral
-- differentiated recurrence for odd degrees. The full q5, its coefficient
-- identities, q42 proof, and binary-support classification are supplied here.
-- The Catalan residue ingredient is classical: Eu, Liu and Yeh, Catalan and
-- Motzkin numbers modulo 4 and 8, European J. Combinatorics 29 (2008), 1449-1466,
-- doi:10.1016/j.ejc.2007.06.019. The related A338328 proof PR30505 uses it too.
-- Its full Lean code was not used in constructing this proof.

-- Component: A337758Defs

noncomputable section

namespace A337758Proof

open PowerSeries

abbrev q1 := ZMod 4

def q12 : PowerSeries ℤ := X * map (Nat.castRingHom ℤ) catalanSeries

theorem q21 : constantCoeff q12 = 0 := by
  simp [q12]

theorem q23 : q12 = X + q12 ^ 2 := by
  have h := congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  unfold q12
  calc
    X * map (Nat.castRingHom ℤ) catalanSeries =
        X * ((map (Nat.castRingHom ℤ) catalanSeries)^2 * X + 1) := by rw [h]
    _ = _ := by ring

def q2 : PowerSeries q1 := map (Int.castRingHom q1) q12

theorem q47 : constantCoeff q2 = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [q2, coeff_map, q21]

theorem q48 : q2 = X + q2 ^ 2 := by
  have h := congrArg (map (Int.castRingHom q1)) q23
  simpa [q2] using h

def q4 : PowerSeries q1 := expand 2 (by decide) q2

def q5 : PowerSeries q1 := X + 2 * X ^ 2 + q4

theorem q96 : constantCoeff q4 = 0 := by
  simp [q4, q47]

theorem q45 : q4 = X ^ 2 + q4 ^ 2 := by
  have h := congrArg (expand 2 (by decide) (R := q1)) q48
  simpa [q4] using h

theorem q97 : constantCoeff q5 = 0 := by
  simp [q5, q96]

end A337758Proof

-- Component: A337758Jets

noncomputable section

namespace A337758Proof

open PowerSeries Finset

section Jets

variable {R : Type*} [CommRing R]

def q14 (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ j < n, coeff j f = coeff j g

theorem q18 (n : ℕ) (f g : PowerSeries R)
    (hf : ∀ j < n, coeff j f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (n, 0)]
  · simp
  · intro p hp hne
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.1 < n := by grind
    rw [hf p.1 hlt, zero_mul]
  · simp

theorem q101 {n : ℕ} {f g u v : PowerSeries R}
    (hf : q14 n f g) (hu : q14 n u v) : q14 n (f * u) (g * v) := by
  intro j hj
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hu p.2 (by omega)]

theorem q44 {n : ℕ} {f g : PowerSeries R} (h : q14 n f g) (m : ℕ) :
    q14 n (f ^ m) (g ^ m) := by
  induction m with
  | zero => intro j hj; rfl
  | succ m ih => simpa only [pow_succ] using q101 ih h

theorem q61 {n : ℕ} (m : ℕ) {f g : PowerSeries R}
    (h : q14 n f g) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    coeff n (f ^ m) - coeff n (g ^ m) = (m : R) * (coeff n f - coeff n g) := by
  rw [← map_sub, ← (Commute.all f g).mul_geom_sum₂ m]
  rw [q18 n (f - g)]
  · simp only [map_sub, map_sum, map_mul, map_pow, hf, hg, one_pow, mul_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  · intro j hj
    simp [h j hj]

theorem q50 {n : ℕ} (hn : 0 < n) (m : ℕ)
    {f g : PowerSeries R} (h : q14 n f g) (hg : constantCoeff g = 1) :
    coeff (n - 1) (f ^ m * derivative R f) -
        coeff (n - 1) (g ^ m * derivative R g) =
      (coeff n f - coeff n g) * (n : R) := by
  have hncast : ((n - 1 : ℕ) : R) + 1 = (n : R) := by aesop
  have he : f ^ m * derivative R f - g ^ m * derivative R g =
      (f ^ m - g ^ m) * derivative R f +
        (derivative R f - derivative R g) * g ^ m := by ring
  rw [← map_sub, he, map_add]
  have hfirst : coeff (n - 1) ((f ^ m - g ^ m) * derivative R f) = 0 := by
    rw [q18]
    · simp [q44 h m (n - 1) (by omega)]
    · intro j hj
      simp [q44 h m j (by omega)]
  rw [hfirst, zero_add, q18]
  · simp only [map_sub, coeff_derivative, show n - 1 + 1 = n by omega,
      map_pow, hg, one_pow, mul_one, hncast]
    ring
  · intro j hj
    simp [coeff_derivative, h (j + 1) (by omega)]

theorem q82 (f : R →+* q1) (A : PowerSeries R) :
    derivative q1 (map f A) = map f (derivative R A) := by
  ext n
  simp [coeff_derivative, coeff_map]

end Jets

def q3 {R : Type*} [CommRing R] (A : PowerSeries R) (n : ℕ) : PowerSeries R :=
  1 + (n : PowerSeries R) * X + (n : PowerSeries R) * X ^ 2 - A

theorem q26 {R : Type*} [CommRing R] (A : PowerSeries R) (n : ℕ)
    (hA : constantCoeff A = 0) : constantCoeff (q3 A n) = 1 := by
  simp [q3, hA]

theorem q98 {R : Type*} [CommRing R] {A B : PowerSeries R} {n : ℕ}
    (h : q14 n A B) : q14 n (q3 A n) (q3 B n) := by
  intro j hj
  simp [q3, h j hj]

theorem q33 {R : Type*} [CommRing R] (A B : PowerSeries R)
    (n j : ℕ) : coeff j (q3 A n) - coeff j (q3 B n) =
      -(coeff j A - coeff j B) := by
  simp only [q3, map_sub]
  ring

theorem q62 (A : PowerSeries ℤ)
    (hA : OMA.S_oeis_a337758.IsGeneratingSeries A) (n : ℕ) (hn : 0 < n) :
    coeff (n - 1) (q3 A n ^ n * derivative ℤ (q3 A n)) = 0 := by
  have hncast : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
  have hd : coeff (n - 1) (derivative ℤ (q3 A n ^ (n + 1))) = 0 := by
    rw [coeff_derivative, show n - 1 + 1 = n by omega]
    rw [hncast]
    change coeff n ((1 + (n : PowerSeries ℤ) * X + (n : PowerSeries ℤ) * X ^ 2 - A) ^
      (n + 1)) * (n : ℤ) = 0
    rw [hA.2 n hn, zero_mul]
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc] at hd
  have he : coeff (n - 1) (((n + 1 : ℕ) : PowerSeries ℤ) * (q3 A n ^ n * derivative ℤ (q3 A n))) =
      ((n + 1 : ℕ) : ℤ) * coeff (n - 1) (q3 A n ^ n * derivative ℤ (q3 A n)) := by
    rw [show (((n + 1 : ℕ) : PowerSeries ℤ)) = C (((n + 1 : ℕ) : ℤ)) by simp,
      coeff_C_mul]
  rw [he] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by positivity)

end A337758Proof

-- Component: A337758Unique

noncomputable section

namespace A337758Proof

open PowerSeries

theorem q39 {n : ℕ} (hn : Odd n) (a : q1)
    (h : (n : q1) * a = 0) : a = 0 := by
  have hu : IsUnit (n : q1) := by
    rw [ZMod.isUnit_iff_coprime]
    change n.Coprime (2 ^ 2)
    exact hn.coprime_two_right.pow_right 2
  exact hu.mul_left_cancel (by simpa using h)

theorem q42 (A B : PowerSeries q1)
    (hA0 : constantCoeff A = 0) (hB0 : constantCoeff B = 0)
    (hAe : ∀ n : ℕ, 0 < n → Even n → coeff n (q3 A n ^ (n + 1)) = 0)
    (hBe : ∀ n : ℕ, 0 < n → Even n → coeff n (q3 B n ^ (n + 1)) = 0)
    (hAo : ∀ n : ℕ, 0 < n → Odd n →
      coeff (n - 1) (q3 A n ^ n * derivative q1 (q3 A n)) = 0)
    (hBo : ∀ n : ℕ, 0 < n → Odd n →
      coeff (n - 1) (q3 B n ^ n * derivative q1 (q3 B n)) = 0) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · aesop
    have hnpos : 0 < n := by omega
    have hj : q14 n (q3 A n) (q3 B n) := q98 ih
    rcases Nat.even_or_odd n with he | ho
    · have h := q61 (n + 1) hj
        (q26 A n hA0) (q26 B n hB0)
      rw [hAe n hnpos he, hBe n hnpos he, sub_self, q33] at h
      have hz := q39 (he.add_odd odd_one)
        (-(coeff n A - coeff n B)) h.symm
      exact sub_eq_zero.mp (neg_eq_zero.mp hz)
    · have h := q50 hnpos n hj (q26 B n hB0)
      rw [hAo n hnpos ho, hBo n hnpos ho, sub_self, q33] at h
      have hz := q39 ho (-(coeff n A - coeff n B)) (by simpa [mul_comm] using h.symm)
      exact sub_eq_zero.mp (neg_eq_zero.mp hz)

theorem q57 (A : PowerSeries ℤ)
    (hA : OMA.S_oeis_a337758.IsGeneratingSeries A) (n : ℕ) (hn : 0 < n) :
    coeff n (q3 (map (Int.castRingHom q1) A) n ^ (n + 1)) = 0 := by
  have h := congrArg (Int.castRingHom q1) (hA.2 n hn)
  simpa only [← coeff_map, map_pow, q3, map_sub, map_add, map_one, map_mul,
    map_natCast, map_X, map_zero] using h

theorem q63 (A : PowerSeries ℤ)
    (hA : OMA.S_oeis_a337758.IsGeneratingSeries A) (n : ℕ) (hn : 0 < n) :
    coeff (n - 1) (q3 (map (Int.castRingHom q1) A) n ^ n *
      derivative q1 (q3 (map (Int.castRingHom q1) A) n)) = 0 := by
  have h := congrArg (Int.castRingHom q1) (q62 A hA n hn)
  have hb : map (Int.castRingHom q1) (q3 A n) = q3 (map (Int.castRingHom q1) A) n := by
    simp [q3]
  simpa only [← coeff_map, map_mul, map_pow, ← q82, hb, map_zero] using h

theorem q54
    (hBe : ∀ n : ℕ, 0 < n → Even n → coeff n (q3 q5 n ^ (n + 1)) = 0)
    (hBo : ∀ n : ℕ, 0 < n → Odd n →
      coeff (n - 1) (q3 q5 n ^ n * derivative q1 (q3 q5 n)) = 0)
    (A : PowerSeries ℤ) (hA : OMA.S_oeis_a337758.IsGeneratingSeries A) :
    map (Int.castRingHom q1) A = q5 := by
  apply q42 _ _ _ q97
    (fun n hn _ => q57 A hA n hn) hBe
    (fun n hn _ => q63 A hA n hn) hBo
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hA.1]
  rfl

end A337758Proof

-- Component: A337758Char4

namespace A337758Proof

open PowerSeries

lemma q24 : (4 : PowerSeries q1) = 0 := by
  have h := congrArg (C : q1 →+* PowerSeries q1) (show (4 : q1) = 0 by decide)
  simpa only [map_ofNat, map_zero] using h

def q16 : q1 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

lemma q83 (a b : q1) : q16 a = q16 b ↔ (2 : q1) * a = 2 * b := by
  have h : ∀ a b : q1, q16 a = q16 b ↔ (2 : q1) * a = 2 * b := by decide
  grind

lemma q27 (f g : PowerSeries q1) :
    map q16 f = map q16 g ↔ (2 : PowerSeries q1) * f = 2 * g := by
  rw [PowerSeries.ext_iff, PowerSeries.ext_iff]
  have h2 : (2 : PowerSeries q1) = C (2 : q1) := by tauto
  simp only [coeff_map, h2, coeff_C_mul, q83]

lemma q84 (f : PowerSeries (ZMod 2)) :
    f ^ 2 = expand 2 (by decide) f := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by simp
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2)
    2 (by decide) (f := f)
  simpa only [hf, MvPowerSeries.map_id, PowerSeries.expand, RingHom.id_apply] using h.symm

lemma q30 (f : PowerSeries q1) :
    (2 : PowerSeries q1) * f ^ 2 = 2 * expand 2 (by decide) f := by
  apply (q27 _ _).mp
  rw [map_pow, map_expand, q84]

lemma q43 {f g : PowerSeries q1} (h : (2 : PowerSeries q1) * f = 2 * g)
    (n : ℕ) : (2 : PowerSeries q1) * f ^ n = 2 * g ^ n := by
  apply (q27 _ _).mp
  rw [map_pow, map_pow, (q27 _ _).mpr h]

lemma q99 (f : PowerSeries q1) :
    (2 : PowerSeries q1) * f ^ 4 = 2 * expand 4 (by decide) f := by
  calc
    2 * f ^ 4 = 2 * (f ^ 2) ^ 2 := by ring
    _ = 2 * (expand 2 (by decide) f) ^ 2 := q43 (q30 f) 2
    _ = 2 * expand 2 (by decide) (expand 2 (by decide) f) := q30 _
    _ = 2 * expand 4 (by decide) f := by rw [← expand_mul]

lemma q25 (f : PowerSeries q1) (n : ℕ) :
    coeff n ((2 : PowerSeries q1) * f) = (2 : q1) * coeff n f := by
  have h2 : (2 : PowerSeries q1) = C (2 : q1) := by tauto
  rw [h2, coeff_C_mul]

lemma q51 (f : PowerSeries q1) (n k : ℕ)
    (hn : 4 ∣ n) (hk : ¬4 ∣ k) : (2 : q1) * coeff k (f ^ n) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  rw [← q25, show 4 * m = m * 4 by omega, pow_mul, q99, q25]
  rw [coeff_expand_of_not_dvd _ _ _ hk, mul_zero]

lemma q20 (n : ℕ) :
    (n : PowerSeries q1) = ((n % 4 : ℕ) : PowerSeries q1) := by
  have h : (n : q1) = ((n % 4 : ℕ) : q1) := CharP.cast_eq_mod q1 4 n
  have := congrArg C h
  simpa only [map_natCast] using this

lemma q95 (f g : PowerSeries q1) (n : ℕ) :
    (f + 2 * g) ^ (n + 1) =
      f ^ (n + 1) + 2 * ((n : PowerSeries q1) + 1) * g * f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      push_cast
      calc
        _ = f ^ (n + 1 + 1) + 2 * ((n : PowerSeries q1) + 1 + 1) * g * f ^ (n + 1) +
            4 * (((n : PowerSeries q1) + 1) * g ^ 2 * f ^ n) := by ring
        _ = _ := by rw [q24]; ring

end A337758Proof

-- Component: A337758Catalan

namespace A337758Catalan

open PowerSeries
open scoped BigOperators

noncomputable def q9 : ℕ → PowerSeries ℤ
  | 0 => 1 + 1
  | 1 => 1
  | n + 2 => q9 (n + 1) - X * q9 n

lemma q72 (k m : ℕ) (h : k < 2 * m) :
    coeff m (q9 k) = 0 := by
  induction k using Nat.twoStepInduction generalizing m with
  | zero =>
      have hm : m ≠ 0 := by omega
      simp [q9, hm]
  | one =>
      have hm : m ≠ 0 := by omega
      simp [q9, hm]
  | more k ih ih1 =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      change coeff (m + 1) (q9 (k + 2)) = 0
      simp only [q9, map_sub]
      rw [show (X : PowerSeries ℤ) = X ^ 1 by simp, coeff_X_pow_mul]
      rw [ih1 _ (by omega), ih _ (by omega), sub_self]

lemma q64 (m : ℕ) :
    coeff m (q9 (2 * m)) = 2 * (-1 : ℤ) ^ m ∧
    coeff m (q9 (2 * m + 1)) = (2 * (m : ℤ) + 1) * (-1 : ℤ) ^ m := by
  induction m with
  | zero =>
      change coeff 0 (1 + 1 : PowerSeries ℤ) = 2 * (-1 : ℤ) ^ 0 ∧
        coeff 0 (1 : PowerSeries ℤ) = (2 * (0 : ℤ) + 1) * (-1 : ℤ) ^ 0
      simp only [map_add, coeff_zero_eq_constantCoeff, map_one]
      norm_num
  | succ m ih =>
      have he : coeff (m + 1) (q9 (2 * (m + 1))) = 2 * (-1 : ℤ) ^ (m + 1) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, q9, map_sub]
        rw [q72 _ _ (by omega)]
        rw [show (X : PowerSeries ℤ) = X ^ 1 by simp, coeff_X_pow_mul, ih.1]
        ring
      refine ⟨he, ?_⟩
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, q9, map_sub]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, he]
      rw [show (X : PowerSeries ℤ) = X ^ 1 by simp, coeff_X_pow_mul, ih.2]
      push_cast
      ring

lemma q103 (q2 : PowerSeries ℤ) (hS : q2 = X + q2 ^ 2) (k : ℕ) :
    q9 k = (1 - q2) ^ k + q2 ^ k := by
  have hprod : q2 * (1 - q2) = X := by grind
  induction k using Nat.twoStepInduction with
  | zero => simp [q9]
  | one => simp [q9]
  | more k ih ih1 =>
      rw [q9, ih, ih1, ← hprod]
      ring

lemma q76 (q2 : PowerSeries ℤ) (h0 : constantCoeff q2 = 0)
    (n k : ℕ) (h : n < k) : coeff n (q2 ^ k) = 0 := by
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero k h0)

lemma q104 (q2 : PowerSeries ℤ) (h0 : constantCoeff q2 = 0)
    (hS : q2 = X + q2 ^ 2) (m : ℕ) :
    coeff m ((1 - q2) ^ (2 * m + 1)) = (2 * (m : ℤ) + 1) * (-1 : ℤ) ^ m := by
  have h := (q64 m).2
  rw [q103 q2 hS, map_add, q76 q2 h0 _ _ (by omega), add_zero] at h
  exact h

def q11 (n : ℕ) : ℤ :=
  if 2 ∣ n then (-1) ^ (n / 2) else 0

lemma q52 (n : ℕ) :
    q11 (n + 2) = -q11 n := by
  have hdiv : 2 ∣ n + 2 ↔ 2 ∣ n := by omega
  have hquot : (n + 2) / 2 = n / 2 + 1 := by omega
  simp only [q11, hdiv, hquot]
  split_ifs <;> simp [pow_succ]

def q6 (n j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * q11 (i + j)

lemma q77 (n j : ℕ) :
    q6 (n + 1) j = q6 n j + q6 n (j + 1) := by
  simpa [q6, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    (Finset.sum_choose_succ_mul (fun i _ => q11 (i + j)) n)

lemma q19 (n j : ℕ) :
    q6 n (j + 2) = -q6 n j := by
  simp [q6, ← Nat.add_assoc, q52, Finset.sum_neg_distrib]

lemma q65 (n j : ℕ) :
    q6 (n + 4) j = -4 * q6 n j := by
  simp only [show n + 4 = (n + 3) + 1 by omega, q77]
  have h2 : q6 n (j + 1 + 1) = -q6 n j := by
    simpa [Nat.add_assoc] using q19 n j
  have h3 : q6 n (j + 1 + 1 + 1) = -q6 n (j + 1) := by
    simpa [Nat.add_assoc] using q19 n (j + 1)
  have h4 : q6 n (j + 1 + 1 + 1 + 1) = q6 n j := by simp [q19]
  rw [h2, h3, h4]
  ring

lemma q66 (n : ℕ) (hn : 4 ≤ n) :
    4 ∣ q6 n 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, q65]
  exact ⟨-q6 m 0, by ring⟩

lemma q73 (P : PowerSeries ℤ) (n c : ℕ) :
    coeff n (P * (c : PowerSeries ℤ)) = coeff n P * (c : ℤ) := by
  rw [show (c : PowerSeries ℤ) = C (c : ℤ) by simp only [map_natCast]]
  exact PowerSeries.coeff_mul_C n P (c : ℤ)

lemma q85 (q2 : PowerSeries ℤ) (h0 : constantCoeff q2 = 0)
    (hS : q2 = X + q2 ^ 2) (n k : ℕ) (hk : k ≤ n) :
    coeff n ((expand 2 (by decide) (1 - q2)) ^ (k + 1) * X ^ (n - k)) =
      ((k : ℤ) + 1) * q11 k := by
  rw [← map_pow]
  conv_lhs => arg 1; rw [show n = k + (n - k) by omega]
  rw [coeff_mul_X_pow, coeff_expand]
  by_cases h : 2 ∣ k
  · obtain ⟨m, rfl⟩ := h
    rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_right _ (by decide)]
    rw [q104 q2 h0 hS]
    simp [q11]
  · simp [h, q11]

lemma q35 (q2 : PowerSeries ℤ) (h0 : constantCoeff q2 = 0)
    (hS : q2 = X + q2 ^ 2) (n : ℕ) :
    coeff n ((1 - expand 2 (by decide) q2 + X) ^ (n + 1)) =
      ((n : ℤ) + 1) * q6 n 0 := by
  have hbase : 1 - expand 2 (by decide) q2 = expand 2 (by decide) (1 - q2) := by
    simp
  rw [hbase, add_pow, map_sum, Finset.sum_range_succ']
  have hlast : coeff n ((expand 2 (by decide) (1 - q2)) ^ 0 * X ^ (n + 1 - 0) *
      ((n + 1).choose 0 : PowerSeries ℤ)) = 0 := by simp
  rw [hlast, add_zero]
  simp only [q6, Nat.add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [q73, Nat.add_sub_add_right, q85 q2 h0 hS n k hkn]
  have hchoose : ((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ) =
      ((n : ℤ) + 1) * (n.choose k : ℤ) := by
    have h : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n k).symm
    exact_mod_cast h
  calc
    ((k : ℤ) + 1) * q11 k * ((n + 1).choose (k + 1) : ℤ) =
        (((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ)) * q11 k := by ring
    _ = ((n : ℤ) + 1) * ((n.choose k : ℤ) * q11 k) := by rw [hchoose]; ring

lemma q32 (q2 : PowerSeries ℤ) (h0 : constantCoeff q2 = 0)
    (hS : q2 = X + q2 ^ 2) (n : ℕ) (hn : 4 ≤ n) :
    4 ∣ coeff n ((1 - expand 2 (by decide) q2 + X) ^ (n + 1)) := by
  rw [q35 q2 h0 hS]
  exact dvd_mul_of_dvd_right (q66 n hn) _

lemma q58 (q2 : PowerSeries ℤ) (h0 : constantCoeff q2 = 0)
    (hS : q2 = X + q2 ^ 2) :
    coeff 2 ((1 - expand 2 (by decide) q2 + X) ^ 3) = 0 := by
  rw [show 3 = 2 + 1 by decide, q35 q2 h0 hS]
  norm_num [q6, q11, Finset.sum_range_succ]

lemma q55 (q2 : PowerSeries ℤ) :
    rescale (-1) (expand 2 (by decide) q2) = expand 2 (by decide) q2 := by
  ext n
  rw [coeff_rescale]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    simp [pow_mul]
  · simp [coeff_expand, hn]

lemma q59 (q2 : PowerSeries ℤ) (n : ℕ) :
    coeff n ((1 - expand 2 (by decide) q2 - X) ^ (n + 1)) =
      (-1 : ℤ) ^ n * coeff n ((1 - expand 2 (by decide) q2 + X) ^ (n + 1)) := by
  have h : rescale (-1) (1 - expand 2 (by decide) q2 + X) =
      1 - expand 2 (by decide) q2 - X := by
    simp [q55, sub_eq_add_neg]
  rw [← h, ← map_pow, coeff_rescale]

lemma q49 (q2 : PowerSeries ℤ) (h0 : constantCoeff q2 = 0)
    (hS : q2 = X + q2 ^ 2) (n : ℕ) (hn : 4 ≤ n) :
    4 ∣ coeff n ((1 - expand 2 (by decide) q2 - X) ^ (n + 1)) := by
  rw [q59]
  exact dvd_mul_of_dvd_right (q32 q2 h0 hS n hn) _

end A337758Catalan

-- Component: A337758Model

namespace A337758Proof

open PowerSeries

lemma q74 : derivative q1 (1 : PowerSeries q1) = 0 := by simp

lemma q75 : derivative q1 (2 : PowerSeries q1) = 0 := by
  simpa only [map_ofNat] using (derivative_C (R := q1) (r := (2 : q1)))

lemma q37 : derivative q1 q4 = 2 * X := by
  have h := congrArg (derivative q1) q45
  simp only [map_add, derivative_pow, derivative_X, Nat.reduceSub, pow_one,
    mul_one, Nat.cast_ofNat] at h
  have h' : derivative q1 q4 = 2 * X + 2 * q4 * derivative q1 q4 := h
  have hd : (2 : PowerSeries q1) * derivative q1 q4 = 0 := by
    calc
      _ = 2 * (2 * X + 2 * q4 * derivative q1 q4) := by rw [← h']
      _ = 4 * (X + q4 * derivative q1 q4) := by ring
      _ = 0 := by rw [q24, zero_mul]
  calc
    derivative q1 q4 = 2 * X + 2 * q4 * derivative q1 q4 := h'
    _ = 2 * X + q4 * (2 * derivative q1 q4) := by ring
    _ = 2 * X := by rw [hd]; ring

lemma q70 (n : ℕ) (hn : n = 2 ∨ 4 ≤ n) :
    coeff n ((1 - q4 + X) ^ (n + 1)) = 0 := by
  have hd : (4 : ℤ) ∣ coeff n
      ((1 - expand 2 (by decide) q12 + X) ^ (n + 1)) := by
    rcases hn with rfl | hn
    · rw [A337758Catalan.q58 q12 q21 q23]
      exact dvd_zero _
    · exact A337758Catalan.q32 q12 q21 q23 n hn
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
  have hm : map (Int.castRingHom q1)
      ((1 - expand 2 (by decide) q12 + X) ^ (n + 1)) =
        (1 - q4 + X) ^ (n + 1) := by
    simp [q4, q2]
  rw [← hm, coeff_map]
  exact hc

lemma q68 (n : ℕ) (hn : 4 ≤ n) :
    coeff n ((1 - q4 - X) ^ (n + 1)) = 0 := by
  have hd := A337758Catalan.q49
    q12 q21 q23 n hn
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
  have hm : map (Int.castRingHom q1)
      ((1 - expand 2 (by decide) q12 - X) ^ (n + 1)) =
        (1 - q4 - X) ^ (n + 1) := by
    simp [q4, q2]
  rw [← hm, coeff_map]
  exact hc

lemma q88 (n : ℕ) (hn : n % 4 = 0) :
    q3 q5 n = (1 - q4 - X) + 2 * (-X ^ 2) := by
  unfold q3 q5
  rw [q20, hn]
  norm_num
  ring

lemma q90 (n : ℕ) (hn : n % 4 = 1) :
    q3 q5 n = 1 - q4 - X ^ 2 := by
  unfold q3 q5
  rw [q20, hn]
  norm_num
  ring

lemma q91 (n : ℕ) (hn : n % 4 = 2) :
    q3 q5 n = 1 - q4 + X := by
  unfold q3 q5
  rw [q20, hn]
  norm_num
  ring

lemma q40 (n : ℕ) (hn : n % 4 = 3) :
    q3 q5 n = 1 - q4 + 2 * X + X ^ 2 := by
  unfold q3 q5
  rw [q20, hn]
  norm_num
  ring

lemma q100 (n : ℕ) (hn : 0 < n) (hne : Even n) :
    coeff n (q3 q5 n ^ (n + 1)) = 0 := by
  have hcases : n % 4 = 0 ∨ n % 4 = 2 := by grind
  rcases hcases with hmod | hmod
  · have hn4 : 4 ≤ n := by omega
    let f : PowerSeries q1 := 1 - q4 - X
    have hc : coeff n (X ^ 2 * (2 * f ^ n)) = 0 := by
      have he : n = (n - 2) + 2 := by omega
      conv_lhs => arg 1; rw [he]
      rw [coeff_X_pow_mul, q25]
      exact q51 f n (n - 2) (by omega) (by omega)
    have hp : q3 q5 n ^ (n + 1) =
        f ^ (n + 1) - C ((n : q1) + 1) * (X ^ 2 * (2 * f ^ n)) := by
      rw [q88 n hmod, q95]
      simp only [map_add, map_natCast, map_one]
      dsimp [f]
      ring
    rw [hp, map_sub, coeff_C_mul, hc, mul_zero, sub_zero]
    exact q68 n hn4
  · rw [q91 n hmod]
    exact q70 n (by omega)

lemma q86 (n : ℕ) (hn : n % 4 = 3) :
    (2 : PowerSeries q1) * q3 q5 n = 2 * (1 - q4) ^ 2 := by
  rw [q40 n hn]
  calc
    _ = 2 * (1 - q4) ^ 2 + 4 * (X + X ^ 2) -
        2 * (X ^ 2 + q4 ^ 2 - q4) := by ring
    _ = _ := by rw [← q45, sub_self, q24]; ring

lemma q71 (n : ℕ) (hn : n % 4 = 3) :
    (2 : PowerSeries q1) * q3 q5 n ^ n =
      2 * expand 4 (by decide) ((1 - q2) ^ n) := by
  calc
    _ = 2 * ((1 - q4) ^ 2) ^ n := q43 (q86 n hn) n
    _ = 2 * ((1 - q4) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
    _ = 2 * expand 2 (by decide) ((1 - q4) ^ n) := q30 _
    _ = 2 * expand 2 (by decide) (expand 2 (by decide) ((1 - q2) ^ n)) := by aesop
    _ = 2 * expand 4 (by decide) ((1 - q2) ^ n) := by rw [← expand_mul]

lemma q102 (n : ℕ) (hn : 0 < n) (hno : Odd n) :
    coeff (n - 1) (q3 q5 n ^ n * derivative q1 (q3 q5 n)) = 0 := by
  have hcases : n % 4 = 1 ∨ n % 4 = 3 := by grind
  rcases hcases with hmod | hmod
  · have hd : derivative q1 (q3 q5 n) = 0 := by
      rw [q90 n hmod]
      simp only [map_sub, q74, q37, derivative_pow, derivative_X,
        Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      calc
        _ = -(4 : PowerSeries q1) * X := by ring
        _ = 0 := by rw [q24]; simp
    rw [hd, mul_zero, map_zero]
  · have hd : derivative q1 (q3 q5 n) = 2 := by
      rw [q40 n hmod]
      simp [q37, q75]
    rw [hd, mul_comm, q71 n hmod, q25]
    rw [coeff_expand_of_not_dvd _ _ _ (show ¬4 ∣ n - 1 by omega), mul_zero]

end A337758Proof

-- Component: A337758ModelEq

namespace A337758Proof

open PowerSeries

theorem model_eq (A : PowerSeries ℤ)
    (hA : OMA.S_oeis_a337758.IsGeneratingSeries A) :
    map (Int.castRingHom q1) A = q5 :=
  q54 q100 q102 A hA

end A337758Proof

-- Component: A337758Binary

namespace A337758Proof

theorem q28 {i j : ℕ} (hij : i < j) :
    2 ^ j < 2 ^ i + 2 ^ j ∧ 2 ^ i + 2 ^ j < 2 ^ (j + 1) := by
  have hi : 0 < (2 : ℕ) ^ i := by positivity
  have hl : (2 : ℕ) ^ i < 2 ^ j := Nat.pow_lt_pow_right (by decide) hij
  rw [pow_succ]
  constructor <;> omega

theorem q60 {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : 2 ^ i + 2 ^ j = 2 ^ k + 2 ^ l) : j = l := by
  have h1 := q28 hij
  have h2 := q28 hkl
  apply le_antisymm
  · by_contra hj
    have hl : l + 1 ≤ j := by omega
    have hp : (2 : ℕ) ^ (l + 1) ≤ 2 ^ j := pow_le_pow_right' (by decide) hl
    omega
  · by_contra hl
    have hj : j + 1 ≤ l := by omega
    have hp : (2 : ℕ) ^ (j + 1) ≤ 2 ^ l := pow_le_pow_right' (by decide) hj
    omega

theorem q36 {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : 2 ^ i + 2 ^ j = 2 ^ k + 2 ^ l) : i = k ∧ j = l := by
  have hj := q60 hij hkl h
  subst l
  have hi : (2 : ℕ) ^ i = 2 ^ k := by omega
  have hik : i = k := by aesop
  exact ⟨hik, rfl⟩

theorem q17 {i j : ℕ} (hij : i < j) (k : ℕ) :
    2 ^ i + 2 ^ j ≠ 2 ^ k := by
  intro h
  have hb := q28 hij
  by_cases hk : k ≤ j
  · have hp : (2 : ℕ) ^ k ≤ 2 ^ j := pow_le_pow_right' (by decide) hk
    omega
  · have hp : (2 : ℕ) ^ (j + 1) ≤ 2 ^ k := pow_le_pow_right' (by decide) (by omega)
    omega

theorem q34 : Function.Injective (fun i : ℕ => 2 ^ i) := by
  intro i j hij
  change (2 : ℕ) ^ i = 2 ^ j at hij
  apply le_antisymm
  · aesop
  · aesop

theorem q108 (i : ℕ) : i < 2 ^ i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hi : 0 < (2 : ℕ) ^ i := by positivity
    rw [pow_succ]
    omega

theorem q53 (i j k : ℕ) :
    2 ^ i + 2 ^ j = 2 ^ k ↔ i = j ∧ k = i + 1 := by
  constructor
  · intro h
    have hij : i = j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · exact False.elim (q17 hij k h)
      · exact hij
      · exact False.elim (q17 hij k (by simpa [add_comm] using h))
    subst j
    have he : (2 : ℕ) ^ (i + 1) = 2 ^ k := by omega
    exact ⟨rfl, (q34 he).symm⟩
  · grind

theorem q56 (a b i j : ℕ) (hij : i < j) :
    2 ^ a + 2 ^ b = 2 ^ i + 2 ^ j ↔
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl (q36 hab hij h)
    · subst b
      have hh : 2 ^ i + 2 ^ j = 2 ^ (a + 1) := by omega
      exact False.elim (q17 hij (a + 1) hh)
    · have hh := q36 hab hij (show 2 ^ b + 2 ^ a = 2 ^ i + 2 ^ j by
        simpa [add_comm] using h)
      exact Or.inr ⟨hh.2, hh.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

theorem q78 {R : Type*} [CommRing R] (f g : PowerSeries R)
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0)
    (hf : f = PowerSeries.X + f ^ 2) (hg : g = PowerSeries.X + g ^ 2) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd : f - g = (f - g) * (f + g) := by grind
    have hh := congrArg (PowerSeries.coeff n) hd
    rw [q18] at hh
    · grind
    · grind

end A337758Proof

-- Component: A337758Lacunary

noncomputable section

namespace A337758Proof

open PowerSeries Finset

open scoped Classical

def q7 (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

def q10 (n : ℕ) : Prop := ∃ i j : ℕ, i < j ∧ n = 2 ^ i + 2 ^ j

def q8 : PowerSeries q1 := by
  classical
  exact mk (fun n => if q7 n then 1 else 0)

def q15 : PowerSeries q1 := by
  classical
  exact mk (fun n => if q10 n then 1 else 0)

theorem q13 (n : ℕ) : coeff n q8 = if q7 n then 1 else 0 := by simp [q8]

theorem q31 (n : ℕ) : coeff n q15 = if q10 n then 1 else 0 := by simp [q15]

theorem q46 (k : ℕ) : q7 (2 ^ k) := ⟨k, rfl⟩

theorem q110 {i j : ℕ} (hij : i < j) : q10 (2 ^ i + 2 ^ j) := ⟨i, j, hij, rfl⟩

theorem q29 {n : ℕ} (h : q7 n) : ¬ q10 n := by
  rintro ⟨i, j, hij, hpair⟩
  obtain ⟨k, hk⟩ := h
  exact q17 hij k (hpair.symm.trans hk)

theorem q109 {n : ℕ} (h : q10 n) : ¬ q7 n := fun hn => q29 hn h

theorem q41 : ¬ q7 0 := by
  rintro ⟨k, hk⟩
  grind

theorem q92 : ¬ q10 0 := by
  rintro ⟨i, j, hij, hk⟩
  grind

theorem q106 {a b : ℕ} (ha : q7 a) (hb : q7 b) : q7 (a + b) ∨ q10 (a + b) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rcases lt_trichotomy i j with hij | hij | hij
  · exact Or.inr ⟨i, j, hij, rfl⟩
  · subst j
    exact Or.inl ⟨i + 1, by simp [pow_succ, Nat.mul_two]⟩
  · exact Or.inr ⟨j, i, hij, add_comm _ _⟩

theorem q79 (n : ℕ) (hn : ¬ q7 n) (hnn : ¬ q10 n) : coeff n (q8 ^ 2) = 0 := by
  classical
  rw [sq, coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [q13, q13]
  by_cases ha : q7 p.1 <;> by_cases hb : q7 p.2 <;> simp only [ha, hb, if_true, if_false, mul_zero, zero_mul]
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rcases q106 ha hb with h | h
  · grind
  · grind

theorem q87 : coeff 1 (q8 ^ 2) = 0 := by
  classical
  rw [sq, coeff_one_mul]
  have h0 : constantCoeff q8 = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, q13, if_neg q41]
  grind

theorem q80 (k : ℕ) : coeff (2 ^ (k + 1)) (q8 ^ 2) = 1 := by
  classical
  rw [sq, coeff_mul]
  rw [Finset.sum_eq_single (2 ^ k, 2 ^ k)]
  · simp [q13, q46]
  · intro p hp hne
    rw [q13, q13]
    by_cases ha : q7 p.1 <;> by_cases hb : q7 p.2 <;> simp only [ha, hb, if_true, if_false, mul_zero, zero_mul]
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have he : 2 ^ i + 2 ^ j = 2 ^ (k + 1) := by aesop
    obtain ⟨hij, hki⟩ := (q53 i j (k + 1)).mp he
    have hik : i = k := by omega
    have hjk : j = k := by omega
    exact False.elim (hne (Prod.ext (by simpa [hik] using hi) (by simpa [hjk] using hj)))
  · simp [Finset.HasAntidiagonal.mem_antidiagonal, pow_succ, Nat.mul_two]

theorem q81 {i j : ℕ} (hij : i < j) : coeff (2 ^ i + 2 ^ j) (q8 ^ 2) = 2 := by
  classical
  rw [sq, coeff_mul]
  let p : ℕ × ℕ := (2 ^ i, 2 ^ j)
  let q : ℕ × ℕ := (2 ^ j, 2 ^ i)
  have hpq : p ≠ q := by aesop
  have hsub : ({p, q} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal (2 ^ i + 2 ^ j) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [p, q, Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
  have hz : ∀ r ∈ Finset.HasAntidiagonal.antidiagonal (2 ^ i + 2 ^ j), r ∉ ({p, q} : Finset (ℕ × ℕ)) →
      coeff r.1 q8 * coeff r.2 q8 = 0 := by
    intro r hr hnot
    rw [q13, q13]
    by_cases ha : q7 r.1 <;> by_cases hb : q7 r.2 <;> simp only [ha, hb, if_true, if_false, mul_zero, zero_mul]
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    have he : 2 ^ a + 2 ^ b = 2 ^ i + 2 ^ j := by aesop
    rcases (q56 a b i j hij).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hnot (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (Prod.ext ha hb)))
    · exact False.elim (hnot (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext ha hb)))
  rw [← Finset.sum_subset hsub hz]
  norm_num [hpq, p, q, q13, q46]

theorem q107 : q8 ^ 2 = q8 - X + 2 * q15 := by
  classical
  ext n
  rw [map_add, map_sub, two_mul, map_add, q13, q31, coeff_X]
  by_cases hn : q7 n
  · have hnn := q29 hn
    rw [if_pos hn, if_neg hnn]
    obtain ⟨k, rfl⟩ := hn
    cases k with
    | zero => simpa using q87
    | succ k =>
      have hk : 2 ^ (k + 1) ≠ (1 : ℕ) := by omega
      simp [q80, eq_comm]
  · rw [if_neg hn]
    have hn1 : n ≠ 1 := by tauto
    rw [if_neg hn1]
    by_cases hnn : q10 n
    · rw [if_pos hnn]
      obtain ⟨i, j, hij, rfl⟩ := hnn
      rw [q81 hij]
      norm_num
    · rw [if_neg hnn]
      simpa using q79 n hn hnn

theorem q105 : q2 = q8 + 2 * q15 := by
  have h4 : (4 : PowerSeries q1) = 0 := by
    have hh := congrArg (C : q1 →+* PowerSeries q1) (show (4 : q1) = 0 by decide)
    simpa only [map_ofNat, map_zero] using hh
  have hsq : (q8 + 2 * q15) ^ 2 = q8 ^ 2 := by grind
  apply q78 q2 (q8 + 2 * q15) q47
  · rw [← coeff_zero_eq_constantCoeff_apply, map_add, two_mul, map_add,
      q13, q31, if_neg q41, if_neg q92]
    simp
  · exact q48
  · rw [hsq, q107]
    ring

theorem S_coeff (n : ℕ) : coeff n q2 =
    if (∃ k : ℕ, n = 2 ^ k) then 1 else
      if (∃ i j : ℕ, i < j ∧ n = 2 ^ i + 2 ^ j) then 2 else 0 := by
  classical
  rw [q105, map_add, two_mul, map_add, q13, q31]
  change (if q7 n then 1 else 0) + ((if q10 n then 1 else 0) + (if q10 n then 1 else 0)) =
    if q7 n then 1 else if q10 n then 2 else 0
  by_cases hn : q7 n
  · simp [hn, q29 hn]
  · grind

end A337758Proof

-- Component: A337758Final

noncomputable section

namespace A337758Proof

open PowerSeries
open scoped Classical

lemma q93 (z : ℤ) : Odd z ↔ (z : q1) = 1 ∨ (z : q1) = 3 := by
  change Odd z ↔ (z : ZMod 4) = ((1 : ℤ) : ZMod 4) ∨
    (z : ZMod 4) = ((3 : ℤ) : ZMod 4)
  rw [ZMod.intCast_eq_intCast_iff', ZMod.intCast_eq_intCast_iff', Int.odd_iff]
  omega

lemma q22 (n : ℕ) : coeff n q5 =
    (if n = 1 then 1 else 0) + (if n = 2 then 2 else 0) +
      if 2 ∣ n then coeff (n / 2) q2 else 0 := by
  have h2 : (2 : PowerSeries q1) = C (2 : q1) := by tauto
  simp only [q5, q4, map_add, h2, coeff_C_mul, coeff_X, coeff_X_pow,
    coeff_expand]
  split_ifs <;> rfl

lemma q38 {m : ℕ}
    (hm : ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j) : 1 < m := by
  rcases hm with ⟨i, j, hij, rfl⟩
  have hi : 0 < (2 : ℕ) ^ i := by positivity
  have hj : 0 < (2 : ℕ) ^ j := by positivity
  omega

lemma q89 (m : ℕ) :
    (∃ k : ℕ, 2 * m = 2 ^ k) ↔ ∃ k : ℕ, m = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => norm_num at hk
    | succ k =>
      refine ⟨k, ?_⟩
      rw [pow_succ] at hk
      omega
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by simp [pow_succ, Nat.mul_comm]⟩

lemma q94 (m : ℕ) :
    (∃ i j : ℕ, i < j ∧ 2 * m = 2 * (2 ^ i + 2 ^ j)) ↔
      ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j := by
  constructor
  · simp
  · simp

lemma q69 (m : ℕ) (hm : ∃ k : ℕ, m = 2 ^ k) :
    ¬ ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j := by
  rcases hm with ⟨k, rfl⟩
  rintro ⟨i, j, hij, h⟩
  exact q17 hij k h.symm

lemma q67
    (hS : ∀ m : ℕ, coeff m q2 =
      if (∃ k : ℕ, m = 2 ^ k) then 1
      else if (∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j) then 2 else 0)
    (n : ℕ) (hn : 0 < n) :
    ((coeff n q5 = 1 ∨ coeff n q5 = 3) ↔ ∃ k : ℕ, n = 2 ^ k) ∧
    (coeff n q5 = 2 ↔ ∃ i j : ℕ, i < j ∧ n = 2 * (2 ^ i + 2 ^ j)) := by
  by_cases h1 : n = 1
  · subst n
    have hp : ∃ k : ℕ, 1 = 2 ^ k := ⟨0, rfl⟩
    have hnp : ¬ ∃ i j : ℕ, i < j ∧ 1 = 2 * (2 ^ i + 2 ^ j) := by omega
    norm_num [q22, hp, hnp] <;> decide
  by_cases h2 : n = 2
  · subst n
    have hp : ∃ k : ℕ, 2 = 2 ^ k := ⟨1, rfl⟩
    have hp1 : ∃ k : ℕ, 1 = 2 ^ k := ⟨0, rfl⟩
    have hnp : ¬ ∃ i j : ℕ, i < j ∧ 2 = 2 * (2 ^ i + 2 ^ j) := by grind
    have hnp1 : ¬ ∃ i j : ℕ, i < j ∧ 2 ^ i + 2 ^ j = 1 := by grind
    norm_num [q22, hS, hp, hp1, hnp, hnp1] <;> decide
  by_cases he : 2 ∣ n
  · obtain ⟨m, rfl⟩ := he
    have hcoeff : coeff (2 * m) q5 = coeff m q2 := by simp [q22, h1, h2]
    rw [hcoeff, hS, q89, q94]
    by_cases hp : ∃ k : ℕ, m = 2 ^ k
    · have hq := q69 m hp
      norm_num [hp, hq] <;> decide
    · by_cases hq : ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j
      · norm_num [hp, hq] <;> decide
      · norm_num [hp, hq] <;> decide
  · have hnp : ¬ ∃ k : ℕ, n = 2 ^ k := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => exact h1 (by simpa using hk)
      | succ k =>
        apply he
        refine ⟨2 ^ k, ?_⟩
        simpa [pow_succ, Nat.mul_comm] using hk
    have hnq : ¬ ∃ i j : ℕ, i < j ∧ n = 2 * (2 ^ i + 2 ^ j) := by
      rintro ⟨i, j, hij, h⟩
      exact he ⟨2 ^ i + 2 ^ j, h⟩
    norm_num [q22, h1, h2, he, hnp, hnq] <;> decide

theorem solution_of_S_coeff
    (hS : ∀ m : ℕ, coeff m q2 =
      if (∃ k : ℕ, m = 2 ^ k) then 1
      else if (∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j) then 2 else 0)
    (A : PowerSeries ℤ) (hA : map (Int.castRingHom q1) A = q5)
    (n : ℕ) (hn : 0 < n) :
    (Odd (coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k) ∧
    (coeff n A ≡ 2 [ZMOD 4] ↔ ∃ i j : ℕ, i < j ∧ n = 2 * (2 ^ i + 2 ^ j)) := by
  have hc : ((coeff n A : ℤ) : q1) = coeff n q5 := by
    simpa only [coeff_map, Int.coe_castRingHom] using congrArg (coeff n) hA
  rw [q93]
  have hm : coeff n A ≡ 2 [ZMOD 4] ↔ ((coeff n A : ℤ) : q1) = 2 := by
    exact (ZMod.intCast_eq_intCast_iff (coeff n A) 2 4).symm
  rw [hm, hc]
  exact q67 hS n hn

end A337758Proof

-- Component: A337758Finish

theorem OMA.solution : type_of% @OMA.S_oeis_a337758.main := by
  intro A hA n hn
  exact A337758Proof.solution_of_S_coeff A337758Proof.S_coeff A
    (A337758Proof.model_eq A hA) n hn
