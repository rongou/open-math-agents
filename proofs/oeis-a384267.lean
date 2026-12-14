import OMAStatements.S_oeis_a384267
import Mathlib

/-!
# A384267: Hanna's parity conjecture (C.1)

Source of the Lean proof: the-omega-institute/trureturing (https://github.com/the-omega-institute/trureturing),
commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6, files:
  D5/S1/Recurrence/Invariants/CatalanCompositionSquareParity.lean
  D5/S1/Recurrence/Invariants/AbsoluteReciprocalSquareParity.lean
  D5/S1/Recurrence/Parity/StripThreeTernaryCatalanParity.lean
  D5/S1/Recurrence/Parity/AbsoluteReciprocalSquareShiftParity.lean
Copyright the trureturing contributors (the-omega-institute).
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Used and adapted under that licence. Changes: the modules are flattened into one file, their
imports, module headers and axiom printouts are removed, and q13 final bridge to the statement's
definitions is added.
-/

noncomputable section
open PowerSeries
open scoped BigOperators


noncomputable section
/- Escape audit unfinished: https://github.com/the-omega-institute/trureturing/issues/19951. -/

open PowerSeries

namespace D5.S1.Recurrence.Invariants.AbsoluteReciprocalSquareParity

noncomputable def q0 (F : PowerSeries ℤ) : PowerSeries ℤ :=
  mk (fun n => |coeff n F|)

end D5.S1.Recurrence.Invariants.AbsoluteReciprocalSquareParity

end

noncomputable section
open PowerSeries

namespace D5.S1.Recurrence.Parity.StripThreeTernaryCatalanParity

def q1 (m : ℤ) : ℤ := m / 3 ^ padicValInt 3 m

theorem q2 (m : ℤ) : (q1 m : ZMod 2) = m := by
  have he : (3 : ℤ) ^ padicValInt 3 m * q1 m = m :=
    Int.mul_ediv_cancel' (padicValInt_dvd m)
  have hc := congrArg (Int.castRingHom (ZMod 2)) he
  simpa only [map_mul, map_pow, Int.coe_castRingHom, Int.cast_ofNat,
    show (3 : ZMod 2) = 1 by decide, one_pow, one_mul] using hc

noncomputable def q3 (F : PowerSeries ℤ) : PowerSeries ℤ :=
  mk (fun n => q1 (coeff n F))

private def q4 (n : ℕ) (F G : PowerSeries ℤ) : Prop :=
  ∀ i < n, coeff i F = coeff i G

private theorem q5 (n : ℕ) (F G : PowerSeries ℤ) :
    q4 n F G ↔ (X : PowerSeries ℤ) ^ n ∣ F - G := by
  simp [q4, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem q6 {n : ℕ} {F G : PowerSeries ℤ}
    (h : q4 n F G) (k : ℕ) : q4 n (F ^ k) (G ^ k) :=
  (q5 _ _ _).mpr (((q5 _ _ _).mp h).trans (sub_dvd_pow_sub_pow F G k))

private noncomputable def q7 (F : PowerSeries ℤ) : PowerSeries ℤ :=
  q3 (1 + X * F ^ 3)

private theorem q8 (F : PowerSeries ℤ) : constantCoeff (q7 F) = 1 := by
  simp [q7, q3, q1]

private theorem q9 {n : ℕ} {F G : PowerSeries ℤ} (h : q4 n F G) :
    q4 (n + 1) (q7 F) (q7 G) := by
  intro i hi
  cases i with
  | zero => simp only [coeff_zero_eq_constantCoeff, q8]
  | succ i =>
    simp only [q7, q3, coeff_mk, map_add, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
    rw [q6 h 3 i (by omega)]

private noncomputable def q10 : ℕ → PowerSeries ℤ
  | 0 => 1
  | n + 1 => q7 (q10 n)

private theorem q11 (n : ℕ) : constantCoeff (q10 n) = 1 := by
  cases n with
  | zero => simp [q10]
  | succ n => exact q8 _

private theorem q12 {n m : ℕ} (h : n ≤ m) :
    q4 n (q10 n) (q10 m) := by
  induction n generalizing m with
  | zero => intro i hi; omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact q9 (ih (by omega))

noncomputable def q13 (n : ℕ) : ℤ := coeff n (q10 (n + 1))

noncomputable def q14 : PowerSeries ℤ := mk q13

private theorem q15 (n : ℕ) : q4 n q14 (q10 n) := by
  intro i hi
  simpa only [q14, coeff_mk, q13] using
    q12 (by omega : i + 1 ≤ n) i (by omega)

theorem q16 : constantCoeff q14 = 1 ∧
    q14 = q3 (1 + X * q14 ^ 3) := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, q15 1 0 (by omega),
      coeff_zero_eq_constantCoeff, q11]
  · ext i
    exact (q15 (i + 2) i (by omega)).trans
      (q9 (q15 (i + 1)) i (by omega)).symm

theorem q17 (B : PowerSeries ℤ) (h0 : constantCoeff B = 1)
    (hB : B = q3 (1 + X * B ^ 3)) : B = q14 := by
  have h : ∀ n, q4 n B q14 := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      cases n with
      | zero =>
        intro i hi
        have : i = 0 := by omega
        simpa only [this, coeff_zero_eq_constantCoeff, q16.1] using h0
      | succ n =>
        simpa only [q7, ← hB, ← q16.2] using q9 ih
  ext i
  exact h (i + 1) i (by omega)

private theorem q18 (F : PowerSeries ℤ) :
    (q3 F).map (Int.castRingHom (ZMod 2)) =
      F.map (Int.castRingHom (ZMod 2)) := by
  ext n
  simpa only [coeff_map, q3, coeff_mk, Int.coe_castRingHom] using
    q2 (coeff n F)

private theorem q19 :
    q14.map (Int.castRingHom (ZMod 2)) =
      1 + X * (q14.map (Int.castRingHom (ZMod 2))) ^ 3 := by
  simpa only [q18, map_add, map_one, map_mul, map_X, map_pow] using
    congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) q16.2

private theorem q20 (n k : ℕ) :
    (Nat.choose n k : ZMod 2) =
      (Nat.choose (n % 2) (k % 2) : ZMod 2) * Nat.choose (n / 2) (k / 2) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2))
  simpa only [Nat.cast_mul] using h

theorem q21 (r : ℕ) :
    (Nat.choose (3 * (2 * r)) (2 * r) : ZMod 2) = Nat.choose (3 * r) r ∧
    (Nat.choose (3 * (4 * r + 1)) (4 * r + 1) : ZMod 2) = Nat.choose (3 * r) r ∧
    (Nat.choose (3 * (4 * r + 3)) (4 * r + 3) : ZMod 2) = 0 := by
  have he (u v : ℕ) : (Nat.choose (2 * u) (2 * v) : ZMod 2) = Nat.choose u v := by
    rw [q20]
    simp
  have ho (u v : ℕ) : (Nat.choose (2 * u + 1) (2 * v + 1) : ZMod 2) =
      Nat.choose u v := by
    rw [q20]
    simp [show (2 * u + 1) / 2 = u by omega,
      show (2 * v + 1) / 2 = v by omega]
  have hm (u v : ℕ) : (Nat.choose (2 * u + 1) (2 * v) : ZMod 2) =
      Nat.choose u v := by
    rw [q20]
    simp [show (2 * u + 1) / 2 = u by omega]
  have hz (u v : ℕ) : (Nat.choose (2 * u) (2 * v + 1) : ZMod 2) = 0 := by
    rw [q20]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [show 3 * (2 * r) = 2 * (3 * r) by ring, he]
  · rw [show 3 * (4 * r + 1) = 2 * (2 * (3 * r) + 1) + 1 by ring,
      show 4 * r + 1 = 2 * (2 * r) + 1 by ring, ho, hm]
  · rw [show 3 * (4 * r + 3) = 2 * (2 * (3 * r + 2)) + 1 by ring,
      show 4 * r + 3 = 2 * (2 * r + 1) + 1 by ring, ho, hz]

private theorem q22 (n : ℕ) (hn : 0 < n) :
    Nat.choose (3 * n) n * n = Nat.choose (3 * n) (n - 1) * (2 * n + 1) := by
  simpa only [show n - 1 + 1 = n by omega,
    show 3 * n - (n - 1) = 2 * n + 1 by omega] using
      Nat.choose_succ_right_eq (3 * n) (n - 1)

private theorem q23 (n : ℕ) (hn : 0 < n) :
    2 * Nat.choose (3 * n) (n - 1) ≤ Nat.choose (3 * n) n := by
  have h := q22 n hn
  nlinarith

theorem q24 (n : ℕ) (hn : 0 < n) :
    Nat.choose (3 * n) n / (2 * n + 1) =
      Nat.choose (3 * n) n - 2 * Nat.choose (3 * n) (n - 1) := by
  have h := q22 n hn
  have hb := q23 n hn
  symm
  apply Nat.eq_div_of_mul_eq_right (by omega : 2 * n + 1 ≠ 0)
  have hs := Nat.sub_add_cancel hb
  nlinarith

private theorem q25 (n : ℕ) :
    (Nat.choose (3 * n) n / (2 * n + 1) : ℕ) ≡
      Nat.choose (3 * n) n [MOD 2] := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [q24 _ (by omega)]
    have hb := q23 (n + 1) (by omega)
    apply (ZMod.natCast_eq_natCast_iff _ _ 2).mp
    rw [Nat.cast_sub hb, Nat.cast_mul, Nat.cast_ofNat,
      show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero]

private theorem q26 (F : PowerSeries (ZMod 2)) :
    F ^ 2 = F.subst (X ^ 2) := by
  have he := MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at he
  exact he.symm.trans (PowerSeries.expand_apply 2 (by decide) F)

private theorem q27 (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 2) = if n % 2 = 0 then coeff (n / 2) F else 0 := by
  rw [q26, coeff_subst_X_pow (by decide : 2 ≠ 0)]
  simp only [Nat.dvd_iff_mod_eq_zero, Algebra.algebraMap_self_apply]

private theorem q28 (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff (n + 1) (F ^ 2 + X * F ^ 4) =
      if (n + 1) % 2 = 0 then coeff ((n + 1) / 2) F
      else if (n / 2) % 2 = 0 then coeff (n / 2 / 2) F else 0 := by
  rw [map_add, coeff_succ_X_mul, show F ^ 4 = (F ^ 2) ^ 2 by ring,
    q27, q27]
  by_cases h : (n + 1) % 2 = 0
  · rw [if_pos h, if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_neg h, if_pos (by omega), zero_add, q27]

private theorem q29 :
    q14.map (Int.castRingHom (ZMod 2)) =
      (q14.map (Int.castRingHom (ZMod 2))) ^ 2 +
      X * (q14.map (Int.castRingHom (ZMod 2))) ^ 4 := by
  let F := q14.map (Int.castRingHom (ZMod 2))
  have he : F = 1 + X * F ^ 3 := q19
  have hm : F ^ 2 = F + X * F ^ 4 := by
    calc
      F ^ 2 = F * (1 + X * F ^ 3) := by rw [← he]; ring
      _ = F + X * F ^ 4 := by ring
  change F = F ^ 2 + X * F ^ 4
  have hz : X * F ^ 4 + X * F ^ 4 = 0 := by
    ext n
    simp only [map_add, map_zero, CharTwo.add_self_eq_zero]
  rw [hm, add_assoc, hz, add_zero]

-- The same binary descent controls the reduced series and the Lucas coefficients.
private theorem q30 (F : PowerSeries (ZMod 2))
    (h0 : constantCoeff F = 1) (hF : F = F ^ 2 + X * F ^ 4) (n : ℕ) :
    coeff n F = (Nat.choose (3 * n) n : ZMod 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff, Nat.mul_zero,
        Nat.choose_zero_right, Nat.cast_one] using h0
    | succ n =>
      have hc := congrArg (coeff (n + 1)) hF
      rw [q28] at hc
      rw [hc]
      by_cases he : (n + 1) % 2 = 0
      · rw [if_pos he, ih _ (by omega)]
        have hi : n + 1 = 2 * ((n + 1) / 2) := by omega
        conv_rhs => rw [hi]
        exact (q21 _).1.symm
      · rw [if_neg he]
        by_cases hp : (n / 2) % 2 = 0
        · rw [if_pos hp, ih _ (by omega)]
          have hi : n + 1 = 4 * (n / 2 / 2) + 1 := by omega
          conv_rhs => rw [hi]
          exact (q21 _).2.1.symm
        · rw [if_neg hp]
          have hi : n + 1 = 4 * (n / 4) + 3 := by omega
          conv_rhs => rw [hi]
          exact (q21 _).2.2.symm

theorem q31 : q14.map (Int.castRingHom (ZMod 2)) =
    mk (fun n => (Nat.choose (3 * n) n : ZMod 2)) := by
  have h0 : constantCoeff (q14.map (Int.castRingHom (ZMod 2))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      q16.1, map_one]
  ext n
  simpa only [coeff_mk] using q30 _ h0 q29 n

theorem q32 (n : ℕ) :
    q13 n % 2 = ((Nat.choose (3 * n) n / (2 * n + 1) : ℕ) : ℤ) % 2 := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mp
  have hc := congrArg (coeff n) q31
  simp only [coeff_map, q14, coeff_mk, Int.coe_castRingHom] at hc
  rw [Int.cast_natCast, hc]
  exact ((ZMod.natCast_eq_natCast_iff _ _ 2).mpr (q25 n)).symm

end D5.S1.Recurrence.Parity.StripThreeTernaryCatalanParity

end

noncomputable section
/- Escape audit unfinished: https://github.com/the-omega-institute/trureturing/issues/19951. -/

open PowerSeries
open D5.S1.Recurrence.Invariants.AbsoluteReciprocalSquareParity (q0)

namespace D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity

private def q4 (n : ℕ) (F G : PowerSeries ℤ) : Prop :=
  ∀ i < n, coeff i F = coeff i G

private theorem q5 (n : ℕ) (F G : PowerSeries ℤ) :
    q4 n F G ↔ (X : PowerSeries ℤ) ^ n ∣ F - G := by
  simp [q4, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem q6 {n : ℕ} {F G : PowerSeries ℤ}
    (h : q4 n F G) (k : ℕ) : q4 n (F ^ k) (G ^ k) :=
  (q5 _ _ _).mpr (((q5 _ _ _).mp h).trans (sub_dvd_pow_sub_pow F G k))

private theorem q33 {n : ℕ} {F G : PowerSeries ℤ}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) (h : q4 n F G) :
    q4 n (invOfUnit F 1) (invOfUnit G 1) := by
  have hFI := mul_invOfUnit F 1 (by simpa using hF)
  have hGI := mul_invOfUnit G 1 (by simpa using hG)
  apply (q5 _ _ _).mpr
  have hd := dvd_mul_of_dvd_left ((q5 _ _ _).mp h)
    (-(invOfUnit F 1 * invOfUnit G 1))
  convert hd using 1
  linear_combination invOfUnit G 1 * hFI - invOfUnit F 1 * hGI

private noncomputable def q7 (F : PowerSeries ℤ) : PowerSeries ℤ :=
  q0 (1 + X * invOfUnit (F ^ 2) 1)

private theorem q8 (F : PowerSeries ℤ) : constantCoeff (q7 F) = 1 := by
  simp [q7, q0]

private theorem q9 {n : ℕ} {F G : PowerSeries ℤ}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) (h : q4 n F G) :
    q4 (n + 1) (q7 F) (q7 G) := by
  have hi := q33 (by simp [hF]) (by simp [hG]) (q6 h 2)
  intro i hindex
  cases i with
  | zero => simp only [coeff_zero_eq_constantCoeff, q8]
  | succ i =>
    simp only [q7, q0, coeff_mk, map_add, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
    rw [hi i (by omega)]

private noncomputable def q10 : ℕ → PowerSeries ℤ
  | 0 => 1
  | n + 1 => q7 (q10 n)

private theorem q11 (n : ℕ) : constantCoeff (q10 n) = 1 := by
  cases n with
  | zero => simp [q10]
  | succ n => exact q8 _

private theorem q12 {n m : ℕ} (h : n ≤ m) :
    q4 n (q10 n) (q10 m) := by
  induction n generalizing m with
  | zero => intro i hi; omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact q9 (q11 n) (q11 m) (ih (by omega))

noncomputable def q13 (n : ℕ) : ℤ := coeff n (q10 (n + 1))

noncomputable def q14 : PowerSeries ℤ := mk q13

private theorem q15 (n : ℕ) : q4 n q14 (q10 n) := by
  intro i hi
  simpa only [q14, coeff_mk, q13] using
    q12 (by omega : i + 1 ≤ n) i (by omega)

theorem q16 : constantCoeff q14 = 1 ∧
    q14 = q0 (1 + X * invOfUnit (q14 ^ 2) 1) := by
  have h0 : constantCoeff q14 = 1 := by
    rw [← coeff_zero_eq_constantCoeff, q15 1 0 (by omega),
      coeff_zero_eq_constantCoeff, q11]
  refine ⟨h0, ?_⟩
  ext i
  exact (q15 (i + 2) i (by omega)).trans
    (q9 h0 (q11 (i + 1))
      (q15 (i + 1)) i (by omega)).symm

theorem q17 (B : PowerSeries ℤ) (h0 : constantCoeff B = 1)
    (hB : B = q0 (1 + X * invOfUnit (B ^ 2) 1)) : B = q14 := by
  have h : ∀ n, q4 n B q14 := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      have hs := q9 h0 q16.1 ih
      simpa only [q7, ← hB, ← q16.2] using hs
  ext i
  exact h (i + 1) i (by omega)

private theorem q34 (F : PowerSeries ℤ) :
    (q0 F).map (Int.castRingHom (ZMod 2)) = F.map (Int.castRingHom (ZMod 2)) := by
  ext n
  simp [coeff_map, q0, ZMod.intCast_abs_mod_two]

theorem q35 :
    (q14.map (Int.castRingHom (ZMod 2))) ^ 3 =
      (q14.map (Int.castRingHom (ZMod 2))) ^ 2 + X := by
  let hom := Int.castRingHom (ZMod 2)
  let F := q14.map hom
  let I := (invOfUnit (q14 ^ 2) 1).map hom
  have hE : F = 1 + X * I := by
    simpa only [q34, map_add, map_one, map_mul, map_X, hom] using
      congrArg (PowerSeries.map hom) q16.2
  have hI : F ^ 2 * I = 1 := by
    have hi := mul_invOfUnit (q14 ^ 2) 1
      (by simp [q16.1])
    simpa only [map_mul, map_pow, map_one] using
      congrArg (PowerSeries.map hom) hi
  change F ^ 3 = F ^ 2 + X
  calc
    F ^ 3 = F ^ 2 * (1 + X * I) := by rw [← hE]; ring
    _ = F ^ 2 + X * (F ^ 2 * I) := by ring
    _ = F ^ 2 + X := by rw [hI, mul_one]

private theorem q36 :
    StripThreeTernaryCatalanParity.q14.map (Int.castRingHom (ZMod 2)) =
      1 + X * (StripThreeTernaryCatalanParity.q14.map
        (Int.castRingHom (ZMod 2))) ^ 3 := by
  have hm (F : PowerSeries ℤ) :
      (StripThreeTernaryCatalanParity.q3 F).map (Int.castRingHom (ZMod 2)) =
        F.map (Int.castRingHom (ZMod 2)) := by
    ext n
    simpa only [coeff_map, StripThreeTernaryCatalanParity.q3, coeff_mk,
      Int.coe_castRingHom] using StripThreeTernaryCatalanParity.q2 (coeff n F)
  simpa only [hm, map_add, map_one, map_mul, map_X, map_pow] using
    congrArg (PowerSeries.map (Int.castRingHom (ZMod 2)))
      StripThreeTernaryCatalanParity.q16.2

-- The cubic difference factors through q13 unit when both roots have constant term zero.
private theorem q37 (U V : PowerSeries (ZMod 2))
    (hU0 : constantCoeff U = 0) (hV0 : constantCoeff V = 0)
    (hU : U = X + U ^ 3) (hV : V = X + V ^ 3) : U = V := by
  have hu : IsUnit (1 - (U ^ 2 + U * V + V ^ 2)) := by
    rw [isUnit_iff_constantCoeff]
    simp [hU0, hV0]
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  linear_combination hU - hV

set_option maxHeartbeats 800000 in
theorem q31 : q14.map (Int.castRingHom (ZMod 2)) =
    1 + X * expand 2 (by decide)
      (StripThreeTernaryCatalanParity.q14.map (Int.castRingHom (ZMod 2))) := by
  let F := q14.map (Int.castRingHom (ZMod 2))
  let T := StripThreeTernaryCatalanParity.q14.map (Int.castRingHom (ZMod 2))
  let E := expand 2 (by decide) T
  have hF0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [F, coeff_map, coeff_zero_eq_constantCoeff, q16.1]
  have htwo : (2 : PowerSeries (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 2)) (CharTwo.two_eq_zero (R := ZMod 2))
  have hU : F + 1 = X + (F + 1) ^ 3 := by
    have hc : F ^ 3 = F ^ 2 + X := q35
    linear_combination -hc - (2 * F ^ 2 + F + X) * htwo
  have hE : E = 1 + X ^ 2 * E ^ 3 := by
    have he := congrArg (expand (R := ZMod 2) 2 (by decide)) q36
    simpa only [map_add, map_one, map_mul, expand_X, map_pow] using
      he
  have hV : X * E = X + (X * E) ^ 3 := by
    calc
      X * E = X * (1 + X ^ 2 * E ^ 3) := by rw [← hE]
      _ = X + (X * E) ^ 3 := by ring
  have he := q37 (F + 1) (X * E)
    (by simp [hF0, CharTwo.add_self_eq_zero]) (by simp) hU hV
  change F = 1 + X * E
  linear_combination he - htwo

theorem q38 : q13 0 = 1 := by
  calc
    q13 0 = coeff 0 q14 := (coeff_mk 0 q13).symm
    _ = constantCoeff q14 := congrFun coeff_zero_eq_constantCoeff _
    _ = 1 := q16.1

private theorem q39 (n : ℕ) (hn : 0 < n) : Nat.Coprime (3 * n - 1) n := by
  apply Nat.coprime_of_dvd'
  intro k _ hk hkn
  have hmul : k ∣ 3 * n := dvd_mul_of_dvd_right hkn 3
  have hone : k ∣ 1 := by
    convert Nat.dvd_sub hmul hk using 1
    omega
  exact hone

private theorem q40 (n : ℕ) (hn : 0 < n) :
    (3 * n - 1) * Nat.choose (3 * n - 2) (n - 1) =
      Nat.choose (3 * n - 1) n * n := by
  simpa only [show 3 * n - 2 + 1 = 3 * n - 1 by omega,
    show n - 1 + 1 = n by omega] using
      Nat.add_one_mul_choose_eq (3 * n - 2) (n - 1)

theorem q41 (n : ℕ) (hn : 0 < n) :
    3 * n - 1 ∣ Nat.choose (3 * n - 1) n := by
  apply (q39 n hn).dvd_of_dvd_mul_right
  rw [← q40 n hn]
  exact dvd_mul_right _ _

private theorem q42 (n : ℕ) (hn : 0 < n) :
    n * (Nat.choose (3 * n - 1) n / (3 * n - 1)) =
      Nat.choose (3 * n - 2) (n - 1) := by
  apply Nat.mul_left_cancel (by omega : 0 < 3 * n - 1)
  calc
    (3 * n - 1) * (n * (Nat.choose (3 * n - 1) n / (3 * n - 1))) =
        n * ((3 * n - 1) * (Nat.choose (3 * n - 1) n / (3 * n - 1))) := by ring
    _ = n * Nat.choose (3 * n - 1) n := by rw [Nat.mul_div_cancel' (q41 n hn)]
    _ = (3 * n - 1) * Nat.choose (3 * n - 2) (n - 1) := by
      rw [q40 n hn, Nat.mul_comm]

theorem q43 (r : ℕ) :
    Nat.choose (6 * r + 2) (2 * r + 1) / (6 * r + 2) =
      Nat.choose (6 * r + 1) (2 * r) / (2 * r + 1) := by
  apply Nat.eq_div_of_mul_eq_right (by omega)
  simpa only [show 3 * (2 * r + 1) - 1 = 6 * r + 2 by omega,
    show 3 * (2 * r + 1) - 2 = 6 * r + 1 by omega,
    show 2 * r + 1 - 1 = 2 * r by omega] using q42 (2 * r + 1) (by omega)

private theorem q20 (n k : ℕ) :
    (Nat.choose n k : ZMod 2) =
      (Nat.choose (n % 2) (k % 2) : ZMod 2) * Nat.choose (n / 2) (k / 2) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2))
  simpa only [Nat.cast_mul] using h

private theorem q44 (n k : ℕ) :
    (Nat.choose (2 * n + 1) (2 * k) : ZMod 2) = Nat.choose n k := by
  rw [q20]
  simp [show (2 * n + 1) / 2 = n by omega]

private theorem q45 (r : ℕ) :
    (Nat.choose (6 * r + 2) (2 * r + 1) / (6 * r + 2) : ℕ) =
      (Nat.choose (3 * r) r : ZMod 2) := by
  have hb := q42 (2 * r + 1) (by omega)
  have hc := congrArg (Nat.cast : ℕ → ZMod 2) hb
  simp only [show 3 * (2 * r + 1) - 1 = 6 * r + 2 by omega,
    show 3 * (2 * r + 1) - 2 = 6 * r + 1 by omega,
    show 2 * r + 1 - 1 = 2 * r by omega] at hc
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add, one_mul] at hc
  exact hc.trans (by simpa only [show 2 * (3 * r) + 1 = 6 * r + 1 by omega] using
    (q44 (3 * r) r))

private theorem q46 (r : ℕ) (hr : 0 < r) :
    (Nat.choose (3 * r - 1) r : ZMod 2) = 0 := by
  have hb : Nat.choose (3 * r - 1) r * (3 * r) = Nat.choose (3 * r) r * (2 * r) := by
    simpa only [show 3 * r - 1 + 1 = 3 * r by omega,
      show 3 * r - r = 2 * r by omega] using Nat.choose_mul_succ_eq (3 * r - 1) r
  have he : 3 * Nat.choose (3 * r - 1) r = 2 * Nat.choose (3 * r) r := by
    nlinarith
  have hc := congrArg (Nat.cast : ℕ → ZMod 2) he
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show (3 : ZMod 2) = 1 by decide,
    show (2 : ZMod 2) = 0 by decide, one_mul, zero_mul] using hc

private theorem q47 (r : ℕ) (hr : 0 < r) :
    (Nat.choose (6 * r - 1) (2 * r) / (6 * r - 1) : ℕ) = (0 : ZMod 2) := by
  have hd := q41 (2 * r) (by omega)
  rw [show 3 * (2 * r) - 1 = 6 * r - 1 by omega] at hd
  have he := congrArg (Nat.cast : ℕ → ZMod 2) (Nat.mul_div_cancel' hd)
  have ho : ((6 * r - 1 : ℕ) : ZMod 2) = 1 := by
    rw [show 6 * r - 1 = 2 * (3 * r - 1) + 1 by omega]
    simp [show (2 : ZMod 2) = 0 by decide]
  rw [Nat.cast_mul, ho, one_mul] at he
  calc
    _ = (Nat.choose (6 * r - 1) (2 * r) : ZMod 2) := he
    _ = (Nat.choose (3 * r - 1) r : ZMod 2) := by
      rw [show 6 * r - 1 = 2 * (3 * r - 1) + 1 by omega, q44]
    _ = 0 := q46 r hr

theorem q48 (r : ℕ) (hr : 0 < r) :
    2 ∣ Nat.choose (6 * r - 1) (2 * r) / (6 * r - 1) :=
  (ZMod.natCast_eq_zero_iff _ 2).mp (q47 r hr)

private theorem q49 (m : ℕ) :
    (q13 (m + 1) : ZMod 2) =
      if 2 ∣ m then (Nat.choose (3 * (m / 2)) (m / 2) : ZMod 2) else 0 := by
  have hc := congrArg (coeff (m + 1)) q31
  rw [map_add, coeff_one, if_neg (by omega : m + 1 ≠ 0), zero_add,
    coeff_succ_X_mul, coeff_expand, StripThreeTernaryCatalanParity.q31,
    coeff_mk] at hc
  simpa only [coeff_map, q14, coeff_mk, Int.coe_castRingHom] using hc

theorem q32 (n : ℕ) (hn : 1 ≤ n) :
    q13 n % 2 = ((Nat.choose (3 * n - 1) n / (3 * n - 1) : ℕ) : ℤ) % 2 := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mp
  rw [Int.cast_natCast]
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr : 0 < r := by omega
    rw [show r + r = 2 * r by omega, show 3 * (2 * r) - 1 = 6 * r - 1 by omega]
    have ha : (q13 (2 * r) : ZMod 2) = 0 := by
      rw [show 2 * r = (2 * r - 1) + 1 by omega, q49,
        if_neg (by omega : ¬ 2 ∣ 2 * r - 1)]
    exact ha.trans ((ZMod.natCast_eq_zero_iff _ 2).mpr (q48 r hr)).symm
  · rw [show 3 * (2 * r + 1) - 1 = 6 * r + 2 by omega,
      q49, if_pos (dvd_mul_right 2 r), Nat.mul_div_right _ (by decide)]
    exact (q45 r).symm

end D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity

end

namespace D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity

open PowerSeries
open D5.S1.Recurrence.Invariants.AbsoluteReciprocalSquareParity (q0)

theorem q50 (A : PowerSeries ℤ) (hA : OMA.S_oeis_a384267.IsGF A) :
    ∀ n, q4 n A (q10 n) := by
  have hs : q7 A = A := hA.2.symm
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h := q9 hA.1 (q11 n) ih
    rw [hs] at h
    exact h

theorem q51 (A : PowerSeries ℤ) (hA : OMA.S_oeis_a384267.IsGF A) (n : ℕ) :
    coeff n A = q13 n :=
  q50 A hA (n + 1) n (by omega)

end D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity

theorem OMA.solution : type_of% @OMA.S_oeis_a384267.main := by
  refine ⟨⟨D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity.q14,
    D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity.q16⟩, ?_⟩
  intro A hA n hn
  rw [D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity.q51 A hA n]
  exact D5.S1.Recurrence.Parity.AbsoluteReciprocalSquareShiftParity.q32 n hn
