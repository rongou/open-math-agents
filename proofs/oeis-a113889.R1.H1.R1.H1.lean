import OMAReductions.R_oeis_a113889_R1_H1_R1

import Mathlib

/-! Lean-checked prime witnesses for the 94 ordinary indices. -/

/-
Portions adapted from HexECPP and HexECPPTheory.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0.
Authors of the original proofs: Kim Morrison and contributors.
-/

namespace Hex.ECPP

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n



/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)



/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne



/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




end Hex.ECPP

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian
open Hex.ECPP (shortCurve onCurve onCurve_reduced prime_divisor_gt_three prime_order_le_card)

namespace FastJacobian

abbrev Pt := ℕ × ℕ × ℕ
abbrev Curve (n a b : ℕ) := (shortCurve n a b).toJacobian

def subm (n a b : ℕ) : ℕ := (a % n + n - b % n) % n

def finishN (n : ℕ) (P : Pt) : Option (Option Pt) :=
  if P.2.2 == 0 then some none
  else if P.2.2.gcd n == 1 then some (some P)
  else none

def dblN (n a : ℕ) (P : Pt) : Pt :=
  let (x, y, z) := P
  let t := 2 * y % n
  let t2 := t * t % n
  let z2 := z * z % n
  let u := (3 * (x * x % n) + a * (z2 * z2 % n)) % n
  let xt2 := x * t2 % n
  let x' := subm n (u * u % n) (2 * xt2)
  let y' := subm n (u * subm n xt2 x' % n) (y * (t2 * t % n))
  (x', y', z * t % n)

def dblOpt (n a : ℕ) : Option Pt → Option (Option Pt)
  | none => some none
  | some P => finishN n (dblN n a P)

def addMixStep (n : ℕ) (P : Pt) (h r u2 : ℕ) : Pt :=
  let (x1, y1, z1) := P
  let h2 := h * h % n
  let h3 := h2 * h % n
  let x1h2 := x1 * h2 % n
  let x3 := subm n (subm n (r * r % n) x1h2) (u2 * h2 % n)
  let y3 := subm n (r * subm n x1h2 x3 % n) (y1 * h3 % n)
  (x3, y3, z1 * h % n)

def addMix (n a : ℕ) (D : Option Pt) (x2 y2 : ℕ) : Option (Option Pt) :=
  match D with
  | none => some (some (x2 % n, y2 % n, 1))
  | some P =>
    let (x1, y1, z1) := P
    let z2 := z1 * z1 % n
    let u2 := x2 * z2 % n
    let s2 := y2 * (z2 * z1 % n) % n
    let h := subm n x1 u2
    let r := subm n y1 s2
    if h == 0 && r == 0 then finishN n (dblN n a P)
    else if h.gcd n == 1 || r.gcd n == 1 then finishN n (addMixStep n P h r u2)
    else none

def replay (n a q x2 y2 : ℕ) : ℕ → Option Pt → Option (Option Pt)
  | 0, R => some R
  | k + 1, R => do
    let D ← dblOpt n a R
    let S ← if q.testBit k then addMix n a D x2 y2 else some D
    replay n a q x2 y2 k S

def check (n a x y q : ℕ) : Bool :=
  let b := subm n (y * y % n) ((x * x % n * x + a * x) % n)
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y &&
  (Nat.gcd (4 * a * a * a + 27 * b * b) n == 1) &&
  (4 * n < (q - 1) ^ 2) &&
  match replay n a q x y (q.log2 + 1) none with
  | some none => true
  | _ => false

noncomputable section

def toRaw (p : ℕ) (P : Pt) : Fin 3 → ZMod p :=
  ![(P.1 : ZMod p), (P.2.1 : ZMod p), (P.2.2 : ZMod p)]

theorem cast_subm {n p : ℕ} (hn : 0 < n) (hp : p ∣ n) (a b : ℕ) :
    ((subm n a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hle : b % n ≤ a % n + n :=
    le_trans (Nat.le_of_lt (Nat.mod_lt b hn)) (Nat.le_add_left n _)
  rw [subm, Hex.ECPP.cast_mod hp, Nat.cast_sub hle, Nat.cast_add,
      Hex.ECPP.cast_mod hp, Hex.ECPP.cast_mod hp]
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp
  rw [hn0, add_zero]

theorem gcd_ne_zero {n p : ℕ} [Fact p.Prime] (hp : p ∣ n) {v : ℕ}
    (hv : v.gcd n = 1) : (v : ZMod p) ≠ 0 := by
  intro hz
  exact (Fact.out : p.Prime).not_dvd_one
    (hv ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff v p).mp hz) hp)

def Represents {p : ℕ} [Fact p.Prime] (a b : ℕ)
    (P : Option Pt) (V : (Curve p a b).toAffine.Point) : Prop :=
  match P with
  | none => V = 0
  | some P => toRaw p P 2 ≠ 0 ∧ (Curve p a b).Nonsingular (toRaw p P) ∧
      Jacobian.Point.toAffine (Curve p a b) (toRaw p P) = V

theorem finishN_rep {n p a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (P : Pt)
    (hP : (Curve p a b).Nonsingular (toRaw p P)) {R : Option Pt} (h : finishN n P = some R) :
    Represents a b R (Jacobian.Point.toAffine (Curve p a b) (toRaw p P)) := by
  unfold finishN at h
  split at h
  · next hz =>
    cases h
    have hz0 : toRaw p P 2 = 0 := by
      simp [toRaw, beq_iff_eq.mp hz]
    exact Jacobian.Point.toAffine_of_Z_eq_zero hz0
  · split at h
    · next hgood =>
      cases h
      exact ⟨gcd_ne_zero hp (beq_iff_eq.mp hgood), hP, rfl⟩
    · contradiction

theorem toRaw_dblN {n p : ℕ} (hn : 0 < n) (hp : p ∣ n) (a b : ℕ) (P : Pt) :
    toRaw p (dblN n a P) = (Curve p a b).dblXYZ (toRaw p P) := by
  rcases P with ⟨x, y, z⟩
  funext i
  fin_cases i <;>
    simp [toRaw, dblN, cast_subm hn hp, Hex.ECPP.cast_mod hp,
      Jacobian.dblXYZ, Jacobian.dblY, Jacobian.negDblY, Jacobian.dblX, Jacobian.dblZ,
      Jacobian.dblU_eq, Jacobian.negY, shortCurve] <;> ring

theorem dbl_rep {n p a b : ℕ} [Fact p.Prime] (hn : 0 < n) (hp : p ∣ n)
    {R S : Option Pt} {U : (Curve p a b).toAffine.Point}
    (hR : Represents a b R U) (h : dblOpt n a R = some S) :
    Represents a b S (U + U) := by
  cases R with
  | none =>
    cases h; change U = 0 at hR; subst U; simp [Represents]
  | some P =>
    obtain ⟨hPz, hPn, rfl⟩ := hR
    have hadd := Jacobian.Point.toAffine_add hPn hPn
    have hnon := Jacobian.nonsingular_add hPn hPn
    have heq : (Curve p a b).add (toRaw p P) (toRaw p P) = toRaw p (dblN n a P) := by
      rw [Jacobian.add_of_equiv (Setoid.refl _), toRaw_dblN hn hp a b P]
    rw [heq] at hadd hnon
    rw [← hadd]
    exact finishN_rep hp _ hnon h

theorem addMix_rep {n p a b : ℕ} [Fact p.Prime] (hn : 0 < n) (hp : p ∣ n)
    {D S : Option Pt} {x2 y2 : ℕ} {U V : (Curve p a b).toAffine.Point}
    (hD : Represents a b D U)
    (hQ : Represents a b (some (x2 % n, y2 % n, 1)) V)
    (h : addMix n a D x2 y2 = some S) :
    Represents a b S (U + V) := by
  classical
  cases D with
  | none =>
    change U = 0 at hD; subst U
    simp [addMix] at h; subst S; simpa using hQ
  | some P =>
    rcases P with ⟨x1, y1, z1⟩
    obtain ⟨hPz, hPn, rfl⟩ := hD
    obtain ⟨hQz, hQn, rfl⟩ := hQ
    let P' := toRaw p (x1, y1, z1)
    let Q' := toRaw p (x2 % n, y2 % n, 1)
    have hQ0 : Q' 0 = (x2 : ZMod p) := by simp [Q', toRaw, Hex.ECPP.cast_mod hp]
    have hQ1 : Q' 1 = (y2 : ZMod p) := by simp [Q', toRaw, Hex.ECPP.cast_mod hp]
    have hQ2 : Q' 2 = 1 := by simp [Q', toRaw]
    have hP0 : P' 0 = (x1 : ZMod p) := rfl
    have hP1 : P' 1 = (y1 : ZMod p) := rfl
    have hP2 : P' 2 = (z1 : ZMod p) := rfl
    set z2 := z1 * z1 % n
    set u2 := x2 * z2 % n
    set s2 := y2 * (z2 * z1 % n) % n
    set hh := subm n x1 u2
    set rr := subm n y1 s2
    have hu2 : (u2 : ZMod p) = (x2 : ZMod p) * (z1 : ZMod p) ^ 2 := by
      simp only [u2, z2, Hex.ECPP.cast_mod hp, Nat.cast_mul]; ring
    have hs2 : (s2 : ZMod p) = (y2 : ZMod p) * (z1 : ZMod p) ^ 3 := by
      simp only [s2, z2, Hex.ECPP.cast_mod hp, Nat.cast_mul]; ring
    have hhh : (hh : ZMod p) = P' 0 * Q' 2 ^ 2 - Q' 0 * P' 2 ^ 2 := by
      dsimp only [hh]; rw [cast_subm hn hp, hu2, hP0, hP2, hQ0, hQ2]; ring
    have hrr : (rr : ZMod p) = P' 1 * Q' 2 ^ 3 - Q' 1 * P' 2 ^ 3 := by
      dsimp only [rr]; rw [cast_subm hn hp, hs2, hP1, hP2, hQ1, hQ2]; ring
    have hadd := Jacobian.Point.toAffine_add hPn hQn
    have hnon := Jacobian.nonsingular_add hPn hQn
    simp only [addMix] at h
    split at h
    · next he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      have hxx : P' 0 * Q' 2 ^ 2 = Q' 0 * P' 2 ^ 2 := by
        rw [← sub_eq_zero, ← hhh]
        change ((subm n x1 u2 : ℕ) : ZMod p) = 0
        rw [he.1, Nat.cast_zero]
      have hyy : P' 1 * Q' 2 ^ 3 = Q' 1 * P' 2 ^ 3 := by
        rw [← sub_eq_zero, ← hrr]
        change ((subm n y1 s2 : ℕ) : ZMod p) = 0
        rw [he.2, Nat.cast_zero]
      have heq := Jacobian.equiv_of_X_eq_of_Y_eq hPz hQz hxx hyy
      have hmap : (Curve p a b).add P' Q' = toRaw p (dblN n a (x1, y1, z1)) := by
        rw [Jacobian.add_of_equiv heq, toRaw_dblN hn hp a b]
      rw [hmap] at hadd hnon
      rw [← hadd]
      exact finishN_rep hp _ hnon h
    · split at h
      · next he =>
        simp only [Bool.or_eq_true, beq_iff_eq] at he
        have hneq : ¬ P' ≈ Q' := by
          rcases he with hxg | hyg
          · exact Jacobian.not_equiv_of_X_ne (sub_ne_zero.mp (hhh ▸ gcd_ne_zero hp hxg))
          · exact Jacobian.not_equiv_of_Y_ne (sub_ne_zero.mp (hrr ▸ gcd_ne_zero hp hyg))
        have hmap : (Curve p a b).add P' Q' = (Curve p a b).addXYZ P' Q' :=
          Jacobian.add_of_not_equiv hneq
        rw [hmap] at hadd hnon
        let u : (ZMod p)ˣ := Units.mk0 (P' 2) hPz
        have hsmul : toRaw p (addMixStep n (x1, y1, z1) hh rr u2) =
            u • (Curve p a b).addXYZ P' Q' := by
          have hAx := Jacobian.addX_eq' (P := P') (Q := Q') hPn.1 hQn.1
          have hAy := Jacobian.negAddY_eq' (W' := Curve p a b) P' Q'
          have hAz : Jacobian.addZ P' Q' = (hh : ZMod p) := by rw [Jacobian.addZ, hhh]
          simp only [Curve, shortCurve, hP0, hP1, hP2, hQ0, hQ1, hQ2, hAz,
            mul_one, one_pow, zero_mul, add_zero, sub_zero] at hAx hAy
          have hhh' : (hh : ZMod p) = (x1 : ZMod p) - (x2 : ZMod p) * (z1 : ZMod p) ^ 2 := by
            simpa [hP0, hP2, hQ0, hQ2] using hhh
          have hrr' : (rr : ZMod p) = (y1 : ZMod p) - (y2 : ZMod p) * (z1 : ZMod p) ^ 3 := by
            simpa [hP1, hP2, hQ1, hQ2] using hrr
          funext i
          fin_cases i
          · change ((subm n (subm n (rr * rr % n) (x1 * (hh * hh % n) % n)) (u2 * (hh * hh % n) % n) : ℕ) : ZMod p) =
              (u : ZMod p) ^ 2 * (Curve p a b).addX P' Q'
            simp only [cast_subm hn hp, Hex.ECPP.cast_mod hp, Nat.cast_mul, Units.val_mk0, u, hP2,
              Curve, shortCurve]
            rw [hu2, hrr']
            linear_combination -hAx
          · change ((subm n (rr * subm n (x1 * (hh * hh % n) % n)
                (subm n (subm n (rr * rr % n) (x1 * (hh * hh % n) % n)) (u2 * (hh * hh % n) % n)) % n)
                (y1 * (hh * hh % n * hh % n) % n) : ℕ) : ZMod p) =
              (u : ZMod p) ^ 3 * (Curve p a b).addY P' Q'
            have haddY : (Curve p a b).addY P' Q' = -(Curve p a b).negAddY P' Q' := by
              simp [Jacobian.addY, Jacobian.negY, Curve, shortCurve]
            rw [haddY]
            simp only [cast_subm hn hp, Hex.ECPP.cast_mod hp, Nat.cast_mul, Units.val_mk0, u, hP2,
              Curve, shortCurve]
            rw [hu2, hrr']
            linear_combination hAy + ((y1 : ZMod p) - (y2 : ZMod p) * (z1 : ZMod p) ^ 3) * hAx
          · change ((z1 * hh % n : ℕ) : ZMod p) = (u : ZMod p) * Jacobian.addZ P' Q'
            simp only [Hex.ECPP.cast_mod hp, Units.val_mk0, u, hAz, hP2]
            push_cast; rfl
        have hnon' : (Curve p a b).Nonsingular (toRaw p (addMixStep n (x1, y1, z1) hh rr u2)) := by
          rw [hsmul]; exact (Jacobian.nonsingular_of_equiv ⟨u, rfl⟩).mpr hnon
        have haff : Jacobian.Point.toAffine (Curve p a b)
            (toRaw p (addMixStep n (x1, y1, z1) hh rr u2)) =
            Jacobian.Point.toAffine (Curve p a b) ((Curve p a b).addXYZ P' Q') := by
          rw [hsmul]; exact Jacobian.Point.toAffine_of_equiv ⟨u, rfl⟩
        rw [← hadd, ← haff]
        exact finishN_rep hp _ hnon' h
      · contradiction

private theorem fiber_card (p a b : ℕ) [Fact p.Prime] (x : ZMod p) :
    letI := Fintype.ofFinite {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
    Fintype.card {y : ZMod p // (shortCurve p a b).toAffine.Equation x y} ≤ 2 := by
  classical
  let S := {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
  by_cases h : Nonempty S
  · let _ := h
    let z : S := Classical.choice h
    let f (y : S) : Bool := decide (y = z)
    have hf : Function.Injective f := by
      intro u v huv
      have hz (y : S) : y.val = z.val ∨ y.val = -z.val := by
        have he := y.property; have hze := z.property
        rw [Affine.equation_iff] at he hze; simp [shortCurve] at he hze
        have hprod : (y.val - z.val) * (y.val + z.val) = 0 := by linear_combination he.trans hze.symm
        rcases mul_eq_zero.mp hprod with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      by_cases hu : u = z
      · exact hu.trans (by simpa [f, hu] using huv.symm : v = z).symm
      · have hv : v ≠ z := by simpa [f, hu] using huv.symm
        apply Subtype.ext
        rcases hz u with e | e
        · exact (hu (Subtype.ext e)).elim
        · rcases hz v with d | d
          · exact (hv (Subtype.ext d)).elim
          · exact e.trans d.symm
    simpa using @Fintype.card_le_of_injective S Bool (Fintype.ofFinite S) _ f hf
  · let _ : IsEmpty S := not_nonempty_iff.mp h
    simp [S]

private theorem card_bound (p a b : ℕ) [Fact p.Prime]
    [(shortCurve p a b).toAffine.IsElliptic] [Fintype (shortCurve p a b).toAffine.Point] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let W := (shortCurve p a b).toAffine
  let S := Σ x : ZMod p, {y : ZMod p // W.Equation x y}
  let e : W.Point ≃ Option S := W.pointEquiv.trans
    (Equiv.optionCongr
      { toFun := fun xy => ⟨xy.val.1, xy.val.2, xy.property⟩
        invFun := fun xy => ⟨(xy.1, xy.2.val), xy.2.property⟩
        left_inv := by rintro ⟨⟨x,y⟩, h⟩; rfl
        right_inv := by rintro ⟨x,y,h⟩; rfl })
  let _ (x : ZMod p) := Fintype.ofFinite {y : ZMod p // W.Equation x y}
  rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_sigma]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => fiber_card p a b x)
  simpa [W, ZMod.card, mul_comm] using Nat.succ_le_succ hsum

theorem replay_rep {n p a b q x2 y2 : ℕ} [Fact p.Prime] (hn : 0 < n) (hp : p ∣ n)
    (V : (Curve p a b).toAffine.Point)
    (hQ : Represents a b (some (x2 % n, y2 % n, 1)) V) :
    ∀ (k : ℕ) {R S : Option Pt} (U : (Curve p a b).toAffine.Point),
      Represents a b R U → replay n a q x2 y2 k R = some S →
      Represents a b S ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, U, hR, h => by
    simp only [replay, Option.some.injEq] at h; subst S; simpa [Nat.mod_one] using hR
  | k + 1, R, S, U, hR, h => by
    cases hD : dblOpt n a R with
    | none => simp [replay, hD] at h
    | some D =>
      have hDrep := dbl_rep hn hp hR hD
      cases hbit : q.testBit k with
      | false =>
        have hrec : replay n a q x2 y2 k D = some S := by simpa [replay, hD, hbit] using h
        have hrecRep := replay_rep hn hp V hQ k (U + U) hDrep hrec
        have hsc : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
            (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
          rw [Hex.ECPP.bit_mod_succ]; simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        exact hsc ▸ hrecRep
      | true =>
        cases hT : addMix n a D x2 y2 with
        | none => simp [replay, hD, hbit, hT] at h
        | some T =>
          have hrec : replay n a q x2 y2 k T = some S := by simpa [replay, hD, hbit, hT] using h
          have hTrep := addMix_rep hn hp hDrep hQ hT
          have hrecRep := replay_rep hn hp V hQ k ((U + U) + V) hTrep hrec
          have hsc : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [Hex.ECPP.bit_mod_succ]; simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]; abel
          exact hsc ▸ hrecRep

theorem shortCurve_elliptic_gcd {p n a b : ℕ} (prime : p.Prime) (hp3 : 3 < p) (hp : p ∣ n)
    (h : Nat.gcd (4 * a * a * a + 27 * b * b) n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let _ : Fact p.Prime := ⟨prime⟩
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 4 * a * a * a + 27 * b * b := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; linear_combination hz
    exact prime.not_dvd_one (h ▸ Nat.dvd_gcd hdiv hp)
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow (n := 4) (by simpa using (ZMod.natCast_eq_zero_iff 16 p).mp hz)
    have := Nat.le_of_dvd (by omega) h2; omega
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isShortNF]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)

theorem checkPrime {n q a x y : ℕ} (hq : q.Prime) (h : check n a x y q = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn3, hmod⟩, hcurve⟩, hdisc⟩, hsize⟩, hreplay⟩ := h
  set b := subm n (y * y % n) ((x * x % n * x + a * x) % n)
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hp : p ∣ n := Nat.minFac_dvd n
  have hpSq : p * p ≤ n := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  let _ : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hp hmod
  let _ : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic_gcd hpPrime hp3 hp hdisc
  let W := Curve p a b
  have hQeq : toRaw p (x % n, y % n, 1) = ![(x : ZMod p), (y : ZMod p), 1] := by
    funext i; fin_cases i <;> simp [toRaw, Hex.ECPP.cast_mod hp]
  have hqn : W.Nonsingular (toRaw p (x % n, y % n, 1)) := by
    rw [hQeq, Jacobian.nonsingular_some]
    exact Affine.equation_iff_nonsingular.mp (onCurve_reduced hp hcurve)
  let V := Jacobian.Point.toAffine W (toRaw p (x % n, y % n, 1))
  have hV0 : V ≠ 0 := by
    unfold V; rw [hQeq]
    exact (Jacobian.Point.toAffine_some (hQeq ▸ hqn)).trans_ne (Affine.Point.some_ne_zero _)
  have hQrep : Represents a b (some (x % n, y % n, 1)) V := ⟨by simp [hQeq], hqn, rfl⟩
  have hEnd : replay n a q x y (q.log2 + 1) none = some none := by
    split at hreplay <;> simp_all
  have hkill := replay_rep (by omega) hp V hQrep (q.log2 + 1) (U := 0) (by rfl) hEnd
  have hzero : q • V = 0 := by
    simpa [Represents, Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hkill
  classical
  let _ : Fintype (shortCurve p a b).toAffine.Point := Fintype.ofEquiv
    (Option {xy : ZMod p × ZMod p // (shortCurve p a b).toAffine.Nonsingular xy.1 xy.2})
    (shortCurve p a b).toAffine.nonsingularPointEquiv.symm
  have horder : q ≤ Fintype.card (shortCurve p a b).toAffine.Point :=
    prime_order_le_card hq hV0 hzero
  have guard := card_bound p a b
  have hsmall : q - 1 ≤ 2 * p := by omega
  have hsq := Nat.mul_self_le_mul_self hsmall
  rw [pow_two] at hsize
  nlinarith only [hsize, hsq, hpSq]

end
end FastJacobian

namespace OMA.A113889Witnesses

open OMA.S_oeis_a113889

-- The Lucas certificate checker is adapted from the accepted proof by @ehsanmok.
/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]; congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']; congr 2; omega

def stripPow (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if 1 < q && m % q == 0 then stripPow q f (m / q) else m

theorem dvd_stripPow {q r : ℕ} (hr : r.Prime) (hq : q.Prime) (hne : r ≠ q) :
    ∀ f m, r ∣ m → r ∣ stripPow q f m
  | 0, _, hm => hm
  | f + 1, m, hm => by
    simp only [stripPow]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hqm : m = q * (m / q) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)).symm
      rcases hr.dvd_mul.mp (hqm ▸ hm) with h1 | h2
      · exact (hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1)).elim
      · exact dvd_stripPow hr hq hne f (m / q) h2
    · exact hm

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List ℕ) : Bool :=
  1 < p &&
  (L.foldl (fun m q => stripPow q (m.log2 + 1) m) (p - 1) == 1) &&
  pmf (p.log2 + 1) a (p - 1) p == 1 &&
  L.all (fun q => pmf (p.log2 + 1) a ((p - 1) / q) p != 1)

theorem pratt {p a : ℕ} {L : List ℕ} (hc : chk p a L = true) (hL : ∀ q ∈ L, q.Prime) :
    p.Prime := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq, pmf_eq] at hc
  obtain ⟨⟨⟨hp, hstrip⟩, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    have hqL : q ∈ L := by
      by_contra hnot
      have hfold : ∀ (xs : List ℕ) (m : ℕ), (∀ s ∈ xs, s.Prime) → q ∉ xs → q ∣ m →
          q ∣ xs.foldl (fun m s => stripPow s (m.log2 + 1) m) m := by
        intro xs
        induction xs with
        | nil => intro _ _ _ hm; exact hm
        | cons s xs ih =>
          intro m hxs hqxs hm
          exact ih _ (fun t ht => hxs t (List.mem_cons_of_mem _ ht))
            (fun h => hqxs (List.mem_cons_of_mem _ h))
            (dvd_stripPow hq (hxs s (List.mem_cons_self ..))
              (fun h => hqxs (h ▸ List.mem_cons_self ..)) _ m hm)
      have := hfold L (p - 1) hL hnot hdvd
      rw [hstrip] at this
      exact hq.not_dvd_one this
    apply hall q hqL
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / q)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rwa [h1] at h2

def noDiv (n d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => if n < d * d then true else if n % d == 0 then false else noDiv n (d + 2) f

theorem noDiv_sound {n d f : ℕ} (h : noDiv n d f = true) (hd : 2 ≤ d) (hodd : d % 2 = 1) :
    ∀ k, d ≤ k → k * k ≤ n → k % 2 = 1 → ¬ k ∣ n := by
  induction f generalizing d with
  | zero => simp [noDiv] at h
  | succ f ih =>
    simp only [noDiv] at h
    split at h
    · intro k hdk hk; nlinarith
    · split at h
      · contradiction
      · rename_i _ hmod
        intro k hdk hk hko hkd
        by_cases hke : k = d
        · subst hke; exact hmod (beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hkd))
        · exact ih h (by omega) (by omega) k (by omega) hk hko hkd

def isPrimeSmall (n : ℕ) : Bool :=
  n == 2 || (2 < n && n % 2 == 1 && noDiv n 3 (n.sqrt / 2 + 1))

theorem isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨hn2, hodd⟩, hnd⟩
  · decide
  · refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm hmn hmd => ?_⟩
    by_cases hsq : m * m ≤ n
    · by_cases hmo : m % 2 = 0
      · have h2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hmo) hmd; omega
      · exact noDiv_sound hnd (by omega) rfl m (by omega) hsq (by omega) hmd
    · obtain ⟨k, hk⟩ := hmd
      have hkd : k ∣ n := ⟨m, by rw [mul_comm, hk]⟩
      have hk2 : 2 ≤ k := by nlinarith
      have hksq : k * k ≤ n := by nlinarith
      by_cases hko : k % 2 = 0
      · have h2 : 2 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hko) hkd; omega
      · exact noDiv_sound hnd (by omega) rfl k (by omega) hksq (by omega) hkd

def isKnown (proved : List ℕ) (p : ℕ) : Bool :=
  proved.any (· == p) || (p < 10000000 && isPrimeSmall p)

theorem isKnown_sound {proved : List ℕ} (hP : ∀ q ∈ proved, q.Prime) {p : ℕ}
    (h : isKnown proved p = true) : p.Prime := by
  simp only [isKnown, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨q, hq, rfl⟩ | ⟨_, hs⟩
  · exact hP q hq
  · exact isPrimeSmall_sound hs

def checkPratts : List (ℕ × ℕ × List ℕ) → List ℕ → Option (List ℕ)
  | [], acc => some acc
  | (p, a, L) :: rest, acc =>
    if chk p a L && L.all (isKnown acc) then checkPratts rest (p :: acc) else none

theorem checkPratts_sound : ∀ ts acc out,
    (∀ q ∈ acc, q.Prime) → checkPratts ts acc = some out → ∀ q ∈ out, q.Prime
  | [], acc, out, hacc, h => by cases h; exact hacc
  | (p, a, L) :: rest, acc, out, hacc, h => by
    simp only [checkPratts] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hp : p.Prime := pratt hc.1 (fun q hq => isKnown_sound hacc (hc.2 q hq))
      exact checkPratts_sound rest (p :: acc) out
        (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exact hp; exact hacc q hq) h
    · contradiction

private abbrev pf := prefixed

private def prattTable : List (ℕ × ℕ × List ℕ) := [
  (58655941,22,[2,3,5,7,71,281]), (pf 9 67,3,[2,3,13,17,58655941]), (pf 11 71,10,[2,3,5,7,11,13,37,101,9901]), (77777107,5,[2,3,11,149,719]), (77777113,10,[2,3,7,66137]), (77777131,15,[2,3,5,29,89399]), (pf 11 149,2,[2,3,47,179,9187,27953]), (20640127,3,[2,3,13,71,3727]), (pf 10 157,2,[2,94207,20640127]), (78699809,6,[2,11,47,67,71]), (pf 12 179,2,[2,4941421,78699809]), (77777197,6,[2,3,7,43,61,353]), (pf 6 227,2,[2,53,7337521]), (48611077,2,[2,3,29,41,3407]), (pf 6 233,3,[2,48611077]), (30298661,2,[2,5,7,43,719]), (97222222222157,2,[2,19,42221,30298661]), (pf 12 257,3,[2,97222222222157]), (pf 6 281,3,[2,5,7,139,1249]), (pf 6 311,11,[2,5,71,1095461]), (555555527,5,[2,31,8960573]), (pf 7 379,6,[2,7,555555527]), (pf 6 401,3,[2,5,3888887]), (77777443,5,[2,3,349,4127]), (1233393241,7,[2,3,5,283,36319]), (pf 11 461,2,[2,3,5,1051,1233393241]), (98928743,5,[2,11,4496761]), (pf 9 467,2,[2,3931,98928743]), (429687143,5,[2,29,37,200227]), (pf 15 503,5,[2,11,1459,56393,429687143]), (19936739,2,[2,19,73,7187]), (2791143461,10,[2,5,7,19936739]), (33493721533,5,[2,3,2791143461]), (12135337,5,[2,3,505639]), (48541349,2,[2,12135337]), (10873262177,6,[2,7,48541349]), (652395730621,6,[2,3,5,10873262177]), (0x22c054cd87f278db,2,[2,3,5,821,1609,4261,2965847]), (686589793,10,[2,3,7,1021711]), (0x91880cd39c91fd,2,[2,7,19,37,433,686589793]), (2436118637,2,[2,7,113,151,5099]), (311823185537,3,[2,2436118637]), (0xc3af600ae7b3,2,[2,3,5,23,311823185537])
]

private def ecppTable : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (pf 18 29,0x42e3626df1cf69e5a,0x7cc4e14ea96292be,0x1a1c72c825c3f692e,33493721533), (0x169f4adc8e646720967,0,0xe20f04c800de9a5063,0x913d15735b7c7e7571,652395730621), (0x959df1c817ffb61bf1621c560069,0,0x3b7c18483ccecd0d9be2467d19fa,0x2eb04a9c4710b7f14902c38aecd2,0), (0xf4d137922dac21ffc70f245eee5499246049,0x15e0228fc7c9b90b85b9ae872ec4dee6f315,0x9a1eba07e1e81d4cc6ee3bd62db8c3c12a2a,0x50429590e670acea07415af141342cfa389b,0), (0x778a2822604d0c99e4320d5c0f205a14be60cdb01,1,0x3d3913c799bafc983fc24e341a947524bedb9f3d5,0x3632351bebda9c7a591911aa1e7474ce0df90550b,0), (0x601fe553dc86150103624b7258d6af8925c9ec11164415,0xdc3bff74dd9cda00000,0x1523c69749c4f32ed8690b40b927231cb30a1ce3e16e6a,0x437d8d12ea9cf6d10a0a287b045ae2f66d3b26ed2bd3d1,0), (0x3ddd471582d3031090ef88d27c4a003de19797978e15cdfb31,0x312ad569219ae0ed61a276602da463a9acec75d6fdf267429a,0x35ba1386762540e9760d95a1fd06e2e88dfef7195c1d3d5c37,0xa258863d6f6a0e2b64ec993d41e3780e193817729271c176a,0), (0xe879851ed59cf18440a42026f5a00a764a36aa5fc3f38a6af771,0x9a8fe74877586382761a47f89a0a287c3bf7f7a19339717b992c,0xd804c0404d93433f45857c5bf786b797c6cb195aea698a81e134,0xe53410add05641bfe0c354b441cf5dcd5e8bcafc655a7e234455,0), (pf 64 79,0x762ac4ca4c546643595b6cd7cd9e70db604f9a31c71c71c68ce3c73,0x5f718c93be8e86a0b4c1d581a4cf8dcc329c4ba5b6c74e0666c00a2,0x3e5a6356b9eee01f3942a86ddd11957bfea5be3fc8bc3c71a002a5d,0), (0x1eb52e969519c36b1001c59b,0,0x329c9ebf27de46983cb88c4,0xa34eb3b2c9e7c1be214ae15,0x22c054cd87f278db), (pf 36 163,0,0x189ff4f7ca8d2709a70495e1a3ab233f9,0xa5077afe2c3b7b5c4c0690ee8de49f55,0), (0x26b0adbc818c73c6442f05,0x26b0adbc818c73c6442f04,0x1fcf9f89ea6eb08f3fe28a,0x14226912967ec5add07370,0x91880cd39c91fd), (0x58ab1c7788ed821d9fe8c0f32b981f32c0a33969,0x2a52d506f9f47b3c1fcffbe14dce850122724d92,0x3a6ba599d999b15e7144e06bb3d83a2f9db4cab,0x4726183200b51f1313e1588f0dcf7195baee3847,0), (0x296878c585e034541b2f82e9256319d17a73461ed25f58c11,0,0x1ede0d78b1d0b54db81ad8369c5857803e0ae84e3cfd6cb24,0x170922ea3fc4061758123da605376261e3f3fe3fb71d92741,0), (0xddb09b541bff2e7a6b272412e824f9b27ab22f5f28f2a8d878bb65489,0xd59feaf311003ceeb60382bc82f0df738db58dc6d4b50f29980dab593,0x87fd01892d087947ff96572c238070306eb01f25516fe4feded3b3079,0xc23ec162130d11bcb8a3e397e82fc2df2b59c4fc8c075ed11d3bedd32,0), (0x313676b0931b31004f0962755d917fa8ced9bcbe0729262d17fb9fc7bdbcf934f5,0x2aa39c6904da5dab0ddae90b7f5ebaa960a5e22c93a69ca89541b80e4263ada84f,0x21fdc963d1ee101865d3d8f58ba04c424ead6b04308707042982b5d11c0d8c28d1,0x299bbc0566fe81de7c17f89b1195532753074b19bdae85d4b33a23b9030c7fedd,0), (0x3dfe5fefbc7f1d83b0cb23a9e4140bc39a644e5dd6c4e0edee512c16f825e284cc0a9c1b,0,0x347e6d7b58772dbadaa85ae840d62152563bd8771ab22b3522fdc5d5413a10c0ae0f5b16,0x1135a110b1175c95414c7dac0e3b2c0410b97fe24988ce8d9f2fd83d4e58b74aadfd2501,0), (0x100687f778873b5163eebd8a0c4883adaf4403467e2b4d4085827421d99a3573394d491b88fa32f9c613,0,0x9d034cde3661ac995b9a39167f765987e08268da0ee8e825ea456508db15225f8b4e6833edaa752dbd8,0xaf28bb2725f32f3ebaaf63c8f1f89300b8a3a8d9a445039233a4a7e7682ec480f5cb91b7fb6d300222f,0), (0x4ad27e522d7d63b3c1d46a72c9d990ccac8e4c4ae097faee32b2e0fbab058506af55cbe917d23eb1a82b05d,51667875,0x21e319fa125d94f5b8ae09d1c654006b2d097121904f56db1e81c3727de5c884e050f549949bb58b0b18bba,0x225cb1e84af6ad335dd72d8b47c18652033c7263f7f43108e67da5d9aa8a641e22a657ed08edbf7bc708bb1,0), (0x1445320392cd87149328f2ea69d1aa32f252427ad0c9918c0c9a629f8c62591f89e8634f6e76861508355cca11d0edd89,0x42ff96234e3e51383a2b9523609448d07498509314639ffc0c56bb0c694c38bb6744be83eb0fafceecee9a04660fa04,0x26cb7c6c85e4fd695549e188d499eda636ba1a39ebdcdb83848e541a97b63f7409204f71d305f36744ff85ec41b24c,0x72c2619a9dc47d2522c584923bf106487b8c1ce040463b0a65403ee1ef64adb0b86c09d40e1139228b05d2033925939e,0), (0x1826709641e6ddef8353c9694812cbc6b2b4013452c02667da68ac80cd791f30a138b458b25b2fa70afdeb679be52fa587f1,1,0xac1dfc4750e64cbbdbba23069fae56f7db32907edfe031285bbffbcc9829e157190a219a29d1eeeddd2680cf06e46d38140,0x11d7c4a86554be11fe487207855b29145910f247836350f71a02de5e117194f56dfbbf7626615514a7b68a37ea5136daff8,0), (0x6a6370e1663e3e0836bacde232ee12b5d9bde60bb5fce2e52cbf1eef238f6a0777e2f1dcf5dcd9e44b88ba2e7b447cbd9adfdd5f2f6443,0,0x5fb54fa660f1c378bd1d87b1af82519ab4f2eff074aab3153355d8217b87bc80358e6b4ebc3a13544861708a785fe2a509a8a0125bfd93,0x2da074c950d7245d7576a5743abd9d8164934a2bcf04cccf18da43b0ae14217e0731480b7f4171a637ec55e926e3805877d1e75a79182c,0), (0x24107e8b4df1d1ad16aef7786e27bee5e5f9d42e0c025ab47501f1bbcfb899d3f5cd4fecc66ec7e1d03d67607171547b6872bf2e8aa2dd04b06d9,0x24107e8b4df1d1ad16aef7786e27bee5e5f9d42e0c025ab47501f1bbcfb899d3f5cd4fecc66ec7e1d03d67607171547b6872bd251e7d1f14b06d9,0xf41aa3edec53869669e3f70fdf8954400bea17528e74f880f1f4fd91d6d41a852ce7dad8a5ac2244541edabd929c9db1196dc77e338ad8e503e1,0x1667ae2c498193a86cd74c1b3eb038ece55933c8650cfdf31df9d35579585868a8a8cc0ae6dfcd5f08b51090b54e20d8a96cd5745cfc43610a42d,0), (pf 141 367,0x22c018e918ae25cb5289f49f7a24636fd319d1fc0246a3d44c72a85805a391798f26b428556b8c5fd09e66ea78ea3f03a874dea10c3eca75a8b9b0f0,0x122114d61fd2109f5c0934eb8ad51efc0b028b0a5d40d9b65b2e583939f11655e0ee5e6b578b87f3aa60cbb55b6bc3f70363e4e1067002871746fe5b,0x38c8bd860d75836b2f7624dff2358f27b9afcf4020c233467187315d2330b66df678c1c5547f7e49e34209be36756f4176af7e93bf6e4cc22047c4f7,0), (0x3cd292b549d9614be54bd5,0,0x3025d8bd868948e50ddaa3,0x1623f51b0015dec5654583,0xc3af600ae7b3), (0x22367285f98768640cdc1cf,0,0x40c8b09e005b5cb0289e3,0xe7817c92c9a2ef1d7f435a,0), (pf 28 439,0x622b5afc8ccea9e2fa20671b1f,0x4240bb001b4bba7753b0ac86cd,0x24faa5a10f8ca267532bf74b7c,0)
]

private def ks : List ℕ := [3,3,2,1,2,18,3,4,2,1,3,2,2,1,9,11,1,64,3,2,1,2,1,5,1,5,1,5,2,4,11,1,10,36,2,3,12,3,2,1,5,3,1,4,6,1,6,2,3,3,12,2,2,4,3,6,1,0,1,6,3,2,1,4,2,1,3,2,141,3,7,2,3,4,6,4,2,3,2,1,28,5,0,1,11,3,9,2,1,2,1,15,2,2,1,1]

private def ps542 : List ℕ := (List.range 542).filter (fun k => decide k.Prime)

private theorem count_eq_filter (m : ℕ) :
    Nat.count Nat.Prime m = ((List.range m).filter (fun k => decide k.Prime)).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : m.Prime <;> simp [h]

private theorem count_filter_aux (m : ℕ) :
    ∀ (i : ℕ) (hi : i < ((List.range m).filter (fun k => decide k.Prime)).length),
      let p := ((List.range m).filter (fun k => decide k.Prime))[i]
      p.Prime ∧ Nat.count Nat.Prime p = i := by
  induction m with
  | zero => intro i hi; simp at hi
  | succ m ih =>
    intro i hi
    simp only [List.range_succ, List.filter_append] at hi ⊢
    by_cases hm : m.Prime
    · have hflt : List.filter (fun k => decide k.Prime) [m] = [m] := by simp [hm]
      simp only [hflt] at hi ⊢
      by_cases hlt : i < ((List.range m).filter (fun k => decide k.Prime)).length
      · rw [List.getElem_append_left hlt]; exact ih i hlt
      · have heq : i = ((List.range m).filter (fun k => decide k.Prime)).length := by
          simp only [List.length_append, List.length_singleton] at hi; omega
        subst heq
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        exact ⟨hm, count_eq_filter m⟩
    · have hflt : List.filter (fun k => decide k.Prime) [m] = [] := by simp [hm]
      simp only [hflt, List.append_nil] at hi ⊢
      exact ih i hi

private theorem prime_eq_ps542 {n : ℕ} (hn2 : n - 1 < ps542.length) :
    prime n = ps542[n - 1] := by
  unfold ps542 at hn2 ⊢
  have ⟨hp, hc⟩ := count_filter_aux 542 (n - 1) hn2
  simpa only [prime, hc] using Nat.nth_count (p := Nat.Prime) hp

private theorem getElem_bang_eq (L : List ℕ) (j : ℕ) (hj : j < L.length) : L[j]! = L[j] :=
  getElem!_pos L j hj

private def ecppQ (i : ℕ) : ℕ :=
  let (_, _, _, _, q0) := ecppTable[i]!
  if q0 == 0 then (ecppTable[i - 1]!).1 else q0

private def ecppCheckAt (i : ℕ) : Bool :=
  let (n, a, x, y, _) := ecppTable[i]!
  FastJacobian.check n a x y (ecppQ i)

private theorem ecpp_ok : ∀ i : Fin 27, ecppCheckAt i.1 = true := by
  intro i; fin_cases i <;> decide +kernel

private def checkLinks : Bool :=
  match checkPratts prattTable [] with
  | none => false
  | some acc =>
    let all := ecppTable.map (·.1) ++ acc
    (ecppTable.length == 27) && (ps542.length == 100) && (ks.length == 96) &&
    (List.range 27).all (fun i =>
      let (_, _, _, _, q0) := ecppTable[i]!
      if q0 == 0 then 0 < i else isKnown acc q0) &&
    (List.range 96).all (fun i =>
      let n := i + 5
      n == 62 || n == 87 ||
      (1 ≤ ks[i]! && isKnown all (prefixed ks[i]! ps542[n - 1]!)))

private theorem links_ok : checkLinks = true := by decide +kernel

end OMA.A113889Witnesses

open OMA.A113889Witnesses in
theorem OMA.solution : OMA.R_oeis_a113889_R1_H1_R1.H1 := by
  intro n hlo hhi h62 h87
  have h := links_ok
  unfold checkLinks at h
  cases hp : checkPratts prattTable [] with
  | none => simp [hp] at h
  | some acc =>
    rw [hp] at h
    dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨helen, hps⟩, hks⟩, heq⟩, hall⟩ := h
    have hacc : ∀ q ∈ acc, q.Prime := checkPratts_sound prattTable [] acc (by simp) hp
    have hecpp : ∀ i : ℕ, i < 27 → (ecppTable[i]!).1.Prime := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hli := heq 0 hi
        have hci := ecpp_ok ⟨0, hi⟩
        unfold ecppCheckAt ecppQ at hci
        rcases hrow : ecppTable[0]! with ⟨m, a, x, y, q0⟩
        rw [hrow] at hli hci
        dsimp only at hli hci
        by_cases hq0 : q0 = 0
        · simp [hq0] at hli
        · have hq0b : (q0 == 0) = false := beq_false_of_ne hq0
          simp only [hq0b, Bool.false_eq_true, ↓reduceIte] at hci
          simp only [hq0, ↓reduceIte] at hli
          exact FastJacobian.checkPrime (isKnown_sound hacc hli) hci
      | succ i ih =>
        intro hi
        have hli := heq (i + 1) hi
        have hci := ecpp_ok ⟨i + 1, hi⟩
        unfold ecppCheckAt ecppQ at hci
        rcases hrow : ecppTable[i + 1]! with ⟨m, a, x, y, q0⟩
        rw [hrow] at hli hci
        dsimp only at hli hci
        by_cases hq0 : q0 = 0
        · have hq0b : (q0 == 0) = true := beq_iff_eq.mpr hq0
          simp only [hq0b, ↓reduceIte, Nat.add_sub_cancel] at hci
          exact FastJacobian.checkPrime (ih (by omega)) hci
        · have hq0b : (q0 == 0) = false := beq_false_of_ne hq0
          simp only [hq0b, Bool.false_eq_true, ↓reduceIte] at hci
          simp only [hq0, ↓reduceIte] at hli
          exact FastJacobian.checkPrime (isKnown_sound hacc hli) hci
    have hprimes : ∀ q ∈ ecppTable.map (·.1) ++ acc, q.Prime := by
      intro q hq
      rcases List.mem_append.mp hq with hm | hm
      · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
        have hget : ecppTable[i]! = ecppTable[i] := getElem!_pos ecppTable i hi
        rw [← hget]
        exact hecpp i (helen ▸ hi)
      · exact hacc q hm
    have hi : n - 5 < 96 := by omega
    have hn5 : n - 5 + 5 = n := by omega
    have hitem := hall (n - 5) hi
    rw [hn5] at hitem
    rcases hitem with h1 | h1
    · rcases h1 with rfl | rfl
      · exact absurd rfl h62
      · exact absurd rfl h87
    · have hpn : n - 1 < ps542.length := by rw [hps]; omega
      refine ⟨ks[n - 5]!, h1.1, ?_⟩
      rw [prime_eq_ps542 hpn, ← getElem_bang_eq ps542 (n - 1) hpn]
      exact isKnown_sound hprimes h1.2
