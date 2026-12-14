import OMAReductions.R_oeis_a339268_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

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

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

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

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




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




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

/- The Pocklington verifier is adapted from LostBee’s Apache-2.0 proof of sibling H1 (PR 44922).
The elliptic and Pocklington verifiers above and below are reused from the checked
OeisA38771.conjecture2.R1.H1.R1.H4 proof in this repository. -/
namespace PfA38771

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771

/-! The numerical witness list is taken from the OEIS A339268 b-file.
We verify both the prime-index bound and every witness independently in the kernel.
PARI/GP supplies elliptic certificate data for the nine witnesses exceeding 64 bits.
Reduction by @goldjoshua81-dev. Certificate assembly and finite proof by @Falcury. -/
namespace BitInverseFinite

open OMA.S_oeis_a339268

/-- The project conjecture is exactly a prime of the specified form with the
right binary length. The power is one larger than the leading-bit exponent. -/
theorem project_iff (n q : ℕ) (hq : Nat.nth Nat.Prime (n-1)=q) :
    0 < a n ↔ ∃ k : ℕ, 2*q+1 ≤ 2^k ∧ (2^(k+1)-(2*q+1)).Prime := by
  classical
  have pos_iff : 0 < a n ↔ ∃ p, Good n p := by
    unfold a
    split <;> rename_i h
    · have hp := (Nat.find_spec h).1.pos
      exact ⟨fun _ => h,fun _ => by exact_mod_cast hp⟩
    · simp [h]
  rw [pos_iff]
  constructor
  · rintro ⟨p,hp,he⟩
    let k := Nat.log 2 p
    have hb : 2^k ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have ht : p < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) p
    change 2^(k+1)-1-p=2*Nat.nth Nat.Prime (n-1) at he
    rw [hq] at he
    have hd : 2^(k+1)=2^k*2 := pow_succ _ _
    exact ⟨k,by omega,by rwa [show 2^(k+1)-(2*q+1)=p by omega]⟩
  · rintro ⟨k,hk,hp⟩
    let p := 2^(k+1)-(2*q+1)
    have hpow : 2^(k+1)=2^k*2 := pow_succ _ _
    have hlog : Nat.log 2 p=k := Nat.log_eq_of_pow_le_of_lt_pow (by dsimp [p]; omega) (by dsimp [p]; omega)
    refine ⟨p,hp,?_⟩
    unfold invBits
    rw [hlog,hq]
    dsimp [p]; omega

private def scan (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (d*d) then true
    else if Nat.beq (p % d) 0 then false else scan p fuel (d+1)

private theorem scan_spec (p fuel d : ℕ) : scan p fuel d = true ↔
    ∀ m, d ≤ m → m < d + fuel → m*m ≤ p → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero => simp [scan]; omega
  | succ fuel ih =>
    simp only [scan, Nat.blt_eq, Nat.beq_eq]
    by_cases h : p < d*d
    · simp only [if_pos h, true_iff]
      intro m hdm _ hm
      have := Nat.mul_le_mul hdm hdm
      omega
    · simp only [if_neg h]
      by_cases hd : p % d = 0
      · simp only [if_pos hd, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd)
      · rw [if_neg hd, ih]
        constructor
        · intro tail m hm hb hsq
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact fun hz => hd (Nat.mod_eq_zero_of_dvd hz)
          · exact tail m hlt (by omega) hsq
        · intro hall m hm hb hsq
          exact hall m (by omega) (by omega) hsq

private def trialPrime (p : ℕ) : Bool := Nat.ble 2 p && scan p p 2

private theorem trialPrime_spec (p : ℕ) : trialPrime p = true ↔ p.Prime := by
  rw [trialPrime, Bool.and_eq_true, Nat.ble_eq, scan_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun m hm hroot => h m hm ?_ (Nat.le_sqrt.mp hroot)⟩
    have := Nat.sqrt_le_self p
    omega
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun m hm _ hsq => h m hm (Nat.le_sqrt.mpr hsq)⟩

-- A finite word represents multiples of p if shifting it p places and restoring
-- bit zero reproduces the word after truncation to its original width.
private theorem periodic_spec {word p width : Nat} (hp : 0 < p)
    (cert : word = (1 ||| (word <<< p)) % (2^width)) (i : Nat) (hi : i < width) :
    word.testBit i = true ↔ p ∣ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hb := congrArg (fun w : Nat => w.testBit i) cert
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_or, Nat.testBit_shiftLeft] at hb
    rw [hb, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hn : i = 0
    · subst i
      simp
    · simp only [hn, false_or]
      by_cases hpi : p ≤ i
      · have hlt : i-p < i := by omega
        rw [and_iff_right hpi, ih (i-p) hlt (by omega)]
        have he : i-p+p = i := by omega
        calc p ∣ i-p ↔ p ∣ (i-p)+p := (Nat.dvd_add_left (Nat.dvd_refl p)).symm
             _ ↔ p ∣ i := by rw [he]
      · simp only [hpi, false_and, false_iff]
        intro hd
        exact hpi (Nat.le_of_dvd (by omega) hd)

private def geometricMask (p width : Nat) : Nat :=
  ((2^(p*(width/p+1))-1)/(2^p-1)) % (2^width)

private def basis : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def periodOK (p : Nat) : Bool :=
  let w := geometricMask p 7920
  Nat.beq w ((1 ||| (w <<< p)) % (2^7920))

private theorem periodChecked : basis.all periodOK = true := by decide +kernel

private def unionMask : List Nat → Nat
  | [] => 0
  | p :: ps => geometricMask p 7920 ||| unionMask ps

private theorem union_spec (ps : List Nat) (i : Nat) (hi : i < 7920)
    (hall : ∀ p, p ∈ ps → 0 < p ∧ periodOK p = true) :
    (unionMask ps).testBit i = true ↔ ∃ p, p ∈ ps ∧ p ∣ i := by
  induction ps with
  | nil => simp [unionMask]
  | cons p ps ih =>
    have hp := hall p (by simp)
    have hc : geometricMask p 7920 = (1 ||| (geometricMask p 7920 <<< p)) % (2^7920) := Nat.beq_eq.mp hp.2
    have ht := ih (fun q hq => hall q (by simp [hq]))
    rw [unionMask, Nat.testBit_or, Bool.or_eq_true, periodic_spec hp.1 hc i hi, ht]
    constructor
    · rintro (hd | ⟨q,hq,hd⟩)
      · exact ⟨p, by simp, hd⟩
      · exact ⟨q, by simp [hq], hd⟩
    · rintro ⟨q,hq,hd⟩
      rcases List.mem_cons.mp hq with he | hm
      · exact Or.inl (he ▸ hd)
      · exact Or.inr ⟨q,hm,hd⟩

private def primeBits : Nat := 0x8008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private theorem splitMask : primeBits >>> 90 =
    (2^7830-1) ^^^ (unionMask basis >>> 90) := by decide +kernel

private theorem basisData : basis.all (fun p => trialPrime p && Nat.ble p 89) = true := by decide +kernel

private theorem basis_mem (p : Fin 90) : trialPrime p = true → p.val ∈ basis := by
  revert p
  decide +kernel

private theorem smallBits (p : Fin 90) : primeBits.testBit p = trialPrime p := by
  revert p
  decide +kernel

private theorem bit_spec (p : Nat) (hb : p < 7920) : primeBits.testBit p = true ↔ p.Prime := by
  by_cases h : p ≤ 89
  · have hs := smallBits ⟨p, by omega⟩
    exact hs ▸ trialPrime_spec p
  · have hd (q : Nat) (hq : q ∈ basis) : q.Prime ∧ q ≤ 89 := by
      have hh := List.all_eq_true.mp basisData q hq
      simpa only [Bool.and_eq_true, Nat.ble_eq, trialPrime_spec] using hh
    have hb' := union_spec basis p hb (fun q hq => ⟨(hd q hq).1.pos, List.all_eq_true.mp periodChecked q hq⟩)
    have he := congrArg (fun w : Nat => w.testBit (p-90)) splitMask
    have hidx : 90 + (p-90) = p := by omega
    have hs : p-90 < 7830 := by omega
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hs, hidx, Bool.true_xor] at he
    rw [he, Bool.not_eq_true', ← Bool.not_eq_true, not_congr hb']
    constructor
    · intro hn
      by_contra hp
      have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hp
      have hm : p.minFac ≤ 89 := by
        by_contra! h'
        have hl : 90 ≤ p.minFac := by omega
        have hs' := Nat.mul_le_mul hl hl
        rw [pow_two] at hf
        omega
      have hq := Nat.minFac_prime (by omega : p ≠ 1)
      exact hn ⟨p.minFac, basis_mem ⟨p.minFac, Nat.lt_succ_of_le hm⟩ ((trialPrime_spec _).mpr hq), Nat.minFac_dvd _⟩
    · rintro hp ⟨q,hq,hdvd⟩
      have heq := (Nat.prime_dvd_prime_iff_eq (hd q hq).1 hp).mp hdvd
      exact h (heq ▸ (hd q hq).2)


private theorem count_congr_lt {f g : Nat → Prop} [DecidablePred f] [DecidablePred g]
    (n : Nat) (h : ∀ j, j < n → (f j ↔ g j)) : Nat.count f n = Nat.count g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun j hj => h j (by omega))]
    by_cases hn : f n
    · rw [if_pos hn, if_pos ((h n (by omega)).mp hn)]
    · rw [if_neg hn, if_neg (fun hg => hn ((h n (by omega)).mpr hg))]

private def wordCount (w len : Nat) : Nat := Nat.count (fun j => w.testBit j = true) len

private theorem wordCount_add (w a b : Nat) :
    wordCount w (a+b) = wordCount w a + wordCount (w >>> a) b := by
  simp only [wordCount, Nat.count_add, Nat.testBit_shiftRight]

private theorem wordCount_mod (w n k : Nat) (h : n ≤ k) :
    wordCount (w % (2^k)) n = wordCount w n := by
  apply count_congr_lt
  intro j hj
  simp only [Nat.testBit_mod_two_pow, decide_eq_true (by omega : j < k), Bool.true_and]

private def byteTable : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def byteWeight (w : Nat) := (byteTable >>> (4*(w%256))) % 16

private theorem byteTable_spec (v : Fin 256) : byteWeight v = wordCount v 8 := by
  revert v
  decide +kernel

private theorem byteWeight_spec (w : Nat) : byteWeight w = wordCount w 8 := by
  have hh := byteTable_spec ⟨w%256, Nat.mod_lt _ (by decide)⟩
  change byteWeight (w%256) = wordCount (w%256) 8 at hh
  have hw := wordCount_mod w 8 8 (by decide)
  change wordCount (w%256) 8 = _ at hw
  rw [← hw, ← hh]
  simp [byteWeight]

private def byteSum : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, w => byteWeight w + byteSum k (w >>> 8)

private theorem byteSum_spec (k w : Nat) : byteSum k w = wordCount w (8*k) := by
  induction k generalizing w with
  | zero => simp [byteSum, wordCount]
  | succ k ih =>
    rw [byteSum, ih, byteWeight_spec, show 8*(k+1) = 8+8*k by omega, wordCount_add]

private def prefixWeight (w len : Nat) : Nat :=
  byteSum (len/8) w + wordCount (w >>> (8*(len/8))) (len%8)

private theorem prefixWeight_spec (w len : Nat) : prefixWeight w len = wordCount w len := by
  rw [prefixWeight, byteSum_spec, ← wordCount_add, Nat.div_add_mod]



set_option maxRecDepth 8192 in
private theorem enough : Nat.count Nat.Prime 7920 = 1000 := by
  have he : Nat.count Nat.Prime 7920 = wordCount primeBits 7920 :=
    count_congr_lt _ fun j hj => (bit_spec j hj).symm
  rw [he, ← prefixWeight_spec]
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c1 : Nat.Prime 109 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c2 : Nat.Prime 73 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c3 : Nat.Prime 37 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c4 : Nat.Prime 3 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c0 : Nat.Prime 549755813881 := PfA38771.pock_of _ 69160 3 39 [(109, 1), (73, 1), (37, 1), (3, 3)] ⟨c1, c2, c3, c4, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c11 : Nat.Prime 97 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c12 : Nat.Prime 5 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c10 : Nat.Prime 1324051 := PfA38771.pock_of _ 546 2 21 [(97, 1), (5, 2)] ⟨c11, c12, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c13 : Nat.Prime 4289 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c9 : Nat.Prime 589567341293503 := PfA38771.pock_of _ 103818 2 50 [(1324051, 1), (4289, 1)] ⟨c10, c13, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c8 : Nat.Prime 0x293ed1d3f4ff17a4b95 :=
  Hex.ECPP.compact_sound _ 0x0 0x13e2abf575124ab0c6d 0x6942d359932c708ea6 0x2183557f2efbf c9 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c7 : Nat.Prime 0x32af4a7f90b4d88a70695901521fe2d :=
  Hex.ECPP.compact_sound _ 0x24276d1e3861a1ddcf70ca5545e0309 0x4d8aacee47aa91d16196ee62cee053 0x1299ebf2aa46422af90fa717c5e23e2 0x293ed1d3f4ff17a4b95 c8 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c6 : Nat.Prime 0x21a86778b61817cc115b375e1f73bb7e1 :=
  Hex.ECPP.compact_sound _ 0x1baba937656a6e214663a6b216af13f01 0xa1e48a804bf60b7ed445873ec23a1134 0x29938f8d70ee9fbdabce5273ec476e66 0x32af4a7f90b4d88a70695901521fe2d c7 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c5 : Nat.Prime 0xfffffffffffffffffffffffffffffffffcf5 :=
  Hex.ECPP.compact_sound _ 0x12f25a49b8688b083b24ff294b1d9c2e7bd8 0xc5cca1e815556423587de4386036af470618 0x1495b939bc3b8b1f53ed4ec7c2484bdc59ee 0x21a86778b61817cc115b375e1f73bb7e1 c6 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c15 : Nat.Prime 2063 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c16 : Nat.Prime 107 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c14 : Nat.Prime 16776317 := PfA38771.pock_of _ 76 2 24 [(2063, 1), (107, 1)] ⟨c15, c16, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c19 : Nat.Prime 84181 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c18 : Nat.Prime 3568937677 := PfA38771.pock_of _ 42396 2 32 [(84181, 1)] ⟨c19, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c17 : Nat.Prime 281474976709637 := PfA38771.pock_of _ 78868 2 48 [(3568937677, 1)] ⟨c18, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c21 : Nat.Prime 127 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c22 : Nat.Prime 79 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c20 : Nat.Prime 16775177 := PfA38771.pock_of _ 1672 2 24 [(127, 1), (79, 1)] ⟨c21, c22, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c24 : Nat.Prime 2777 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c25 : Nat.Prime 151 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c23 : Nat.Prime 8386541 := PfA38771.pock_of _ 20 2 23 [(2777, 1), (151, 1)] ⟨c24, c25, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c27 : Nat.Prime 211 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c28 : Nat.Prime 101 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c26 : Nat.Prime 268433357 := PfA38771.pock_of _ 12596 2 28 [(211, 1), (101, 1)] ⟨c27, c28, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c30 : Nat.Prime 135283 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c29 : Nat.Prime 16775093 := PfA38771.pock_of _ 124 2 24 [(135283, 1)] ⟨c30, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c35 : Nat.Prime 8537 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c34 : Nat.Prime 2202547 := PfA38771.pock_of _ 258 2 22 [(8537, 1)] ⟨c35, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c33 : Nat.Prime 8810189 := PfA38771.pock_of _ 4 2 24 [(2202547, 1)] ⟨c34, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c32 : Nat.Prime 687194743 := PfA38771.pock_of _ 78 2 30 [(8810189, 1)] ⟨c33, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c31 : Nat.Prime 68719474301 := PfA38771.pock_of _ 100 2 36 [(687194743, 1)] ⟨c32, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c37 : Nat.Prime 68749 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c36 : Nat.Prime 16774757 := PfA38771.pock_of _ 244 2 24 [(68749, 1)] ⟨c37, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c40 : Nat.Prime 36523 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c41 : Nat.Prime 449 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c39 : Nat.Prime 3673337249 := PfA38771.pock_of _ 224 2 32 [(36523, 1), (449, 1)] ⟨c40, c41, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c38 : Nat.Prime 4503599627367977 := PfA38771.pock_of _ 1226024 2 52 [(3673337249, 1)] ⟨c39, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c43 : Nat.Prime 3449 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c44 : Nat.Prime 2 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c42 : Nat.Prime 33551873 := PfA38771.pock_of _ 19 3 25 [(3449, 1), (2, 9)] ⟨c43, c44, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c46 : Nat.Prime 857 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c47 : Nat.Prime 47 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c45 : Nat.Prime 2094509 := PfA38771.pock_of _ 52 2 21 [(857, 1), (47, 1)] ⟨c46, c47, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c51 : Nat.Prime 373 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c50 : Nat.Prime 1870223 := PfA38771.pock_of _ 46 2 21 [(373, 1), (109, 1)] ⟨c51, c1, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c49 : Nat.Prime 17179868479 := PfA38771.pock_of _ 9186 2 34 [(1870223, 1)] ⟨c50, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c48 : Nat.Prime 68719473917 := PfA38771.pock_of _ 4 2 36 [(17179868479, 1)] ⟨c49, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c53 : Nat.Prime 18233 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c52 : Nat.Prime 16774361 := PfA38771.pock_of _ 920 2 24 [(18233, 1)] ⟨c53, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c56 : Nat.Prime 23159 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c57 : Nat.Prime 6577 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c55 : Nat.Prime 191309829209 := PfA38771.pock_of _ 1256 2 38 [(23159, 1), (6577, 1)] ⟨c56, c57, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c54 : Nat.Prime 0xfffffffffffffff4c1 :=
  Hex.ECPP.compact_sound _ 0x60578df8ea99acca04 0x10711a5cda3a700b20 0x632d70da20401a311a 0x2c8af45459 c55 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c61 : Nat.Prime 29033 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c60 : Nat.Prime 4761413 := PfA38771.pock_of _ 164 2 23 [(29033, 1)] ⟨c61, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c59 : Nat.Prime 19521793301 := PfA38771.pock_of _ 4100 2 35 [(4761413, 1)] ⟨c60, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c58 : Nat.Prime 4503599627367497 := PfA38771.pock_of _ 230696 2 52 [(19521793301, 1)] ⟨c59, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c64 : Nat.Prime 2273 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c65 : Nat.Prime 61 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c63 : Nat.Prime 6100733 := PfA38771.pock_of _ 44 2 23 [(2273, 1), (61, 1)] ⟨c64, c65, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c62 : Nat.Prime 268432253 := PfA38771.pock_of _ 44 2 28 [(6100733, 1)] ⟨c63, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c67 : Nat.Prime 8387 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c66 : Nat.Prime 16774001 := PfA38771.pock_of _ 2000 2 24 [(8387, 1)] ⟨c67, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c71 : Nat.Prime 5479 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c72 : Nat.Prime 257 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c70 : Nat.Prime 33794473 := PfA38771.pock_of _ 24 2 26 [(5479, 1), (257, 1)] ⟨c71, c72, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c69 : Nat.Prime 799644820127 := PfA38771.pock_of _ 23662 2 40 [(33794473, 1)] ⟨c70, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c68 : Nat.Prime 35184372085589 := PfA38771.pock_of _ 44 2 45 [(799644820127, 1)] ⟨c69, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c74 : Nat.Prime 6551 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c73 : Nat.Prime 8385281 := PfA38771.pock_of _ 1280 2 23 [(6551, 1)] ⟨c74, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c76 : Nat.Prime 5569 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c75 : Nat.Prime 16773829 := PfA38771.pock_of _ 3012 2 24 [(5569, 1)] ⟨c76, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c79 : Nat.Prime 5179 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c78 : Nat.Prime 2599859 := PfA38771.pock_of _ 502 2 22 [(5179, 1)] ⟨c79, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c77 : Nat.Prime 68719473089 := PfA38771.pock_of _ 26432 2 36 [(2599859, 1)] ⟨c78, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c81 : Nat.Prime 305023 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c80 : Nat.Prime 67105061 := PfA38771.pock_of _ 220 2 26 [(305023, 1)] ⟨c81, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c85 : Nat.Prime 18311 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c84 : Nat.Prime 226470449 := PfA38771.pock_of _ 12368 2 28 [(18311, 1)] ⟨c85, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c83 : Nat.Prime 1168698940300909 := PfA38771.pock_of _ 5160492 2 51 [(226470449, 1)] ⟨c84, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c82 : Nat.Prime 18446744073709547657 := PfA38771.pock_of _ 15784 2 64 [(1168698940300909, 1)] ⟨c83, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c87 : Nat.Prime 2693 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c86 : Nat.Prime 4190309 := PfA38771.pock_of _ 1556 2 22 [(2693, 1)] ⟨c87, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c89 : Nat.Prime 439 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c90 : Nat.Prime 149 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c88 : Nat.Prime 2093153 := PfA38771.pock_of _ 32 2 21 [(439, 1), (149, 1)] ⟨c89, c90, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c92 : Nat.Prime 1753 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c93 : Nat.Prime 29 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c91 : Nat.Prime 67104841 := PfA38771.pock_of _ 1320 2 26 [(1753, 1), (29, 1)] ⟨c92, c93, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c97 : Nat.Prime 40759 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c96 : Nat.Prime 2200987 := PfA38771.pock_of _ 54 2 22 [(40759, 1)] ⟨c97, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c98 : Nat.Prime 581941 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c95 : Nat.Prime 14593943096289199 := PfA38771.pock_of _ 11394 2 54 [(2200987, 1), (581941, 1)] ⟨c96, c98, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c94 : Nat.Prime 18446744073709547537 := PfA38771.pock_of _ 1264 2 64 [(14593943096289199, 1)] ⟨c95, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c100 : Nat.Prime 2953 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c101 : Nat.Prime 71 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c99 : Nat.Prime 16773041 := PfA38771.pock_of _ 80 2 24 [(2953, 1), (71, 1)] ⟨c100, c101, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c103 : Nat.Prime 1709 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c104 : Nat.Prime 1087 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c102 : Nat.Prime 4294963097 := PfA38771.pock_of _ 2312 2 32 [(1709, 1), (1087, 1)] ⟨c103, c104, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c106 : Nat.Prime 73721 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c107 : Nat.Prime 587 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c105 : Nat.Prime 68719472477 := PfA38771.pock_of _ 1588 2 36 [(73721, 1), (587, 1)] ⟨c106, c107, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c109 : Nat.Prime 1153 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c108 : Nat.Prime 67104601 := PfA38771.pock_of _ 600 2 26 [(1153, 1), (97, 1)] ⟨c109, c11, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c111 : Nat.Prime 523207 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c110 : Nat.Prime 2092829 := PfA38771.pock_of _ 4 2 21 [(523207, 1)] ⟨c111, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c113 : Nat.Prime 3517 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c114 : Nat.Prime 53 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c112 : Nat.Prime 67104361 := PfA38771.pock_of _ 360 2 26 [(3517, 1), (53, 1)] ⟨c113, c114, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c116 : Nat.Prime 15077 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c117 : Nat.Prime 4451 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c115 : Nat.Prime 268430909 := PfA38771.pock_of _ 4 2 28 [(15077, 1), (4451, 1)] ⟨c116, c117, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c121 : Nat.Prime 2663 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c120 : Nat.Prime 1597801 := PfA38771.pock_of _ 600 2 21 [(2663, 1)] ⟨c121, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c119 : Nat.Prime 67107643 := PfA38771.pock_of _ 42 2 26 [(1597801, 1)] ⟨c120, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c118 : Nat.Prime 268430573 := PfA38771.pock_of _ 4 2 28 [(67107643, 1)] ⟨c119, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c123 : Nat.Prime 7499 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c124 : Nat.Prime 157 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c122 : Nat.Prime 1073736817 := PfA38771.pock_of _ 912 2 30 [(7499, 1), (157, 1)] ⟨c123, c124, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c132 : Nat.Prime 93281 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c131 : Nat.Prime 3808290107 := PfA38771.pock_of _ 40826 2 32 [(93281, 1)] ⟨c132, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c130 : Nat.Prime 182797925137 := PfA38771.pock_of _ 48 2 38 [(3808290107, 1)] ⟨c131, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c129 : Nat.Prime 679642685659367 := PfA38771.pock_of _ 3718 2 50 [(182797925137, 1)] ⟨c130, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c128 : Nat.Prime 1998149495838538981 := PfA38771.pock_of _ 2940 2 61 [(679642685659367, 1)] ⟨c129, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c127 : Nat.Prime 0xbf82742f83fb2ab3b5 :=
  Hex.ECPP.compact_sound _ 0xbf82742f83fb2ab3b4 0x14937027bac08bd89d 0x45d0092e9a56b25673 0x1bbada613b94fce5 c128 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c126 : Nat.Prime 0x7e4f372e06a70b853da1d1aa5 :=
  Hex.ECPP.compact_sound _ 0x7e4f372e06a70b853da1d1aa4 0x35562d7148d98b608bfde4526 0x799e351665ba26b384c579d5f 0xbf82742f83fb2ab3b5 c127 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c125 : Nat.Prime 0xffffffffffffffffffffffffffffffffec15 :=
  Hex.ECPP.compact_sound _ 0x57abb20b5f9d654a8920f4b9fc955a90b0d4 0xc1b1d8e78629e833c21f5150407e35209013 0x5ed5a8c738fef97ea5192759edfcc6854d2c 0x7e4f372e06a70b853da1d1aa5 c126 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c134 : Nat.Prime 18679 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c133 : Nat.Prime 2092049 := PfA38771.pock_of _ 112 2 21 [(18679, 1)] ⟨c134, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c136 : Nat.Prime 299501 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c135 : Nat.Prime 16772057 := PfA38771.pock_of _ 56 2 24 [(299501, 1)] ⟨c136, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c138 : Nat.Prime 261467 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c137 : Nat.Prime 2091737 := PfA38771.pock_of _ 8 2 21 [(261467, 1)] ⟨c138, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c142 : Nat.Prime 13 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c143 : Nat.Prime 139 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c141 : Nat.Prime 1926263 := PfA38771.pock_of _ 82 2 21 [(13, 2), (139, 1)] ⟨c142, c143, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c144 : Nat.Prime 977 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c140 : Nat.Prime 67057961342033 := PfA38771.pock_of _ 35632 2 46 [(1926263, 1), (977, 1)] ⟨c141, c144, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c139 : Nat.Prime 0xffffffffffffffe9f9 :=
  Hex.ECPP.compact_sound _ 0x1 0xd73122e8d12301088 0x4b693d8510c11969cb 0x3cfd25f71451 c140 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c146 : Nat.Prime 523577 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c145 : Nat.Prime 4188617 := PfA38771.pock_of _ 8 2 22 [(523577, 1)] ⟨c146, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c150 : Nat.Prime 48623 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c149 : Nat.Prime 42107519 := PfA38771.pock_of _ 866 2 26 [(48623, 1)] ⟨c150, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c148 : Nat.Prime 17179867753 := PfA38771.pock_of _ 408 2 34 [(42107519, 1)] ⟨c149, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c147 : Nat.Prime 68719471013 := PfA38771.pock_of _ 4 2 36 [(17179867753, 1)] ⟨c148, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c152 : Nat.Prime 10079 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c151 : Nat.Prime 16771457 := PfA38771.pock_of _ 1664 2 24 [(10079, 1)] ⟨c152, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c156 : Nat.Prime 8563 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c155 : Nat.Prime 2192129 := PfA38771.pock_of _ 256 2 22 [(8563, 1)] ⟨c156, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c154 : Nat.Prime 241134191 := PfA38771.pock_of _ 110 2 28 [(2192129, 1)] ⟨c155, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c153 : Nat.Prime 17592186038597 := PfA38771.pock_of _ 72956 2 44 [(241134191, 1)] ⟨c154, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c158 : Nat.Prime 522829 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c157 : Nat.Prime 2091317 := PfA38771.pock_of _ 4 2 21 [(522829, 1)] ⟨c158, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c161 : Nat.Prime 5023 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c162 : Nat.Prime 929 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c160 : Nat.Prime 12563437196047 := PfA38771.pock_of _ 2692338 2 44 [(5023, 1), (929, 1)] ⟨c161, c162, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c159 : Nat.Prime 1152921504606841097 := PfA38771.pock_of _ 91768 2 60 [(12563437196047, 1)] ⟨c160, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c164 : Nat.Prime 370759 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c163 : Nat.Prime 268429517 := PfA38771.pock_of _ 724 2 28 [(370759, 1)] ⟨c164, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c166 : Nat.Prime 522787 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c165 : Nat.Prime 2091149 := PfA38771.pock_of _ 4 2 21 [(522787, 1)] ⟨c166, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c197 : Nat.Prime 179 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c198 : Nat.Prime 11 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c196 : Nat.Prime 1299541 := PfA38771.pock_of _ 60 2 21 [(179, 1), (11, 2)] ⟨c197, c198, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c195 : Nat.Prime 20792657 := PfA38771.pock_of _ 16 2 25 [(1299541, 1)] ⟨c196, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c194 : Nat.Prime 43955676899 := PfA38771.pock_of _ 2114 2 36 [(20792657, 1)] ⟨c195, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c200 : Nat.Prime 7127 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c199 : Nat.Prime 10861549 := PfA38771.pock_of _ 1524 2 24 [(7127, 1)] ⟨c200, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c193 : Nat.Prime 8774148599540214094279 := PfA38771.pock_of _ 18378 2 73 [(43955676899, 1), (10861549, 1)] ⟨c194, c199, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c192 : Nat.Prime 368514241180688991959719 := PfA38771.pock_of _ 42 2 79 [(8774148599540214094279, 1)] ⟨c193, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c191 : Nat.Prime 0x903dde254a63b081a0537e9a8c2b :=
  Hex.ECPP.compact_sound _ 0x0 0x41893bf003160c5462ccaaac7353 0x6ffdebbd90bc51418a482e1d3 0x4e09327179b52ad4baa7 c192 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c190 : Nat.Prime 0x477eea7033d351a83f7a16f81294c11d :=
  Hex.ECPP.compact_sound _ 0x0 0x2165dcb30c7bf37c200b85692dc7f0ec 0x3fb88200677336e10d22acf517943434 0x903dde254a63b081a0537e9a8c2b c191 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c189 : Nat.Prime 0xfd09ba8f2150bb22eecb97c33b49097e6878f :=
  Hex.ECPP.compact_sound _ 0x0 0xeec46624423d609f6ba300e53d1f8997ed83c 0x33538566c4b512230035755dc3b894dacb2c0 0x477eea7033d351a83f7a16f81294c11d c190 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c188 : Nat.Prime 0x6cfd64bf0e5589dab7e2b22c0e0dcca4f8f0cdefd :=
  Hex.ECPP.compact_sound _ 0x6cfd64bf0e5589dab7e2b22c0e0dcca4f8bf87b5a 0x106cdab3003e104a0992b8089e08e120ca5b6dea8 0x6a3e4887b1900a7b63813d567df3d46264a5336fc 0xfd09ba8f2150bb22eecb97c33b49097e6878f c189 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c187 : Nat.Prime 0x441e5ef768f57628b2ed9fb75edc932d4c67574265 :=
  Hex.ECPP.compact_sound _ 0x1675a18a53144460f265174c3189603b1236c69ed1 0x2b78ed2f16d4c5a2487deba3f7cdfb8d81b9a62d2c 0x176c98b3c7a28d2cd1f9c6239bd9c5599be88c5ecc 0x6cfd64bf0e5589dab7e2b22c0e0dcca4f8f0cdefd c188 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c186 : Nat.Prime 0x1c4543e18965aff5d53cfb7cfa75f983c7583310d9153e3d6d :=
  Hex.ECPP.compact_sound _ 0x11659d05c567fe2b24266224e8c53ca9e9fd4d68911ed7d3e4 0x8326b6d7d8ed17f8343d5d988904df9f5d0da0d54e5b30983 0xef028cb11a57b296488c4eef44adf3251832c74bf3a01058e 0x441e5ef768f57628b2ed9fb75edc932d4c67574265 c187 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c185 : Nat.Prime 0xa56b9b842d06a90c685ef388aec26ef83fe41b9b79677b08eeccd2fe0a00938b :=
  Hex.ECPP.compact_sound _ 0xa56b9b842d06a90c685ef388aec26ef83fe41b9b79677b08eeccd2fe06ec2fe8 0xa47eed7225f906187492aa14bb21c53ab3a814860c494354407af0ccb6b22de5 0x9a44c9778034e1de68f427688b9df912a0bc9a758f32bf5609583f15f64ea89 0x1c4543e18965aff5d53cfb7cfa75f983c7583310d9153e3d6d c186 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c184 : Nat.Prime 0xe2bcaa075d859c2dc288f095aa7963978dbff23614c527f83704cbb8cba73c41cde395b :=
  Hex.ECPP.compact_sound _ 0xe2bcaa075d859c2dc288f095aa7963978dbff23614c527f83704cbb8cba73c419c9d5b8 0x1a89a06402de0b4144d59a0659d136ad1451054705cf44b86bbec63ad056f26a273ad1 0xa146d509c1b21d0633e5639e985b6356631a09a4bd69bcfe2f8ba347da9433d16c1faaf 0xa56b9b842d06a90c685ef388aec26ef83fe41b9b79677b08eeccd2fe0a00938b c185 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c183 : Nat.Prime 0x5ebebc72633137628261f21c511e2013180972c5396e7fe63982f8a8a3007725218d05706c5bc27c3 :=
  Hex.ECPP.compact_sound _ 0x17a2ce1d26edfe399923332b7961d7b2417c70352b5aef9a796cdb06f1c67b527988eef7618f36ec2 0x275acbbd1a93ae7d29d118e8f907e68985af9365d23397b27ff14834783b5d390e17acf6a269001ad 0x122e8f0397071e6e5a7bc566e2afea5b18a30349914e6a8fcba242e35c1bb6b87f76aee247461a007 0xe2bcaa075d859c2dc288f095aa7963978dbff23614c527f83704cbb8cba73c41cde395b c184 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c182 : Nat.Prime 0x35af198f7d8c8e1071edd2beabd5a67727a2b303086c1f454521cf151bfdca8cd307a5c17d1081cfa0a221 :=
  Hex.ECPP.compact_sound _ 0x0 0x275387bab5703d6d382cefa33c9cc96fce50d3b5b9097605b1ec72d22031da68a449593bcf5803e17454ea 0x124933e114a5d1a0856736b099c216d01cfc7c1f12c7e671541d1bdb19b0a7a35b77424874ebd262692910 0x5ebebc72633137628261f21c511e2013180972c5396e7fe63982f8a8a3007725218d05706c5bc27c3 c183 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c181 : Nat.Prime 0xa10d4cae78a5aa3155c9783c0380f36576e81909192e0b28aaa96af110a35ff7873c59fa704649e4f7ba57 :=
  Hex.ECPP.compact_sound _ 0x0 0x7bb4296fb307cb3aeaa1a3b41779a6bac55cbc0283c9487868b45ae24a877b9c3838e07132b837fa4fa07c 0x3e77abad9fe150c1420c3868debc88cf8102960cb56dae2043f72f16341b0285e846533dddd6ba228c6507 0x35af198f7d8c8e1071edd2beabd5a67727a2b303086c1f454521cf151bfdca8cd307a5c17d1081cfa0a221 c182 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c180 : Nat.Prime 0x473978b47cbd0bb757775c5b5270ac241448feea6511b89b6122bb8755824ecd20635e7ff6520f2321b8234649d :=
  Hex.ECPP.compact_sound _ 0x0 0x3ba7cac126c59639c40f686272175a575371aed58b463e5d12340e7c4881c8f1fa3f8e80b71c3ceb3dbc41d7ab9 0xfed73678640897439867b65fcf223cbef27e4db261e49ff34681ba741651b740f6aeccf90a2ef19b058b8c46ef 0xa10d4cae78a5aa3155c9783c0380f36576e81909192e0b28aaa96af110a35ff7873c59fa704649e4f7ba57 c181 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c179 : Nat.Prime 0x231fd08d89cfbe4a1f2b45d4ad0cbe741edceb6e196d983820abe812bd9a0a796af75c3791b08fc2ff4475bc643015d :=
  Hex.ECPP.compact_sound _ 0x0 0x1f7e52ea87cada94182af67c41f88d1e30e68ebb1d230d3b9ce136430dbd13d8848208a35a6cb20c488bce7e1c2e838 0x20d5d95786f4f172e746e7d9f1ab093bb3fc9a53b5fb4e1f8a71e27279c4b78624aa679efd6c0a0b2accc7df41e3ce3 0x473978b47cbd0bb757775c5b5270ac241448feea6511b89b6122bb8755824ecd20635e7ff6520f2321b8234649d c180 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c178 : Nat.Prime 0x16e9c10c54e685225a553a8dbce3503dc0221d94d2967e4c8c116d30d0395e28e2ac67432c4ce425319e59e28339d1cdd :=
  Hex.ECPP.compact_sound _ 0x16e9c10c54e685225a553a8dbce3503dc0221d94d2967e4c8c116d30d0395e28e2a9ea14588eb238f7f737268f69d1cdd 0x10c214bbfa12acdf4fd7c80b658388fdd5b6044e19f84dcc9a2347f2f8e71223ad8de4858c2b0078b1f741f38d4531870 0x3a3955d737dfa2d5ad93fce96ecc09164a57c9b6bf07b5a5fee77c9dd43789385ceffde72a601bebb3838bd00d32d439 0x231fd08d89cfbe4a1f2b45d4ad0cbe741edceb6e196d983820abe812bd9a0a796af75c3791b08fc2ff4475bc643015d c179 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c177 : Nat.Prime 0x1510363845d6adb1d11b0121b5fb4f88029457c8f4db496c12dcbdae939eaddc86275651819bda18d8b2fc655340b10bce603af3 :=
  Hex.ECPP.compact_sound _ 0x1510363845d6adb1d11b0121b5fb4f88029457c8f4db496c12dcbdae939eaddc862756518174072b9ccfdda1b8ce854c91603af3 0xdf0ce2d1f8d7b292ea7ecafbe2eb7e91309adbf144de819cf43e4d533b88beeb5d721ae7cc670f12753586ef84b1c3785d16327 0x102f52cd2b19fd609dc2916288e01e006e4c77c0347aaba0aaaadcd5047e8dfd339c0dc8b9ff1a13896c212da8aa179115fd24e0 0x16e9c10c54e685225a553a8dbce3503dc0221d94d2967e4c8c116d30d0395e28e2ac67432c4ce425319e59e28339d1cdd c178 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c176 : Nat.Prime 0x3e417226ab49f87748af159fbe33387f1f7969a3a46dcb59fbded5722a03dfe4e75c2d9aad17c542bf2e73202ad2486faf4eca643fc88637f9 :=
  Hex.ECPP.compact_sound _ 0x0 0x2714e4db3c9e628c66876482090e5e4f1eb0264f995a59e4249df54193145b1de4b4148479ddfe2d642469e8a460a72547819bf1e11b5fd001 0x2d126214cf224e709eadc72b9c316d2f28aabfa3b5d5b7b27839b1342625bca49974fef37191321e18e69de96ba8aa9adb8f293796b0a158e1 0x1510363845d6adb1d11b0121b5fb4f88029457c8f4db496c12dcbdae939eaddc86275651819bda18d8b2fc655340b10bce603af3 c177 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c175 : Nat.Prime 0x3a4e1b7427513640770ac89596310ac307ccf1485498755904cd79899f5eaef6a70e8c2bdd427bf8552b02870fd660e3b54f84919dcf929dd5f6a9a97 :=
  Hex.ECPP.compact_sound _ 0x3a4e1b7427513640770ac89596310ac307ccf1485498755904cd79899f5eaef6a70e8c2bdd427bf8552b02870fd660e3b54f84919dcf927b98e0a9a97 0x26efb4907c147a73946fe2dcfaf9cee5eba8306fad422a482fd3ef8edd70fea34473d5186e382580411599b86c0db3078d17b7bb1fce318039ed3277 0x2415574422db6ab893532fbb9cad30d5117fd337254f1315b26bdd3a0d2887ce676e4dea758946572238a96990943fe71d5fc471612888b0b96f60198 0x3e417226ab49f87748af159fbe33387f1f7969a3a46dcb59fbded5722a03dfe4e75c2d9aad17c542bf2e73202ad2486faf4eca643fc88637f9 c176 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c174 : Nat.Prime 0x53e975d2b3def8ffa956e9ef49012d069111a94aee6831c8252981b3a297ffe683fd7f7cba12c2a6d4305110841cb02b36cff9bf85c5d9705ac2f90a4f8eab :=
  Hex.ECPP.compact_sound _ 0x3a04f29021ec3416b68e951b4b6b4af0bfb1090b3e42b8a0eab4b75c3fef1e5e9d5e13ff2069da91d291af82001b2a161d214cd9bca39ca1897a03d93a393 0x37d4e759d73b823704a5d0114e0f2a3fa8ff92f5c778fbbeb1d08d44f829f89696331ea5f62544cd24630a9be90c97221dce185f1217bda64bf04d0e6b9ed8 0x368d72d2519679abf13b97d27e3a6b8ecf86ac312734b27f6d60afe84a6c7c3e52f2631e50a7fab396d241868eb637edf248ae3b9e49215b3321b5a586559e 0x3a4e1b7427513640770ac89596310ac307ccf1485498755904cd79899f5eaef6a70e8c2bdd427bf8552b02870fd660e3b54f84919dcf929dd5f6a9a97 c175 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c173 : Nat.Prime 0x25eb84a3b541ade06560bbcc27727bfab1d780834c62a83e0b33c2a014d64dde4f1117ff9b4ce3f38c0dfe712f1bf484d1a5292642f4f3b6d900e719c711661584c92f1d :=
  Hex.ECPP.compact_sound _ 0x0 0x83a6f8d7dbd85610b6e5f83ab942da9c022c36c1bfd6d6a2bcc162f5bac6181d79fbe4fd778c9621e5441e1fdc59c875f8d455e02f46f3a9b14839f61e5c59c3a5a0c00 0x157faed5329d096d1d84553f6e18bbafc3e79b9e3096a540233f903f5a1a6a0b724385a0fa12f41dec10a1a6d44d109321fcbd4b5a573c978fa2e4fcfb717fd7cf58159e 0x53e975d2b3def8ffa956e9ef49012d069111a94aee6831c8252981b3a297ffe683fd7f7cba12c2a6d4305110841cb02b36cff9bf85c5d9705ac2f90a4f8eab c174 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c172 : Nat.Prime 0x16a05bc0a0010dfaf87231f806c988f92fe0043d33cc4c4c3eb397087609adba5f62e21cf6da9b7acf284853491dff6a51a2700e3fc5deea2329b3aa00e0f9efa1464dea35f2f25ab :=
  Hex.ECPP.compact_sound _ 0x15d20071f94703c0b56a7d954b91fafea48d49c53df6de8631116b8bc8fa0ff50149e2922761e66749410211fcab421640a2f5de3172936a545a9f14d8f744b79a844913e5d680136 0xcfd276d478b6096953f7266f55b2cca47db2b367521c63e6c10f5b4201cf92c001acba039dfb4ac78a7b4f1b46120db95b4c411ff7d89643631bb0ac5bb05240b53d036c7067e1cc 0x6013818717332eb3fd03849c0ba3f311c8609ed272d5ed5a6164032b1182031a869e61b2372020d244fd0b9623a3864586971b8bd86a14ef8c99290f5aa8996801ac1497252ce3b6 0x25eb84a3b541ade06560bbcc27727bfab1d780834c62a83e0b33c2a014d64dde4f1117ff9b4ce3f38c0dfe712f1bf484d1a5292642f4f3b6d900e719c711661584c92f1d c173 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c171 : Nat.Prime 0x95e65fdc2406fc9eadf48b0b2cf72b72dd2c1c15772979791f65c8980e001ef2b7ef19ffda525da8f6f1c64de7f77ddbd933582acf38c0fc46cf1b39fba4100048d882132a4ab4fd45 :=
  Hex.ECPP.compact_sound _ 0x934be6d6cffb1131e2f0dffb7ca1357a96854a53d9cd0b485529acb21a860465faa29ba96b81dcfe0005649e899ffa09a3089e7fd8c49c807bedbad9f90e825be987839ecb5c047479 0x5d5b31c49962b73e65679f3eacf06d6a39250c14005f0dce20b100579133a2dfcc5957abef8217a91f09c41257c5f6914802367a5911dce229cfd52f2c08ad5a05d7c9a1f2b6170ac4 0x41a6318f0b6568ef0dc3e44bfae7ab53f9c74ec964cf780b6aaaea39a93953178d285c5917fb77e8703b5ede7a55e303145df5a4bc6a6cedd0900fac23c6bf3834e7241b457ae9a43a 0x16a05bc0a0010dfaf87231f806c988f92fe0043d33cc4c4c3eb397087609adba5f62e21cf6da9b7acf284853491dff6a51a2700e3fc5deea2329b3aa00e0f9efa1464dea35f2f25ab c172 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c170 : Nat.Prime 0x22fc4ca93d7613f36a5e5238279a7f875ed3f89d7807e16a778695cb520b81f91ad30957cd7413b1e2e0c9f14fc78385bbc21e05c0d25bf17a3a0a3448d22614b2c866674601d65795b4d39 :=
  Hex.ECPP.compact_sound _ 0x20f5c0f5ad7097262fd08135e876fa9087750c86a63f74126866aed18f054c56e056201d2c6696ac555d2caed19db278cceacdfffd827716f60775b2be9ae7d1de7909d8a7d1206539320a1 0x15a24870eb6db5d3922f9330db25c15800f6c8348c70860f66e37fb79b6532f8a4abdc2a5f58347281bf09e14cc859b7ace2df8c459a9522e949901a510352a296d881df1db2aebffbea00 0x1605d5cc4c0683785a23853bd996057574345afa20feda91a5343ef22c2be5ab4c64e13451e56e2ddb031f68a13f9bc5993ef61982c667794fbec0c4a8cee6c7017eae4f528dfcb3c0f7ab4 0x95e65fdc2406fc9eadf48b0b2cf72b72dd2c1c15772979791f65c8980e001ef2b7ef19ffda525da8f6f1c64de7f77ddbd933582acf38c0fc46cf1b39fba4100048d882132a4ab4fd45 c171 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c169 : Nat.Prime 0x7d21a3b0d073731b7d519ad218a5f6608c8ae616366f2f9c6bc0bd83555268be96910e4aaa36613fab9ab98c8ae47c54ca685189fe7a0295ebcc931cbbe35b97e0cfd17e9225a5e378be49ca57 :=
  Hex.ECPP.compact_sound _ 0x8612bb1d49468b2127aa2ef256f845a9d234b69f73c7b956826160860e187da58504896e605ebd43617f76acde30607a1bbb530bb552b6beb513f689826ffc6793135197359b14c16f3cf9b76 0x55dfbe82a7f2e901f2f62847da118076646c93504cb80035d23ab0ccdeb126b69d7a2f62205fd40c09611d9a9591ad400a27ae0822a47fa2a4d48dc10c90741a825b55e9411fc85611f0a8a69e 0x6c8c400c711c10cb938b7eafb736b35d7aab3319bbbfee5fd6fa03e61f1918b73436419a6b69bdffb39539f7e6d5ffa8dc9a070a9cca6120d88c138c12f61a1eae3c9c0b6a23188f1c85a6b4ef 0x22fc4ca93d7613f36a5e5238279a7f875ed3f89d7807e16a778695cb520b81f91ad30957cd7413b1e2e0c9f14fc78385bbc21e05c0d25bf17a3a0a3448d22614b2c866674601d65795b4d39 c170 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c168 : Nat.Prime 0x94edf9828118680fc7b70ff3edb606ac094590b88fe974fa7b7ef58e3f9c850a55d3c4b27d7598b86e3a9e9cfcd267724c49d5e2ea707dd0266fd333fee2fdaad832ed244375fcbb2a7f11dbed84b :=
  Hex.ECPP.compact_sound _ 0x303df1ecfd00f5448a6a72ec7179eb8f640ddb1746dd84857bd77ef5e550478d2ef29815aa419e6564f59dc0dd56b2c6f4bbb8cd910b3ba14d1e0b04844eb4d0d2dfe4dc2071aeb9c26b0cb021414 0x27376e3e9f7967e18d04d96bf311b26b746d51883b073a715ff54de0a6029aebeb4dd1cd2f061f5de3e4e90dcc5ee151315a03127e4ebbf8e5f79f255cd8ff21841cdfc1f484693a1bff858ea5c8a 0x586d361b6abb50d17d49b2aeb18b9563ac4539f7ddf84c2789303795834fe039d95cd84179f9d7f42c36f04032592f3b7f3a42a513a13acbdd097f0c59f332ec6a57f13d98de4dba9544d58bc4392 0x7d21a3b0d073731b7d519ad218a5f6608c8ae616366f2f9c6bc0bd83555268be96910e4aaa36613fab9ab98c8ae47c54ca685189fe7a0295ebcc931cbbe35b97e0cfd17e9225a5e378be49ca57 c169 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c167 : Nat.Prime 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7a1 :=
  Hex.ECPP.compact_sound _ 0x11bbda33a99c141da50c8a0bc1424c7c9ab90c7120747c174ccc2bf54645ef2035df469ce570f379eab071dad79310e62c1bab74f1c0e994e194fa236a01ff769d8647903d8c1c1bae970564b07c3a30c 0x7a311b1db9927c300e08dc95c2d6b7e7575b70f77e9eab95eff260f953bb40f02672d2d883a2c1564004d07bc217211d52230066dfcb7c712956d0391dab313128745d1eba42e81139d94935b5f395d37 0xd1c4285d0a0ea174b1b5b15a84f3f315018bdb8e70dd85bc1c7c6f60653572bbdefe9fae42744fe6407dd30dfb52a4a296a0be9585fe4bbfb6bdb67f51bf00cbe75717682a0fe9efb69381bef5c64b0bc 0x94edf9828118680fc7b70ff3edb606ac094590b88fe974fa7b7ef58e3f9c850a55d3c4b27d7598b86e3a9e9cfcd267724c49d5e2ea707dd0266fd333fee2fdaad832ed244375fcbb2a7f11dbed84b c168 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c202 : Nat.Prime 313 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c203 : Nat.Prime 223 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c201 : Nat.Prime 4187941 := PfA38771.pock_of _ 60 2 22 [(313, 1), (223, 1)] ⟨c202, c203, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c206 : Nat.Prime 4021 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c205 : Nat.Prime 8387807 := PfA38771.pock_of _ 2086 2 23 [(4021, 1)] ⟨c206, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c204 : Nat.Prime 67102457 := PfA38771.pock_of _ 8 2 26 [(8387807, 1)] ⟨c205, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c208 : Nat.Prime 719183 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c207 : Nat.Prime 4294960877 := PfA38771.pock_of _ 5972 2 32 [(719183, 1)] ⟨c208, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c210 : Nat.Prime 3373 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c211 : Nat.Prime 113 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c209 : Nat.Prime 16770557 := PfA38771.pock_of _ 44 2 24 [(3373, 1), (113, 1)] ⟨c210, c211, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c215 : Nat.Prime 6043 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c216 : Nat.Prime 4391 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c214 : Nat.Prime 1114462147 := PfA38771.pock_of _ 42 2 31 [(6043, 1), (4391, 1)] ⟨c215, c216, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c213 : Nat.Prime 1110004298413 := PfA38771.pock_of _ 996 2 41 [(1114462147, 1)] ⟨c214, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c212 : Nat.Prime 1152921504606840233 := PfA38771.pock_of _ 1038664 2 60 [(1110004298413, 1)] ⟨c213, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c218 : Nat.Prime 220663 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c217 : Nat.Prime 16770389 := PfA38771.pock_of _ 76 2 24 [(220663, 1)] ⟨c218, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c220 : Nat.Prime 31723 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c219 : Nat.Prime 4187437 := PfA38771.pock_of _ 132 2 22 [(31723, 1)] ⟨c220, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c222 : Nat.Prime 50513 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c221 : Nat.Prime 16770317 := PfA38771.pock_of _ 332 2 24 [(50513, 1)] ⟨c222, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c224 : Nat.Prime 492029 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c225 : Nat.Prime 21487 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c223 : Nat.Prime 1099511620793 := PfA38771.pock_of _ 104 2 40 [(492029, 1), (21487, 1)] ⟨c224, c225, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c227 : Nat.Prime 10301 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c226 : Nat.Prime 16770029 := PfA38771.pock_of _ 1628 2 24 [(10301, 1)] ⟨c227, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c229 : Nat.Prime 1489 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c228 : Nat.Prime 4187069 := PfA38771.pock_of _ 76 2 22 [(1489, 1), (37, 1)] ⟨c229, c3, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c231 : Nat.Prime 65309 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c230 : Nat.Prime 2089889 := PfA38771.pock_of _ 32 2 21 [(65309, 1)] ⟨c231, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c233 : Nat.Prime 1979 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c232 : Nat.Prime 1073734157 := PfA38771.pock_of _ 4484 3 30 [(1979, 1), (11, 2)] ⟨c233, c198, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c236 : Nat.Prime 63901 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c235 : Nat.Prime 1422436261 := PfA38771.pock_of _ 22260 2 31 [(63901, 1)] ⟨c236, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c234 : Nat.Prime 18014398509474149 := PfA38771.pock_of _ 12664468 2 54 [(1422436261, 1)] ⟨c235, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c240 : Nat.Prime 65579 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c239 : Nat.Prime 2492003 := PfA38771.pock_of _ 38 2 22 [(65579, 1)] ⟨c240, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c238 : Nat.Prime 68719474729 := PfA38771.pock_of _ 27576 2 36 [(2492003, 1)] ⟨c239, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c237 : Nat.Prime 274877898917 := PfA38771.pock_of _ 4 2 38 [(68719474729, 1)] ⟨c238, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c243 : Nat.Prime 2309 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c244 : Nat.Prime 503 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c242 : Nat.Prime 102205577 := PfA38771.pock_of _ 88 2 27 [(2309, 1), (503, 1)] ⟨c243, c244, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c241 : Nat.Prime 281474976702617 := PfA38771.pock_of _ 2754008 2 48 [(102205577, 1)] ⟨c242, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c246 : Nat.Prime 524243 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c247 : Nat.Prime 8887 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c245 : Nat.Prime 1099511619677 := PfA38771.pock_of _ 236 2 40 [(524243, 1), (8887, 1)] ⟨c246, c247, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c248 : Nat.Prime 16769057 := PfA38771.pock_of _ 32 2 24 [(3517, 1), (149, 1)] ⟨c113, c90, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c250 : Nat.Prime 299447 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c249 : Nat.Prime 16769033 := PfA38771.pock_of _ 56 2 24 [(299447, 1)] ⟨c250, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c252 : Nat.Prime 11353 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c251 : Nat.Prime 2088953 := PfA38771.pock_of _ 184 2 21 [(11353, 1)] ⟨c252, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c254 : Nat.Prime 236297 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c253 : Nat.Prime 1073733569 := PfA38771.pock_of _ 4544 2 30 [(236297, 1)] ⟨c254, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c256 : Nat.Prime 73421 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c255 : Nat.Prime 268427177 := PfA38771.pock_of _ 3656 2 28 [(73421, 1)] ⟨c256, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c258 : Nat.Prime 348833 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c257 : Nat.Prime 4185997 := PfA38771.pock_of _ 12 2 22 [(348833, 1)] ⟨c258, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c262 : Nat.Prime 367369 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c261 : Nat.Prime 12490547 := PfA38771.pock_of _ 34 2 24 [(367369, 1)] ⟨c262, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c260 : Nat.Prime 749432821 := PfA38771.pock_of _ 60 2 30 [(12490547, 1)] ⟨c261, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c259 : Nat.Prime 35184372080309 := PfA38771.pock_of _ 46948 2 45 [(749432821, 1)] ⟨c260, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c264 : Nat.Prime 66883 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c263 : Nat.Prime 4294958729 := PfA38771.pock_of _ 64216 2 32 [(66883, 1)] ⟨c264, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c267 : Nat.Prime 1213 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c266 : Nat.Prime 4192129 := PfA38771.pock_of _ 27 11 22 [(1213, 1), (2, 7)] ⟨c267, c44, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c265 : Nat.Prime 16768517 := PfA38771.pock_of _ 4 2 24 [(4192129, 1)] ⟨c266, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c269 : Nat.Prime 27791 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c270 : Nat.Prime 743 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c268 : Nat.Prime 1073733077 := PfA38771.pock_of _ 52 2 30 [(27791, 1), (743, 1)] ⟨c269, c270, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c272 : Nat.Prime 499 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c273 : Nat.Prime 271 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c271 : Nat.Prime 16768397 := PfA38771.pock_of _ 124 2 24 [(499, 1), (271, 1)] ⟨c272, c273, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c275 : Nat.Prime 116447 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c274 : Nat.Prime 16768369 := PfA38771.pock_of _ 144 2 24 [(116447, 1)] ⟨c275, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c277 : Nat.Prime 5737 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c276 : Nat.Prime 2088269 := PfA38771.pock_of _ 364 2 21 [(5737, 1)] ⟨c277, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c280 : Nat.Prime 262109 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c279 : Nat.Prime 2096873 := PfA38771.pock_of _ 8 2 21 [(262109, 1)] ⟨c280, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c278 : Nat.Prime 67099937 := PfA38771.pock_of _ 32 2 26 [(2096873, 1)] ⟨c279, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c282 : Nat.Prime 827 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c283 : Nat.Prime 137 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c281 : Nat.Prime 16768253 := PfA38771.pock_of _ 148 2 24 [(827, 1), (137, 1)] ⟨c282, c283, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c285 : Nat.Prime 199 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c284 : Nat.Prime 2087909 := PfA38771.pock_of _ 172 2 21 [(199, 1), (61, 1)] ⟨c285, c65, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c287 : Nat.Prime 36187 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c288 : Nat.Prime 3709 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c286 : Nat.Prime 8589925313 := PfA38771.pock_of _ 64 2 33 [(36187, 1), (3709, 1)] ⟨c287, c288, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c290 : Nat.Prime 99809 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c289 : Nat.Prime 16767913 := PfA38771.pock_of _ 168 2 24 [(99809, 1)] ⟨c290, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c293 : Nat.Prime 206993 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c294 : Nat.Prime 9319 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c292 : Nat.Prime 1099511627191 := PfA38771.pock_of _ 570 2 40 [(206993, 1), (9319, 1)] ⟨c293, c294, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c291 : Nat.Prime 17592186035057 := PfA38771.pock_of _ 16 2 44 [(1099511627191, 1)] ⟨c292, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c297 : Nat.Prime 4013 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c296 : Nat.Prime 2094787 := PfA38771.pock_of _ 522 2 21 [(4013, 1)] ⟨c297, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c295 : Nat.Prime 8379149 := PfA38771.pock_of _ 4 2 23 [(2094787, 1)] ⟨c296, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c299 : Nat.Prime 21523 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c300 : Nat.Prime 1559 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c298 : Nat.Prime 4294957697 := PfA38771.pock_of _ 128 2 32 [(21523, 1), (1559, 1)] ⟨c299, c300, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c302 : Nat.Prime 103237 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c301 : Nat.Prime 134208101 := PfA38771.pock_of _ 1300 2 27 [(103237, 1)] ⟨c302, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c304 : Nat.Prime 2383 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c303 : Nat.Prime 4184549 := PfA38771.pock_of _ 1756 2 22 [(2383, 1)] ⟨c304, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c307 : Nat.Prime 166297 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c306 : Nat.Prime 70368744175159 := PfA38771.pock_of _ 1646502 2 46 [(166297, 1), (257, 1)] ⟨c307, c72, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c305 : Nat.Prime 281474976700637 := PfA38771.pock_of _ 4 2 48 [(70368744175159, 1)] ⟨c306, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c309 : Nat.Prime 197 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c310 : Nat.Prime 59 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c308 : Nat.Prime 4184281 := PfA38771.pock_of _ 360 2 22 [(197, 1), (59, 1)] ⟨c309, c310, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c312 : Nat.Prime 45337 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c311 : Nat.Prime 67098761 := PfA38771.pock_of _ 1480 2 26 [(45337, 1)] ⟨c312, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c316 : Nat.Prime 236681 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c317 : Nat.Prime 34487 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c315 : Nat.Prime 48876556870237 := PfA38771.pock_of _ 5988 2 46 [(236681, 1), (34487, 1)] ⟨c316, c317, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c314 : Nat.Prime 0x7ceabae42774d11877 :=
  Hex.ECPP.compact_sound _ 0x0 0x647990363623ca5338 0x2a126414c64a821880 0x2c73f5cf625d c315 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c313 : Nat.Prime 0xffffffffffffffffffd879 :=
  Hex.ECPP.compact_sound _ 0x0 0xb5095a3d077207afd7216 0xbde86dbb0312c16f01bf1b 0x7ceabae42774d11877 c314 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c319 : Nat.Prime 5011 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c318 : Nat.Prime 8378393 := PfA38771.pock_of _ 1672 2 23 [(5011, 1)] ⟨c319, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c324 : Nat.Prime 1123841 := PfA38771.pock_of _ 5 3 21 [(2, 9), (439, 1)] ⟨c44, c89, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c323 : Nat.Prime 74173507 := PfA38771.pock_of _ 66 2 27 [(1123841, 1)] ⟨c324, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c325 : Nat.Prime 19219 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c322 : Nat.Prime 591644979178888057 := PfA38771.pock_of _ 415032 2 60 [(74173507, 1), (19219, 1)] ⟨c323, c325, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c321 : Nat.Prime 0x8a78b91fe57ee5365c2f541 :=
  Hex.ECPP.compact_sound _ 0x0 0x2fe06ef4507b71612fa0d4f 0x7c457ad7025477f4083e27 0x835f1f95119db79 c322 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c320 : Nat.Prime 0x3ffffffffffffffffffffffd7c9 :=
  Hex.ECPP.compact_sound _ 0x317e2820ab706ed55ae8be046e1 0x306e72ae502c2adaa7cea6e6c19 0x2bd55be0312480c61974f59361f 0x8a78b91fe57ee5365c2f541 c321 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c326 : Nat.Prime 4183961 := PfA38771.pock_of _ 440 2 22 [(257, 1), (37, 1)] ⟨c72, c3, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c328 : Nat.Prime 730033 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c327 : Nat.Prime 68719466357 := PfA38771.pock_of _ 94132 2 36 [(730033, 1)] ⟨c328, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c330 : Nat.Prime 2393 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c329 : Nat.Prime 2086697 := PfA38771.pock_of _ 872 2 21 [(2393, 1)] ⟨c330, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c332 : Nat.Prime 13241 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c331 : Nat.Prime 4294956689 := PfA38771.pock_of _ 3344 2 32 [(13241, 1), (97, 1)] ⟨c332, c11, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c334 : Nat.Prime 653 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c335 : Nat.Prime 131 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c333 : Nat.Prime 16766429 := PfA38771.pock_of _ 196 2 24 [(653, 1), (131, 1)] ⟨c334, c335, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c337 : Nat.Prime 202127 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c336 : Nat.Prime 268424657 := PfA38771.pock_of _ 1328 2 28 [(202127, 1)] ⟨c337, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c339 : Nat.Prime 3803 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c338 : Nat.Prime 4183301 := PfA38771.pock_of _ 1100 2 22 [(3803, 1)] ⟨c339, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c341 : Nat.Prime 419 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c340 : Nat.Prime 4183297 := PfA38771.pock_of _ 39 5 22 [(419, 1), (2, 8)] ⟨c341, c44, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c344 : Nat.Prime 688627 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c343 : Nat.Prime 17179866397 := PfA38771.pock_of _ 24948 2 34 [(688627, 1)] ⟨c344, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c342 : Nat.Prime 68719465589 := PfA38771.pock_of _ 4 2 36 [(17179866397, 1)] ⟨c343, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c346 : Nat.Prime 521497 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c345 : Nat.Prime 2085989 := PfA38771.pock_of _ 4 2 21 [(521497, 1)] ⟨c346, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c348 : Nat.Prime 52289 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c347 : Nat.Prime 4183121 := PfA38771.pock_of _ 80 2 22 [(52289, 1)] ⟨c348, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c350 : Nat.Prime 65183 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c349 : Nat.Prime 2085857 := PfA38771.pock_of _ 32 2 21 [(65183, 1)] ⟨c350, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c352 : Nat.Prime 246557 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c351 : Nat.Prime 16765877 := PfA38771.pock_of _ 68 2 24 [(246557, 1)] ⟨c352, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c356 : Nat.Prime 677 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c357 : Nat.Prime 509 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c355 : Nat.Prime 1378373 := PfA38771.pock_of _ 4 2 21 [(677, 1), (509, 1)] ⟨c356, c357, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c354 : Nat.Prime 74432143 := PfA38771.pock_of _ 54 2 27 [(1378373, 1)] ⟨c355, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c353 : Nat.Prime 1099511616397 := PfA38771.pock_of _ 14772 2 40 [(74432143, 1)] ⟨c354, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c359 : Nat.Prime 7069 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c360 : Nat.Prime 863 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c358 : Nat.Prime 268424069 := PfA38771.pock_of _ 44 2 28 [(7069, 1), (863, 1)] ⟨c359, c360, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c362 : Nat.Prime 8423 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c363 : Nat.Prime 3541 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c361 : Nat.Prime 1073730349 := PfA38771.pock_of _ 36 2 30 [(8423, 1), (3541, 1)] ⟨c362, c363, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c365 : Nat.Prime 5101 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c364 : Nat.Prime 4182821 := PfA38771.pock_of _ 820 2 22 [(5101, 1)] ⟨c365, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c367 : Nat.Prime 1423 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c368 : Nat.Prime 421 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c366 : Nat.Prime 67097297 := PfA38771.pock_of _ 112 2 26 [(1423, 1), (421, 1)] ⟨c367, c368, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c370 : Nat.Prime 277 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c369 : Nat.Prime 4182701 := PfA38771.pock_of _ 100 2 22 [(277, 1), (151, 1)] ⟨c370, c25, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c373 : Nat.Prime 2141 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c374 : Nat.Prime 457 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c372 : Nat.Prime 3395176391 := PfA38771.pock_of _ 3470 2 32 [(2141, 1), (457, 1)] ⟨c373, c374, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c371 : Nat.Prime 72057594037916321 := PfA38771.pock_of _ 21223520 2 56 [(3395176391, 1)] ⟨c372, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c376 : Nat.Prime 23087 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c375 : Nat.Prime 1073730197 := PfA38771.pock_of _ 308 2 30 [(23087, 1), (151, 1)] ⟨c376, c25, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c378 : Nat.Prime 19 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c377 : Nat.Prime 268423717 := PfA38771.pock_of _ 5676 2 28 [(19, 2), (131, 1)] ⟨c378, c335, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c380 : Nat.Prime 3863 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c381 : Nat.Prime 31 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c379 : Nat.Prime 16765421 := PfA38771.pock_of _ 140 2 24 [(3863, 1), (31, 1)] ⟨c380, c381, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c383 : Nat.Prime 20749 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c382 : Nat.Prime 16765193 := PfA38771.pock_of _ 808 2 24 [(20749, 1)] ⟨c383, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c385 : Nat.Prime 15581 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c384 : Nat.Prime 16765157 := PfA38771.pock_of _ 1076 2 24 [(15581, 1)] ⟨c385, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c387 : Nat.Prime 23 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c386 : Nat.Prime 16765069 := PfA38771.pock_of _ 228 2 24 [(23, 2), (139, 1)] ⟨c387, c143, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c390 : Nat.Prime 698543 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c389 : Nat.Prime 4191259 := PfA38771.pock_of _ 6 2 22 [(698543, 1)] ⟨c390, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c388 : Nat.Prime 16765037 := PfA38771.pock_of _ 4 2 24 [(4191259, 1)] ⟨c389, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c393 : Nat.Prime 4621 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c392 : Nat.Prime 2439889 := PfA38771.pock_of _ 528 2 22 [(4621, 1)] ⟨c393, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c391 : Nat.Prime 274877894741 := PfA38771.pock_of _ 112660 2 38 [(2439889, 1)] ⟨c392, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c395 : Nat.Prime 823 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c396 : Nat.Prime 443 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c394 : Nat.Prime 33542189 := PfA38771.pock_of _ 92 2 25 [(823, 1), (443, 1)] ⟨c395, c396, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c397 : Nat.Prime 16764701 := PfA38771.pock_of _ 2300 2 24 [(197, 1), (37, 1)] ⟨c309, c3, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c399 : Nat.Prime 986849 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c398 : Nat.Prime 268422929 := PfA38771.pock_of _ 272 2 28 [(986849, 1)] ⟨c399, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c402 : Nat.Prime 294821 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c401 : Nat.Prime 1768927 := PfA38771.pock_of _ 6 2 21 [(294821, 1)] ⟨c402, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c400 : Nat.Prime 4294954757 := PfA38771.pock_of _ 2428 2 32 [(1768927, 1)] ⟨c401, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c404 : Nat.Prime 31751 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c403 : Nat.Prime 16764529 := PfA38771.pock_of _ 528 2 24 [(31751, 1)] ⟨c404, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c406 : Nat.Prime 5821 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c405 : Nat.Prime 16764481 := PfA38771.pock_of _ 2880 2 24 [(5821, 1)] ⟨c406, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c408 : Nat.Prime 260549 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c407 : Nat.Prime 2084393 := PfA38771.pock_of _ 8 2 21 [(260549, 1)] ⟨c408, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c411 : Nat.Prime 29453 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c410 : Nat.Prime 34636729 := PfA38771.pock_of _ 1176 2 26 [(29453, 1)] ⟨c411, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c409 : Nat.Prime 4294954397 := PfA38771.pock_of _ 124 2 32 [(34636729, 1)] ⟨c410, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c413 : Nat.Prime 2129 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c412 : Nat.Prime 4181357 := PfA38771.pock_of _ 1964 2 22 [(2129, 1)] ⟨c413, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c415 : Nat.Prime 1049 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c414 : Nat.Prime 268422317 := PfA38771.pock_of _ 3604 2 28 [(1049, 1), (71, 1)] ⟨c415, c101, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c417 : Nat.Prime 773 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c418 : Nat.Prime 337 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c416 : Nat.Prime 2084009 := PfA38771.pock_of _ 8 2 21 [(773, 1), (337, 1)] ⟨c417, c418, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c420 : Nat.Prime 1047751 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c419 : Nat.Prime 16764017 := PfA38771.pock_of _ 16 2 24 [(1047751, 1)] ⟨c420, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c422 : Nat.Prime 158293 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c421 : Nat.Prime 17179855877 := PfA38771.pock_of _ 108532 2 34 [(158293, 1)] ⟨c422, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c424 : Nat.Prime 106307 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c425 : Nat.Prime 31153 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c423 : Nat.Prime 1099511614373 := PfA38771.pock_of _ 332 2 40 [(106307, 1), (31153, 1)] ⟨c424, c425, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c427 : Nat.Prime 74419 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c426 : Nat.Prime 2083733 := PfA38771.pock_of _ 28 2 21 [(74419, 1)] ⟨c427, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c431 : Nat.Prime 16937 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c432 : Nat.Prime 6737 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c430 : Nat.Prime 1369254829 := PfA38771.pock_of _ 12 2 31 [(16937, 1), (6737, 1)] ⟨c431, c432, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c429 : Nat.Prime 30123606239 := PfA38771.pock_of _ 22 2 35 [(1369254829, 1)] ⟨c430, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c428 : Nat.Prime 281474976697217 := PfA38771.pock_of _ 9344 2 48 [(30123606239, 1)] ⟨c429, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c434 : Nat.Prime 447019 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c435 : Nat.Prime 7 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c433 : Nat.Prime 4398046497629 := PfA38771.pock_of _ 28684 2 42 [(447019, 1), (7, 3)] ⟨c434, c435, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c437 : Nat.Prime 2539 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c438 : Nat.Prime 1181 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c436 : Nat.Prime 1099511614121 := PfA38771.pock_of _ 366680 2 40 [(2539, 1), (1181, 1)] ⟨c437, c438, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c442 : Nat.Prime 607 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c441 : Nat.Prime 1641329 := PfA38771.pock_of _ 16 2 21 [(607, 1), (13, 2)] ⟨c442, c142, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c443 : Nat.Prime 974387 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c440 : Nat.Prime 35184372087107 := PfA38771.pock_of _ 22 2 45 [(1641329, 1), (974387, 1)] ⟨c441, c443, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c439 : Nat.Prime 281474976696857 := PfA38771.pock_of _ 8 2 48 [(35184372087107, 1)] ⟨c440, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c444 : Nat.Prime 67094969 := PfA38771.pock_of _ 3592 2 26 [(18679, 1)] ⟨c134, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c446 : Nat.Prime 1564081 := PfA38771.pock_of _ 240 2 21 [(7, 3), (19, 1)] ⟨c435, c378, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c445 : Nat.Prime 68719462817 := PfA38771.pock_of _ 43936 2 36 [(1564081, 1)] ⟨c446, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c447 : Nat.Prime 4180369 := PfA38771.pock_of _ 816 2 22 [(109, 1), (47, 1)] ⟨c1, c47, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c451 : Nat.Prime 4153 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c452 : Nat.Prime 1051 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c450 : Nat.Prime 17459213 := PfA38771.pock_of _ 4 2 25 [(4153, 1), (1051, 1)] ⟨c451, c452, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c449 : Nat.Prime 209510557 := PfA38771.pock_of _ 12 2 28 [(17459213, 1)] ⟨c450, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c448 : Nat.Prime 68719462697 := PfA38771.pock_of _ 328 2 36 [(209510557, 1)] ⟨c449, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c454 : Nat.Prime 1047691 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c453 : Nat.Prime 16763057 := PfA38771.pock_of _ 16 2 24 [(1047691, 1)] ⟨c454, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c455 : Nat.Prime 16762913 := PfA38771.pock_of _ 32 2 24 [(863, 1), (607, 1)] ⟨c360, c442, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c458 : Nat.Prime 13037 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c457 : Nat.Prime 9256271 := PfA38771.pock_of _ 710 2 24 [(13037, 1)] ⟨c458, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c456 : Nat.Prime 1073727437 := PfA38771.pock_of _ 116 2 30 [(9256271, 1)] ⟨c457, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c460 : Nat.Prime 1259 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c461 : Nat.Prime 83 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c459 : Nat.Prime 4179881 := PfA38771.pock_of _ 40 2 22 [(1259, 1), (83, 1)] ⟨c460, c461, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c465 : Nat.Prime 983 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c464 : Nat.Prime 10592809 := PfA38771.pock_of _ 24 2 24 [(983, 1), (449, 1)] ⟨c465, c41, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c466 : Nat.Prime 71719 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c463 : Nat.Prime 118514084312677 := PfA38771.pock_of _ 156 2 47 [(10592809, 1), (71719, 1)] ⟨c464, c466, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c462 : Nat.Prime 0xffffffffffffffc785 :=
  Hex.ECPP.compact_sound _ 0xcc13a59dbcd4220027 0x62010899d143ed4e8e 0x92033beeace2c0e6c4 0x6bc9b5e57665 c463 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c468 : Nat.Prime 1429 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c469 : Nat.Prime 293 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c467 : Nat.Prime 8373941 := PfA38771.pock_of _ 20 2 23 [(1429, 1), (293, 1)] ⟨c468, c469, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c472 : Nat.Prime 97021 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c473 : Nat.Prime 3559 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c471 : Nat.Prime 4450197260233 := PfA38771.pock_of _ 12888 2 43 [(97021, 1), (3559, 1)] ⟨c472, c473, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c470 : Nat.Prime 4503599627355797 := PfA38771.pock_of _ 1012 2 52 [(4450197260233, 1)] ⟨c471, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c475 : Nat.Prime 799807 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c474 : Nat.Prime 17179854361 := PfA38771.pock_of _ 21480 2 34 [(799807, 1)] ⟨c475, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c477 : Nat.Prime 1044859 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c476 : Nat.Prime 4179437 := PfA38771.pock_of _ 4 2 22 [(1044859, 1)] ⟨c477, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c479 : Nat.Prime 1613 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c480 : Nat.Prime 433 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c478 : Nat.Prime 16762297 := PfA38771.pock_of _ 24 2 24 [(1613, 1), (433, 1)] ⟨c479, c480, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c481 : Nat.Prime 4179341 := PfA38771.pock_of _ 20 2 22 [(11, 3), (157, 1)] ⟨c198, c124, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c484 : Nat.Prime 9281 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c483 : Nat.Prime 1726267 := PfA38771.pock_of _ 186 2 21 [(9281, 1)] ⟨c484, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c482 : Nat.Prime 4294952297 := PfA38771.pock_of _ 2488 2 32 [(1726267, 1)] ⟨c483, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c486 : Nat.Prime 174137 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c485 : Nat.Prime 4179289 := PfA38771.pock_of _ 24 2 22 [(174137, 1)] ⟨c486, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c488 : Nat.Prime 12149 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c487 : Nat.Prime 4179257 := PfA38771.pock_of _ 344 2 22 [(12149, 1)] ⟨c488, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c490 : Nat.Prime 1396841 := PfA38771.pock_of _ 40 2 21 [(743, 1), (47, 1)] ⟨c270, c47, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c489 : Nat.Prime 16762093 := PfA38771.pock_of _ 12 2 24 [(1396841, 1)] ⟨c490, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c492 : Nat.Prime 14437 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c491 : Nat.Prime 8373461 := PfA38771.pock_of _ 580 2 23 [(14437, 1)] ⟨c492, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c495 : Nat.Prime 431 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c494 : Nat.Prime 222624431 := PfA38771.pock_of _ 3290 2 28 [(431, 1), (157, 1)] ⟨c495, c124, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c493 : Nat.Prime 18014398509466817 := PfA38771.pock_of _ 80918336 2 54 [(222624431, 1)] ⟨c494, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c497 : Nat.Prime 3061 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c496 : Nat.Prime 16762037 := PfA38771.pock_of _ 4 2 24 [(3061, 1), (37, 2)] ⟨c497, c3, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c498 : Nat.Prime 2081909 := PfA38771.pock_of _ 1052 2 21 [(1979, 1)] ⟨c233, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c519 : Nat.Prime 3671 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c518 : Nat.Prime 12319877 := PfA38771.pock_of _ 3356 2 24 [(3671, 1)] ⟨c519, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c517 : Nat.Prime 591354097 := PfA38771.pock_of _ 48 2 30 [(12319877, 1)] ⟨c518, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c516 : Nat.Prime 542863061047 := PfA38771.pock_of _ 918 2 39 [(591354097, 1)] ⟨c517, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c515 : Nat.Prime 0x118773d0106f5239e71 :=
  Hex.ECPP.compact_sound _ 0x0 0xf7b38006c4f911478f 0x4f4cd4385987ec814c 0x7e6528f037 c516 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c514 : Nat.Prime 0x3f9e7616b661e8b3982a907 :=
  Hex.ECPP.compact_sound _ 0x0 0x38dc2c96188e461bcec93f3 0x27db5d95f9067eff006d7d7 0x118773d0106f5239e71 c515 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c513 : Nat.Prime 0x2055bcd286b60f10b18d102c89c7 :=
  Hex.ECPP.compact_sound _ 0x0 0x7b907ebcadefaa53b14a8356bae 0x7fb6a1c6489dd41a434bc921270 0x3f9e7616b661e8b3982a907 c514 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c512 : Nat.Prime 0x4a44db2251fd473fc8c52be8b5f550acad :=
  Hex.ECPP.compact_sound _ 0x0 0x2f640a4e424a76db800cc8b5ec7f5ad34 0x129135b31f2a7766ea1146acf877782c84 0x2055bcd286b60f10b18d102c89c7 c513 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c511 : Nat.Prime 0x365781968c9da231dbaae4c4d37d11b8cdf3b :=
  Hex.ECPP.compact_sound _ 0x0 0x125d954f67385e8c6a44466a0999306ee4a45 0xefaae62e81bf8f359526d34e6dc13051355e 0x4a44db2251fd473fc8c52be8b5f550acad c512 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c510 : Nat.Prime 0x1447b9f53c35b83b209faf48fa0924b8045d30a8b2065 :=
  Hex.ECPP.compact_sound _ 0x0 0x13f46460d199db2b92d04625f08a78ecca71874e53f16 0x92d2a9ae7124fbbcdeaff8e028c9b42c528d1d1e4f85 0x365781968c9da231dbaae4c4d37d11b8cdf3b c511 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c509 : Nat.Prime 0x1447b9f53c35b83b209faf481e1b78b6f4c237b06bce75 :=
  Hex.ECPP.compact_sound _ 0x94e0578006c752c6bedb200b34c317cd7b0f9c1837d33 0xa0f69c2e7f23dc051de4a693d8b11e0ed2312e1423c37 0xcc7e857455a6a2c34cbb3a1d6b008562bc6cb52f1f07d 0x1447b9f53c35b83b209faf48fa0924b8045d30a8b2065 c510 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c508 : Nat.Prime 0x16956644922d8697104edf1671718e78c8bf3ae76ac95be1518d94b :=
  Hex.ECPP.compact_sound _ 0x0 0x98e9e78b4b4a4608976ec1d4d3a926b7233f3623edd914b0bfb987 0x8a078cc16bac9e99dff9b8635841e976043ee59ae84daa5a6a9da9 0x1447b9f53c35b83b209faf481e1b78b6f4c237b06bce75 c509 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c507 : Nat.Prime 0x1fc2802cd126e4c4cfe2fe14087066bfe9102e20c988e154e454ee9a32a15 :=
  Hex.ECPP.compact_sound _ 0x0 0xc4e0ff447e215887af33c6ce331e805c0e824e1585159b7bd46ef996247c 0x5db580b8372b9d41a1332af6c8393598150063590bb801d7bec013e3048 0x16956644922d8697104edf1671718e78c8bf3ae76ac95be1518d94b c508 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c506 : Nat.Prime 0x27b3203805709df603dbbd990a8c806f75ebf47eed216955929093d79c2959 :=
  Hex.ECPP.compact_sound _ 0x807ae8f1e3dcfa6788026a24b389a18f43b8daad71212c93fee161a55c307 0xe7a462df055f3c380e25b29ff611c4f26568366a77304724de98429da495e 0x19eef47b1b3d62632ce142e93e7a7b23c830de50aa640f5b33eb3ac5eb31d 0x1fc2802cd126e4c4cfe2fe14087066bfe9102e20c988e154e454ee9a32a15 c507 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c505 : Nat.Prime 0x422042d0f685ee38d22fdc4685bfdfb3018a41dcef497e67144b828b03aceb6717a8ac9 :=
  Hex.ECPP.compact_sound _ 0xad385fb327e348876968fbd8874757c347cfe1394fda4b4fb2fb47520ba23a2138883c 0x274a61f70e5fdbd9488e689e8a44d4112a4d167aabc6df56c34090d2ec8fa00c27a877 0x41c91b65fe090bd03d0ed3b40520a0aae749634b2c311c74c7c2b47c389342d4e84a3a8 0x27b3203805709df603dbbd990a8c806f75ebf47eed216955929093d79c2959 c506 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c504 : Nat.Prime 0x1a822ec904d3709f87426fadc55e0b0d227e085e452dfdbced162c251cd300cea30491762d :=
  Hex.ECPP.compact_sound _ 0x564c89ad66a52fa1ffb31e7f7a10055784e60bdd5e8b75a0acfbf4500a540163296e986d2 0xbf39fafafbc0a343d4d57fa3d73454b0fe0a894a74a81534822ffcfa6ab1a7feb517bccd1 0x1036f2fe41f0521de3d38b9b2dc394b58f55c397c54427493af27a657c21e6127d91800d03 0x422042d0f685ee38d22fdc4685bfdfb3018a41dcef497e67144b828b03aceb6717a8ac9 c505 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c503 : Nat.Prime 0x365c2c66d220ef8bac1e473d39cf754bbc0b9eb6146c8913d30263b6dfdfd76272bd70e1d190d54dd :=
  Hex.ECPP.compact_sound _ 0xca200000 0x332055f26dd868c8284e3e7235ddad15b68655fc85aa964e0015e4bef90deaa47c57f421b7cc47c7c 0x10814c4d1da994f9a31b4d4c979777a75ea283e4e6afae0f06adacd5378bbe5dde145ae93ac9905f3 0x1a822ec904d3709f87426fadc55e0b0d227e085e452dfdbced162c251cd300cea30491762d c504 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c502 : Nat.Prime 0x3f0358783013adad27c4191438c33b378a3a783990b0221581164fdd5c5cbdc425c8ba341a94a6c3de37 :=
  Hex.ECPP.compact_sound _ 0x26a50f57600c614a11c2ffcbc7d36ed16b24d8a7b1f27f5c3a633e3d43ce8a3341188421f057db9edde5 0x90e4768d573535bb4717ebfa88218e5a743b5bfa5c791846aaa1a78ac0a30b49156f1875429a3cdcff3 0x10d22380455001635b60d8629dd16f65bb8d3ed2da7298499ca719989cd8f5aa895d8f9a9a8f280814d0 0x365c2c66d220ef8bac1e473d39cf754bbc0b9eb6146c8913d30263b6dfdfd76272bd70e1d190d54dd c503 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c501 : Nat.Prime 0x13b10ba58f0626461c6d47d651bd02815b324591fd5a3f6412ba702b07c458d96f904b26822bc4cd47653 :=
  Hex.ECPP.compact_sound _ 0x13b10ba58f0626461c6d47d651bd02815b324591fd5a3f6412ba702b07c458d96f904b26820987b747653 0xc0706cce5d20ac362c265e4ed39b76b10b56f703c7a56eb4b16c8f021f9dff9ae5681238ad5f297c4a64 0xeea2f8f4a832e5691bcfd8927f2821c8d66cba096394a1e7122a5af6744d5c8fb9cb34fbdf283d2d24bc 0x3f0358783013adad27c4191438c33b378a3a783990b0221581164fdd5c5cbdc425c8ba341a94a6c3de37 c502 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c500 : Nat.Prime 0x5f417d05f417d05f417d05f417d05f417d05f417d05f4046bf5b7cabd33250f04db2f9d9a16ed269b870b769b :=
  Hex.ECPP.compact_sound _ 0x0 0x42cf0beb5fa9654921bb244da83421eb32def2f6d7682bffc913465d79965bf671c686a93c876f809e2defafa 0x31af98175c9fa5124a432505bd04b9c2317507dfaae1522d89993c7d6590a9b3b49057044e8dfb1ad022f451a 0x13b10ba58f0626461c6d47d651bd02815b324591fd5a3f6412ba702b07c458d96f904b26822bc4cd47653 c501 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c499 : Nat.Prime 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc43d :=
  Hex.ECPP.compact_sound _ 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf693da420ffc43d 0xfb75ec6d02897a9b5e77da6399a07b4273691674eecd0f111cf8370a696e969e4181a73c64a7c1fef04977d873 0x931d831ae435be0af34a7080a89114766624327ef4b34170c344246381baa073b8872104817087530d90b368b1 0x5f417d05f417d05f417d05f417d05f417d05f417d05f4046bf5b7cabd33250f04db2f9d9a16ed269b870b769b c500 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c522 : Nat.Prime 5869 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c521 : Nat.Prime 4190467 := PfA38771.pock_of _ 714 2 22 [(5869, 1)] ⟨c522, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c520 : Nat.Prime 16761869 := PfA38771.pock_of _ 4 2 24 [(4190467, 1)] ⟨c521, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c524 : Nat.Prime 7459 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c525 : Nat.Prime 173 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c523 : Nat.Prime 134202329 := PfA38771.pock_of _ 104 2 27 [(7459, 1), (173, 1)] ⟨c524, c525, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c527 : Nat.Prime 3697 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c528 : Nat.Prime 349 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c526 : Nat.Prime 67093157 := PfA38771.pock_of _ 52 2 26 [(3697, 1), (349, 1)] ⟨c527, c528, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c530 : Nat.Prime 6599 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c529 : Nat.Prime 16761461 := PfA38771.pock_of _ 2540 2 24 [(6599, 1)] ⟨c530, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c532 : Nat.Prime 8501 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c533 : Nat.Prime 3947 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c531 : Nat.Prime 536855153 := PfA38771.pock_of _ 16 2 29 [(8501, 1), (3947, 1)] ⟨c532, c533, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c535 : Nat.Prime 1171 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c536 : Nat.Prime 569 := (trialPrime_spec _).mp (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c534 : Nat.Prime 17179853417 := PfA38771.pock_of _ 25784 2 34 [(1171, 1), (569, 1)] ⟨c535, c536, trivial⟩ (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c537 : Nat.Prime 4178501 := PfA38771.pock_of _ 244 3 22 [(137, 1), (5, 3)] ⟨c283, c12, trivial⟩ (by decide +kernel)

private def certified : List {p : ℕ // p.Prime} := [
  ⟨_, c0⟩,
  ⟨_, c5⟩,
  ⟨_, c14⟩,
  ⟨_, c17⟩,
  ⟨_, c20⟩,
  ⟨_, c23⟩,
  ⟨_, c26⟩,
  ⟨_, c29⟩,
  ⟨_, c31⟩,
  ⟨_, c36⟩,
  ⟨_, c38⟩,
  ⟨_, c42⟩,
  ⟨_, c45⟩,
  ⟨_, c48⟩,
  ⟨_, c52⟩,
  ⟨_, c54⟩,
  ⟨_, c58⟩,
  ⟨_, c62⟩,
  ⟨_, c66⟩,
  ⟨_, c68⟩,
  ⟨_, c73⟩,
  ⟨_, c75⟩,
  ⟨_, c77⟩,
  ⟨_, c80⟩,
  ⟨_, c82⟩,
  ⟨_, c86⟩,
  ⟨_, c88⟩,
  ⟨_, c91⟩,
  ⟨_, c94⟩,
  ⟨_, c99⟩,
  ⟨_, c102⟩,
  ⟨_, c105⟩,
  ⟨_, c108⟩,
  ⟨_, c110⟩,
  ⟨_, c112⟩,
  ⟨_, c115⟩,
  ⟨_, c118⟩,
  ⟨_, c122⟩,
  ⟨_, c125⟩,
  ⟨_, c133⟩,
  ⟨_, c135⟩,
  ⟨_, c137⟩,
  ⟨_, c139⟩,
  ⟨_, c145⟩,
  ⟨_, c147⟩,
  ⟨_, c151⟩,
  ⟨_, c153⟩,
  ⟨_, c157⟩,
  ⟨_, c159⟩,
  ⟨_, c163⟩,
  ⟨_, c165⟩,
  ⟨_, c167⟩,
  ⟨_, c201⟩,
  ⟨_, c204⟩,
  ⟨_, c207⟩,
  ⟨_, c209⟩,
  ⟨_, c212⟩,
  ⟨_, c217⟩,
  ⟨_, c219⟩,
  ⟨_, c221⟩,
  ⟨_, c223⟩,
  ⟨_, c226⟩,
  ⟨_, c228⟩,
  ⟨_, c230⟩,
  ⟨_, c232⟩,
  ⟨_, c234⟩,
  ⟨_, c237⟩,
  ⟨_, c241⟩,
  ⟨_, c245⟩,
  ⟨_, c248⟩,
  ⟨_, c249⟩,
  ⟨_, c251⟩,
  ⟨_, c253⟩,
  ⟨_, c255⟩,
  ⟨_, c257⟩,
  ⟨_, c259⟩,
  ⟨_, c263⟩,
  ⟨_, c265⟩,
  ⟨_, c268⟩,
  ⟨_, c271⟩,
  ⟨_, c274⟩,
  ⟨_, c276⟩,
  ⟨_, c278⟩,
  ⟨_, c281⟩,
  ⟨_, c284⟩,
  ⟨_, c286⟩,
  ⟨_, c289⟩,
  ⟨_, c291⟩,
  ⟨_, c295⟩,
  ⟨_, c298⟩,
  ⟨_, c301⟩,
  ⟨_, c303⟩,
  ⟨_, c305⟩,
  ⟨_, c308⟩,
  ⟨_, c311⟩,
  ⟨_, c313⟩,
  ⟨_, c318⟩,
  ⟨_, c320⟩,
  ⟨_, c326⟩,
  ⟨_, c327⟩,
  ⟨_, c329⟩,
  ⟨_, c331⟩,
  ⟨_, c333⟩,
  ⟨_, c336⟩,
  ⟨_, c338⟩,
  ⟨_, c340⟩,
  ⟨_, c342⟩,
  ⟨_, c345⟩,
  ⟨_, c347⟩,
  ⟨_, c349⟩,
  ⟨_, c351⟩,
  ⟨_, c353⟩,
  ⟨_, c358⟩,
  ⟨_, c361⟩,
  ⟨_, c364⟩,
  ⟨_, c366⟩,
  ⟨_, c369⟩,
  ⟨_, c371⟩,
  ⟨_, c375⟩,
  ⟨_, c377⟩,
  ⟨_, c379⟩,
  ⟨_, c382⟩,
  ⟨_, c384⟩,
  ⟨_, c386⟩,
  ⟨_, c388⟩,
  ⟨_, c391⟩,
  ⟨_, c394⟩,
  ⟨_, c397⟩,
  ⟨_, c398⟩,
  ⟨_, c400⟩,
  ⟨_, c403⟩,
  ⟨_, c405⟩,
  ⟨_, c407⟩,
  ⟨_, c409⟩,
  ⟨_, c412⟩,
  ⟨_, c414⟩,
  ⟨_, c416⟩,
  ⟨_, c419⟩,
  ⟨_, c421⟩,
  ⟨_, c423⟩,
  ⟨_, c426⟩,
  ⟨_, c428⟩,
  ⟨_, c433⟩,
  ⟨_, c436⟩,
  ⟨_, c439⟩,
  ⟨_, c444⟩,
  ⟨_, c445⟩,
  ⟨_, c447⟩,
  ⟨_, c448⟩,
  ⟨_, c453⟩,
  ⟨_, c455⟩,
  ⟨_, c456⟩,
  ⟨_, c459⟩,
  ⟨_, c462⟩,
  ⟨_, c467⟩,
  ⟨_, c470⟩,
  ⟨_, c474⟩,
  ⟨_, c476⟩,
  ⟨_, c478⟩,
  ⟨_, c481⟩,
  ⟨_, c482⟩,
  ⟨_, c485⟩,
  ⟨_, c487⟩,
  ⟨_, c489⟩,
  ⟨_, c491⟩,
  ⟨_, c493⟩,
  ⟨_, c496⟩,
  ⟨_, c498⟩,
  ⟨_, c499⟩,
  ⟨_, c520⟩,
  ⟨_, c523⟩,
  ⟨_, c526⟩,
  ⟨_, c529⟩,
  ⟨_, c531⟩,
  ⟨_, c534⟩,
  ⟨_, c537⟩]

private def exponents : Nat := 0x3c00000000000004400000150000000000000000000008400070170000e000000380000000000000001900000000000000f00000000000000f0000004400000110000000000000000000000000000110000e000000000000000000000000000000000000400f0001100000000000000f00000000000000004400038000000e00000000000000003c00068000000003c00038000001100000000170001000000000000000000000001670000004c00038000000000000000000001400000000000000003c0003c00000000000004c17000000d400000130001600000000000001703c00000000000e03c00000130000f00000000130000005400000130000000000054000000007c00000000000e04c00000150000f0000000000000000000005c110000004400000000000000000000150000000000000000001100000084000000000000000000000e0000000000000000000000000000120000000000000000000003c330000000000000000001603c00000000000f00000000000000e04400000000001200000000000000003c00000000000000000000000000000000000130000004400048000000f00000000470000000000038000000e054000380000000000000001d0000004400000000000e0000000000000000000003c000000005c00000000000000000000000001304400000110000000000000130000003c00000000000000000000000000005c00000000001000000000000000f00000000000000003c00040000000000000038000000008c00000110000000000000110000e000000440000000044000000f0000003c00054000000f08c00000000000e06400000000000000000000000000000000000110000003c0003c00000000bc000000000000000000380000000000000400f0000004c00000130000000000000000000f000000000f0001009c00038000000000000000000000003c00000000000e04c00000000000f03c0000000000000000003c110000000000000000000000000000290000e0000000000000000bc0000000000140000004427000000000003c13000000000003c000000e00000000000001104c00000210000000000000000001000000000000000000000040000000000000038000000005c000000000000000000001100010000000501b0000004400000000000e03c00040000000000000000000000e00000000130000000000000000000000000000000000003c000000000011000000001500013000000000000000000000401f0000000000000000000000000038000001300000000000000000000000000000e000000000f0000000000050000000e0000005c000000f03c0000011000000000005c000000f00000000130000003c000000f0000004400000000001103c00000000000004c00000000000f000000401f0000006c00000170000000000048000000000000000000000f000000000f0000e0000003c000000003c000381100000000000000000000000000000f000000000003800000000000003c000000004400000000000f044000000000018000000000f000000000000025000000000003c17000000000003c00000170000003c000000000000000110000003c00038000000e00000000170000000000000000000005c00038000000000000000000000004400000130000000000000000000000000000000000f00000000000000003c00000000000003c00038000000000000000000000004c00000170000000000000000000f03c00000000001b044000000f0001200000044130000003c0003800000000000003c0000010000000001d000000dc00000150000000000040000000006400040000000000000000000000000000000000000e0000003c150001d000000000000000000000000f0000004400000000000f000000001b000270000003800000000000000017000000000003c110001104400050000001304c0000000000000000003800000000000000000000000000000000000000540000000000140000000023000130000003c000000f00000000000000000000000000000004400038000000f03c00000000000003c0005415000000000000000000000440003c0f0000004400000000000000000000000001300000038110000e0000003c000000000000038130000f0000003c000000006c00000170000004c000000f0000000000000000000000000000000000003c000380000000000000000f00000000000480000000000000000f0000007c000000f0000000000000000000f04c000001300000000000001100000000000000000000000000000f0001103c00050000000000000000000000e000000000000010000000002300000000000380000000054000380000000000000000f000001a400000000000000000000000000000000040000000e00000058000000f03c000000000000044000000f0000e0000000000000000000015c000000006400000000000003c000000000000000000381100000000000542f0000003c000380000011000000440000000000000000f0001304400000000000e0000003c000000004c000000f0000e03c00000000000003c00000000000f00000038000000000000000130000000000000150000003c00000000000f000000000000000000000000000000000000440000000000000000f0001a00000000000000f07c000000f0000e04c000380000000000000000000000000000400000000044000000000000000000001300016000000380f000000000000000000000440000000000000440000000000000ac0000013000000000003c00000110000005c0f0000003c00080110000000000000000001400000000000000000000038000001100000040000000003c00000000000000000038000001000000000000000e04400000000000000000000000000003c000400f0000e00000038000000000000000110000000000038170000000000000000000006400000110000003c0003800000140000000000000000000005c1300000000000001700000000000001100000044000000000000000000001d000000000003c000000f0000000017000000000003c110000000000038000000000000000000000000000000000000f000000000f0000007c00000000000f03c00000000002c04c0000011000000000003811000000000003c0f0000000000038130000004c00000000001100000000000000000000000000000e000000000000000000000400f0001500000000000000006c000000f0000e07400000000000000000040000000000000050000000f05c00000000000005c000000d0000000000000000000d00000044270000000000000000000000000034000000f0bc000002500000034000341100000000000000f000000000000000000000000003c000000000000000000000003c0003c00000000000003413000000340003c350000003c00038000000000000000000000e000000000f0000d00000000000000003c00000000000d034000340000000000000001d00000000000340d0000000000000000000004400000130001100000000000000003c00000000000e034000000d000000000000000000000000003c000000e00000034000000004c00000000000e00000000110000e000000340000000000000000d0000f03400000000000003c00000000000000000044000000d00000050000000003400000150000d0000003c0000000000000001700000000000380d000000000003400000000000003c130000000000038000000f04c00000110000f03c00000000000d0000004400000000000003c000000009c00000000000000000000000001003c000380d00012000000001700000000000000000015000000000000000000000001700000044000000000000000000340f0000000000000000000e0ec00000000000d04c00000000000003400034000000000000034170000003c0003c000000e00000034000000d03c000000000000000000000000000000000400000000000000380f0000e04400000000000000000000000000e000000000d0000d000000001f0000006400000000000004c00034000001500000000000000f04c0003c000000000000000000000000000000110000000000000000000da0c000000000010000000000000000000000000f0000003c0003c000000000000038000001100000000000000e000000000d0000e00000000000000003400038000000003c00000000001404c0000000000000000000000000000000004c1b00000034000000f0000d0000000000000000ec000000000000034000000000014000000002b0000003c000000d0000000000038000000005c0000000000000000000023000130000003c0000000054000000d0001200000000000000011c0000000000000000003c0d0000d000000440f00000000000000f00000000000440000000000000000f0000f0000000011000000000004c0f0000000000038000000d04400050000000004c000000f0001003c0003c0000010000000440000000034000380d00000000000400000000000000000d00000000000000f0000d000000000f0000000000000000000d03c00000000000005c00000000000000000000000000e000000508f0000003c00038000000003400000000000f00000000000000000000074000000000000000000000000000000110000d0000003c000000003c000000000000034000001b0000e00000000000000003c000000d0000004400000000000003c000000d0000f000000340d000100000003c0000000000000000f0000003400034000000d04c000000d000000000000000000000000003c0f00000000000000d0000e0000003c000000d000000001b0000e03c000000000000000000640000000034000380d0000000000000000000d0000000011000000340003c0000000000000000000000000000380000000000000000000014000000001100000000000340d0000d00000064230000000000000000000d03400000000000007c00000000000f05c0004c110000000000000130000003c00000000000d0000000000000000fc00000000000c03400000000000c0000006400000000340005015000110000003000000000fc000000d00000000000000000000000000300f0000000000000000000d03c000000000000000000001100000034000001900000000000000f00000000000380f0000d03400030000000f00000000000000003400000000000000000034000000008c00000000000004400000000000d00000000000001003400038000000c00000000000000000000030000001100000034000000f000000000d00000000000440d00000000000001300000000000300f0001700000000000000000000000000000e03400058000000c000000000000000000000000d0000000000030000002c03c00000110000c05c000001b0000e00000000000000003400040000000003400034000000003c00000130000e0000003400000000000003c00000000340000000000000440000000000000cc000000d0000e044000340d0000000000034000000000000030000000d03c00030000000011c00000110000c05c00034000000000000000230000000000030000000000000000000000f00000000110000003400000110000000000000000000000000000000000000000034000001403c00000000000003c000380d0000d00000040130000003c000600d000000000000000000000cc00000000000c00000000000000c00000034170000004400000230000e000000000000010000000000d0000003400000110000000000030000000003400000000001103400000000000000000000000000e0000004c000000d000000000f0000003400000110000d03c00038000000000000000000000c0000003c1700000000000301b0000000000030000001603400000000000b05c000000b0000c00000000000000c0000002c000000002c000000b0000002c0002c0000000000000000f00000034000000b0000b000000000b0000000000030000000002c0002c000000000000000000000003c000480b0000b0000000000000000340002c0b0000b00000000000000002c00000000000b02c000340d000000000002c0b000000000000011000000000002c0000000000000000b0000b000000000f0000d0000002c000000002c0002c000001100000030000000002c00000000000b000000000b000000000002c000000002c000000b0000b00000000000000c02c000000b0000002c000380d000000000002c00000000000002c0b0000e00000030000000f02c000000b0000004400000000000f0000002c0b0000002c000000d000000000002c000000c0000000000000000000002c1100000000000002f0000002c0002800000000340002c000000002c00000000000003c0002c0d0000b00000000170000002c0002c000000a04400000000000b02c00000000000a000000000d0000b000000008f0000002c00028000000a0000002c000000003c000000b0000e04c00000000000a0000002c0000000000000000b0000b034000280000000000000000d00000000000280b0000a000000300b0000004c000000b0000002400000000000902c00000090000b0240002400000000000002400000000000002c0b0000b02400000000000904c00000090000002c0002800000090000002c0b000000000003c0b000000240002000000000000000009000080240002c0900008000000000b0000002400020000000902400028000000801c0000007000000240002407000070000001c0700000024000180d00005014000100509800

private def exponent (q : Nat) : Nat := if q = 2 then 3 else (exponents >>> (10*(q/2))) % 1024

private def certifiedPrime (p : Nat) : Bool :=
  if Nat.blt p 1048576 then trialPrime p else certified.any (fun c => Nat.beq c.val p)

private theorem certifiedPrime_sound (p : Nat) (h : certifiedPrime p = true) : p.Prime := by
  unfold certifiedPrime at h
  split at h
  · exact (trialPrime_spec _).mp h
  · obtain ⟨v, _, hv⟩ := List.any_eq_true.mp h
    exact (Nat.beq_eq.mp hv) ▸ v.property

private def valid (q : Nat) : Bool :=
  !primeBits.testBit q || (Nat.ble (2*q+1) (2^exponent q) &&
    certifiedPrime (2^(exponent q+1)-(2*q+1)))

private def group (g : Nat) : Bool := (List.range 64).all (fun i => valid (64*g+i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group0 : ∀ i : Fin 16, group (0+i.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group1 : ∀ i : Fin 16, group (16+i.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group2 : ∀ i : Fin 16, group (32+i.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group3 : ∀ i : Fin 16, group (48+i.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group4 : ∀ i : Fin 16, group (64+i.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group5 : ∀ i : Fin 16, group (80+i.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group6 : ∀ i : Fin 16, group (96+i.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group7 : ∀ i : Fin 16, group (112+i.val) = true := by decide +kernel

private theorem all_valid (q : Nat) (hq : q < 7920) : valid q = true := by
  let g := q/64
  have hg : g < 128 := by dsimp [g]; omega
  have h : group g = true := by
    let i : Fin 16 := ⟨g%16, Nat.mod_lt _ (by decide)⟩
    have H : g/16 < 8 := by omega
    interval_cases v : g/16
    · simpa only [show 0+i.val = g by dsimp [i]; omega] using group0 i
    · simpa only [show 16+i.val = g by dsimp [i]; omega] using group1 i
    · simpa only [show 32+i.val = g by dsimp [i]; omega] using group2 i
    · simpa only [show 48+i.val = g by dsimp [i]; omega] using group3 i
    · simpa only [show 64+i.val = g by dsimp [i]; omega] using group4 i
    · simpa only [show 80+i.val = g by dsimp [i]; omega] using group5 i
    · simpa only [show 96+i.val = g by dsimp [i]; omega] using group6 i
    · simpa only [show 112+i.val = g by dsimp [i]; omega] using group7 i
  have := List.all_eq_true.mp h (q%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [show 64*g+q%64=q from Nat.div_add_mod _ _] using this

end BitInverseFinite

theorem OMA.solution : OMA.R_oeis_a339268_R1.H1 := by
  intro n hn hmax
  let q := Nat.nth Nat.Prime (n-1)
  have hq : q < 7920 := Nat.nth_lt_of_lt_count (by rw [BitInverseFinite.enough]; omega)
  have hprime : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hb := (BitInverseFinite.bit_spec q hq).mpr hprime
  have hv := BitInverseFinite.all_valid q hq
  simp only [BitInverseFinite.valid, hb, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Nat.ble_eq] at hv
  exact (BitInverseFinite.project_iff n q rfl).mpr
    ⟨_, hv.1, BitInverseFinite.certifiedPrime_sound _ hv.2⟩
