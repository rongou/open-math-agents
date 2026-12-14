import OMAReductions.R_oeis_a051179_R2

/-! Each displayed largest factor of F₈ through F₁₁ is a prime greater than the
entire preceding Fermat number. The integers are from OEIS A070592. The elliptic
curve certificates were generated with PARI/GP. The verifier is from the merged
A231577 certificate by @KoaOkano, based on A038771 (attribution below). -/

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



namespace PartialOrderPrime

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
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega


def test (N b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) &&
  (pmf (Nat.size F + 1) b F N == 1) &&
  L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)

theorem sound {N b : ℕ} {L : List (ℕ × ℕ)} (h : test N b L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : N.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  change (decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) && (pmf (Nat.size F+1) b F N == 1) &&
    L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,pmf_eq] at h
  obtain ⟨⟨⟨hN,hF,hsize⟩,hpow⟩,hfac⟩ := h
  by_contra hcomp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ N := Nat.minFac_dvd _
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % N : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v N
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add,Nat.cast_mul,hn0,zero_mul,add_zero] using he'
  have hpw : (b : ZMod r)^F = 1 := by
    rw [← Nat.cast_pow,← reduce,hpow,Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he;rw [he,zero_pow hF.ne'] at hpw;exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hqx : q=x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    let z := b^(F/x.1)%N
    have hz : (z : ZMod r) = 1 := by dsimp [z];rw [reduce,Nat.cast_pow];exact he
    have hd' : r ∣ z+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,hz,hn0];ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b^(F/x.1)%N+N-1) N at hh
    rw [hfac x hx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le;omega : 0 < r-1) hdiv
  have hsq : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F^2 < r^2 := Nat.pow_lt_pow_left hh (by decide)
  omega

end PartialOrderPrime

namespace FermatPrefix


set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedFactors : Nat.Prime 0x3a294c585a8f5c7073e36ee3637cab2586d049baa0ba2c911801 ∧ Nat.Prime 0x15b363d6813950b9e8cae31e65cd31be62654b166786c86eca58c2ffe48aa9ea327a500b6ae44c6d801 ∧ Nat.Prime 0x48dfcd5a515efc2c791cc8aa67814e7e2392c921dd5711a8f7f79df5787220610acca470533d4c7a8f5124cabda661efce3417562d7d236ed4e6a37977025b9de734bc8b31cc52b0618d89f86fb78b0e4b1063d88b82851a1edef8ce08077e98dd34c6810e9806001 ∧ Nat.Prime 0x839c858de1328df2c2b972c76a75b452f403ff69810ea6231969033841bc4bd0230e7632be6e703e1b0e54efe7d711b1591cfaf6c763255425203a66bfffa8003d3d3beafef433a26347f4316d13d4d943435a6fe5ff46caef263e7ee627a4733002e8f283113fe35e38a69d436d75a483314cdd19523d740f328e1a55e19d1101311a27ebbe8f97fa67ad605e34a80a587b458aacddf129586abf4781fe82bc5b0c249f74aa0c5ad8db5afff1d0b31f4a4767f0e76f890f8d4230648637fa6492b701e829237e235e358a509cb37364366832d9258ab32d006fc6b8a7bda0da2322ceca31a681eda001 := by
  have prime_d4735e3a265e16 : Nat.Prime 2 := by norm_num
  have prime_4e07408562bedb : Nat.Prime 3 := by norm_num
  have prime_c0509a487a18b0 : Nat.Prime 233 := by norm_num
  have prime_4a30a219a9d766 : Nat.Prime 449 := by norm_num
  have prime_c78961d3d782d8 : Nat.Prime 761 := by norm_num
  have prime_44cb730c420480 : Nat.Prime 43 := by norm_num
  have prime_abe0ccdc1f6402 : Nat.Prime 4931 := by norm_num
  have prime_eec40ecc6024fe : Nat.Prime 5088793 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,1), (43,1), (4931,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_4e07408562bedb | exact prime_44cb730c420480 | exact prime_abe0ccdc1f6402
  have prime_1fb47a5c9ecb40 : Nat.Prime 7745142947 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (761,1), (5088793,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_c78961d3d782d8 | exact prime_eec40ecc6024fe
  have prime_7f420263d9793b : Nat.Prime 1181378937502623943 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,6), (233,1), (449,1), (7745142947,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_4e07408562bedb | exact prime_c0509a487a18b0 | exact prime_4a30a219a9d766 | exact prime_1fb47a5c9ecb40
  have prime_fadb19bfbddde1 : Nat.Prime 547 := by norm_num
  have prime_7e62ce15499878 : Nat.Prime 2237 := by norm_num
  have prime_4baf1eea1112b9 : Nat.Prime 2447279 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (547,1), (2237,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_fadb19bfbddde1 | exact prime_7e62ce15499878
  have prime_7902699be42c8a : Nat.Prime 7 := by norm_num
  have prime_4a8596a7790b5c : Nat.Prime 173 := by norm_num
  have prime_58070c528ac8e3 : Nat.Prime 1303 := by norm_num
  have prime_40d44dc0f324ed : Nat.Prime 5410057 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,1), (173,1), (1303,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_4e07408562bedb | exact prime_4a8596a7790b5c | exact prime_58070c528ac8e3
  have prime_33599c044ba691 : Nat.Prime 151481597 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (7,1), (5410057,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_7902699be42c8a | exact prime_40d44dc0f324ed
  have prime_e4366e4193d241 : Nat.Prime 2224306387347379 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (2447279,1), (151481597,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_4e07408562bedb | exact prime_4baf1eea1112b9 | exact prime_33599c044ba691
  have prime_77189a009e3e3f : Nat.Prime 32911 := by norm_num
  have prime_3346f2bbf6c34b : Nat.Prime 107 := by norm_num
  have prime_05ada863a4cf96 : Nat.Prime 149 := by norm_num
  have prime_3635a91e3da857 : Nat.Prime 271 := by norm_num
  have prime_69907fa9abb0fd : Nat.Prime 69128849 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,4), (107,1), (149,1), (271,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_3346f2bbf6c34b | exact prime_05ada863a4cf96 | exact prime_3635a91e3da857
  have prime_9c9c0feef45275 : Nat.Prime 27301194593269 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (32911,1), (69128849,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_4e07408562bedb | exact prime_77189a009e3e3f | exact prime_69907fa9abb0fd
  have prime_8d1ede4f889e0e : Nat.Prime 317 := by norm_num
  have prime_3fdba35f04dc8c : Nat.Prime 13 := by norm_num
  have prime_d6d824abba4afd : Nat.Prime 97 := by norm_num
  have prime_48af26beb80f0b : Nat.Prime 1619 := by norm_num
  have prime_30e4c02268d49c : Nat.Prime 727 := by norm_num
  have prime_ac30a336c72cb1 : Nat.Prime 216647 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (149,1), (727,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_05ada863a4cf96 | exact prime_30e4c02268d49c
  have prime_90cebbc7ee9d20 : Nat.Prime 5307571592077 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,2), (3,1), (13,1), (97,1), (1619,1), (216647,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_4e07408562bedb | exact prime_3fdba35f04dc8c | exact prime_d6d824abba4afd | exact prime_48af26beb80f0b | exact prime_ac30a336c72cb1
  have prime_5182cfd4af221a : Nat.Prime 121140014017565449 := by
    apply PartialOrderPrime.sound (b:=29) (L:=[(2,3), (3,2), (317,1), (5307571592077,1)]) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact prime_d4735e3a265e16 | exact prime_4e07408562bedb | exact prime_8d1ede4f889e0e | exact prime_90cebbc7ee9d20
  have prime_8808b5e40757a3 : Nat.Prime 0x1714507fece8b569ca3ffc1 :=
    Hex.ECPP.compact_sound _ 0x0
      0x52199d2751bf66c7acd325 0x16571b1e3c4a72f3b4c40cb _ prime_7f420263d9793b (by decide +kernel)
  have prime_12a81b6ee32568 : Nat.Prime 0x1f7b058d7df59fbc21c898d161 :=
    Hex.ECPP.compact_sound _ 0x0
      0x6f619689a86e7a4a7b9715bd8 0x39e570b23e61723c53829406 _ prime_8808b5e40757a3 (by decide +kernel)
  have prime_c366276072f213 : Nat.Prime 0x326940f5ae3a73a3d61a0f93b880cb88d13 :=
    Hex.ECPP.compact_sound _ 0x0
      0x2c79f6f7486a08388fd1432d9dabe9f9192 0x2dd5fc8399311745fc62b296b2b3b2870da _ prime_12a81b6ee32568 (by decide +kernel)
  have prime_a698fb35a569c5 : Nat.Prime 0xa5f6e846f73e8fc586b51c09c8f382548bb59b2477a4d :=
    Hex.ECPP.compact_sound _ 0x0
      0x1d32363f88c420242be4ab64bac3a2f645fabf07b438c 0x70cde8606f2271dd9cf918eff4114c94a1bdbb3fa3eb2 _ prime_c366276072f213 (by decide +kernel)
  have prime_b305b0d258a379 : Nat.Prime 0x14980189dcca4ec2e7876979f1479c29b5fb32386aabc9d7eb :=
    Hex.ECPP.compact_sound _ 0x0
      0xafbf1ac9e517490b9d3bd39aa1da3f699ed1315bea44ec4f7 0xcb74aef513df02ffb5cd42ed4e03aff9d496fde8fa6418b87 _ prime_a698fb35a569c5 (by decide +kernel)
  have prime_594f5c0b8e7a6a : Nat.Prime 0x3a294c585a8f5c7073e36ee3637cab2586d049baa0ba2c911801 :=
    Hex.ECPP.compact_sound _ 0x0
      0x28b3cbca8de6a7e26cef48342bc330882c42605841e66b8a1d02 0x2b8e498b12aeefb4be1435d88fd920a2389db1b1774102f926ed _ prime_b305b0d258a379 (by decide +kernel)
  have prime_964047375d3e2b : Nat.Prime 0x26c63c1942a2cd884847ff9 :=
    Hex.ECPP.compact_sound _ 0x0
      0x15f9e7b3110a6b65750abe7 0x1c0ca081d7fa754c9d9ee9 _ prime_e4366e4193d241 (by decide +kernel)
  have prime_5e9f71bf7b82d4 : Nat.Prime 0x47779d6c43937499601ac819ce57d :=
    Hex.ECPP.compact_sound _ 0x0
      0x42f3de5f85d75a4b68204ba7a1bee 0x1abe4b3725d43d0c6408d1dd82f3d _ prime_964047375d3e2b (by decide +kernel)
  have prime_1e46d04da1b0d7 : Nat.Prime 0x7bcef92797fefee35d3551b189e8dcb15b :=
    Hex.ECPP.compact_sound _ 0x0
      0x72efcab9609864f7121f71b37ec3a3c876 0x5ccb9c9c8d732789bb010eda4f24f47bac _ prime_5e9f71bf7b82d4 (by decide +kernel)
  have prime_07ca3aea07c5bf : Nat.Prime 0x16d9f37c8ecdd08b76f94bdea8ca4e36ae6b59 :=
    Hex.ECPP.compact_sound _ 0x0
      0x742daa61d371977e2e6e73ae4cb4f22ba06e8 0x32177d4e6f41bfeb867ad7cdd861499702f97 _ prime_1e46d04da1b0d7 (by decide +kernel)
  have prime_d3e87778325f75 : Nat.Prime 0x28fb83d25cf56ba2ff8bb211bfa4bdf2deea4d04b16553a6f :=
    Hex.ECPP.compact_sound _ 0x21185ccaef9804812d4152bd04e3b41e27166028fce30d557
      0x1e90adb947fb3c7804fda2856b7525311ec40da927f936bc8 0xf7c38774184b8c0558cd64032a0ee93f316d027cfbf4b97 _ prime_07ca3aea07c5bf (by decide +kernel)
  have prime_f798a3b5bfc1c1 : Nat.Prime 0x321bf55ad0b6075412b4f4768014a9ee63c954aa6276bc2c0e9b719 :=
    Hex.ECPP.compact_sound _ 0xedf4bedb41cc4f2cd2b9d241ee4c176dda9b14cce92d3a818707ea
      0xe5d6d923add109a92a927b875eba431e72451a1252d9e4b4b3d3a1 0xeb52a203440f9ee34deebfbd632450bcda66d256212a94eec0849a _ prime_d3e87778325f75 (by decide +kernel)
  have prime_933ae4c01023a0 : Nat.Prime 0xee04cd6f5f60a2cf58db8932e0609d4079e49e50772f32ef9a5ae319 :=
    Hex.ECPP.compact_sound _ 0x933a3c06176fc8704d26f51144e19398c574dce7e426af51194dca1b
      0x5188ea3b0784d638086c2b8516493ed488683f3ccfb4facd64e8f702 0xdbe232f4ae29dc72a444e7c611384e2e99c3582d6142f1c139f5d203 _ prime_f798a3b5bfc1c1 (by decide +kernel)
  have prime_f86fa324bde5ba : Nat.Prime 0x69906d44e72311f549fecde76a77990c5957074d67bc3050688422033f41 :=
    Hex.ECPP.compact_sound _ 0x4e3a8dc2e8ac06cd082824503ebaedff041e46b37f404666e27dfa392919
      0x676b9ab3d7c6d73eb70677aad256b6be8df951f0a13f4305921ca24a6a9a 0x40ba9ad3febbf97e5cfa291af61d8f71ccc108ec5790c5f9e04db8a73d62 _ prime_933ae4c01023a0 (by decide +kernel)
  have prime_c99275f49066b6 : Nat.Prime 0x3688a81ebb9a41b79c4f0eeda99dc324252e2a9736f60b9ecfbee01e7a6a987c8d90b06d95 :=
    Hex.ECPP.compact_sound _ 0x3098b34d093c09fd2508c08a3ce76d08858503ff3d011ffb8d22e2ebc1e2d96561a7a477b4
      0x3f07eeaf973c9c645bb95c80f4ed5b8f4df2121d1da1aa4255ff1198e6523a8a2b61146bd 0x40009925b433284a5e4f26a703537ea1ee911dec5feec23e1646a859767f0798df3cb1582 _ prime_f86fa324bde5ba (by decide +kernel)
  have prime_1f9eae76e17a70 : Nat.Prime 0xcdc153cbe5ada8121a7a308882dbea9b5915be75a556927b11f968d46eb2d9810304d9be528991f5 :=
    Hex.ECPP.compact_sound _ 0x0
      0x4ba15aef5ed93258914d3a4ff9019c989f276b28266d34bce2eece74961757d09985fddc44d52d79 0x2655f17772db045a0db415c3bc59bcb2acc770718ac053fd5098abee411f070f9e19d77ed70cd04d _ prime_c99275f49066b6 (by decide +kernel)
  have prime_7c52a0c68ff90c : Nat.Prime 0x15b363d6813950b9e8cae31e65cd31be62654b166786c86eca58c2ffe48aa9ea327a500b6ae44c6d801 :=
    Hex.ECPP.compact_sound _ 0xc53ba185c6a72037b8ee080a3642064b45d00593bbc5650547d023a5853c04bf8604031412b995cac9
      0x3fa34afcd7f2f80b8ade87c15819d1bb44d29bf8339fdfccc5f399163eb3438d9ab3e4ca0e4484a9de 0x13fe7b5206054c6bac19e1317b4357e7fbb10e08731cb8870f41c51c476c1471b500e5981539993fbbf _ prime_1f9eae76e17a70 (by decide +kernel)
  have prime_680630e944be62 : Nat.Prime 0x14dd529a5d14465ae9fb :=
    Hex.ECPP.compact_sound _ 0x0
      0x10564e90608a6588bc63 0xa3cbde533510d182113 _ prime_9c9c0feef45275 (by decide +kernel)
  have prime_a3e2b3bb1b79ce : Nat.Prime 0x920d42388ae7fb91f431 :=
    Hex.ECPP.compact_sound _ 0x0
      0x6675aea0fbfc1b0e811 0x465eb9017d418f399551 _ prime_680630e944be62 (by decide +kernel)
  have prime_a1cae2bab33f49 : Nat.Prime 0xb9811516def5bf258f61e1281 :=
    Hex.ECPP.compact_sound _ 0x0
      0xa33d73e8226d3b9e85507a9ae 0xaae227f9a6af1038e0c8044d2 _ prime_a3e2b3bb1b79ce (by decide +kernel)
  have prime_e8c16bed038511 : Nat.Prime 0x13f510bf750667047dcd2be16ce291 :=
    Hex.ECPP.compact_sound _ 0x3cf75406f69f7d456f6ea0d60fbf7
      0x1c11f8644cba74d3d53684904ec0b 0x51a642c0bd533b084def35f01c037 _ prime_a1cae2bab33f49 (by decide +kernel)
  have prime_b48557a4387dfb : Nat.Prime 0x28fc29da80f08b92446d7a8dc45e2523ec9 :=
    Hex.ECPP.compact_sound _ 0x235b7c76d031d1f8df2fe06b21f359ab87e
      0x27cb11b39ea41674c77bf3612f57d26a087 0x206c1da8b3b67816b34acfde4d5b4cffff7 _ prime_e8c16bed038511 (by decide +kernel)
  have prime_98f4d9fd3152c5 : Nat.Prime 0x16053350a8a4bd4d0f0bc1255a3fb982f507867 :=
    Hex.ECPP.compact_sound _ 0x0
      0x44c93562c055db38d9e20836ed859d17565a0a 0x13902146f4ca364d1da43cfbfb89e5aba8f32e6 _ prime_b48557a4387dfb (by decide +kernel)
  have prime_fb8a370fabc79a : Nat.Prime 0x2f231836628d5b70e163733aa1dbb03dd292925d00e1 :=
    Hex.ECPP.compact_sound _ 0x0
      0x2a39e4fbaf631b082ec3045075c63890267ab8bc8334 0x748f4e14d2bf8c9ffba6fa53548042583f62e5bb594 _ prime_98f4d9fd3152c5 (by decide +kernel)
  have prime_36bc2e7c1aa006 : Nat.Prime 0xa727a34c5b5ae5d33a427a0c6e5bcf9e8c4509fbaf5a72b :=
    Hex.ECPP.compact_sound _ 0xa727a34c5b5ae5d33a427a0c6e5bcf9e8c44e7be995a72b
      0x6d3bfb500aa98d214f9160a91fbc55d9e1923a7683bc6b2 0x320b00e102c82f04e22f6162234e42054dc0836b7c07bb5 _ prime_fb8a370fabc79a (by decide +kernel)
  have prime_23c89c7aa84365 : Nat.Prime 0x63ffb682eff7d160fcf667e488ae8bb203d13ecd675fbf2e64ebf9 :=
    Hex.ECPP.compact_sound _ 0x0
      0x17f04385d9aeed95bc852be296982c47ff63ce051e2e14ff67a825 0x48efb487ce66ff8197d2b81aef305eb41e1667c5163baae5862743 _ prime_36bc2e7c1aa006 (by decide +kernel)
  have prime_d6d086db24e558 : Nat.Prime 0xfc9da7b71c6ef109b52de3566d4b14799d92e43d241bcd49cecf5697f231aab9d :=
    Hex.ECPP.compact_sound _ 0xbc1379943317ef7bd62f376c95a52ea09a291320e0561f78f72064bb1510ca2ae
      0xbc6b30035a091b351ae75e738b4a2c3b4ca5271e45565923a79dc0c0c530b2087 0xe55b302b2a5aeae750912e6189e948c82625bd725cc3769a0991312b8b367efe1 _ prime_23c89c7aa84365 (by decide +kernel)
  have prime_62e8b9918feb70 : Nat.Prime 0x1bd04d0e1e084d1974441f4ff62c95a8d7ddd4a2ca77439d3ce96c3df3f81a66e81749d05d1f :=
    Hex.ECPP.compact_sound _ 0x1bd04d0e1e084d1974441f4ff62c95a8d7ddd4a2ca77439d3ce96c3df3f81a66e81746bbf97c
      0x131ccdd1932f216d2ebb7758113f89f28dcd255c6c6cbbd36ba73a8690e5a3d9eec2df1ece25 0x17131a0eed4ce33a22e37709fbd4420bfcf35e465089e97e10dde419101f81fb66af9101b405 _ prime_d6d086db24e558 (by decide +kernel)
  have prime_7579f2b6d950c2 : Nat.Prime 0x2871a40bc72b921c43500e8805b6549ec3e4506e9c2d73fe01f975d036c4ed62f6e334dc448cc9f :=
    Hex.ECPP.compact_sound _ 0x2871a40bc72b921c43500e8805b6549ec3e4506e9c2d73fe01f975d036c41126f76e573f6a8cc9f
      0x20d65d6aa30b9b5b50af235825e3dc87c00a1266307e3533fad04040bd93fcc8da94384b68fe4b0 0x19dbac3f87f3671148a44c126816a17d7d2b71e18106a488a28d8813670447b3a64b3836c23302c _ prime_62e8b9918feb70 (by decide +kernel)
  have prime_282d3b79cf0671 : Nat.Prime 0x3a2fff5431fcdfa649981de812b7e29eab356af830417efccbf6aee3c0a71b560bc8fa03e63540c42d :=
    Hex.ECPP.compact_sound _ 0x27d2ed3be31ec39a722bbf3d000000
      0x34a5594b9c0e04dcd686bec82880e16e2d99e9089958d64a9af64b03005ffafe0fff65a36effc481f4 0xf04f1b3a3d4882465f022c4712b7427e3b2d927d60a5c5967de8805d416ba94617eda54be3057ed0d _ prime_7579f2b6d950c2 (by decide +kernel)
  have prime_af3152818ea35a : Nat.Prime 0x118c31d258da695b62895dc6b6a0b6be8da8ef5a9018356a30b4d21733f166c641d385adc603d08d1d45a9ac06317 :=
    Hex.ECPP.compact_sound _ 0x118c31d258da695b62895dc6b6a0b6be8da8ef5a9018356a30b4d21733f166c641d385adc603d08d1d459d0a06317
      0x3b9302f9032e0d7293fd9880d81640f23d321ab1b7e22c4f7a4ab188fcc0e61a69d1309dfe16a3b901d04695eef8 0x114763da095986e1bf3a2d31d27da09eac8589f63e9a4d9c099b7b72727a50405e5845e7328c76348ebfc0afb22b4 _ prime_282d3b79cf0671 (by decide +kernel)
  have prime_8e3c836c7a19bc : Nat.Prime 0x1d70f135937cfebd0120e0e816f8b56e4f3c6cf3a1ebbe2b8db7e51ccc8eb3fe9a0154dc12ce40da54f1ab7fade93ee6d93b75 :=
    Hex.ECPP.compact_sound _ 0x0
      0x1095db503f3ea132db08966dfe90b55acebe897c5fbca3abf839e6b87eee6640b7f12d4a14ee6bc9daa8109cdf31fb6367904d 0x526432757a3f4c39820d0c7d2bd5e892ba54204aa41f3c5baa4514f9e848b107d0ba835ae04b93960460432aca71546246b17 _ prime_af3152818ea35a (by decide +kernel)
  have prime_4ad7a6c7e4a137 : Nat.Prime 0xae58d4694568348742aeb3de6808d2693d39d532c2e00a29eb3d3289d75ddbe7f9359368c06eb82ba83f88ba6ad89ec1cf7691359 :=
    Hex.ECPP.compact_sound _ 0xae58d4694568348742aeb3de6808d2693d39d532c2e00a29eb3d3289d75ddbe7f9359368c06c3afcd48156ce31317c05dba691359
      0x48d6e1a5a2cee328d693f07a9028e0a400b956941ecce33b8f7fd3d2869bc7f04d079b74eaaa269bdc0bd69e5d102206f636777e 0x175e30c67858bd43c8fc7d9f9f568c910897c9a23598a294bb473934884c079078b3f571198678887c5e3b6feb44eb9fdeaf6fcc6 _ prime_8e3c836c7a19bc (by decide +kernel)
  have prime_fd0d83e8d5660c : Nat.Prime 0x2b96351a515a0d21d0abacf79a02349a4f4e754cb0b8028a7acf555bb4c06a01c189101b33408297b4c2701bd466c26c4e3abe7531 :=
    Hex.ECPP.compact_sound _ 0x2b96351a515a0d21d0abacf79a02349a4f4e754cb0b8028a7acf555bb4c06a01c189101b33408297b4c2700e10a6cb1e746d1e7531
      0x26c9b1cb86b0f6d3860726ae8b9683fa104c38fdd1deb96dbffe99ec03025bc07c1d1ac5a3d6f38a6add6581f6619475a9b1756376 0x124226d42a8e9869e2e9c8a8fd8578804846d599c4ea07a9fec514dd7a0cbfcb754b00d423e774a4d4fbc2d79ff7ca5553f2c2918b _ prime_4ad7a6c7e4a137 (by decide +kernel)
  have prime_8ae9511cc2ebf9 : Nat.Prime 0x196c0bd8e992d5c8c90521522a03694e406172ca4ad252fb64c10d77c4446c674e4ed8ca01b7b6039ec0b842cab3777c65ea3372dc32f :=
    Hex.ECPP.compact_sound _ 0xad315de5ea1d1c9c2bb985c0b801b9dac46b952f19f5bb4761627b11286a853964eda97d6f4b0f1fa1c6f25f69cc260a6aac700ebebe
      0x10014bd5d7ab59245098d837e70461965763e571f169b18c9977aa7683c67d30f4ed30f79d33dfafff1c3fb6ebce20d36f34c6c6908a3 0x24cddc9cffd0ccb296aa147a36e2c54c5a381efa8f4cdce2130d884b53d4dad466d9d455c462424f687bdd30929b38625c0e49db577f _ prime_fd0d83e8d5660c (by decide +kernel)
  have prime_9df424a3687201 : Nat.Prime 0xd49c9f15197105f0392fe7ac295e87b3706efd05d3c1000079a28da1144256dcb9ae1eae34359cc4cdd6971f86f68b66bf434595ec01d86d :=
    Hex.ECPP.compact_sound _ 0xd49c9f15197105f0392fe7ac295e87b3706efd05d3c1000079a28da1144256dcb9ae1eae34359cc4cdaec4324b136ca324d119d6af01d86d
      0xc9fcc454d8d9a7a8bd96dfba89d23b3412ed82302d722ff1743e5b6d4f641c2d52505a1540a5729f4484b832b929bddc315797bb6b3e9bf6 0x8e0973a1e8cc16f9b9a085e73fc37e03820327e1ff9a7a6e8e15d40e63446643d39d82d96730f8f78cf8b135be55ea033e0a15d98ec935b5 _ prime_8ae9511cc2ebf9 (by decide +kernel)
  have prime_c74b778afd6104 : Nat.Prime 0xe1e669066b08164f3cc2e626ebf4702ea775ecd630fd1000813cb67ad2faa4a3a8f6efa46f674753d9d1c6e82bd5470dba091ebcf5567353b :=
    Hex.ECPP.compact_sound _ 0x8e2233140ec657605fe131882c537c566032285696c2ecb0ce33e0243a946fe1c11cb0da3a98ced36e13fd53ba60d0e4850f80dcb56ac4354
      0x3b0da3afa35f91d2b2db7b30ebbdda7c356b9bb3b74916e4cf009bf4ff15c89175fee623d6d83057f965a863c62410f7f0e79cbd115c63a9b 0x5e0efd875ee238de6c273eb533d72676e316ecdb3c4b8b5775b2ddad4bb1e3e1cc84c90f4296b5825ede2b8a881ed416435be2329ec04ae _ prime_9df424a3687201 (by decide +kernel)
  have prime_a03891e1083234 : Nat.Prime 0x251d09bb34ef99224e9c892ddefdedba3a3528c404966374053b887ed79f0d71abd1575e5a9bc0080fa4039c42389ea56600c370478862f675ea1 :=
    Hex.ECPP.compact_sound _ 0x0
      0x198d68fe2560699ce9555718229e46db2bd5e9485972024862ebbfaaf136a9c1526331d7815e6892bd1e36a225a6bb67f6e747bf6d033a3547cf4 0xbb9b13a34c709035ae017be8eb593f11746a3446294ed97e55f046b0799e0750a8dba884bf0aff073cac9d6f1d988154b40e9e11c6a1c9911d0a _ prime_c74b778afd6104 (by decide +kernel)
  have prime_426a02786922c1 : Nat.Prime 0x889f7687a46c5a3d70dd1432de34a1a7152b7174e616476d689124e06d46164ccf494f86c12a32c0a8869898ad6e8203f26f150fa72fcf4e3d59085c6e0e7 :=
    Hex.ECPP.compact_sound _ 0x170754c6456b63625f5da2578a03a465c46ba32b12f83f6658b85cffaccb048996e98fbac029fbb0b8b1d1c680335d5fdc90684d4220de27af05c931a3bd
      0x6778ccb2a1d7f721887a21cbd4a8be97b3be22014f86e4a897005790d2adb4fcb339dc048c7415efe8d72d0148966d93b662efc95b11d147918996e7faa31 0x775e3b686970fd4993928d41ebb560baf95c937c86a3ea9db777204a11803e6a3e39abe7f51951a0c4e22dff9fa2d378e27f98569bb7afa8464a1b7e991a7 _ prime_a03891e1083234 (by decide +kernel)
  have prime_917eb9b74c0f12 : Nat.Prime 0x8512801c3ddc1e9cd137c0580c06e7ddd85e497d0029be14125a03b8e56514913fe0c4eb1963f3bb107b01c4e36c1f4169aa95b395a751ef2d6206145fd3a04557 :=
    Hex.ECPP.compact_sound _ 0x8861bf413d2127781f0ee20a777abbceb910df73822e039c5ed0158bc61d461ac4998dbfcea29e82424e63a7c615e4c5d38c363f0ee7868f9dc68080d46162738
      0x1896d1ee7a2df0a9f8bda4ff494ac5b9af70cf3fdb446a32c47d8d637b75bad5825545f988bf16462141c50fe0795033f11bc1ec9434f1c801dbd3653d0c9e9532 0x415bf2167d67ccb950ab24e13b93111044dddc5f73fd76588f5f51f093a00b60be336d50ce1c4997c93eef38dd515f352ff25a1c942b11d2b7134065004deccc65 _ prime_426a02786922c1 (by decide +kernel)
  have prime_bd819ee7fdd50c : Nat.Prime 0x8bf7158b23e01fe80e4bbcb9be700103d568dbf18dc58d02cf2f5514bc4caf1a1e99d8e977acb309945bee4eef875d376600f952b248ede46ec6cdf3366a237ce96f6da7071 :=
    Hex.ECPP.compact_sound _ 0x2de0dffdde0ac403b69665a7c27e356478eb98dba7edaab3a989782bd0d14477fab72f837a708348321a073599a71b2163c32c533233ce776310728c2f168261cc974cfffbf
      0x28ab377c15e086e1f8f2257584a85f8dd9cf622674918be0bf718fb76d2f86e0f07cbd801e6b0b8b130b67caafebf20eed01036316b3c36848d0bec9eed194b81cf41e8fbd2 0xf73f06b4ae6ed077b4704bfd4ed56ac0f9f3f214041b278d343fc2d2aafba09002295e0a032f1ba0912307350f2fb994cf7bc6611fc9f886161383b852c6a7946abb7e3d73 _ prime_917eb9b74c0f12 (by decide +kernel)
  have prime_d829c009edc850 : Nat.Prime 0x32554a5cbaac88abe6dd336f9874611ab176af122daecbcd04835874691fe94310c8aac54706b09859d816200fa9e270cab75b903cda50ce15f4d1b1d8dce14e1fac48985888349539 :=
    Hex.ECPP.compact_sound _ 0x1624f8b008265e8229886406fdde87f6bc50b116732e82801c78b28940c08371c9f4f2b7189f56ce043ec22001d460c9537a075416476f6d9404b87191a87f3fd7ade66937edede6c1
      0x3149b007392ca6eea9ef8b1c23c7efeb8dce77745d3cee4a2ae7d01ca113d3fac1f4779c9f00cee50fc064dea2b614813abc46095c4f569c643fd9e041dcc510e0599a3083c51725fc 0x26064d25e9220ad4e7a2d83dad37d17b5c2da71d608a1b53f8cdf7c1ef3b2c49db30e9b72cbaf6aee33fec71df899016327059da2f290c3ea1759e011372e7249ea0c8a79b72106275 _ prime_bd819ee7fdd50c (by decide +kernel)
  have prime_8056b89ab8b190 : Nat.Prime 0x5ec496029778d953a8ac7ad81d0b1ed4422175a03a031bb8027f4c8b2dee15304599d1876eb7f68435bc86f66f5b5b8fe2e6b1748b73e4892dd91b971b6ee2ac6c315145efe4f1c9ce8d :=
    Hex.ECPP.compact_sound _ 0x48e453877af71b44c20f26d5a320c76d6ef7254a292b387326334a86168e2f0def3f857d1b0fa6328554ad15d29940e7a07676519578e6340db54d738c48d4bd09a93d814a6b92e6895d
      0x48a6425fb49f79770f33ca88954ab471a9d7eaf9ddb7d1a1d6dff1bb2ebf5d8195dc202270d5a5c98c71b6fb7229a4791f3a7ab0a98fda4918c4e23c6071a93b0e6faaa71905a4944d08 0x2afb6435129332be6d4302b3f61ff732ed6a81dcc346ad1c21102abab81f569daf5b7db4ad32dd53d3632c323b538e64b662b96ad978f72db197c5744e04f408da320271b15c11eb5b46 _ prime_d829c009edc850 (by decide +kernel)
  have prime_cd5799e6713038 : Nat.Prime 0xfeb05326f714c810d54f8a24ce0de2da71b9ec1e9be85a7e86b61db60b6fd8f1bb0d631bf99a3ebcd907df09447de4e96110cb80e143d415f8fa4678279e808d0df5e4b61197777fbcdff :=
    Hex.ECPP.compact_sound _ 0x0
      0x1cb9fe079f9337ee694a47114163c77fadd43bc1d6eab447daf56063b511ba75ba07714b8abf9d817492306023cae10698516fd3216218707ee3ee7e24754a9c31e2d9e31cf402e96d55a 0xf436cd79f2936e244d04fea8aeaa9a487b2809ce2fc16a5eed43906d769d0f652f041aaf03f12f103fb26ac164910c020026e4024677f342cf7ede47819c0909e8adeec7c9dc10d36b9f9 _ prime_8056b89ab8b190 (by decide +kernel)
  have prime_ce9e556d223fa2 : Nat.Prime 0x1ccc7b34023ce3a00ec5b59f69c468166a2f6955e54a2fc109ee9e57ac56b07673e20b549b1b0c06353ebc1004a5330cbe98d438373835303155864420c5e66284cd0a1504198bee710f58bb6d :=
    Hex.ECPP.compact_sound _ 0x2096c25bdf000000
      0xf239ba8d9c20817ecbe52f8f5db301be108e588f41d3c996eb0985ec220d39fe2d83b46e34cba65130344695690b7efdc4d3aee8ec285c30292053661b6ef7f93a632e4e5badca05b97b65a6c 0x49eacfe1c59bfa4d25f3e2d56117767f769f40742d1d3cc3128cd3df78e176da7ef0a5c0578158396655846426b93f8855733484a8daddeafa53fbb4b652fd3272947ce176c4398581c9919e2 _ prime_cd5799e6713038 (by decide +kernel)
  have prime_3897090e6a637c : Nat.Prime 0x14689ae34919f041bd01952f09c4bb7cd8589711fad8415618e88d1b30372fe66d1a50b34f5cfeb75ef217bc147ae440eef7ae63befb1f99871a998fef3327076963a334215868e016f032e63957f747 :=
    Hex.ECPP.compact_sound _ 0x134342141794158efd9773d64df17f161b14943e9461e3757f46091448fe852f4c624c85cf0bf27d22b4f056b1b15caa1fcba342e86bbc2a4b5058cbc27fe2db78d04cad4f6e51a8dfb29fb455d00589
      0x652e325c02ff63cccbdabcab1a03f1583c2b9aa9e5bd794f14996a5741af46e5a7a9b99e22dc0cce4206d5ae5ed482da69fb359fe6f54e5d3a5ec404f53259c37b07c9b49f787e303943630d2d69dfb 0x21c8943aaf6382aa313dfc7deeec0683d6cbbf4aec52b796d733e7f628974864aabe95fefebf9e5b30b934bf089e2f2c905af4f1ad12e04d4d17a9cf957165d18f525f8cccb089e6855cd06ae6415d6 _ prime_ce9e556d223fa2 (by decide +kernel)
  have prime_b06e8b00068799 : Nat.Prime 0xd276bd47e1db7da5ed20527514bccd77771195e96ad621c7e0de2f2861391df8451f6039226f02c30639272bc2dc382c9bd87d18b71827197f401c75847b4b77c1e6c71585e247b40be5f14620a181342d :=
    Hex.ECPP.compact_sound _ 0x27bf3fecf825b6ddd962567492651adfeaaa9f7d418a385c9c06c7a5b237fa7a96d96393298136e38eab9a926444611a0c1a1bad9372eee71f7432f46ed2429d7d38d7a394042523c14284b9370d45ab0f
      0x3f2f3886c6c2a0c4d865fb053597a81548e82d039d2b5e6957328699494f28e55c9d7a65fb37915ed3456e0f75339d9cc95091223adfb67e905d7c5b98897873068ed7895ff8fe1d6e6fc4befa12ca64be 0x9c598fd22f919fc43644550c37af253469113627fb4c4986c92529af61d18a31c1f01a017903b969ec540b38562607c7bc401c1d482275266e0a82060eb28ba60c442ae3e43e7e98d5470949c27733265b _ prime_3897090e6a637c (by decide +kernel)
  have prime_b6a519e198584f : Nat.Prime 0x6a54b2871111f4b280687476c003e758bbb30162579e0a8fc5dffd91b6626b312815b2adeb02a1e3e376294b52506666d9dd38ce4216746b67ffb5c8de632a9e059a4f3e69d730c6f5ea8ec2896026d36761cbb5b5fd :=
    Hex.ECPP.compact_sound _ 0x6a54b2871111f4b280687476c003e758bbb30162579e0a8fc5dffd91b6626b312815b2adeb02a1e3e376294b52506666d9dd38ce4216746b67ffb5c8de632a9e059a4f3e69d730c6f5ea8ec2896026d3653dfa55b5fd
      0x67895415be367adcc3a20b1597a3572cafc2bc8d77d11bc0ffb8b7cf2607e69b140b7ce811f6bf9befc4964c4e8271289b513f29e54a308e73e9fbb9a35cd873393e41cbd55865a170c6dc99d72e4544e9f14e95acdc 0x50d3ae7fd463e8e878c0285c6fb8f64c82cf327fa139735b3decb726a51ad321cb365c90b28876dcdf30fa01f97f2e33af2d804030f720e48068c0197d1f17565c89df7f67a51b11ed2b6a736957f64e948536c0abaa _ prime_b06e8b00068799 (by decide +kernel)
  have prime_ce39b9f638241c : Nat.Prime 0x24c9383cbc8f31f0360953c3bc40f0c77bebfa94295a76fcd770f35b4f88e4ed6a8e935bbab9bf7d580f393edd8f9c8d5c7bf83bc961fa245150f5e867dd0226911ea67a330ad6bb7abafa4bf8bed9cca638740dfb76864877825b8f9 :=
    Hex.ECPP.compact_sound _ 0x24c9383cbc8f31f0360953c3bc40f0c77bebfa94295a76fcd770f35b4f88e4ed6a8e935bbab9bf7d580f393edd8f9c8d5c7bf83bc961fa245150f5e867dd0226911ea67a330ad6bb7abafa4bf8bed9cca638740dfb7686486ae05b8f9
      0x10e7231f7a01c1c59970c4adcd58a417b317ca7b90bd3dd746b09d9a3d23e6ca5f44a534972a8da384dd5275be2dfef162e90a08f72ee33bcb30df4ca2685a30ae9e4ca3c06070d2a241efd2203ed689658bbd7dd9729a8450c2b8b79 0x22210f44a6dc4b4a86d957ba0faaf48ad047ffc1614cde792ec1d89726c7bb8f07fd31850231c11aeb0b41e5e68f436791048fbc508ecfaa5195d0890efc37b1272fb5c130b94a6fc2058a3863438fb9f27be8ce7b6846d5df53adbad _ prime_b6a519e198584f (by decide +kernel)
  have prime_3b15ac5e6fb7dc : Nat.Prime 0xa33ce98d84bb6d99efc963b493602c7535e727f177817001fc0537e530ef77dd88d8ade70c9841bc36c38e06f72d5a20fde960e8d680bfcb577340048421546f1dc31c66402a7863d9ae8517bad4ac86395f022117d8afc62117fecb85 :=
    Hex.ECPP.compact_sound _ 0xa33ce98d84bb6d99efc963b493602c7535e727f177817001fc0537e530ef77dd88d8ade70c9841bc36c38e06f72d5a20fde960e8d680bfcb577340048421546f1dc31c66402a7863d9ae8517bad484b34c231f02543e3d9a61dafecb85
      0x9735fb2ba4b7ec8f39342746ad15a82c75e2f91df71356ac577b8f15a63264d20a3b01b0e79273768f54d22ce4c0d8dcc4a8e0ce55a396252225280aa0c2d67fd6801c819e243128066fcb577cfc31a9956fe960e0c56971e078600fe 0x19b92926cee5428d8294b2b95416e698518924d2fd90bd0c3aac5efb6863920f4d61d4689edc3c145151d8002b307a1cfe1775598cb4fc01c750102050870ff127a831c61ed5d32bb985f7e0273576c681e4559c442bae78532ebe5ac3 _ prime_ce39b9f638241c (by decide +kernel)
  have prime_ea6a82a3a244e2 : Nat.Prime 0x2b35e18f0b7dd4e37cc3ac4c0297b80eb411711054a747f22f7a31df73c9d0a7c8efa2db12530cfd125358785725adddb1026171d093fa2a49d61d83b7675807436adafb00dea2e8e3bc01b1dbbdb8c5c83f1ec648fcafbea3279be313e2bad :=
    Hex.ECPP.compact_sound _ 0x2a5855e9ffdabe15949148da135791bfeb87cf1245263daf627ecb743932bf7e9d4a17433229482e7fd40b26c3da874264b547050e74c69b26ec186ea8655ccbc33e794b56bcd2c2e6632d890c2989f50f95e27059b14e8e045b7242a6409d3
      0x18180342d9721e6511c2440a2e031d673f67407bc9c18cf9c0a764a1e2aad77e91a8a46b62e0b084b3e210e8ba0815fce656232490541aeae769e85245a7f03971702b5d4fe382dfd1583be75a8846f7eab4a74c5907ab23e1260d13acbeef 0x1146a6e20bc7db4d1a492bd35a3a3df4219d702a7b6692d832626778859fea7838c80f5ec5af53d359f1d3cc16896a53d883b817c1f65fced0417e9053d2d71fa85b77d83a3ed2c55d0e58b44c9c7fb5912fb742f6734a093dceef31eeec509 _ prime_3b15ac5e6fb7dc (by decide +kernel)
  have prime_9e8890ef3956a7 : Nat.Prime 0xb5a3dec96e2e5286c4d608a504660494ceafd166c5d9af4eedd388e56e9aba3b4d88567524675cf950a89a44dd55437d6d66dc4898a0351bde2abbf7476660cd1f4fb7ca1fabd7b4e83cce657b98c66f027d220774bca07d8854764c1570bbc553 :=
    Hex.ECPP.compact_sound _ 0x96bbb159a4300213f544f7905f6a6aa09fa6a3b237e16e05498511c1df6f0ff0b604dc132345f70e3821eb8cf4fb9e6c657916d5561fdf85b8284847ffdc29b4745243f85171d788228855187cf91f4295ad81245524e2b37ffebca45981afb812
      0xa165cacf1416c3f3b5eb57b278fb5b9c79e510ab202237635b325d5f4c3d1951683576e7e6b99187116dba158a4dae7053ebb8d0b784104c16c3e396c264887a7b6c826abab7d580115788f53dc9f2b935f1f16c8b408e5665a37a942b9c561345 0x7a61ebd580e1cbf401180d918bc264196d7a01bcdc0762b23b35ef7a9116957601db8dca64147bc428997574c306c3713baa7d12089789ab0f6701bccccf03d27f2eee6be6e8833ff13ccc9adac986aba2247bd1df81099b72676a3570a5f3961d _ prime_ea6a82a3a244e2 (by decide +kernel)
  have prime_07459c62e788af : Nat.Prime 0x390d276b80ae91c02cb63d95d87805153f142fdbe1bbf1a4610d02510121c33b8810290d903c83e5d20efcb4a4212e23dc25a63b75f2eac8451f4ca27b102b3db624e3c92663890bcdb3e71cb2492fdc850226a8cb0b474f5a41282df435540e6f5b1c938f13b43 :=
    Hex.ECPP.compact_sound _ 0x8f50046f9af872cd1684a8037bc625d1f963a47505ad892a98d9f0e6302a2f7d7290fd0cbf7ff43e7df32558ef381e8a897808179bf95a1d8bc8606626479b025819afff13168820fee4b9f17c9903700992fa296002b374c73825d2312200829b571aaf6edba
      0x3087275e13cea6aa15cf943a15d813d7edadb7e5f2b3f25c0ec1f3e556f41546cce6e09245c63b7c119c65915be5f4cbf5123ea99c65fbc7177d137983f20f4467bd2760098d37aa4a0ce4d0820cad050227ab5f86522dff92972ef3f2372db90a1b901e866f30a 0x1dd824d0f128ac1e706a433f15898f1f9a0b2538d31b2226623181dc65673cd7e78977181822838e191884f04531c49a6556a73ce9fbde362bd200875c8e1b0cc36f2bae0c0e1d809b93599206ddb3f3136e12350c671967659f1fc5c7dbc0a1e1f8ac34687c34b _ prime_9e8890ef3956a7 (by decide +kernel)
  have prime_2834aad10961d9 : Nat.Prime 0x48dfcd5a515efc2c791cc8aa67814e7e2392c921dd5711a8f7f79df5787220610acca470533d4c7a8f5124cabda661efce3417562d7d236ed4e6a37977025b9de734bc8b31cc52b0618d89f86fb78b0e4b1063d88b82851a1edef8ce08077e98dd34c6810e9806001 :=
    Hex.ECPP.compact_sound _ 0x0
      0x14880985302013b2bb7fc1ad4e350902958fac1b8be14730d6e29fe659470b052106362d4ad454068bfd3014f0d452f88c61a1426303d37a61d12d7ff091616bc9d5d1013077770f44050af15c1547a4e49ef9e00d53232459861b730bdd0c902fac3502f8354357b 0x9a2af78f9d6d8db83c6a0af9efdbfa207c625aee23964a018978f8907706f13a57bae145c0f24463f01ecfa170ed03dc326e25ebde86695fccee8852b487b146c4799d4706382f739e35b786c55e55894aed011bf3d86340f0f0645f58874e78d2adbba1f030fbd5 _ prime_07459c62e788af (by decide +kernel)
  have prime_c0ae334c59b402 : Nat.Prime 0x1143e5e53ddc8381cd069ec24e35 :=
    Hex.ECPP.compact_sound _ 0x0
      0x104578a3245304450b6a8ab1cb0 0x5e90e886e8de5125f7b4c49e40a _ prime_5182cfd4af221a (by decide +kernel)
  have prime_3f98057d3ec365 : Nat.Prime 0x6071aee8bada96a3b37c3d51052f7d97eea9c3 :=
    Hex.ECPP.compact_sound _ 0x0
      0x5c64b65a59fe9f55f9a70db09a614c8b528e63 0x558b59f6255b136f5bd4577af83962793d310c _ prime_c0ae334c59b402 (by decide +kernel)
  have prime_ef682860c0599a : Nat.Prime 0x5f89dd45c22550b638be40c9e19a0b05ba3a0fa884d7f4252da3 :=
    Hex.ECPP.compact_sound _ 0x5f89dd45c22550b638be40c9e19a0b05ba3a0fa884d7eb2c4da3
      0x2dc818dc9cc7087cb41d9cdf107d56b607aa6dc57be4fc7307e 0x5248a5105d9a9b2dbd0236c6bba356e7ed8f11f5072df9dd033e _ prime_3f98057d3ec365 (by decide +kernel)
  have prime_14f9034cce1cf9 : Nat.Prime 0x4561b1990a171467a01862eef3f307241b8d5b0ea341514f4b6f4c0b9d47 :=
    Hex.ECPP.compact_sound _ 0x0
      0x1cd4ac5f751e6b5df8f7dff46ba2d587a75462cc524150dc7d5fad014f14 0x86aa36a030f94a8068d23215a29d0f96e3f38874f5896b4d163d22c128f _ prime_ef682860c0599a (by decide +kernel)
  have prime_99a23f76d6332c : Nat.Prime 0x39087e6d3d3b58d5eeaa0bd34ca8162b067704cab8c3d198886a380c118a0cf :=
    Hex.ECPP.compact_sound _ 0x0
      0x2d49d6330f900140445be5efe3a3d2b726669a7934bf880e02c1571ade3c668 0x28aa7eb828da8151b664510acbcb5f07faebb162d3f0b1b13f5a12f338ade8f _ prime_14f9034cce1cf9 (by decide +kernel)
  have prime_33eb4346e9675a : Nat.Prime 0x32f1a945bd80c1c2df75de1e1669e8051d7d149754e3ba0eb76505085f806a5cbbd :=
    Hex.ECPP.compact_sound _ 0x0
      0x179ac3ea2e407ffed113c087226766fb53c87faf43321b46d42dfb498b89f3a6b89 0x30399cc089dfd24a9625bb42ba78766f0b028abcad556f3c5a5130a9d58280d3cc3 _ prime_99a23f76d6332c (by decide +kernel)
  have prime_6221a27bbebb12 : Nat.Prime 0x27b80178ae1d73e8cbfbcc80387743ec9168df3607e5a28cb5c12097ae1d2926c2455e15de39ddf3 :=
    Hex.ECPP.compact_sound _ 0x0
      0x18d57f2af7f91efd9561883003b035b81e609df8d8b622329cef321d249e56d0e5853e229104f480 0x5757e1be475aab97d46f585930abeee03098dfa1f380db26d5dd5125e352186cb40150e3b849eb4 _ prime_33eb4346e9675a (by decide +kernel)
  have prime_b46848d3975f70 : Nat.Prime 0x4cf6b31a4e1a508c7d2c91812afbb014a4d5178af3dc47aa3a6c42683af6c180ba71ac047c26c5a23fd13f :=
    Hex.ECPP.compact_sound _ 0x0
      0x22d2c181a8bf7992e78dd6b69fb7466f622cd5f8df670eb3ab6d486c470f0a9d21117e8ae0e13546e2e6d9 0x4461ca4f5f846fda54e4a1303acf10b12ab96fb43241aa98cc7fcd83aaf5a01844d6d5b65ef801f8f6eda1 _ prime_6221a27bbebb12 (by decide +kernel)
  have prime_d1e2f08ad23b57 : Nat.Prime 0xaa7666af42fc4867293db645163372fdb913f724c21b56b3bfc4d1627c29a312f98ba650395b9616da32325b :=
    Hex.ECPP.compact_sound _ 0x0
      0x7d73dd30c694ecbbe7941c60cb1e5518448a183b7ff0fb0cd8d7d6785447a29b3ddd22a918fd01515fee1cbd 0x8bd1ecc396e689170a56c11dae641e4ed8955210b76bac0fce08993a644ef3b01d351a1a0a1e19ddb134e331 _ prime_b46848d3975f70 (by decide +kernel)
  have prime_e323663108a344 : Nat.Prime 0x20bac1a763c65ada142f70058ff32f02baa3970c6e17b21ca8a70a073cdf7f6c3b026162b8587d3f7413b5696f684d :=
    Hex.ECPP.compact_sound _ 0x18fea71b5d947bc08be41852375a0d9dd316c8885b0683dfee2b28f7f852857c27e5b56064526ea52aeeda5c6e62eb
      0x1951c89b506fceaafd9fb31e98ebeb1d820fb3043c801566efcfbf2bfea1818c7f432a3c04ed9831734148a3bfb7d2 0x149591cbecf0c8b8a13e6114de2e78493585a6ad5a2363851bacfe8f513c6e542aaa8720524c44a194d9200bfc2869 _ prime_d1e2f08ad23b57 (by decide +kernel)
  have prime_5fd1db32bef6ef : Nat.Prime 0x82eb069d8f196b6850bdc0163fccbc0aea8e5c31b85ec888e5340612277583f2aeda6d808f5f4365227375e512785b :=
    Hex.ECPP.compact_sound _ 0x82eb069d8f196b6850bdc0163fccbc0aea8e5c31b85ec888e5340612277583f287078044ac407fcab047b6a812785b
      0x49fd4025d69539bec758d26331e2e35556226557d100ea984c6e1c14026e10eddb196b6c5dedf59d51c97eca23d0ef 0x48a73a7dc47b21030b48d6e4bf8d6d155b40db230ce6aba782ff40fb7b6f8c655dd88dfb367cc2cbadb977237afd24 _ prime_e323663108a344 (by decide +kernel)
  have prime_ab53aefed75a94 : Nat.Prime 0xb4032918a4c2f3af6f04e81e97b9828f0283bec45d8253bbc51b3ebb86422c50f99983a49ca3c6a6682fad2e0351d4c5 :=
    Hex.ECPP.compact_sound _ 0xb4032918a4c2f3af6f04e81e97b9828f0283bec45d8253bbc51b3ebb86422c50f99983a49ca3c6a6682fad2e003d7122
      0x53f93dbaa9a16cd260041a44fa864a823456f4fa032816a909a29f190ce8f368de8c8d9e9d80f160230ba0e9df76faff 0xa7e8d21dbec043bd43e811bf3be922e8efb2ee9ef379cb11563fb6c7e05d86f8a3dd3f21ba5c86b1b5e68e07ea9ad8c _ prime_5fd1db32bef6ef (by decide +kernel)
  have prime_11f1532384b8b5 : Nat.Prime 0x50e01f6237fa4cc5278987009a5decd74bf6e05c9b44530a4b5cfe3c301b9947e546bdfa7c911d35668f391bae70a32cbe8845 :=
    Hex.ECPP.compact_sound _ 0x2da1747c22968a62d01c50bcc4e903d20658acac1f7702aa25a2ff5c3e22767dc3afdf1a170d026343e9beb05bf24ea6ef3497
      0x16585ca398003b79658ef0bfdfcef014f17f7788dd9b4ca6ee13c18d7f646b1ae520773002c5b81e166c5e020dfa5fba6bf769 0x23eb6afb22b0eb755668b488e6b945c4087176f50c6b5b300b0130bc3f2598f4e38ae1b54fc466f5eb1f2282e039c2cb97f0ee _ prime_ab53aefed75a94 (by decide +kernel)
  have prime_b770e520ed5dad : Nat.Prime 0x11b35ee9dbfd6a51e7662cff289fe84ac8ee97f4075825990deb281017b6d910f2445960839cc1a8c587da223a6b0d4f317d0451f7b64365 :=
    Hex.ECPP.compact_sound _ 0x1
      0xc62d08fb66af6fb31b1c2aeff57d8387f4b84dd2d7cd6090ff57bc57f40b61a5a96b2df36e4c10e5186580bef65e3c9555bb7e87e2c8fbb 0xf33e5d5fa4d60170f3a6f04988bb2aa4c70aa088b28f1314196f2f6350957ae1430c15d87f0c5edc30cbc06cbd204b0ef613a398dfb7d1 _ prime_11f1532384b8b5 (by decide +kernel)
  have prime_fa1c845be95071 : Nat.Prime 0x849533ad168f49d604889488a347a3fbecc2157ed0e4cffa47bf83606da188090095671f4c739a3bff9845639e16df39093319c9dbe58948ba085 :=
    Hex.ECPP.compact_sound _ 0x849533ad168f49d604889488a347a3fbecc2157ed0e4cffa47bf83606da188090095671f4c739a3bff9845639e16df39093319c9dbe58948ba084
      0x2d1f3ec3c614b914427930bdeb603fb85e32ad749be8dd79b4ad7ca3022005af74bc74c988ca3c06870485c2cb54eb09c802963a09d083be4465c 0x5438121f0bf8d4f1e7b913d82b8c153637edc825c7b869926cf9e21ef8f84ab258ae5e3ab97a2ee2a6972a461f36ac2345f72b30bbf9490bfc41a _ prime_b770e520ed5dad (by decide +kernel)
  have prime_9774a0d6195f91 : Nat.Prime 0x885eb6b6f84441a1f189bb46ca719fdb0ef560bc003c592b1dec2bd11ec49219e3a5de65bf78783517879eebc9626e771ecd2f9b8c561865514a5f19 :=
    Hex.ECPP.compact_sound _ 0xc2f4390d3f15f68857e8ad8e34e4b492a1944c2f0b8f7029be8f381aacbd179ca52607f4d2edb2addc9a520c011c28ab196a9084cfab96e3f15e209
      0x7de478b66167aead133c748267ef38680ea4c42ac7d7b346a6fd7da58593738b57c9c9a9c708d9feed7c875ab98720d683aff3b28e9ce78ad9c9139a 0x675c223ff908163802b8646de501f68fba7a8490311b643ff9a5347c27a2b89279752d02d065ff4b663f1d4ee54d891ccdcb99628c55d97a80660b82 _ prime_fa1c845be95071 (by decide +kernel)
  have prime_5429d4971b353c : Nat.Prime 0x3e61ab7ee4c36131ef786c1e1afd480af9f0b9171fef9b1e1c3917ef321e1674f22c6bf02a418a6727ec0c03f0d651da9796e0b4aed2ee45a84a28c90925 :=
    Hex.ECPP.compact_sound _ 0x3e61ab7ee4c36131ef786c1e1afd480af9f0b9171fef9b1e1c3917ef321e1674f22c6bf02a418a6727ec0c03f0d651da9796e0b4aed2ee45a62657690925
      0x3db17618bef36470746f6c3c21f612aaa6e9869b8e9dcaad2cd0dd829fd65b02631e7d08ff46f8b7bd828f0d7281923b749d4ead3edb31385f8555dbd33e 0x21e584f025db38572068153ce1883355cdf4f448b27ac7a217b1c812902ada97368f0e27456cb7428bbcfbcc032c125ff4d4c1959dccff5d422242bfb2ef _ prime_9774a0d6195f91 (by decide +kernel)
  have prime_ed693210bc53e4 : Nat.Prime 0x10a688cad026684ed89787f7af1b2fbd3203711f3c9dafcab2ef7b33efc408e59a396f2713819d41cb9164216a1c29c6d0fbd7edc6c6a85cfb645ebe06cb8d1ed :=
    Hex.ECPP.compact_sound _ 0x10a688cad026684ed89787f7af1b2fbd3203711f3c9dafcab2ef7b33efc408e59a396f2713819d41cb9164216a1c29c6d0fbd7edc6c6a85cfb645ebe06cb8d1ec
      0x10a5d537c9b2abf5e176957e76d4254e5e4aee8f3624b54b543f15350c002e72cb15c9ba502a75f2c139f965c8dbf6b5962079263966782e349907efc99fab9e1 0xe675b226436fa452b30208cb32e13fcf0a04b957f31b21054de1f1a4be5b5c2823f504762b2da497b2d13f9ff001009ddc5af061275330d25abd9f9596860ba5 _ prime_5429d4971b353c (by decide +kernel)
  have prime_f06758fec283c0 : Nat.Prime 0x1fe12af060464636647c45b03475d33fbb0ea4255a9b890e3dc6e99d2f221f5902edbaecdd6b34fe7d0928e515f05ff80570c0e13d52fb9852c0ceed055cd6b35d59deb :=
    Hex.ECPP.compact_sound _ 0x17dde99db4fb337146bb23fadb6a6d0205ef60ff65d22a8fc17fbc1976ed86c8e6a605c48fab1970ca26fca9c5f01b5d4238dd7da4e1bb7db0ac4302fb622dc51f972a2
      0x1435aad2c86c51a848a6f2d166b7a386de5650f93a7d0f1739ccf9b4eb733bdb6c899932872c167250bbe42e53a6dec2f97a147ec50beda10a9ecb8711d19b90ac484e8 0x11b1b42c055fc4e1de319fc3dc82f3a25ef504bd1c245a6a73b005781c22fff042eb55f6069db42ccd44e5ce776d0a01b7ceccddb466cd7a9de08ff572b64c170abd2ca _ prime_ed693210bc53e4 (by decide +kernel)
  have prime_07fc53615781e8 : Nat.Prime 0xec9f1726eb312f9cef2dc3c72d2e6b6d41efe6f37fadd3caa9b74e1aeccd63fcf52ec1615ecdb226738ff40cc1df56e3f81ce12955c03fcee879823084f5b54340001ab859a82c1a21 :=
    Hex.ECPP.compact_sound _ 0x0
      0x85f4d28e9e30958bb6b7accb79f1d051577439a1eed03cce1900fff3cbc409e02e20d21839803a491f4adeb4d52f0ed64bc5585073f90a61bd5d4cfd84bbc819de396057ced5a3ad92 0x5a5932324c7ab008e7e21b3c9b029aa5408952721973f7ee88429a5535d3ae251a619da5d8553900ea84683b4fc0c3ef59052ec2f10325968aa6f3a88dc1a50664142df07241f6eeb8 _ prime_f06758fec283c0 (by decide +kernel)
  have prime_e369228a2478ce : Nat.Prime 0x67859a2106e584d4a8a405a723c44effccd8f50a87dc0ca8aa40322bc799dbbeab44749a9a7c6127b64e2796d3d0deba2b2786b76dba391a5f24ff7a29d70283593563dd693d6b5bec85 :=
    Hex.ECPP.compact_sound _ 0x0
      0x648587f593f6e365565e14c7dbcd7cfd307445a76cadac673d80f167be2a002ac10ce0d0f0f4bbfa692d20187ce5e0d26d3cd9bed0eb4111fec8eb190af7951f41aa44f0a668d9350e24 0x2647fcaa048802150f6fd10f010857f64ae89dec338744063991ef623d9d46954b6c9da0b9942d09d1f679e21d7a8085d655c1f4053a84023dbe2f5e4a13dae3ec2378dbea68e40b17b8 _ prime_07fc53615781e8 (by decide +kernel)
  have prime_fd3ac0e5b255bd : Nat.Prime 0x3b300db72ea0d791580dc44cf6ccc1edd9bcbf3e0f8ef1e2045666e3f5a8355b667ced6945d21ea5a9fcfee2c880ccaa1e699f483176556fc0a726de71194d6bb3ad71128635e45bb5af8867e712d :=
    Hex.ECPP.compact_sound _ 0x1657ed33474f7e0f368edabc5df78223d773617092148d40825b740a6276195bddd5658a2683513cad3303374514bccaa67c6c6df56807ae31043d5e766d7a80e953c1f410110a5cfdba95387bba
      0x2ed49c53f4e4518e7f342f5602ee9810aa83fab0a568ce65055ccad940036e2fe882832c92916d9e29248556d329e72bafe668dcbe5bc19b6b6a8d561fd3487f55b73aeda2615aa731272d1537afa 0x2a60e6da5115774f18e3846b135a433411f47df111eb15f238d37fe7b6605277cb6218af10e1cf31057da4264216267dac93cb7ab90f931e005450425c75de40077cb38c2f05c0430c02d2f9ebd48 _ prime_e369228a2478ce (by decide +kernel)
  have prime_7403595d03d0b8 : Nat.Prime 0xc99baeb7f6d3de4713eee4a628a974922daaeb6b64fee7e9dec64e787cc4f5bf551988ae95d3b86b5687554587c581dbbef860a6ce87462d449480f9d6bff1978f3f2c26b6bad4dbc013137ee42941b :=
    Hex.ECPP.compact_sound _ 0xc99baeb7f6d3de4713eee4a628a974922daaeb6b64fee7e9dec64e787cc4f5bf551988ae95d3b86b5687554587c581dbbef860a6ce87462d449480f9d6bff1978f3f2c26b6bad4dbc013137eb2e3078
      0x8bc475877b1a3a176df69a36d5607d0730c4af5af26993c6d3cfee1e4e0440b7ba0fc58a44e68865bce216843496d93d1162b9b6982b4f17db2c70ee753f233bc35db67bb6a6d0784228cc5bb93c714 0x33fd39b6d8685c595c65e5aae09ed40a7aee18d183b93e73ad2529a0c82c3d03b114ca8fbe34898b36a8c3c0efe0c08a8f70409977f8b29993fde234d2415656d69ed2100294f648fb7e0b2c3c2672b _ prime_fd3ac0e5b255bd (by decide +kernel)
  have prime_efff7ea070d577 : Nat.Prime 0x294c9181b7fec713d9316ab87bccc975efccb42523292bcf23bd864ed1d10e7d580a18f4441421afdeed40377dbbb4a503a4dcbafe622ec9ccc2bb24b4023853eb5fbcdd301347ba7c35e86ef42b7bc10614d0d :=
    Hex.ECPP.compact_sound _ 0x23cd0af97c0ab02ea1345028debc9770ab975a4d9b5288e7cb1ae28327863372d034e82a1b8fd8c63e0c605c2741e6ba1a22e508cd6d7a7b4ee22e8afa0dd7dc7d7b492c46dc439127f4bee23c52760b7a63d9b
      0xd85c09f23de754a2b712c93160dc8d43ad4b4059c688875c8407ef74092e7bf9957a37b0d49bae7c45008d60d9e5affd1aa2ae5adca2ca261fbefb64b3998c45d85b17b4f357b577b89f0d95dc685d8c504c39 0x24617813e5f51e85b488fe817b59b4b0cfa277c84d11ba5e53b7acdde08b33c30e25e80fc8e7aea390924e6d8729e70e6e45770b263dcf35aea46e361df39284c8c59aa80da3299a72e85f099617641b21e809f _ prime_7403595d03d0b8 (by decide +kernel)
  have prime_2b85952b7be533 : Nat.Prime 0x535483e99e09dc9beef0c326ab9f448fec30e78d9cd15eea8bcbb502823f12fdedc723b8c06b24b6954c719ab9303ac49c6987cf0c44b1012d1e0aed2ffae97eb120f99d926dbc24c795ca24c6d65fbb588cb73b464d :=
    Hex.ECPP.compact_sound _ 0x4590b81b044aa05182ca2ae556ecebf676dca1c9bbfc343cb88a3f137b6dabb7d7bb678346c239fa59c98aee22d2871d7faa2e63f4b2ea75582d9fb698e63b1e9a5841f7508a422d4482eb1df7c34f921764222b9b
      0x510e4801ddbe7602916cc0d5e41319daadcb545975e5e86f827c09436ae192dff504a22e9b612cffa400d8aebdf658ad9de52383b5e45837f7a6b79d75694505ee27d71bade3448ff73db8bfd036350c6ab355d22fad 0x387cd9a6a652f3049f03d9f172feef61aa96c21932a33210c5958beb6d14896bb456de702ed841f10ce93686a909304f1be6d8f3535436fa4ed6650332f399b1e3b400fa6914e218a521901b8c96a7b2cf622528f574 _ prime_efff7ea070d577 (by decide +kernel)
  have prime_44484b676402e2 : Nat.Prime 0x83f6d6f623ce7b72d3ce93d14db1125409519117528430985d628acd5c55dd1be3b9daaeb54e2ab8431035aad64152cb677c64dd4cc91d941f73e84eaf8542de467b0aff0a15b58f034c52d37234a33471dd46c077c51459dd :=
    Hex.ECPP.compact_sound _ 0x75453f5e5f10671da2c68915e435f3deec5b8fb3804e168afd6f1af538f98b463d4fa42d6179f1b4e9941a58746be3d2dbb56af84d60fd3f1fc93c4812f2b749eba5171e5d6233314920d4ec1c736593d86a29855ceba24c41
      0x363f3002afa756620ff40bd336acf76dfdaed9b7ff0e2a0e30b6c8bfa367944a9c10d7840ccecddb88942cfb87538e0db386fd0503ed09a4e1094e592ec916ba553586a301ed61992a173c08b29459af61b2f0b5e70fcbbdcf 0x28fb286cc86cad2d45b6bbcb23cdbc68744d2d452d5e2c2313d9f85bf634fa074dc529850116d1f149b0041859284b471feabb7c423c5313d7ef675c7e8a81164ba1304fecee4853a4a82d66cff184563aa4eeb55b651fac2e _ prime_2b85952b7be533 (by decide +kernel)
  have prime_8e3b28c9c74f58 : Nat.Prime 0x330875212fd8d9bd67e8e329f10b7a167f9a8b1c04e91ecaec1d1bad6ab53481c910df91901d3a8541ef44c11093923617879521e11ebcc506bf71b350e3bdf26dffccbe60e3c4d51907fb46d87901e612a2cbfc31b862b34069 :=
    Hex.ECPP.compact_sound _ 0x2a220e53972ff9b57b7ac3a657d756c73267b8416fbc8b1eda34e909a4f337505900fc11997388fcf4b2e34ffa19bf31a1abe5ca8f88ed8b89e3be4e7c86f9ffa6e768f0ba852b1c7b011258a6f8d6ade63c528215b9d5b390fd
      0x1e04b720e8c00c845d685ef54396d61c7f8bed75640703d4f1fc2bbb8d128030df72c04340fd4129d39990e740751f6b9020822939d31897dfce17a3a7855c59c9e037b883c809a4a6a2645ec1f2cd26408305f9e495f668ad88 0x19db13008151c8cf14741974907e63cd230dc6aa4a27bd003f3f45461c123d93b5df368a15e6da7ee57f08799621d6da0ebc20a635120ab93c54dd4c9e872f2134e18ea6bf336c7a0991d92ec52e11528453dac380955c404c0d _ prime_44484b676402e2 (by decide +kernel)
  have prime_e0dddbea7e648f : Nat.Prime 0x1d4ddb420e798507c2aaba711569971aeb45bde116d1dcae8594b6e494460d268674b06095c0c89a84dc647adc8580d9cc517aa7ed9fe3c3e54b628170e35ce5687fb9dd77713a18e3a2c2dd9167710edf011edb8ed37c423139fd5 :=
    Hex.ECPP.compact_sound _ 0x0
      0x192e636642067d0827a271778b5d5258ab9eaebf09a7af3f2feb3cdfe520143dbc6aa0969bd57dacb55c18ec50372a9819fdbbef3a1a0cff01a137e45b98297e96285ce52d7f1259f3401c8877c8b4415e35ca4e5482fa0dbb3133d 0x19630b35feacbfb126cc402cbca69866039ed94ddfd4c833ee420b5312c7ee4281d091dc94339c955c9a4dab77b73774392212d10e5b9145a4515fef146fe94cb283d7279079adf44b6070beb853cf78f230e87f05df562d79ff2da _ prime_8e3b28c9c74f58 (by decide +kernel)
  have prime_3acee070d0ac81 : Nat.Prime 0x2e3d99d6f54d05cfef8f94b9c747a59663b044f3b37923d1d1840ae392bde479dab5f6ed8d27c3ef2e7e70cbcc7388437248ab75b56363458a13bee9056773783b9d33086675a54238a55ae9763b7d0e19a0347ee6b76a11d0cb49eb80ad :=
    Hex.ECPP.compact_sound _ 0xa2e591cda97f0d6cb6e3aef8ca8954f4d0653561f453b2a5361203b75ba556ff8e0f2c61ab03d0c78dc859129425fda99da74f550f69dcc0a43020f082accc32fa7d37e631638284257177449287d637613b34aeebde7654e396b6fd686
      0x2d6450a2714138e6349870ff687c95184885e96e32e2c34f1931cda6b9c6cba6e744f514d6075c0a7b205b97a487318965019e124859bbc7f8882fc2667141cfe422b157b89c3120172293ae49448cc63bb314f789c4aaec91cdad7d8e1 0x2965cc4eb0311a8651a5f48f5bb8b9dc2a3a93e17af919e6028001ba6e4124b2a49a5aaceedeaa1ea81ff7938e6385d8e1b78abf8778504d6f8f4fea890c486305ed75e2589f54b4ce62e7764bb24aa43498305dd4590237fa3801fd5ec6 _ prime_e0dddbea7e648f (by decide +kernel)
  have prime_a9461f55ed2a2a : Nat.Prime 0x2cac78261f6cd85d7c7325fe51a993fcff990dd3c5e8b151f29613a056bc97134a8212b828d766066576ee91acb0b64cee785b0ac59d3387c9869ac3345ac842b56f261baa8f97d3ff5f2f3168232b4e01d527b58ad2511d374619775eb4433c51a751 :=
    Hex.ECPP.compact_sound _ 0x56364d0fe84dbc269d672c051b00f280cbbfa45977d24e9bf8ade781c22ef81d540be43d9e25dba894e97f3bac81a26fc093cb95869a424bc31dfecfdebe839124e695f7cc4c58c1f72946901b03b84ad3ff2f79f7cfdd380da8e7b25ad8b0cc8593
      0x42fe50da14e7135eadf8f955bef5bbc83bfdfb5648ef12e77fe62dcd2bdbbfe4752400592029c3b86e81a2703143f710da0e4d898879bf1a035f2c77202d69ef31ed653f84001122178b0f1d3ca760689edb6316a13c465bde79710cc14d147355a1b 0x230d29b9a4bf6bbb7c7062b639e0f97dcd306e2b171140f73e8de0f20def125dd2b34eaa826f0cbe5fe61725e21d4296032e67d0d084df0537d1ee875da23274dc9ef2c997a4a2e791e74c45803b5ff6ec7a9a8f772d2bca997610111541a6e8ffa3ee _ prime_3acee070d0ac81 (by decide +kernel)
  have prime_9eeed8a2fc7924 : Nat.Prime 0x3af5bf0646851bd75d3e4a3fcd0420b5782937a1d39b4f07efdc16d81a269d8569e0f54c92115723ee1d0e2c1aedbfb46f1eff3da621eb124e18c65b90a4de8c6e7df78beb8cd76af20380850393ccfb0e57e2597f8f4962955d03b25789a378b1e8a77e62021 :=
    Hex.ECPP.compact_sound _ 0x2d2fcc0a55b5a463801cccf93095495edef78f6a2391cdf3d36c78b0bdde17076bdf1421ec5d3e9ada97339428f6862e4652887ca8343c9f3089abef10ea8c118c4592fcb1d5d4d422799795b814179f130e738a4e7bd79652dea3eb57a8c7dce9dfd5602bd70
      0x1bc514b21b34d32da12031551a8f1294ea299a30857e696e1aa35237b73911fcf0c2d852fdcf6d2ce6431204a370bb8e0e3c63c26abb702a255818a49dcf4ce1b396c3770cb54cc17da51eeaa191f08afe99eeb0b82102b6b34cf81e19464e146f4bcee0f876f 0x26786b9db7b966737872a1c8edd224dd5cea8f2935b9c27cee620773928c396abcc033e2e53bfcb685fb339c4118068d17726ce75fa0ef76c7f222378325ee1a2ca7bd25cf878366f47da635a0e99ddfdca63085e9c514f0d6836ef8ea9e88008a67733fa6713 _ prime_a9461f55ed2a2a (by decide +kernel)
  have prime_a91254bb4248f5 : Nat.Prime 0x637eb25a97009efb6d591d4ba9f6f7323ac58de11516155d64c3668cac2129d122ab9df1367d430ca1d107ea6d7133807b844eb750e7248d2634a0a41d100163ea306e6c02ce32dfa255a45a6b9a1c338f070b72761d5ef359b1ac0998b8cce2d569bbf599d4da5d :=
    Hex.ECPP.compact_sound _ 0x1ba79c5a8998638f8e90b1b824ff71ca21feaaf8af7fd1e43b7ca5498d1db08b13aed2dd5793e90926921a4952d476875f9be2f6903b1215ff9bebf8d9d94a3bc7dc986b8b01f844fc85d29d3cf2c90504af60aacb0d1346e4375e64fd820b77f1f98f34504f1673
      0x39e0c7b8b1e356a83679da2863315248c816ebb98f2334da3cea002080e25f9c3893147fe9c30f01b45720bae151562b4185f48ea899477686be012022c310ce82e04e8462dbbc34f0a826adace246eafde60c389dac0c00404894e96f36a1a4dec1d4e118357670 0x24c32f9d7a910af3775753d55d3fdd9fa3aab694191adc845c6b297ce6b0acf00d5ae027923651440b023ed8bc2402b4a0a4195a4a74af28800e1dbda77e2e6fc719b1e8691d47cb01349708ce192a81c650a793986d5409d0908129490c6e7739272db99d4eaf14 _ prime_9eeed8a2fc7924 (by decide +kernel)
  have prime_bb2a4c486162bd : Nat.Prime 0xcb43d65f127e44cba8650ed9943b8b039e1198dad6141da5ccdb328163a7c06e41d49babca51e7face960b2bed9644377c574cd090491c9550d47c5f9a0797168c322559a2e1c638550cc763300f0ea084da5bc2ffa2d06af8b6eec749c885c84f3b5ae6a5a7a9fbb7 :=
    Hex.ECPP.compact_sound _ 0x0
      0x4ab3fb56f45d85433f4448f9c7122e90f7c2f63e5d7cf066030ad69319eb92ccf92e4299a76181e2d3f54a75748c0e920418818daed39cd1706b22d9d02ac83cd827c46f30a59153eeb9dc0a3996085d7941f02d81dcb44fbac77db2ab6d02dbffecf165c9ea21da86 0x888181a63bc6f0d291bdeb90b1d94d139ec766447ba611b3f9c536829b67c19c9929a3ea9abdb724a5c82f5c46c0232bc84372f7953b550c73a2b7f28acb5ba66de950e3f33b92a4bfccd0ac468526e7342264dbca0f9dd237294d0c9db6decd9dabbb7915cdc6a32b _ prime_a91254bb4248f5 (by decide +kernel)
  have prime_9ba149f5cabe0f : Nat.Prime 0x240ee4f298d20c97d59091ed9fc2030199f56828f2068990fd64f6aced76891bb0ce9ac2ca89cfd9908d2ff411b6c5b96a9c3aec11a4a12cd407a0d2dbffae933de3964d9ff8ce2c48882a63d16857f3fc2a9325a4264160b4895f7fcd07d4bbbe3b6b57b7cb9c5bc3bd3c41f :=
    Hex.ECPP.compact_sound _ 0x9a13e18b02647907b9db63dc1760a0038e39ca1ccbb2949d7433ff5077c5e825a011e148a945bbed45cf4e2493f2333df357920fd29496b199f79e8aa5f4f64c9e4d310139e8ee6135559aff4c0344173559c5dbf88e5693d83762e474e40d5b9a72b82d9545d763079e2767
      0x2335976831dbfb58e510ee9fe907980eca182ca1f09feb7dd872aa888dd6be00c176716d61f99b514aa5cdcaf8e443e0ddeeec1492d6ee4ec39b8fe6c34cd0af71572476c7817efde4bf79b0a1c9e64e43631c13213a3efdda49f430ca5db545167c7acf86c18df63a22a3e33 0x1753bb6dee07d82eaf6228f0c3b4ff0e6b099470846e7dc18ceafb950332ab28ae90e4c3b181c743c260be9913f43629ccec505d301c227f9a97b7878243503304cebd064583689521a7ea136e82814b5288fe45943aacb81f352b1d01c34430b923f4fba606916a733720a9e _ prime_bb2a4c486162bd (by decide +kernel)
  have prime_9a19ecfb3cebd2 : Nat.Prime 0x2b533d2bb6eb810f1c8344066b5cd6a4db050809fd96b21b2fef7eec1b630b58de8c7c175317aef97c24ea66ef866cd7982e24260b9fa3c2429c45631fe324a4b2d4c019a008b83b2d2bd76fe249cb599298ed58dfab03eaad01975fc8cf65730369e747a3cda844343b2bfa2dc9a527 :=
    Hex.ECPP.compact_sound _ 0x1a57f8285603c12c8b6d204a4a98fef23e1071d633b1cb11744189a26a5ee8b3d8f042b96e06735473a8fb963f970cebbb357cf898a9afc49ba76d7dc61d669edf0d726af7dcfb0296bd6942dff6f7f9a91f978772690d7b9e5d63f2da29daf41138f1bd1867cce7bd2cef9c5dc92f24
      0x2af7bae7ac4431750533cf6da5db0e46d3e24701b1e97a307e15ef86c86a811b24ed220f7d8101d095fa26c14e23aef7154711ff403891f4f9ab714b95a500924788b95ad799e6144304dc1d9f695ebc1bedd9951db506c580275d706393fe6a1d0594ddadc8bc10259f80e4d6d65df3 0x12c17ee1bd5a077fce6cc30a66ca66b8b4e31776722bbf3ddf97f671ee56a46b192a8f430b17c7b16769beafafe5ed9b9a6f8307cf2fad6006a32397eb6d415f1d3e2f46e15430acaefc796762e99675c3e5bf832d91fbed4a6cb4e33cc3377a5a035e6c144666aa64348e67302a8340 _ prime_9ba149f5cabe0f (by decide +kernel)
  have prime_fef019f217dcd1 : Nat.Prime 0x8cce86ce127d63711caa9d14dcedb997c7d05a207829c2d85bca5c7f5901e4e0d348934bce0cf8aad377f9ce8a74e1bcae95f57ba5c6d4372e1262e3c6011b1ab850a1648d99b748115fd6ad3f1304d2414e1132e150b2e8a1132ad30614ba4e800e6989b575a541d48eeaf0453d336b5 :=
    Hex.ECPP.compact_sound _ 0x72333646799215a8441d9de5d21a74a52e7cd59bb0e807349af3f7d1a5c0f61920e0ed13bc871aa6d9d6c2cb21c73e36fdae09da1a214e18267d6bb31331d0cda0f63f38cdbf95975c0951b42a5b29b8fa42715ea7979ffd5133dfd7529b64d34daca073871b135bc498865b2bfa39083
      0x81dcc023fc767b4fa3bbadbca52277352ff0dd8780dd5b69885ead0b8b5e15b6afb527803e262e5d887bc0e2a5653d8094a77f4b1bba30b338587496a20d764a47e3b78081fd4164906cdcff08e7e9d7aae9ef5cbff152a0e85c28352162ceb47ddf450100635721374f1f83f3709e78c 0x1f0f34dd0808d1e3939ab2629fbb2567cf4b851f1572de55795b118d5135ca6e077c9027e0df45644978614aca43f88f685881d0b6b338451742ead316b3e6cb1fd8f019bee40fdd3ea346dea3a9c8ed11825a2aaa9863b14e0173b08cf4698757a6f0dcf0b3aa4466d449d1dc77418cd _ prime_9a19ecfb3cebd2 (by decide +kernel)
  have prime_384d2e0b08f236 : Nat.Prime 0x34670e7f1025634c93077a7709255e5aeda73d32236347f30ac76350ee66248bb81e937e112d4fa15c54a77734d2f6187b1be7d293f8cb37700a1b6931359ed5b7a69ad5e460cdafabc3648d36cdb9e3795ae62952f82550729ba1f0a7d2aea2e3d3e30c6b402ac6491b8ce3a0314405f183db9 :=
    Hex.ECPP.compact_sound _ 0x27ede13742bc733ec1a04b90125bc99206d41d2c3b7e02254d30e94b56c06ca923a701f74293ac72798113886f40cb5060f27f483bd384b55ab03321962abccd002557260163387c1ea6d76b4d74e8984e2df23a6cde271e13eec8a21bdba50e69776cce5ac50a47f9376640c8e162de8ed236c
      0x5cced3305bfc9817069a16f02fac715f98cc560d1439399acc8ce56c39a38776d7be7a1a2167eb7fa05b9acf808ad4a3100f7962a9384476fa4d5fc6b473074cd002a0d9a2bd1cecc259ba3967ff69c701e4c00fc2eb61757ceb75ac25d77170ff1a72feaf655d7f9226ae65e425c68203e6f1 0x24b27be8a5a703996a8970f68fe17b2204b3841e5d5b9d1d28698c4403d32e82ca071677c32e6a28d31aff537d4a5de0734124be9e216cf9da76717512f8136586f43a71e8608548a61d40104ec68e6c10cfd9c00afe1a3571e11e7d8e4da387f6021ed70d435778d2050ca120d156a50013050 _ prime_fef019f217dcd1 (by decide +kernel)
  have prime_b61e26486946f8 : Nat.Prime 0x7aef221cc9491baed9b670604e85010e13573e1015ff55996184eb421512365a13692a0109548f4270e1dca4d2c4677cc0bafee721d7322b97c3c019a4d6128131d32ed5c598feeaf6100f03e2d8aa20ed1b01aebe08c594dcb6e9766b1f0df991d523484d5877c44c9b29bd7c5cf3a2ac2a8558ad3917 :=
    Hex.ECPP.compact_sound _ 0x55e35c46a03dfe759a540efb15e64f032179ef2f7e8c6329ac6b8a1b0855ad38be787976c7d3078c5ff051484e90f0d7900cad6dd07eee8785437f9cf81d24d2c7fc0b01b5acf58e245ac77cf6b967d5e104618f88cd533e4b6ac4f66d489a60a11be8db9738f6de1c8fef69f86cd43d20be38cda7be64
      0x6e23b384244d1881a326e8345ea7a8f9061d08bdabc25338d8d2aa5217f4beb2a269f351804a75c0f02f6b409a5facdb7ee183656256d4065345e858b7627c08a64f11bd04fa203b5c17b2dc4a69e6a19634987afa37f8fde8375fcef8f02fda94290453ad785d4bc1eb9f9a01a02b7aafd6026a61f835 0x58eee44b259509ced737c8817cfe64ef51b46de9b5fc72b6af06a0a9a2b9cc7ac58dcb5c210a6a85b4215f69fb6938b1b43567be663452ccf7c0e3fc1ee1d5cb069067262f5bf9cb408f33944bc2c9817525b0fe1b1bede9d32d4fd1ca8913c3fe43f37a6b22efbc834cb0aadcb0f08f7a9bd8182ce584 _ prime_384d2e0b08f236 (by decide +kernel)
  have prime_0bcaca1de2a3b9 : Nat.Prime 0x1003fb353b2a2995de23ba4c4eb5c3029001531506843d240c0815ac49650fe743830f79a9c6f31a02c61f32b1928d930493d88bad0fc9216f7cda8e2f40e9e5b48c4ae23afba81bcb82f76fdf0489d8795977dc8fc6def9ae284afc687e7914d7862ded41a7bd2f9a1c1beb7ed0c526f447201ce3f8a55f3fa07f :=
    Hex.ECPP.compact_sound _ 0x99b5f65d0e61affe319629c14b096a8fa529267778196773679fb15787f731109324d1e6319bb11469a696355448f2491484238eb3582701e08b1c65d454c1d8279ac9c194a5e33a21d999e0f2312dbb457a60da44fc681aea873267d0036f2e89de3ab80252404dda3cdb847af9754526ee2e58fc549b8c650be
      0xb6cdeafa45d6541c5a5aa9840f189503507b47bf1cb3a2bc8b450588f8c48ff53b0ec862205a61c76e5359a4eb42b30bc6f5784d7764ba15215183d8b061de11c670008c46c941c6dd0d6caf64ba81a32ab9110168b5c703ab44329b181f85c89ea2a34413dd00b112b006384dec30f05e34bda40da7b11f85642 0xd38a1c8af04d527d64db2f9e6642531fb31521e657eb16e6f095a4c3cd1770e671fa2cafc21f05123fc72ea0ebe77d1320e6ebe1fe1ac43d1a8db5a8f532010c2d9a2ad3b39aa572a855b84fc9819c60c9c0758d63818c624ae4ab57724836017d0b6f132b7ec828479b4bac18c26c4702b4451d5d17ce2aafc3e _ prime_b61e26486946f8 (by decide +kernel)
  have prime_7cbc6f2a379e95 : Nat.Prime 0x49824601528e84dede95fc143d444210c2f6145580e8f4a073391b79c4dedbfe76de8c076a4025cc62bb5931ad07a7cdca0296e91753742876b60f229ae1f25bb166a3ebec89fe6230e49c8269d0cb560d92b9152c309a7594b4af578035684689d7840ca7a424224de2149fe77160d94679bc65e7ab2ca14cdaa16f :=
    Hex.ECPP.compact_sound _ 0x49824601528e84dede95fc143d444210c2f6145580e8f4a073391b79c4dedbfe76de8c076a4025cc62bb5931ad07a7cdca0296e91753742876b60f229ae1f25bb166a3ebec89fe6230e49c8269d0cb560d92b9152c309a7594b4af578035684689d7840ca7a424224de2149fe77160d94679bc65e7ab2a7d7b7aa16f
      0x2d0ea7ba83e9507bb4e2ef00914bb280b17f782606d38a3776a109ae7a5546b231d3053b2a8012ebdd384858c3287b191dfb99fb970e4805ff8bd63c789668f7be586164bfd502a2d4058885af9003a2325c57357c3cee101f15e58ee3f2d6a6cdae2ccdda7b4ff8748a6398008bb9e7078c173578577960cca539a3 0x14f86e123a1b4e1edb0d5fcad07607dcbf163a111af8b3a27d6037b2fcff0600bad2bf94de55d9c4bfb32a3cf9c073d47f3de51c924795c22c43814f060d7aefb505df525b933cb7541161080c6aaf9f5ff06008171ec9c37fddaf854363ab9a228c479248a95b60c9f0f88a4b53bd8eb9c912b3fe2e84259999a615 _ prime_0bcaca1de2a3b9 (by decide +kernel)
  have prime_e8e5bc61700ca1 : Nat.Prime 0x1da9c7356821970b2213702d8c873fab3746303763c6719bad75b3e544f3f21fafb87068b5c7cf5ff38cc8d9dde1d45c665b801c3565814afa0c28975c5426e17c57f57d233d9eb67ff97e33aab0c0e301a9662c65b30fd536a82501c841da4a5b7a54b0c0dbaa8f46e8e47316b069f2479a283d58de670f2cdbbeeac3f2ec1d :=
    Hex.ECPP.compact_sound _ 0x63b49d376a3e1d3bbc7eff47767a73071474b48cd6ac4e147ca974df1c602f521bd546cae0336e5213e0b54d47a2fc6a4f301ac489a73e91487c3d7d9b9c131c61fbaf046273fe051502338789bcee65bee116733c00fc5ce1997e0321081d0b33c29fe4a7bde341683c70f5d3182bc40f77f92eff53fdcfa9c35540fe00f4d
      0x11a6eafd1482ff54379e3a06a799c01d5ac604c526086279a41914037cd84ee7a4772410d2d9d9853f2cbc7b42cb7ef0df4b69be63613b1a216784fbe1fe6daefc3cd04e15655696e1027e3a761b5361b04975ed0da43336c30e2c74f114c4ab0fd77aa88cdfd830e3b257ca267360535e910baafe450aa19fd73bc72ca597f4 0x81c870a62bfa4b21441be931a8cd64aceeec2d160ccf9a0e58f0945d9745c5118c6468ddde02ad03c8cc9e571cf76fb2f56cd3093e05c2c60563bd980fb168cbfa0849577707a820c908cc498aac37dc13ebff3750cbe72e590f8c62d37e48eed4ef573c6acac054b286e217de1763ef32c089a45848c55a73fec353eb795e7 _ prime_7cbc6f2a379e95 (by decide +kernel)
  have prime_198fdfd75fba40 : Nat.Prime 0xdaac91471898e3583f9efcb5de9d6aaab372b14775bfb8742cdaabce61c70fad3bbd36b231e35d9a0d59eb43cd4097486ad228aa26684ec8045f92f988567a8a6022666a12f6cd37bd9fe81a2086efb3946cbd624ce38daadadb3adf9d4dc96139388f8ccdb618db3c6f152cc2d050f467b2833f2f443d9c111de19257bd4d888be539 :=
    Hex.ECPP.compact_sound _ 0xc696590ca316a279a6c3c023f9e274ad72908ff0893fa224426d113d93d191541f9eb6b12e51f788f2d0e3d4f21767d33ddf2c532b6068551f493bcf442860a5fa25cfab41fbbca0c08a2043dcf2ab2e41c9dd31ea8a0e7762a4d3ab819decac3f3bdd08d4f9e0fc2d28dc708d776b941ccce9732f8cac41e01cad2b6bd1dc8642de11
      0x5f7f5771864eacbcc4784ff1781d7a57e4b33592b79298d7d97be226913345d23d66b0188ccf75836321042cadac6da1151187cebd9bff219aaf7ef192cf817e8f27da9f699dc235065583d616d6574db41dfe96e47428cb3d9aff06c5a39ffb4663c4a854871b237eaf18197ccfd2a08d476f8695c25781451256d62b5fafd62ebb48 0x10702294a2cb2d4bf79dc7d2bc72413911297ffc211d346c4ed692ed581dd3ff6393e196200e64dc7fad50129d22caae61b72bf6694057f064df19fca0c8eb65b7d0c84c61726b85c606b04a31f7c4df1f1d847fdf59fa5bf8764b777c412518d79cc6b763bb353aec4fe752cc02e81eeec845f543effedf5813e6219bed76feb1ae15 _ prime_e8e5bc61700ca1 (by decide +kernel)
  have prime_5a07c80d6d0464 : Nat.Prime 0x36ab2451c62638d60fe7bf2d77a75aaaacdcac51dd6fee1d0b36aaf39871c3eb4eef4dac8c78d76683567ad0f35025d21ab48a2a899a13b20117e4be62159ea2980a2a4ff8b5603dca202438b018e8ebcb0e395a04679740add16b776bb263d511cd57ce737b0553f0c0691a4187b4bd3a970450d6483e1f1c22eb3aeeeb79cac672e91 :=
    Hex.ECPP.compact_sound _ 0x1fa871b04ed7693ea9a311a3862e8790e5adca94b7ba6626c1cc55e3dc6d4a8ce989f1654f93a22ae89eaceffea543794a4ecb7683eb0003f94f1545076b33e5cc2a77b611e9f2e411365ba10bf2d49259a51321178f89bb71f36bb9a0650cff6142ef4ed516c14dcc99cd65ff2d67c7f62ae96d11eaf223fbf2d1face0f7927fd79fe2
      0x2b531457daa668c2ee455b64417a0629ec58c805353262c49fa6f85e1ec6885be952cde840a4f9be1aec1426352761a0157eea75be902e920bf9931509cce3b53847f8515c2c957e0364c8f84ddca076beec44334d1c41c86d8f1a71240ffa168e06966f2656a6ae9eb14961f2c59246e755204d62181f8d32f47804d1d6e43d510bcee 0x2c266dd4a7a374cd6ed91922492b922b446ef1be2b1f203e7253d37eb62a8242f70b96e712036be7887abed800dbd65a6f703ff651f6d726aaeaed4da7aa42f96ae16da31dc7d847f7e5a4c09b8f41c4e6a35fc996335d95c965f51a048ac9a99398ed326dbe4b83091ccee0c0d9e7f7de7e2aa2c1d52c7e4bb65269641afe908af3aa9 _ prime_198fdfd75fba40 (by decide +kernel)
  have prime_a1b1d89112c4ca : Nat.Prime 0xbccde63b4a145d021fda1fc13c9fbd842a09dd910724c32c40a64599a106a606ef736f0b75a0f8383c7476888ece25d04a712b4e9968a54a62bd32532ee8475c87f64a6afb5822bdbf1773e10ebbdf424462787fee1b263a0b00f1cad1ce239d85292e71f89315b49bb6c3cbc658c88ee56570e6a5711441230deecc5512b549db87a96cf3ef7b0d :=
    Hex.ECPP.compact_sound _ 0x102d9bcdcee941b55941ea4628a9fe2373ce3343863eb45fa007166674e1fa661ac1dcfd6c53cbd41e295223b71ed8b4765017c0d97dc1eca758da7f548f2694f7892b6668d9c2e02040a4cd7c50140ea9ad07219b028954acfb0eb1f10c57a26815b104d9d9883a42e34437e661e1962b3c2e9f24e1007833147c2ab807181ca490e7b7b4029450
      0x820fbeaa3bcc1efb8009059b2a3d9bc048b761062a036b90dd607f640a5ff8028589c5601843c52ad09ade44ed172b1c89f2a42b112f56854817361a75adae0b90d792d00a6ea22cf724a3189dc4abe289033d61a94ecbb617932bfcb0c4bee19560c88326a295ae35776bf8e1d937a7668d0447f79ed76b58b8d4b5ea5860fa170a5ec34ff4dd97 0x180dfa48a8199770265a5a7a860b988ee1760ba74493c3f8fc27708cf15c92117c7ee905b74645a1e2d95c731f2191c843fde7c1ca84265bd0057bad6d781e37b38f1250f2f13666672afde8947cf13b7ddc2b4f7b29912b47d58f1fda12249d0fa9a17fece8be8d94fc8c2dbc36bc9c1d2471d0af29453694a5084eeb1e874a198901a26326da3e _ prime_5a07c80d6d0464 (by decide +kernel)
  have prime_8652b5cf6b1412 : Nat.Prime 0x187ca55ab590b01ed61034c8f40f92c0b9713ec0ecbe7f681c04347f6e85bd57feec7962557a0c1c16cb5caa30c9b36795ecbcf097180bbfc494466fd377db6c5df68b5102b48c3ad20e37c01c9b3d5fa40a799bdf53dbda29e3b97f2a689443eb3763b35021cdda70bd5b61e0e539036d93e19deb5c4907fae226dd35ca3de04a7b07efe79a2adce535a9f4fb :=
    Hex.ECPP.compact_sound _ 0xff23d9940ade6331267f5fef312ea98836ade9074308b67f9f7f82bc8edce6b64cebf5fd2d5ba42fcab80e893c5c4092ff386f39483d3066f7cd662b7cd446a3040606024eb7bc3d0bb9cc9525c6ded6142690acb10b1b8b9c9ac1d8c349d6abb04cfa0c87e3add0b93ebca1b3e7da22eb5220b0ec2dff96d5fb2ed408c53edfa138bd98f44349b819fa23914
      0x12e5ae3d806c9afdc19462e68c8027f2b35311da284a09c3ea2f800a2a71afa8768eb8ac526193527c2567ceccb5d2bfa87afaebc2aad28d1bf5d0ffc5b7828105c7701842966316b22d979c72a1a66153e3a5e33fe3b195c3d40a5f7bff9ac0452b7b4f7a7943977fd08ec8ff835dfc40d91e2fa10728616fd9dc92a1c11722608914e3d2114ad2c573b861d5 0xb2aae8bfdfc7aa516a8e59ba85c4043ce1f3dbdfff740597510bee7a99c63258a4539a5bc1016fb8a3fc22e91bbf252dc47df79edee4aed4005740d8f5b6e5aaa0452d7ce38878c9437257c52891c256fdbf670702693bf0d9ecba5e22c4e89a4ea87b9fd5c038d1611b7dd984cb38fcdbaf21dbd725ed31fe05329245fa11520e0e97147c45966c9f18d8fc5 _ prime_a1b1d89112c4ca (by decide +kernel)
  have prime_8755db083ef33a : Nat.Prime 0xc5d5adf9ff43e0401385cfc776eb12fd09de286cd66128054874b2c6f916a6747deaa9d4ebf83aa06a66dea9cd0e7028bc0f4843b67f32c30d9774aad00765acac17a0dd9af80bf3633808e24901e905df15dbdc4217999cd85a65f2cb871c85969e989c0853f6c16b5ce7cdd981f3c90b71c8164c05a47b9c37c3e57b14422b1b8daa369f1c8b7b3c043924a6fe79703 :=
    Hex.ECPP.compact_sound _ 0xa5980b8518bb3a361b8a061ea00d99f2c55c8373bf605bfcf9466348754c3710091db553b9f0ddb0b5c478b1466a588ccd0ebd0bc44db005ba783fb7928da66fd66a6170475ade9461a1e70dc4782dc6cde007f4ea333c1b283bbd0a55905fd28c60c8580ff6dd26dedee5d97d9df79eae2c470df50feef1c9939345a7b51f34d22526bf418c6c842d5a8cf44b76d2b73
      0x5eb8fa299156a52e249b646762473b36647b07275e108e7f150fd82514ff21a82501bf75fa4268e2c53a8bf625b4f11ba6061aa72ae27fd150e13dce935446267da234f825d3bb985d6b843777df793af16da8d7564e9d4103fdaef6e5e2242e31edef0975636b7687983da243777782662744290b3f659b370f98cfb90435eca7ff2e3a6060869cfa8beaccdb3264f99 0x2dabf4799bc5d9b3e4b7f6338a9eea6cb541cc5c8cb007b20ad5a28b292ae749f04472b1ab84dfcacbad56750e2bfd350b76f2a7978736043ea10e9a84367e22a810ceb7823fbe4652bc7c71fae9d43d492c653d1c5022ecbf54915e62d00938bf2b8e6c5bb7c9e4002fc20ff51bc9de5f21facd26fd52291e68f5bc422cc46598979bd3c5ef5ab1180975d090eb524b1 _ prime_8652b5cf6b1412 (by decide +kernel)
  have prime_318191c1c6b5bc : Nat.Prime 0x89994138e3fe515c024ec9faf6c35021fd5eaa4936205717daaef677df9dadd63c30d06d3a7872eadc0b651bdcecf221a6c51174c0ec71b56abfeffc3db2bc9347f3741baf8ab9928532653deafc698b38d1c8a704e2a8a508da10f2b07d52e6393971e62b829395e4565e51ac6f438a7e85b5d4106640599472c805b25d4fd4c94491a78b0bf0ce004d747131ebf1de91aca1ce29 :=
    Hex.ECPP.compact_sound _ 0x89994138e3fe515c024ec9faf6c35021fd5eaa4936205717daaef677df9dadd63c30d06d3a7872eadc0b651bdcecf221a6c51174c0ec71b56abfeffc3db2bc9347f3741baf8ab9928532653deafc698b38d1c8a704e2a8a508da10f2b07d52e6393971e62b829395e4565e51ac6f438a7e85b5d4106640599472c805b25d4fd4c94491a78b0bf0ce004d747131ebf1de91a3a8ee29
      0x21a5b736ff91623d79d77e30920a34c79dbacdd65bcb1a2c6ee42b13e348b3641c5e0e8b61604f953284bd7b62be9b70b546280993ca350b21d7a13cc9b9e6ccdf92024a87512247049105376195667a7d2e92abae82cde10a1873092586afa931f0e3a277e65db91444e18dbf85a6c30b976a21112017eaf9f38a6232e7c0959da747b04630d99db7826ed98b2c587a14aa7d4f6e 0x622044258f419120f592468ebf1e9e4ffae8d0ab3eccc961bb635a468ad77d86a6ba6ba06965eafa8e1347d52303b6cbb1061565e296cf7ebc791b45184ad771d9d66138b09e525a6b9d6184caba5eb364a2d23b97934c7d62395493dbd969083dca22c78ac9b66bbac6056179f086a7b23f64ef8dcbceb39cf4acf003ea1e44ae73355c721f43169044b317459c0e039559e9ebb3 _ prime_8755db083ef33a (by decide +kernel)
  have prime_a81f7aee07838c : Nat.Prime 0xbbff6f06cb3ab5883d1bc6588cefbd1c2599dddd8c10b1238c90d92cb2dfd159bc548eea98968bc8fb03e52bb0be395dc01c11e27f71cbcfba4bd5fa189ad1c2d45c8e7b031285f0ed68091a50a2ddab737a41c4d8564d033a9fc98b6d0ca5e551c884c45d0846f9f7b1fb8fb3bb184954b0ad239b9db0670145b68f9bbebadff7272343ed9ee56672729c8bc07395deccbe6a4d1f86fcc5 :=
    Hex.ECPP.compact_sound _ 0x8d399c4bb193479d84f18a62fdb7fd76d2df3e513cc719ae76bbe305d68ab2eb2560e78b6b50a0cdfc724024183ff1c27e3b2ce0f94bd3d356606e83d8f562596c3cb67444d370795a23e8ec0fc362dc9f81ccb1e18031c735c123fc4224cd5889d7f05e278e1e44b94d947b1cae12d692d6da123b2edb4188bc157847a67df2732f12bd612a63bf0f6ba9f3b900c1dbeaf9c779bcb451f8
      0x80a6fe6188086443c7a0c51c5faf7554a7db2e716262beecfb2d36243bb25a282ce8d752b356aa0dd7ec6cc883d5e87472fc4fb47a61bd69c56cf550527658064a732a602102977797a53a36cebc55af8a6f0da6bf6daabc6a1743edb0367b78698c84d660f0f6dd474e0546dee3325e1454325f4f0e2ef4b3f3ce195921c8ea0d0ec75c56bffac768ed03f902f5454f021aa5465214870 0x5a556b36e53ba502e85b8d4ecb95dad53d7e636abbeaf3fa8a17e7f02bf5eb457b540d0eec4843b6cb79ab96f127abc605128986d9fcbd08bef87e1f13f83b50e5b21581531fa51940fa6a4e8a0ae4b946eff186acb75ab04b8e253e5e5efcfd8640c0a2ef464580b35cd6b9541ed9912c178f279824401219c7ac063422d4c0297febdcf965af0b1673edc02681b42075a93ff9b71d39cf _ prime_318191c1c6b5bc (by decide +kernel)
  have prime_e2e111787cab4f : Nat.Prime 0x14ad279e55fc71fe0b43d9d092b39b2cb7bf534f7609ea0c36e5a092f1c6a31640d891e5a7476ed1d8bfcb947b89b87c223e6564dc0edad3ff005bd27b721c843b17e99a801e13d54b13ee4a0c3b342d726a279107595a58b146681f50b9fe4b47f3957aa84824e08d4f75596704725f5bb63ed0e0588ca6e84056c8df361ca00d38bd06d2527b5dc1001f2ebe056384693ca0ef7f47e005d3cfa7697a343 :=
    Hex.ECPP.compact_sound _ 0x14ad279e55fc71fe0b43d9d092b39b2cb7bf534f7609ea0c36e5a092f1c6a31640d891e5a7476ed1d8bfcb947b89b87c223e6564dc0edad3ff005bd27b721c843b17e99a801e13d54b13ee4a0c3b342d726a279107595a58b146681f50b9fe4b47f3957aa84824e08d4f75596704725f5bb63ed0e0588ca6e84056c8df361ca00d38bd06d2527b5dc1001f2ebe056384693ca0ef7f47e005d3cfa73833fa0
      0x1a715c7751a152777b84a4f5704bfd4e3c5b62f9c55226a036c6a43c49580bdeca0baccc7dc17f7679fc58e745ac05e02f840d76133ee86ed9d2d7ff85c2af5dcc062a777d4794679f6195b91069aac408ff2d1506e8c5f32513142223a0b6305ca0147da3f007d9cc416482f5e088ea57f88c005a49bc59c65fdda5c9b8820b4aa13e0c11e2614bb32f71ae178accf2e5fc62bc87dba1d5ff3cc9cf0b57 0x10429ee918a0164004481aca54175eafa689492090726dee36a7f49f9121b38a4cab0a3b268d035a499a4884e4c50eb399692b9364cc74e92388f8df0bab517626e34db5c4f41f7701479fa64d0eebdbe8b6442f523eabafe1aa034ca7d58a9e7f2a1649df197de959dce5b214db007b9754832d3d6cc554eb0db4a911ff799c6b1bad9b373bf18394a3c43d235cc86706d52473da2e24f87393ce3749b38 _ prime_a81f7aee07838c (by decide +kernel)
  have prime_ff60051cde98e1 : Nat.Prime 0x1087d79c4b40236ff4e8ec23115d39724defb82f40c3108a814377345131c0e0d4aaf73e1b0a6369c1fbbd581f3ee6f557e4e7f9f3ed7508ff4f06d006ef24587afcaf8038e3491738ac7764db9b2cf28205ac51b899ebb0a1329f306784b6c195d6384070d14383eadee468d6fe2ac3cb17ed2372b01bb6c72dccdca1ac3d12b3455c7361f695d25775da32613d921d5b5e476d47a5e0f1cf0a87eeb581befe54c9 :=
    Hex.ECPP.compact_sound _ 0xc0f67f8ab1df4681f1ff4d67f01c6ca842a3cb9d8c44c00fcd2788b028edbcd72d909c625816111b44c5ec7985f6d9e28746fcc31d950e9d40e57699dbc3da66934d9955cf6149cd7d7f68e734bafd1711f90d12204dccdcd9b5d274800256398f2c2e3ebfb48b7c9960b9413d1e1f494e7a8eee47fce18d5594e7862747dd1459f5ec718c052e4e200827973846c7302da0b107630b1f1b3c2216bb9909a4c03bf
      0x2bcee69bbd9a4f66cab908910a89b1a3ff910801ab6dccd1913b80ee6a79aeb0716fffb62b1ea6bf22c87b7b0263ac144d1a45e2cf371665cc05c5e8e33e0a37eb8ce25cb7aa0bf38b954f409d1521feb2e8a05277cd1dc5dc0c13162c310a7ecf3647d84d43ccf8fedf386c14e74e6f193643c8423e687f7dc1f5550a4fd9ea6cd85bb896b783d6a44785e5c7f474cc30b57c897c8048309295d84db08c0e1ca89 0xd0f28f5c2b69210b660fd4a1c61f15abe013886391e6e1a090f4f3d5f8c4e973cd2507eb672f6e12db4a5b224089785499c5adce8a2a2e8cdab602efdfcb47b0848971386f21c91755cbe7ff263df24568582220f388294b305a509b6920ac94c16b3319aeaec5e5e2c93ea50239aad57b796fa96d4890a2d0b30e41cd572e2070ca798277f16f9c833762a42ed04858ba3733b6089c40fb3e0b080d6d4ad6c3968 _ prime_e2e111787cab4f (by decide +kernel)
  have prime_597c9c30b0b9f3 : Nat.Prime 0x32a0044ea6746c86de09532b652d7fee0eae2410b65562a82bde9d1038a85eb08b4b952e32cfd073e212f3dddfb0a34f5d2d066d7b07366b8de204dd153c5f4ef8a5d978ae380fd71d902da4e08b39a6ae052f15c6758a3c85745f2edf733a193284e5cae91cfe12c7b603e35250985345e8fe8c3eb892a1b04622a171ed08eca3e6fc258aed6c53298086d9064f37e2675aa5eb664775d611b2975f7d9bfb6722dfd :=
    Hex.ECPP.compact_sound _ 0x0
      0x14394263289f0e863e9aee14bbb4467faea51da17172da9054086fa77dfc8db352006d42770bd03fc9a0aab428bf4465220661bdaf5d0a769eba4e29bd3a887fec58e3cfc548749278619a371cf47586ab931e6938d8cb113a3aad9126f3e4b509715c1bcc37e664279cf9209f5d04b7373b46ba5b098e53fa5f383ef853919023f3b6baabcffae991ca25b71d740d4658eac35132ff122597a36f60fdf3d105a5198 0x1545368d1c2fbb689fb5a9512562e3538bc41e9b75e1f692fe5425d2ea0e8781221b9c13fadce0237552d87632b115bda1a78278cb4f7eb7292ba2cba0a50bf9eb3bd0c6cb2dde9d89673ee30c6dcfbb2a0272b6390717d5d19f578c6326ccd8a5aeb63e882a667b10202b77e31ab596afd2ac3a23feb590281eab52bfc8206ddde852239d235c423543f198cace364d756a4d958c40ff3aca0bfc0908cbd5697c823 _ prime_ff60051cde98e1 (by decide +kernel)
  have prime_ca1609ece9e508 : Nat.Prime 0x3f1a17f0f0bbff7996ce33f145227f8f3f3cc6d9a51b03ae487e8a110240aa5e49219748b7bea8f2bdbedd20ff7c94adaff4d3b381059551929dfa237e4e92bdcd386eafcdcd78f9f6ddf7bade8e1864ed09c3440194712c75c79ded74a660c7f7b47a69a749f27f29ee9ad4c7712072a05d64f6afa4d95ea7941a2c14297baed2442d57e080f0857afaab59f161efa3152a29e45f3e83cb7da4d169bd260ea933148d013fa07 :=
    Hex.ECPP.compact_sound _ 0x1dcea2bfbcf6ca192a9f1616bae91b4cb14b2f366399168c74d24f8556919862bba4f303e371b464bc2d6a7f71e899cf4bcab15debbc592114230cc211948399a9562d64426a8caf49d9c56e9c297872aaa985556d2eae1c9c3b311eaafc369cfb04c090f6146eeed6fed9355d2fbb78721b26f50ef4b20e990aa18470fcc8c806ad9f2c99622030b8a4262264e52c738eeefb49719ea1e39043604ef9246d06eac3cc32b7388
      0x7d1b5349fb90da21be9a10b907005935df28f6b81e0552fed3ce9d9c9afa34cc105e285a49cff8c89efd8f8cbca4d1a5dc72441b2a905a5e334fbd4d56ae4e284aaf49a91446203d790f38b248f4fdc590bade655534a18758812e2102ae19201eb9ee08727b72a52bf38821215ab4ebb2b56a98391286256abef6a700c5fbccb29b862de7abd51b63c19e0cc53e69b7e92f509b59457f13c6fef78d870f35f7982efe062012 0x2f6ff36f4c1a9d98add4376faa7a947c5bd7b3a9de77538c568b39ef4361e8204288833715036f1ab41b8993de75d438565eab3f0db96d2cf9934e8330ab592c71ea8f4294dfff1c0c5c1e8cf9d0a9d4bf060a1be7002bdabbe8fdc22ea059bbdffa49e968c27872e9c09d086df339d6cc910e843aa6bc5b8bfa2c4bbeec7a8c0e6a7ecab14405643d132fbea5169b178aa01c48b5e30c837547967e1b03e9dc74030c990d15c _ prime_597c9c30b0b9f3 (by decide +kernel)
  have prime_e8432de61148f6 : Nat.Prime 0x3f1a17f0f0bbff7996ce33f145227f8f3f3cc6d9a51b03ae487e8a110240aa5e49219748b7bea8f2bdbedd20ff7c94adaff4d3b381059551929dfa237e4e92bdcd386eafcdcd78f9f6ddf7bade8e1864ed09c348b9d324e19243abaaac199a3ddeb14d58698b0d105234476f4a0f5eda76dbf69e96d23ecf81dd484b84f17224e7cb2e9408614b8313006b054e3aa03a1444d4e70e6ded5fe29997d968936379f9d61d350db6f5 :=
    Hex.ECPP.compact_sound _ 0xb9b81686b3246c7b0b80ad8276e259da5ef95c4f3b58f15bca09adf9a0d1dc35993335f69c159258c48e2f9cbb52cf76edfb8c3958284891daccd4daebd299c794253fbcad99e978d837fd8c6551877c04d9c4dd5ff5fa9a23d12d4b66adab0ffb70ad1f854dfd861e00b1275986988ca2d982363887338755e4ec4ecb0b9db86ac170d4bbe1c2971ebb414a7a21edf9f5e19cc926a85375121c90b048fdbca36892d28842aa5
      0x7f2ab5478d263af7873428a5bef6071cfd3bab619a995483c877535136860d8aee20d0bcea3e4d66549119e7cc83b58da9a14788fb9ec9a047cf40093423c8af7575479288b3a475afcbfc14c053dc859e1d2bed03c1f4224a0670b4af31a722bd999334f47330a854cb753264506601abe1f9177184f3f2c678b503f80f4b010f0fa4da61d1d435d9fad8f002e02adcf0c763f0f1d05b4e5768665f6a7f12145b11c528deb69 0x2445cad2e485c574f7b7f4c5fb92e2509d796abe1294f1ace3c66fc43e9fcebb9c0332d56be4d78ecf90eff92d6006fa4531614f650eac0da19da120c943fdf7be35f9bea8119311518fe2a751cede54eb944ed946d5b1aa28995f2de9f26bc8d1ef88ebfc360f55fd2469e00457646e4f0bf3621dcff207b7476569d26fddd526b9a0e0e4b9ad4a7fcce735810b7494a1c56ea1e36fbb8a470a9e887036bd156f8e3830c2533a _ prime_ca1609ece9e508 (by decide +kernel)
  have prime_5e28b2ceb1a6e9 : Nat.Prime 0xf34ffb8f4fcf08dbb2d6138851f6c1343268f56c325c6a9626c4ceaac53b8d273d90e31cca143934b269b1b4507565f0259c7073e1dc982403106843bc439aef784d2c6e6f597e2befff91ba9e008c66f148e3201672f8cecb351c08fb25d95e79c95eeb0a9ce082bbdb5deb4908b262dd06043f7076598e0bf37316c1cb91697881fcefdd62c0b04aacd921a96387d35ce8417f06ed32a24faca31d760e2ab9d8b7325f71072608cf97 :=
    Hex.ECPP.compact_sound _ 0xa43a840e933bdb03b9431a88a211defdc71e7daa0e80c6500126b1f3837b1661e9c80aed12dfa9366a92d7a2e0a0f0cbab39412772db7f17c3dcafd996cecb576aafb0ea92085deb6bdb13f53bbb3f94697d620f4960dedb54822238cca2ddb5178340e0b5352b3d04bd04be1a05217b81108ed73709596bc4e75184950df57bbac882a7b9c1ff8ae5c3c32df758dc4851a28cfbcd5bb0d524011cf376676fc1793fc8b4834e135ac11e
      0x7dd77a0a2a8e9378c9d0e004bd963a7d09bf0e56ed9b5ca386af69ec163998dffc0609af5caa7bc004b1b9d88acb447501749774f480a23da8f7f9d5b7c2f8afb2c323aa189b7a4f6ea5fe50eb024e39bf509e1cd26c79b408e27986efd775e6efc696bee629fb5b79d92fc5f2eca449180d5c421b315a19053a8fee7fe210a7e99528656135bf496837a48b914adf7cf127312a7aef391d238aa4f6e5ce252344e7e716e15443196dd6 0xdf055164e8ae278aa448d25d1e8331cb14cf4b930065327baecd6b96c7819fc3718b97fb01eecef281d124a0dbcdbaabc337671a07a43d6742de90a001189b4b2f3edc121ece6019a909f6bd1485fc6f418d33fe3f2fdb38e1f5c9f2d0ef56b9a1d11057fa71ae278782aae011bea1c7a2021752e6faaaf8c555506bb58141590ee1b9fd8abec19fe9e4c9892de2460f46f39942cce132ce5ff8f2634f6bb01000ac1483b185b6d54386 _ prime_e8432de61148f6 (by decide +kernel)
  have prime_1e8a0e7c1f0b6f : Nat.Prime 0x96b346eff84f5c1d8b1905a30bbc14142344f019de852b6835cd1f7cd71eed6210ead01aa1cd5c9a7a8ce4b78d61667e285b8fca5621501f3601d6840c07e3635803d487fa696edc98aacbb394c298f5f66bc3e4acc605f8f26583549030982d391274a3f497f21b997c5a0db3007277adb80e8258aab4bbb022a64cda36f6d3e0b8e8afcb89ff1728b85b92005bdcbc2fe63194f4b3f9e88cafe4794f1262c8e98d19363ae0322439cfff93 :=
    Hex.ECPP.compact_sound _ 0x21a0635c9169512078746de22653fd51052ac85a9a0014d25590e9e843c354460816cf80e0b0ed9b1b0d91158d8f481fdf986e89e3c2565e14311d9c2cde6cb10c8038b59d3956789c4684ab20aca7b4a336ec5a5b12e617e94b46b540a88b7cc1fe67d6f1148f3adfa6f23c6bb0d9242bb425afc137f943b9f679121f2da46be492410e60589ab11bca6c890d93441a5a20dc8059367be1d8a707906478f150e81e7d28f36aebfa3440c0b6
      0x6f926aee1ea7723abbf24f5fff67b1b2a5e23679a2286698c2f9648dc2abdcbeb3a0a1d831ede795e88ce7c7da91e17b0715c4b1d800acac52d163a5f4cab41b112394100897fc344f7807ed52d8bc4dffc026cd4d9f84e844a0f6a0ed1a2dfad297a2cce44471cc4bcedaa7ea71d6f1506acf62ea5ed4c4899fc803266f8eab6f0e7725af3133c0d08c2025cc8a9beb0137b9a918b2e3a79ac4252ff9ee2505009656a3e5b308c743ac3f90 0x3709baf714ab3783f8f93d2be8021fc6d3a0cd915566afab4eed0a01bc73c0913a101200a0b077d1a9ab07a118e58195445bc5b2308cce4be3643c4119ad202cd9c875e42e9e8b5a1958427f2e482cb27e1834c9823f0c2139fe66be708cd1251395245ac00c2c599ed0b1a31a6bab253fb7d2687c36f9b2ad0d4c1be773f50c200a46a410a5f1a9aa295bbc91e31e813e659eb1d7263de4f7dd98e16a7ec7574533a01e074bacab1eaefa3b _ prime_5e28b2ceb1a6e9 (by decide +kernel)
  have prime_03ebe32bff6462 : Nat.Prime 0x889373244fa25327846a51a97863feee7a29469808458a405aa472f9b458093a9823b6ccaaf88edc9ea514abc0a2b6a4d12981bd12cf7f2f0643231f2639cb5cb0915eb2c912c5eb3ca36501259f6477f5c13187a9af847c5b98616cb88637405d54b107623b24b78656ac23304370b7cf3e79fc6a2e819efb72df003bb2dfca5089a5860050a5350d97ae13e28aadd36fe5b6f25796da1c265c3ce7d93052d328476a4a09ce290a91c3687e98e29a406c5 :=
    Hex.ECPP.compact_sound _ 0x358c4ee3bada51de30ba1f6abc141a4381d2a04025a9e4e1137243a61713bc736f20bef4f2a8bda39b2fea70e2804f3d5ceb1ddbe54ae6671f2e69da6b3856c35813065b8e395b08d9919e22f2abc8c5e1afe17d0763d56913c81c135ceeb728e7bd6094ef745a46c49fe88d3bb38ca87255ecc5aaec208e06b830d41f72db16b9bc7274e5051ec5ea572e3034434df0745b98e0a37639ddd9bb9e189a8da3bb0dc7e034b381027df129b6178a2d39695e2
      0x528e51397936ffcc97a359a040453d42ad386076aa372c44f95adad65830e3ad02dc8a058f67fc6fcb1da6438c3d9691477cb784c3206537e7b71f7be05f6be9be374ecb57bb16ef7aee43bcabd7c344c900b32e4884924b967cbcda7901778e48f021e55c42dcb4e8a49bd4823b52045df940cb1012fd37088b1ed705f81a8ca70ad9c3f121653ca7abff1f1104118653fba7135a1a454905d7577c79cf9d68f56230be9ed455102de7b34e6ba0f5f2ab1 0x1e18185fcb057e467a0f519cb1bfd140eea686a996bf8b37acda4999e746ef4f58cfccea30093a060c0e388d4746d0f05c8d16b192e845f0708839c5380119828e38312f1697260353c777545061c5a6feb715a0ee367eac5608096ef54c389a01e9f4c4ef0c72a81731fc86f08d67179c7b6b6c72e119b24dcd4f4fdea63e7af867938fdda4ab076e9419761abe33a06454ac26239c19ad5d8182fc64c69b49998dd189c61ff33a79d0798179c06daed03 _ prime_1e8a0e7c1f0b6f (by decide +kernel)
  have prime_25a24c39bf0458 : Nat.Prime 0x2316b461e724d7e9c0043dee187ffe4cfa3302dcd327883375bd9e1144e02a727d9a7470cc08a2f9a0b2f0dc1a8a39c93f04003ed0d13ed8a7858f89eaa6d30e16b5c016b23a5e88e644a95513ffc7ec951ba80aeef589bb605b50aecc446418dc5725f29777b4b40c7d6fef14f125a01c3d3e867823e5439d8a861007474127662024f16468f384c6d40026c4b02ff2b975d62c5b7e2bcafcbe34f573e9229a75a81d35290418ceb2b185ec3d5d1109bd23541d :=
    Hex.ECPP.compact_sound _ 0x1f4c3137f682cca058a2cf35e4ae6abd7c58d83778bb74299ce526a48fb29d064c829d93b2801d01b8613b0da699d6e9003f5be41ff1f41bc2f7348a61b0b357359b72a7f60c322691748c71d934b0e9ce0c7e1f99d3c3e866a883351ab9904f54f82202e11e9cecaa38fbbdddf48f64d767c08853595375014866adf0efe1d08062dfc50bf4fb5aa65d00c50bbbc7d45de55ad13b97367941ff1778f72f55a30489cec07fff9b9800e689a25c758fbddda40f37
      0x2e9d0ed250c87d7e1f565ddd9640bccecd34a6d01a469a3cb34846c9db1ca200423e805d82d2d6cc3fd14130308bdf1e92097090b1103fcf8adb0afea7b7f7fd35d979cecdb1fa3d9913ee775bca1dfc65b2d85d4cb792f91062e89913b55fa77dabcfc122062a1ebcd0c27be239bb434e7044f8fd7d485f64a133466863331abc8e306bb9a4281f19f23cae4232ea43f734514c31620d57d5e89fafa8cbf8007d2ff32ed8020e390cdd156d282d739f88da1cb 0x905a63a165f10622d6aa8b40abca88c6cfd01823a550c7c48f4cd764419e118a71588aa16d67f5342f1cd580d4eea82487a842f134b6048e0f9ab64fb544a047c2cd196451091a170ebb806f8d1697f28a2ababa891c361c3bab295c8fea9a0e5d7a7188d9e8b52fc47dfab97e60ada3e46412358893c1f71116fefe5808a4448aaed4790b851b990737813e6a12f7f19fb4433203bccc3bf765536f8cccb9f135a77248573c8732003a94e782cd05703d3c6d1 _ prime_03ebe32bff6462 (by decide +kernel)
  have prime_0724a729ec7843 : Nat.Prime 0x6c8019ed2e6240e7bf1aab52f76aae8ef55f7e92ceac1b616607765bac5f599bd1443e20f87259dc3cdfc7f374e357a03b9be1a14db69a0e3a9c46b4da2ee1faa9057ec45eaefe0605a7e0e4d8b3fc6f86b2e345bce99efad16cf7267eda350d0ff161549a8cf1b3810fbc39c4395fe5332c528d3f4694123faa617b933ebfbdddb8c97b7e46fce79ab53c50ecf55fb9701d74280b2d3145bbadce736373b404a75230f00daa09ae88ecfa316a8af856165c33cd1bb82549 :=
    Hex.ECPP.compact_sound _ 0x6c8019ed2e6240e7bf1aab52f76aae8ef55f7e92ceac1b616607765bac5f599bd1443e20f87259dc3cdfc7f374e357a03b9be1a14db69a0e3a9c46b4da2ee1faa9057ec45eaefe0605a7e0e4d8b3fc6f86b2e345bce99efad16cf7267eda350d0ff161549a8cf1b3810fbc39c4395fe5332c528d3f4694123faa617b933ebfbdddb8c97b7e46fce79ab53c50ecf55fb9701d74280b2d3145bbadce736373b404a75230f00daa09ae88ecfa316a8aea925664e5f34e182549
      0x25656599fd79ffe691f9ee52e3fca3f0fd4df04ff99cea1e1cb48e257c5e14af8039f56a442434bcb83a46373d5344847af5c5ebb36b2ec9cf3a4ac4abd6b7284f9d84c9881aeb39f332d081469d834bdcea88a27b62e47fdc98e57ddbd0c05c9df722f3ad5873998f827e42d82f6318e161f87d58f8b5cb712a019bb6c5dee66fbdad4da5a0f77450880c7a8ba00cc88572ff65d1b87b523cae643a1a11d6177de8b5ec07eee65442cc1091110fc74f7a8fbee55316aeaf 0x43c15a50205e66b5221c82074a95adbc45f654fcdfe54903727bb3f3eca8eea25a7d556f3ec0a32fe0d016ceb950d5a20d1e355a45d4e46069f4a66bb0af861039a65bd5ce01877f7e509e09e2b169ca2eeff5aac2bbf1f4d53b2442d7cfc3adbca0802592496a654fcc4cb809f8b60880fc329c4620827a07db62c1786b86f07765cf5fd8076e66ee5b959fb6e1483a4d6995d3db915d14c558c4ba0e512c092f7fab1e07109a2da71a44d54bcaf333724a26ec824ca67a _ prime_25a24c39bf0458 (by decide +kernel)
  have prime_af3f60adf6eea5 : Nat.Prime 0xd60c4df117881eef6e14f44fdd82b5c34f05bb0ce787adc3a22c2735a4dec2363bd4a39c670ebf852f4a63c3fe0d58bc374e1011984374ed1289bc11ad99706752b93ccabe7abb45899308913371630cb27f72a5d3aefc367216c946154162db581274e6198182a9536cea4774e04351ffdd0b51325394079a101afce2b9a3fa14cdbffb93ae07f9f35f5af4beb60b3de687a8187177851b061c0940e26eedf32d7d4ee79253694cb59a724616ffec4a9d9aeb58d6009be45644e808f66eeb21 :=
    Hex.ECPP.compact_sound _ 0x19ea1ef856f9c9ca8680a2c9b82e1b9542151e3e8b8c789628743bf33eb68492074600c4885a00cb358de7299ff270f2d6dc36868fbaedb5be6539cb3ca3ba5323f0195e6c75cbacd8b55c897fd148f6b87ebef7f7f687d39bb8d5e379431e46577d645949e030889094e732aafaf02e8b2dd30ecc9eb675c11499d419824a9b63f04053f034a258aca314accfe8034a2238329f2730ead82f92c75bde125b5afebe4e1e18623a4ef576b1fd8ce69fc65125ab41216163bc1fd22f39ea3476e8
      0x6c945994740cade5aacdbbc00b2ba973ce2cae6ef854400d05637eae85a8c523b5ec1b6f9cb87eae464881dc46c413027a929201680aa2154ed7a7beb83d842669a0ad6a090348c6bd30d1cb4bab31cf91efac4c745894e8ec05730faeb1835296cf6f0a7b4b2d9282da512d946e04e041c7619fdd98ad5bd015c2da7f986c88e441ccd3e62153208bbe34afb9a9de6d58510f4d3113e4af02742fa1c9ae5fea4b3b178daa5ab56d20f63cf650a2e276fd5b3c2be10095b6bc07c81368e393fd 0x3947a22d77da33f30ce4c94130698decef423d5584b61124f2cddcc63783f0d44e83f1081e7ed22717c7f825f3cc717ee1f74c4938eb4481e68c0bb184f53c0c8e1824bb4bd9d43fe1b7b4735350c881b862674a7ffa199a0493b56aed256276eba4d175363f6976e4940fa63de38cfdb538f087d2579326208c7228b8aa542878e69c334a13621cfca5518865e8e1655fc5d8fba87791ceb5cee1cd8dd7aaf152d15a570b26899494c200f492276bd0b3b348f845db29853cba70e462fdb008 _ prime_0724a729ec7843 (by decide +kernel)
  have prime_432d0117426a1e : Nat.Prime 0x757ee148c4574b05539b2556d226f545eee8fef5f8c85792143f932f2e69714baf36412a74cbe10b47533e7b762d5e41a33673f09318e913bee54823c4bc1c6c51e4395c9e0e8d44bbd2d6890684140cfd120df0ffeddc2e1ca45b8a2f57df9711bd47e9f0965d66a1d8ab543b36034fe8586798b274cbf1a266e612ca64760b41a4d421c852376614154e4264f8f64487687925f34554e730d9de5bbf64759a728652cc40eb27e4587fce59c895e36587e04be8f79fd9036fbff4b3af6650b58d6c623 :=
    Hex.ECPP.compact_sound _ 0x757ee148c4574b05539b2556d226f545eee8fef5f8c85792143f932f2e69714baf36412a74cbe10b47533e7b762d5e41a33673f09318e913bee54823c4bc1c6c51e4395c9e0e8d44bbd2d6890684140cfd120df0ffeddc2e1ca45b8a2f57df9711bd47e9f0965d66a1d8ab543b36034fe8586798b274cbf1a266e612ca64760b41a4d421c852376614154e4264f8f64487687925f34554e730d9de5bbf64759a728652cc40eb27e4587fce59c895e36587e04be8f79fd9036fbf1877aff17318b36c623
      0x1e3431f65981d2a2abe03136368a6e1eca2a2786d9faaf5ba16e5fa0a7f57194d01598fa1ae9640128da172c9138927fb9b8af18d084fd2c9c69a376645512090c7e144b331ed59064a91de5a4c78829e8f9cba873615975c052718e5396ff470c63eb00fba239adb57db46a61f87be5bee18bcb8cbef69c78b351f5db565a8daa07f5d0bd4a4c5b4fdff7de48ef12711ec0ee70b8dac81d9031f96169b451a9a6fbb2e0bb1ab1b47ae23089fd6ff2c72d70cd4039ccfd31a632af204ece22b23855c65 0x648584a4d410d53e348a601da59f40349fed80d110c6f85d26804dd2daef4e786f8834f16820a1b5a6e24c31fad91da13e33a35efa2eaea2c3de4e3022c73a048fdff299d06437752a05443bffa6893141784bbd53e57b54e880e5cb0b959dc39aad25941d57b7bf84c9e2713993110b3654d684ba139420a0a9dfcd3f598f873f672d1ada5859386c7987a0c120526370f7f11067ae08561b968a4f76ea0bfb7f254d87bb2c8f8426f167da776b05c172fddca5e6a9682701c6303ec13ed7134360ae2 _ prime_af3f60adf6eea5 (by decide +kernel)
  have prime_3a327788fffc50 : Nat.Prime 0xdce0c5020b1919c7c36b67f1768fbc95b75f814be5ee9e9f5c90837071ffb83b8720be01101044ce73d53d3597e8c970e4121d74008694285e9c85dd3d96a06ea0f248d55c20db11761619cd177fcab16abe30b54d1de629af57f915857ff112be193074d2bad85e6ddc01e83d76e1b794b305ce2f5926ba00adb7dea511d63322c41b0e9b0171c045f9ab4f8390836e8c6a31a1bad620e019e5c2f868bdde99d704cf78081caf0827355e22fb14c35a4ddce1be0ec12bf5861e13bbccee863967325cc4df :=
    Hex.ECPP.compact_sound _ 0x38e7048ee893e4b58fe4390ff2258d804309e494f20cef810880d7b2016b619fc89daf4631d9b183de994e9b5b45773f644f8751db3cace9d08eb65b08504a8013f3313065d2fcad0af9f8bf447189e1c783c340b2ac2bb64b66318933568959fc03fcd199e8eb50506b2b39fd9665ce3f5bea2489069e1be766683a46fc5798e6a52494406daa4b27d2b5055f464b1af55c1cf74eb0eea80817aacf0ee33c6ce00819a6f48de34b6635eecaaa2c6ef6ab495d9e5e898e165f59095dbd51095d998117327b
      0x8426be7c4a4a5d3421d7685bc09ecaebd6aab8097e2dfdc3149e4c8c356fc8e1d88669bfbfd106ba862a24384d4d281651900b1566b6f8f8d69fe03d5d520a1e65c2d4bdefe67d107414146a19bb397d6b332ab409527c706c8c13c40be50e8650e8665fb6568281dd132b98f9e0eb035de85aaadd79e005cd9e733d3430a93c8ed21bbb7adcb3c1eefe2bf10f3e60c722fc45935c8041cdfbad71439904afa6d08e501a3688f32fe61bf8e7c60232531bf7929818d987e1f4bcf31bb681182f829131e912 0x6ece8717da54a886c7a3ae93b4adf4c4c3b1640080091a19362f5e9c8a0c538c8fc650390c1f5454a0f9226a12ebdac249f93e2f090c29147026b00f254e5e9425305b0f07fed594b30537679ff3f872f88153c9448b54327f743f2ccb2c82d8b8d8ea5b37ca3bc30c4bcc74596fdd1d1fb0d28da0a53a4975798d9040d35d4bf8820f52688f2db7b39e29c5feddb2b6341e41de63a0feac0c7b7a5e497c50b654bf236fa2ff1fa7498d6908916fb1e6324be07970b2fc97c516aa36ed2f10c968478d5fa7 _ prime_432d0117426a1e (by decide +kernel)
  have prime_55e7e15226353b : Nat.Prime 0xa86847f5d11ffa58dffa9c44a8f64672c92f70396dff449b63135383aee7643befc3be4962858ac328f38963c2663b7d4928ed3585521b40c2c13643a6097baf030d87aa6004ce505fb267d60adbc64f9edf30556ed64c354e438ba3babcdb5ff4478f9ea03c0d2133ebd92e3f1ddab889d751e3310f8071559ded99d2a303e8fb4fe1ce8de360d4a292990ea373aa70a13fe9e2b72b75173008be002ca51977b6aa3e0cb81adc9d20886b5eccd2bd7c3b076bbfcabe1b25374c571b3ccbfca9c0f10116469ad47153 :=
    Hex.ECPP.compact_sound _ 0xa441b8b482b878ce0b4e15361d43e3e44ce140297d49bbf6b5ce3637f54e48bb2ab5b62c7ad86e8180e7120bbb4e182d90a0c30d4adf604429924165ec073510df23f34daf83f32a2b13b0f9a4ef028e2d2525918c966cfd654090aca84f8d0d90fbdf168cc1117dffeee19f34f444709204719a0da17e170c204d3da4b992100bb73a647664a63942bd8541460de3ebedae33d794f0fac42c7c2eaa11d5cb00d50802fe8c6ff2272fad3ab820f37debefbcfca72bc876da57210de5ba4e6af2101a141ca8d7b4a160
      0x76fc795b0d197ae80bc0f17989afccb9167463cff9d6ba6879d83db8be20c3c144c97e702f26ca53542dc22751013c646bf0ed3ec7eac0c588e0db838b8d06e78fb851a2945e2be1930784c8900c724655d78f19dd06f6a99b76dd399ed3e482cd624aec93e830de18ad3efd56bfb498f12d414c2c8bd140f0408617ba891733c18850e2c24354c10658b93dc9775a0c74f814b9b519ad92d71bc3f90da4b92a5b911479ccc2584052b61fa32b06fde410c7c054c0864a29b2d10aac0c4938c335a6840ef63eff16bd 0x84c7ac97ac0ff03f3a9712517ccec023f897c4eec3a2cf6a1faca7c0679524e0f4bbff7ca162af6cb1d8eb11a28cef5286a9035aaa356ee70d1c1a1cb85755b08a41e703e90ee07d2e3f7bf2fb30af0c69a46aae965010e1931cc3a0159d9f600e6c402af4be19fa45ea263c66a5b8527dc60be36447d5108deda80003062f5a8adc253769bda2a7492e1fee98cc597ef154e4d0591eddb1d80a0a6d64fd3bcb2431acd3d8f78bacf895371d71e66d5019116ea9cf66ded24c15999e80b0f8d155bd11a6059ac772a6 _ prime_3a327788fffc50 (by decide +kernel)
  have prime_0b07afa862575d : Nat.Prime 0x85af9c972f687d50e03d971ba1506bb5f9610c256df48f58c568fb937927f95b9b6dc7530e64131836b10950b858c0e83c6a242e1a01fcfd3beaa4a90453a3272ca9a798442486a6030f0c1c82f42a97f2b3221f548b274d80f506625d2697a94ab714dfade9e966183690e2beb2ef2ea29dc5d4f4fbfaf96178447769592ac54c7ce76b2056ef1aaff91ae8edfa62055b5c10c1ddc9e3a84cf35b63ad8830841e037e8f6d9660cd13725cb99511fc14ea254077ee4d1c4ca81a7de3ec1ffd1fc68b6938e94f22f351398530d652a6b :=
    Hex.ECPP.compact_sound _ 0x85af9c972f687d50e03d971ba1506bb5f9610c256df48f58c568fb937927f95b9b6dc7530e64131836b10950b858c0e83c6a242e1a01fcfd3beaa4a90453a3272ca9a798442486a6030f0c1c82f42a97f2b3221f548b274d80f506625d2697a94ab714dfade9e966183690e2beb2ef2ea29dc5d4f4fbfaf96178447769592ac54c7ce76b2056ef1aaff91ae8edfa62055b5c10c1ddc9e3a84cf35b63ad8830841e037e8f6d9660cd13725cb99511fc14ea254077ee4d1c4ca81a7de3ec1ffd1fc40e3a652b1d36b9aa16c93d0652a6b
      0x64f4a7fab277c2e66f1ad9682ed24e4fb8e798de7162b7b7dba409fc31ddc541aea3626e64bc91336502cd68ac9e71cacf3c54d87ae1f82b46bb93b2824c5673c98b51ea6aec2b3602a799d48b60d14e21c9e694847420dc3ed3d3c899f86533e462e851f420bf58eb3b45bec599f56bb9c37f225d837c2e5c193b352238d544f67ac09ea2f019cf2ea205a6574bdafe35b98a55cff3fd1b17824588018c27f0c88691e2349536b2e814cd67de07271b2997640505ce9950f1c8cb0ce7a182f12d32c972e0f272c09ffe7cd990187d2 0x522f923b406a6b6438881d6f8f222c5d1ac60e1456dbc35399e83ae7bbaffae52b9dff40ee7b5e9c59907b5095286c46115435f3849c5ad5048ea12eb62229512a712b02fc633eb622e68b94d86ead36f763ed49f4f5457db8f404b68e39ad2be1963f36b34db3a6803637ff55fd217c5aa2aa6bdfc5d0bf4b027283d95f9b154d1858f9f1c073a7a7f50d07c84492cfe9e1059cbc2c597442ba4615675a2ea936f699eee8dcf5b3ed4d6f8d51bd797ae745b952f4c141f357dc22425951c9a7e234dc17cd60164c78237b757366da0 _ prime_55e7e15226353b (by decide +kernel)
  have prime_7b60b097593bd7 : Nat.Prime 0xc29d9317e197296588446c5708183f87fe2cfe569e17c5e0f13e9faba3fce435d7365c29dc251a897ac7dd62b2ebe73c9a7e05b849cdba20387a655e80acbc418ea93aa88ca26cc12656373e943f95744de75766e3e9141658d8e689258206f36d8afe6bceb6bd8496fb2b98f1b817caee2912bcbeffd7843347011139e08a53e1e00a636e1622a9f8aa275a2335e9c2f74ee4a845a09a61dde954a20bef629397260bb9ccdd6ab895c2e721d39d36c58dc5681c8356de86f7d82b34d8940976d5130ba0e34522b3c9d2010576dcfa8d3ab8b6543 :=
    Hex.ECPP.compact_sound _ 0x2cf499e633e6e90e11fbfbb103be42bc4dc57e55d993ae62a5b710ca1f7b040bf1827eba9d513026f50aea3c4563ba8261074294bfe205b78f8e2a48e337a560117a10363f32085977d7ca608abfd01f1cea48e974dfa299c42e4f4496291916a8734a188d99ae8a42d259a3128ab6662302e3367c282cf4e64cad148be98a67a1f45fc72c719b7bfc4d0658530dfdd888cc2e538bec56126cdcf9c8c51f013ac0fd52f64ca5da01339d0c89f33e0d0740c95194be95bafbd1159b1027484d265b16a47eeafdc893f5dd8870373ddc54417a86554
      0x26be104bab3dd01ad0110d28f77cac8a7691488e5288b7fac4627c802076b22ce4bb97bf1052a0644e81474edb348a90c13d114f8efeffc37938332c898a1109ce98f5727490ca157ef3e79b009915e01397add782c4e2960145fdd7184358d4315a5107e72c5bbe1d78545af5059396c5aafa2492144e85598bf7f7e592a2138fa803c3c18178b842c47de710ec20baf81becfbb4b82fe7d326fa75251e41b56bd8ad3f08c888c7a014e84fd391859b221129193fa9236459e6bf969299aba61fa6ca152d6330ef2065d2492af926dfdd159db4f 0xbd63cb0187cbb45e161c481612d800718e768060691d4b6cc6a4438833a6265768f0cfb2d48064ce2930c82a7feda585d4310fbbe9eabd0bf133aa9a38dc107d21f03b899683482471c57966d53d0c75bade629bffa1b39f45c613442f9a127ea25681e83029179e6e534b48f3a7bb78a48b6cf389267640d09d1c849df7f2cdcbb261f9f28979816a0bda9b48c0990c477b77dd1ce911c71dec2fa1e548f9ced5812756f50f9a62d83c5ed3c2291b4106564d9c8ec50fd740411dbac78f49095055378c655e9e9a5da8b5d316b688c6d11681cbd _ prime_0b07afa862575d (by decide +kernel)
  have prime_9307e7a7618ea9 : Nat.Prime 0x22edeab0327896c0aa4d0e80687bac71022c8bf05186448c5eb9204490988ff254371c83aa8db4cf0aa4847a655e07d6c69d0f7f772449044d90a13e0f01bc88367970ddf8a81eb349ccb7e4714dc6207830769d7eb1405eebcb6d18b0cdf72771a155646262ff931f4195033131f8d7ce42d9a4f8539010b7c4c8bd0016376532897bb3dcc343653a10d9f302bb6440e8207683b6ae51b75fec4f1d4dae65a6bad6f82e1cd12f6cb890b938dc804f9a4ec832fa2b4108c2265f3c7c8c13df37f39d4f57cbec4018ff83cb2e49b89bb7bd73488e0e4afcac1bd14d :=
    Hex.ECPP.compact_sound _ 0x13d8cbec0fdd3094a83846d3322e77c0b7d05c76b5bd491a9af93e518ce70fd0d57da4ac8249f277be8bc02b6a6e40df03b6c5239be7599aee9e8f4259a371d4b410eb9dc0e48cefacfa2e57179de3dae6d4844bb9b154d7b989171b9731b685dad748c86002fe0bee780497ad4a64abb4fc79eeee32a40d8b47b4cbc9dcafc5a66802aae756b716ebbc7f0e5b76d5b3fc9eb72960cf35b104d2522fb28707f50f964514ad5d126a3da910538fd5731c0e782f013344ec679347f45c7130f8e6465b9caacf50af29f0b491374c62aa3cb05ecc07059ee01ec3f3e8
      0x1675f5470c6499f7b11d334f578628e2b00bd76d3646a6434064218a0b1dbc25353980b827b6c2094a2a6f9c477a4b892a4063fda8cea3434a13d7498e5e843090b16abb57c6863ee2825a5516d477d6cdcadfc1d3365c9657e98862e8b631a94a66584e20dc0f07974dcc5f541a20594fa7d862ede1dd7e00f557877afbc7828a8f04394f446bddac6bb9f758853e7f4194729c6b0073dc34ffc0a1a470dc1e40e393c4e397d8a595e1569ce4e81a21180a7d74187a16bff57dd80fdfae026b90df52802383e079f5a956a0ea1efc113711a53eaa9353afdf2660 0xce4e127b62767291c1bc94bdd6b55b4b256ace7e9cda15c51e23c368fa006e6027a8f1049b3ec4147ff46120d5aaf313266056e5e03274d9e89de8efe7147944c4377a87309eda26300987930185e6e0a72ed0728d0ea72c0b3407fa3dcebfcf7569c2895696a172eda8d0ea53e8c8132c25d28e6d9728f97d2835a0e154f9d49291d978ed33183171a4ece0432bef9ed237a5f85d63dcfb9a45797cc3a0f228c248d9a05b253cdb5159836ac0881c840ba0d060cf7dea92160899ecb637d08954a0e078dce9dd4278549100a32cac068ac90eff3be32d398ae37 _ prime_7b60b097593bd7 (by decide +kernel)
  have prime_e0dfd5ca71d341 : Nat.Prime 0x5d19cc46985a8e72f23ba88bcedd49c96b872b9330cfa463f376a7eb78b6ffc6ebab2fdaca7f39c24c522ed27b00bfdd5cfcff9fa357c1357ddce3e29900451b40d032cfc885dd6a288fedd29e67083b29d24e9c3c0062beb0b5439e6c3b4f088c7d008a7344764d0bf2adb554e73ccf13797264e65510fdf786ec94359c0850beacc34cce60350663f1bca9fc5deaf305315f4827245b068dfc212824594dfc1c5ef1f636f13941bb8bdca63b0ca6cee2d7704d73c0dbe49a8cbeaea924eb14900bb24a23005e33e6403634c62f0eb87dab67d3f4170eac86fbcfb8329d :=
    Hex.ECPP.compact_sound _ 0x5d19cc46985a8e72f23ba88bcedd49c96b872b9330cfa463f376a7eb78b6ffc6ebab2fdaca7f39c24c522ed27b00bfdd5cfcff9fa357c1357ddce3e29900451b40d032cfc885dd6a288fedd29e67083b29d24e9c3c0062beb0b5439e6c3b4f088c7d008a7344764d0bf2adb554e73ccf13797264e65510fdf786ec94359c0850beacc34cce60350663f1bca9fc5deaf305315f4827245b068dfc212824594dfc1c5ef1f636f13941bb8bdca63b0ca6cee2d7704d73c0dbe49a8cbeaea924eb14900bb24a23005e33e6403634c62f0eb87dab67d3f4170eac86fbcca3cefa
      0x54f412d4c2db01a89a951fd0938f086e8c06371f59fda23c492d18cf4f58ab3a4ea76588bf4320ef3d9d815674e6dd91441d7ea15422627232a86cd44583b8efbc259d5ad6e2247fca08afd90a56fe0d386aae98c53da614ec3e1b63e935e4a11f0b25865b4803198f96c15b6e74d1ce2057920934b0028c88057650da052fd12dead581899486b65e0bda2bf73690eb40ad720df594b14b04558205ac3c3368bf4a2eba6cc77426e56d6f6236ffb78371a71116e50de16b03a5a035be3f461b33563bd81444b3c39e529301f831d13dc723618dffcfa2b5328df1d5fc83 0x4eb49411f1bb6267e5753307f727b4328abc0f9d4bdd2536d4850a2f362c64f32fae0c59415d1a89e875d92e2e1293deb9c90a5d62ea6ff9562d8c3a3c30c25c6e130f48812db865084b10033752cf4d11b95be2dad34426464ad7b122051fae67dc297898f10a0e6547faf2fb4bf189088e5f3a8de4d479b1991dc461da7f3897278e32d73682562112c1d5fc60c6c7c08eb618fc118a81f0963acea56875fd8e0e5774b590063023075277d3a9bf27ddafc0691ced64cd436235535aae51ab2a7d6a2d8aa92bbefbf25dbb6ef665249592676c72b86dbeea0d16a0aac4 _ prime_9307e7a7618ea9 (by decide +kernel)
  have prime_46a3ce465d3483 : Nat.Prime 0x33a44f4f28823b03c25d177d8cbebeedb9a4fa2ba5132d2f710bd1249cf581e056b8f48b5c529209c65595f8c03a6a6cc99455ca8c9aad2babd08667b0de26551df37c2f413a40d0e27fd5ead3dd2690d132a79aa94836c5c6048b81e008e5d6bded564ccbeff99ebca09c5a951843bd7a7122350102625fd0f9d1546647f9766583e003e250a3b3c9ee4005d1e77e65722c1284cacbceb1987dff86642ebbd5566c029faf0c9c44d3a7ccebd99def2e1e5f2f006890e5e90c1199f0f652757ae3188bf59f0ce1255e0cddd8639e11e4306df1995647fd8c60af287ec0f67db :=
    Hex.ECPP.compact_sound _ 0x33a44f4f28823b03c25d177d8cbebeedb9a4fa2ba5132d2f710bd1249cf581e056b8f48b5c529209c65595f8c03a6a6cc99455ca8c9aad2babd08667b0de26551df37c2f413a40d0e27fd5ead3dd2690d132a79aa94836c5c6048b81e008e5d6bded564ccbeff99ebca09c5a951843bd7a7122350102625fd0f9d1546647f9766583e003e250a3b3c9ee4005d1e77e65722c1284cacbceb1987dff86642ebbd5566c029faf0c9c44d3a7ccebd99def2e1e5f2f006890e5e90c1199f0f652757ae3188bf59f0ce1255e0cddd8639e11e4306df1995647fd8c60af287e8fb0438
      0xfbf2fc6896fa8f95476943ce0a2eecff678c4b9d9d36e99773f5e65b29e4e4b3d617b940fb543c27e68b60a21be7f3c58b6ae8af024b62c50461b01136d0e964700c9cb701ca37b018895e3ef61b0403e2068a1c51c7cb48464c747243c7ba239f67623fb10792ee3e74149ed7a952533d654d994b3507da09feb3647e503d081126dffcd9dac00e26b60f37703129b0d61afab5dc76126b5dc2eabb45f946d84a0912c2a6cf9278f8e0bfad5148ec72a0caf80cb70329e3332b2bf98525db925345a7bba5e54e504fbce4861d43ee879567116b0b476cc2dbbe620ca0fbbb 0x332644d08e9dcd0c922e1f921d892b0e2fd07166fde769f1728930f446746ff31c76b533c78718b2d5ce563f718cd980ddb3639eb6003387816035462c28629d22799f4f1e9b5b98e9c0c63c28aaa5195fdeabc9a461a31c6c481c35d7071c553633e5a777d6d584a5f880730a03c38ec20ab07ed4bded0e71b631696fae76c04c67b0e0119e417042814c543e06eb84cd803053460bdb68cf99e1b853e34684e5c88bec8b9a27aed99e20feae37354a084cbc26a6b734c9e5ca9da6b17f2a30c6b5957710024a6f8fba698dfbc4ddeabb7cb03966585abd357956a73d0e9a7 _ prime_e0dfd5ca71d341 (by decide +kernel)
  have prime_4cc9b9edcf9061 : Nat.Prime 0x4c92c796230e88eafe38c8dc8abfcc3f0cf4aaf5629c1c4b6eb9d97f24c0deb9697057ec3bb95a76906874f8380e357c5cc4ea9ac5bbcde7758aa0417f8398f569852a56da68510fd6c0036a47267026e9b79cdfff5fa728a2b90eec1c7e2f3c9b9b037044395d3382fc4636495eeae793710331f113232f041a9cc3b2dab86abd32cbcc1b0915f39d09bd7ce7fb0284cddc9eaad3061c54a239b0aa8bbaf7c741a305d1e335bbab9f4b8915a6fb35f3c030a84960255f1572769db4ce883eb7d2d402d4ff0424484b4f169ce42a9fde7ad119c65c5b92926d6192c3b79285a70acce4dfddff :=
    Hex.ECPP.compact_sound _ 0x308afae1b6002ca86eb023b66e871795ef479b94957a78a1bd8141b20a78deb69da80bde91c5d5996c53897d1f7cce027a3bf76bece9baba2b0d99069d981faea5e4e76d69bf56e8db1ee67c30db28976a7728e11177012afb4f0b5539cc5af53ec68b473e12b98429d916a691ebb31c4ee72a5b4b75e5003fa882c2546c08eb7add0caf5269ff8bc4f8cd09463bd4146ea9da41b42f0ddf1a8586e098f605d66a62ee097ec8206eaf64a80e5fa095f7a80a5fa2cccaf9efbf8919a7ce41b517b3d571a1be6a8f7e30473480ec4dfa240445ac9e0bfd17f6c563eb8cf933fb689e1b0f5e8100
      0x12f8a17fa3b864f444efd111030e0c9ad3cf0a438bd067a098075617884eff94c33da7103deb61f4aab7183e65906ff4ae6e82644386ab3c110453130aa04b66d7b1942c25438573d06f87889471210c189b9d1418dcb11c5ef32f8ae72cfef3d0420c55065aa6d8d0df66b526529e7e799e73a26e9c21727dedd13689b1ea362261f9b4faa05083acb03edf6bca3236a1e1f2e030934cb770a43f1d2efd3dc4ee847a9e4acba9fe56354bbbb36046c9b7b240f9d96c8d6cb13408c0be8632a8b903f1707cdbf1953ea9d25e53196c1b74bfb6b3df5dc257294925f14ff8ad472a140406be3e 0x40502ff170d8aab77f1c703aa9b8e87b0430706319c56de78f933893ff19db6ea8cb6a04588f5a07f641c0fbd6a3bea7a3ded587063d403101100aef6fd09de3cede86d042c99fe5defe3122416742669e679b571106b8db8489d91e2291743763926003290cfce16eb75e6dcbdccd15caa1a74649a74bc6ee1e08c0345d0b7ffeb71a2fbe6fa42df7b98c264d323efbbd14da07107cf7a8dd281f7d8e7b98f50644d3be8f6d89d0991bf4d4b2157e357e0e934c331ba44f162138af3e24abee2f1ea95871efcad019e12cd9fda32bb213fd13c2ec4618d609439b82678872ba87e13543fe3 _ prime_46a3ce465d3483 (by decide +kernel)
  have prime_43a5f9d95699d6 : Nat.Prime 0x839c858de1328df2c2b972c76a75b452f403ff69810ea6231969033841bc4bd0230e7632be6e703e1b0e54efe7d711b1591cfaf6c763255425203a66bfffa8003d3d3beafef433a26347f4316d13d4d943435a6fe5ff46caef263e7ee627a4733002e8f283113fe35e38a69d436d75a483314cdd19523d740f328e1a55e19d1101311a27ebbe8f97fa67ad605e34a80a587b458aacddf129586abf4781fe82bc5b0c249f74aa0c5ad8db5afff1d0b31f4a4767f0e76f890f8d4230648637fa6492b701e829237e235e358a509cb37364366832d9258ab32d006fc6b8a7bda0da2322ceca31a681eda001 :=
    Hex.ECPP.compact_sound _ 0x839c858de1328df2c2b972c76a75b452f403ff69810ea6231969033841bc4bd0230e7632be6e703e1b0e54efe7d711b1591cfaf6c763255425203a66bfffa8003d3d3beafef433a26347f4316d13d4d943435a6fe5ff46caef263e7ee627a4733002e8f283113fe35e38a69d436d75a483314cdd19523d740f328e1a55e19d1101311a27ebbe8f97fa67ad605e34a80a587b458aacddf129586abf4781fe82bc5b0c249f74aa0c5ad8db5afff1d0b31f4a4767f0e76f890f8d4230648637fa6492b701e829237e235e358a509cb37364366832d9258ab32d006fc6b8a7bda0da2322ceca31a67ed93c5e
      0x47a872bae9335b7f65a145a6d3ba4c2ab328e8beaa84dfaf6e317a1913ef7f82e064b3c1edc3b45662e28fca3fe069ff0952da6fcb6d56bcfd8b5c8a72ce9122a94f2bc128a74627c47b41e18db31cf02f2acf236b3fed0f7f03e62086fdb6f3856b56d15816016e5ffa87c2e9fd9be2788a8205a8eecc49244a4fc6f06b8c866d2451ec62f769c6e01b6d8f51c77463d6cc54b7f71e173bd114dcfe4edd6c3504cea1a7aee368d7c09d848b811cdf1707022dd72cc30588df29ace1ff74e6b1c1bd7522eb18d76a11f06457b20b20dee949a7e0273812c34b3f8dd7ed23f463d2bf24943df100e1c49c 0x95664e557c87bfb77936273ef5ba1b42971d8f04267acdffad1896862b0d247879af64399dd9a11a20933d4e1d44212d375cbffd4afa31ff29a09107b6534e3d409f7d5a0dacc4303754c359cdd826e70e1a418c08d2486fb60a1f2732198752e45ad5a18b3e1f5dda60f1c8fb3eb9ba2b3e24e0d4447652827524d2e139f29f7893958c18c2e1dab5213e47b969e73921a112e680860be4d1e1dd1afbbfbe49be06c5d57ee0d9d46189cc95dd59d5b6f94ae58cf42ad5d93054da29ac5ed4073a3ef5f3e605be2fcb24517a3b71a698f73000c61b857f0a4b358d069063e370f145460827f36d16dfb _ prime_4cc9b9edcf9061 (by decide +kernel)
  exact ⟨prime_594f5c0b8e7a6a, prime_7c52a0c68ff90c, prime_2834aad10961d9, prime_43a5f9d95699d6⟩

open OMA.S_oeis_a051179 (a)

private theorem prefix_product (n : ℕ) :
    a n = ∏ j ∈ Finset.range n, Nat.fermatNumber j := by
  rw [Nat.prod_fermatNumber, Nat.fermatNumber, a]
  omega

private theorem factor_from_prefix {n p : ℕ} (hp : p ∈ (a n).primeFactors) :
    ∃ j < n, p ∣ Nat.fermatNumber j := by
  have h := Nat.mem_primeFactors.mp hp
  have hd : p ∣ ∏ j ∈ Finset.range n, Nat.fermatNumber j := by
    rw [← prefix_product]
    exact h.2.1
  obtain ⟨j, hj, hd⟩ := (h.1.prime.dvd_finsetProd_iff Nat.fermatNumber).mp hd
  exact ⟨j, Finset.mem_range.mp hj, hd⟩

private theorem next_factor_mem {m q : ℕ} (hq : q.Prime)
    (hd : q ∣ Nat.fermatNumber m) : q ∈ (a (m + 1)).primeFactors := by
  apply Nat.mem_primeFactors.mpr
  refine ⟨hq, ?_, ?_⟩
  · rw [prefix_product, Finset.prod_range_succ]
    exact dvd_mul_of_dvd_right hd _
  · rw [prefix_product, Nat.prod_fermatNumber]
    have := Nat.three_le_fermatNumber (m + 1)
    omega


private theorem next_record {n q : ℕ} (hn : 0 < n)
    (prime : q.Prime) (divides : q ∣ Nat.fermatNumber n)
    (record : Nat.fermatNumber (n-1) < q) :
    ∃ r ∈ (a (n+1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < r := by
  refine ⟨q, next_factor_mem prime divides, ?_⟩
  intro p hp
  obtain ⟨j, hj, hd⟩ := factor_from_prefix hp
  exact lt_of_le_of_lt ((Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 3) (Nat.three_le_fermatNumber j)) hd).trans
    (Nat.fermatNumber_mono (by omega : j ≤ n-1))) record
end FermatPrefix

open FermatPrefix in
theorem OMA.solution : OMA.R_oeis_a051179_R2.H1 := by
  intro n lo hi
  obtain ⟨prime_594f5c0b8e7a6a, prime_7c52a0c68ff90c, prime_2834aad10961d9, prime_43a5f9d95699d6⟩ := certifiedFactors
  have cases : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact next_record (by decide) prime_594f5c0b8e7a6a (by decide +kernel) (by decide +kernel)
  · exact next_record (by decide) prime_7c52a0c68ff90c (by decide +kernel) (by decide +kernel)
  · exact next_record (by decide) prime_2834aad10961d9 (by decide +kernel) (by decide +kernel)
  · exact next_record (by decide) prime_43a5f9d95699d6 (by decide +kernel) (by decide +kernel)
