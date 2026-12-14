import OMAReductions.R_OeisA117545_conjecture_R1_H1_R1

-- Step OeisA117545.conjecture.R1.H1.R1.H1: hypothesis H1 of reduction OeisA117545.conjecture.R1.H1.R1
-- Credit: @noaholland
--
-- This step follows at once from OeisA117545.conjecture.R1.H1,
-- already proved by @Kay0k1 (proofs/OeisA117545.conjecture.R1.H1.lean).
-- Everything before the final theorem is that proof, copied unchanged except that its last theorem is
-- renamed OMAParent.parentSolution (credit @Kay0k1 and the sources it names). Only the final
-- theorem is new.

/-!
The witness indices are from the A117545 b-file. Kernel evaluation checks
each cyclotomic value using the product identity over the divisors, and
checks its primality certificate. The Lucas verifier is adapted from
@ehsanmok, and the elliptic verifier from the A072849 proof and
Kim Morrison's hex-ecpp. Copyright (c) 2026 Lean FRO, LLC.
The upstream license appears at the end of this file.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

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
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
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

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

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
  replayBits n a b q Q (bitLength q) .infinity inverses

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
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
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
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (witnesses : List Nat)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) witnesses = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  letI : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  letI := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP

namespace Pratt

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

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2+1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2+1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

end Pratt
namespace CyclotomicPrimeCheck

private def lcmTree : Nat → Nat → Nat
  | 0, s => s
  | d+1, s => Nat.lcm (lcmTree d s) (lcmTree d (s+2^d))

private theorem lcmTree_dvd (d s n : Nat) (hl : s ≤ n) (hh : n < s+2^d) :
    n ∣ lcmTree d s := by
  induction d generalizing s with
  | zero =>
    have he : n=s := by simp only [pow_zero] at hh; omega
    subst n
    exact dvd_rfl
  | succ d ih =>
    rw [lcmTree]
    by_cases h : n<s+2^d
    · exact (ih s hl h).trans (Nat.dvd_lcm_left ..)
    · apply (ih (s+2^d) (by omega) ?_).trans (Nat.dvd_lcm_right ..)
      rw [pow_succ] at hh
      omega

private def common : Nat := 0x1094414ed827f923201e433cf44b3f27fe7f593c0ffea385ac9db3d2c5e6a5841129f383697633df2e501fa6178da8bc84e55e7c52d621ab3ef84fbba452f0911f20ef1640945c763f89aa3bb8a433fe19411050c3b3702bc3aebdf5ea6d1b3464e8325dd983c33bdab618f0702839b2a11e1c503626fdb7425179097c459f88d499ae41781fe2fc118bf5663c0145b3c268178b628ecbd6d256d57a6ff66756dac1a9a9542864374199cc8d96092d3f070a153bfba280c1ff5c32dc13181c9996aaf10c8843687226f275c85457f4a8a5952f973ad380c92462faec931daeaf7f391a7e4e540713661b22fa9482011830a0d6d679050bc7c42f67ee702d9b7a339ba28c207939635340e0ee4e80a44191622e0254391d24593f6438f83e853b518f788f7782d302c2adec86e875748c6b2254c5cbdc807e346e91226d7e1985cfdff8052d2f20aa00992b6f5ef5aae5c43345fa71872ec7d67f940b8d3dbdd958909ac6a72c092aad671bb7df6742267ed5feaa1133be0c6c631665e3251991d66706c9230915eb6a9553a108b49c1a44dedd50841d5800909e3e7fb57d7336d3fa00d777337e75b16cc5ee5ffb04caebaeeeeb4bf06b31edea5f7f666fb017dff86837c6ff2cc6b16988da65dc0944c2f8b8412199b484c6ad6629798549af72b59b7717b8fb943b04dee5701ec6bce52011deee1f83422e066a82d008203bf7c8b2d99b56cdb69a74598ce27dfeebeed72632769291d3d87eb871ce29ac2abe006656ebde044421c81d25f409fe7828fa712c9d5cb366a4aa4b18853684dc8951c78fa7f1a7eac7f0500bcb9cc3c5300a27d58e845fdcb1dfbc14c1fe96170f811d2f59a6452c9b0e3d06f27c6b5bb68eae8687986005267e3fd57a9949d1cefa2684561410b22bcaa2675c87c53de23048ab5a83439dad22d98f40f58e024528db2e25702dcd378bea3ad34a5e76160e52fa497ee7d05335a15ea54d4d8595d029415d0429d351cb6bb4d00dac0ffd70d72fe494f431c2e3f3bdc7c466bcddf1af94bca8ca406c1f100870d1f33d8bea034131cdee3c8350a5b59812f4c5b7f67d4086d8e313616099ece3dfd17790a0a449baa7f11a627233c653aead83bd4ae6df68c08a335dc6f748c956afd60b21da5a9b689ffb57fee14b30923b1a6490261f3214f9d46f96641e686eccaaa0906e400f80905fd0c8937e56c7865bb032ad4236950e00e49df13e49d7a7e0a65341ca9aa37c075011cf250c6d1e7fb71575823aa1a2ae30a2969b7792fe77f051a281f42c4521e91bbd7a8711de4d71e2b940779879bc820d9771febb64108a9e65874327c25e3cb5fe1fb700749359ba770874b338ba8cdcbd8bc455b22c986de81b07a0822ad6e444cc0df6d0ea7d6d8d30745063eb223abfa3bbf917e85b2bf591f769fb53201e9c7069d88df95841e6d8ee67bbb557e30da88847707c5f42d17b3a7bc8c9fc949cf49c6795e68b5a478f12e923218098a6dcce910a248827264d240b24d08ce9cdb395184eca107b7e7718962709e5ad2b92cda7f3e9a8ddc9f8c918b8a5e6165d355e8e9c0ceff3d97ea8e4cb03008f71e67c36a345fe6b4f2784a61f64b89fa40fd2193c3fab992cc88dfd9a7088d6501dc9897f9f3ccfad4e3c253ea2a2675ccff8c6390ecbd38f4889f5a2f1e4454e94af0434ff5fab4a077b3120924d482d1f2f0e336a3bcc00929b60de60937cca787421c95d9ae76c41ef159204ecf9fdcec2f30f06a41aca2c5fcce2e3d0c7dd9161b3df0b34377fce129d75e39b1fd1e40b92feebd426df7f0240c9a473536f787d460201dec7c7f42489f451ae1d357f715e886dfc3b17ff110ba3c5345e4fcbd66fe5dfb6129662564814fca9e910537955bf402f113f8548fe7e373f2dcbeaef3bd4e787d5fd4e4c5be487c5ff87e55a2eb41aeb94aa096e8d055fc258e9a963ed90d0bea89cd6ac082eec41541c4786bf941bb1c87e3b82c6879ef23d70ea599fe5addc7991c972a4e3f08881414a854f7e8cef7c264256d4c1653198970c5c6f55a6161c67aab4d6cae0aa84262680926db58df0d4227952716a4eea0efb450596482da591e39daeba573afeb5b5186d8ea02757f0b77ac16172460c00a4cb87b0ccb27dafd69cadcf16d1fd9ba32732d68169584ff6784dd029457bfd87cb9cae5e567ce30cc8e1ac64df3bb06a5fa47dd528d241de934ab1319910688bca2b06135bb46bad012a0afa0d75e6df6e683f6365065227efa5c0b3aa034ec69d8ddda518eb560e23787ae2b3d53f9705e6d9a90e6a5ae483523ba98cb5743fdab8045319a42878d2090606c643b93c2479f786620a86007f136bdbcde46a9d18882e0956ea56e101b6ecf9774501b17a1d73e5973c326388a1dea89bb9775eca3132e1eacf31e0c704f81dbf9c63138e0afb8d66b34e099affaba85e18f95449549d51227040adbc0aea7da6f8cf2fad9bd8de099cde4612e311bd88dc79d3ed56643eee5b5a6c0902a2f93d8eb5e45ed79e2508bbb54c62e9d463c380a30d654c9f723ebd5f1b8441d11925ab7c3f3d7e7a48c78e6ac5af00f827a08088162c43119cac069c53c79137141c95b3de92c0721ac6a88fae47f1a7ab58094b2bbaf2bc40c7e29daf7850dde425511cfffb59afa545836e37e0eb0ebd105edcc29249169d2e83cee318225347dc8f4f42934388074eedb6323b990f5cb55776c2bdddfa702e9ca42cb20be1ed32baa1d6e1cade3cda187cade3b5d686d59db07ad75bcefbc82e30be6cca467ec7291a39fcb2e2fd8b0232bebbcc92eebb0d7c543bd22a9af4807dc20c9387f33e0b161b83644e18dcf38b98fe103c7bb87721b86164eaeef1f32c7b8c5ff823464ad91fad62f8c9e82a955888ecd860098c133c099515ef1429232f94e25e6512deded6043c1720e4c6c5d5aea65cd3e764ac6ef9b4ccda87ab9f1c85a59dbe0a95acdd6b2d053836be860a0f17a54ae59f68c3025357b9d5dc851f1540f7b47faeae2c8d22b5f967b17dc416ef24cebe74e8ef0a0cb48e68dc123864cf973798e8e7e714e90390062e0ae38ca2d873ab74fb4656e60d67902698ee0570d3072a29a398f63ad4cea193876f67fa09e2df388964cd757da9e876aee33024a98cec33a9d88831d0d7d7496fd1cc6c86eec1f96bc3a0f228c059d7405719f6b9091b276478ff00721f18588011558946e0a3b250a45a5ecaf24a1fd9e8cd743400a91fcb92297485d48beed0623c268e2b21085450b121eac2c7165663bc728c209db5c5cda792eca084a2a9d1a2eab043909c454c1a1283b80eb9af8f23255c1d1ccdf813aa15c87dc83941f7f812085b744752907b413931cee654d58ccc22b6799f0ecc57d5c3d8b4f9fff2e7763c23442b48d4a72d07b1aed7b74e6acd77421be63fe0a4c8ae1d07977b257ea164db09a717e03ab536da37edc8fa6c3b1201ccfe2097fc48e6c1a402af5288a9335b0a6814ae308f02b5ced9e32be78e77346001b71313738f7e46206d591d2304b195dd32ee51ab7acc03ffba1d387de19539e33b1389e3c72925c32df0c1685928b1ba6ba9e030870c317b10dafba9c7a5bebaa9b9b5e4a2e1830fec795a05eeb686804e461676c997580cb4591a9b15ff58a3e5b0d404ef3ed1b8ba1cdc293e363dcdbdae5ed463a3a85fc2c597ed18e639a463984db476d68833cf095c01d0ed8eec3790756dfce13229857efdb04bb5aabd983ad6f0cbee5b231e1f03b232ad1bb038e33d453800ad4cf717f22c8ef8dd8fafe52c8a278502e1f0b4af2e3de7d6e2e073be0132b97c0a58f0a76ad62353e6627800389fbe39cde85ca6b075940983f81cd5568511fc5864a5866850f4f596166983a51d1cdc0a40149a5a5bd242cf9008905206a8005ed030d0e1086d30fab6fec8e0cc43f892a4ff81863b300f777d249947f3a1099f2068e5043c0c101bae74c9970e08a94a8e2df86613ed4e5afc32007aaf85c27a0d888c055490f501114a5d6a714caddd482d73b7aea3c0ef37b82601e5461156c4d284101d4310ff78624a8445a647f9c475cce8cd3abb7d6f591defccdc23b3c3e3d23f719c70db405ac06fa2c16b25d94b822630277ff7faa4c0efdc2ff21a0674856a6621b6d5185b382495a69e88a9835d3c2e95beabe38624d062bc013d1b89d67a9ade700aa2457c3a2e5d9a2c7262dc47d37d49fd2c9c1350986b1c58b3b61c6ea82132a0f78f8e485aa26c8891ce3f5c014a140f9e95f268eeeda0ff48584dcb8d38de7acb4b339752026afda70a13a81c40df5cd1f54bcb0c8201c4bd926cdb7b31ed3fe806b6abb1c9d6940d732f997f3d44e03145b126d47a229ec6820e6a5153fca1e677f18534384a87cad435319a9cd6f19df894ae2cbef5d762f9c66e0cbcceee1f737d55e3b1229ed2be74783be9b44cede079727f4fe701fdecd229d723f44b7a625e6cdd3165cc372376abceaf0b8caf0b59739d50ac071f5a630cb885af9e788a8e460366890b5cb0ee8629e2feb2453f4ee99390ea07f6562b346efdb9d631a0412b38f52929c37d01da06504fd061d8c0f5a760a03813cebcb32bbc99b27f8814907c874c5aa86d54ec407f865cfaa334f9c4fb7698ce36c44c926a417ea8d37669c19427a1e47bfc60b95f7ffefc5d751c6e5d63ddc2e1653dbccb6b76c34aaea85cbea9863186054d4c706d6d6b4081cd9fb9efcef5035da60dbe9e05f6443cb89bc0140b11f0ec6631a24198cbf787a3c87099c5cfb7734b1728889d530fb4ae2376b5b3b7f18598d76dc9c6d532a820e5aeaac6f4eeddaea9e3c595f1cc8de9d6a48f65466ebac6bb01dc091979e3cdb10cb561f1c042b8b187021a0e08fc593ef8bb43706afabb48f8639becb4ff6f56ed0e11137d987730945d1bb9c79a8c28eadf9889ff2b8f2f586c4bce339196b1286e96350ba09ffa6aececcbe710afe5aeab11d69e567ef3066f2a041cd8520f3df46f23b5656fbbcd36360adf6f310083612485d90c2bcafe6d1f0b12625ad1bd42fb5d250c4debf951cbf45604975dd1ce6b97f00ec73f8db202fea2cbd84c8adbb006f815603ddad30794b31ff429af6a7b234fca3be01fa15d1ca7b602df0d9bb72de60fca03498966d5fb88a9afb74e902e5440636167cb9fffed1e2447f976d881dea6c3593e8687681294479761faadb7063df8231ed2457d94c07d16cd8b453da0269a792691312aa587ad2144ce12a3b9e77c7a92cbfeb9fab0b32bbaf7a798439422a97d057960cada1c0833f1ff8b3bca317584c5ffb3bc75ed603fc9451ddb0728ed4458e7cf1881f23d07175a458a7aee312878da1b1bb9ebcc2a96c61f31b40137a762d56e6021b950409dde9cd37c5298dcf36b6ce934593bf61105868b037e1cd6d43e6d2443e4a531069d7b493111386bf64c0f6e4ceab878b35cd8b225eb1216a85ac1301c7956977edfeffac1ca3a459a4724dd83dac8b39e35e0deb7d34166ad439f582351ad6911c7e31298916fe625df9bb009d261a034af32f6256250cce46fbfc333083ea9cd97b4a8e5c57c0a588aa4c46c62f7372693966638983631dfcd3d93bd2a151b6d0374a33f834ab60b0a7fcbd778b1467c36e3d527b275e7aa39c5764a17b4f8af6e61e8356f7dd01c08aeaeef42ab2f15c5bc235663ad18e1630fc680bc1e8fb5f5f2b8a9f07e39dfacb5ce7b19f7c855bfa78a2b0a563767b96fc5aeae7cfecfe2961d31091b8d2a0132e714b0d6cb35cf898491b1fe54bdc7d105d0964f02f18452eeedc0ae2c9e4cdff235ba08e29666f808b5d4e26cbba7a82e8b596b4325400e4493f6cadc937c24dab97142e223169d5b378b7c125fc7927a72e1124c049414b5b3a5e6649942fd2234a54bb698dd46e14ca6fbf9d46214915c8663a73d5359fef76fc6b5f31dbc0f5e1cddd9874652ca0d8a79f229f08343b994058d74aed362d54d6e3d7114c8550525f12b4c26edea4aefecb26be559eb7e4c725423b0bee67983839c153c31103ae4d48b98f5f753cfa552c9a8a59c5401a5a8d10f093212632803c70b34c56ba19935d931a2b5ef4839bb963d3d4da6b62f127001c403590798e25e0a738756041ce32ffa6cb9807c6ee9e6055bd8120b7a15da0930c8cec668d0364bd52b06ff01897e6db54e07e2d84deb9699799e5f19c65d9c2d9452fd767b355caa3705e85c17498b128d23ba3330dac4d88555f30ad45c5316c0fdf83a008ba417cd2ad270a351357ae619c51f22ffd34add56cec64d73d6aea58ca2596e4fc475efd0e3ec9e329ee857b78bf28c625071fcbaccc42f00138bda9159a20a7bc97825c2db7bfb2f5b96c25940ea77041f516245f51bb145e48e679efd59433877f6bf368a8cdda6d6b7997348be95b9b40b754e35a2d86e7873aad14944344d8c112af8fdc8fb714f0549b2f367e1a2f1f64f800128c37276381fb6d76d988978f3aa1efa87f4a70844d14481f027500f2e55cce2d5946009e77de10d989656926a9ca23c41e9fb4f95d6bdab8796b2cdc8ba74540f0c26385e26f63a734f34235cf885cf4d40423e80613f03cc5da0d1076eef743656c29594fb897a8a0e91a8a18d4f87a897122d2fbd8fe020af565259e57bd37a2af1e4b247946d79dc191846c8fbf719018d567fb2a4fdea577e2cc55844801185d5ef43c286dcc7f972219d9436555882322b1247aa581fc6703508a41cf3ab46c737d307b5da8bac333582abe7fccd17a076eff7b5e34cfac737eb16ede8466e232cccef912e6de970823f4410e90a20fcb3004275642aeada951362807f21f7170ee13e8deff0dc9b69b1badf5a1653167c9ab01dbdf2385fbdc8b7e4bf710670b003efba31c2bff3c29fbfbc1999a953aa1457e0e652dec83b299b1e5c4dbaf339b6f88c3abefdf4a1738fb9940fb6ef32b72dbef03cdef8e5166a1816b738619cb3d8e7dd659062a05eb0c3005399c6f30639afb62c8aeacb5b5ac10dca8369bee3958c5e4062c095a97be7436158c4ac3a75c2b798add2442ed78cc78a8689847ee1d79e3ce553f294303db4a4983a9954cffb5b3b0e24a0d6bec199f8a0ee4c2b41d9c5bdde71be217f9b1182bb5320a27aea9f448dec4b368208a1d68df0f3bc36c93d5dd4667629e3d60b08a5fac64254f1be3e3c4c91b04bcfbccf413c39bbbb838c5d4d4e9b287201dafe2ea59a4442a142922a278f78e227f2e481b6e657d99f495ff754628c8447b616576c58f888bb7267bc1a4ec2d00fb1cd0e9884b27a3f2b95f6715f160ec7eea2a7641838fecf9ebe03baaed61cca593a4556c1e9f15da1ff3da9d77582299952780b5bacc28fe1a277017bd22463e761f6152b0d78c0bb7c9bff47030bed4552ce94b428810d2e5d6a93d046f212eb62571914a699a27f8f65c90d65dbbd0e67c6fe5c6e38e0057aa35ab1ae4873d214634b071743ee63b446f119a27a6a3f8f8cb5738bbee7f4c7cf8af70f7130bf895eba7924a35fe79626961b2e3fda89d561837bf3932fa1760608c19e898a9ce216ea4721c99567bd21457abcfdd9caebc5d3d38113aba3c27540c699d7d2056c4a0a9bcf51e447fcef34d7bf32d2b7d0c9f85c90f8860a352c4287f1700e6dcf661e9fd358b3e3b695a6f72078f1534b0b82fc1e1b0174a78be62730fb4b18ced4b770f6f5081a52a53da348e83c20cfe0776623868e129572e47e8911f77b13468ebbcfe02978f3d6cc4a42e8144c6960dc596235f402fc93e4892344d34133f679ba38ac9cb3daac5306e701bd8298662b715d6a12a5301c95d4df1e95d1dd716d141efb4f74b50a2d582a7e36c3969abcd07a3cc0646d6ad83b4f1e1b620954f6c4ad8e01daf46e0b6f7dfddf78ea3a111abd50590b4e9391de37d9602af8742824108302a5db8aba3f017cd0fa34afb284da0e526469337c32d3e938d0442d6cbe540658667c738bae862c366e39211f0e931d807d770b84ab2fa8e900f63686b4096b9a9d756873c820d9643682104e7a3ebdf9857ddd2116e6e0ff06d6fb073e53b3f2bec8ed927d4ea24640fd3a203e5265da4b2298b3f5aaedad18f0716cc70e8ab9056865082402017987e4281f2ad193c1203c3d302db7be2956cd7e0f17609296fd5c93c6790d9c1678d5a6584ddfdf9dc29405ae38b82522cc40d8a483171965998dd777de83665729e3fbae3ebe3783f410cf78045886bdad757d3381c3cf3d80f9f3acd7f808351c7bf720d9e273cda55def0aed46b22123905d7b19e2ce26decb234c9973c75f6c906fa057db592a3783c10e0aa453d1d791771dc14bc7ab244469e7c6e354df48b7e8d9ce2c4b489e50c3f3e20ec7d03b83c0032b3f2f9731b2a7f02ad105de4bdb16534c3a92a0d8a2819665c74b2bfdb23a0f0b2d8350d4b95d58be9f4284893ffc2b744563eb396f72ddb46c2bafbb79c5c49010a21533f74b84ba428fcd391d9ec6286dbf92795ab4db1657112f15987358ea12c26fb15d4f6d5e36fc254806fe7751f15956b20b967ca4396bbf16cd8c004153590ab90d55fe2180d430dffe1d057bc1b51954bc9ccdc86adb5360ebc5abccc954aded9f7589ffbb7bf27874ebe2826d43c25d2e6831f7596c5cc2334112698c6e3f1a57572ebe1e591f96c9bd57b3615b16d7dd565836cdb06e347e3b6691b55ba66e6b6c445aad2384ce95dde0653a02dcc2316a6318d31e64896395ae5c68eb5344bc9eebcd09cbbb9e6cb9b60224be9ca1ea3f88130d4b363b95fd82ba789bde825867f824a88df3f538be31b7443a129b355c9f23e098d345488244edc5f3c3d93e3252fe7922345c178d8e1763176199fa64bf151a5979988e6bcde76ef6efab0f9547f06a1535c5840a0d133502361214e205b206d04a2a728b233ba5c802551c400eeaccf7d05333df0ff481a49461e36f2e4d59ccbdafdd884e360aeedb73ef76b881cdb9e472f0fa01e4e2f1fdd32beb52f2ad85235332c5869f4b2e311b507c8efa68ac9f81216fa45fbbc7ce0d89dc973678cd992c063ba9bb79c353061d36128f75cbf66fd2fcd2de12f4bfdfdf46cc09e823a0566d8baf561aeb21f62a2dad44ec5bcb1b7ba985486354abf5662c5893792477e636d336dd1f4a0133326bade90c147227494f002d4572250d17535e2367d71043c5efc33b74bd3472a32fa2659f8094cabd2e6a291f729eb6cdc7249150548f947925bb84b2ca3b0dec3bb6f56a707c84c21edce1b217fb97167a979e765085c23340db960d4d52b21d0e7ad52c42b84ec7f68d88498a6acf7b75790ff36f08118e11ac4154fe6080b6a4986f78bc6bcf65ade5829ff7e12a7d831807ce57f5bcc32781830bc43b65d3021cc5af7cba673f8569bd4145d1a50801559a7ee2ce9a42ecc76ce27e6b9a5b66becab6ea124f7ce124f70cd735d3d0d0307a23cd61db4f11248c74f997c3cf610ab550bb88c10f04b78a4e7cf4bc461d367636fe52849308a5110c924ac531a910b913634d219c6f746fbb97856c60a188b9f1ec80e3aa3fa9b688513adfdd33aea109305a0d7fb66e350aa03de6e0839fb44e942bbd2bf0417331e0498124dc2390b0a4519dbb9a36c596e29b5d39a915dd50e44d031ebefe4cd3630cb52368b5da46480e8f8a7028ea967a5a2008fa21542ba44f9a06848fb4d2405d86e168df2bb1ffe8ce63af77d192a6acb8652f3b20a87e56678b191365aa3f8a960404bb05ec1af71f09ce91216bb8b2353125271c0aa0e47bf7f6139caf935dfe87a7fb5050d96515859158119610efd6ed38d5aa19a7185b12fe1981f2c9223c6378a1125ec0d8e196be0d83463f4c73298f515d8ebaf5c39fa7e722912585aa5711a922a06bc7e3df71d0e84ca64c42434504a81ffe5ac200551b87505c688e8052b58db67b0c34a055fcc9effe0903a0ebc11683058082b64cd1de9e36aaebc6ab762fb8117614113a42a66ab7821eab4a793a6c4510c460e2bf36bd0963f2f3df29083a1168e26d3d5403fc1678e3582ed2bafb90d5a0277524fcdab70e8f61a27c4cbe6462a8e1b4b860d74d7ab6620645718a8969f8c4f7d8dcc7bd4167ec48cedf9f9aaa5b88b6663162f42230936fdb8d0d109055ab1618d0b7d15934901ed0b3db501188145bae62a9fa93bbe9cf95c2c1d4107138b30fe116fbd971bcd9a4a07c7295d5f4634bb87a9bdcdcd4d006cee0196fdc8f6b1530eabe61895097eadfabc91909b28f22a33de93515c8089769be7f972dd3483e8b55408d0dd0a05a8c4631ecf3da2e6f3371a75ad88094d163f3adbfc1f73a08fd6fc1eb1a04d714b086903104928d5096eda3be8ef64f8b2c4b2066b927868844c046791deb2873008b2beb8cf8e0c8ee433f108a424954b21a8eaa177bf8da8bace81fa48cab228ca17cdf33c842b6eb2e8ca1d0b2158cefe48a587f81c0b961d660958faab050174440efd127afc4450c4848602938d50dc07c9e47745369b1e38ff7f348b72fd5e7e6c148ffdff625dfee2a1ab7157e3cf00bb096155dec2a94daa4eac928442f63db66c29866724be10e6d412a26cb5088468cd198f7271483873e09eb17b81c4ac34110ebc11490903c50ccad6069fe3f3c1b0953dfecca82ec0f08d63a613856600b2c9a5d9264e2c9e69b3c8834888911bbf64d479f96b6a4c371dce8fc2a04db2639f8f1290834d89c37772ebc39045bec2f51e250472a7022c57dead1d780cf2666d3b0aab19904d9e60beb70c446cc62f9efc9177c05a4eba659cc039bcd1735451e6ae290a82872f261364ba3a2e392bde0ce49bbde67416985cf6f7c6d12f54e4d0d95e65ab0847575014911fdd41c4c96798e87a7f56b2aec0cc6e36be7da510981d300dce11817b31d1e9fae917b5d8b52d0fa2609af8ef55933e1878b7ad25e1636de6866c8e0587bbe03685bbb9bd027747d8eff7042c7a0d8ce944eb14f9ebdbfbf658c6fca9a270527ecb6edc1e3d9dc4d9fe2cb69173847ec4fc4645cca83215a52580ca29ab7c11b2a070cfa86f10fc83f31f5a26a7a3783fdb3d4818bae5c561f7bd80a3ca5258ee28a1a60b8f49f62f5cba62164064ead27d034212df9671600c052c25ba1e160b3e183c404f9cb48f0bdbf9ca141bc9068f24ffd1a97b46f9164e36db9b7cf2bc82ab8ec5f2e07ae1e0b53c8603dfdae0a8fd901dce658b242fa2c5947388419d12125cf314af2c8fb0313581d86e779bd35e93d87043e8785b0bea9d7e17db069026bc017ebda0fe84e4d18bead555b276ccabd532831ee6b859a1fe1aa7b6e69c1986fe9bbc9e703c6265343854264a669dd42232eafec15b563dd6fb6721a6145361ce5bd6b961456725f5964c0eb6d2cd7b25e39b083351789aa0ed4fda6ab99442eae35f28c5aa6a52fcc4045fefb05e1545206dbf1f215804a727630475cea09c6b0d36a729e8c926ef7bf72b613de6cf973707ffefa8bd12b61a7c5dc15e6665c8686e18043adb48b9a5560827864df7ba104c4bb6bb9ebf6ccb8a1445eaa7e40c9ee63a3d7cc1aca23afab4d6b2b670f906c60fd43116c1399d17afdad8fe3cd0f4ca9b8d4a8888a5c992a615c76b8b52d5c0c4aeb1a49e909a561bd25b093e74c44dea6ac45ebefb8556c193ce5605098095195c4d32887a387187b7a7cfcce0382caf086eea50161381475090ad244f4b4f174ee9e2cbed72b601f4ada179575cc18fc125ce730eb7a64903b434b090043319f7ab5d45a3065bf3b7a0f06560403e01f6a1d9d90629ee56226099d432936dfe0e0c00bd9e4aacba725b204363ba31ace60d4c4e730985bf918cdcba9e41ec7e3c9de616c9032cd71a4e90f04f36185ff6b18098e56aa5b3d6c611cd2f11c2b45893ee7e0a377509b9210f865c43d1ef75cd05580c7b30f6aff9adfd4489fbc081b491217e44dfc85409943de783ee9764bd075703954aaa7f28b41bfd052cdc3f461cd471bba26b37585d79b5acab9e89774b0748be6e9861dc9f04947f07740a90cc6a92ac69e73e018581ba241c27e520c51d4f058fb0427ca558b5be01a9a08e9d15f95ceb80863c973f290a3138139be56d87b075feddb9746f611198b1f11afc9664880ec2879a45a974047afbe34c0b782ebb5b7486521d443b6d10238651d5ac74a63be653c8fe753b361cb2cd4ccf9e00cb1f225a41aa107f53495013a79002f8e3ba6c685a2251ec6eed42eacdbea6f844d5d8d166a2dfcf9e6d5a2ef08c083692eba1ca7e8c4cc5acf895ebfbfc8b877a139d23c889d716696904d92890b44aa799c9d01afa105c04ad50a6d4e426332195d3a9a88d00e8c45b18089f16f244ec8de1d73adc1276ed222fed62cf4e6fcdd5d7ae35c3ad0461a8e723ded4c8af69fa36f795619d829f14971a052a41e06ca4cec591f1dd37ae404b7dcd4fe5bb569db6c75031760fd67931a3afb82982bb98d1d886e483ccc2176d50d9c5a9393815b531a69916595fabf097632bd3993b45cdfd4bf8e0b4139730684fee0b2a6d654802b9f40d62aca045ca06134a8f6b8e7a2934a4855385f230a32aea89dbacda3a7019630e4f18000d760dcb0355ded99400b828ef97b865a567260e29cd97640002228a04cae90e3993456f887ab66a762854876bf659b5ebfb7e26cab7a5bebea12c715de6eac82722b4bcbc3574f5992bc683844c9b3d39a60d812318154dc8f34b46cc3b41dbfb4b4b1d62d46879a738442a6739145b916c2fe3cd57f7c126112bb55db908fe46bb62945bccddad056ccd12e7c7d77e51551264b44126d4b29a0ba497e38521f729b48d33a971af6234c87b874500985678b14b06cd63814c5495d1b4acc5726e79798749fc0c67725a7a7b173e191aea93602dd2b95d0ff562cb297757640330c12ce73a14dde11d5a2d21db86a80f915037456964b77845f562aa2fb0205bfff5a59f4d1f2c46fb2f27096e3f78d0de15620135f21f553ae6681df1f4a1ca8371c5ee4a241a4196d660e31fc2fdc5032e9800c4d37214d391092dfd7695a487a3ea478d7135ba6c8705f30654c03b96553cd23f3403b0ee352f178f028cb433eeb701fda69d5537fa3e539e94952169afb9b0d1ebd615ea6d36b1b671e7a8cfad368a5f196802190a82ffee6870ac0fc7d356af0c2279a83a15c63358a566b287a9337da458cd3a94510b056090f1428981b021b2c52ef3ec2fb453b185df85ad5cdfe37531a8d61bee3df8fe5260ae50d685039c96a640e931c70648312731408d1d5d4eb00049af8c7c2fcce72c1c14329c335b611b177aeba0accb5fada532b3cd7f1803f55da1c5ca40fb65fde0cc9fe53300e2169f226bcdf53a000676ed2316f08bd43df55d138a0d824ab3ac5cfd9d22543442764ef1d37f68317b9daf9b24f5d8513004cbc15a37aff449067c8ff4ffd09755675f97ee7319b0624fdb1e8ee03c2d9745eaf7c6e4c189b921f0af0734c2af821f9c9c79295ee386923cd8577a67e691a08e71b2449f1c2fc1ab344ebe888c853fa8984bd4bf8312b3a94a0e6f35e211d4fc8267e142f913e914692a11faa96f9702e81c23e503400668085a34a1ff6bcdfcadcc36a612cbe7ec14477b0956b8141433440d58ce9873bb3763468d2752d9dd2777f76c9015fc6a9ec0f16cde91216983ca6251eb99a96cb93faa7b8d34319d5caa9d8bd1eb8ead1976751834ecf4f500899312b425e86ade3764df8ee3161c58cace1c76a8a02d74335de921e1aa4b4ec7d2d6dac59a104ac59701d8abae2433abeea3a7c2c946d70cd4f25f7f64628bf8ffd06ac711b6c0eb9386f6b5c5438c743bb54a426d6a9d2d317c95ca6ee3817ce0eb65b7ed8652b9ff27e40fe7149057db963694323312a6cd982e64a1976a0d2c408c5de2df4bd8c0a4d393aafda7b7e3c93eae4e67e12400a38426b39976234c957aecfc21f69af87e433145b15acd738865920a25c9f3c1c0bc0e59645c47a6a0c1b1eb482d6181f3d87839952e47685fda33ca6f25f369f984bb402863437872dd266efb3112c922ed7bfc2a3a51f6664ce434eca8764c50b67d2f7b24e5e44ee4ac8e910ee44229251092a84ca8d1e89b3000bce949554aae77f4a1b0f0a6a515430053e9d73e7541ecac028f9073e450c09b192d9ce419a6b8f21fcbb82a4aece5d4edc8dff3ff8aa51aa7875576a953e78e49a744bcf8525c52e219f7e14cd8c6bc4cb70af1d3a5c177aaaa2f05f165c00cd8ef5ad52bc8ffb29eecaf42c7b0a7f53b8eeb650470caf7352f1bcc25d212c3193c5a501bfe6ee7fbe31c4a9853886da69f9fa8ae6f13fdf8fe27d8bdead3e8a9df9d3323b4c30a7dd6785add1065afda2431dddef3b7bda9318c3657773d97c367708311116b26ca9943ba1128873e87ca2d6031bb479b0c9021161194801863afaef98a81b227d1722a089255862a7b0b3b0479bf70fbb6e199fb8932aba190476c58d79eae4fdcd6453803118ea8356259a6a0cf41f6ac6e486b1404d3243fade1c9fecbc2752eb75d3ea90ac5cdf9288827a33b06ff1d27cba81c725211c84cfce515618ec6e87cf1a63ff7f7116bdfc2bb52938cda5a856dddb22bdf73a0e10ea21daa998eb54d527e5c4f95811132a60496e56e9064611c198ed7be515654a7c39a429ee6788bf64c11f0844c38a51ff6256acba10c5e98aeb2f0d764142cef4e5e9070622315bbbf6bba331f3843376d8e09290fd0702d5bbf2d1b11d177331ff26d5360022d356cbbf4176ceb1c9b6b1b01889b8e80539610186ef7444bb1873e217f44688f7a685ccf6902369914e31ef7345ef48434cd5f51684fe8f074be0094541481df68674201f3f71b157a57a067b4604423a5f59e1c272e9ea0da17085d87948d3ddd0b3e3cd9cb3e3f91029a695a624e4f7d6dc7aed221c0ddf897e96cbbc9db68324f74209ec61309be526e1422217b0a8abf76761bd0fa914a673bacb04a83e460caa251c92368da0cc895096b1aa40611358195a73e4a8adc4f65db49f29d350eeeba9d319eddc89217393a9e7fed7a22a1a8a9d1d23964ae6994110f0b1d60acf6c185d8ca7e03c4b7301e57e952f835b8819f8a8f55f881a19a48837899b1e9c2e53db1e7c7bad7fea03ed693b18a99564d3a52334b6af485ba39fc52333e765332d141b927384aa131d75ab0382fd6f0923329d856405efeccf4b9e2ca2b7fc5419071fea4038bca488752520bed425e692da2ffe0a810be72ed0198168ab5f655271bbbb92f2c88917c0fb1a5eb9829cb8a63e47f64d4c8f7cd38b5572ee07d523404bc220ba3cdf0c556e88b63f01b2947e6d6cab330ae9057f4523c4de1674519b4a735c6bf146dda3eeb57bdacf73d7ec54fdf92cb27950481c86dc68740d3ad1fc7a5671e12e2756f04f7fbf37b3d5c41a1628b1751d7fb1cc7317166ae1f4eb131b78ebcecd98ebf4f30aa1eeafa06c88ece32178a45e82f3f4e5259c30e908473a86285a4d955fd2986d47243f8e1f3d1d217a473615ef5d37cbe5fe3b2a89f0292f2ce2b6ae92a96dcdd1414363f5556f7e155f96e5063e8dfaec23220556bb0a9e9717429667da7075545419e0cb9a6bc01a3d388735c406733c95af035e1e045934d51de0d3f31d31a5485d19aed13cf83fec7f939571f496d4305a8afcccd7568c3a1fceb64525a617f32d3e9ddf3f60fb8645b797a756b611a709dcd3bff7e1dc48f1fa4c4977bdce30db6e4eeba64f479d07681066ab19d5c321613a4e98f7a8f535826f322daccf877509c353c4c82be93f0233b6dd891a33823dc0fa39df54ec70654f3e04dab9c2118f02bf14abd22ac3e2f1b9934479c7c889cc6cf652fcbf3c1578df01f8ff813dc0d6b01c359a4087125e8562dd0e82b21fec350be76f1fa3630c9fad32046cdf00faa1c1398d5fe37dcd54ad0db739a3cfbdd6acbe0b861318c9dbb2cbc78814e9b4e00684b82cf743f9720de8f3e1920593dd12d6625cb3045289eff382b4ebbfb22923245f3a7c4a3385da33c6da7b314d19ffb3aec5b5e1e8c53f748654f43ef629322ad64f3a637d8f520fa6bd69cc9f7b26e7289fab03f716a9d7e350ed2b2356b321baa6691b4b7c113601627fd610c8311987127eff14f0666e036c1ab847ffa41eb74f5ddf055703c13ddd813864342ac76d6a00bf56471b91fd5385ae2f54efbfc54440a316fec102681593a0b50c71161da4f0104f44ecde303ea01b23ef6079e67d0f33c9cd6d17ea948f59a31c4e40ab649006526fd268b47c611cb55b7ef7705978d6699ca9b79f8bec585ec504b8197feda1f2020e0fb98bfdea2fc02ddf5935bf9aa331ad5fdbd98753e078a82d05fcc199400746a1e2b275274001ca6c9f64bab9246c49e3a7adb516cead51271919301025a653352d760a175811dedc12a8e1e75e41403895ae2e7d0ef604b85d93a5044e9757f8784d27844f8d20bc89310386a80417f640e8a191eedc73cc852050c2893e22ee559d60a0e091699d1f34add36f36962dafd3d17ebc991aa288eeba478b0ad2f5c14fb6d527736481c9f9f26a0d69219d0285b58e94d51b2c1f755c39f0c89fcab922ae4349e229c3c963ac67a0f22d99f1a738604036d1d4e086946d24998dd86e2535b5bcd40e6a5790cbd8d71c61158c08ebf2dc42f0f5841da196d48dc8e4bda989eb5f8b199416cb828d1b7931bb0ea3f0000
set_option maxRecDepth 4000 in
private def common_cert : PLift (common = lcmTree 16 1) := ⟨by decide +kernel⟩

private def common256 : Nat := 0x7199517ad55ab8e6c471d107bcd3305f56b7f6e299f8b7570c646756fcb051558e3430a5b3eef622ac3c1d93300
private def common256Checked : PLift (common256 = lcmTree 8 1) := ⟨by decide +kernel⟩

private def smallOK (p : Nat) : Bool :=
  if p<257 then decide p.Prime else if p<65537 then Nat.gcd common256 p == 1
  else decide (p<2^32 ∧ Nat.gcd common p=1)

private lemma smallOK_sound {p : Nat} (h : smallOK p = true) : p.Prime := by
  unfold smallOK at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · rename_i hmid
    have hg := beq_iff_eq.mp h
    by_contra hn
    have hf := Nat.minFac_prime (by omega : p ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have hsmall : p.minFac < 257 := by
      by_contra! hc
      have larger := Nat.pow_le_pow_left hc 2
      norm_num at larger
      omega
    have hd : p.minFac ∣ common256 := by
      rw [common256Checked.down]
      exact lcmTree_dvd 8 1 _ hf.pos (by omega)
    have := Nat.dvd_gcd hd (Nat.minFac_dvd p)
    rw [hg, Nat.dvd_one] at this
    exact hf.ne_one this
  · rename_i hbig
    obtain ⟨hu,hg⟩ := of_decide_eq_true h
    by_contra hn
    have hf := Nat.minFac_prime (by omega : p ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have hsmall : p.minFac < 65537 := by
      by_contra! hc
      have larger := Nat.pow_le_pow_left hc 2
      norm_num at larger
      omega
    have hd : p.minFac ∣ common := by
      rw [common_cert.down]
      exact lcmTree_dvd 16 1 _ hf.pos (by omega)
    have := Nat.dvd_gcd hd (Nat.minFac_dvd p)
    rw [hg, Nat.dvd_one] at this
    exact hf.ne_one this

private def getNat (w : Nat) : Nat × Nat :=
  let bytes := w%256
  ((w >>> 8) % 2^(8*bytes), w >>> (8+8*bytes))

private def pairs (read : Nat → Option (Nat × Nat)) : Nat → Nat → Option (List (Nat × Nat) × Nat)
  | 0,w => some ([],w)
  | k+1,w => do
    let (p,t) ← read w
    let (ps,u) ← pairs read k (t >>> 8)
    return ((p,t%256)::ps,u)

private lemma pairs_sound {read : Nat → Option (Nat × Nat)}
    (ok : ∀ {w p t}, read w = some (p,t) → p.Prime)
    {k w L u} (h : pairs read k w = some (L,u)) : ∀ z ∈ L, z.1.Prime := by
  induction k generalizing w L u with
  | zero => simp [pairs] at h; simp [h.1]
  | succ k ih =>
    cases hr : read w with
    | none => simp [pairs,hr] at h
    | some v =>
      obtain ⟨p,t⟩ := v
      cases ht : pairs read k (t >>> 8) with
      | none => simp [pairs,hr,ht] at h
      | some vv =>
        obtain ⟨ls,uu⟩ := vv
        simp [pairs,hr,ht] at h
        intro z hz
        rw [← h.1] at hz
        rcases List.mem_cons.mp hz with rfl|hs
        · exact ok hr
        · exact ih ht z hs

private def inv (x n : Nat) : Nat := (Nat.gcdA x n % (n : Int)).toNat

private structure Jac where
  x : Nat
  y : Nat
  z : Nat

private def jsub (n a b : Nat) : Nat := if b ≤ a then a-b else a+n-b

private def jdouble (n a : Nat) (P : Jac) (h : Hex.ECPP.Hints.Trail) : Jac × Hex.ECPP.Hints.Trail :=
  if P.z = 0 ∨ P.y = 0 then (⟨0,1,0⟩,h) else
  let z2 := P.z*P.z%n
  let z3 := z2*P.z%n
  let A := P.x*P.x%n
  let B := P.y*P.y%n
  let C := B*B%n
  let D := 4*P.x*B%n
  let E := (3*A+a*z2*z2)%n
  let X := jsub n (E*E%n) (2*D%n)
  let Y := jsub n (E*jsub n D X%n) (8*C%n)
  let Z := 2*P.y*P.z%n
  (⟨X,Y,Z⟩,h.record n ⟨2*P.y%n,z3⟩)

private def jmixed (n a x y : Nat) (P : Jac) (h : Hex.ECPP.Hints.Trail) : Jac × Hex.ECPP.Hints.Trail :=
  if P.z = 0 then (⟨x,y,1⟩,h) else
  let z2 := P.z*P.z%n
  let z3 := z2*P.z%n
  let U := x*z2%n
  let S := y*z3%n
  let dx := jsub n U P.x
  if dx = 0 then
    if (P.y+S)%n=0 then (⟨0,1,0⟩,h) else jdouble n a P h
  else
    let dy := jsub n S P.y
    let dx2 := dx*dx%n
    let dx3 := dx2*dx%n
    let V := P.x*dx2%n
    let X := jsub n (jsub n (dy*dy%n) dx3) (2*V%n)
    let Y := jsub n (dy*jsub n V X%n) (P.y*dx3%n)
    (⟨X,Y,P.z*dx%n⟩,h.record n ⟨dx,z2⟩)

private def jloop (n a q x y : Nat) : Nat → Jac → Hex.ECPP.Hints.Trail → Hex.ECPP.Hints.Trail
  | 0,_,t => t
  | k+1,P,h =>
    let (D,h) := jdouble n a P h
    let (S,h) := if q.testBit k then jmixed n a x y D h else (D,h)
    jloop n a q x y k S h

private def jhints (n a q x y hint : Nat) : List Nat :=
  let h := jloop n a q x y (q.log2+1) ⟨0,1,0⟩ ⟨1,[]⟩
  Hex.ECPP.Hints.recover n hint h.steps

private def ecCheck (n a x y q hint : Nat) : Bool :=
  let b := Hex.ECPP.modSub n (y*y) (x*x*x+a*x)
  let D := 4*a*a*a+27*b*b
  decide (3 < n ∧ (n%6=1 ∨ n%6=5) ∧ D.Coprime n ∧ 2*n.sqrt+1<q) &&
    Hex.ECPP.onCurve n a b x y &&
    Hex.ECPP.replayDone n a b q (.affine x y) (jhints n a q x y hint)

private lemma ec_sound {n a x y q hint : Nat} (hq : q.Prime) (h : ecCheck n a x y q hint = true) : n.Prime := by
  simp only [ecCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime h.1.1.2.2.1 (by have := h.1.1.1; omega)
  exact Hex.ECPP.elementary_prime_step _ hq h.1.1.1 h.1.1.2.1 h.1.2 hu h.1.1.2.2.2 h.2

private structure ECRow where
  n : Nat
  a : Nat
  x : Nat
  y : Nat
  q : Nat
  hint : Nat

private def ecRow : Nat → ECRow
  | 0 => ⟨0x1d942e1b88a16e60fa15d8c281c29715a8925a3c4a2ae66f3d,0x0,0x1752be398352a6593eb32522bab676781937823f889f594cbb,0xcab7a1b3a4cab9ecae5b806272807016e6c41fcb61ea5cb0c,0x10d0e61b7ee3c078999fefaab0c12b00fe8c87a3,0x1448f58c699f1443fe5bf29c4214bc9bdcde8ab2b7da6d826e⟩
  | 1 => ⟨0x2da3a3247bd1154fa1dfb5741f0d958c10b5dd9906e9bdbf3baf,0x99790c350f10f698ba5e393598310b344e25607ec543ceea132,0xa4d6d141143429d3a142cc4ff643e0a6fab2de9391181b54763,0x2355bff74941d8fde96ff0f58754136d79516ef679bc1afd0778,0x1d942e1b88a16e60fa15d8c281c29715a8925a3c4a2ae66f3d,0x256cc2a5254107b89a8c5d89a29c6722e4645c6b6c9539d81b0c⟩
  | 2 => ⟨0x2807ab301e94e495c5aa0ec47c65e11d99fdb98aa05b2eb42c95c6abf1,0x0,0x9ed0f27b71f6e4a4ad215d3bc55b31b04e35f9f6bd68b44f66d2f70b8,0x720739b2ec36e78ccc2f145da9a06b0cfd9bfa55e1aac74ad33bd0e10,0x2da3a3247bd1154fa1dfb5741f0d958c10b5dd9906e9bdbf3baf,0x1c86dd05c1a2458d1d0ef3f8cbefb019e10569a635f6381153f0fa5d0⟩
  | 3 => ⟨0x28e04ca0541f844dc7082090234d2ddcc5f723521d7d2ddca7d2677ab2c0c3fb,0x28e04ca0541f844dc7082090234d2ddcc5f723521d7d2ddca7d2677aa9c7e3fb,0x1784701970bc9f2edc5b5f4c7d3a066a556fb3753c1aaef6c5c334488994aabc,0x10d31b5742e5e461d78af7dd51d2d03eb27ec7d2318a5634cdf13c5126254cf1,0x2807ab301e94e495c5aa0ec47c65e11d99fdb98aa05b2eb42c95c6abf1,0x1441b08e9f9ec39a53ed4bb5e3fcb9d0036da0995a4420e56bac24732f316462⟩
  | 4 => ⟨0x146123f40730de944ef4fb4c1cb9a0978c2168db7901b603ae6958570d4b921ac153,0x146123f40730de944ef4fb4c1cb9a0978c2168db7901b603ae6958570d4b8921e153,0x616c13ce67c98774839ba0ed2da7dd0d2a5b70d1acd5d2fb2a51da794b5b9a9a093,0x41d72cfd75405df4bb227d97939c95bf051940f99772fe189525e4f3e9b277eeb24,0x28e04ca0541f844dc7082090234d2ddcc5f723521d7d2ddca7d2677ab2c0c3fb,0x10867df364f2b8b819caf3645cffcac47585e228154739f5909e514a5197f93be65d⟩
  | 5 => ⟨0xb2594d802a9e3121b02bf6e44ab28fe3c0990761fe5bf11dd88fb43df4c3146d5f3ee983,0x0,0x16bc0a33e6210006822d0df7bc85f5e1e092888eeff181af8130d4428522c9c17b751f62,0x522233e23e1e245af51a4542f54038e43870a2d48ac59c535df16011fded8cd64395b2b6,0x146123f40730de944ef4fb4c1cb9a0978c2168db7901b603ae6958570d4b921ac153,0xa196d60fd4f140588c5ec1b4d0f0bfb86dee2e93f4d939adfa4976e6592c00d0e90c32b4⟩
  | 6 => ⟨0x2d854f83c1025fc92157925977f7e72f592947d1490ae262c01eda0f35d492212af74efa7875357,0x2d854f83c1025fc92157925977f7e72f592947d1490ae262c01eda0f35d3b5e52b82715d9e75357,0xaeee983c037f9901438bd3dc31caecddd49178c7c2f3b4b54af7e4d2d82c2602adc604868840b1,0x245e20c410cb97f2a01df57ce854530fe71181920f53baf24bf3184ba7d457cf867005902b3b279,0xb2594d802a9e3121b02bf6e44ab28fe3c0990761fe5bf11dd88fb43df4c3146d5f3ee983,0x1d695d35f8d6381049873abca11b7d8b9a12390fc46dce34f460020d68657d35e660c2a1ed8ac26⟩
  | 7 => ⟨0xa6f6d173309beadbcd08752cf87447c3098f36b9312701afe19e54490a350e23e241dff20af9323430537b,0xf54183b18527ff2c174d039dc6f69753ac07dd84279fde9a349fe1b4257fae3beb77ba11abf297d0a1eab,0x39086fefa04b0c8f38e6712c17527a8eac3a96db1ab9c4b1fd39614fc3cfdf6563ad1a2c89d682717e5dd2,0x520d5dc0efc848cf9b07310504e50b71427dbe060850414a0121ca50cb3e99ae3d8380ee1e94481cecae8e,0x2d854f83c1025fc92157925977f7e72f592947d1490ae262c01eda0f35d492212af74efa7875357,0x314a31648d29f2bf33d14dc6f55079374bc07b4e097022edde1ec7888ff7494560604dd633e358a669e8a0⟩
  | 8 => ⟨0x4169ba323ec710a2fb8fbe1790dc33fc4bbe79ad6c68d9649c3211d1759b6bf66b590ad3350e465088490d7dc7df1,0x1b5e46b359e524a496a2888f88233b76c0f8355e0365b0c8b08605e9126e59473c2e6a43e484f3de7f68823ae7c0c,0x28d74b5bb23542cbc3c11c4d90fbf65bf7282ef4261a0696c0def81d3fcb66759df2bfd72d94cdbb8332e18143a55,0x3b582a121209c74a7412787bfe613d93f03648d23d6a25501ea235e85b62f6733b918ac514011ff78a4f8f66a8a14,0xa6f6d173309beadbcd08752cf87447c3098f36b9312701afe19e54490a350e23e241dff20af9323430537b,0x29adf128bb20a96fd8c4cfc7bc7be54d23cdffd2a7ab01a7bace440d353aabdb07a100d2504c2321a97eaca45e28a⟩
  | 9 => ⟨0x1000fffffefff000001000fffffefff000001000fffffeffefff000001000fffffefff000001000fffffefff000001001,0x426bbc871a784b1cbe4370dd5e6fbf4d83f62d2b79d9430197099b620a7d1029a18660e7f9bc46f601baa945e42294dd,0x7ce2ca08bf3c30bde01705eba4a8879b8a70f15c831631a0877994112b7ae712a4c7dfb2996310437845c70258ebea8e,0xf27c38dce7c5900e1706a3f5a579c5c59b728d3a642b16a7ebf9d8e6fdeee034be205c8f5d8a998516fc05eb5d079a27,0x4169ba323ec710a2fb8fbe1790dc33fc4bbe79ad6c68d9649c3211d1759b6bf66b590ad3350e465088490d7dc7df1,0x887f977a51bdb8adf7623cb51a4267a0c6ea1bbd3170584e4c5f66bfe2e62cdbd01ed809cece03d9a29d4ff4de5d41f1⟩
  | 10 => ⟨0x185ae570d25cbd8e250a9b70bdfa5f0af7b6cd04bcdb4d371,0x0,0x9c6bb44180f6092eaa5fa43b9a5d22b3aafa65bb469a45a6,0x3e853b938c4bb55c93f1fac1bcfd2af3c3bf0c1f7063b363,0x197c06dcff0f65fdfe02aec2866a9d91910c1,0xffa10c3a75d5b5b0db1239bc9d956ea44eb61c0eb4ad0927⟩
  | 11 => ⟨0x42201a4aeeeae07a881e23371ee02d66f18113324809c462362e11c61f,0x0,0x1d4d8b7bb3345cb8287286d279006025c03675e418da55b6083649b840,0x28e16651fe456e8d8c9c7ec21968e3d5b3bcf6f647203115023b18d2b7,0x185ae570d25cbd8e250a9b70bdfa5f0af7b6cd04bcdb4d371,0x21b95aa72e190b0f4634b2ca86ad253fb1b07d1dffe6b3b5c8d7a4805a⟩
  | 12 => ⟨0x1d458de75af2d737d9452bc064ab5ff38f4b931203ba9157328d8b38745ae9e990b,0x0,0x134f8d3ecfcdf703b26416105d3f51c1e88f1d9bc8a0b85a059ad72ae064d97d991,0x195b28c6d09f042012343eccdd626b5e4af85ea4fd4744c5c897d022ec6bc2e050f,0x42201a4aeeeae07a881e23371ee02d66f18113324809c462362e11c61f,0x190171dba7417001fab40c2b16bd8122436800fef969017b8374f69088ddb26383a⟩
  | 13 => ⟨0x1cdb3f63134fff718b4b620cc985bb1723554f27601c896324fd3e0d0ab64f2fc932203da6c5f1,0x1cdb3f63134fff718b4b620cc985bb1723554f27601c896324fd3e0d0ab64f2fc9322034ade5f1,0x132f269e5cfb459ea03adb629428e93c478b4c0b1b3d45964a7c3085626375b2d00c7c6597f1f7,0x8bd7c67b00c88c269cd91226cbe78b8435a970accb50339e5229179bba09e838c67d461042b4f,0x1d458de75af2d737d9452bc064ab5ff38f4b931203ba9157328d8b38745ae9e990b,0x1849b1a783b1b7e4412e2fb5579023e3204a4a070e5a1572d846929d5bcaeeec42e8afda2019d0⟩
  | 14 => ⟨0x54b2735ceabb0716cb639b562f0b29ba5a552df358998f9,0x615c86e833b197ce8a234580f131b95848abf3ccd1e755,0x167bb4f41f02baa5e56ec33a45c1575d31f2c48dbe82160,0x79381f995c894eb6ec14fafb70bb2500981d3948e7d1a6,0x13c4972cecb12ca6bb68373af86079a7cef4f66b1,0x49617df83bbc70500b0254314f0a196eca7f2628b917600⟩
  | 15 => ⟨0x27badd8802626b6239f7e53d126f35f189051f3482562c171a86f,0x27badd8802626b6239f7e53d126f35f189051f3482562be5d44cc,0xbd547b7dbb64c1b21775fcc326dc7695b6d02ff657c8b61e8af7,0x22cfc260f011da4a08d0be2339eca15faa47c4d42269c7208b1f3,0x54b2735ceabb0716cb639b562f0b29ba5a552df358998f9,0x99d77e94fd9a1d4e6f06f72bffe460158ab10eee477c3333ef5b⟩
  | 16 => ⟨0x1fc418a2824cf2cacb1d2ec03efab9760153668a2371a0919d32fdbce281,0x0,0x6942e69d30a8891a6af4dec9d15a3b7972f5e1975813ad976b841a14702,0x1d543ce18d3d3923302defd0a1d0dbd631740235dc3c4a0831a518c18d79,0x27badd8802626b6239f7e53d126f35f189051f3482562c171a86f,0x1742dd0af8398e49c6116af8af3a96ac9a5a4af70e03eddb4892bf95a05c⟩
  | 17 => ⟨0x81edfb5321478a326d0f6c2bdb4d4dfe8a38fbb4d8d72b0183fa3661ae5a217a50e9f,0x0,0x73d4bc4675a9a7b558f70236b13acb04bd22e98a139cce852844c7897d0f7179d7db2,0x9eefe6a7aaa382e9bc5ca9df3607df10d89d69d9603e767dc8b73b835814d50fa2be,0x1fc418a2824cf2cacb1d2ec03efab9760153668a2371a0919d32fdbce281,0x5f418878723ad473fb5c72fee6acc65d12693744298368554ccaba88a6deb75ef12fd⟩
  | 18 => ⟨0x54da9b925a4be890ce998274e4488c5fabe5ecdf1828bd142da8c58dbd5e6402927a4a2f,0x54da9b925a4be890ce998274e4488c5fabe5ecdf1828bd142da8b7c9fd671628c4da4a2f,0x4a54fc3194ab8cc8c29e3089540ec6690eab6feaf25544155ac83723bb4dc8b56e4734ad,0x465b12334cb6908adb3fd3dbdba2993e17865e94a94d99b72e2325363bfabecad85b16a7,0x81edfb5321478a326d0f6c2bdb4d4dfe8a38fbb4d8d72b0183fa3661ae5a217a50e9f,0x36a20487c3859ec069633da508354a1e2e8c6dbee5dde7fea96c43a2d2d7cdf62fd5364e⟩
  | 19 => ⟨0xb3c60abed18928876731f16af3b6aeaea67809a3a210e55b3f9e8dfd34e875e5ee2747bf4e7bd49433,0xb3c60abed18928876731f16af3b6aeaea67809a3a210e55b3f9e8dfd34e875e5ee2747bd2aaa749433,0xae6dba6877b73a8773ef5c6379dfd3317f99b4213848b16d18b0678c5f2167fa95f9aa14539f134927,0x78ca57da862b002c5346a8c3df692ca90d3e5db4509af94303719c8de02004a14f8586c6358771da3b,0x54da9b925a4be890ce998274e4488c5fabe5ecdf1828bd142da8c58dbd5e6402927a4a2f,0xa28047b6e2b138e65229a71116e6417de9ab73c6335146cec527950d7dc7023edaf97b42272788c496⟩
  | 20 => ⟨0x72b70977c959260cd478c65959d3b1d7e6554a92ddf086d012b8033e5758644e866c39e960050bcba11a2113269,0x0,0x26342bf10f79666ff595e3d7abc9bfc52edc9dfc5d888bbfd5c41bd5e21c9f1af362b7ab2bf925f0133a8c09ebd,0x5ea6b135dda42966b4f18515dd6c7493ed57e5be9de37cf2ed7eca97079557cc74d16a0296b475e7b6719842d8,0xb3c60abed18928876731f16af3b6aeaea67809a3a210e55b3f9e8dfd34e875e5ee2747bf4e7bd49433,0x362d8224629a330438d766265dcf604d755482b232cf47dfa960c060d9dcf45e932c5b7a7fa45096cb39b3d4180⟩
  | 21 => ⟨0x417f033dca57783c8ea21ffaa91c60dbb0f9f9c0ae0b553f87a4cd89ac46b389f76594f0d8a0b0b4dda5be1060c3f04e21,0x0,0x59d2aec59430f71781a45c891a10290bc2cb6dd72fcee19ec63d5bf34d6786ca22a66de7660928f3e6f9ed3711d482f66,0x2d9f3c939b4ac328c85220ed3bb1837f4e7f1b90a38165fb7ab599fa2a07f62b9d765f38d615c923d7011e8f6e9d95d5ea,0x72b70977c959260cd478c65959d3b1d7e6554a92ddf086d012b8033e5758644e866c39e960050bcba11a2113269,0x2c6a40bcbf53a37a8a2bbeac28ab6fd29782a9019001091d3027329142484fb1403176f5d11ad67da0c56040ef5d9b9d80⟩
  | 22 => ⟨0x7653f75b220f06b967afe6c65a85c4fce73b9db69a6f7983463f3e39ff93341a853bb5ff623ab372ea34fe6249a6b03607457,0x7653f75b220f06b967afe6c65a85c4fce73b9db69a6f7983463f3e39ff93341a853bb5ff623ab372ea34fe6249a6b004c10b4,0x6b6ee6f2bc24d69b5dedc2c67fe5cc9f41cdc00ca037b03e1188f59fff17289f4667589186b868aea7515a80cc93b5a3f0f70,0x8c048a6ee9df53fb25c81059fa5da793b58cda70b5116116f0623c805fee3d0706c590263d928eae6bb90920808899abb6a4,0x417f033dca57783c8ea21ffaa91c60dbb0f9f9c0ae0b553f87a4cd89ac46b389f76594f0d8a0b0b4dda5be1060c3f04e21,0x5c86a9e31600e87c8e7f2e0aeed738e336753c991c2f2ff2200dd71d9a425717d763bd7876a6bcaff42a37f0320fb9a60cf1f⟩
  | 23 => ⟨0x40664d46a78e8d111e742e19728abf38834a0462fe578cf247d6945c55b28f2d88aa36af5cdaae16d6016512bad2ee590a9d6d6899,0x0,0x2f6d5f2903c533a9c0d095f0daac755978e1888c9f1cda77991b42467b9908793d0871f97202b5721c408ca00a9a275fe39d1c7cf0,0x396694f99b2a3d07be8d013f0f58d89b8bda30a9d4640fa8aa84f882629654a0af3ed6d2cd7cc080da1e6a972d7eb6bb98117193ee,0x7653f75b220f06b967afe6c65a85c4fce73b9db69a6f7983463f3e39ff93341a853bb5ff623ab372ea34fe6249a6b03607457,0x402c9f50fac7f4f9fe108dff15c2d38e4254d8f7082fdec44470ada705bdcfc3489a034c47df8e237a009fa510b83b052e34c8c5e3⟩
  | 24 => ⟨0x2201ee4528d6d12da98fdfd77ffc6b348cf1f273a4733c2a2615daf348fd7e62bb5fb4a38de14921e76bb893395b018ae3f3ac549eb35c495,0x0,0x9eff7c700735a8bd07d9001a3752393b7dc09d69276469a03d703d3501a8b075fa771f56b5376f4a6433075b48260e5f9e637700640ecb13,0x2058d367cbad5b4d9001fa12c5047d406ba5897eee857dda2849340994302ebe710cf5f7e518097a2c36b0f3bd854540072539916fd38a53d,0x40664d46a78e8d111e742e19728abf38834a0462fe578cf247d6945c55b28f2d88aa36af5cdaae16d6016512bad2ee590a9d6d6899,0x1eafeda8f09d89d3d37e66c9154bad428830f56a27ac39caa7726997772eb58272e5fb69023517501960ea5a491819f69b45eac8125010638⟩
  | 25 => ⟨0x5755094c267237c8cd12730abeb1cda6417b4b692cedd51f1531dbf706c5e5a08269cb0272674bb527e2033844dcf73a1e73eaab3d85688dfe2b5,0x4d159a8875159a0f19ff7ed2f439ade32fc9541b1006d3b1503c6952b4990fade1d9b1e21b7bc571319d45557091c7916238c410ac236ce74a5ee,0x283513ecd36788f2cbcfb968e4a12c687337659bb18836e8c222d5814a71d212a1208e6511f3e56567d1d1f9e4f0672c7a21fe4980777227b010c,0xfe7fc51ce466766719ebcf8c6ad29460a386e6e18cf02ad77ed54e793fd4fb4aad6f0e4963f8020a41c2e41a5de2a26e8ec335e2677d9fe8bf28,0x2201ee4528d6d12da98fdfd77ffc6b348cf1f273a4733c2a2615daf348fd7e62bb5fb4a38de14921e76bb893395b018ae3f3ac549eb35c495,0x4cc229b4fa57d5e13d85412cb0c2a049375333ff979f39ee8d80dab2b14dcffad5accdbea7d4280f4d85a498e38586d9fb7ab012d6b901ebf37d7⟩
  | 26 => ⟨0x875b10b1abc9a83a9f0a99687219dbb71f06f9eb502212d00d81937f21ca031c07f9b770c0f04f719a41c5f4c1e34ffe34e4017ff7fac21e1cd56bdab5,0x1cfdfa188e0fec04d855736c84c8a58bac95b0bf9ed9fc3b24396237e740eb6d11b4f06e78d786146ce0cf1fcffebece8fc07e4cf789d78b0c259508d0,0x302cf3dcb4a36517a561e0dc7d76919219552a1320c3e0cf05994090859f5dc62ff4a82af21638a49df41baabb4d5e8e987b2f55fc5f43feb70bf72584,0x42b9b4037911ed232aa1318e9c7fc4583f027fb220dfb8a6668749f7373302364deeec04e2fc11eb74f33e9d31807edb9fb1f64e1928d106fb265e7d86,0x5755094c267237c8cd12730abeb1cda6417b4b692cedd51f1531dbf706c5e5a08269cb0272674bb527e2033844dcf73a1e73eaab3d85688dfe2b5,0x80fc315249baff08bc746a09b4d7c088d4c45b6f3a5e329405de639a44cfb181259b3282ca7ec68533758f175641d9118ad49115ce685faaeb36133a77⟩
  | 27 => ⟨0xaab48cc1ea159c7ba01f24fb278a36b94579c824dae1868998185ad859c8c5abd50f644a0e4662975ddb14c1e770172646e5adcd52652e5d894443c64c1cd4b8f,0xaab48cc1ea159c7ba01f24fb278a36b94579c824dae1868998185ad859c8c5abd50f644a0e4662975ddb14c1e770172646e5adcd52652d814d44cee8af42d4b8f,0x2b34833d8ce415a08de02940f71ac7a3b5c6c83c4c8a34e9956fd6031da799911d82237030279110fae30664c96664381291c66d22fab1ce732db9e0494a61fb0,0x66cc8108e3d0b42dfd6378223fba75547dace89d22e01feacb4d98443aa87891d953414f926ccd3aa85922cb3ad63ddf2e43cf9d9e3dd6469d5a21fa6b0be2bca,0x875b10b1abc9a83a9f0a99687219dbb71f06f9eb502212d00d81937f21ca031c07f9b770c0f04f719a41c5f4c1e34ffe34e4017ff7fac21e1cd56bdab5,0x10e7ffccc6d55b0b17075fc7aeadf89c2a624ce8a2dd0e556ee5562a6ec0ea5790e1fc64c701af070f9b42ebcec8740726b833439b3500fdf3f40b1280dc77ecb⟩
  | 28 => ⟨0xc19df42cbc3823fc4ac030f16b98f781db24f45094346be3ed20bd1690045882c6156d8adc5c3eefe881cc6899253232a217e645db689673c1b1fea6b5aad1ae777a1f7d,0x917146221c877f8b0da449d4535a14b18fb9a1ffcede121bc8e3bb964e475b8cb1a811e6b31fef41660dc931d938ab134c9638c6e94256cc00793326a143ac19c1577279,0x476e42f9c4cae5d7db12d6f1f76a4189f7f7051a8c01419dff22571f06bfedc5becaafc51dd3b9b789cd1a32691f937f90f65bd0db99fda6cf8d3803e3e6b589dc873cad,0x4f9f91f01a3d578f72013ea8c1d1be114f6f9b65e7946195b4ca3191a6baef5e2d78c137be0a5830e8d385a1b35fdacaffd6a1f2ff8b6a53dbfda72bebb8d9fa9930cdb8,0xaab48cc1ea159c7ba01f24fb278a36b94579c824dae1868998185ad859c8c5abd50f644a0e4662975ddb14c1e770172646e5adcd52652e5d894443c64c1cd4b8f,0x6c1fc038f96a76bb6efa2602c686a0439ec38a1a6c468b183934cfaadf6d24fc454d2cc18dc1f1649c73e000259f2269b2ce6a641bd0a27967f779646c42f481a870eb77⟩
  | 29 => ⟨0xc1ce5ba9c767320549d2e0fda7f3ddbfbb9bbd8da85978fee61c0545d5a85998e6c6f13add0fbe9e1f14bd33642e4087ec3b520ce291a34bd6aa603658787be309d07dd7c0f,0xc1ce5ba9c767320549d2e0fda7f3ddbfbb9bbd8da85978fee61c0545d5a85998e6c6f13add0fbe9e1f14bd33642e4087ec3b520ce291a34bd6aa603658767276e4128dd7c0f,0x3879d78bd1f144321dff7e3c1edb1a829b03a5b19652596031479e8a48be5223a7c12ff4114a73b2ea7d4f652eb591b7fbb9c482af040113734fe0b333ec534d436055e0139,0x3895bc11a8f4acdc97b3738c4fd77f69ffda884012a628efd85c79d3c0c2dc6f5f427dd5fb30b120f1a4d2b79f89e2759a0d33341fbb209e435f205dbbddf42ecf0f2435387,0xc19df42cbc3823fc4ac030f16b98f781db24f45094346be3ed20bd1690045882c6156d8adc5c3eefe881cc6899253232a217e645db689673c1b1fea6b5aad1ae777a1f7d,0x6889fdbd8f4dc97bc853a7d97fe72494d8ec50ea96bb41b7b3e796a98024e79172239afbf2a1ac9c4a175ac82b572cbc0f4038394439ce44eba5c93523cb5e07efdbe06d3a⟩
  | 30 => ⟨0x1c6b8f1be2d9c46733b717926f59fa3e13b28cd730da6096d241b6f7915683254493b76fd09ea4cb7794eaf5f6c8ecd507cb7e25c0d148ff408f68fc6b4aa06e5a9505d43dce9e757,0x1c6b8f1be2d9c46733b717926f59fa3e13b28cd730da6096d241b6f7915683254493b76fd09ea4cb7794eaf5f6c8ecd507cb7e25c0d148ff408f68fc6b4aa06e5a9505d43d9d583b4,0x32b95800e6e52a5613d12630a7c8250ed64ceaed797a62edc5531ba2f8d57527742060ff849cd610aac9e4cb7f1afa0d5f82cac71f2498bd0b4be1d09fde6f50631dfdcd4f52b440,0x1b08b8ee3bb1890049473cb5432611c00e75eba9be3cd65498c249cf69d9e3c9c910eec3fde5d0b78eda6fcb50519cf434cce6d565a58c8b37fcd27d8b981c75faebdbb48ffb18e2c,0xc1ce5ba9c767320549d2e0fda7f3ddbfbb9bbd8da85978fee61c0545d5a85998e6c6f13add0fbe9e1f14bd33642e4087ec3b520ce291a34bd6aa603658787be309d07dd7c0f,0x61998c8b2dafe42ea9dc22b971d68f82d72ca2da156240f2c66c679b85357be9ad7c85ebff73c9363639b2a6bbcff45547ec36086f96b3f5983bcee281f75206b3ebadcd53bd32d2⟩
  | 31 => ⟨0x80dbcdc537f5ce78cc82ce6879cfbe9525df36845008a2a0d520e44d4c80786f2186a15e815c4390fbc260bd9c92719451bcb1fa720e9f7a457ac371b4f81e963d7dbd3f5ed18175995fb,0x80dbcdc537f5ce78cc82ce6879cfbe9525df36845008a2a0d520e44d4c80786f2186a15e815c4390fbc260bd9c92719451bcb1fa720e9f7a457ac371b4f81e963d7dbd3f5ed1814453258,0x2a1c2710596a24612884fc81eccf868d5601de80cff278174c28a1256d66146e5f1a012089c83eef4f7aff0c8e37f080cc4b88c589ff14746c7e99c20279f585ae80c783f41b5188ab8ad,0x73de0ce9f6a3009487458f7450921ecd5b080751600088b3c8f927b98fc937f11531219d6afec91dc12b35da461041f1fd96a374cf7b3ccc800e771f284e3a0da90cee6dad3f11bf6130b,0x1c6b8f1be2d9c46733b717926f59fa3e13b28cd730da6096d241b6f7915683254493b76fd09ea4cb7794eaf5f6c8ecd507cb7e25c0d148ff408f68fc6b4aa06e5a9505d43dce9e757,0x6ad71f782142ab77c5395c4ed914fe3a843f444aca18bf289ed0da20cc822dd00b7030c7dc75aed505c54b03f8da86125055415134d4a4e1d1a0b01c4b16dadcf9b3a0a553a6a5e09703a⟩
  | 32 => ⟨0xdb7def6b0db8b772c02149ed4a201ef0ca738e5d097d05b20d552b2eb38c5039a218feb5800f0bdad657977a01da89bbf39905adf0018bef7200ea3edc6b6d507301c3aa8e5d455ed940e9a14d9786c5,0x0,0xabb10555dfca569665c7868a07447152b051702f4b086c4471257889100a9090ac8cf84fa09cc265a7066fe74867d146693c13ceff48e6add00b689d697831e7d1d38ed068acbd5784cc975942e737de,0xbc480a9892c678b6c2d84a95b0f240d49561f3b1dcf52ddee01e9e8044d29a8258f5c2becf71caa3ad8afcec437e6f9c7e447e3c1ccfb0fa1d9bae150ac0a8c5fcc1b3fc31297d78c81ee5068328b85c,0x80dbcdc537f5ce78cc82ce6879cfbe9525df36845008a2a0d520e44d4c80786f2186a15e815c4390fbc260bd9c92719451bcb1fa720e9f7a457ac371b4f81e963d7dbd3f5ed18175995fb,0xc77c9adea54cc3230b06f07d5a5b00e9cc673f35b14b7ede798535d50a12ab14c5cae30b1912ff2df3eee1f8cebead4b3ac637e0e03a860ba3093696f6d86abe649844482c5fffc1dd77f6ae74936244⟩
  | 33 => ⟨0x3dc087490e0c61dc7f33a8b11ae089ea21505e71c38291a4953076982752417cd5a67712fdd2c9ef3570223183daf608a92cc86ee687838559ccea88c4338e8bf9d065244b87c5eb79328996df223247c6d05dd,0x3ce2f518596bf6907cea6e87d6c07ec7d3fedb8be6be9e4208c851edafe7db897e2b97d76770d38dcdddc27b0241bd6c15d979ebaff962ad397f26cda38ca3959018dce8033901a302f7b7f91b26f83e13e878,0x3af1cf9043d3391908e1096259fe6e20c47900558cd5c977dbd414d894371295947bec448b09455d44f210cf60df51850cc57322a52a2b4719ed5c34411fb4aa9f175831ea4308fd9cbd59435d78da19f0ca9bd,0x2f8b88e2cb01fc53e33b5c72dfdc2ae9ea4000c1ce4c2fd026b00dc8a6ff56bd9c014c587d88d7094dcc108e2ba1d2b4cc1aaed4f47866df6067ea74ab7eef443542359c3a5b7c03332cb392e676c05ee72c008,0xdb7def6b0db8b772c02149ed4a201ef0ca738e5d097d05b20d552b2eb38c5039a218feb5800f0bdad657977a01da89bbf39905adf0018bef7200ea3edc6b6d507301c3aa8e5d455ed940e9a14d9786c5,0xe189dd079dec97508f4cec3fd37a66c0b8c75f9cf325ec51c1fa0557bfa10670fda227793df5f942543da9f77ff2195ce242953b9184f1270fa5445cf0adb341e27229d18d1a5ebf5a63373ac931cfb844976c⟩
  | 34 => ⟨0x19e408e895f31a86bfd7f375f3360ceac9242f7d0019ee1aca69eff5169a79837c1eb974172a20d8ba3e6a148175dfcba386292984e4d5a82a9e5a59e7465e4148fe2095b6bbd0bbf7ae59e9c350e6bdcbe29a5e68c1,0x2a7e84b171a75b81505ede324d22387f040cda9c7b48e66098b830894eb93a3f5d68612eddbf15744da0c9fe4da54d668794a7e83754a2ef4433c6e1323363311a25181410ee5ebe4c8b355ecf611f92b51951c6426,0x16fc53bdb33eaf121ad8f853e022221ffdd52c0a3993a2df4b665cbe4eebe2e591cae58cc7ea38eb7931b5c07f739b509167dba5e01d3c0ccd632c1d952eb27376bb875934f6b0e1d3a7f2a565d0469707a3db346d8b,0x1179d4d360468b8a0ffd09dad0fb617519887e0a85f8823126fae49bb2f218d7b38182442b481037b2ab6a988d2ca503914701943b157390e999c4f7d2344e904c6091850d47cbe65c4edcd84d34ac625d515d58a470,0x3dc087490e0c61dc7f33a8b11ae089ea21505e71c38291a4953076982752417cd5a67712fdd2c9ef3570223183daf608a92cc86ee687838559ccea88c4338e8bf9d065244b87c5eb79328996df223247c6d05dd,0x2bcfc66b77a46070433dabe47694675536f8821fbc9e19b0286e6299c55fda5001e0773f91816dbc8dd39402e15b968ab768f124a63b3cfca6fe67adc587bbddec46e0b80065f92aa8f23a4d552cadd9de8b1ac17c7⟩
  | 35 => ⟨0x1cb9bee9798cfc9bf48f480193d36e5da84cd5c30567bb6d0ca272d73861b50307ae89c8f1ec89c0cd77ca703cc5e00d9b0461b41c962d831359201361b7a87bebbfbac6174cf11f07c49371296278f898de6c912937dea9e6bd,0x17206934d17869653e4a3f64066a261d4c4128b51d51d08a95533035df633faa598e6cb7088656a184ddfea8d97c24528a64f7e9dd5033b3ed3778557ecae4c4e2fee64f6fc1b03c866fb4f538e572fc9f89aca788723e2a842,0x16f0b7df00f8e0ff54ccbb6b641b796aef0f08ec613ec5d8cbba3ce4a66f4df32ff9c1c1942fa6b6ab2437736b7cc550b3d5dc984cf2b1790001dc5c2868287479c0a6bf50c051cd693ede830f5a8111cfccd58970710aed6f65,0x3dc31025a02d06c95555eb23f9a396533502662332f5f1da77e37d3db31d90a14ca2b011069da08aca184a036b353ca5248f6ce29420ff619f4034ad095cf13707c2458cfb05e3ec8b36026a5c344752ec25b6b2b301bcdc8c3,0x19e408e895f31a86bfd7f375f3360ceac9242f7d0019ee1aca69eff5169a79837c1eb974172a20d8ba3e6a148175dfcba386292984e4d5a82a9e5a59e7465e4148fe2095b6bbd0bbf7ae59e9c350e6bdcbe29a5e68c1,0x8941cc48ed5a246361c27674d4df21c61005a81e31f220e893ec9c6d758c488386828832053d7fc5b9b8d8d0f2cfe83a6cbb5c556f8edced36a8d438a83413567de9e2032d0509344e9b88b43bd374427989d5321ad37cf84e9⟩
  | 36 => ⟨0xefc73bf387dc5e1467bedc35644e2251b49f4f0a51ec6ce7c37be7442d39fe8f1a6ababecd055bce145a6e52ae9a893ac45794f763eaac35cf633207f3182d8664ba2d9142de1a408bf5f429d0389324ae7cbe719fc55ac91a4fa0fed55ffd,0x0,0xd6ce9d76a7072fcdedd49f2b70c7c521365d4638805d91fb3d53c9cea10b173e1fd07f9015b47859d93caf142443b8c843698b693d3c4cdc32818b60700ffb643be2422d61e368d4601e3293c123fb8edc34651735344fbbf0c86f19bc63b6,0x5e62aea03e8097824cc137f3cc08dfbff6b258abf40f08d14597585c72f4522ff54df7ee15bb915e5fbac96dcb6ad2ef0ebc3a2a693657d1ea01a321bd828300f334a7f0fe04291d0d8c1e3df4b3b8d78eda21cae7f3bde4ee3099c6d7213e,0x1cb9bee9798cfc9bf48f480193d36e5da84cd5c30567bb6d0ca272d73861b50307ae89c8f1ec89c0cd77ca703cc5e00d9b0461b41c962d831359201361b7a87bebbfbac6174cf11f07c49371296278f898de6c912937dea9e6bd,0x7724302d1580b66347378e31c1fe1a1f20559f40f34eda8156f25a759ff153889657099714ac91bc09243bac0bbec71566b9ba39be4a92b8248a6b790bb99692b0a2f409c2b179d4458a48332d9ebf1f8c5955e4a2e9913757af5c008a7aaf⟩
  | 37 => ⟨0x329406a55ea87bd84de2427343287b3d3c199aac2d47def8e33c22c8618a3bb22f9283643f3f215d784b134570d498f19ba89bf4e8628f3da8eebcd0032c312f8971f81ca92a6057042c2c0e7d6dddcf2734d8d4971130f7aba82d3b791c152f,0x18e403d661436d874a66cb463bf97b14ad6a6a4f7f7a2e770522a3e818481f8221fe43081b58ea34d494ceac52f8d857e50c298058c9ae3cd1f377f1339fcb4c9e470ca10abb807a25ea15297754166be9983aaf705ed7ea0951f816e94d9231,0x54b6fe67ab8077c121ad6965668470cf813fcda6fda5e89c19542f97d9eb3160e7d6d9c118783073ea6d90c7bbe24b2d0a38a114fe57d65b8b1bec6f966aebf1c96845495bcdeb3d7643f00ac0e6a01680d40f25795b5e430409a8cde8b9b6c,0x2aefa5d614f4898c3b9a89503bf4b497b6f0f4b32336cc9c4828c935150c8d062f1df37fb42f805ece5041697e346a5a18afc02d9d2ba8e24ccd052b74f795366079fd9acc226791f961d9d3472f1bf65e864ebce6ee3755cca90e789725d7b7,0xefc73bf387dc5e1467bedc35644e2251b49f4f0a51ec6ce7c37be7442d39fe8f1a6ababecd055bce145a6e52ae9a893ac45794f763eaac35cf633207f3182d8664ba2d9142de1a408bf5f429d0389324ae7cbe719fc55ac91a4fa0fed55ffd,0x1332ea38cc3a733dd5eb59090d6bf1b7e8080b8276a37cbbd8dd15f4f023fdba805ab80850bc512cd50165f8832742d140960c4955bbfa1c17de64a001dccb305e38c1e9a5e770123c16d10a2cfc2567be73c50d9d4b863b5071729086fb556⟩
  | 38 => ⟨0xe3e21e8260011e472c378ad0272c15847f6f76b9ec3f216079fe99717b1067db318ce86608a1df93acd1c618bae77fe5b7386f8aab72074e012fb8d2e5ade68862231016594090d4c557bad4065ba016d544d7b9caa5a51c530377ebe00e0d01ff983,0xe3e21e8260011e472c378ad0272c15847f6f76b9ec3f216079fe99717b1067db318ce86608a1df93acd1c618bae77fe5b7386f8aab72074e012fb8d2e5ade68862231016594090d4c557bad4065ba016d544d7b9caa5a51c530375e273e84f11ff983,0x66f6025b107c2d9fbb2c7c69c2ad80c0210f1477c65f752fc3cba4eb7198a9f2d63f86d087e13d837f9fd7d346880d9587bb1b928b0866f9bee85f7872220a548a08d1dbca6dbae3f9e9c61be8bc1466349a189f5e21fab3134a7f3365daa9bd6bcee,0xa5d169d1e1ee0bc9fd98b80767b95e29d4e5fc0c724334bb83fd0467cda93cc8bbcdc958df91ea17989683f9feecd4515a2b129d06c65f7b3415913a60f171295858185bc2ff207aaa477b11289c804828092b03b0f012ac0816acc80da98cba0ae5a,0x329406a55ea87bd84de2427343287b3d3c199aac2d47def8e33c22c8618a3bb22f9283643f3f215d784b134570d498f19ba89bf4e8628f3da8eebcd0032c312f8971f81ca92a6057042c2c0e7d6dddcf2734d8d4971130f7aba82d3b791c152f,0xb9081a7062df2c9df83f2f3edd54a8a0a88905717e0e248b60e4060d735afbd8b44d379ba840fa60201184fa8c406b18057b054a7fb9bddc9e71385ed22450e74051be73ae8d9392ce41bffea75b05b5f86d32c497ebde6230e183538c4517745167d⟩
  | 39 => ⟨0x4195e1d848adf459b3862168b79e0ff8be00d511f51ad591efa83111242fbff070421db5d99aa7064e9cac09aa356fc742c8bdb84a0ab46f6fdbbee0e23175f4c1ef8e89c04a937e5b3a4ed276474e540a28b0556ffb98e9122692b56aa0b9dcf79daf5b01551f,0xf0418e04a08361e3b0f35ae9a7b672f8969960984d35f7b467a732c37d9635bbb381e9f339cd07e98e68307096917968f14a47dd30267056e7e83b9cba11b335deac90deb3a10d57b3fa33d6cc514e993cdc99b9a0233ef96fa6462dbc2475814830b018d0e05,0xc384dff72558a23c8bdf07a5c7e9634abc684be933e44354df45430bead6997b1b603f26ea4d1512b901694689a353eb42e7d5420485c2baf9c81b45699efdfd5e7d48ed22d6553b2212cf8c4c5b1684eed17c2e593949ec4be30f8876fb1b59d955f9b9411e0,0xf698eb984aac1f3c42baa69e00cf4a387e5ae50a2d5908bef3b58bf1cac22024606e766f367b38f1160d5f41cb51058a92a3ccb5fc44d5c83a9502e43144332928a79a18011cd5e662021631a788f54b5ddddaa6560fe933c8c3f90ee0bd00b73161c41d74769,0xe3e21e8260011e472c378ad0272c15847f6f76b9ec3f216079fe99717b1067db318ce86608a1df93acd1c618bae77fe5b7386f8aab72074e012fb8d2e5ade68862231016594090d4c557bad4065ba016d544d7b9caa5a51c530377ebe00e0d01ff983,0x255907201457c570839d0f18c4f3f6fc88eedc0184da697f9159b43a3c9d2318c4ff7b6b39b5a93891df5a2707eb80d29157218c1faa26a4f4e8183948387988cb94132edcecd86bee14e09c5295fb452b5837b60bb44e91b9e856b90c44b671db266c4aec324d⟩
  | 40 => ⟨0x1494e70d2be10ee6c85350ec6514fa6b99570cb82f852bef5d94de371aaafd52d6ff020a83a10b5b0c7536a41900305ae1c867874c0c7d94942dbc9658282cc0d0dc6251a4ec229619446f90de8f100ffe1c73571dc6865520a0d5a8f358bb47af947f04e94c91e5b9cbbfb,0x0,0x612c9533c6b45d268c1a020dd7b8ab34dcb9605cf9e6033540fd4df399a56c13c87a047939126ae0589cfe81a551c795d3ead8102f355606887e4affd64eb8d97f7862f46fb5dd59da9df8218bdf604e9ac5828317d59dfd71bf7f3ac7b92d830fe8a47013031633213c7f,0xc2336925e80c15e7d17f64388992ed100572be0ab6e5f6c10c4187848faa3bdd526e2c22450419bc217e9626fcb1459eab2739283a9115ac09b55d14ae219a56c812235d52fa6f40dc6078c629a6bb86a110cff652d5c06837493e419c88d9d0c5c087c07be81889293496,0x4195e1d848adf459b3862168b79e0ff8be00d511f51ad591efa83111242fbff070421db5d99aa7064e9cac09aa356fc742c8bdb84a0ab46f6fdbbee0e23175f4c1ef8e89c04a937e5b3a4ed276474e540a28b0556ffb98e9122692b56aa0b9dcf79daf5b01551f,0x34920f7ef40876d21ac22dcdf40dc268375f5beb9ec6f6305e2d93beaeb1216a3a13a1bf0f08c55a49d0abd5c7fcae9d6a561844bd631a642839bccdc707c08d5e0f68f17ad53004a8de0cc5e751d6e7acdc4de77e8da4b67b984d2db4f7b785782e247ae14bed4516abdb⟩
  | 41 => ⟨0x2a355dd602fc8b8f48d2dcf4cb4c058ea9778515b9741b19e2ea4bb701b0a982e2e8f72f8ff14449b88c610e8745632a6107fc5076f588debea2c569138e8141b27278db68666f3fee3a371cf77202fc2d87a0cb3e6d85655bf78d5214b78b55cdb2c5d3f8805c7f8a310afa5,0x0,0x1244c79e0fdf0ad61856ec0e336ed3b7b62ad5aaa7617c144c810a46d49a7d38c842c66799dace96d3b7d681c55b6ff537801cf8f35e095f5cb0452a109a46d461ec60f90fe50625f58aad5ab9e225d96939a03a50b372b3420087e72e7d6a2d8a4f2e4468e3aae5013d39852,0x508662e2e70310ee373ce868d6b5c8c885cd999ce30e9c5cc0b24451d8191ca92e6ed45734454d1a564a269d3adea79a6aa274b36a7e39e5acf67fe015c4a318864c90d2db08b5372d56c1bd35b2fe09590dfd7d1be5f490423be38174470b26412854d0e37a620113ce720d,0x1494e70d2be10ee6c85350ec6514fa6b99570cb82f852bef5d94de371aaafd52d6ff020a83a10b5b0c7536a41900305ae1c867874c0c7d94942dbc9658282cc0d0dc6251a4ec229619446f90de8f100ffe1c73571dc6865520a0d5a8f358bb47af947f04e94c91e5b9cbbfb,0x15e41a506ee300c4a2b2ae3e775efe9365a61264967a8c0791fda14f2ab5a2ecfe306a103d4da4d09f3c78c1ee70646ea78a5026e42af923742129075afd2f433eff096e40fcf134a96776d1c8550430c934d378985b8765901599d079c05a6cbc374ed73b3606d0f428717a7⟩
  | 42 => ⟨0xf350c6cde5ac5a10e635d34da91c15716d7042292ccab1962df3bbd80a430344378ea5032d9c38fb6507c4991af8f65fae14981df75e1cfd6bdc36d9d4952f50987fb4e19c432460c5f7edddb9d0845049ce6b67726ef52a7c2db02b9c288672ddede094ef98dcfd44e4685b393d9cd3,0x71f0b14c07f28eec63a55711f0454dc918908eb2076becc9fe1d9d0109bbc62bf58c9af1296963eab463043e1dcf6a1daf16f9fb47474923f1603f0bbb76ac18c45410e107a9c679c44ecab5bda93bff2c62524ba8267b2effa8ace4e7689d263f5dbf67118557893a6e2a3cd1996f4b,0x4ea801502c13300eef42c031c3b3d51f1620a75a436278d41d3d4ddb2a569e8663668865a0ed253ed3bdb7a8a65f667a2f9ae8fbcd08163ad3eb195f64a389953cdc6b1eec7c205de4a05b1e1c257b7c4ebd38a857a33074e734f40f2917bd5fbf48ca9c4d1e7f558bed21ccd7d7e3b,0x240cd6cba401f8aeb42e17df9ef131b30ac391f223a8cd8e482870ea7c0bfacd2983aa67408bac638e65eb4338386838ebc6a8e13519bd8595e305f91fddcdc25027880f5d8d38bd27aba7d71013dad0276a725965f58349d805345476ada93c3f20c23d51a5a3f326515b2f846f2f6c,0x2a355dd602fc8b8f48d2dcf4cb4c058ea9778515b9741b19e2ea4bb701b0a982e2e8f72f8ff14449b88c610e8745632a6107fc5076f588debea2c569138e8141b27278db68666f3fee3a371cf77202fc2d87a0cb3e6d85655bf78d5214b78b55cdb2c5d3f8805c7f8a310afa5,0xd797fa27c2b63470c4f0abbd24a8a421c9e0d32ee253aec848fe01f9d4a20986a1737b2767f253093d27af7cdfcb54bc216dfc938dd6645de73890d9a1a833baefc5b40b93955e327b65d616499618dc6328a1f3700d067250bee94303f04ccdb680521938589c42c68938c88aa384c0⟩
  | 43 => ⟨0x7e04ee38e42e5719bd2c865cd95da89e1422f4c56b866db4e1293d8a792486876f4c34d8d5bdd209a2403af653a27e0ec55825d6b963940d921e5e8a1d307baff181f837ad814b827938d2d15b5bb97f45166b230bc0a7038c84f6ea2d8bde00104626baa391f375470bd1ca35f033ce6356875faf7f71,0x2455ddb432b3e080043091f5ce86fe30fbeddf673cd63d2b611f2493aaa42ca7209448aa0ca3b6defb89f393e9dd413c304d10c70064600cde08a589dda2c5dc605a7983089d95234a58f28c85d3918fd3b3dec6ee385e71cfdd1e06444bddc24b73e2ffa47ef1e928b4ed4c1320235d5df4a43af4cc46,0x30f71db0decbc5fd1d60418f76591607b277c108a3205ea0451d05e4097e8621d89fa0368fa77fc3c8939876c00cc02b3420836ee17c90563cb2e7a03c1531ddd650a87822e40de3be6cb022841903e5d3ac00e53004c4c2a8c1300c8bf75b1117f64d4161cecdae29d00b61cdf31cc0356ebe2c04f44b,0x66f469226d8af4747493a9dd23cf11f7f73820a2083df8ce9aef28c8a3fd2e10d2a5f371a80ab59ba0c16680fc8e88b9a134ab4cb6a4040ba948a6ff899544211f892ce7eea9f8e8d037e8d64aca66cab9fcf2d6739cee289a8d2067f10cf3cfb7ecefb2817f38355aa8c3abb35db5da617246b86603c9,0xf350c6cde5ac5a10e635d34da91c15716d7042292ccab1962df3bbd80a430344378ea5032d9c38fb6507c4991af8f65fae14981df75e1cfd6bdc36d9d4952f50987fb4e19c432460c5f7edddb9d0845049ce6b67726ef52a7c2db02b9c288672ddede094ef98dcfd44e4685b393d9cd3,0x4f832487342cf2918d24568ff10501d7bc1f29a0d89961efe71da9a56968a4a713b4f53b55c717d5ca7c5525c6c47f0fc10272d93dc608d85b9ef6697c4f32a0a1f46eccea39fe37150c6350eb93e2a227840cf485614af335e570001a01e7e622a22509d0a09c978ddfd5288fe74ece5f11c69724d105⟩
  | _ => ⟨0,0,0,0,0,0⟩
private def ecAt (i : Nat) : Bool :=
  let z := ecRow i
  ecCheck z.n z.a z.x z.y z.q z.hint

private def nRows : Nat := 44
set_option maxRecDepth 18000 in
private def e0 : PLift (ecAt 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e1 : PLift (ecAt 1=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e2 : PLift (ecAt 2=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e3 : PLift (ecAt 3=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e4 : PLift (ecAt 4=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e5 : PLift (ecAt 5=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e6 : PLift (ecAt 6=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e7 : PLift (ecAt 7=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e8 : PLift (ecAt 8=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e9 : PLift (ecAt 9=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e10 : PLift (ecAt 10=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e11 : PLift (ecAt 11=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e12 : PLift (ecAt 12=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e13 : PLift (ecAt 13=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e14 : PLift (ecAt 14=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e15 : PLift (ecAt 15=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e16 : PLift (ecAt 16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e17 : PLift (ecAt 17=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e18 : PLift (ecAt 18=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e19 : PLift (ecAt 19=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e20 : PLift (ecAt 20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e21 : PLift (ecAt 21=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e22 : PLift (ecAt 22=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e23 : PLift (ecAt 23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e24 : PLift (ecAt 24=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e25 : PLift (ecAt 25=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e26 : PLift (ecAt 26=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e27 : PLift (ecAt 27=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e28 : PLift (ecAt 28=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e29 : PLift (ecAt 29=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e30 : PLift (ecAt 30=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e31 : PLift (ecAt 31=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e32 : PLift (ecAt 32=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e33 : PLift (ecAt 33=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e34 : PLift (ecAt 34=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e35 : PLift (ecAt 35=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e36 : PLift (ecAt 36=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e37 : PLift (ecAt 37=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e38 : PLift (ecAt 38=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e39 : PLift (ecAt 39=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e40 : PLift (ecAt 40=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e41 : PLift (ecAt 41=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e42 : PLift (ecAt 42=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 18000 in
private def e43 : PLift (ecAt 43=true) := ⟨by decide +kernel⟩
private lemma checkedRow {i : Nat} (hi : i<nRows) : ecAt i=true := by
  change i < 44 at hi
  interval_cases i
  · exact e0.down
  · exact e1.down
  · exact e2.down
  · exact e3.down
  · exact e4.down
  · exact e5.down
  · exact e6.down
  · exact e7.down
  · exact e8.down
  · exact e9.down
  · exact e10.down
  · exact e11.down
  · exact e12.down
  · exact e13.down
  · exact e14.down
  · exact e15.down
  · exact e16.down
  · exact e17.down
  · exact e18.down
  · exact e19.down
  · exact e20.down
  · exact e21.down
  · exact e22.down
  · exact e23.down
  · exact e24.down
  · exact e25.down
  · exact e26.down
  · exact e27.down
  · exact e28.down
  · exact e29.down
  · exact e30.down
  · exact e31.down
  · exact e32.down
  · exact e33.down
  · exact e34.down
  · exact e35.down
  · exact e36.down
  · exact e37.down
  · exact e38.down
  · exact e39.down
  · exact e40.down
  · exact e41.down
  · exact e42.down
  · exact e43.down
private def result (p r : Nat) (b : Bool) : Option (Nat × Nat) :=
  if b then some (p,r) else none

private lemma result_sound {p r b v s} (h : result p r b = some (v,s)) :
    p=v ∧ b=true := by
  cases b <;> simp_all [result]

private def parse : Nat → Nat → Option (Nat × Nat)
  | 0,_ => none
  | k+1,w =>
    let w' := w >>> 2
    if w%4=0 then
      let (p,r) := getNat w'
      result p r (smallOK p)
    else if w%4=1 then do
      let (L,r) ← pairs (parse k) (w'%16) (w' >>> 4)
      let (g,t) := getNat r
      let p := 1+(L.map (fun z => z.1^z.2)).prod
      result p t (decide (1<p) && Pratt.chk p g L)
    else do
      let (j,t) := getNat w'
      let (q,s) ← parse k t
      result (ecRow j).n s (decide (j<nRows ∧ (ecRow j).q=q))


private theorem parse_sound {k w p r : Nat} (h : parse k w = some (p,r)) : p.Prime := by
  induction k generalizing w p r with
  | zero => simp [parse] at h
  | succ k ih =>
    rw [parse] at h
    dsimp only at h
    split at h
    · obtain ⟨eq,hb⟩ := result_sound h
      exact eq ▸ smallOK_sound hb
    · split at h
      · cases hp : pairs (parse k) ((w >>> 2)%16) ((w >>> 2) >>> 4) with
        | none => simp [hp] at h
        | some v =>
          obtain ⟨ls,t⟩ := v
          simp [hp] at h
          obtain ⟨eq,hb⟩ := result_sound h
          simp only [Bool.and_eq_true] at hb
          obtain ⟨hnum,hchk⟩ := hb
          exact eq ▸ Pratt.pratt _ _ ls hchk (of_decide_eq_true hnum) (pairs_sound (fun e => ih e) hp)
      · let j := (getNat (w >>> 2)).1
        let t := (getNat (w >>> 2)).2
        cases hq : parse k t with
        | none => dsimp [t] at hq; simp [hq] at h
        | some z =>
          obtain ⟨q,s⟩ := z
          dsimp [t] at hq
          simp [hq] at h
          obtain ⟨eq,hb⟩ := result_sound h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨hj,heq⟩ := hb
          have hp : (ecRow j).q.Prime := by rw [show (ecRow j).q = q from heq]; exact ih hq
          exact eq ▸ ec_sound (a:=(ecRow j).a) (x:=(ecRow j).x) (y:=(ecRow j).y) (hint:=(ecRow j).hint) hp (checkedRow hj)


private def takePrime (p rest : Nat) : Option Nat :=
  if p < 2^32 then (if smallOK p then some rest else none)
  else do
    let (q,s) ← parse 64 rest
    if q=p then some s else none

private lemma takePrime_sound {p rest s : Nat} (h : takePrime p rest = some s) : p.Prime := by
  unfold takePrime at h
  split at h
  · split at h
    · exact smallOK_sound (by assumption)
    · contradiction
  · cases hh : parse 64 rest with
    | none => simp [hh] at h
    | some z =>
      obtain ⟨q,t⟩ := z
      simp [hh] at h
      exact h.1 ▸ parse_sound hh



private def value (n : ℕ) : ℕ → ℕ → ℤ
  | 0,_ => 1
  | f+1,k => ((n : ℤ)^k-1) / (∏ d ∈ k.properDivisors, value n f d)

private theorem value_sound {n k f : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hf : k ≤ f) :
    value n f k = (Polynomial.cyclotomic k ℤ).eval (n : ℤ) := by
  induction f generalizing k with
  | zero => omega
  | succ f ih =>
    have hz : (1 : ℤ) < (n : ℤ)^k :=
      one_lt_pow₀ (by omega : (1 : ℤ) < (n : ℤ)) hk.ne'
    have factor := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk ℤ
    rw [← Nat.cons_self_properDivisors hk.ne', Finset.prod_cons] at factor
    have evalFactor := congrArg (Polynomial.eval (n : ℤ)) factor
    simp only [Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_sub,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one] at evalFactor
    have nonzero : (∏ d ∈ k.properDivisors, (Polynomial.cyclotomic d ℤ).eval (n : ℤ)) ≠ 0 := by
      intro h
      rw [h,mul_zero] at evalFactor
      omega
    rw [value]
    have hs : (∏ d ∈ k.properDivisors, value n f d) =
        ∏ d ∈ k.properDivisors, (Polynomial.cyclotomic d ℤ).eval (n : ℤ) := by
      apply Finset.prod_congr rfl
      intro d hd
      have ⟨hdiv,hlen⟩ := Nat.mem_properDivisors.mp hd
      exact ih (Nat.pos_of_dvd_of_pos hdiv hk) (by omega)
    rw [hs,← evalFactor,Int.mul_ediv_cancel _ nonzero]


private def rows : Array (Nat × Nat) := #[
(2,0),
(1,0),
(1,0),
(3,0),
(1,0),
(5,0),
(1,0),
(6,0),
(2,0),
(9,0),
(1,0),
(5,0),
(1,0),
(3,0),
(2,0),
(3,0),
(1,0),
(19,0x2804040e6d640c01752502004082c0801c701005fc0401130100c1c040105010080c0402020129),
(1,0),
(3,0),
(2,0),
(5,0),
(1,0),
(6,0),
(4,0),
(3,0),
(2,0),
(5,0),
(1,0),
(7,0),
(1,0),
(3,0),
(6,0),
(21,0x3404048cbb25ac1001018d02005b4040111010041c0401050100c0c0403020121),
(2,0),
(10,0),
(1,0),
(6,0),
(2,0),
(3,0),
(1,0),
(5,0),
(1,0),
(19,0xc04044557640c010ca8c7030049c6408011c8d02004046c08016d010045c040113010041c040105010080c0401020131),
(2,0),
(10,0),
(1,0),
(14,0xa0101b501004ac0401130100434040207010080c040402011d),
(3,0),
(6,0),
(2,0),
(11,0x140404573408010f0b020041f6c08018301004d404010b0100c0c0401020121),
(1,0),
(6,0),
(4,0),
(3,0),
(2,0),
(3,0),
(1,0),
(7,0x80404082c08016101004f404011f0100434040107010040c0401020121),
(1,0),
(5,0),
(204,0x1c04040804042c04040804042c0404140404080404e6982fa4100103a102004140402030100808045407850f4dec100101a502004080444041c04020301014080444080804240405c3fc0c0105010040804440405c21c0c0202010d0167010041c040105010080c04010201190080406020180c06040181406060181c06080182406),
(12,0),
(2,0),
(6,0),
(1,0),
(3,0),
(2,0),
(3,0),
(1,0),
(5,0),
(1,0),
(3,0),
(6,0),
(3,0),
(2,0),
(5,0),
(1,0),
(6,0),
(2,0),
(5,0),
(1,0),
(5,0),
(11,0x80404507ebc0c010dfd02004046408012b01004a404011d010042c040105010040c0401020129),
(7,0x50101042d020047c04011d010044c04010d010042c040107010040c0403020125),
(2,0),
(3,0),
(1,0),
(6,0),
(12,0),
(7,0xc040413840801c701004bc04012b010047c040107010040c0401020121),
(4,0),
(7,0x2c0404145c0801e5010044c04010d010041c040105010080c0405020121),
(2,0),
(17,0x30101030101426e9b030040683ec0c011f01010080444040b98640c0103ad02007a4040161010044404020701004140404020125),
(1,0),
(3,0),
(2,0),
(3,0),
(1,0),
(19,0x5010102d487e1040040d3fe40c01623b02004e19408010df302005fc040167010053c0401130100434040107010080c0403020135),
(1,0),
(3,0),
(2,0),
(17,0xb0101130101d549020040694080149010040c0405020115013cf10200441a408010c41020079404016b01004440402050100c0c0405020129),
(1,0),
(12,0),
(1,0),
(3,0),
(2,0),
(23,0x50101060101070101017fbd810400407f4080113010040c04040201150118b9020042c04020301004080454040804041404040a8f00a4100101883b03004080434042c5408010b010040804440409a4080171010045c040113010040c0401020121),
(1,0),
(7,0x7c0404457c080107510200474040117010041c040105010040c0402020121),
(4,0),
(3,0),
(5,0),
(3,0),
(4,0),
(10,0),
(5,0),
(15,0x4c04041017f40c015901004f4040129010047c040111010041c040105010040c0404020129),
(4,0),
(30,0x5804047829b40c010259020047c04010d010041c040305010080c0404020121),
(2,0),
(5,0),
(1,0),
(5,0),
(2,0),
(3,0),
(1,0),
(10,0),
(4,0),
(10,0),
(2,0),
(11,0x80404137ecc0c0115d7020040dc40801890100594040147010045c04010b010040c0401020129),
(1,0),
(6,0),
(1,0),
(3,0),
(6,0),
(3,0),
(6,0),
(5,0),
(4,0),
(3,0),
(2,0),
(7,0x8040472dc080195010059c04011f010041c040205010080c0401020121),
(1,0),
(6,0),
(1,0),
(3,0),
(5,0),
(3,0),
(2,0),
(10,0),
(1,0),
(9,0xb0101610100cd4040125010041c0401050100c0c040502011d),
(4,0),
(3,0),
(2,0),
(6,0),
(1,0),
(5,0),
(2,0),
(3,0),
(1,0),
(6,0),
(4,0),
(9,0x8040440e408012b0100c4c040107010180c0402020119),
(2,0),
(3,0),
(1,0),
(5,0),
(3,0),
(5,0),
(2,0),
(19,0x180404124377941001042ec1910400408bc840c0111fb0200439ac0801b301005fc04012b010044c04010d010041c040105010100c0402020139),
(1,0),
(17,0x180404126ea40c0101e2d103005648408013ffd02004430408010af1020041bc40801b5010044404010d010041c0404020131),
(1,0),
(12,0),
(4,0),
(12,0),
(7,0x30101136902004295c08011f010044404010d010042c040107010040c0401020125),
(15,0x1701011c130200404340801b501004bc04011f010044404010d010042c040205010040c040402012d),
(3,0),
(3,0),
(2,0),
(9,0x740404bd040803bf010080c0406020111),
(1,0),
(5,0),
(1,0),
(6,0),
(2,0),
(28,0x94040632b408010c910200420140801d30100b1404013d010044c04010d010042c0402070100c0c0403020131),
(1,0),
(24,0x1c040535640804c7010042c040205010080c0405020119),
(1,0),
(54,0x1c040423b6107410010859020068c040149010250c040125010044c040205010240c0403020129),
(15,0x301011fe102004101c080165010050c04012b010049404011d010041c040205010040c040102012d),
(3,0),
(4,0),
(19,0xb01010301010739870300409533c0c03030100408044406c535f8a41001207d020043244080107db020059c040129010044c04010d010041c040105010080c0401020135),
(3,0),
(6,0),
(5,0),
(3,0),
(2,0),
(41,0x50101020101070101d159020043d9c0801024b020041c040102011501011eff0300408043404140404044c63bc1001c7010043404010b0100408045406723931a41001010d020040c04060201190a0182c060c0183406),
(1,0),
(24,0x1c0404057408016b010111c0401350100434040105010100c0404020121),
(42,0x2c04044c04040804040957ac0c01402502004ec040105010040c0402020119010b0100414040103010040804540404e408016b010051c04012b0100c1c040105010080c0401020125),
(3,0),
(6,0),
(15,0x5804040f2c080101a302004045408016d010047c040111010041c0403050100c0c0405020129),
(3,0),
(6,0),
(7,0x1804046b8c08010355020044c040111010043404010b010041c040105010040c0402020129),
(7,0xc04040d540801a301004ac040125010044c0401110100434040107010080c0401020129),
(2,0),
(10,0),
(1,0),
(12,0),
(2,0),
(5,0),
(1,0),
(11,0xb010120a405f5040043bde0a1c1001e5010045c04010b0100814040102011d),
(1,0),
(3,0),
(2,0),
(15,0x2c040409bb1c0c01e9010056404014f01004f404011d0100434040105010080c0405020129),
(1,0),
(7,0x18040406c408018b01005fc04013b01004bc040113010041c040105010040c0402020129),
(3,0),
(6,0),
(2,0),
(5,0),
(1,0),
(17,0x30101030101276d02004288408011d0101c08044404d248c40c0103a2790300404040801f101005c40401610100524040111010082c040402012d),
(1,0),
(175,0x30101060101020101040c370300406340802070100414040503010040804640406ec0801350100414040103010040804640414040459b4cc0c01251302004740402030100c08045404393cd8c4100103fbb3030041c04040201190e0183c06100184406120184c06140185406160185c061801864061a0186c061c01874061e0187c06200188406220188c06240189406260189c0628018a4062a018ac06),
(12,0),
(3,0),
(3,0),
(6,0),
(8,0),
(5,0),
(2,0),
(7,0x3804041924080105bf02007ec04012b01004340401070100c0c0402020121),
(1,0),
(10,0),
(5,0),
(5,0),
(2,0),
(10,0xc040414a40801010102008140409020111),
(1,0),
(24,0x16010107b502004ac040425010044404010d010101c040105010040c0404020125),
(4,0),
(12,0x1c04060c04021d0100434040105010100c0403020119),
(2,0),
(5,0x7404046c1408010107020042c040105010040c0404020119),
(1,0),
(5,0xc0405240401350100494040113010043404010701004140402020121),
(3,0),
(6,0),
(2,0),
(9,0x4c040435a40803010d020041c040105010100c0401020119),
(1,0),
(18,0xb01015ffb0200c043c080105010100c0401020115),
(1,0),
(6,0),
(5,0x44040406140801c1010062404010b01008140401020119),
(5,0x1c04064ed4080117010042c040205010040c0403020119),
(2,0),
(5,0x201011df902004045408018b01004140402020115),
(1,0),
(3,0),
(2,0),
(14,0x34040599cc080102d702004046408016d010041c040105010040c0403020121),
(1,0),
(15,0x1301012f41020047d240801074b02004046c08014701004bc040105010040c0404020125),
(1,0),
(5,0x804042554080113010044404010d010042c040105010040c0402020121),
(10,0x180404082408019d010044c04010d010042c040105010040c0401020121),
(3,0),
(3,0),
(6,0),
(3,0),
(6,0),
(2,0),
(3,0),
(1,0),
(17,0x701010301013ba7020041b4c08010d0101008044404487aaf04100101ff5401040040cd408017101004ec04013501004940401110100414040602012d),
(8,0xc041094040c020109),
(10,0x44040489d4080125010042c0401050100c0c0404020119),
(14,0xc0404424c080105290200654040143010042c040107010100c0401020121),
(9,0xb010110930200c5c04030d010041c040205010080c040202011d),
(4,0)
]

private def testRow (n : Nat) : Bool :=
  let row := rows[n-2]!
  decide (0 < row.1 ∧ row.1 ≤ 400) && (takePrime (value n row.1 row.1).natAbs row.2).isSome

private def Solves (n : Nat) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

private theorem test_sound (n : Nat) (hn : 2 ≤ n) (h : testRow n = true) : Solves n := by
  let k := (rows[n-2]!).1
  let w := (rows[n-2]!).2
  have hh : (decide (0 < k ∧ k ≤ 400) && (takePrime (value n k k).natAbs w).isSome) = true := h
  simp only [Bool.and_eq_true] at hh
  obtain ⟨hk,hs⟩ := hh
  obtain ⟨hpos,hub⟩ := of_decide_eq_true hk
  refine ⟨k,hpos,hub,?_⟩
  rw [← value_sound (f:=k) hn hpos (le_refl k)]
  cases he : takePrime (value n k k).natAbs w with
  | none => simp [he] at hs
  | some u => exact takePrime_sound he

private def Span (a b : Nat) : Prop := ∀ n, a ≤ n → n < b → testRow n = true
private theorem join {a b c : Nat} (l : Span a b) (r : Span b c) : Span a c := by
  intro n ha hc
  by_cases h : n < b
  · exact l n ha h
  · exact r n (by omega) hc

private theorem span {a k : Nat} (h : PLift ((List.range' a k).all testRow=true)) : Span a (a+k) := by
  intro n hl hh
  exact List.all_eq_true.mp h.down n (List.mem_range'.mpr ⟨n-a,by omega,by simp;omega⟩)
set_option maxRecDepth 22000 in
private def r0 : PLift ((List.range' 2 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r1 : PLift ((List.range' 8 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r2 : PLift ((List.range' 14 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r3 : PLift ((List.range' 20 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r4 : PLift ((List.range' 26 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r5 : PLift ((List.range' 32 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r6 : PLift ((List.range' 38 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r7 : PLift ((List.range' 44 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r8 : PLift ((List.range' 50 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r9 : PLift ((List.range' 56 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r10 : PLift ((List.range' 62 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r11 : PLift ((List.range' 68 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r12 : PLift ((List.range' 74 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r13 : PLift ((List.range' 80 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r14 : PLift ((List.range' 86 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r15 : PLift ((List.range' 92 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r16 : PLift ((List.range' 98 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r17 : PLift ((List.range' 104 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r18 : PLift ((List.range' 110 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r19 : PLift ((List.range' 116 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r20 : PLift ((List.range' 122 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r21 : PLift ((List.range' 128 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r22 : PLift ((List.range' 134 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r23 : PLift ((List.range' 140 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r24 : PLift ((List.range' 146 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r25 : PLift ((List.range' 152 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r26 : PLift ((List.range' 158 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r27 : PLift ((List.range' 164 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r28 : PLift ((List.range' 170 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r29 : PLift ((List.range' 176 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r30 : PLift ((List.range' 182 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r31 : PLift ((List.range' 188 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r32 : PLift ((List.range' 194 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r33 : PLift ((List.range' 200 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r34 : PLift ((List.range' 206 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r35 : PLift ((List.range' 212 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r36 : PLift ((List.range' 218 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r37 : PLift ((List.range' 224 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r38 : PLift ((List.range' 230 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r39 : PLift ((List.range' 236 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r40 : PLift ((List.range' 242 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r41 : PLift ((List.range' 248 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r42 : PLift ((List.range' 254 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r43 : PLift ((List.range' 260 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r44 : PLift ((List.range' 266 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r45 : PLift ((List.range' 272 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r46 : PLift ((List.range' 278 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r47 : PLift ((List.range' 284 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r48 : PLift ((List.range' 290 6).all testRow=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
private def r49 : PLift ((List.range' 296 5).all testRow=true) := ⟨by decide +kernel⟩
private theorem part0_0 : Span 2 98 := (join (join (join (join (span r0) (span r1)) (join (span r2) (span r3))) (join (join (span r4) (span r5)) (join (span r6) (span r7)))) (join (join (join (span r8) (span r9)) (join (span r10) (span r11))) (join (join (span r12) (span r13)) (join (span r14) (span r15)))))
private theorem part0_1 : Span 98 194 := (join (join (join (join (span r16) (span r17)) (join (span r18) (span r19))) (join (join (span r20) (span r21)) (join (span r22) (span r23)))) (join (join (join (span r24) (span r25)) (join (span r26) (span r27))) (join (join (span r28) (span r29)) (join (span r30) (span r31)))))
private theorem part0_2 : Span 194 290 := (join (join (join (join (span r32) (span r33)) (join (span r34) (span r35))) (join (join (span r36) (span r37)) (join (span r38) (span r39)))) (join (join (join (span r40) (span r41)) (join (span r42) (span r43))) (join (join (span r44) (span r45)) (join (span r46) (span r47)))))
private theorem part0_3 : Span 290 301 := (join (span r48) (span r49))
private theorem part1_0 : Span 2 301 := (join (join part0_0 part0_1) (join part0_2 part0_3))
private theorem answer {n : Nat} (hl : 0 < n) (hh : n ≤ 300) : Solves n := by
  by_cases h : n = 1
  · subst n
    exact ⟨2,by decide,by decide,by norm_num [Polynomial.cyclotomic_two]⟩
  · exact test_sound n (by omega) (part1_0 n (by omega) (by omega))
end CyclotomicPrimeCheck

theorem OMAParent.parentSolution : OMA.R_OeisA117545_conjecture_R1.H1 :=
  fun _ hl hh => CyclotomicPrimeCheck.answer hl hh

/- License for the Hex ECPP portions adapted above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ’License’ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ’Licensor’ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ’Legal Entity’ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ’control’ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ’You’ (or ’Your’) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ’Source’ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ’Object’ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ’Work’ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ’Derivative Works’ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ’Contribution’ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ’submitted’
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ’Not a Contribution.’

      ’Contributor’ shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a ’NOTICE’ text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an ’AS IS’ BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets ’[]’
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ’printed page’ as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the ’License’);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ’AS IS’ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H1_R1.H1 := by
  have hp : OMA.R_OeisA117545_conjecture_R1.H1 := OMAParent.parentSolution
  unfold OMA.R_OeisA117545_conjecture_R1.H1 at hp
  unfold OMA.R_OeisA117545_conjecture_R1_H1_R1.H1
  intro n hn h
  exact hp n hn (by omega)
