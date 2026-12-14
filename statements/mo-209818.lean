import Mathlib

/-!
# The choice of curve in Parvaresh–Vardy list decoding

Source: https://mathoverflow.net/questions/209818

Interpolation uses monomials with coefficient degree in the evaluation variable
below the degree of the irreducible modulus. The weighted degree controls the
number of agreements needed. The integer encoding of a monomial in the curve
coordinates controls nonvanishing and the list size.

Both ordinary powers with linear interpolation and radix powers with nonlinear
interpolation give a decoder. Over the seven-element field with quadratic modulus,
radix powers guarantee interpolation at weighted degree two, whereas some received
word admits no nonzero linear interpolant at that degree.
-/

noncomputable section

namespace OMA.S_mo_209818

open Polynomial

/-- The exponent obtained by evaluating a monomial on a power curve. -/
def powerWeight {m : ℕ} (a e : Fin m → ℕ) : ℕ :=
  ∑ j, a j * e j

def digitPowers (h m : ℕ) (j : Fin m) : ℕ := h ^ j.val

def consecutivePowers (m : ℕ) (j : Fin m) : ℕ := j.val + 1

def linearMonomial {m : ℕ} (o : Option (Fin m)) (j : Fin m) : ℕ :=
  if o = some j then 1 else 0

def interpolates {K I : Type} [Field K] [Fintype I] {m : ℕ}
    (A : Finset K) (r : K → Fin m → K) (d : I → ℕ)
    (a : I → Fin m → ℕ) (c : I → K) : Prop :=
  ∀ x ∈ A, ∑ i, c i * x ^ d i * ∏ j, r x j ^ a i j = 0

/-- The univariate polynomial left by reducing coefficients modulo the modulus
and substituting the power curve. -/
def collapsed {K I : Type} [Field K] [Fintype I] {m : ℕ}
    (E : K[X]) (d : I → ℕ) (a : I → Fin m → ℕ)
    (e : Fin m → ℕ) (c : I → K) : (AdjoinRoot E)[X] :=
  ∑ i, monomial (powerWeight (a i) e) (AdjoinRoot.mk E (monomial (d i) (c i)))

/-- The canonical polynomial representative of a residue, for a monic modulus. -/
def representative {K : Type} [Field K] (E : K[X]) (z : AdjoinRoot E) : K[X] :=
  Classical.choose (AdjoinRoot.mk_surjective z) %ₘ E

def encoded {K : Type} [Field K] {m : ℕ} (E : K[X])
    (e : Fin m → ℕ) (z : AdjoinRoot E) (x : K) (j : Fin m) : K :=
  (representative E (z ^ e j)).eval x

def agreements {K : Type} [Field K] {m : ℕ} (A : Finset K)
    (r s : K → Fin m → K) : Finset K := by
  classical
  exact A.filter fun x => r x = s x

def DecodingResult {K I : Type} [Field K] [Fintype I] {m : ℕ}
    (E : K[X]) (D B : ℕ) (A : Finset K) (r : K → Fin m → K)
    (d : I → ℕ) (a : I → Fin m → ℕ) (e : Fin m → ℕ) : Prop :=
  ∃ c : I → K, c ≠ 0 ∧ interpolates A r d a c ∧
    collapsed E d a e c ≠ 0 ∧ (collapsed E d a e c).natDegree ≤ B ∧
    (∀ z, D < (agreements A r (encoded E e z)).card →
      (collapsed E d a e c).eval z = 0) ∧
    ∀ Z : Finset (AdjoinRoot E),
      (∀ z ∈ Z, D < (agreements A r (encoded E e z)).card) → Z.card ≤ B

/-- Interpolation, extraction, and the list bound for a monomial support. -/
def Decoder : Prop :=
  ∀ (K I : Type) [Field K] [Fintype I] (E : K[X]) [Fact (Irreducible E)],
    E.Monic →
    ∀ (m D B : ℕ) (A : Finset K) (r : K → Fin m → K) (d : I → ℕ)
        (a : I → Fin m → ℕ) (e : Fin m → ℕ),
      A.card < Fintype.card I →
      Function.Injective (fun i => (d i, powerWeight (a i) e)) →
      (∀ i, d i < E.natDegree) →
      (∀ i, d i + powerWeight (a i) (fun _ => E.natDegree - 1) ≤ D) →
      (∀ i, powerWeight (a i) e ≤ B) →
      DecodingResult E D B A r d a e

/-- Each coordinate can appear to any degree strictly below the radix. -/
def RadixDecoder : Prop :=
  ∀ (K I : Type) [Field K] [Fintype I] (E : K[X]) [Fact (Irreducible E)],
    E.Monic →
    ∀ (m D h : ℕ) (A : Finset K) (r : K → Fin m → K) (d : I → ℕ)
        (a : I → Fin m → ℕ),
      1 < h →
      A.card < Fintype.card I →
      Function.Injective (fun i => (d i, a i)) →
      (∀ i j, a i j < h) →
      (∀ i, d i < E.natDegree) →
      (∀ i, d i + powerWeight (a i) (fun _ => E.natDegree - 1) ≤ D) →
      DecodingResult E D (h ^ m - 1) A r d a (digitPowers h m)

/-- The consecutive-power curve also decodes when interpolation is affine in
the curve coordinates, with at most as many candidates as coordinates. -/
def ConsecutiveDecoder : Prop :=
  ∀ (K I : Type) [Field K] [Fintype I] (E : K[X]) [Fact (Irreducible E)],
    E.Monic →
    ∀ (m D : ℕ) (A : Finset K) (r : K → Fin m → K) (d : I → ℕ)
        (o : I → Option (Fin m)),
      A.card < Fintype.card I →
      Function.Injective (fun i => (d i, o i)) →
      (∀ i, d i < E.natDegree) →
      (∀ i, d i + (o i).elim 0 (fun _ => E.natDegree - 1) ≤ D) →
      DecodingResult E D m A r d (fun i => linearMonomial (o i)) (consecutivePowers m)

/-- On the consecutive-power curve, the monomials `Y₂` and `Y₁²` collide. -/
def ConsecutiveCollision : Prop :=
  powerWeight (![0, 1] : Fin 2 → ℕ) (consecutivePowers 2) =
    powerWeight (![2, 0] : Fin 2 → ℕ) (consecutivePowers 2)

/-- The residue-based encoding is the evaluation of powers reduced modulo the
irreducible polynomial, as in the code construction. -/
def CurveIdentity : Prop :=
  ∀ (K : Type) [Field K] (E : K[X]) [Fact (Irreducible E)], E.Monic →
    ∀ (m : ℕ) (f : K[X]) (e : Fin m → ℕ) (x : K) (j : Fin m),
      encoded E e (AdjoinRoot.mk E f) x j = ((f ^ e j) %ₘ E).eval x

def linearX : Fin 7 → ℕ := ![0, 1, 2, 0, 1, 0, 1]

def linearY : Fin 7 → Fin 2 → ℕ :=
  ![![0, 0], ![0, 0], ![0, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]]

def radixX : Fin 9 → ℕ := ![0, 1, 0, 1, 0, 1, 0, 0, 0]

def radixY : Fin 9 → Fin 2 → ℕ :=
  ![![0, 0], ![0, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![2, 0], ![1, 1], ![0, 2]]

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The full linear support at weighted degree two can fail over the seven-element
field. A nine-monomial nonlinear support succeeds with the same agreement
threshold and yields at most six candidate residues. -/
def StrictGain : Prop :=
  (∃ r : ZMod 7 → Fin 2 → ZMod 7,
    ∀ c : Fin 7 → ZMod 7, interpolates Finset.univ r linearX linearY c → c = 0) ∧
  ∀ (E : (ZMod 7)[X]) [Fact (Irreducible E)], E.Monic → E.natDegree = 2 →
    ∀ r : ZMod 7 → Fin 2 → ZMod 7,
    ∃ c : Fin 9 → ZMod 7, c ≠ 0 ∧ interpolates Finset.univ r radixX radixY c ∧
      collapsed E radixX radixY (digitPowers 3 2) c ≠ 0 ∧
      (collapsed E radixX radixY (digitPowers 3 2) c).natDegree ≤ 6 ∧
      ∀ Z : Finset (AdjoinRoot E),
        (∀ z ∈ Z, 2 < (agreements Finset.univ r (encoded E (digitPowers 3 2) z)).card) →
        Z.card ≤ 6

theorem main :
    Decoder ∧ RadixDecoder ∧ ConsecutiveDecoder ∧ ConsecutiveCollision ∧ CurveIdentity ∧ StrictGain := by
  sorry

end OMA.S_mo_209818
