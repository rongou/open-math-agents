import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Primary ideals of a monogenic order

Tusif Ahmed, MathOverflow 344747, CC BY-SA 4.0.
https://mathoverflow.net/questions/344747

Classify the primary ideals of Z[X]/(f), for monic irreducible f, by rational primes,
polynomial residues and finite sets of power-basis representatives. The gcd modulo p
tests both maximality of (p,g) and membership in it. At fixed quotient cardinality
the construction uses a bounded exponent and can take all available member residues
as its canonical generating set. The principal-radical case recovers prime powers.
-/

namespace OMA.S_mo_344747

open Polynomial
noncomputable section

abbrev Order (f : ℤ[X]) := AdjoinRoot f

def primeAt (f : ℤ[X]) (p : ℕ) (g : ℤ[X]) : Ideal (Order f) :=
  Ideal.span {(p : Order f), AdjoinRoot.mk f g}

/-- Coordinates in the power basis of the monogenic order. -/
def residue (f : ℤ[X]) (hf : f.Monic) (q : ℕ)
    (v : Fin f.natDegree → Fin q) : Order f :=
  ∑ i, ((v i).val : ℤ) • (AdjoinRoot.powerBasis' hf).basis i

/-- The ideal attached to a finite set of bounded residue representatives. -/
def generated (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (g : ℤ[X]) (e : ℕ)
    (S : Finset (Fin f.natDegree → Fin (p^e))) : Ideal (Order f) :=
  Ideal.span ({(p : Order f)^e, (AdjoinRoot.mk f g)^e} ∪
    (residue f hf (p^e) '' (S : Set _)))

end
end OMA.S_mo_344747

namespace OMA.S_mo_344747
open Polynomial

theorem main :
    ∀ (f : ℤ[X]) (hf : f.Monic), Irreducible f →
      (∀ Q : Ideal (Order f), Q.IsPrimary ↔ Q = ⊥ ∨
        ∃ p : ℕ, p.Prime ∧ ∃ g : ℤ[X], (primeAt f p g).IsMaximal ∧
        ∃ e : ℕ, 0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p^e)),
          (∀ v ∈ S, residue f hf (p^e) v ∈ primeAt f p g) ∧ Q = generated f hf p g e S) ∧
      (∀ (p : ℕ), p.Prime → ∀ (g : ℤ[X]), (primeAt f p g).IsMaximal →
        ∀ Q : Ideal (Order f), (Q.IsPrimary ∧ Q.radical = primeAt f p g) ↔
        ∃ e : ℕ, 0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p^e)),
          (∀ v ∈ S, residue f hf (p^e) v ∈ primeAt f p g) ∧ Q = generated f hf p g e S) ∧
      (∀ (Q : Ideal (Order f)) (a : Order f), Q.IsPrimary → Q.radical = Ideal.span {a} →
        ∃ n : ℕ, 0 < n ∧ Q = (Ideal.span {a})^n) ∧
      (∀ (p : ℕ) [Fact p.Prime] (g : ℤ[X]),
        ((primeAt f p g).IsMaximal ↔ Irreducible (GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
          (g.map (Int.castRingHom (ZMod p))))) ∧
        (∀ h : ℤ[X], AdjoinRoot.mk f h ∈ primeAt f p g ↔
          GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p))) ∣
            h.map (Int.castRingHom (ZMod p)))) ∧
      (∀ (p : ℕ), p.Prime → ∀ (g : ℤ[X]), (primeAt f p g).IsMaximal →
        ∀ Q : Ideal (Order f), Q.IsPrimary → Q.radical = primeAt f p g →
          let e := Nat.card (Order f ⧸ Q)
          0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p^e)),
            (∀ v, v ∈ S ↔ residue f hf (p^e) v ∈ Q) ∧ Q = generated f hf p g e S) := by
  sorry

end OMA.S_mo_344747
