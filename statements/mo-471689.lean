import Mathlib

/-!
# Unit descent and the two Kummer pairings
Source: https://mathoverflow.net/questions/471689

Use adjacent number fields K = K_n and T = K_{n+1}, F = Ω_E and
an algebraic closure L of F. Only the indicated inclusions and containment
of unit radicals are needed, so the argument works beyond cyclotomic towers.
The two questions concern unit descent and the displayed pairings, not
the surrounding Iwasawa torsion theorem.

Away means prime to p: both the ideal and its inverse contain a rational
integer coprime to p. Equivalently neither has positive valuation anywhere
above p (clear all other denominators with rational primes different from p).
The quotient by unit radicals is indexed by the actual ideals I with
I^m principal. The image is indexed by their classes. Equality of classes
allows an additional K* factor, correcting the proposed kernel.
-/
namespace OMA.S_mo_471689
open NumberField FractionalIdeal
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

abbrev FI (K : Type) [Field K] := FractionalIdeal (𝓞 K)⁰ K

def UnitRoot (K : Type) [Field K] [Algebra K L] (m : ℕ) (x : L) : Prop :=
  ∃ u : (𝓞 K)ˣ, x ^ m = algebraMap K L (u.val : K)

def Represents (m : ℕ) (x : L) (I : (FI K)ˣ) : Prop :=
  ∃ a : K, x ^ m = algebraMap K L a ∧ spanSingleton (𝓞 K)⁰ a = I.val ^ m

def Away (p : ℕ) (I : FI K) : Prop :=
  ∃ d : ℕ, d.Coprime p ∧ (d : K) ∈ I

def Good (p m : ℕ) (I : (FI K)ˣ) : Prop :=
  Away p I.val ∧ Away p I.val⁻¹ ∧ ∃ a : K, spanSingleton (𝓞 K)⁰ a = I.val ^ m

abbrev Index (K : Type) [Field K] [NumberField K] (p m : ℕ) := {I : (FI K)ˣ // Good p m I}

noncomputable def project {p m : ℕ} (I : Index K p m) := ClassGroup.mk K I.val

abbrev Classes (K : Type) [Field K] [NumberField K] (p m : ℕ) :=
  ↥(Set.range (project (K := K) (p := p) (m := m)))

noncomputable def cls {p m : ℕ} (I : Index K p m) : Classes K p m := ⟨project I, I, rfl⟩

def radicals (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] (p m : ℕ) : Set L :=
  {x | ∃ I : Index K p m, Represents m x I.val}

variable {F T : Type} [Field F] [Algebra F L] [Field T] [NumberField T]

abbrev layer (K F L : Type) [Field K] [NumberField K] [Field F] [Field L] [Algebra K L] [Algebra F L]
    (p m : ℕ) := IntermediateField.adjoin F (radicals K L p m)

abbrev AutF (D : IntermediateField F L) := D ≃ₐ[F] D

abbrev Mu (L : Type) [Field L] (m : ℕ) := {z : L // z ^ m = 1}

/-- Each coordinate is evaluated at every representative. The first formula
uses the automorphism upstairs directly and the second uses the one downstairs. -/
def Pairs (K : Type) [Field K] [NumberField K] [Algebra K L] (p m : ℕ)
    (U : IntermediateField F L) : Prop :=
  let D := layer K F L p m
  ∃ (i : D ≤ U) (r : AutF U →* AutF D), Function.Surjective r ∧
    (∀ g x, IntermediateField.inclusion i (r g x) = g (IntermediateField.inclusion i x)) ∧
    ∃ (P : AutF U → Index K p m → Mu L m) (Q : AutF D → Classes K p m → Mu L m),
      (∀ g I, P g I = Q (r g) (cls I)) ∧
      (∀ (I : Index K p m) (x : L), Represents m x I.val →
        ∃ hx : x ∈ D,
          (∀ g, (P g I).val = (g (⟨x, i hx⟩ : U) : L) / x) ∧
          (∀ h, (Q h (cls I)).val = (h (⟨x, hx⟩ : D) : L) / x)) ∧
      (∀ g h C, (Q (g * h) C).val = (Q g C).val * (Q h C).val) ∧
      (∀ I J : Index K p m, ∃ H : Index K p m, H.val = I.val * J.val ∧
        (cls H).val = (cls I).val * (cls J).val ∧
        ∀ h, (Q h (cls H)).val = (Q h (cls I)).val * (Q h (cls J)).val)

variable [Algebra K T] [Algebra T L] [IsScalarTower K T L]
  [Algebra T F] [IsScalarTower T F L] [IsAlgClosed L] [Normal F L]

/-- The defining radicand condition and the quotient map with exactly
the unit-radical fibers. In particular all admissible ideals occur. -/
def Domain (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] (p m : ℕ) : Prop :=
  (∀ x : L, x ∈ radicals K L p m ↔
    ∃ (a : K) (I : (FI K)ˣ), a ≠ 0 ∧ Away p I.val ∧ Away p I.val⁻¹ ∧
      spanSingleton (𝓞 K)⁰ a = I.val ^ m ∧ x ^ m = algebraMap K L a) ∧
  (∃ q : ↥(radicals K L p m) → Index K p m, Function.Surjective q ∧
    (∀ x, Represents m x.val (q x).val) ∧
    (∀ x y, q x = q y ↔ UnitRoot K m (x.val / y.val)) ∧
    (∀ x y, cls (q x) = cls (q y) ↔
      ∃ c : K, c ≠ 0 ∧ UnitRoot K m (x.val / y.val / algebraMap K L c)))

/-- Unit descent, both quotient identifications, coverage, change of level
and the two compatible Kummer maps. The ideal of the same root at the
next level is the extended ideal, since its new radicand is a^p. -/
theorem main : ∀ (p n : ℕ) (hp : p.Prime)
    (units : ∀ z : L, UnitRoot K (p ^ n) z → ∃ b : F, algebraMap F L b = z),
    let m := p ^ n
    (∀ (u : L) (a : K), u ≠ 0 → IsIntegral ℤ u → IsIntegral ℤ u⁻¹ →
      u ^ m = algebraMap K L a → ∃ e : (𝓞 K)ˣ, (e.val : K) = a) ∧
    (∀ (x y : L) (I J : (FI K)ˣ), Represents m x I → Represents m y J →
      (I = J ↔ UnitRoot K m (x / y)) ∧
      (ClassGroup.mk K I = ClassGroup.mk K J ↔
        ∃ c : K, c ≠ 0 ∧ UnitRoot K m (x / y / algebraMap K L c))) ∧
    (∀ (I : (FI K)ˣ) (a : K), spanSingleton (𝓞 K)⁰ a = I.val ^ m →
      ∃ x : L, x ^ m = algebraMap K L a ∧ Represents m x I) ∧
    Domain K L p m ∧ Domain T L p (p^(n+1)) ∧
    (∀ C : Classes K p m, ∃ (I : Index K p m) (x : L), cls I = C ∧ Represents m x I.val) ∧
    (∀ I : Index K p m, (cls I).val ^ m = 1 ∧
      ∃ J : Index T p (p ^ (n+1)), J.val.val = extendedHom T (𝓞 T) I.val.val ∧
        ∀ x : L, Represents m x I.val → Represents (p ^ (n+1)) x J.val) ∧
    radicals K L p m ⊆ radicals T L p (p ^ (n+1)) ∧
    Pairs K p m (layer T F L p (p ^ (n+1))) := by
  sorry

end OMA.S_mo_471689
