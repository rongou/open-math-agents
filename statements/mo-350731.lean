import Mathlib

/-! Flat representations: trying to understand Wiles' proof
https://mathoverflow.net/questions/350731

Functor-of-points presentation of a commutative finite flat group scheme killed by p.
-/
namespace OMA.S_mo_350731
abbrev L (p : ℕ) [Fact p.Prime] := AlgebraicClosure ℚ_[p]
abbrev P (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] := A →ₐ[ℤ_[p]] L p
structure Law (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] where
  grp (R : Type) [CommRing R] [Algebra ℤ_[p] R] : AddCommGroup (A →ₐ[ℤ_[p]] R)
  natural {R S : Type} [CommRing R] [CommRing S] [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] (f : R →ₐ[ℤ_[p]] S) (x y : A →ₐ[ℤ_[p]] R) : letI := grp R; letI := grp S; f.comp (x+y) = f.comp x + f.comp y
  killed (R : Type) [CommRing R] [Algebra ℤ_[p] R] (x : A →ₐ[ℤ_[p]] R) : letI := grp R; p • x = 0

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] [Module.Free ℤ_[p] A] (G : Law p A),
    letI := G.grp (L p)
    ∃ (_ : Module (ZMod p) (P p A)), Finite (P p A) ∧
      ∃ ρ : Representation (ZMod p) (Gal(L p/ℚ_[p])) (P p A),
        (∀ s x, ρ s x = (s.toAlgHom.restrictScalars ℤ_[p]).comp x) ∧
        ∃ E : IntermediateField ℚ_[p] (L p), FiniteDimensional ℚ_[p] E ∧ E.fixingSubgroup ≤ ρ.ker := by sorry
end OMA.S_mo_350731
