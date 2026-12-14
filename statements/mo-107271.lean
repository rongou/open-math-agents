import Mathlib

namespace OMA.S_mo_107271

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev ComplexBase : Scheme := Spec (CommRingCat.of ℂ)

abbrev Lattice (n : ℕ) := Multiplicative (Fin n → ℤ)

noncomputable def torusSpec (M : Type) [CommMonoid M] : Scheme :=
  Spec (CommRingCat.of (MonoidAlgebra ℂ M))

noncomputable def torusBase (M : Type) [CommMonoid M] : torusSpec M ⟶ ComplexBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ M)))

noncomputable def torusMap {M N : Type} [CommMonoid M] [CommMonoid N] (f : M →* N) :
    torusSpec N ⟶ torusSpec M :=
  Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℂ f))

/-- The dense torus has a multiplication morphism induced by the diagonal on characters.
The morphism on the product with the ambient scheme extends this multiplication. -/
def IsToric {X : Scheme} (s : X ⟶ ComplexBase) : Prop :=
  ∃ (n : ℕ) (j : torusSpec (Lattice n) ⟶ X),
    j ≫ s = torusBase (Lattice n) ∧ IsOpenImmersion j ∧ DenseRange j ∧
    ∃ (act : pullback (torusBase (Lattice n)) s ⟶ X),
      act ≫ s = pullback.snd (torusBase (Lattice n)) s ≫ s ∧
      ∃ (lift : torusSpec (Lattice n × Lattice n) ⟶ pullback (torusBase (Lattice n)) s),
        lift ≫ pullback.fst (torusBase (Lattice n)) s =
          torusMap (MonoidHom.inl (Lattice n) (Lattice n)) ∧
        lift ≫ pullback.snd (torusBase (Lattice n)) s =
          torusMap (MonoidHom.inr (Lattice n) (Lattice n)) ≫ j ∧
        lift ≫ act = torusMap ((MonoidHom.id (Lattice n)).prod (MonoidHom.id (Lattice n))) ≫ j

noncomputable def quotientLength {R : Type} [CommRing R] (a : R) : ℤ :=
  (Module.length R (R ⧸ Ideal.span {a})).toNat

/-- Divisor coefficients are computed in the codimension-one local rings of the integral
subscheme using the lengths for the numerator and denominator of a rational function. -/
def IsPrincipalCycle (W : Scheme) [IsIntegral W] (D : W →₀ ℤ) : Prop :=
  ∃ f : W.functionField, f ≠ 0 ∧
    ∀ p : W,
      if ringKrullDim (W.presheaf.stalk p) = 1 then
        ∃ a b : W.presheaf.stalk p,
          a ≠ 0 ∧ b ≠ 0 ∧
          algebraMap (W.presheaf.stalk p) W.functionField a =
            f * algebraMap (W.presheaf.stalk p) W.functionField b ∧
          D p = quotientLength a - quotientLength b
      else D p = 0

noncomputable def rationalEquivalence (X : Scheme) : AddSubgroup (X →₀ ℤ) :=
  AddSubgroup.closure {c | ∃ (W : Scheme) (_ : IsIntegral W) (i : W ⟶ X) (_ : IsClosedImmersion i)
    (D : W →₀ ℤ), IsPrincipalCycle W D ∧ c = D.mapDomain i}

noncomputable abbrev ChowGroup (X : Scheme) := (X →₀ ℤ) ⧸ rationalEquivalence X

noncomputable def fundamentalClass {X Z : Scheme} (i : Z ⟶ X) [IsNoetherian Z] :
    ChowGroup X := by
  classical
  let points := (genericPoints.finite (finite_irreducibleComponents_of_isNoetherian (X := Z))).toFinset
  exact QuotientAddGroup.mk' (rationalEquivalence X)
    ((∑ p ∈ points, Finsupp.single p (1 : ℤ)).mapDomain i)

/--
Piotr Achinger, https://mathoverflow.net/questions/107271.

Does every nonempty smooth closed subvariety of a smooth proper complex toric variety have
nonzero fundamental class? The reference to general complex algebraic varieties and the
Kähler comparison specify the base field. The question asks for the fundamental class of
the subvariety in the ambient proper variety, using the closed inclusion to push the class
forward. The example of the union of two disjoint curves allows smooth disconnected
subvarieties. The question's Kähler positivity argument presupposes a nonempty subvariety.

The equality of homology and Chow groups in the question permits using the integral Chow
group summed over all dimensions. Points index integral closed subschemes via their closures.
Each component of the smooth subvariety contributes with multiplicity one. For the toric
condition, the multiplication on the dense split torus extends to its product with the variety.
Agreement on the dense torus implies the action axioms for the smooth separated variety.

Numerical controls used the two rays of the projective line to compare the degree of a point
(one) with the degree of the character divisor (zero). For the fan in Example 4.1 of Fujino
and Sato, the ten maximal cones matched the subdivisions of the projective three-space fan
and each had determinant of absolute value one. No maximal cone contained two of the walls
(1,7), (2,5), and (3,6). The sum of the character divisors on the orbit closures for rays
5, 6, and 7 had coefficient one on each of those walls and zero on every other wall.
https://www.math.kyoto-u.ac.jp/~fujino/toric-projectivity11.pdf

Not stated here: the later question about arbitrary smooth proper varieties and rational
homology, since the original toric question is the one in the title.
-/
theorem main :
    ∀ {X Z : Scheme} (s : X ⟶ ComplexBase) [Smooth s] [IsProper s],
      IsToric s → ∀ (i : Z ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ s)],
        Nonempty Z →
        letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ s)
        letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (i ≫ s)
        letI : IsNoetherian Z := ⟨⟩
        fundamentalClass i ≠ 0 := by
  sorry

end OMA.S_mo_107271
