import Mathlib

namespace OMA.S_mo_374540

abbrev Series (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  MvPowerSeries (Fin n) (PadicInt p)

noncomputable def coordinateIdeal (p : ℕ) [Fact p.Prime] (n k : ℕ) : Ideal (Series p n) :=
  Ideal.span (Set.range fun i : {i : Fin n // k ≤ i.val} => MvPowerSeries.X i.val)

noncomputable abbrev Integers (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra (PadicInt p) K] :=
  integralClosure (PadicInt p) K

/--
MathOverflow 374540, asked by ali.
https://mathoverflow.net/questions/374540

A flat integral closed formal subscheme of the formal n-disc lies in the first k
coordinate directions if all its points over rings of integers of finite extensions
of the p-adic field lie there.

The closed immersion of flat integral formal schemes in the first sentence is
presented by the quotient of the ambient power series ring by a prime ideal I,
with flatness imposed on that quotient over the p-adic integers. The formal discs
and their quotients carry the maximal-ideal-adic topology. The inclusion of the
k-variable disc inside the n-variable disc in that sentence means 0 ≤ k ≤ n
with all variables after the first k set to zero. Its defining ideal is
coordinateIdeal, and the quotient by it is the k-variable power series ring.

The phrase for every finite extension of the p-adic field is expressed by finite
field algebras over Padic p. The ring of integers is the integral closure of
PadicInt p, with the coefficient action induced through Padic p. Points over that
ring of integers are local algebra homomorphisms from the quotient coordinate
ring. For these complete local rings locality is equivalent to continuity for
the maximal-ideal-adic topologies. The inclusion of point sets is written as
factorization of each point after precomposition with the quotient map from the
ambient ring. The conclusion is factorization of that quotient map itself.

As a finite residue check on the coordinate convention, for p = 3, n = 2,
and k = 1, the pairs of multiples of 3 modulo 9 were enumerated. The quotient
by t₂ gave exactly the three pairs with second coordinate 0. The quotient by
t₂ - 3 gave the three pairs with second coordinate 3, disjoint from the first set.
-/
theorem main :
    ∀ (p n k : ℕ) [Fact p.Prime], k ≤ n →
    ∀ (I : Ideal (Series p n)) [I.IsPrime] [Module.Flat (PadicInt p) (Series p n ⧸ I)],
    (∀ (K : Type*) [Field K] [Algebra (Padic p) K] [FiniteDimensional (Padic p) K]
      [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K],
      ∀ (f : (Series p n ⧸ I) →ₐ[PadicInt p] Integers p K), IsLocalHom f →
        ∃ g : (Series p n ⧸ coordinateIdeal p n k) →ₐ[PadicInt p] Integers p K,
          IsLocalHom g ∧
            g.comp (Ideal.Quotient.mkₐ (PadicInt p) (coordinateIdeal p n k)) =
            f.comp (Ideal.Quotient.mkₐ (PadicInt p) I)) →
    ∃ g : (Series p n ⧸ coordinateIdeal p n k) →ₐ[PadicInt p] (Series p n ⧸ I),
      IsLocalHom g ∧
        g.comp (Ideal.Quotient.mkₐ (PadicInt p) (coordinateIdeal p n k)) =
        Ideal.Quotient.mkₐ (PadicInt p) I := by
  sorry

end OMA.S_mo_374540
