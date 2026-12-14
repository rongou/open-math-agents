import Mathlib

namespace OMA.S_mo_189118

/-- The subalgebra of `G`-invariant elements `A^G` of a `k`-algebra `A`. -/
def invariantSubalgebra (k G A : Type) [CommRing k] [CommRing A] [Algebra k A]
    [Group G] [MulSemiringAction G A] [SMulCommClass G k A] : Subalgebra k A where
  carrier := {a : A | ∀ g : G, g • a = a}
  mul_mem' ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one g
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  algebraMap_mem' r g := by rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- For a finite group `G` acting by `k`-algebra automorphisms on a commutative `k`-algebra `A`,
the classical quotient `Spec(A^G)` satisfies the coarse moduli space properties for `[Spec(A)/G]`:
(1) universal property as a categorical quotient (every `G`-invariant `k`-algebra map factors
    uniquely through `A^G ↪ A`),
(2) surjectivity of `Spec(A) → Spec(A^G)`, and
(3) the fibers of `Spec(A) → Spec(A^G)` are precisely the `G`-orbits. -/
theorem main :
    ∀ {k G A : Type} [CommRing k] [CommRing A] [Algebra k A]
      [Group G] [Finite G] [MulSemiringAction G A] [SMulCommClass G k A],
      (∀ {B : Type} [CommRing B] [Algebra k B] (f : B →ₐ[k] A),
        (∀ (b : B) (g : G), g • f b = f b) →
          ∃! f' : B →ₐ[k] invariantSubalgebra k G A,
            (invariantSubalgebra k G A).val.comp f' = f) ∧
      Function.Surjective
        (PrimeSpectrum.comap (invariantSubalgebra k G A).val.toRingHom) ∧
      (∀ p q : PrimeSpectrum A,
        PrimeSpectrum.comap (invariantSubalgebra k G A).val.toRingHom p =
            PrimeSpectrum.comap (invariantSubalgebra k G A).val.toRingHom q ↔
          ∃ g : G, p.asIdeal = Ideal.map (MulSemiringAction.toRingHom G A g) q.asIdeal) := by
  sorry

end OMA.S_mo_189118
