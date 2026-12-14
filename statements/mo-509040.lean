import Mathlib

namespace OMA.S_mo_509040

universe u v

abbrev ProjectivePoints (k : Type u) [Field k] (m : ℕ) :=
  Projectivization k (Fin (m + 1) → k)

/-- A permutation induced by an invertible semilinear map. -/
def IsProjectiveSemilinear {k : Type u} [Field k] {m : ℕ}
    (g : Equiv.Perm (ProjectivePoints k m)) : Prop :=
  ∃ (σ : k ≃+* k)
    (f : (Fin (m + 1) → k) →ₛₗ[σ.toRingHom] (Fin (m + 1) → k))
    (hf : Function.Bijective f),
    ∀ x, g x = Projectivization.map f hf.injective x

def FreeSubgroupsBounded (k : Type u) [Field k] (m C : ℕ) : Prop :=
  ∀ G : Subgroup (Equiv.Perm (ProjectivePoints k m)),
    (∀ g : G, IsProjectiveSemilinear g.val) →
    (∀ (g : G) (x : ProjectivePoints k m), g.val x = x → g = 1) →
    Cardinal.mk G < (C : Cardinal)

/--
THC, Group actions which survive the Lefschetz Principle.
https://mathoverflow.net/questions/509040

Fix a positive projective dimension and a finite bound C. If every freely acting
subgroup of the projective semilinear group over one algebraically closed field of
characteristic zero has order strictly less than C, does the same bound hold over
every algebraically closed field of characteristic zero?

The phrase ‘some fixed positive integer m’ gives the same m on both sides and
requires 0 < m. Points of PG(m,k) are the lines in k^(m + 1), and PΓL is realized
as the permutations induced by invertible semilinear maps with arbitrary field
automorphisms, as in the second bullet. A subgroup of PΓL is represented by a
subgroup of point permutations all of whose elements have this form. Freeness
means that any group element fixing a point is the identity. The phrase ‘for some constant C (say C = 4)’
is read as a finite integer bound, with the same C in the hypothesis and
conclusion. Group order is a cardinal, so an infinite subgroup exceeds every
finite bound. The opening ‘say, k ≅ ℚ̄’ is an example of the source field.

Controls. On the five points of PG(1,𝔽₄), enumeration gave 60 distinct linear
and 60 distinct Frobenius-twisted permutations with disjoint images. A cyclic
subgroup of order five passed the pointwise freeness check and the bound C = 6,
and failed the strict bound C = 5. Over ℚ̄, for 624 nonzero pairs of Gaussian
integers with real and imaginary parts from −2 to 2, cross multiplication
found no point fixed by [x:y] ↦ [−conj(y):conj(x)], and its square negated each
representative, giving the identity on points.

Not stated here: the transfer of sharp-transitivity nonexistence from the first
bullet, which the question asks to treat separately.
-/
theorem main :
    ∀ (m C : ℕ), 0 < m →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      (K : Type v) [Field K] [IsAlgClosed K] [CharZero K],
      FreeSubgroupsBounded k m C → FreeSubgroupsBounded K m C := by
  sorry

end OMA.S_mo_509040
