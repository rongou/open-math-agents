import Mathlib

/-!
# Specialization of the ordinary filtration at a split multiplicative point
Source: https://mathoverflow.net/questions/237436
Greenberg and Stevens, pp. 422 and 425, Definition (3.8) and sequence (3.19).

We prove the local assertion uniformly over coefficient rings and groups.
Take R to be the localized ordinary Hecke algebra, k its residue map to K,
M the localized family and V the representation of f. The known middle
specialization gives the surjective equivariant semilinear map red.
Only surjectivity is needed because the two outside terms have rank one.

In (3.19), i and q are the two arrows, alpha is chi₀ eta phi⁻¹ and phi
is unramified. For the local Galois group G and inertia I, the cyclotomic
character chi is nontrivial on I (local reciprocity on principal units).
In bases of the two lines in (3.8a), j and p are the inclusion of V_f^0(1)
and projection to V_f^et. They are lines since (3.8b) gives equal dimensions
and the middle term has dimension two. No compatibility of the filtrations
is given. The conclusion identifies both characters and both arrows, with
nonzero changes of basis a and b on the two residue lines.
-/

namespace OMA.S_mo_237436

theorem main :
    ∀ {R K G M V : Type*} [CommRing R] [Field K] [Group G]
      [AddCommGroup M] [Module R M] [AddCommGroup V] [Module K V]
      (k : R →+* K) (I : Subgroup G)
      (rho : Representation R G M) (tau : Representation K G V)
      (alpha phi : G →* R) (chi : G →* K)
      (i : R →ₗ[R] M) (q : M →ₗ[R] R)
      (j : K →ₗ[K] V) (p : V →ₗ[K] K) (red : M →ₛₗ[k] V),
      Function.Injective i → Function.Exact i q → Function.Surjective q →
      (∀ g x, rho g (i x) = i (alpha g * x)) →
      (∀ g m, q (rho g m) = phi g * q m) →
      (∀ g ∈ I, phi g = 1) → (∃ g ∈ I, chi g ≠ 1) →
      Function.Injective j → Function.Exact j p → Function.Surjective p →
      (∀ g x, tau g (j x) = j (chi g * x)) →
      (∀ g v, p (tau g v) = p v) →
      Function.Surjective red → (∀ g m, red (rho g m) = tau g (red m)) →
      (∀ g, k (alpha g) = chi g) ∧ (∀ g, k (phi g) = 1) ∧
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
        (∀ x, red (i x) = j (a * k x)) ∧
        (∀ m, p (red m) = b * k (q m)) := by
  sorry

end OMA.S_mo_237436
