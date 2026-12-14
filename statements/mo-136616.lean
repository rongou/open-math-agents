import Mathlib.Algebra.DualNumber

/-! # Kodaira-Spencer map and versal deformation over smooth vs non-reduced bases
Source: https://mathoverflow.net/questions/136616
Credit: @yhay81

As explained in the answer and Jason Starr's comment, the Kodaira-Spencer map
for a versal deformation `Def(X)` is bijective when the base is allowed to be
a non-reduced analytic space / scheme (since tangent vectors are maps from
`Spec(k[ε]/(ε²)) = Spec(DualNumber k)`), but NOT when bases are restricted to
smooth (reduced) spaces without assuming unobstructedness:
If the deformation hull is `R = DualNumber k` (all first-order deformations
obstructed), then:
1. For every reduced commutative `k`-algebra `S` (modeling a smooth base),
   every `k`-algebra homomorphism `f : DualNumber k →ₐ[k] S` kills `ε` and
   equals `(Algebra.ofId k S).comp (TrivSqZeroExt.fstHom k k k)` (so `Spec(k)`
   is versal among all reduced/smooth bases).
2. Yet the Zariski tangent space of `Spec(k)` (`k →ₐ[k] DualNumber k`) is a
   singleton, whereas the Zariski tangent space of `Spec(DualNumber k)`
   (`DualNumber k →ₐ[k] DualNumber k`) is in bijection with `k` (so they are
   not in bijection, showing the Kodaira-Spencer map fails to be surjective).
-/
namespace OMA.S_mo_136616

theorem main :
    ∀ (k : Type) [Field k],
      (∀ (S : Type) [CommRing S] [Algebra k S] [IsReduced S]
        (f : DualNumber k →ₐ[k] S),
        f DualNumber.eps = 0 ∧
        f = (Algebra.ofId k S).comp (TrivSqZeroExt.fstHom k k k)) ∧
      Subsingleton (k →ₐ[k] DualNumber k) ∧
      Nonempty ((DualNumber k →ₐ[k] DualNumber k) ≃ k) ∧
      ¬ Nonempty ((k →ₐ[k] DualNumber k) ≃ (DualNumber k →ₐ[k] DualNumber k)) := by
  sorry

end OMA.S_mo_136616
