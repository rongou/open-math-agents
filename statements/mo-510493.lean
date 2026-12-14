import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Exactness of `G`-invariants when `|G|` is invertible in the base ring

Source: https://mathoverflow.net/questions/510493 (comment by Jon Pridham).
The comment remarks that taking `S_n`-(co)invariants is exact in characteristic `0`. We
formalize the exactness of the `G`-invariants functor for any finite group `G` and commutative
ring `k` in which `(Fintype.card G : k)` is a unit: for any short exact sequence
`0 → A →[f] B →[g] C → 0` of `k`-linear `G`-representations (`f` injective, `g` surjective,
`ker g = range f`), the induced sequence on `G`-fixed points is exact — in particular,
`f` restricts injectively to fixed points, `g b = 0 ↔ ∃ a ∈ A^G, f a = b` for `b ∈ B^G`,
and every `c ∈ C^G` lifts to some `b ∈ B^G` with `g b = c`.
Credit: @yhay81

Not stated here: the main question of finding an explicit simplicial free commutative
`k`-algebra resolution of `k[x_1, ..., x_n] / (x_1, ..., x_n)^k`.
-/

namespace OMA.S_mo_510493

theorem main :
    ∀ (G k A B C : Type) [Group G] [Fintype G] [CommRing k]
      [AddCommGroup A] [Module k A] [DistribMulAction G A] [SMulCommClass G k A]
      [AddCommGroup B] [Module k B] [DistribMulAction G B] [SMulCommClass G k B]
      [AddCommGroup C] [Module k C] [DistribMulAction G C] [SMulCommClass G k C]
      (f : A →ₗ[k] B) (g : B →ₗ[k] C),
      IsUnit (Fintype.card G : k) →
      (∀ (h : G) (a : A), f (h • a) = h • f a) →
      (∀ (h : G) (b : B), g (h • b) = h • g b) →
      Function.Injective f →
      Function.Surjective g →
      (∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) →
      (∀ a : A, (∀ h : G, h • a = a) → ∀ h : G, h • f a = f a) ∧
      (∀ b : B, (∀ h : G, h • b = b) →
        (g b = 0 ↔ ∃ a : A, (∀ h : G, h • a = a) ∧ f a = b)) ∧
      (∀ c : C, (∀ h : G, h • c = c) →
        ∃ b : B, (∀ h : G, h • b = b) ∧ g b = c) := by
  sorry

end OMA.S_mo_510493
