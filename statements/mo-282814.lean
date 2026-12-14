import Mathlib

/-! # group automorphism and cohomology of fixed subgroup
Source: https://mathoverflow.net/questions/282814

We answer in the discrete-group case, over any commutative coefficient ring.
The comparison is restriction followed by the coefficient norm; no division by
 the order of the finite acting group is required. -/

namespace OMA.S_mo_282814

universe u
variable {k G Γ : Type u} [CommRing k] [Group G] [Group Γ]

/-- The subgroup fixed by the action by group automorphisms. -/
def fixedGroup (a : Γ →* MulAut G) : Subgroup G where
  carrier := {g | ∀ γ, a γ g = g}
  one_mem' := fun γ => map_one (a γ)
  mul_mem' := fun hx hy γ => by rw [map_mul, hx γ, hy γ]
  inv_mem' := fun hx γ => by rw [map_inv, hx γ]

/-- The fixed coefficients, with the restricted group action. -/
noncomputable def fixedRep (A : Rep.{u} k G) (a : Γ →* MulAut G) (b : Representation k Γ A)
    (h : ∀ γ g v, b γ (A.ρ g v) = A.ρ (a γ g) (b γ v)) : Rep k (fixedGroup a) :=
  Rep.of (X := b.invariants) {
    toFun := fun g : fixedGroup a => (A.ρ g.1).restrict (p := b.invariants) (q := b.invariants) (fun v hv => by
      intro γ
      rw [h, g.2 γ, hv γ])
    map_one' := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change A.ρ 1 v.1 = v.1
      simp
    map_mul' := by
      intro g g'
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change A.ρ (g.1 * g'.1) v.1 = A.ρ g.1 (A.ρ g'.1 v.1)
      rw [map_mul]
      rfl }

/-- Restriction and the coefficient norm give comparison maps
`Hⁿ(G,A) → Hⁿ(G^Γ,A^Γ)` in every degree. The displayed norm formula
specifies the coefficient morphism, rather than merely asserting existence
of some (possibly arbitrarily chosen zero) morphism. -/
theorem main :
    ∀ (A : Rep.{u} k G) (a : Γ →* MulAut G) (b : Representation k Γ A)
      (h : ∀ γ g v, b γ (A.ρ g v) = A.ρ (a γ g) (b γ v)) [Fintype Γ],
    ∃ N : Rep.res (fixedGroup a).subtype A ⟶ fixedRep A a b h,
      (∀ v : A, (N.hom v : b.invariants).val = ∑ γ : Γ, b γ v) ∧
      ∃ F : ∀ n : ℕ, groupCohomology A n ⟶ groupCohomology (fixedRep A a b h) n,
        ∀ n, F n = groupCohomology.map (fixedGroup a).subtype N n := by sorry

end OMA.S_mo_282814
