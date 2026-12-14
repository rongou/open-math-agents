import OMAStatements.S_mo_282814
import Mathlib

/-!
The norm `v ↦ ∑ γ, b γ v` lands in the invariants of `b` (reindex the sum by left
multiplication) and intertwines the restricted action of the fixed subgroup, since
`b γ (A.ρ g v) = A.ρ (a γ g) (b γ v) = A.ρ g (b γ v)` for `g` fixed by every `a γ`.
This gives the coefficient morphism `N`, and `F n` is the functorial map in cohomology.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282814.main := by
  intro k G Γ _ _ _ A a b h _
  have hinv : ∀ v : A, (∑ γ : Γ, b γ v) ∈ b.invariants := by
    intro v
    rw [Representation.mem_invariants]
    intro γ'
    rw [map_sum]
    have hm : ∀ γ, b γ' (b γ v) = b (γ' * γ) v := fun γ => by rw [map_mul]; rfl
    simp only [hm]
    exact Fintype.sum_equiv (Equiv.mulLeft γ') _ _ (fun γ => rfl)
  let L : A →ₗ[k] b.invariants := LinearMap.codRestrict b.invariants (∑ γ : Γ, b γ)
    (fun v => by rw [LinearMap.sum_apply]; exact hinv v)
  have hf : ∀ (g : OMA.S_mo_282814.fixedGroup a) (v : A),
      L ((Rep.res (OMA.S_mo_282814.fixedGroup a).subtype A).ρ g v) =
        (OMA.S_mo_282814.fixedRep A a b h).ρ g (L v) := by
    intro g v
    apply Subtype.ext
    show (∑ γ : Γ, b γ) (A.ρ g.1 v) = A.ρ g.1 ((∑ γ : Γ, b γ) v)
    have hg : ∀ γ, a γ g.1 = g.1 := g.2
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    simp only [h, hg]
  obtain ⟨N, hN⟩ : ∃ N : Rep.res (OMA.S_mo_282814.fixedGroup a).subtype A ⟶
      OMA.S_mo_282814.fixedRep A a b h,
      ∀ v : A, (N.hom v : b.invariants).val = ∑ γ : Γ, b γ v := by
    refine ⟨Rep.ofHom (L.intertwiningMap_of_isIntertwiningMap _ _ hf), fun v => ?_⟩
    show (∑ γ : Γ, b γ) v = _
    rw [LinearMap.sum_apply]
  exact ⟨N, hN, fun n => groupCohomology.map (OMA.S_mo_282814.fixedGroup a).subtype N n,
    fun _ => rfl⟩
