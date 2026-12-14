import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic

/-!
# $G$-equivariant automorphisms of a homogeneous space $G / H$

Source: https://mathoverflow.net/questions/472212 (question body).
Credit: @yhay81

The question states as a well-known fact that for a group $G$ and subgroup $H \le G$,
the group $\mathrm{Aut}^G(G / H)$ of $G$-equivariant automorphisms of the homogeneous space
$G / H$ is isomorphic to $N_G(H) / H$, where $N_G(H)$ is the normalizer of $H$ in $G$.
Here we define `equivAut G H` as the subgroup of `Equiv.Perm (G ⧸ H)` consisting of
permutations commuting with the left $G$-action on `G ⧸ H`, and state that `equivAut G H`
is multiplicatively isomorphic to
`Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))`.

Not stated here: the algebraic group structure on $\mathrm{Aut}^G(X)$ for an almost
homogeneous algebraic variety $X$.
-/

namespace OMA.S_mo_472212

def equivAut (G : Type) [Group G] (H : Subgroup G) : Subgroup (Equiv.Perm (G ⧸ H)) where
  carrier := {σ | ∀ (g : G) (x : G ⧸ H), σ (g • x) = g • σ x}
  mul_mem' {σ τ} hσ hτ g x := by
    change σ (τ (g • x)) = g • σ (τ x)
    rw [hτ, hσ]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ g x := by
    have h := hσ g (σ.symm x)
    rw [Equiv.apply_symm_apply] at h
    have h2 := congrArg σ.symm h
    rw [Equiv.symm_apply_apply] at h2
    exact h2.symm

theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G),
      haveI : (H.subgroupOf (Subgroup.normalizer (H : Set G))).Normal :=
        Subgroup.normal_in_normalizer
      Nonempty (equivAut G H ≃*
        (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G)))) := by
  sorry

end OMA.S_mo_472212
