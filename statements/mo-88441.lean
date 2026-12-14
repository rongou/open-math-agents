import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# MathOverflow 88441: Centralizers of group actions

We formalize the double-centralizer (bicentralizer) theory for faithful group
actions `G ↷ X` inside permutation and automorphism groups `Aut ≤ Equiv.Perm X`:

1. **Galois / Bicentralizer Closure**: For every subgroup `H` of a group `Γ`,
   `H ≤ C(C(H))`, `C(C(C(H))) = C(H)`, and `C(C(H)) = H` holds if and only if
   `H` is itself the centralizer of some subgroup `K ≤ Γ`.
2. **Regular Action & Bi-Invariant Automorphisms**: For every group `G`, the
   left-translation action `L(G) ≤ Equiv.Perm G` is faithful, its centralizer
   is the right-translation subgroup `R(G)`, the centralizer of `R(G)` is `L(G)`,
   and the same holds relative to any ambient automorphism subgroup
   `Aut ≤ Equiv.Perm G` containing `L(G)` and `R(G)` (such as `Aut(G, μ)` for
   any bi-invariant measure `μ`, including Haar measure on a compact group).
3. **Simply Transitive Criterion**: Every simply transitive (free and transitive)
   group action `φ : G →* Equiv.Perm X` on a nonempty type `X` is faithful and
   satisfies `C(C(φ.range)) = φ.range`.
4. **Finite Counterexamples**: On `Fin 4`, there exist both a non-transitive
   faithful subgroup `H₁` and a transitive faithful subgroup `H₂` (with trivial
   centralizer) for which `C(C(H)) ≠ H`.
-/

namespace OMA.S_mo_88441

/-- Left translation homomorphism `G →* Equiv.Perm G`, sending `g` to `x ↦ g * x`. -/
def leftMulHom (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := by
    ext x
    exact one_mul x
  map_mul' g h := by
    ext x
    exact mul_assoc g h x

/-- The subgroup of right translations `x ↦ x * g` inside `Equiv.Perm G`. -/
def rightMulSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := {σ | ∃ g : G, σ = Equiv.mulRight g}
  mul_mem' := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    ext x
    exact mul_assoc x h g
  one_mem' := ⟨1, by ext x; exact (mul_one x).symm⟩
  inv_mem' := by
    rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    ext x
    rfl

theorem main :
    (∀ {Γ : Type} [Group Γ] (H : Subgroup Γ),
      H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) ∧
      Subgroup.centralizer
        (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) : Set Γ) =
        Subgroup.centralizer (H : Set Γ) ∧
      (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) = H ↔
        ∃ K : Subgroup Γ, H = Subgroup.centralizer (K : Set Γ))) ∧
    (∀ {G : Type} [Group G],
      Function.Injective (leftMulHom G) ∧
      Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) = rightMulSubgroup G ∧
      Subgroup.centralizer (rightMulSubgroup G : Set (Equiv.Perm G)) = (leftMulHom G).range ∧
      Subgroup.centralizer
        (Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) : Set (Equiv.Perm G)) =
        (leftMulHom G).range ∧
      ∀ Aut : Subgroup (Equiv.Perm G),
        (leftMulHom G).range ≤ Aut → rightMulSubgroup G ≤ Aut →
        Aut ⊓ Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) =
          rightMulSubgroup G ∧
        Aut ⊓ Subgroup.centralizer
          ((Aut ⊓ Subgroup.centralizer ((leftMulHom G).range : Set (Equiv.Perm G)) :
            Subgroup (Equiv.Perm G)) : Set (Equiv.Perm G)) =
          (leftMulHom G).range) ∧
    (∀ {G X : Type} [Group G] (_ : Nonempty X) (φ : G →* Equiv.Perm X),
      (∀ x y : X, ∃! g : G, φ g x = y) →
      Function.Injective φ ∧
      Subgroup.centralizer (Subgroup.centralizer (φ.range : Set (Equiv.Perm X)) : Set (Equiv.Perm X)) =
        φ.range) ∧
    (∃ H₁ : Subgroup (Equiv.Perm (Fin 4)),
      H₁ < Subgroup.centralizer (Subgroup.centralizer (H₁ : Set (Equiv.Perm (Fin 4))) :
        Set (Equiv.Perm (Fin 4)))) ∧
    (∃ H₂ : Subgroup (Equiv.Perm (Fin 4)),
      (∀ x y : Fin 4, ∃ σ ∈ H₂, σ x = y) ∧
      Subgroup.centralizer (H₂ : Set (Equiv.Perm (Fin 4))) = ⊥ ∧
      Subgroup.centralizer (Subgroup.centralizer (H₂ : Set (Equiv.Perm (Fin 4))) :
        Set (Equiv.Perm (Fin 4))) = ⊤ ∧
      H₂ ≠ ⊤) := by
  sorry

end OMA.S_mo_88441
