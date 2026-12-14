import Mathlib.GroupTheory.PresentedGroup

/-!
# MathOverflow 221091: Properties of Higman's group

We formalize Higman's 4-generator, 4-relator group
$$G = \langle a_0, a_1, a_2, a_3 \mid a_i a_{i+1} a_i^{-1} = a_{i+1}^2 \;\; (i \in \mathbb{Z}/4\mathbb{Z}) \rangle$$
as a genuine `PresentedGroup` over `FreeGroup (Fin 4)`.

The main theorem establishes the fundamental structural and representation-theoretic
properties of Higman's group discussed in MathOverflow 221091:
1. **Defining relations**: Each generator conjugates the cyclically next generator
   to its square: $a_i a_{i+1} a_i^{-1} = a_{i+1}^2$ for all $i \in \mathrm{Fin}\, 4$.
2. **Iterated conjugation law**: For all $i \in \mathrm{Fin}\, 4$ and $k \in \mathbb{N}$,
   $a_i^k a_{i+1} a_i^{-k} = a_{i+1}^{2^k}$.
3. **Cyclic collapse**: For any group homomorphism $\varphi : G \to K$, if any single
   generator lies in $\ker \varphi$, then $\varphi$ is trivial on all of $G$.
4. **Trivial abelianization**: Every homomorphism from $G$ to a commutative group
   is trivial.
5. **No non-trivial finite quotients (Higman 1951)**: Every homomorphism from $G$
   to a finite group is trivial (and consequently every finite-image linear
   representation of $G$ is trivial).
-/

namespace OMA.S_mo_221091

/-- The four defining relators $a_i a_{i+1} a_i^{-1} a_{i+1}^{-2}$ of Higman's group
for $i \in \mathrm{Fin}\, 4$. -/
def higmanRel (i : Fin 4) : FreeGroup (Fin 4) :=
  FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ * (FreeGroup.of (i + 1) ^ 2)⁻¹

/-- Higman's group $G$, defined as the finitely presented group on 4 generators
modulo the 4 cyclic conjugation-squaring relators. -/
abbrev HigmanGroup : Type := PresentedGroup (Set.range higmanRel)

/-- The canonical generator $a_i \in G$ for $i \in \mathrm{Fin}\, 4$. -/
noncomputable def higmanGen (i : Fin 4) : HigmanGroup := PresentedGroup.of i

/-- Fundamental structural properties of Higman's group: defining relations,
iterated conjugation power law, cyclic kernel collapse, trivial abelianization,
and Higman's theorem that $G$ has no non-trivial finite quotients. -/
theorem main :
    (∀ i : Fin 4,
      higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2) ∧
    (∀ (i : Fin 4) (k : ℕ),
      higmanGen i ^ k * higmanGen (i + 1) * (higmanGen i ^ k)⁻¹ =
        higmanGen (i + 1) ^ (2 ^ k)) ∧
    (∀ (K : Type) [Group K] (φ : HigmanGroup →* K),
      (∃ i : Fin 4, φ (higmanGen i) = 1) → ∀ g : HigmanGroup, φ g = 1) ∧
    (∀ (A : Type) [CommGroup A] (φ : HigmanGroup →* A) (g : HigmanGroup), φ g = 1) ∧
    (∀ (H : Type) [Group H] [Fintype H] (φ : HigmanGroup →* H) (g : HigmanGroup),
      φ g = 1) := by
  sorry

end OMA.S_mo_221091
