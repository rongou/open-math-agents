import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Compact G-ENRs and Euler characteristic strata in X^K / NK

Source: https://mathoverflow.net/questions/352462

For a compact topological group `G` acting continuously on a compact Hausdorff space `X`
and a closed subgroup `K ≤ G` with normalizer `NK = N_G(K)`:
1. Every isotropy group `G_x` is automatically closed in `G`, and `NK` is closed (hence compact).
2. Assuming `X^K` has finitely many isotropy types on which subconjugacy is antisymmetric up to
   conjugacy (as holds for compact Lie groups and compact `G`-ENRs), each orbit-type stratum
   `X^K_{(H)} / NK` is explicitly the difference `X_H \ Y_H` of the closed compact pair
   `Y_H ⊆ X_H` in `X^K / NK`, where `X_H` is the image of `X^K_{≥ (H)}` and `Y_H` is the
   image of `X^K_{> (H)}`.

Credit: @yhay81
-/

namespace OMA.S_mo_352462

/-- Conjugacy of two subgroups of `G`. -/
def IsConjSubgroup {G : Type*} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, ∀ a : G, a ∈ H₁ ↔ g * a * g⁻¹ ∈ H₂

/-- Subconjugacy `H₁ ≲ H₂` of two subgroups of `G`. -/
def SubConjSubgroup {G : Type*} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, ∀ h ∈ H₁, g * h * g⁻¹ ∈ H₂

/-- The fixed-point set `X^K` of a subgroup `K ≤ G` acting on `X`. -/
def fixedSet {G X : Type*} [Group G] [MulAction G X] (K : Subgroup G) : Set X :=
  {x : X | ∀ k ∈ K, k • x = x}

/-- Action of the normalizer `N_G(K)` on the fixed-point subspace `X^K`. -/
instance normalizerAction {G X : Type*} [Group G] [MulAction G X] (K : Subgroup G) :
    MulAction (Subgroup.normalizer (K : Set G)) (fixedSet (X := X) K) where
  smul n x := ⟨(n : G) • (x : X), by
    intro k hk
    have hconj : (n : G)⁻¹ * k * (n : G) ∈ (K : Set G) := by
      have hn := n.2 ((n : G)⁻¹ * k * (n : G))
      have h1 : (n : G) * ((n : G)⁻¹ * k * (n : G)) * (n : G)⁻¹ = k := by
        simp [mul_assoc]
      rw [hn, h1]
      exact hk
    calc k • ((n : G) • (x : X))
        = (k * (n : G)) • (x : X) := by rw [mul_smul]
      _ = ((n : G) * ((n : G)⁻¹ * k * (n : G))) • (x : X) := by
            congr 1; simp [mul_assoc]
      _ = (n : G) • (((n : G)⁻¹ * k * (n : G)) • (x : X)) := by rw [mul_smul]
      _ = (n : G) • (x : X) := by rw [x.2 _ hconj]⟩
  one_smul x := Subtype.ext (one_smul G (x : X))
  mul_smul n₁ n₂ x := Subtype.ext (mul_smul (n₁ : G) (n₂ : G) (x : X))

/-- Points of `X^K` whose isotropy group contains a conjugate of `H`. -/
def geStratum {G X : Type*} [Group G] [MulAction G X] (K H : Subgroup G) :
    Set (fixedSet (X := X) K) :=
  {x | SubConjSubgroup H (MulAction.stabilizer G (x : X))}

/-- Points of `X^K` whose isotropy group is conjugate to `H`. -/
def eqStratum {G X : Type*} [Group G] [MulAction G X] (K H : Subgroup G) :
    Set (fixedSet (X := X) K) :=
  {x | IsConjSubgroup H (MulAction.stabilizer G (x : X))}

/-- Points of `X^K` whose isotropy group strictly contains a conjugate of `H`. -/
def gtStratum {G X : Type*} [Group G] [MulAction G X] (K H : Subgroup G) :
    Set (fixedSet (X := X) K) :=
  geStratum K H \ eqStratum K H

theorem main :
    ∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
      (K : Subgroup G),
      IsClosed (K : Set G) →
      (∀ x : X, IsClosed (MulAction.stabilizer G x : Set G)) ∧
      IsClosed (Subgroup.normalizer (K : Set G) : Set G) ∧
      (∀ (S : Finset (Subgroup G)),
        (∀ x : fixedSet (X := X) K,
          ∃ H' ∈ S, IsConjSubgroup H' (MulAction.stabilizer G (x : X))) →
        (∀ H₁ H₂ : Subgroup G,
          SubConjSubgroup H₁ H₂ → SubConjSubgroup H₂ H₁ → IsConjSubgroup H₁ H₂) →
        ∀ (H : Subgroup G),
          let π : fixedSet (X := X) K →
              Quotient (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
                (fixedSet (X := X) K)) :=
            Quotient.mk (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
              (fixedSet (X := X) K))
          let XH := π '' geStratum K H
          let YH := π '' gtStratum K H
          IsClosed XH ∧ IsCompact XH ∧ IsClosed YH ∧ IsCompact YH ∧
            YH ⊆ XH ∧ XH \ YH = π '' eqStratum K H) := by
  sorry

end OMA.S_mo_352462
