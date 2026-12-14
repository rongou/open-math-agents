import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1
import Mathlib

/-!
# Radó induction with boundary-regular chart cores

The first lemma selects a finite cover by the compact concentric cores of disk and half-disk charts. The second absorbs one such core while keeping a regular partial triangulation. These are the finite-cover and one-chart steps of the bordered Radó construction.
-/
open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let Core (K : Set M) := ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ D b),
    (∀ y : U, y.1 ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
      b = true ∧ (h y).1 0 = 0) ∧
    K = Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}
  ∃ (I : Finset (Set M)), (∀ K ∈ I, Core K) ∧ (⋃ K ∈ I, K) = Set.univ

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let Core (K : Set M) := ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ D b),
    (∀ y : U, y.1 ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
      b = true ∧ (h y).1 0 = 0) ∧
    K = Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}
  let Absorbed (A : Set M) := IsCompact A ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Finset V))
      (e : {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} → M),
      (∀ t ∈ F, t.card = 3) ∧ IsEmbedding e ∧ A ⊆ interior (Set.range e) ∧
      (∀ d ∈ F.biUnion (fun t => t.powersetCard 2), (F.filter (d ⊆ ·)).card ≤ 2) ∧
      ∀ t ∈ F, ∃ b : Finset V, b ⊆ t ∧ b.card ≤ 2 ∧
        ∀ x, (∀ v ∉ t, x.1 v = 0) → (e x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
          ∀ v ∉ b, x.1 v = 0)
  ∀ A K, Absorbed A → Core K → Absorbed (A ∪ K)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1.H1 := by
  intro cores absorb M _ _ _ _ _ _
  classical
  let E : Type := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) : Set E := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let Core (K : Set M) : Prop := ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ D b),
    (∀ y : U, y.1 ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
      b = true ∧ (h y).1 0 = 0) ∧
    K = Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}
  let Absorbed (A : Set M) : Prop := IsCompact A ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Finset V))
      (e : {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} → M),
      (∀ t ∈ F, t.card = 3) ∧ IsEmbedding e ∧ A ⊆ interior (Set.range e) ∧
      (∀ d ∈ F.biUnion (fun t => t.powersetCard 2), (F.filter (d ⊆ ·)).card ≤ 2) ∧
      ∀ t ∈ F, ∃ b : Finset V, b ⊆ t ∧ b.card ≤ 2 ∧
        ∀ x, (∀ v ∉ t, x.1 v = 0) → (e x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
          ∀ v ∉ b, x.1 v = 0)
  have cover : ∃ (I : Finset (Set M)), (∀ K ∈ I, Core K) ∧ (⋃ K ∈ I, K) = Set.univ := cores M
  have advance : ∀ A K, Absorbed A → Core K → Absorbed (A ∪ K) := absorb M
  obtain ⟨I, good, covers⟩ := cover
  have base : Absorbed ∅ := by
    let F : Finset (Finset Unit) := ∅
    let X := {x : Unit → ℝ | x ∈ stdSimplex ℝ Unit ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
    haveI : IsEmpty X := ⟨fun x => by
      obtain ⟨t, ht, _⟩ := x.2.2
      exact Finset.notMem_empty t ht⟩
    refine ⟨isCompact_empty, Unit, inferInstance, inferInstance, F, isEmptyElim,
      ?_, IsEmbedding.of_subsingleton _, empty_subset _, ?_, ?_⟩ <;> simp [F]
  have allCores (J : Finset (Set M)) (hJ : ∀ K ∈ J, Core K) : Absorbed (⋃ K ∈ J, K) := by
    induction J using Finset.induction_on with
    | empty => simpa using base
    | @insert K J hK ih =>
      have h := advance _ K (ih (fun L hL => hJ L (Finset.mem_insert_of_mem hL)))
        (hJ K (Finset.mem_insert_self K J))
      simpa only [Finset.set_biUnion_insert, Set.union_comm] using h
  have finished := allCores I good
  rw [covers] at finished
  obtain ⟨_, V, finite, dec, F, e, card, emb, hcover, _, _⟩ := finished
  have full : Set.range e = Set.univ :=
    Set.eq_univ_of_univ_subset (hcover.trans interior_subset)
  exact ⟨V, finite, dec, F, card, ⟨emb.toHomeomorphOfSurjective (Set.range_eq_univ.mp full)⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1
