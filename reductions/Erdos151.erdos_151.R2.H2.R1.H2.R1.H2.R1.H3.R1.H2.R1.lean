import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Reduce the marked-piece six-cycle theorem to the classification of
cubic Pfaffian braces, isolating the obstruction with four subdivisions. -/

open Finset SimpleGraph
open scoped BigOperators SimpleGraph

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- A cubic Pfaffian support with brace neighbor bounds cannot contain a
centrally matched Heawood subdivision on exactly four original edges. -/
def H1 : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (s : K → K → Prop) [DecidableRel s],
    let b := fun i j : Fin 7 => (j.val + 7 - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    ∀ (T : Type) (r c : Fin 7 ⊕ T ≃ K) (p : Fin 7 → Fin 7 → List T),
      (∀ i j, (p i j).Nodup) ∧
      (∀ i j k l, (i, j) ≠ (k, l) → (p i j).Disjoint (p k l)) ∧
      (∀ t, s (r (.inr t)) (c (.inr t))) ∧
      (∀ i j, b i j → (p i j).foldr
        (fun t rest x => s x (c (.inr t)) ∧ rest (r (.inr t)))
        (fun x => s x (c (.inl j))) (r (.inl i))) →
      (univ.filter fun e : Fin 7 × Fin 7 => b e.1 e.2 ∧ (p e.1 e.2).isEmpty = false).card = 4 → False

/-- The remaining structural input allows an exactly-four model as an
alternative to Heawood and two vertex-disjoint squares. -/
def H2 : Prop :=
    ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
      (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    let s := fun i j => G.Adj (row i) (col j)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ v, G.degree v = 3) → G.IsEdgeConnected 3 →
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    Nonempty ((SimpleGraph.fromRel (fun i j : Fin 14 =>
      i.val < 7 ∧ 7 ≤ j.val ∧ (j.val - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ))) ≃g G) ∨
    (∃ x y : Copy (cycleGraph 4) G, Disjoint (Set.range x) (Set.range y)) ∨
    ∃ (T : Type) (r c : Fin 7 ⊕ T ≃ K) (p : Fin 7 → Fin 7 → List T),
      let b := fun i j : Fin 7 => (j.val + 7 - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)
      (∀ i j, (p i j).Nodup) ∧
      (∀ i j k l, (i, j) ≠ (k, l) → (p i j).Disjoint (p k l)) ∧
      (∀ t, s (r (.inr t)) (c (.inr t))) ∧
      (∀ i j, b i j → (p i j).foldr
        (fun t rest x => s x (c (.inr t)) ∧ rest (r (.inr t)))
        (fun x => s x (c (.inl j))) (r (.inl i))) ∧
      (univ.filter fun e : Fin 7 × Fin 7 => b e.1 e.2 ∧ (p e.1 e.2).isEmpty = false).card = 4

/-- The Heawood-or-disjoint-squares classification of cubic braces
supplies a six-cycle that survives deletion of the marked edge. -/
def H3 : Prop :=
  (
    ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
      (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    let s := fun i j => G.Adj (row i) (col j)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ v, G.degree v = 3) → G.IsEdgeConnected 3 →
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    Nonempty ((SimpleGraph.fromRel (fun i j : Fin 14 =>
      i.val < 7 ∧ 7 ≤ j.val ∧ (j.val - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ))) ≃g G) ∨
    (∃ x y : Copy (cycleGraph 4) G, Disjoint (Set.range x) (Set.range y))
  ) →
  ∀ (V K : Type) [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r c : K ↪ V) (a b : K),
    Nonempty V → G.IsBipartiteWith (Set.range r) (Set.range c) →
    (∀ v, G.degree v = 3) → G.IsEdgeConnected 3 →
    (∃ sign common : ℤˣ, ∀ p : Equiv.Perm K, (∀ j, G.Adj (r (p j)) (c j)) →
      Equiv.Perm.sign p * (if p b = a then sign else 1) = common) →
    cycleGraph 6 ⊑ G.deleteEdges {s(r a, c b)}

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro exclude classify lift
  apply lift
  intro V K _ _ _ _ G _ row col s N nonempty parts cubic three rowBound colBound slack revSlack signed
  rcases classify V K G row col nonempty parts cubic three rowBound colBound slack revSlack signed with heawood | squares | model
  · exact Or.inl heawood
  · exact Or.inr squares
  · obtain ⟨T, r, c, p, simple, disjoint, idle, through, count⟩ := model
    exact (exclude K (fun i j => G.Adj (row i) (col j)) rowBound colBound slack revSlack signed
      T r c p ⟨simple, disjoint, idle, through⟩ count).elim

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
