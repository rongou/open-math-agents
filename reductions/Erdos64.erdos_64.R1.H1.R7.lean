import OMAReductions.R_Erdos64_erdos_64_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

/-! The cubic case by the number of pentagons through a vertex. Distinct
vertex sets count each unoriented pentagon once. Once squares are excluded,
each pentagon is induced. The seven-vertex piece is K₄ with its three edges
at a single vertex subdivided. Its three subdivision vertices are ports. -/
namespace OMA.R_Erdos64_erdos_64_R1_H1_R7
open SimpleGraph

/-- A cyclic chain of disjoint seven-vertex pieces has an entire interval
of cycle lengths. The chain may consist of one piece or two pieces. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (m : ℕ),
    (∃ v : Fin (m+1) → Fin 7 ↪ V,
      (∀ i, let a := v i
            G.Adj (a 0) (a 1) ∧ G.Adj (a 0) (a 2) ∧ G.Adj (a 0) (a 3) ∧
            G.Adj (a 1) (a 4) ∧ G.Adj (a 2) (a 5) ∧ G.Adj (a 3) (a 6) ∧
            G.Adj (a 4) (a 5) ∧ G.Adj (a 5) (a 6) ∧ G.Adj (a 6) (a 4)) ∧
      (∀ i j, i≠j → ∀ a b, v i a≠v j b) ∧ ∀ i, G.Adj (v i 2) (v (i+1) 1)) →
    ∀ n : ℕ, 3*(m+1)≤n → n≤7*(m+1) → cycleGraph n ⊑ G

/-- Extract a cyclic chain when every vertex is on two distinct pentagons.
The short cycles are handled in the assembly. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v=3) → ¬cycleGraph 4 ⊑ G → ¬cycleGraph 8 ⊑ G →
    (∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p ∧ x ∈ Set.range q ∧ Set.range p ≠ Set.range q) →
    ∃ m : ℕ, ∃ v : Fin (m+1) → Fin 7 ↪ V,
      (∀ i, let a := v i
            G.Adj (a 0) (a 1) ∧ G.Adj (a 0) (a 2) ∧ G.Adj (a 0) (a 3) ∧
            G.Adj (a 1) (a 4) ∧ G.Adj (a 2) (a 5) ∧ G.Adj (a 3) (a 6) ∧
            G.Adj (a 4) (a 5) ∧ G.Adj (a 5) (a 6) ∧ G.Adj (a 6) (a 4)) ∧
      (∀ i j, i≠j → ∀ a b, v i a≠v j b) ∧ ∀ i, G.Adj (v i 2) (v (i+1) 1)

/-- The remaining graphs have a vertex on at most one pentagon. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v=3) → ¬cycleGraph 4 ⊑ G → ¬cycleGraph 8 ⊑ G →
    (∃ x : V, ∀ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p → x ∈ Set.range q → Set.range p = Set.range q) →
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1.H1 := by
  classical
  intro lift extract sparse V G _ _ ne cubic
  suffices goal : ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G by
    obtain ⟨k,hk,cy⟩ := goal
    have large : 2<2^k := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v,p,path,len⟩ := (cycleGraph_isContained_iff large).mp cy
    exact ⟨k,v,p,hk,path,len⟩
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,four⟩
  by_cases eight : cycleGraph 8 ⊑ G
  · exact ⟨3,by decide,eight⟩
  by_cases dense : ∀ x : V, ∃ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p ∧ x ∈ Set.range q ∧ Set.range p ≠ Set.range q
  · obtain ⟨m,neck⟩ := extract V G ne cubic four eight dense
    let k := (3*(m+1)-1).log2
    have nz : 3*(m+1)-1≠0 := by omega
    have lower : 2^k≤3*(m+1)-1 := (Nat.le_log2 nz).mp le_rfl
    have upper : 3*(m+1)-1<2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self k)
    have one : 1≤k := (Nat.le_log2 nz).mpr (by norm_num; omega)
    exact ⟨k+1,by omega,lift V G m neck _ (by omega) (by rw [pow_succ]; omega)⟩
  · apply sparse V G ne cubic four eight
    push Not at dense
    exact dense

end OMA.R_Erdos64_erdos_64_R1_H1_R7
