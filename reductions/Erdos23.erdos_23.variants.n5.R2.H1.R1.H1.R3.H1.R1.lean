import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3
import Mathlib

/-! # Four independent exceptions at a dominating pentagon

The first subproblem is the independent case through four exceptions, without
density restrictions. Its five cyclic cuts may be improved by moving one root.
The later subproblems retain the parent obstruction hypotheses. An independent
set of size thirteen is handled by the parent large-independent-set lemma.
When at most two exceptional vertices span an edge, deleting its endpoints
already gives a pentagon homomorphism, contradicting the deletion obstruction.

Parent reduction by YOHSUKE-TAKAHASHI. The small-case discussion by ANaka
(desk note 626052) identifies the distinction between independence and cardinality.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3 (pentagon_profiles cut_of_large_independent)

/-- Up to four independent exceptions, for arbitrary graph density. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) →
    (∀ x,∃ i,G.Adj x (v i)) →
    let X := univ.filter (fun x => ∃! i,G.Adj x (v i))
    X.card ≤ 4 → (∀ p ∈ X,∀ q ∈ X,¬G.Adj p q) →
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (50:ℕ)

/-- Independent exceptions in the remaining range of five through twelve. -/
def H2 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let m := G.edgeFinset.card
    100 ≤ m → m ≤ 121 →
    (¬∃ g : Fin 25 → Fin 5, ∀ i j,G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    (∀ i,2*(∑ j,w i j*d j)+51 ≤ 2*m) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W,G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W,∑ j ∈ W,w i j)+102 ≤ 2*m) →
    (∀ p q,G.Adj p q → d p+d q ≤ 20) →
    (∀ p q,G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i,i≠p → i≠q → ∀ j,j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) →
    (∀ x,∃ i,G.Adj x (v i)) →
    let X := univ.filter (fun x => ∃! i,G.Adj x (v i))
    (∀ r ∈ X, ∀ g : Fin 25 → Fin 5, (∀ i, i≠r → ∀ j, j≠r → G.Adj i j → g i≠g j) →
      130 ≤ m+(∑ i,∑ j,if G.Adj i j ∧ i≠r ∧ j≠r ∧ ¬(g j=g i+1 ∨ g i=g j+1) then 1 else 0)) →
    5 ≤ X.card → X.card ≤ 12 → (∀ p ∈ X,∀ q ∈ X,¬G.Adj p q) →
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (50:ℕ)

/-- At least four exceptions, with an edge between two of them. -/
def H3 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let m := G.edgeFinset.card
    100 ≤ m → m ≤ 121 →
    (¬∃ g : Fin 25 → Fin 5, ∀ i j,G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    (∀ i,2*(∑ j,w i j*d j)+51 ≤ 2*m) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W,G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W,∑ j ∈ W,w i j)+102 ≤ 2*m) →
    (∀ p q,G.Adj p q → d p+d q ≤ 20) →
    (∀ p q,G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i,i≠p → i≠q → ∀ j,j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) →
    (∀ x,∃ i,G.Adj x (v i)) →
    let X := univ.filter (fun x => ∃! i,G.Adj x (v i))
    (∀ r ∈ X, ∀ g : Fin 25 → Fin 5, (∀ i, i≠r → ∀ j, j≠r → G.Adj i j → g i≠g j) →
      130 ≤ m+(∑ i,∑ j,if G.Adj i j ∧ i≠r ∧ j≠r ∧ ¬(g j=g i+1 ∨ g i=g j+1) then 1 else 0)) →
    4 ≤ X.card → (∃ p ∈ X,∃ q ∈ X,G.Adj p q) →
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (50:ℕ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3.H1 := by
  intro small mid inner G tri w d m low high nomap moment bip endpoint deletion v cyc dom X repair shape
  by_cases ind : ∀ p ∈ X,∀ q ∈ X,¬G.Adj p q
  · by_cases little : X.card≤4
    · exact small G tri v cyc dom little ind
    by_cases large : 13≤X.card
    · exact cut_of_large_independent G tri X large ind
    exact mid G tri low high nomap moment bip endpoint deletion v cyc dom repair (show 5≤X.card by omega) (show X.card≤12 by omega) ind
  · have cardne : X.card≠3 := shape.resolve_right ind
    push Not at ind
    obtain ⟨p,hp,q,hq,pq⟩ := ind
    by_cases many : 4≤X.card
    · exact inner G tri low high nomap moment bip endpoint deletion v cyc dom repair many ⟨p,hp,q,hq,pq⟩
    have pair : ({p,q} : Finset (Fin 25))=X := by
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with eq|h
        · exact eq ▸ hp
        · exact (mem_singleton.mp h) ▸ hq
      · rw [card_pair pq.ne]
        omega
    have regular (x : Fin 25) (xp : x≠p) (xq : x≠q) : ¬∃! j,G.Adj x (v j) := by
      intro h
      have hx : x ∈ X := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [←pair] at hx
      simpa [xp,xq] using hx
    obtain ⟨g,_,maps⟩ := pentagon_profiles G tri v cyc dom
    exact (deletion p q pq ⟨g,fun i ip iq j jp jq => maps i (regular i ip iq) j (regular j jp jq)⟩).elim

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1
