import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R2

/-! Reduce pair removal to a bound on rich triangles through a fixed point. -/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R1

open EuclideanGeometry
open scoped Classical Finset

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ A B C : Finset ℝ²,
    let n := A.card + B.card + C.card
    N ≤ n → Disjoint A B → Disjoint A C → Disjoint B C →
    NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
    ∃ d : ℕ, (d : ℝ) < ε * n ∧ ∀ a ∈ A,
      ((B ×ˢ C).filter (fun p =>
        line[ℝ, a, p.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, p.1, p.2] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, p.2, a] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²))).card ≤ d ^ 2

-- In a nonempty bipartite graph with at most d squared edges,
-- some edge has an endpoint of degree at most d.
def H2 : Prop :=
  ∀ (G : Finset (ℝ² × ℝ²)) (d : ℕ), G.Nonempty → G.card ≤ d ^ 2 →
    ∃ p ∈ G, (G.filter (fun q => q.1 = p.1)).card ≤ d ∨
      (G.filter (fun q => q.2 = p.2)).card ≤ d

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2.H1 := by
  classical
  intro geom count ε hε
  obtain ⟨N, hN⟩ := geom ε hε
  refine ⟨N, ?_⟩
  intro A B C n hn hab hac hbc h5
  obtain ⟨d, hd, bound⟩ := hN A B C hn hab hac hbc h5
  intro T
  refine ⟨d, hd, ?_⟩
  intro F hF hne
  obtain ⟨⟨a,b,c⟩, ht⟩ := hne
  let G := (B ×ˢ C).filter (fun p => (a,p) ∈ F)
  have parts {x : ℝ² × ℝ² × ℝ²} (hx : x ∈ F) := Finset.mem_filter.mp (hF hx)
  have ha := (Finset.mem_product.mp (parts ht).1).1
  have hg {p : ℝ² × ℝ²} : p ∈ G ↔ (a,p) ∈ F := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (parts h).1).2, h⟩
  have hcard : G.card ≤ d ^ 2 := by
    apply le_trans (Finset.card_le_card _) (bound a ha)
    intro p hp
    have h := parts (hg.mp hp)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h.1).2,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  obtain ⟨p, hp, hleft | hright⟩ := count G d ⟨(b,c), hg.mpr ht⟩ hcard
  · refine ⟨(a,p), hg.mp hp, Or.inl (le_trans ?_ hleft)⟩
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro x hx
      obtain ⟨hx, he, hf⟩ := Finset.mem_filter.mp hx
      change x.1 = a at he
      exact Finset.mem_filter.mpr ⟨hg.mpr (by simpa [← he] using hx), hf⟩
    · intro x hx y hy he
      exact Prod.ext ((Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm) he
  · refine ⟨(a,p), hg.mp hp, Or.inr (Or.inr (le_trans ?_ hright))⟩
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro x hx
      obtain ⟨hx, hf, he⟩ := Finset.mem_filter.mp hx
      change x.1 = a at he
      exact Finset.mem_filter.mpr ⟨hg.mpr (by simpa [← he] using hx), hf⟩
    · intro x hx y hy he
      exact Prod.ext ((Finset.mem_filter.mp hx).2.2.trans (Finset.mem_filter.mp hy).2.2.symm) he

end OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R1
