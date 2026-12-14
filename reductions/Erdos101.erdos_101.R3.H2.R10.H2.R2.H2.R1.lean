import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/- Join the three non-centres on each line into a triangle. These triangles
are edge-disjoint. Triangle removal gives cubically many triangles in a
dense shadow graph. Discard the original triangles and average over a
vertex u. Each opposite line accounts for at most three opposite edges. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ d N : ℕ, ∀ T W : Finset ℝ², W ⊆ T → N ≤ T.card →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (W.filter (fun p => p ∈ L)).card = 1) →
      T.card ^ 2 ≤ k * F.card →
      ∃ u ∈ T \ W, ∃ G ⊆ F, T.card ^ 2 ≤ d * G.card ∧
      (∀ L ∈ G, u ∉ L ∧ ∃ a ∈ T \ W, ∃ b ∈ T \ W,
        a ≠ b ∧ a ∈ L ∧ b ∈ L ∧
        line[ℝ,u,a] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        line[ℝ,u,b] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∃ p ∈ W, p ∈ line[ℝ,u,a]) ∧ (∃ q ∈ W, q ∈ line[ℝ,u,b]))

/- Count only opposite lines of triangles based at a single non-centre. -/
def H2 : Prop :=
  ∀ k C : ℕ, ∃ N : ℕ, ∀ T B W : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → W ⊆ T \ B →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ W, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ e ∈ B,
      a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,e]) →
    ∀ x ∈ T \ B, ∀ y ∈ T \ B, x ≠ y →
    (∀ p ∈ W, p ≠ x ∧ p ≠ y ∧ line[ℝ,x,p] ≠ line[ℝ,y,p] ∧
      line[ℝ,x,p] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      line[ℝ,y,p] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ p ∈ W, ∀ q ∈ W, p ≠ q → ∀ z ∈ T, z ≠ x → z ≠ y →
      (z ∈ line[ℝ,x,p] ∨ z ∈ line[ℝ,y,p]) →
      z ∉ line[ℝ,x,q] ∧ z ∉ line[ℝ,y,q]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ x ∉ L ∧ y ∉ L ∧
        (W.filter (fun p => p ∈ L)).card = 1) →
      ∀ u ∈ T \ W,
      (∀ L ∈ G, u ∉ L ∧ ∃ a ∈ T \ W, ∃ b ∈ T \ W,
        a ≠ b ∧ a ∈ L ∧ b ∈ L ∧
        line[ℝ,u,a] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        line[ℝ,u,b] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∃ p ∈ W, p ∈ line[ℝ,u,a]) ∧ (∃ q ∈ W, q ∈ line[ℝ,u,b])) →
      k * G.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2.H2 := by
  intro extract bound k C
  obtain ⟨d,N,hex⟩ := extract k
  obtain ⟨M,hm⟩ := bound d C
  refine ⟨max N M, ?_⟩
  intro T B W hn hnc hBT hW hbudget hgen x hx y hy hxy harms hpriv F hF
  by_contra! large
  obtain ⟨u,hu,G,hGF,hsize,hfan⟩ := hex T W (hW.trans Finset.sdiff_subset)
    ((le_max_left ..).trans hn) F (fun L hL => ⟨(hF L hL).1,(hF L hL).2.2.2⟩) large
  exact (Nat.not_lt_of_ge hsize) (hm T B W ((le_max_right ..).trans hn) hnc hBT hW
    hbudget hgen x hx y hy hxy harms hpriv G (fun L hL => hF L (hGF hL)) u hu hfan)

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2_H2_R1
