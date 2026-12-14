import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R2

/-! Restrict the mixed-ratio problem to three ordered vertical strips. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R2_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Select two common vertical cuts. The five-point cap also bounds
multiplicities of horizontal coordinates, including at cut boundaries. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : Finset (S × S × S), ExplicitDisjoint F → δ * (S.card : ℝ)^2 ≤ F.card →
      (∀ e ∈ F, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0) →
      ∃ a b : ℝ, ∃ T : Finset (S × S × S), T ⊆ F ∧ η * (S.card : ℝ)^2 ≤ T.card ∧
        ∀ e ∈ T, (e.1 : ℝ²) 0 < a ∧ a ≤ (e.2.2 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) 0 < b ∧ b ≤ (e.2.1 : ℝ²) 0

/-- Ratio concentration for records crossing the same two vertical cuts. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k D : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : Finset (S × S × S), ExplicitDisjoint F → δ * (S.card : ℝ)^2 ≤ F.card →
      (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ F, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ a b : ℝ, (∀ e ∈ F, (e.1 : ℝ²) 0 < a ∧ a ≤ (e.2.2 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) 0 < b ∧ b ≤ (e.2.1 : ℝ²) 0) →
      let t (x y z : S) := ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
      ∃ U : Finset (S × S × S), U ⊆ F ∧ ρ * (S.card : ℝ)^2 ≤ U.card ∧
        ∃ K : Finset ℝ, K.card ≤ k ∧ ∃ B : Finset ((S × S × S) × (S × S × S)),
          B.card ≤ D * U.card ∧ ∀ x y z u v w : S,
            (x,y,u) ∈ U → (x,v,z) ∈ U → (w,y,z) ∈ U → u ≠ z →
            (1 - t x v z) * (t x y u / (1 - t x y u)) / t w y z ∉ K →
            ((x,y,u),(x,v,z)) ∈ B

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R2.H1 := by
  intro select concentrate δ hδ
  obtain ⟨η,hη,M,hs⟩ := select δ hδ
  obtain ⟨k,D,ρ,hρ,N,hc⟩ := concentrate η hη
  refine ⟨k,D,ρ,hρ,max M N,?_⟩
  intro S hn hcap F hd hf hi ho
  obtain ⟨a,b,T,hTF,hsize,hcuts⟩ :=
    hs S ((le_max_left ..).trans hn) hcap F hd hf (fun e he => ⟨(ho e he).1,(ho e he).2.1⟩)
  have ht : ExplicitDisjoint T :=
    ⟨fun ⦃_ _ _ _⦄ h j => hd.inj₀ (hTF h) (hTF j), fun ⦃_ _ _ _⦄ h j => hd.inj₁ (hTF h) (hTF j),
      fun ⦃_ _ _ _⦄ h j => hd.inj₂ (hTF h) (hTF j)⟩
  obtain ⟨U,hUT,hu,rest⟩ := hc S ((le_max_right ..).trans hn) hcap T ht hsize
    (hi.mono hTF) (fun e he => ho e (hTF he)) a b hcuts
  exact ⟨U,hUT.trans hTF,hu,rest⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R2_H1_R1
