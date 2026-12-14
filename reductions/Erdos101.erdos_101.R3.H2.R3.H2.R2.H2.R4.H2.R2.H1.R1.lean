import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2
import Mathlib

/-! Extract a common link, thin it at one anchor, then use disjointness on each line. -/
-- Source: reductions/Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H2.R2.lean

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- A large common link before any anchor is selected. -/
def H1 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ N₁ : ℕ, ∀ (U B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (G : Finset (Finset ℝ²)),
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      N₁ ≤ U.card + B.card → Disjoint U B → B.card ^ 2 ≤ C * (U.card + B.card) →
      (∀ p ∈ U, W p ⊆ B ∧ (W p).card = 4) →
      (∀ p ∈ U, ∀ q ∈ U, p ≠ q → (U.filter (fun z => col3 p q z)).card ≤ 4) →
      G ⊆ U.powersetCard 3 →
      (∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → ¬ col3 x y z) →
      (∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        (U.filter (fun z => col3 x y z)).card = 4 ∧
        ∀ p ∈ U, ∀ q ∈ U, p ≠ q → col3 x y p → col3 x y q → Disjoint (W p) (W q)) →
      (U.card + B.card) ^ 3 ≤ c * G.card →
      ∃ v₀ ∈ U, ∃ x₁ ∈ U, ∃ x₂ ∈ U, ∃ Z ⊆ U,
        v₀ ≠ x₁ ∧ v₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧ ¬ col3 v₀ x₁ x₂ ∧
        U.card + B.card ≤ c ^ 2 * Z.card ∧
        ∀ y ∈ Z, v₀ ≠ y ∧ x₁ ≠ y ∧ x₂ ≠ y ∧
          ({v₀, x₁, y} : Finset ℝ²) ∈ G ∧ ({v₀, x₂, y} : Finset ℝ²) ∈ G

/-- Pigeonhole over the anchors and square the density bound. -/
def H2 : Prop :=
  ∀ c C N : ℕ, 0 < N → ∀ (B Z : Finset ℝ²) (W : ℝ² → Finset ℝ²),
    B.card ^ 2 ≤ C * N → N ≤ c ^ 2 * Z.card →
    (∀ p ∈ Z, W p ⊆ B ∧ (W p).card = 4) →
    ∃ a ∈ B, ∃ Y ⊆ Z, N ≤ c ^ 4 * C * Y.card ^ 2 ∧ ∀ y ∈ Y, a ∈ W y

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2.H1 := by
  classical
  intro link star c C hc
  obtain ⟨N, hN⟩ := link c C hc
  refine ⟨max N 1, ?_⟩
  intro U B W G col large dis sq sets lines triples noncol edges dense
  obtain ⟨v, hv, x, hx, z, hz, Z, sub, vx, vz, xz, tri, big, pair⟩ :=
    hN U B W G ((le_max_left ..).trans large) dis sq sets lines triples noncol edges dense
  have pos : 0 < U.card + B.card := (le_max_right N 1).trans large
  obtain ⟨a, ha, Y, yz, size, anchor⟩ :=
    star c C _ pos B Z W sq big (fun p hp => sets p (sub hp))
  refine ⟨v, hv, x, hx, z, hz, a, ha, Y, fun {_} h => sub (yz h),
    vx, vz, xz, tri, size, ?_, ?_⟩
  · intro y hy
    exact ⟨anchor y hy, (pair y (yz hy)).2.2.2⟩
  · intro u hu w hw diff
    obtain ⟨vu, xu, zu, left, right⟩ := pair u (yz hu)
    have avoid : ∀ s ∈ G, ∀ b ∈ s, u ∈ s → b ≠ u → ¬ col b u w := by
      intro s hs b hb hsu hbu hline
      have separated := (edges s hs b hb u hsu hbu).2 u (sub (yz hu)) w (sub (yz hw))
        diff (by dsimp [col]; ring) hline
      exact Finset.disjoint_left.mp separated (anchor u hu) (anchor w hw)
    exact ⟨avoid _ left v (by simp) (by simp) vu,
      avoid _ left x (by simp) (by simp) xu, avoid _ right z (by simp) (by simp) zu⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1
