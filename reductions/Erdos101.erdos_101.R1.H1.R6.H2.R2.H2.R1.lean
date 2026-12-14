import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Partition the first coordinates into nearly equal blocks. A pair in
one block determines at most one rich line and hence costs at most four
marked incidences. Pigeonhole the four distinct blocks of surviving lines,
then retain the centers supporting many of these transversals. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ U Q : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      Q ⊆ U → α * U.card ≤ Q.card →
      (∀ p ∈ Q, ∃ A : Finset (AffineSubspace ℝ ℝ²), α * U.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      (∀ i : Fin 2, ∀ t : ℝ, (U.filter (fun u => u i = t)).card ≤ 3) →
      ∃ x y z : ℝ, x < y ∧ y < z ∧ ∃ D ⊆ Q, γ * U.card ≤ D.card ∧
        ∀ p ∈ D, ∃ A : Finset (AffineSubspace ℝ ℝ²), γ * U.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
            (∃ a ∈ U, a ∈ L ∧ a 0 < x) ∧
            (∃ b ∈ U, b ∈ L ∧ x < b 0 ∧ b 0 < y) ∧
            (∃ c ∈ U, c ∈ L ∧ y < c 0 ∧ c 0 < z) ∧
            (∃ d ∈ U, d ∈ L ∧ z < d 0)

/-- Four separated strips provide three ordered intersection witnesses
for each marked incidence. The three pencil conditions are imposed on
an independent transversal V. -/
def H2 : Prop :=
  ∀ γ β : ℝ, 0 < γ → 0 < β → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U D V : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      D ⊆ U → γ * U.card ≤ D.card →
      ∀ x y z : ℝ, x < y → y < z → (∀ p ∈ D, ∃ A : Finset (AffineSubspace ℝ ℝ²), γ * U.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
            (∃ a ∈ U, a ∈ L ∧ a 0 < x) ∧
            (∃ b ∈ U, b ∈ L ∧ x < b 0 ∧ b 0 < y) ∧
            (∃ c ∈ U, c ∈ L ∧ y < c 0 ∧ c 0 < z) ∧
            (∃ d ∈ U, d ∈ L ∧ z < d 0)) →
      (∀ i : Fin 2, ∀ t : ℝ, (U.filter (fun u => u i = t)).card ≤ 3) →
      (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) (V : Set ℝ²)) →
      Set.InjOn (fun p : ℝ² => line[ℝ,0,p]) (V : Set ℝ²) →
      V ⊆ U → β * U.card ≤ V.card →
      (∀ v ∈ V, (∀ i : Fin 2, (U.filter (fun u => u i = v i)).card = 3) ∧
        v ≠ 0 ∧ line[ℝ,0,v] ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
        c * U.card ≤ (D.filter (fun p => eval (fun i => p i) G = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2.H2 := by
  intro split capture α β hα hβ
  obtain ⟨γ,hγ,N,hn⟩ := split α hα
  obtain ⟨e,c,hc,M,hm⟩ := capture γ β hγ hβ
  refine ⟨e,c,hc,max N M,?_⟩
  intro U Q V size nc sub mass rich cap coords rays vsub vm fibers
  obtain ⟨x,y,z,hxy,hyz,D,ds,dm,lines⟩ :=
    hn U Q ((le_max_left _ _).trans size) nc sub mass rich cap
  obtain ⟨G,nz,deg,count⟩ := hm U D V ((le_max_right _ _).trans size) nc
    (Subset.trans ds sub) dm x y z hxy hyz lines cap coords rays vsub vm fibers
  refine ⟨G,nz,deg,count.trans ?_⟩
  exact_mod_cast card_le_card (filter_subset_filter (fun p : ℝ² => eval (fun i => p i) G = 0) ds)

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H2_R1
