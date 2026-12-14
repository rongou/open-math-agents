import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2_H1_R1

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ, ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∃ U ⊆ T, η * (V.card : ℝ) ^ 2 ≤ U.card ∧
          ∀ W ⊆ U, W.card ≤ k → ∃ w : V → ℝˣ,
            ∀ e ∈ W, ∀ (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
              (w e.1 : ℝ) * (L e.1.val + t) +
                (w e.2.1 : ℝ) * (L e.2.1.val + t) =
                (w e.2.2 : ℝ) * (L e.2.2.val + t)

def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ k : ℕ,
    ∀ V : Finset ℝ², 
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ W ⊆ T, W.card ≤ k → ∃ w : V → ℝˣ,
            ∀ e ∈ W, ∀ (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
              (w e.1 : ℝ) * (L e.1.val + t) +
                (w e.2.1 : ℝ) * (L e.2.1.val + t) =
                (w e.2.2 : ℝ) * (L e.2.2.val + t)) →
        ∃ U ⊆ T, η * (V.card : ℝ) ^ 2 ≤ U.card ∧
          ∀ v : V, Pi.single v (1 : ℝ) ∉ Submodule.span ℝ
            {r : V → ℝ | ∃ e ∈ U, ∃ L : ℝ² →ₗ[ℝ] ℝ, ∃ t : ℝ,
              r = Pi.single e.1 (L e.1.val + t) +
                Pi.single e.2.1 (L e.2.1.val + t) -
                Pi.single e.2.2 (L e.2.2.val + t)}

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2.H1 := by
  intro bounded assemble ρ hρ
  obtain ⟨δ, hδ, extract⟩ := bounded ρ hρ
  obtain ⟨η, hη, k, glue⟩ := assemble δ hδ
  obtain ⟨N, select⟩ := extract k
  refine ⟨η, hη, N, ?_⟩
  intro V hN nc X Y Z hx hy hz dxy dxz dyz T ht hi hg
  obtain ⟨U, hu, hd, hw⟩ := select V hN nc X Y Z hx hy hz dxy dxz dyz T ht hi hg
  obtain ⟨W, hW, size, avoid⟩ := glue V X Y Z hx hy hz dxy dxz dyz U hd
    (hi.mono (by exact hu)) (fun e he => by
      obtain ⟨a,b,c,_,d⟩ := hg e (hu he)
      exact ⟨a,b,c,d⟩) hw
  exact ⟨W, hW.trans hu, size, avoid⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2_H1_R1
