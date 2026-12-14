import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

/-- Weighted common-neighbor averaging in the projection to the first two
parts. Each retained first vertex has edges to both selected centers. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (A : Type) [Fintype A], N ≤ Fintype.card A →
    ∀ T : Finset (A × A × A), ρ * (Fintype.card A : ℝ)^2 ≤ T.card →
      (T : Set (A × A × A)).InjOn (fun e => (e.1, e.2.1)) →
      ∃ p q : A, p ≠ q ∧ ∃ S ⊆ T, δ * (Fintype.card A : ℝ)^2 ≤ S.card ∧
        ∀ e ∈ S, (∃ z, (e.1,p,z) ∈ T) ∧ (∃ z, (e.1,q,z) ∈ T)

/-- Lifting for families whose first vertices are intersections of distinct
four-point lines belonging to two fixed pencils. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∃ p q : V, p ≠ q ∧ ∀ e ∈ T,
          line[ℝ, (e.1 : ℝ²), (p : ℝ²)] ≠ line[ℝ, (e.1 : ℝ²), (q : ℝ²)] ∧
          line[ℝ, (e.1 : ℝ²), (p : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, (e.1 : ℝ²), (q : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        ∃ U ⊆ T, η * (V.card : ℝ) ^ 2 ≤ U.card ∧
          ∃ s : V → Fin m → ℝˣ, ∀ e ∈ U, ∃ i j k : Fin m,
            let a := (s e.1 i : ℝ)
            let b := (s e.2.1 j : ℝ)
            let c := (s e.2.2 k : ℝ)
            a + b = c ∧ a • (e.1 : ℝ²) + b • (e.2.1 : ℝ²) = c • (e.2.2 : ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3.H1 := by
  classical
  intro avg lift ρ hρ
  obtain ⟨δ,hδ,N,select⟩ := avg ρ hρ
  obtain ⟨m,η,hη,M,finish⟩ := lift δ hδ
  refine ⟨m,η,hη,max N M,?_⟩
  intro V hV nc X Y Z hX hY hZ dXY dXZ dYZ T hT inj geom
  have pairs : (T : Set (V × V × V)).InjOn (fun e => (e.1,e.2.1)) := by
    intro a ha b hb he
    apply inj ha hb
    change (a.1,a.2.1) = (b.1,b.2.1) at he
    rw [Prod.mk.injEq] at he
    simp only [he.1,he.2]
  obtain ⟨p,q,hpq,S,hST,hS,common⟩ := select V (by simpa using (le_max_left N M).trans hV)
    T (by simpa using hT) pairs
  have pencils : ∀ e ∈ S,
      line[ℝ, (e.1 : ℝ²), (p : ℝ²)] ≠ line[ℝ, (e.1 : ℝ²), (q : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (p : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, (e.1 : ℝ²), (q : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro e he
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := common e he
    refine ⟨?_,(geom _ hu).2.2.2.1,(geom _ hv).2.2.2.1⟩
    intro h
    exact hpq (congrArg (fun f : V × V × V => f.2.1) (inj hu hv h))
  obtain ⟨U,hUS,hU,w,hw⟩ := finish V ((le_max_right N M).trans hV) nc X Y Z
    hX hY hZ dXY dXZ dYZ S (by simpa using hS) (inj.mono hST)
    (fun e he => geom e (hST he)) ⟨p,q,hpq,pencils⟩
  exact ⟨U,hUS.trans hST,hU,w,hw⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R1
