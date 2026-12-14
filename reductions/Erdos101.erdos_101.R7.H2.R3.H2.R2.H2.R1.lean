import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/- Choose a segment on each secant. The crossing lemma gives a positive
density of properly crossing pairs. The semialgebraic positive-fraction
theorem for segment crossing extracts two completely crossing families. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ,
    ∀ (W G : Finset ℝ²) (T : Finset (AffineSubspace ℝ ℝ²)),
      K ≤ W.card → G ⊆ W → NonCollinearFor 5 (W : Set ℝ²) →
      (∀ L ∈ T, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        2 ≤ (G.filter (fun z => z ∈ L)).card) →
      δ * (W.card : ℝ) ^ 2 ≤ T.card →
      ∃ X ⊆ T, ∃ Y ⊆ T, ε * (W.card : ℝ) ^ 2 ≤ X.card ∧
        ε * (W.card : ℝ) ^ 2 ≤ Y.card ∧ Disjoint X Y ∧
        ∃ a b : AffineSubspace ℝ ℝ² → ℝ²,
          (∀ L ∈ X ∪ Y, a L ∈ G ∧ b L ∈ G ∧ a L ∈ L ∧ b L ∈ L ∧ a L ≠ b L) ∧
          ∀ L ∈ X, ∀ M ∈ Y, (openSegment ℝ (a L) (b L) ∩
            openSegment ℝ (a M) (b M)).Nonempty

/- Bound the smaller side of a complete bipartite crossing configuration
whose endpoints belong to both pencils. -/
def H2 : Prop :=
  ∀ η c ε : ℝ, 0 < η → 0 < c → 0 < ε → ∃ N : ℕ,
    ∀ (U W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ U.card → W ⊆ U → B ⊆ W → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧ ∀ b ∈ C k,
          3 ≤ (U.filter (fun z => z 1 = m k * z 0 + b)).card) →
        c * (U.card : ℝ) ≤ W.card → c * (W.card : ℝ) ≤ B.card →
        c * (W.card : ℝ) ≤ D → 3 * D ≤ W.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∀ k b,
          (U.filter (fun z => z ∈ L ∧ z 1 = m k * z 0 + b)).card ≤ 1) →
        (∀ z ∈ W, c * (W.card : ℝ) ≤ (A.filter (fun L => z ∈ L)).card) →
        (∀ z ∈ B, D ≤ (A.filter (fun L => z ∈ L)).card ∧
          (A.filter (fun L => z ∈ L)).card < 2 * D) →
        ∀ p ∈ W, ∀ q ∈ W, p ≠ q → line[ℝ, p, q] ∈ A →
        ∀ (G : Finset ℝ²), G ⊆ W →
          (∀ z ∈ G, z ∉ line[ℝ, p, q] ∧ line[ℝ, p, z] ∈ A ∧ line[ℝ, q, z] ∈ A) →
          ∀ X ⊆ A, ∀ Y ⊆ A, Disjoint X Y →
          ∀ a b : AffineSubspace ℝ ℝ² → ℝ²,
          (∀ L ∈ X ∪ Y, p ∉ L ∧ q ∉ L ∧ a L ∈ G ∧ b L ∈ G ∧
            a L ∈ L ∧ b L ∈ L ∧ a L ≠ b L) →
          (∀ L ∈ X, ∀ M ∈ Y, (openSegment ℝ (a L) (b L) ∩
            openSegment ℝ (a M) (b M)).Nonempty) →
          (min X.card Y.card : ℝ) < ε * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2.H2 := by
  intro extract bound η c δ hη hc hδ
  obtain ⟨ε, hε, K, hK⟩ := extract δ hδ
  obtain ⟨N, hN⟩ := bound η c ε hη hc hε
  obtain ⟨J, hJ⟩ := exists_nat_ge ((K : ℝ) / c)
  refine ⟨max N J, ?_⟩
  intro U W B A D hn hWU hBW h5 m C hm hC hW hB hD hD' hA deg bucket
  intro p hp q hq hpq base G T hGW hTA hg ht
  have hJU : J ≤ U.card := (le_max_right _ _).trans hn
  have hKW : K ≤ W.card := by
    have hj : (J : ℝ) ≤ U.card := by exact_mod_cast hJU
    exact_mod_cast (calc (K : ℝ) ≤ (J : ℝ) * c := (div_le_iff₀ hc).mp hJ
      _ ≤ (U.card : ℝ) * c := mul_le_mul_of_nonneg_right hj hc.le
      _ ≤ (W.card : ℝ) := by rwa [mul_comm])
  by_contra! dense
  obtain ⟨X, hx, Y, hy, sx, sy, dis, a, b, ends, cross⟩ :=
    hK W G T hKW hGW (fun S hS => h5 S (hS.trans hWU))
      (fun L hL => ⟨(hA L (hTA hL)).1, (ht L hL).2.2⟩) dense
  have small := hN U W B A D ((le_max_left _ _).trans hn) hWU hBW h5 m C hm hC
    hW hB hD hD' hA deg bucket p hp q hq hpq base G hGW hg
    X (hx.trans hTA) Y (hy.trans hTA) dis a b (by
      intro L hL
      have hLT := Finset.mem_union.mp hL |>.elim (@hx L) (@hy L)
      exact ⟨(ht L hLT).1, (ht L hLT).2.1, ends L hL⟩) cross
  exact (not_lt_of_ge (le_min sx sy)) small

end OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H2_R1
