import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Consecutive blocks of near-equal size have few internal pairs. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → (∀ p ∈ S, ∀ q ∈ S, p 0 = q 0 → p = q) →
    ∃ P : Fin k → Finset ℝ², (∀ i, P i ⊆ S) ∧ (∀ p ∈ S, ∃ i, p ∈ P i) ∧
      (∀ i j : Fin k, i < j → ∀ p ∈ P i, ∀ q ∈ P j, p 0 < q 0) ∧
      (∑ i, (((P i).card.choose 2 : ℕ) : ℝ)) ≤ ε * S.card ^ 2

/-- Charge each edge with a repeated block to an internal pair. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ P : Fin k → Finset ℝ², ∀ E : Finset (Finset ℝ²),
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) →
    (E.card : ℝ) ≤ ((E.filter (fun e => ∀ i, (e ∩ P i).card ≤ 1)).card : ℝ) +
      ∑ i, (((P i).card.choose 2 : ℕ) : ℝ)

/-- Group transversal edges by four block indices, putting a marked vertex
first. Within one group the first two vertices determine the edge. -/
def H3 : Prop :=
  ∀ k : ℕ, ∀ P : Fin k → Finset ℝ², ∀ S T : Finset ℝ², ∀ F : Finset (Finset ℝ²),
    F.Nonempty → (∀ i, P i ⊆ S) → (∀ p ∈ S, ∃ i, p ∈ P i) →
    (∀ i j : Fin k, i < j → ∀ p ∈ P i, ∀ q ∈ P j, p 0 < q 0) →
    (∀ e ∈ F, e ⊆ S ∧ e.card = 4 ∧ (e ∩ T).Nonempty) →
    (∀ e ∈ F, ∀ i, (e ∩ P i).card ≤ 1) →
    (∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≤ 1) →
    ∃ A B C D : Finset ℝ², A ⊆ T ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧
      [A, B, C, D].Nodup ∧
      (∀ U ∈ [A, B, C, D], ∀ V ∈ [A, B, C, D], U ≠ V →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0)) ∧
      F.card ≤ k ^ 4 * ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
        {ab.1, ab.2, u, v} ∈ F)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2.H2 := by
  classical
  intro partition charge group ρ hρ
  obtain ⟨k, hk, N, hN⟩ := partition (ρ / 2) (by positivity)
  refine ⟨(ρ / 2) / (k : ℝ) ^ 4, by positivity, max N 1, ?_⟩
  intro S T E hn _ hx hd he hl
  obtain ⟨P, hs, hc, ho, hp⟩ := hN S (by omega) hx
  let F := E.filter (fun e => ∀ i, (e ∩ P i).card ≤ 1)
  have sub : F ⊆ E := Finset.filter_subset ..
  have bound : ρ / 2 * S.card ^ 2 ≤ (F.card : ℝ) := by
    have h := charge k P E hl
    change (E.card : ℝ) ≤ (F.card : ℝ) + _ at h
    linarith
  have hnpos : 0 < S.card := by omega
  have hf : F.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < ρ / 2 * (S.card : ℝ) ^ 2) bound)
  obtain ⟨A,B,C,D,ha,hb,hc',hd',hnd,hsep,hcnt⟩ :=
    group k P S T F hf hs hc ho (fun e h => he e (sub h))
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun e h f h' => hl e (sub h) f (sub h'))
  refine ⟨A,B,C,D,ha,hb,hc',hd',hnd,hsep,?_⟩
  have mono := Finset.card_le_card (show
      ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D, {ab.1, ab.2, u, v} ∈ F)) ⊆
      ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D, {ab.1, ab.2, u, v} ∈ E)) by
    intro ab h
    obtain ⟨hab,u,hu,v,hv,hm⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hab,u,hu,v,hv,sub hm⟩)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ ((k : ℝ) ^ 4)]
  exact bound.trans (by exact_mod_cast hcnt.trans (Nat.mul_le_mul_left _ mono))

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1
