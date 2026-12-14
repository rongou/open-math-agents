import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- A dense family of ordered quadruples has a dense fiber over two coordinates. -/
def H1 : Prop :=
  ∀ {α : Type} (V : Finset α) (F : Finset (Fin 4 → α)) (η : ℝ),
    0 < V.card → (∀ f ∈ F, ∀ i, f i ∈ V) →
    η * (V.card : ℝ) ^ 4 ≤ F.card →
    ∃ a ∈ V, ∃ b ∈ V, ∃ P : Finset (α × α),
      η * (V.card : ℝ) ^ 2 ≤ P.card ∧
      ∀ e ∈ P, ∃ f ∈ F, f 2 = a ∧ f 3 = b ∧ f 0 = e.1 ∧ f 1 = e.2

/-- In the common rich-line neighborhood of two extra foci, count rich
edges from marked points whose endpoints avoid the line of the foci. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q : Fin 4 → ℝ², (∀ i, q i ∈ V) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
      (∀ p ∈ W, (∀ i j, i ≠ j → p ∉ line[ℝ, q i, q j]) ∧
        ∀ i, line[ℝ, q i, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ i, Set.InjOn (fun p : ℝ² => line[ℝ, q i, p]) (W : Set ℝ²)) →
      ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
      ∀ P : Finset (ℝ² × ℝ²),
        (∀ e ∈ P, e.1 ∈ W ∧ e.2 ∈ V ∧ e.1 ≠ e.2 ∧
          e.1 ∉ line[ℝ, a, b] ∧ e.2 ∉ line[ℝ, a, b] ∧
          line[ℝ, e.1, a] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, e.2, a] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, e.2, b] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (P.card : ℝ) < η * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3.H2 := by
  classical
  intro fiber sparse η hη
  obtain ⟨N, hN⟩ := sparse η hη
  refine ⟨max 1 N, ?_⟩
  intro V W hn hw hnc q hq ht hweb hi F hf
  have hv : 0 < V.card := (le_max_left 1 N).trans hn
  by_contra! hlarge
  obtain ⟨a, ha, b, hb, P, hP, hrep⟩ :=
    fiber V F η hv (fun f h => (hf f h).2.1) hlarge
  have hpos : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hP
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < P.card by exact_mod_cast hpos)
  obtain ⟨g, hg, rfl, rfl, _⟩ := hrep e he
  apply (not_lt_of_ge hP)
  apply hN V W ((le_max_right 1 N).trans hn) hw hnc q hq ht hweb hi
    (g 2) ha (g 3) hb ((hf g hg).1.ne (by decide)) P
  intro t h
  obtain ⟨f, hF, h2, h3, h0, h1⟩ := hrep t h
  obtain ⟨hinj, hmem, hmark, hs⟩ := hf f hF
  rw [← h2, ← h3, ← h0, ← h1]
  have hab := (hs 2 3 (by decide)).2.2.2
  exact ⟨hmark, hmem 1, hinj.ne (by decide), hab 0 (by decide) (by decide),
    hab 1 (by decide) (by decide), (hs 0 2 (by decide)).1, (hs 0 3 (by decide)).1,
    (hs 1 2 (by decide)).1, (hs 1 3 (by decide)).1, (hs 0 1 (by decide)).1⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1
