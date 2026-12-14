import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1

open scoped Classical

/-- Encode the transversals by four-element supports on the abscissas.
Distinct supports overlap in at most one vertex. -/
def H1 : Prop :=
  ∀ (S T : Finset (ℝ × ℝ)) (B : Fin 4 → Finset (ℝ × ℝ)),
    Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) →
    (∀ i, B i ⊆ S) →
    (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p.1 < q.1) →
    (∀ l ∈ T, ∀ i, ∃ p ∈ B i, p.2 = l.1 * p.1 + l.2) →
    ∃ (X : Finset ℝ) (y : ℝ → ℝ) (E : Finset (Finset ℝ)),
      X.card = S.card ∧ E.card = T.card ∧
      (∀ x ∈ X, (x, y x) ∈ S) ∧
      (∀ e ∈ E, e ⊆ X ∧ e.card = 4) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) ∧
      ∀ e ∈ E, ∃ a b : ℝ, ∀ x ∈ e, y x = a * x + b

/-- Rigidity of dense linear four-uniform hypergraphs on real abscissas.
There is a fixed five-vertex set on which every edgewise affine height
assignment restricts to an affine function. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (X : Finset ℝ) (E : Finset (Finset ℝ)),
    N ≤ X.card → δ * (X.card : ℝ) ^ 2 ≤ E.card →
    (∀ e ∈ E, e ⊆ X ∧ e.card = 4) →
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) →
    ∃ W : Finset ℝ, W ⊆ X ∧ W.card = 5 ∧
      ∀ y : ℝ → ℝ, (∀ e ∈ E, ∃ a b : ℝ, ∀ x ∈ e, y x = a * x + b) →
        ∃ a b : ℝ, ∀ x ∈ W, y x = a * x + b

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H3 := by
  classical
  intro encode rigid δ hδ
  obtain ⟨N, bound⟩ := rigid δ hδ
  refine ⟨N, ?_⟩
  intro S size inj cap B sub ordered T hits
  by_contra! dense
  obtain ⟨X, y, E, hX, hE, graph, uniform, overlap, affine⟩ :=
    encode S T B inj sub ordered hits
  obtain ⟨W, hW, five, forced⟩ :=
    bound X E (hX.symm ▸ size) (by simpa only [hX, hE] using dense) uniform overlap
  obtain ⟨a, b, line⟩ := forced y affine
  let lift : ℝ ↪ ℝ × ℝ := ⟨fun x => (x, y x), fun _ _ h => congrArg Prod.fst h⟩
  have incl : W.map lift ⊆ S.filter (fun p => p.2 = a * p.1 + b) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨graph x (hW hx), line x hx⟩
  have small := (Finset.card_le_card incl).trans (cap a b)
  simp [five] at small

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1
