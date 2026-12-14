import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1

open scoped Classical

-- Choose a denominator avoiding the points, then a numerator separating
-- the finitely many differences between normalized representatives.
def H1 : Prop :=
  ∀ V : Finset (Fin 3 → ℝ), (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    ∃ f g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ V, g v ≠ 0) ∧
      Set.InjOn (fun v => f v / g v) (↑V : Set (Fin 3 → ℝ))

-- Two independent points have a one-dimensional common annihilator.
def H2 : Prop :=
  ∀ u v a b : Fin 3 → ℝ, v ≠ 0 → b ≠ 0 → (∀ t : ℝ, u ≠ t • v) →
    (∀ t : ℝ, a ≠ t • b) →
    ¬ ((a 0 * u 0 + a 1 * u 1 + a 2 * u 2 = 0) ∧
       (a 0 * v 0 + a 1 * v 1 + a 2 * v 2 = 0) ∧
       (b 0 * u 0 + b 1 * u 1 + b 2 * u 2 = 0) ∧
       (b 0 * v 0 + b 1 * v 1 + b 2 * v 2 = 0))

-- Ordered linear hypergraphs: split the order into boundedly many balanced
-- blocks. Charge each edge with a repeated block to a within-block pair.
-- Pigeonhole the surviving edges by four distinct blocks they meet.
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ (α β : Type) (V : Finset α) (W : Finset β) (x : α → ℝ) (I : β → α → Prop),
    N ≤ V.card → Set.InjOn x (↑V : Set α) →
    (∀ w ∈ W, 4 ≤ (V.filter (I w)).card) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      ¬ (I a u ∧ I a v ∧ I b u ∧ I b v)) →
    δ * (V.card : ℝ) ^ 2 ≤ W.card →
    ∃ S ⊆ W, ∃ c : Fin 5 → ℝ, StrictMono c ∧ η * (V.card : ℝ) ^ 2 ≤ S.card ∧
      ∀ w ∈ S, ∀ i : Fin 4, ∃ v ∈ V, I w v ∧ c i.castSucc < x v ∧ x v < c i.succ

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1.H1 := by
  intro chart unique extract δ hδ
  obtain ⟨η, hη, N, hN⟩ := extract δ hδ
  refine ⟨η, hη, N, ?_⟩
  intro V W hsize hv hp hw hfour hdense
  obtain ⟨f, g, hg, hx⟩ := chart V hv hp
  let I := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  have hpair : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      ¬ (I a u ∧ I a v ∧ I b u ∧ I b v) := by
    intro u hu v hvm huv a ha b hb hab
    exact unique u v a b (hv v hvm) (hfour b hb).1 (hp u hu v hvm huv) (hw a ha b hb hab)
  obtain ⟨S, hS, c, hc, hs, hhit⟩ := hN _ _ V W (fun v => f v / g v) I hsize hx
    (fun w hw' => (hfour w hw').2) hpair hdense
  exact ⟨S, hS, f, g, c, hc, hg, hs, hhit⟩

end OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1
