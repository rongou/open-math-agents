import OMAStatements.S_opg_star_chromatic_index_of_complete_graphs

/-!
Reduction of `opg-star-chromatic-index-of-complete-graphs`:
1. Unconditionally discharges `n = 0`, `n = 1`, and `n = 2` (vacuously star edge-colored).
2. Splits the remaining orders into small orders `3 ≤ n ≤ 16` (`H1`) and asymptotic orders
   `17 ≤ n` (`H2`), combining their linear constants via `max C₀ C₁` and `Fin.castLE`.
-/

namespace OMA.R_opg_star_chromatic_index_of_complete_graphs_R2

open OMA.S_opg_star_chromatic_index_of_complete_graphs

/-- Small complete graphs (`3 ≤ n ≤ 16`) admit a linear-size star edge coloring. -/
def H1 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ n : ℕ, 3 ≤ n → n ≤ 16 →
    ∃ col : Sym2 (Fin n) → Fin (C₀ * n), IsStarEdgeColoring col

/-- Large complete graphs (`17 ≤ n`) admit a linear-size star edge coloring. -/
def H2 : Prop :=
  ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ n : ℕ, 17 ≤ n →
    ∃ col : Sym2 (Fin n) → Fin (C₁ * n), IsStarEdgeColoring col

lemma castLE_isStarEdgeColoring {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {col : Sym2 (Fin n) → Fin m₁} (hcol : IsStarEdgeColoring col) :
    IsStarEdgeColoring (fun e => Fin.castLE h (col e)) := by
  rcases hcol with ⟨hprop, hp4, hc4⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv heq
    exact hprop v hv (Fin.ext (by simpa using congrArg Fin.val heq))
  · intro v hv ⟨h1, h2⟩
    exact hp4 v hv ⟨Fin.ext (by simpa using congrArg Fin.val h1),
      Fin.ext (by simpa using congrArg Fin.val h2)⟩
  · intro v hv ⟨h1, h2⟩
    exact hc4 v hv ⟨Fin.ext (by simpa using congrArg Fin.val h1),
      Fin.ext (by simpa using congrArg Fin.val h2)⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_star_chromatic_index_of_complete_graphs.main := by
  rintro ⟨C₀, hC₀, h1⟩ ⟨C₁, hC₁, h2⟩
  let C : ℕ := max C₀ C₁
  have hC1 : 1 ≤ C := le_trans hC₀ (le_max_left C₀ C₁)
  refine ⟨C, fun n => ?_⟩
  rcases (by omega : n = 0 ∨ (1 ≤ n ∧ n ≤ 2) ∨ (3 ≤ n ∧ n ≤ 16) ∨ 17 ≤ n) with
      rfl | ⟨hn1, hn2⟩ | ⟨hn3, hn16⟩ | hn17
  · refine ⟨fun e => e.lift ⟨fun u _ => Fin.elim0 u, fun u _ => Fin.elim0 u⟩, ?_, ?_, ?_⟩
    · intro v _; exact Fin.elim0 (v 0)
    · intro v _; exact Fin.elim0 (v 0)
    · intro v _; exact Fin.elim0 (v 0)
  · have hpos : 0 < C * n := Nat.mul_pos hC1 hn1
    refine ⟨fun _ => ⟨0, hpos⟩, ?_, ?_, ?_⟩
    · intro v hv
      have hcard := Fintype.card_le_of_injective v hv
      simp only [Fintype.card_fin] at hcard
      omega
    · intro v hv
      have hcard := Fintype.card_le_of_injective v hv
      simp only [Fintype.card_fin] at hcard
      omega
    · intro v hv
      have hcard := Fintype.card_le_of_injective v hv
      simp only [Fintype.card_fin] at hcard
      omega
  · obtain ⟨col, hcol⟩ := h1 n hn3 hn16
    exact ⟨fun e => Fin.castLE (Nat.mul_le_mul_right n (le_max_left C₀ C₁)) (col e),
      castLE_isStarEdgeColoring _ hcol⟩
  · obtain ⟨col, hcol⟩ := h2 n hn17
    exact ⟨fun e => Fin.castLE (Nat.mul_le_mul_right n (le_max_right C₀ C₁)) (col e),
      castLE_isStarEdgeColoring _ hcol⟩

end OMA.R_opg_star_chromatic_index_of_complete_graphs_R2
