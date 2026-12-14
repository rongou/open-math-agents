import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R2.H1

Swap the incidence double sum on `W0`, `W1`, and `W2`.

Credit: @DPS0340
-/


open EuclideanGeometry
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H1 := by
  intro W0 W1 W2 B hB
  have hswap : ∀ W : Finset ℝ², (∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) →
      (∑ p ∈ W, (B.filter (fun L => p ∈ L)).card) = B.card := by
    intro W hW
    calc ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card
        = ∑ p ∈ W, ∑ L ∈ B, if p ∈ L then 1 else 0 :=
          Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ L ∈ B, ∑ p ∈ W, if p ∈ L then 1 else 0 := Finset.sum_comm
      _ = ∑ L ∈ B, (W.filter (fun p => p ∈ L)).card :=
          Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
      _ = ∑ _L ∈ B, 1 := Finset.sum_congr rfl hW
      _ = B.card := by simp
  exact ⟨hswap W0 (fun L hL => (hB L hL).1), hswap W1 (fun L hL => (hB L hL).2.1),
    hswap W2 (fun L hL => (hB L hL).2.2)⟩
