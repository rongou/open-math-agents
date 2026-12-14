import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- In the chart with uv at infinity, omit marked points on uv and on lines
from r to a deleted point. Each surviving pencil loses at most four rich
lines through deleted points and at most one vertical direction. -/
def H1 : Prop :=
  ∀ (V W : Finset ℝ²) (u v r : ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (d : ℝ),
    NonCollinearFor 5 (V : Set ℝ²) → W ⊆ V → u ∈ V → v ∈ V → r ∈ V →
    ¬ Collinear ℝ ({u, v, r} : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    (∀ w ∈ W, (∀ p ∈ ({u, v, r} : Finset ℝ²), ∃ L ∈ A, p ∈ L ∧ w ∈ L) ∧
      d ≤ (A.filter (fun L => w ∈ L)).card) →
    ∃ T X : Finset ℝ², V.card ≤ T.card + 4 ∧ T.card ≤ V.card ∧
      W.card ≤ X.card + 20 ∧ X ⊆ T ∧ (0 : ℝ²) ∈ T ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      ∀ w ∈ X, w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
        (T.filter (fun q => q 0 = w 0)).card = 3 ∧
        (T.filter (fun q => q 1 = w 1)).card = 3 ∧
        (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card = 4 ∧
        ∃ M : Finset ℝ, d ≤ M.card + (5 : ℝ) ∧
          ∀ m ∈ M, 4 ≤ (T.filter (fun q => q 1 - w 1 = m * (q 0 - w 0))).card

/-- Greedily choosing a mark excludes at most ten candidates across its
row, column and radial line, including the chosen point. -/
def H2 : Prop :=
  ∀ T X : Finset ℝ², X ⊆ T →
    (∀ w ∈ X, w 0 ≠ 0 ∧ (T.filter (fun q => q 0 = w 0)).card ≤ 3 ∧
      (T.filter (fun q => q 1 = w 1)).card ≤ 3 ∧
      (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card ≤ 4) →
    ∃ P ⊆ X, X.card ≤ 10 * P.card ∧ Set.InjOn (fun w : ℝ² => w 0) P ∧
      Set.InjOn (fun w : ℝ² => w 1) P ∧ Set.InjOn (fun w : ℝ² => w 1 / w 0) P

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3.H2 := by
  intro chart thin a ha
  obtain ⟨N, hN⟩ := exists_nat_gt (40 / a)
  refine ⟨a / 20, by positivity, N, ?_⟩
  intro V W u v r A hn h5 hW hu hv hr htri hsize hA hinc
  obtain ⟨T, X, hlower, hupper, hloss, hXT, hz, hT5, hf⟩ :=
    chart V W u v r A (a * V.card) h5 hW hu hv hr htri hA hinc
  obtain ⟨P, hPX, hpack, hx, hy, hs⟩ := thin T X hXT (by
    intro w hw
    obtain ⟨h, _, h₁, h₂, h₃, _⟩ := hf w hw
    exact ⟨h, h₁.le, h₂.le, h₃.le⟩)
  have hNV : (N : ℝ) ≤ V.card := by exact_mod_cast hn
  have hbig := (div_lt_iff₀ ha).mp (hN.trans_le hNV)
  have hscale := mul_le_mul_of_nonneg_left (show (T.card : ℝ) ≤ V.card by
    exact_mod_cast hupper) ha.le
  have hX : (W.card : ℝ) ≤ X.card + 20 := by exact_mod_cast hloss
  have hP : (X.card : ℝ) ≤ 10 * P.card := by exact_mod_cast hpack
  refine ⟨T, P, hlower, hPX.trans hXT, hz, hT5, by linarith, hx, hy, hs, ?_, ?_⟩
  · intro w hw
    obtain ⟨h, h', h₁, h₂, h₃, _⟩ := hf w (hPX hw)
    exact ⟨h, h', h₁, h₂, h₃⟩
  · intro w hw
    obtain ⟨_, _, _, _, _, M, hM, hlines⟩ := hf w (hPX hw)
    exact ⟨M, by linarith, hlines⟩

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1
