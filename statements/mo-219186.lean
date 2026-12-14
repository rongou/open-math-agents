import Mathlib

/-!
# Convergence of convex combinations in topological vector spaces

Source: https://mathoverflow.net/questions/219186
Credit: @marcusbuffett

The assertion fails in convergence in measure, even for the unit
interval and even if one allows a subnet of the convex combinations.
At level n, divide the interval into n+1 cells. The functions are
n+1 times the cell indicators. Their supports shrink uniformly in
measure, but averaging an entire level gives the constant one. In the
directed preorder by level, all functions from a given level belong to
the tail based at any index of that level.
-/

open MeasureTheory Filter Set

namespace OMA.S_mo_219186

abbrev Index := Σ n : ℕ, Fin (n + 1)

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Ico 0 1)

def part (n : ℕ) (k : Fin (n + 1)) : Set ℝ :=
  Ico ((k.val : ℝ) / (n + 1)) ((k.val + 1 : ℝ) / (n + 1))

noncomputable def u (i : Index) : ℝ → ℝ :=
  (part i.1 i.2).indicator (fun _ ↦ (i.1 : ℝ) + 1)

noncomputable def averages (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (1 / ((n : ℝ) + 1)) * u ⟨n, k⟩ x

theorem main :
    (∀ i, Measurable (u i)) ∧
    TendstoInMeasure unitMeasure u (comap Sigma.fst atTop) (fun _ ↦ (0 : ℝ)) ∧
    (∀ n x, x ∈ Ico (0 : ℝ) 1 → averages n x = 1) ∧
    (∀ {J : Type*} (l : Filter J) [l.NeBot] (j : J → ℕ),
      ¬ TendstoInMeasure unitMeasure (fun i ↦ averages (j i)) l (fun _ ↦ (0 : ℝ))) := by
  sorry

end OMA.S_mo_219186
