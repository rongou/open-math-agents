import OMAStatements.S_arxiv_2107_00216

/-!
Source: https://arxiv.org/abs/2107.00216
Credit: @marcusbuffett

The two four-cycles share a pair of opposite edges. Their simple union is
K₄, drawn with a vertex inside a triangle. In dimension three the 81
collections of local pairings give a negative inner sum.
-/

open OMA.S_arxiv_2107_00216

namespace OMA

def red : Edges 4 4 := ![(0, 1), (0, 3), (1, 2), (2, 3)]
def blue : Edges 4 4 := ![(0, 1), (0, 2), (1, 3), (2, 3)]

def pos : Fin 4 → ℝ × ℝ := ![(0, 0), (3, 0), (0, 3), (1, 1)]

theorem pos_injective : Function.Injective pos := by
  intro u w h
  fin_cases u <;> fin_cases w <;> first
    | rfl
    | norm_num [pos, Prod.mk.injEq] at h

theorem avoids_vertices (u w z : Fin 4) (huw : u < w)
    (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) :
    edgePoint (pos u) (pos w) t ≠ pos z := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  clear h
  fin_cases u <;> fin_cases w <;> norm_num [Fin.lt_def] at huw
  all_goals fin_cases z <;>
    norm_num [pos, edgePoint] at hx <;>
    norm_num [pos, edgePoint] at hy <;>
    linarith

theorem no_crossings (u w x y : Fin 4) (huw : u < w) (hxy : x < y)
    (hne : (u, w) ≠ (x, y)) (s t : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    edgePoint (pos u) (pos w) s ≠ edgePoint (pos x) (pos y) t := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  clear h
  fin_cases u <;> fin_cases w <;> norm_num [Fin.lt_def] at huw
  all_goals fin_cases x <;> fin_cases y <;>
    norm_num [Fin.lt_def] at hxy <;> norm_num [Prod.mk.injEq] at hne
  all_goals norm_num [pos, edgePoint] at hx <;>
    norm_num [pos, edgePoint] at hy <;>
    linarith

theorem planar : Planar (Fin.addCases red blue) :=
  ⟨pos, pos_injective, fun u w z huw _ => avoids_vertices u w z huw,
    fun u w x y huw hxy hn _ _ => no_crossings u w x y huw hxy hn⟩

set_option maxHeartbeats 3000000 in
theorem negative : innerSum 3 red blue < 0 := by decide +kernel

end OMA

open OMA in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_00216.main) := by
  intro h
  have hG : ∀ i, (red i).1 ≠ (red i).2 := by decide
  have hH : ∀ i, (blue i).1 ≠ (blue i).2 := by decide
  have hDeg : ∀ u, (incident red u).length = (incident blue u).length := by decide
  exact (not_le_of_gt negative) (h 4 4 4 3 (by decide) red blue hG hH hDeg planar)
