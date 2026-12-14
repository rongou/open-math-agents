import OMAStatements.S_oeis_a379600
import Mathlib

open OMA.S_oeis_a379600

-- Problem: OEIS A379600 (Strict nesting in the greedy sequence of primitive right triangles)
-- Upstream: statements/oeis-a379600.lean (declaration OMA.S_oeis_a379600.main)
-- Credit: @MattGaiser
-- Disproof via the 94th->95th step (bound = 10353, i = 93):
--   prev  = (5445, 6308, 8333), semiperimeter 10043
--   next  = (5568, 6545, 8593), semiperimeter 10353
--   outer = (5676, 6307, 8485), semiperimeter 10234 < 10353
-- Rotating prev by the Pythagorean rational angle 2 * arctan(1/97)
-- (cos = 4704/4705, sin = 97/4705) embeds prev strictly inside outer.

private def pairBool (l : List Triangle) : Bool :=
  decide (l[93]? = some ⟨5445, 6308, 8333⟩) && decide (l[94]? = some ⟨5568, 6545, 8593⟩)

private lemma pairBool_iff (l : List Triangle) :
    pairBool l = true ↔
      l[93]? = some ⟨5445, 6308, 8333⟩ ∧ l[94]? = some ⟨5568, 6545, 8593⟩ := by
  simp [pairBool]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
private lemma prefix_93_94 :
    (prefixThrough 10353)[93]? = some ⟨5445, 6308, 8333⟩ ∧
    (prefixThrough 10353)[94]? = some ⟨5568, 6545, 8593⟩ := by
  apply (pairBool_iff _).mp
  decide +kernel

private lemma outer_prim :
    primitive ⟨5676, 6307, 8485⟩ := by
  unfold primitive
  decide +kernel

private lemma outer_semi :
    (⟨5676, 6307, 8485⟩ : Triangle).semi <
      (⟨5568, 6545, 8593⟩ : Triangle).semi := by
  unfold Triangle.semi
  decide +kernel

private lemma prev_fits_outer :
    strictlyFits ⟨5445, 6308, 8333⟩ ⟨5676, 6307, 8485⟩ := by
  unfold strictlyFits
  refine ⟨((8570969 : ℝ) / 65870, (1 : ℝ) / 14),
    ((367156889 : ℝ) / 65870, (1479803 : ℝ) / 13174),
    ((1 : ℝ) / 14, (415424353 : ℝ) / 65870), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (unfold inside; dsimp; norm_num; done) | (unfold sqDist; dsimp; norm_num; done)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379600.main) := by
  intro hmain
  obtain ⟨h93, h94⟩ := prefix_93_94
  exact hmain 10353 93 ⟨5445, 6308, 8333⟩ ⟨5568, 6545, 8593⟩ ⟨5676, 6307, 8485⟩
    h93 h94 outer_prim outer_semi prev_fits_outer
