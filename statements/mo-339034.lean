import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Inclusion–exclusion formula for the hypervolume indicator of anchored boxes

Source: https://mathoverflow.net/questions/339034, question body ("The specialized problem
for anchored boxes is adding the condition $\vec a = \vec a_1 = \dots = \vec a_n$. Computing
the Lebesgue measure of the union of anchored boxes is known as the 'hypervolume indicator'
problem (HVI problem).").

In Mathlib, an anchored box `[0, b_i]` in `ℝ^d` (`Fin d → ℝ`) with `0 ≤ b i j` is
`anchoredBox b i := Set.pi Set.univ (fun j : Fin d => Set.Icc (0 : ℝ) (b i j))`.
We formalize the exact inclusion–exclusion formula for the `d`-dimensional Lebesgue measure
(`MeasureTheory.volume`) of the union `⋃ i : Fin n, anchoredBox b i`:
`(MeasureTheory.volume (⋃ i : Fin n, anchoredBox b i)).toReal =
 ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
   (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin d, (S.inf' hS (fun i => b i j))`,
written with `Finset.inf'` on nonempty `S` via `attach`.

Credit: @yhay81

Not stated here: computational complexity bounds (such as `O(n^{d/3} polylog n)`) for
computing the hypervolume indicator in dimension `d ≥ 4`.
-/

namespace OMA.S_mo_339034

open MeasureTheory

def anchoredBox {n d : ℕ} (b : Fin n → Fin d → ℝ) (i : Fin n) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun j : Fin d => Set.Icc (0 : ℝ) (b i j))

noncomputable def boxInf {n d : ℕ} (b : Fin n → Fin d → ℝ) (S : Finset (Fin n)) (j : Fin d) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun i => b i j) else 0

theorem main :
    ∀ (n d : ℕ) (b : Fin n → Fin d → ℝ),
      (∀ i j, 0 ≤ b i j) →
        (volume (⋃ i : Fin n, anchoredBox b i)).toReal =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
            (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin d, boxInf b S j := by
  sorry

end OMA.S_mo_339034
