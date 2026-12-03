import Mathlib

/-!
# Asymptotic count of edge-wave quasi-eigenvalues

Julien Mayrand, Charles Senécal, and Simon St-Amant,
*Asymptotics of sloshing eigenvalues for a triangular prism*, Theorem 1.5
(equation 17, proved in §4.1).
https://arxiv.org/abs/2007.15160

The edge-wave families from the two corners have spacings proportional to
the sines of odd multiples of the corresponding angles. When both angle
denominators are odd, the additional family has spacing π / M.
Each family is counted with multiplicity and with a strict cutoff.
-/

open Filter Asymptotics

namespace OMA.S_arxiv_2007_15160

noncomputable def cornerSine (q m : ℕ) : ℝ :=
  Real.sin ((2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ))))

noncomputable def countFamily (a σ : ℝ) : ℝ :=
  ({n : ℕ | 0 < n ∧ (n : ℝ) * a < σ}.ncard : ℝ)

noncomputable def edgeCount (q r : ℕ) (M σ : ℝ) : ℝ :=
  (((q * r) % 2 : ℕ) : ℝ) * countFamily (Real.pi / M) σ +
    (∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ) +
    ∑ m ∈ Finset.range (r / 2), countFamily (Real.pi * cornerSine r m / M) σ

theorem main : ∀ (q r : ℕ) (hq : 1 ≤ q) (hr : 1 ≤ r) (hqr : q ≠ 1 ∨ r ≠ 1)
    (M : ℝ) (hM : 0 < M),
    (fun σ : ℝ => edgeCount q r M σ -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m))) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
  sorry

end OMA.S_arxiv_2007_15160
