import Mathlib

/-!
# Long-time Strichartz estimates on generic tori

Source: https://arxiv.org/html/1810.05630, Conjecture 1.1.

Symmetric coefficient matrices are parametrized by their upper triangular
entries for Lebesgue measure. We use the parameter region E of the conjecture,
without fixing a diagonal entry. Fourier polynomials are expressed on a
unit cube, with the L² norm of the initial data given by Parseval.
-/

namespace OMA.S_arxiv_1810_05630

open MeasureTheory
open scoped BigOperators

abbrev Upper (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

def entry {d : ℕ} (a : Upper d → ℝ) (i j : Fin d) : ℝ :=
  a ⟨(min i j, max i j), le_trans (min_le_left i j) (le_max_left i j)⟩

def InRegion {d : ℕ} (a : Upper d → ℝ) : Prop :=
  (∀ ij, |a ij| ≤ 2) ∧
    ∀ (e : ℝ) (v : Fin d → ℝ), v ≠ 0 →
      (∀ i, ∑ j, entry a i j * v j = e * v i) → 1 < |e|

noncomputable def evolution {d : ℕ} (a : Upper d → ℝ)
    (f : (Fin d → ℤ) →₀ ℂ) (t : ℝ) (x : Fin d → ℝ) : ℂ :=
  ∑ k ∈ f.support, f k * Complex.exp
    ((2 * Real.pi * ((∑ i, (k i : ℝ) * x i) -
      t * ∑ i, ∑ j, entry a i j * (k i : ℝ) * (k j : ℝ)) : ℝ) * Complex.I)

theorem main :
    ∀ d : ℕ, 0 < d →
      ∀ᵐ a : Upper d → ℝ ∂volume, InRegion a →
        ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
          ∃ K : ℝ, 0 < K ∧
            ∀ (N T : ℝ), 1 ≤ N → 1 ≤ T →
              ∀ f : (Fin d → ℤ) →₀ ℂ,
                (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
                (∫ t in Set.Icc 0 T,
                  ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                    ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                  K * N ^ ε *
                    (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                      T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                    Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) := by
  sorry

end OMA.S_arxiv_1810_05630
