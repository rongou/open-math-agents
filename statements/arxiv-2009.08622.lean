import Mathlib

/-!
# Average rank zero for elliptic surfaces ordered by Mahler measure

Source [arXiv:2009.08622v2, Conjecture 1.1](https://arxiv.org/abs/2009.08622v2)
(Alex Cowan). Credit @deepqntm.

Fix positive degrees `m` and `n`. Average the ranks over `ℚ(T)` of the elliptic
curves `y² = x³ + A(T)x + B(T)` with `A, B ∈ ℤ[T]` of these exact degrees, nonzero
discriminant, and Mahler measures less than `M²` and `M³`, respectively.
The conjecture says this average tends to zero as `M` tends to infinity.
-/

namespace OMA.S_arxiv_2009_08622

open Filter Polynomial
open scoped BigOperators Topology

abbrev Model := ℤ[X] × ℤ[X]

noncomputable def genericCurve (P : Model) : WeierstrassCurve.Affine (RatFunc ℚ) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := algebraMap ℚ[X] (RatFunc ℚ) (P.1.map (Int.castRingHom ℚ))
  a₆ := algebraMap ℚ[X] (RatFunc ℚ) (P.2.map (Int.castRingHom ℚ))

def family (m n M : ℕ) : Set Model :=
  {P | P.1.natDegree = m ∧ P.2.natDegree = n ∧
    P.1.mapMahlerMeasure (Int.castRingHom ℂ) < (M : ℝ) ^ 2 ∧
    P.2.mapMahlerMeasure (Int.castRingHom ℂ) < (M : ℝ) ^ 3 ∧
    (genericCurve P).Δ ≠ 0}

noncomputable def genericRank (P : Model) : Cardinal := by
  classical
  exact Module.rank ℤ (genericCurve P).Point

noncomputable def averageRank (m n M : ℕ) : ℝ :=
  (∑ᶠ P ∈ family m n M, ((genericRank P).toNat : ℝ)) / (family m n M).ncard

theorem main :
    ∀ m n : ℕ, 0 < m → 0 < n →
      (∀ M : ℕ, 2 ≤ M → (family m n M).Finite ∧ (family m n M).Nonempty ∧
        ∀ P ∈ family m n M, genericRank P < Cardinal.aleph0) ∧
      Tendsto (averageRank m n) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2009_08622
