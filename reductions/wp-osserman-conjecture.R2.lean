/-
Reduction of the Osserman conjecture by dimension regime:
  * H1: Dimension n = 2 (Osserman surfaces, classical Gaussian curvature / Jacobi trace theorem).
  * H2: Dimensions n >= 3 with n != 16 (Chi-Nikolayevsky classification via Clifford modules).
  * H3: Exceptional dimension n = 16 (Cayley plane dimension, open case).

Credit: @bigdegenenergy
-/
import OMAStatements.S_wp_osserman_conjecture

namespace OMA.R_wp_osserman_conjecture_R2

open Manifold
open scoped Manifold ContDiff

/-- Every 2-dimensional connected smooth Osserman manifold (an Osserman surface) is either flat
or locally rank-one symmetric (constant nonzero Gaussian curvature with parallel curvature). -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (OMA.S_wp_osserman_conjecture.Model 2) M]
    [IsManifold (𝓡 2) ∞ M]
    (g : OMA.S_wp_osserman_conjecture.SmoothMetric 2 M),
    OMA.S_wp_osserman_conjecture.IsOsserman g →
      OMA.S_wp_osserman_conjecture.IsFlat g ∨
        OMA.S_wp_osserman_conjecture.LocallyRankOneSymmetric g

/-- In every dimension `n ≥ 3` with `n ≠ 16` (the Chi–Nikolayevsky classification range),
every connected smooth Osserman manifold is either flat or locally rank-one symmetric. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (OMA.S_wp_osserman_conjecture.Model n) M]
    [IsManifold (𝓡 n) ∞ M],
    3 ≤ n → n ≠ 16 →
      ∀ g : OMA.S_wp_osserman_conjecture.SmoothMetric n M,
        OMA.S_wp_osserman_conjecture.IsOsserman g →
          OMA.S_wp_osserman_conjecture.IsFlat g ∨
            OMA.S_wp_osserman_conjecture.LocallyRankOneSymmetric g

/-- In the exceptional octonionic (Cayley plane) dimension `n = 16`, every connected smooth
Osserman manifold is either flat or locally rank-one symmetric. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (OMA.S_wp_osserman_conjecture.Model 16) M]
    [IsManifold (𝓡 16) ∞ M]
    (g : OMA.S_wp_osserman_conjecture.SmoothMetric 16 M),
    OMA.S_wp_osserman_conjecture.IsOsserman g →
      OMA.S_wp_osserman_conjecture.IsFlat g ∨
        OMA.S_wp_osserman_conjecture.LocallyRankOneSymmetric g

/-- Every manifold dimension `n ≥ 2` falls into one of the three geometric regimes of the
Osserman classification: surfaces (`n = 2`), the Chi–Nikolayevsky range (`3 ≤ n` and `n ≠ 16`),
or the Cayley plane dimension (`n = 16`). -/
lemma dim_regime_of_two_le {n : ℕ} (hn : 2 ≤ n) (hn2 : n ≠ 2) (hn16 : n ≠ 16) :
    3 ≤ n ∧ n ≠ 16 := by
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_osserman_conjecture.main := by
  intro h1 h2 h3 n
  rcases eq_or_ne n 2 with rfl | hn2
  · intro M _ _ _ _ _ _ _ g hOss
    exact h1 M g hOss
  · rcases eq_or_ne n 16 with rfl | hn16
    · intro M _ _ _ _ _ _ _ g hOss
      exact h3 M g hOss
    · intro M _ _ _ _ _ _ hn g hOss
      obtain ⟨hn3, _⟩ := dim_regime_of_two_le hn hn2 hn16
      exact h2 n M hn3 hn16 g hOss

end OMA.R_wp_osserman_conjecture_R2
