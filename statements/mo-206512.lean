import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Taylor

namespace OMA.S_mo_206512

noncomputable section

/-- The Morrey / Bramble-Hilbert vanishing-moment condition on `[a, b]`:
    `∫_a^b u^(k)(x) dx = 0` for all `0 ≤ k < m`. -/
def HasZeroMoments (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ k < m, ∫ x in a..b, iteratedDeriv k u x = 0

/-- Squared `W^{k,2}([a, b])` seminorm `|u|_{W^k_2}^2 = ∫_a^b (u^(k)(x))^2 dx`. -/
def sobolevL2SeminormSq (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, (iteratedDeriv k u x) ^ 2

/-- `W^{k,1}([a, b])` seminorm `|u|_{W^k_1} = ∫_a^b |u^(k)(x)| dx`. -/
def sobolevL1Seminorm (k : ℕ) (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, |iteratedDeriv k u x|

/-- Polynomials of degree strictly less than `m` as real functions `ℝ → ℝ`. -/
def IsPolyDegLt (m : ℕ) (q : ℝ → ℝ) : Prop :=
  ∃ c : Fin m → ℝ, ∀ x : ℝ, q x = ∑ i : Fin m, c i * x ^ (i : ℕ)

/-- Squared Euclidean distance on `ℝ^d`. -/
def euclidDistSq {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i - y i) ^ 2

/-- Line segment from `y` to `x` in `ℝ^d`, parametrized by `t ∈ [0, 1]`. -/
def lineSegment {d : ℕ} (y x : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i => y i + t * (x i - y i)

/-- Explicit constructive constants for Morrey's inequality and the Bramble-Hilbert lemma:
    1. Sharp 1D `W^{j,∞}` Morrey-Poincare inequality with explicit constant `(1/2)^(m-j)`
       and sharpness for `m = 1, j = 0`.
    2. Explicit constructive 1D `W^{j,2}` Morrey-Poincare inequality with constant
       `6^(-(m-j)/2)` (squared form `(R^2/6)^(m-j)`).
    3. Explicit constructive 1D `W^{j,1}` Morrey-Poincare inequality with constant `1`.
    4. Multi-dimensional constructive Taylor-Bramble-Hilbert remainder on any convex
       domain `G ⊆ ℝ^d` of Euclidean diameter `≤ R`, with explicit constant `1 / m!`.
    5. Constructive existence of the Morrey projection polynomial `q ∈ P_{m-1}` and
       the resulting explicit Bramble-Hilbert lemma in `W^{m,2}([a, b])`. -/
theorem main :
    -- Part 1: Sharp 1D L^∞ Morrey-Poincare constant (1/2)^(m-j) and m = 1 sharpness
    ((∀ (a b : ℝ), a < b → ∀ (m : ℕ) (u : ℝ → ℝ) (M : ℝ),
        ContDiff ℝ (m : ℕ) u → HasZeroMoments m a b u →
        0 ≤ M → (∀ x ∈ Set.Icc a b, |iteratedDeriv m u x| ≤ M) →
        ∀ j ≤ m, ∀ x ∈ Set.Icc a b,
          |iteratedDeriv j u x| ≤ ((b - a) / 2) ^ (m - j) * M) ∧
     (∀ (a b : ℝ), a < b →
        let v : ℝ → ℝ := fun x => x - (a + b) / 2
        ContDiff ℝ (1 : ℕ) v ∧ HasZeroMoments 1 a b v ∧
        (∀ x ∈ Set.Icc a b, |iteratedDeriv 1 v x| ≤ 1) ∧
        |iteratedDeriv 0 v b| = (b - a) / 2)) ∧
    -- Part 2: Explicit constructive 1D L^2 Morrey-Poincare constant (R^2 / 6)^(m - j)
    (∀ (a b : ℝ), a < b → ∀ (m : ℕ) (u : ℝ → ℝ),
        ContDiff ℝ (m : ℕ) u → HasZeroMoments m a b u →
        ∀ j ≤ m,
          sobolevL2SeminormSq j a b u ≤
            ((b - a) ^ 2 / 6) ^ (m - j) * sobolevL2SeminormSq m a b u) ∧
    -- Part 3: Explicit constructive 1D L^1 Morrey-Poincare constant R^(m - j)
    (∀ (a b : ℝ), a < b → ∀ (m : ℕ) (u : ℝ → ℝ),
        ContDiff ℝ (m : ℕ) u → HasZeroMoments m a b u →
        ∀ j ≤ m,
          sobolevL1Seminorm j a b u ≤
            (b - a) ^ (m - j) * sobolevL1Seminorm m a b u) ∧
    -- Part 4: Multi-dimensional convex-domain Taylor-Bramble-Hilbert remainder (1 / m!)
    (∀ (d m : ℕ), 1 ≤ m → ∀ (R M : ℝ), 0 ≤ R → 0 ≤ M →
        ∀ (G : Set (Fin d → ℝ)),
        (∀ x ∈ G, ∀ y ∈ G, euclidDistSq x y ≤ R ^ 2) →
        ∀ (u : (Fin d → ℝ) → ℝ),
        (∀ x ∈ G, ∀ y ∈ G,
          ContDiffOn ℝ (m : ℕ) (fun t => u (lineSegment y x t)) (Set.Icc 0 1) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |iteratedDeriv m (fun s => u (lineSegment y x s)) t| ≤
              M * (Real.sqrt (euclidDistSq x y)) ^ m) →
        ∀ x ∈ G, ∀ y ∈ G,
          |u x - taylorWithinEval (fun t => u (lineSegment y x t))
              (m - 1) (Set.Icc 0 1) 0 1| ≤
            M * R ^ m / (m.factorial : ℝ)) ∧
    -- Part 5: Constructive Morrey projection polynomial & explicit Bramble-Hilbert lemma
    (∀ (a b : ℝ), a < b → ∀ (m : ℕ) (u : ℝ → ℝ),
        ContDiff ℝ (m : ℕ) u →
        (∃ q : ℝ → ℝ, IsPolyDegLt m q ∧
          ContDiff ℝ (m : ℕ) (fun x => u x - q x) ∧
          HasZeroMoments m a b (fun x => u x - q x) ∧
          ∀ x : ℝ,
            iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x) ∧
        (∀ (F : (ℝ → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
          (∀ (v q : ℝ → ℝ), IsPolyDegLt m q → F (fun x => v x - q x) = F v) →
          (∀ v : ℝ → ℝ, ContDiff ℝ (m : ℕ) v →
            |F v| ≤ K * ∑ j ∈ Finset.range (m + 1),
              Real.sqrt (sobolevL2SeminormSq j a b v)) →
          |F u| ≤ K *
            (∑ j ∈ Finset.range (m + 1),
              Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j))) *
            Real.sqrt (sobolevL2SeminormSq m a b u))) := by
  sorry

end

end OMA.S_mo_206512
