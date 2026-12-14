import Mathlib

namespace OMA.S_mo_279043

/-- Action of a homography `M ∈ GL₂(R)` on an affine point `z ∈ R` of the projective line `ℙ¹(R)`
whenever the denominator `M 1 0 * z + M 1 1` is a unit in `R`. -/
noncomputable def homographyAct {R : Type} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin 2) R) (z : R)
    (hz : IsUnit (M.1 1 0 * z + M.1 1 1)) : R :=
  (M.1 0 0 * z + M.1 0 1) * ↑hz.unit⁻¹

/-- Cross-ratio of four affine points `z₁, z₂, z₃, z₄ ∈ R` on `ℙ¹(R)` whenever `z₁ - z₄` and
`z₂ - z₃` are units in `R`. -/
noncomputable def crossRatio {R : Type} [CommRing R]
    (z₁ z₂ z₃ z₄ : R) (h14 : IsUnit (z₁ - z₄)) (h23 : IsUnit (z₂ - z₃)) : R :=
  (z₁ - z₃) * (z₂ - z₄) * (↑h14.unit⁻¹ * ↑h23.unit⁻¹)

/-- The `n`-truncated jet ring `K[ε] / (εⁿ)` over a field `K`. -/
abbrev JetRing (K : Type) [Field K] (n : ℕ) : Type :=
  Polynomial K ⧸ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))

/-- The nilpotent jet generator `ε = X mod (Xⁿ)` in `JetRing K n`. -/
noncomputable def jetEps (K : Type) [Field K] (n : ℕ) : JetRing K n :=
  Ideal.Quotient.mk _ Polynomial.X

/-- The 3-jet `a₀ + a₁ ε + (a₂/2) ε² + (a₃/6) ε³` in `K[ε]/(ε⁴)`. -/
noncomputable def jet3Poly {K : Type} [Field K] (a₀ a₁ a₂ a₃ : K) : JetRing K 4 :=
  Ideal.Quotient.mk _
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C (a₂ / 2) * Polynomial.X ^ 2 + Polynomial.C (a₃ / 6) * Polynomial.X ^ 3)

/-- The algebraic Schwarzian invariant `a₃ / a₁ - (3 / 2) * (a₂ / a₁)²` of a 3-jet. -/
noncomputable def schwarzianJet {K : Type} [Field K] (a₁ a₂ a₃ : K) : K :=
  a₃ / a₁ - (3 / 2 : K) * (a₂ / a₁) ^ 2

/-- Truncation homomorphism `K[ε]/(ε⁴) →+* K[ε]/(ε³)` forgetting the cubic jet term. -/
noncomputable def jetTrunc43 (K : Type) [Field K] : JetRing K 4 →+* JetRing K 3 :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr ⟨Polynomial.X, pow_succ Polynomial.X 3⟩)

/-- Normalized divided-difference power series `(f(u h) - f(v h)) / ((u - v) h)` in `K⟦h⟧`. -/
noncomputable def divDiff {K : Type} [Field K] (f : PowerSeries K) (u v : K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    f.coeff (n + 1) * ∑ k ∈ Finset.range (n + 1), u ^ k * v ^ (n - k)

/-- The Schwarzian derivative `D³f / Df - (3 / 2) * (D²f / Df)²` in a differential field `(F, D)`. -/
noncomputable def schwarzianDeriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (f : F) : F :=
  D (D (D f)) / D f - (3 / 2 : F) * (D (D f) / D f) ^ 2

theorem main :
    -- Part 1: Homography action and cross-ratio invariance on ℙ¹(R) over any commutative ring R
    (∀ (R : Type) [CommRing R] (M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) R) (z : R)
      (h₂ : IsUnit (M₂.1 1 0 * z + M₂.1 1 1))
      (h₁ : IsUnit (M₁.1 1 0 * homographyAct M₂ z h₂ + M₁.1 1 1))
      (h₁₂ : IsUnit ((M₁ * M₂).1 1 0 * z + (M₁ * M₂).1 1 1)),
      homographyAct (M₁ * M₂) z h₁₂ = homographyAct M₁ (homographyAct M₂ z h₂) h₁) ∧
    (∀ (R : Type) [CommRing R] (M : Matrix.GeneralLinearGroup (Fin 2) R) (z₁ z₂ z₃ z₄ : R)
      (h₁ : IsUnit (M.1 1 0 * z₁ + M.1 1 1)) (h₂ : IsUnit (M.1 1 0 * z₂ + M.1 1 1))
      (h₃ : IsUnit (M.1 1 0 * z₃ + M.1 1 1)) (h₄ : IsUnit (M.1 1 0 * z₄ + M.1 1 1))
      (h14 : IsUnit (z₁ - z₄)) (h23 : IsUnit (z₂ - z₃)),
      ∃ (h14' : IsUnit (homographyAct M z₁ h₁ - homographyAct M z₄ h₄))
        (h23' : IsUnit (homographyAct M z₂ h₂ - homographyAct M z₃ h₃)),
        crossRatio (homographyAct M z₁ h₁) (homographyAct M z₂ h₂)
          (homographyAct M z₃ h₃) (homographyAct M z₄ h₄) h14' h23' =
          crossRatio z₁ z₂ z₃ z₄ h14 h23) ∧
    -- Part 2: Unique osculating K-homography in K[ε]/(ε³) and Schwarzian as 3-jet obstruction in K[ε]/(ε⁴)
    (∀ (K : Type) [Field K] [CharZero K] (a₀ a₁ a₂ a₃ : K), a₁ ≠ 0 →
      (∃ (M : Matrix.GeneralLinearGroup (Fin 2) K)
        (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1)),
        jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
          jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃)) ∧
      (∀ (M : Matrix.GeneralLinearGroup (Fin 2) K)
        (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1)),
        jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
          jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃) →
        jet3Poly a₀ a₁ a₂ a₃ -
          homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM =
          algebraMap K (JetRing K 4) (a₁ / 6 * schwarzianJet a₁ a₂ a₃) * jetEps K 4 ^ 3 ∧
        ∃ (hMinv : IsUnit ((M⁻¹.map (algebraMap K (JetRing K 4))).1 1 0 * jet3Poly a₀ a₁ a₂ a₃ +
            (M⁻¹.map (algebraMap K (JetRing K 4))).1 1 1)),
          homographyAct (M⁻¹.map (algebraMap K (JetRing K 4))) (jet3Poly a₀ a₁ a₂ a₃) hMinv =
            jetEps K 4 + algebraMap K (JetRing K 4) (schwarzianJet a₁ a₂ a₃ / 6) * jetEps K 4 ^ 3) ∧
      ((∃ (M : Matrix.GeneralLinearGroup (Fin 2) K)
        (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1)),
        homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM =
          jet3Poly a₀ a₁ a₂ a₃) ↔
        schwarzianJet a₁ a₂ a₃ = 0)) ∧
    -- Part 3: Infinitesimal cross-ratio distortion in PowerSeries K
    (∀ (K : Type) [Field K] [CharZero K] (f : PowerSeries K) (u₁ u₂ u₃ u₄ : K),
      f.coeff 1 ≠ 0 →
      (∀ u v : K, PowerSeries.rescale u f - PowerSeries.rescale v f =
        (PowerSeries.C (u - v) * PowerSeries.X) * divDiff f u v) ∧
      ∃ (hD : IsUnit (divDiff f u₁ u₄ * divDiff f u₂ u₃)),
        let R := (divDiff f u₁ u₃ * divDiff f u₂ u₄) * ↑hD.unit⁻¹
        R.coeff 0 = 1 ∧ R.coeff 1 = 0 ∧
        R.coeff 2 = ((u₁ - u₂) * (u₃ - u₄) / 6) *
          schwarzianJet (f.coeff 1) (2 * f.coeff 2) (6 * f.coeff 3)) ∧
    -- Part 4: Differential-algebraic GL₂-invariance and SL₂ projective connection (Hill's equation)
    (∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
      (D : Derivation K F F),
      (∀ (f a b c d : F), D f ≠ 0 →
        D a = 0 → D b = 0 → D c = 0 → D d = 0 →
        a * d - b * c ≠ 0 → c * f + d ≠ 0 →
        D ((a * f + b) / (c * f + d)) ≠ 0 ∧
        schwarzianDeriv D ((a * f + b) / (c * f + d)) = schwarzianDeriv D f) ∧
      (∀ (u₁ u₂ q : F),
        D (D u₁) + (q / 2) * u₁ = 0 →
        D (D u₂) + (q / 2) * u₂ = 0 →
        u₂ ≠ 0 → u₁ * D u₂ - u₂ * D u₁ ≠ 0 →
        D (u₁ / u₂) ≠ 0 ∧ schwarzianDeriv D (u₁ / u₂) = q) ∧
      (∀ (f w : F), D f ≠ 0 → w ^ 2 = (D f)⁻¹ →
        let u₁ := f * w
        let u₂ := w
        u₂ ≠ 0 ∧ u₁ / u₂ = f ∧ u₁ * D u₂ - u₂ * D u₁ = -1 ∧
        D (D u₁) + (schwarzianDeriv D f / 2) * u₁ = 0 ∧
        D (D u₂) + (schwarzianDeriv D f / 2) * u₂ = 0)) := by
  sorry

end OMA.S_mo_279043
