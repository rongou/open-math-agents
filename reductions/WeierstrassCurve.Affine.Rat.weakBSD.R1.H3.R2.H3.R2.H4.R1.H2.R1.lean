import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1

open Filter MeasureTheory Set UpperHalfPlane
open scoped Topology

/-- Exponential truncation error for the upper-half Fourier expansion.
For a coefficient of index n, use n t ≥ (n + t)/2 on t ≥ 1.
Splitting 2 n t into n, t/2, and at least m/2 for n > m
bounds the tail by an integrable exponential times exp(-π c m/2).
This estimate is independent of the elliptic curve and the reflection sign. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (c : ℝ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    let U (j : ℕ) (t : ℝ) := (Real.log t)^j • F t
    let w (j n : ℕ) : ℝ :=
      ∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2 * Real.pi * c * n * t))
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ j : ℕ, IntegrableOn (U j) (Ioi 1) ∧
      ∀ m : ℕ,
        ‖(∫ t in Ioi (1 : ℝ), U j t) -
          ∑ n ∈ Finset.range m, (qExpansion 1 f).coeff (n + 1) * (w j (n + 1) : ℂ)‖ ≤
          B j * Real.exp (-(Real.pi * c * m / 2))

/-- For one permitted moment, finitely many elliptic coefficients already
beat any given exponentially decreasing error bar. The weights are fixed
real integrals, independent of the curve and its L-function. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (c : ℝ) (e : ℕ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    (∀ t > 0, F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let w (j n : ℕ) : ℝ :=
      ∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2 * Real.pi * c * n * t))
    ∀ B : ℕ → ℝ, (∀ j, 0 ≤ B j) →
      ∃ j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), j % 2 = e % 2 ∧
        ∃ m : ℕ, B j * Real.exp (-(Real.pi * c * m / 2)) <
          ‖∑ n ∈ Finset.range m, (E.LFunction (n+1) : ℂ) * (w j (n+1) : ℂ)‖

-- uses note #709637
lemma eventual_tail_certificate {U : ℝ → ℂ} {a : ℝ} (hi : IntegrableOn U (Ioi a))
    (hne : (∫ t in Ioi a, U t) ≠ 0) :
    ∀ᶠ T : ℝ in atTop, a < T ∧ (∫ t in Ioi T, ‖U t‖) < ‖∫ t in Ioc a T, U t‖ := by
  have hpart : Tendsto (fun T : ℝ ↦ ∫ t in a..T, U t) atTop (𝓝 (∫ t in Ioi a, U t)) :=
    intervalIntegral_tendsto_integral_Ioi a hi tendsto_id
  have htail : Tendsto (fun T : ℝ ↦ ∫ t in Ioi T, ‖U t‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hlt := htail.eventually_lt hpart.norm (norm_pos_iff.mpr hne)
  filter_upwards [eventually_gt_atTop a, hlt] with T hT h
  rw [intervalIntegral.integral_of_le hT.le] at h
  exact ⟨hT, h⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.H2 := by
  intro h1 h2 E hE N hN f hf c e hc F he V
  let U (j : ℕ) (t : ℝ) := (Real.log t)^j • F t
  let w (j n : ℕ) : ℝ :=
    ∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2 * Real.pi * c * n * t))
  obtain ⟨B, hB, hab⟩ := h1 N f c hc
  obtain ⟨j, hj, hpar, m, hlarge⟩ := h2 E N f hf c e hc he B hB
  let P : ℂ := ∑ n ∈ Finset.range m, (E.LFunction (n+1) : ℂ) * (w j (n+1) : ℂ)
  have hrew : (∑ n ∈ Finset.range m, (qExpansion 1 f).coeff (n+1) * (w j (n+1) : ℂ)) = P := by
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [hf (n+1) (Nat.succ_le_succ (Nat.zero_le n))]
  have hclose : ‖(∫ t in Ioi (1 : ℝ), U j t) - P‖ ≤
      B j * Real.exp (-(Real.pi * c * m / 2)) := by
    rw [← hrew]
    exact (hab j).2 m
  have hne : (∫ t in Ioi (1 : ℝ), U j t) ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at hclose
    exact (not_lt_of_ge hclose) hlarge
  obtain ⟨T, ht, htail⟩ := (eventual_tail_certificate (hab j).1 hne).exists
  exact ⟨j, hj, hpar, T, ht, htail⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1
