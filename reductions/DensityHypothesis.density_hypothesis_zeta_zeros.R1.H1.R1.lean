import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1

-- Credit: @Oceanswave

/-!
# Riemann Hypothesis: Entire Even Xi-Function (Hardy–Pólya) Formulation

`DensityHypothesis.density_hypothesis_zeta_zeros.R1.H1` is `RiemannHypothesis`, stated in terms
of nontrivial zeros of `riemannZeta` away from `s = 1` and `-2 * (n + 1)`.

This reduction transforms `RiemannHypothesis` into the **Riemann–Hardy–Pólya entire even
Xi-function** formulation via the completed zeta function `completedRiemannZeta₀`:
$$\Xi(z) := \left(\frac{1}{4} + z^2\right) \Lambda_0\!\left(\frac{1}{2} + i z\right) - 1,$$
where `completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)` and
`s * (1 - s) = 1 / 4 + z ^ 2` under the rotation `s = 1 / 2 + i z` (`z = -i (s - 1 / 2)`):
1. `Ξ` is an **even** entire function (`Ξ(-z) = Ξ(z)` from `completedRiemannZeta₀_one_sub`),
   free of all trivial zeros and poles.
2. Every nontrivial zero `s` of `riemannZeta` satisfies `0 < s.re < 1` and yields a root
   `z = -i (s - 1 / 2)` of `Ξ(z) = 0` with `z.im = 1 / 2 - s.re ∈ (-1 / 2, 1 / 2)`.
3. By evenness `z ↦ -z`, `RiemannHypothesis` reduces to nonvanishing of `Ξ(z)` on the open
   horizontal strip `0 < z.im < 1 / 2`.

* `H1`: Evenness of `(1 / 4 + z ^ 2) * completedRiemannZeta₀ (1 / 2 + I * z)` and transfer of
  every nontrivial zero `s` of `riemannZeta` to `0 < s.re < 1` and `Ξ(-I * (s - 1 / 2)) = 0`.
* `H2`: Nonvanishing of the entire even Xi function on the open strip `0 < z.im < 1 / 2`:
  `((1 / 4 : ℂ) + z ^ 2) * completedRiemannZeta₀ (1 / 2 + Complex.I * z) ≠ 1`.
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1

/-- Bridge: evenness of the rotated entire Xi function `(1/4 + z^2) * completedRiemannZeta₀(1/2 + I*z)`
and confinement/transfer of every nontrivial zero of `riemannZeta` to `0 < s.re < 1` with
`Ξ(-I * (s - 1 / 2)) = 0`. -/
def H1 : Prop :=
  (∀ z : ℂ,
    ((1 / 4 : ℂ) + (-z) ^ 2) * completedRiemannZeta₀ (1 / 2 + Complex.I * (-z)) =
      ((1 / 4 : ℂ) + z ^ 2) * completedRiemannZeta₀ (1 / 2 + Complex.I * z)) ∧
  (∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    0 < s.re ∧ s.re < 1 ∧
      ((1 / 4 : ℂ) + (-Complex.I * (s - 1 / 2)) ^ 2) *
        completedRiemannZeta₀ (1 / 2 + Complex.I * (-Complex.I * (s - 1 / 2))) = 1)

/-- Hardy–Pólya Xi-function Riemann Hypothesis: the entire even function
`Ξ(z) = (1/4 + z^2) * completedRiemannZeta₀ (1/2 + I*z) - 1` has no zeros in the open horizontal
strip `0 < z.im < 1 / 2`. -/
def H2 : Prop :=
  ∀ z : ℂ, 0 < z.im → z.im < 1 / 2 →
    ((1 / 4 : ℂ) + z ^ 2) * completedRiemannZeta₀ (1 / 2 + Complex.I * z) ≠ 1

theorem main : H1 → H2 → OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1.H1 := by
  intro h1 h2 s hs0 htriv hs1
  obtain ⟨heven, htrans⟩ := h1
  obtain ⟨hs_pos, hs_lt, hxi⟩ := htrans s hs0 htriv hs1
  let z : ℂ := -Complex.I * (s - 1 / 2)
  have hzim : z.im = 1 / 2 - s.re := by
    dsimp only [z]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im]
    ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < z.im := by linarith
    have hlt' : z.im < 1 / 2 := by linarith
    exact h2 z hpos hlt' hxi
  · have hpos : 0 < (-z).im := by
      rw [Complex.neg_im]
      linarith
    have hlt' : (-z).im < 1 / 2 := by
      rw [Complex.neg_im]
      linarith
    have hxi_neg : ((1 / 4 : ℂ) + (-z) ^ 2) * completedRiemannZeta₀ (1 / 2 + Complex.I * (-z)) = 1 := by
      rw [heven z]
      exact hxi
    exact h2 (-z) hpos hlt' hxi_neg

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1
