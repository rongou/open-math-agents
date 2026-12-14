import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# The logarithmic-derivative band for rank `1`: analysis separated from arithmetic

The step asks, for curves of rank `1`, that `(x - 1) * L'(x) / L(x)` comes within `1 / 2` of the rank
for real `x` arbitrarily close to `1` from the right, with `L x ≠ 0`. Three statements of a
different nature are mixed in it.

* `H1`: the continuation `L` is not locally zero at `1`, so its order there is an integer. This
  uses only that the L-series converges absolutely for `Re s > 3 / 2` and has first coefficient `1`.
* `H2`: for any function meromorphic at `1` of integer order `m`, the quantity
  `(x - 1) * L'(x) / L(x)` is within `1 / 2` of `m` for all real `x > 1` close to `1`, and
  `L x ≠ 0` there. This is complex analysis and does not involve the curve.
* `H3`: for curves of rank `1`, the order of `L` at `1` is `1`. This is the arithmetic content
  (the Birch and Swinnerton-Dyer equality in this rank range).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1

open Filter Topology

/-- A meromorphic continuation of the L-series is not locally zero at `1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

/-- Near a point of integer order `m`, `(x - 1) * L'(x) / L(x)` is within `1 / 2` of `m`. -/
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (m : ℤ), MeromorphicAt L 1 → meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - (m : ℝ)| ≤ 1 / 2

/-- For curves of rank `1`, the order of vanishing at `1` is `1`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m = 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL hr
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (h1 K E L hL)
  have h0 := h3 K E L hL hr m hm.symm
  subst h0
  simpa using (h2 L 1 (hL.1 1) hm.symm).frequently

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1
