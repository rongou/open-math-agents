import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3
import Mathlib

/-!
# One-Sided Weak BSD for Non-Base-Change Curves via Analytic Continuation and Central Derivatives

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H3` (one-sided weak BSD
`(Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1` for elliptic curves `E/F`
not arising by base change from a quadratic subfield `K ⊆ F`) to two canonical hypotheses:

- `H1` (Global analytic continuation for non-base-change curves): every such `E/F` admits
  an entire analytic continuation `G` of `E.LSeries`.
- `H2` (Vanishing of central derivatives below the Mordell-Weil rank): for every such `E/F`
  and entire analytic continuation `G`, `iteratedDeriv j G 1 = 0` for all
  `j < Module.finrank ℤ E.Point`.

In `main`, we identify `meromorphicOrderAt L 1 = meromorphicOrderAt G 1` via
`HasseWeil.HasMeromorphicContinuation.unique`, convert to `analyticOrderAt G 1`, and use
`AnalyticAt.analyticOrderAt_eq_natCast` with an inductive computation of
`iteratedDeriv m (fun z ↦ (z - z₀)^m * g z) z₀ = m! * g z₀` to show `iteratedDeriv m G 1 ≠ 0`,
forcing `Module.finrank ℤ E.Point ≤ m`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R1

open WeierstrassCurve
open scoped Topology

private lemma iteratedDeriv_pow_sub_mul (m : ℕ) (z₀ : ℂ) :
    ∀ (g : ℂ → ℂ), AnalyticAt ℂ g z₀ →
      iteratedDeriv m (fun z ↦ (z - z₀) ^ m * g z) z₀ = (m.factorial : ℂ) * g z₀ := by
  induction m with
  | zero =>
    intro g _
    simp
  | succ m ih =>
    intro g hg
    let g₁ : ℂ → ℂ := fun z ↦ ((m + 1 : ℕ) : ℂ) * g z + (z - z₀) * deriv g z
    have hg₁_an : AnalyticAt ℂ g₁ z₀ :=
      (analyticAt_const.mul hg).add ((analyticAt_id.sub analyticAt_const).mul hg.deriv)
    have hderiv_ev : deriv (fun z ↦ (z - z₀) ^ (m + 1) * g z) =ᶠ[𝓝 z₀]
        fun z ↦ (z - z₀) ^ m * g₁ z := by
      refine hg.eventually_analyticAt.mono fun z hz ↦ ?_
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z - z₀) ^ m) z := by
        simpa using (hasDerivAt_id z |>.sub_const z₀).fun_pow (m + 1)
      have h2 : HasDerivAt g (deriv g z) z := hz.differentiableAt.hasDerivAt
      rw [(h1.fun_mul h2).deriv]
      dsimp only [g₁]
      ring
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq m hderiv_ev, ih g₁ hg₁_an]
    dsimp only [g₁]
    simp only [sub_self, zero_mul, add_zero, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Global analytic continuation of `E.LSeries` for elliptic curves `E/F` not arising by
base change from a quadratic subfield `K ⊆ F`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
      let A : Affine K := ⟨0, 0, 0, a, b⟩
      let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∃ G : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E G

/-- Vanishing of the central derivatives `iteratedDeriv j G 1 = 0` for all
`j < Module.finrank ℤ E.Point` on non-quadratic-base-change elliptic curves `E/F`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic],
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F) (v : VariableChange F),
      Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
      let A : Affine K := ⟨0, 0, 0, a, b⟩
      let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
      A.IsElliptic → D.IsElliptic → E ≠ v • (A⁄F)) →
    ∀ G : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E G →
      ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j G 1 = 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H3 := by
  intro h1 h2 F _ _ _ E _ hnobc L hL
  obtain ⟨G, hG⟩ := h1 F E hnobc
  have huniq : L =ᶠ[𝓝[≠] 1] G :=
    HasseWeil.HasMeromorphicContinuation.unique hL hG.hasMeromorphicContinuation 1
  rw [meromorphicOrderAt_congr huniq, (hG.1 1).meromorphicOrderAt_eq]
  cases hord : analyticOrderAt G 1 with
  | top =>
    simp
  | coe m =>
    have hm_le : Module.finrank ℤ E.Point ≤ m := by
      by_contra hlt
      push Not at hlt
      have hzero : iteratedDeriv m G 1 = 0 := h2 F E hnobc G hG m hlt
      obtain ⟨g, hg_an, hg_ne, hGg⟩ := (hG.1 1).analyticOrderAt_eq_natCast.mp hord
      have hGg' : G =ᶠ[𝓝 1] fun z ↦ (z - 1) ^ m * g z := by
        refine hGg.mono fun z hz ↦ ?_
        simpa [smul_eq_mul] using hz
      have hderiv_eq : iteratedDeriv m G 1 = (m.factorial : ℂ) * g 1 := by
        rw [Filter.EventuallyEq.iteratedDeriv_eq m hGg']
        exact iteratedDeriv_pow_sub_mul m 1 g hg_an
      have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hderiv_eq] at hzero
      exact mul_ne_zero hfac_ne hg_ne hzero
    simp only [ENat.map_natCast]
    exact_mod_cast hm_le

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H3_R1
