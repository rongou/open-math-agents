import OMAStatements.S_mo_393301
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
Proof of `OMA.S_mo_393301.main` (MathOverflow 393301):
Every `w ∈ C_c^∞(D)` satisfying `(1 - r²)² Δw + w = 0` on the open unit disc `D ⊂ ℝ²` vanishes
identically.

Method (Picone / divergence identity):
Define `V₁(x, y) = w ∂_x w + x w² / (1 - r²)` and `V₂(x, y) = w ∂_y w + y w² / (1 - r²)`.
Since `tsupport w ⊆ D`, `V₁` and `V₂` are smooth and compactly supported on `ℝ²`, and the PDE
gives the pointwise identity on `ℝ²`:
  `∂_x V₁ + ∂_y V₂ = (∂_x w + x w / (1 - r²))² + (∂_y w + y w / (1 - r²))² + w² / (1 - r²) ≥ 0`.
Integrating over `ℝ²` via Fubini and `integral_eq_zero_of_hasDerivAt_of_integrable` yields
`∫_{ℝ²} G = 0`. Since `G` is continuous and nonnegative, `G ≡ 0`, whence `w ≡ 0`.
-/

namespace OMA.P_mo_393301

open OMA.S_mo_393301 MeasureTheory
open scoped ContDiff

private def rSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasDerivAt (fun x : ℝ => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
    hf.hasFDerivAt.comp_hasDerivAt p.1 h1
  exact h2.deriv

private lemma partialY_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialY f p = fderiv ℝ f p (0, 1) := by
  have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h2 : HasDerivAt (fun y : ℝ => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 :=
    hf.hasFDerivAt.comp_hasDerivAt p.2 h1
  exact h2.deriv

private lemma hasDerivAt_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ => f (x, p.2)) (partialX f p) p.1 := by
  have hd : DifferentiableAt ℝ f p := (hf.differentiable (by simp)).differentiableAt
  rw [partialX_eq_fderiv hd]
  exact hd.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ => f (p.1, y)) (partialY f p) p.2 := by
  have hd : DifferentiableAt ℝ f p := (hf.differentiable (by simp)).differentiableAt
  rw [partialY_eq_fderiv hd]
  exact hd.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma contDiff_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX f) := by
  have heq : partialX f = fun p => (fderiv ℝ f p) (1, 0) := by
    funext p
    exact partialX_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)
  rw [heq]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd

private lemma contDiff_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialY f) := by
  have heq : partialY f = fun p => (fderiv ℝ f p) (0, 1) := by
    funext p
    exact partialY_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)
  rw [heq]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd

private lemma eq_zero_of_notMem_tsupport {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport f) : f p = 0 :=
  image_eq_zero_of_notMem_tsupport hp

private lemma partialX_eq_zero_of_notMem_tsupport {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport f) : partialX f p = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hnhds : (fun x : ℝ => f (x, p.2)) =ᶠ[nhds p.1] 0 := by
    have hpre : IsOpen {x : ℝ | (x, p.2) ∈ (tsupport f)ᶜ} :=
      hopen.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hpre.mem_nhds hp] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  simpa [partialX] using hnhds.deriv_eq

private lemma partialY_eq_zero_of_notMem_tsupport {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport f) : partialY f p = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hnhds : (fun y : ℝ => f (p.1, y)) =ᶠ[nhds p.2] 0 := by
    have hpre : IsOpen {y : ℝ | (p.1, y) ∈ (tsupport f)ᶜ} :=
      hopen.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hpre.mem_nhds hp] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  simpa [partialY] using hnhds.deriv_eq

private lemma hasCompactSupport_of_support_subset {f : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hsub : ∀ p, p ∉ K → f p = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro p hp
  by_contra h
  exact hp (hsub p h)

end OMA.P_mo_393301

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_393301.main := by
  open OMA.S_mo_393301 OMA.P_mo_393301 MeasureTheory in
  intro w hw hsupp htsupp hpde
  have hwx : ContDiff ℝ ∞ (partialX w) := contDiff_partialX hw
  have hwy : ContDiff ℝ ∞ (partialY w) := contDiff_partialY hw
  have hwxx : ContDiff ℝ ∞ (partialX (partialX w)) := contDiff_partialX hwx
  have hwyy : ContDiff ℝ ∞ (partialY (partialY w)) := contDiff_partialY hwy
  let V₁ : ℝ × ℝ → ℝ := fun p => w p * partialX w p + p.1 * (w p) ^ 2 / (1 - rSq p)
  let V₂ : ℝ × ℝ → ℝ := fun p => w p * partialY w p + p.2 * (w p) ^ 2 / (1 - rSq p)
  let dV₁ : ℝ × ℝ → ℝ := fun p =>
    (partialX w p) ^ 2 + w p * partialX (partialX w) p +
      (((w p) ^ 2 + 2 * p.1 * w p * partialX w p) * (1 - rSq p) +
        2 * p.1 ^ 2 * (w p) ^ 2) / (1 - rSq p) ^ 2
  let dV₂ : ℝ × ℝ → ℝ := fun p =>
    (partialY w p) ^ 2 + w p * partialY (partialY w) p +
      (((w p) ^ 2 + 2 * p.2 * w p * partialY w p) * (1 - rSq p) +
        2 * p.2 ^ 2 * (w p) ^ 2) / (1 - rSq p) ^ 2
  let G : ℝ × ℝ → ℝ := fun p =>
    (partialX w p + p.1 * w p / (1 - rSq p)) ^ 2 +
    (partialY w p + p.2 * w p / (1 - rSq p)) ^ 2 +
    (w p) ^ 2 / (1 - rSq p)
  have hv1 : ∀ p, p ∉ tsupport w → V₁ p = 0 := by
    intro p hp
    simp [V₁, eq_zero_of_notMem_tsupport hp, partialX_eq_zero_of_notMem_tsupport hp]
  have hv2 : ∀ p, p ∉ tsupport w → V₂ p = 0 := by
    intro p hp
    simp [V₂, eq_zero_of_notMem_tsupport hp, partialY_eq_zero_of_notMem_tsupport hp]
  have hz1 : ∀ p, p ∉ tsupport w → dV₁ p = 0 := by
    intro p hp
    have hw0 : w p = 0 := eq_zero_of_notMem_tsupport hp
    have hwx0 : partialX w p = 0 := partialX_eq_zero_of_notMem_tsupport hp
    simp [dV₁, hw0, hwx0]
  have hz2 : ∀ p, p ∉ tsupport w → dV₂ p = 0 := by
    intro p hp
    have hw0 : w p = 0 := eq_zero_of_notMem_tsupport hp
    have hwy0 : partialY w p = 0 := partialY_eq_zero_of_notMem_tsupport hp
    simp [dV₂, hw0, hwy0]
  have hgz : ∀ p, p ∉ tsupport w → G p = 0 := by
    intro p hp
    simp [G, eq_zero_of_notMem_tsupport hp, partialX_eq_zero_of_notMem_tsupport hp,
      partialY_eq_zero_of_notMem_tsupport hp]
  have hmem : ∀ p, p ∈ tsupport w → 0 < 1 - rSq p ∧ 1 - rSq p ≠ 0 := fun p hp => by
    have hd := htsupp hp; dsimp [rSq, unitDisc] at hd ⊢
    exact ⟨by linarith, by linarith⟩
  have hcont_rSq : Continuous rSq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hcont_on_compl : ∀ (f : ℝ × ℝ → ℝ), (∀ p, p ∉ tsupport w → f p = 0) →
      ∀ p, p ∉ tsupport w → ContinuousAt f p := by
    intro f hf0 p hp
    have hopen : IsOpen (tsupport w)ᶜ := (isClosed_tsupport w).isOpen_compl
    have hev : f =ᶠ[nhds p] 0 := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hf0 q hq
    exact continuousAt_const.congr hev.symm
  have hc1 : Continuous V₁ := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ tsupport w
    · have hne := (hmem p hp).2
      exact (((hw.continuous.continuousAt.mul hwx.continuous.continuousAt)).add
        ((continuous_fst.continuousAt.mul (hw.continuous.continuousAt.pow 2)).div
          (continuousAt_const.sub hcont_rSq.continuousAt) hne))
    · exact hcont_on_compl V₁ hv1 p hp
  have hc2 : Continuous V₂ := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ tsupport w
    · have hne := (hmem p hp).2
      exact (((hw.continuous.continuousAt.mul hwy.continuous.continuousAt)).add
        ((continuous_snd.continuousAt.mul (hw.continuous.continuousAt.pow 2)).div
          (continuousAt_const.sub hcont_rSq.continuousAt) hne))
    · exact hcont_on_compl V₂ hv2 p hp
  have hdc1 : Continuous dV₁ := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ tsupport w
    · have hne := pow_ne_zero 2 ((hmem p hp).2)
      refine ((hwx.continuous.continuousAt.pow 2).add
        (hw.continuous.continuousAt.mul hwxx.continuous.continuousAt)).add ?_
      refine ContinuousAt.div ?_ ((continuousAt_const.sub hcont_rSq.continuousAt).pow 2) hne
      exact ((((hw.continuous.continuousAt.pow 2).add
        (((continuousAt_const.mul continuous_fst.continuousAt).mul hw.continuous.continuousAt).mul
          hwx.continuous.continuousAt)).mul
        (continuousAt_const.sub hcont_rSq.continuousAt)).add
        ((continuousAt_const.mul (continuous_fst.continuousAt.pow 2)).mul
          (hw.continuous.continuousAt.pow 2)))
    · exact hcont_on_compl dV₁ hz1 p hp
  have hdc2 : Continuous dV₂ := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ tsupport w
    · have hne := pow_ne_zero 2 ((hmem p hp).2)
      refine ((hwy.continuous.continuousAt.pow 2).add
        (hw.continuous.continuousAt.mul hwyy.continuous.continuousAt)).add ?_
      refine ContinuousAt.div ?_ ((continuousAt_const.sub hcont_rSq.continuousAt).pow 2) hne
      exact ((((hw.continuous.continuousAt.pow 2).add
        (((continuousAt_const.mul continuous_snd.continuousAt).mul hw.continuous.continuousAt).mul
          hwy.continuous.continuousAt)).mul
        (continuousAt_const.sub hcont_rSq.continuousAt)).add
        ((continuousAt_const.mul (continuous_snd.continuousAt.pow 2)).mul
          (hw.continuous.continuousAt.pow 2)))
    · exact hcont_on_compl dV₂ hz2 p hp
  have hgc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ tsupport w
    · have hne := (hmem p hp).2
      refine (((hwx.continuous.continuousAt.add
        ((continuous_fst.continuousAt.mul hw.continuous.continuousAt).div
          (continuousAt_const.sub hcont_rSq.continuousAt) hne)).pow 2).add
        ((hwy.continuous.continuousAt.add
          ((continuous_snd.continuousAt.mul hw.continuous.continuousAt).div
            (continuousAt_const.sub hcont_rSq.continuousAt) hne)).pow 2)).add
        ((hw.continuous.continuousAt.pow 2).div
          (continuousAt_const.sub hcont_rSq.continuousAt) hne)
    · exact hcont_on_compl G hgz p hp
  have hdv1 : ∀ y x : ℝ, HasDerivAt (fun x' => V₁ (x', y)) (dV₁ (x, y)) x := by
    intro y x
    by_cases hp : (x, y) ∈ tsupport w
    · have hdisc : (x, y) ∈ unitDisc := htsupp hp
      have hne : 1 - rSq (x, y) ≠ 0 := by dsimp [rSq, unitDisc] at hdisc ⊢; linarith
      have hdw : HasDerivAt (fun x' => w (x', y)) (partialX w (x, y)) x :=
        hasDerivAt_partialX hw (x, y)
      have hdwx : HasDerivAt (fun x' => partialX w (x', y)) (partialX (partialX w) (x, y)) x :=
        hasDerivAt_partialX hwx (x, y)
      have hterm1 : HasDerivAt (fun x' => w (x', y) * partialX w (x', y))
          (partialX w (x, y) * partialX w (x, y) + w (x, y) * partialX (partialX w) (x, y)) x :=
        hdw.mul hdwx
      have hnum : HasDerivAt (fun x' => x' * (w (x', y)) ^ 2)
          (1 * (w (x, y)) ^ 2 + x * (2 * (w (x, y)) ^ 1 * partialX w (x, y))) x :=
        (hasDerivAt_id x).mul (hdw.pow 2)
      have hden : HasDerivAt (fun x' => 1 - (x' ^ 2 + y ^ 2)) (0 - (2 * x ^ 1 + 0)) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_pow 2 x)).add (hasDerivAt_const x (y ^ 2)))
      have hterm2 := hnum.div hden hne
      have hsum := hterm1.add hterm2
      have hval : partialX w (x, y) * partialX w (x, y) + w (x, y) * partialX (partialX w) (x, y) +
          ((1 * w (x, y) ^ 2 + x * (2 * w (x, y) ^ 1 * partialX w (x, y))) * (1 - (x ^ 2 + y ^ 2)) -
            x * w (x, y) ^ 2 * (0 - (2 * x ^ 1 + 0))) / (1 - (x ^ 2 + y ^ 2)) ^ 2 =
          dV₁ (x, y) := by
        dsimp [dV₁, rSq]
        ring
      rw [← hval]
      exact hsum
    · have hopen : IsOpen (tsupport w)ᶜ := (isClosed_tsupport w).isOpen_compl
      have hpre : IsOpen {x' : ℝ | (x', y) ∈ (tsupport w)ᶜ} :=
        hopen.preimage (continuous_id.prodMk continuous_const)
      have hev : (fun x' => V₁ (x', y)) =ᶠ[nhds x] 0 := by
        filter_upwards [hpre.mem_nhds hp] with x' hx'
        exact hv1 (x', y) hx'
      rw [hz1 (x, y) hp]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  have hdv2 : ∀ x y : ℝ, HasDerivAt (fun y' => V₂ (x, y')) (dV₂ (x, y)) y := by
    intro x y
    by_cases hp : (x, y) ∈ tsupport w
    · have hdisc : (x, y) ∈ unitDisc := htsupp hp
      have hne : 1 - rSq (x, y) ≠ 0 := by dsimp [rSq, unitDisc] at hdisc ⊢; linarith
      have hdw : HasDerivAt (fun y' => w (x, y')) (partialY w (x, y)) y :=
        hasDerivAt_partialY hw (x, y)
      have hdwy : HasDerivAt (fun y' => partialY w (x, y')) (partialY (partialY w) (x, y)) y :=
        hasDerivAt_partialY hwy (x, y)
      have hterm1 : HasDerivAt (fun y' => w (x, y') * partialY w (x, y'))
          (partialY w (x, y) * partialY w (x, y) + w (x, y) * partialY (partialY w) (x, y)) y :=
        hdw.mul hdwy
      have hnum : HasDerivAt (fun y' => y' * (w (x, y')) ^ 2)
          (1 * (w (x, y)) ^ 2 + y * (2 * (w (x, y)) ^ 1 * partialY w (x, y))) y :=
        (hasDerivAt_id y).mul (hdw.pow 2)
      have hden : HasDerivAt (fun y' => 1 - (x ^ 2 + y' ^ 2)) (0 - (0 + 2 * y ^ 1)) y :=
        (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_const y (x ^ 2)).add (hasDerivAt_pow 2 y))
      have hterm2 := hnum.div hden hne
      have hsum := hterm1.add hterm2
      have hval : partialY w (x, y) * partialY w (x, y) + w (x, y) * partialY (partialY w) (x, y) +
          ((1 * w (x, y) ^ 2 + y * (2 * w (x, y) ^ 1 * partialY w (x, y))) * (1 - (x ^ 2 + y ^ 2)) -
            y * w (x, y) ^ 2 * (0 - (0 + 2 * y ^ 1))) / (1 - (x ^ 2 + y ^ 2)) ^ 2 =
          dV₂ (x, y) := by
        dsimp [dV₂, rSq]
        ring
      rw [← hval]
      exact hsum
    · have hopen : IsOpen (tsupport w)ᶜ := (isClosed_tsupport w).isOpen_compl
      have hpre : IsOpen {y' : ℝ | (x, y') ∈ (tsupport w)ᶜ} :=
        hopen.preimage (continuous_const.prodMk continuous_id)
      have hev : (fun y' => V₂ (x, y')) =ᶠ[nhds y] 0 := by
        filter_upwards [hpre.mem_nhds hp] with y' hy'
        exact hv2 (x, y') hy'
      rw [hz2 (x, y) hp]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  have hdiv_eq : ∀ p : ℝ × ℝ, dV₁ p + dV₂ p = G p := by
    intro p
    by_cases hp : p ∈ tsupport w
    · have hne := (hmem p hp).2
      have hpde_p := hpde p (htsupp hp)
      dsimp [laplacian] at hpde_p
      dsimp [dV₁, dV₂, G, rSq] at hne ⊢
      have hlap : partialX (partialX w) p + partialY (partialY w) p =
          -w p / (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
        field_simp [hne]
        linarith
      have hlhs :
          (partialX w p ^ 2 + w p * partialX (partialX w) p +
            ((w p ^ 2 + 2 * p.1 * w p * partialX w p) * (1 - (p.1 ^ 2 + p.2 ^ 2)) +
              2 * p.1 ^ 2 * w p ^ 2) / (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2) +
          (partialY w p ^ 2 + w p * partialY (partialY w) p +
            ((w p ^ 2 + 2 * p.2 * w p * partialY w p) * (1 - (p.1 ^ 2 + p.2 ^ 2)) +
              2 * p.2 ^ 2 * w p ^ 2) / (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2) =
          partialX w p ^ 2 + partialY w p ^ 2 +
            w p * (partialX (partialX w) p + partialY (partialY w) p) +
            ((w p ^ 2 + 2 * p.1 * w p * partialX w p) * (1 - (p.1 ^ 2 + p.2 ^ 2)) +
              2 * p.1 ^ 2 * w p ^ 2) / (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 +
            ((w p ^ 2 + 2 * p.2 * w p * partialY w p) * (1 - (p.1 ^ 2 + p.2 ^ 2)) +
              2 * p.2 ^ 2 * w p ^ 2) / (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by ring
      rw [hlhs, hlap]
      field_simp [hne]
      ring
    · rw [hz1 p hp, hz2 p hp, hgz p hp, add_zero]
  have hgn : ∀ p : ℝ × ℝ, 0 ≤ G p := by
    intro p
    by_cases hp : p ∈ tsupport w
    · have hdisc : p ∈ unitDisc := htsupp hp
      have hpos : 0 < 1 - rSq p := by dsimp [rSq, unitDisc] at hdisc ⊢; linarith
      dsimp [G]
      positivity
    · rw [hgz p hp]
  have hK : IsCompact (tsupport w) := hsupp
  have hin1 : Integrable dV₁ volume :=
    hdc1.integrable_of_hasCompactSupport (hasCompactSupport_of_support_subset hK hz1)
  have hin2 : Integrable dV₂ volume :=
    hdc2.integrable_of_hasCompactSupport (hasCompactSupport_of_support_subset hK hz2)
  have hgi : Integrable G volume :=
    hgc.integrable_of_hasCompactSupport (hasCompactSupport_of_support_subset hK hgz)
  have hsl_x : ∀ (f : ℝ × ℝ → ℝ), (∀ p, p ∉ tsupport w → f p = 0) →
      ∀ y : ℝ, HasCompactSupport (fun x => f (x, y)) := by
    intro f hf0 y
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro x hx
    have hmem : (x, y) ∈ tsupport w := by
      by_contra hnot
      exact hx (hf0 (x, y) hnot)
    have hdisc : (x, y) ∈ unitDisc := htsupp hmem
    dsimp [unitDisc] at hdisc
    constructor <;> nlinarith
  have hsl_y : ∀ (f : ℝ × ℝ → ℝ), (∀ p, p ∉ tsupport w → f p = 0) →
      ∀ x : ℝ, HasCompactSupport (fun y => f (x, y)) := by
    intro f hf0 x
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro y hy
    have hmem : (x, y) ∈ tsupport w := by
      by_contra hnot
      exact hy (hf0 (x, y) hnot)
    have hdisc : (x, y) ∈ unitDisc := htsupp hmem
    dsimp [unitDisc] at hdisc
    constructor <;> nlinarith
  have hi1 : ∫ p : ℝ × ℝ, dV₁ p = 0 := by
    change ∫ p : ℝ × ℝ, dV₁ p ∂(volume.prod volume) = 0
    rw [MeasureTheory.integral_prod_symm dV₁ hin1]
    have hinner : ∀ y : ℝ, ∫ x : ℝ, dV₁ (x, y) = 0 := by
      intro y
      have h1 : Integrable (fun x => dV₁ (x, y)) volume :=
        (hdc1.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (hsl_x dV₁ hz1 y)
      have h2 : Integrable (fun x => V₁ (x, y)) volume :=
        (hc1.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (hsl_x V₁ hv1 y)
      exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable (hdv1 y) h1 h2
    simp [hinner]
  have hi2 : ∫ p : ℝ × ℝ, dV₂ p = 0 := by
    change ∫ p : ℝ × ℝ, dV₂ p ∂(volume.prod volume) = 0
    rw [MeasureTheory.integral_prod dV₂ hin2]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, dV₂ (x, y) = 0 := by
      intro x
      have h1 : Integrable (fun y => dV₂ (x, y)) volume :=
        (hdc2.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (hsl_y dV₂ hz2 x)
      have h2 : Integrable (fun y => V₂ (x, y)) volume :=
        (hc2.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (hsl_y V₂ hv2 x)
      exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable (hdv2 x) h1 h2
    simp [hinner]
  have hint_G : ∫ p : ℝ × ℝ, G p = 0 := by
    have hfun : G = fun p => dV₁ p + dV₂ p := by
      funext p
      exact (hdiv_eq p).symm
    rw [hfun, MeasureTheory.integral_add hin1 hin2, hi1, hi2, add_zero]
  have hga : G =ᵐ[volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hgn hgi).1 hint_G
  have hge : G = 0 :=
    MeasureTheory.Measure.eq_of_ae_eq hga hgc continuous_const
  intro p
  by_cases hp : p ∈ tsupport w
  · have hpos := (hmem p hp).1
    have hGp : G p = 0 := congrFun hge p
    dsimp [G] at hGp
    have hsq1 : 0 ≤ (partialX w p + p.1 * w p / (1 - rSq p)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (partialY w p + p.2 * w p / (1 - rSq p)) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (w p) ^ 2 / (1 - rSq p) := by positivity
    have h3 : (w p) ^ 2 / (1 - rSq p) = 0 := by linarith
    have hw2 : (w p) ^ 2 = 0 := (div_eq_zero_iff.1 h3).resolve_right (ne_of_gt hpos)
    exact sq_eq_zero_iff.1 hw2
  · exact eq_zero_of_notMem_tsupport hp
