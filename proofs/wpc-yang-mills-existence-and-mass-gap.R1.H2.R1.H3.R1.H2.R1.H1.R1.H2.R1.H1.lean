import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Function
open scoped BigOperators Topology

-- Credit: @JingyuanZhao

/-!
# Proof of the multi-variable identity theorem (engine leaf H1)

Proves `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1`:
a complex-differentiable `f : OPEComplexTimes 2 → ℂ` on `orderedTube 2` that
vanishes on a nonempty open subset vanishes on all of `orderedTube 2`.

The proof reduces the multi-variable statement to the one-dimensional identity
theorem (Mathlib `AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure`) by
restricting to a single complex line `L(t) = z₀ + t·(z* − z₀)` through the
vanishing point `z₀` and the target `z*`.  The line's domain
`D = L⁻¹'(orderedTube 2)` is an open convex half-space (the real-valued gap
functional `t ↦ (L t)₁.im − (L t)₀.im` is real-affine in `t`), hence
preconnected, and contains `0` and `1`.  Applying the 1-D identity theorem to
`g(t) = f(L(t))` on `D` gives `f(z*) = g(1) = 0`.  No `sorry`.
-/

namespace OMAProofs.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- Explicit form of `Hierarchy.orderedTube 2` as a subset of `Fin 2 → ℂ`. -/
def tube2 : Set (Fin 2 → ℂ) := {z | (z 0).im < (z 1).im}

private theorem L_cont : Continuous (fun z : Fin 2 → ℂ => (z 1).im - (z 0).im) := by continuity

/-- `tube2` is exactly `Hierarchy.orderedTube 2`. -/
theorem tube2_eq : tube2 = Hierarchy.orderedTube 2 := by
  ext z
  have hA : z ∈ Hierarchy.orderedTube 2 ↔ StrictMono (fun i : Fin 2 => (z i).im) := by
    simp only [Set.mem_ofPred_eq, Hierarchy.orderedTube]
  rw [hA, tube2]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i j hlt
    fin_cases i <;> fin_cases j
    · exfalso
      exact (by decide : ¬((0 : Fin 2) < 0)) hlt
    · exact h
    · exfalso
      exact (by decide : ¬((1 : Fin 2) < 0)) hlt
    · exfalso
      exact (by decide : ¬((1 : Fin 2) < 1)) hlt
  · intro h
    exact h (by decide : (0 : Fin 2) < 1)

/-- `tube2` is open. -/
theorem tube2_isOpen : IsOpen tube2 := by
  have h : tube2 = (fun z : Fin 2 → ℂ => (z 1).im - (z 0).im) ⁻¹' Ioi (0 : ℝ) := by
    ext z
    simp only [tube2, Set.preimage, Set.mem_Ioi, sub_pos]
  rw [h]
  exact IsOpen.preimage L_cont isOpen_Ioi

/-- `tube2` is convex. -/
theorem tube2_convex : Convex ℝ tube2 := by
  intro x hx y hy a b ha hb hab
  have hxL : 0 < (x 1).im - (x 0).im := sub_pos.mpr hx
  have hyL : 0 < (y 1).im - (y 0).im := sub_pos.mpr hy
  have hexp1 : ((a • x + b • y) 1).im = a * (x 1).im + b * (y 1).im := by
    calc
      ((a • x + b • y) 1).im = ((a • x) 1 + (b • y) 1).im := by rw [Pi.add_apply]
      _ = ((a • x) 1).im + ((b • y) 1).im := by rw [Complex.add_im]
      _ = (a • (x 1)).im + (b • (y 1)).im := by rw [Pi.smul_apply, Pi.smul_apply]
      _ = a * (x 1).im + b * (y 1).im := by rw [Complex.smul_im, Complex.smul_im]; ring_nf
  have hexp0 : ((a • x + b • y) 0).im = a * (x 0).im + b * (y 0).im := by
    calc
      ((a • x + b • y) 0).im = ((a • x) 0 + (b • y) 0).im := by rw [Pi.add_apply]
      _ = ((a • x) 0).im + ((b • y) 0).im := by rw [Complex.add_im]
      _ = (a • (x 0)).im + (b • (y 0)).im := by rw [Pi.smul_apply, Pi.smul_apply]
      _ = a * (x 0).im + b * (y 0).im := by rw [Complex.smul_im, Complex.smul_im]; ring_nf
  have hgap : 0 < ((a • x + b • y) 1).im - ((a • x + b • y) 0).im := by
    rw [hexp1, hexp0]
    have hfact : a * (x 1).im + b * (y 1).im - (a * (x 0).im + b * (y 0).im)
                = a * ((x 1).im - (x 0).im) + b * ((y 1).im - (y 0).im) := by ring
    rw [hfact]
    by_cases hapos : 0 < a
    · have h1 : 0 < a * ((x 1).im - (x 0).im) := mul_pos hapos hxL
      have h2 : 0 ≤ b * ((y 1).im - (y 0).im) := mul_nonneg hb (le_of_lt hyL)
      linarith
    · have ha0 : a = 0 := le_antisymm (not_lt.mp hapos) ha
      have hb1 : b = 1 := by
        have := hab.symm
        rw [ha0, zero_add] at this
        exact this.symm
      rw [ha0, zero_mul, zero_add, hb1, one_mul]
      exact hyL
  exact sub_pos.mp hgap

/-- **Multi-variable identity theorem on `tube2`.**  A complex differentiable
    function on the tube that vanishes on a nonempty open subset vanishes on
    the whole tube. -/
theorem multiVarIdentityTheorem (f : (Fin 2 → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f tube2)
    (hvanish : ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ tube2 ∧ ∀ z ∈ U, f z = 0) :
    ∀ z ∈ tube2, f z = 0 := by
  obtain ⟨U, hUopen, hUnon, hUsub, hUzero⟩ := hvanish
  obtain ⟨z₀, hz₀U⟩ := hUnon
  intro zstar hzstar
  let v : Fin 2 → ℂ := zstar - z₀
  let L : ℂ → (Fin 2 → ℂ) := fun t => z₀ + t • v
  have hL0 : L 0 = z₀ := by simp [L, v]
  have hL1 : L 1 = zstar := by simp [L, v]
  have hLcont : Continuous L := by continuity
  -- L is complex-differentiable: coordinate i is  z₀ i + t * (zstar i - z₀ i).
  have hLdiff : Differentiable ℂ L := by
    apply differentiable_pi.mpr
    intro i
    have : (fun t : ℂ => L t i) = fun t => z₀ i + t * (zstar i - z₀ i) := by
      ext t
      dsimp [L, v]
    rw [this]
    apply Differentiable.add
    · exact differentiable_const _
    · apply Differentiable.mul
      · exact differentiable_id
      · exact differentiable_const _
  let D : Set ℂ := L ⁻¹' tube2
  have hDopen : IsOpen D := IsOpen.preimage hLcont tube2_isOpen
  -- Real-valued gap functional on the line.
  let gap : ℂ → ℝ := fun t => (L t 1).im - (L t 0).im
  -- Coefficients:  gap t = C + t.re * A + t.im * B.
  let C : ℝ := (z₀ 1).im - (z₀ 0).im
  let A : ℝ := (v 1).im - (v 0).im
  let B : ℝ := (v 1).re - (v 0).re
  -- Closed form of the gap functional.
  have hgap_form (t : ℂ) : gap t = C + t.re * A + t.im * B := by
    dsimp [gap, C, A, B, L, v]
    simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re]
    ring
  -- Real-affine:  gap(a•t₁ + b•t₂) = a*gap t₁ + b*gap t₂  when  a + b = 1.
  have haffine (a b : ℝ) (t₁ t₂ : ℂ) (hab : a + b = 1) :
      gap (a • t₁ + b • t₂) = a * gap t₁ + b * gap t₂ := by
    have hre : (a • t₁ + b • t₂).re = a * t₁.re + b * t₂.re := by
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    have him : (a • t₁ + b • t₂).im = a * t₁.im + b * t₂.im := by
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rw [hgap_form (a • t₁ + b • t₂), hgap_form t₁, hgap_form t₂, hre, him]
    have hb' : b = 1 - a := by linarith [hab]
    rw [hb']
    ring
  -- D = {t | gap t > 0} is a convex open half-space.
  have hDeq : D = {t : ℂ | gap t > 0} := by
    ext t
    dsimp [D, gap, tube2]
    simp only [sub_pos]
  have hDconv : Convex ℝ D := by
    rw [hDeq]
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    show gap (a • t₁ + b • t₂) > 0
    rw [haffine a b t₁ t₂ hab]
    by_cases hapos : 0 < a
    · have h1 : 0 < a * gap t₁ := mul_pos hapos ht₁
      have h2 : 0 ≤ b * gap t₂ := mul_nonneg hb (le_of_lt ht₂)
      linarith
    · have ha0 : a = 0 := le_antisymm (not_lt.mp hapos) ha
      have hb1 : b = 1 := by
        have := hab.symm
        rw [ha0, zero_add] at this
        exact this.symm
      rw [ha0, zero_mul, zero_add, hb1, one_mul]
      exact ht₂
  have hDpc : IsPreconnected D := Convex.isPreconnected hDconv
  have h0inD : 0 ∈ D := by
    dsimp [D]
    rw [Set.mem_preimage, hL0]
    exact hUsub hz₀U
  have h1inD : 1 ∈ D := by
    dsimp [D]
    rw [Set.mem_preimage, hL1]
    exact hzstar
  -- g(t) = f(L(t)) is differentiable, hence analytic, on the open set D.
  have hMapsTo : MapsTo L D tube2 := fun t ht => by dsimp [D] at ht; exact ht
  have hLdiffOn : DifferentiableOn ℂ L D := fun x hx => (hLdiff x).differentiableWithinAt
  have hgd : DifferentiableOn ℂ (fun t : ℂ => f (L t)) D :=
    DifferentiableOn.comp hf hLdiffOn hMapsTo
  have hga : AnalyticOnNhd ℂ (fun t : ℂ => f (L t)) D :=
    DifferentiableOn.analyticOnNhd hgd hDopen
  -- g vanishes on D' = L⁻¹' U, an open set containing 0.
  let D' : Set ℂ := L ⁻¹' U
  have hDpopen : IsOpen D' := IsOpen.preimage hLcont hUopen
  have h0inDp : 0 ∈ D' := by
    dsimp [D']
    rw [Set.mem_preimage, hL0]
    exact hz₀U
  have hsupp : D' ⊆ {t | f (L t) = 0} := by
    rintro t ht
    dsimp [D'] at ht
    exact hUzero (L t) ht
  -- 0 ∈ closure ({g = 0} \ {0}).
  have hclosure : 0 ∈ closure ({t | f (L t) = 0} \ {0}) := by
    have hpclosure : 0 ∈ closure (D' \ {0}) := by
      rw [mem_closure_iff]
      intro W hWopen hW0
      have hWcap : IsOpen (W ∩ D') := IsOpen.inter hWopen hDpopen
      have hWcap0 : 0 ∈ W ∩ D' := ⟨hW0, h0inDp⟩
      have hWcap_nbhd : W ∩ D' ∈ 𝓝 0 := hWcap.mem_nhds hWcap0
      obtain ⟨r, hr, hrball⟩ : ∃ r > 0, Metric.ball 0 r ⊆ W ∩ D' :=
        Metric.mem_nhds_iff.1 hWcap_nbhd
      have hhalf : (r / 2 : ℂ) ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball]
        have hd : dist ((r / 2 : ℂ)) 0 = ‖(r / 2 : ℂ)‖ := by
          rw [dist_comm, dist_zero]
        rw [hd]
        have hpos : 0 < r / 2 := by linarith [hr]
        have hnorm : ‖(r / 2 : ℂ)‖ < r := by
          calc
            ‖(r / 2 : ℂ)‖ = ‖(r / 2 : ℝ)‖ := by norm_cast
            _ = r / 2 := by rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hpos)]
            _ < r := by linarith [hr]
        exact hnorm
      have hhalfne : (r / 2 : ℂ) ≠ 0 := by
        intro h
        have hre : ((r / 2 : ℂ)).re = 0 := by
          have hz := Complex.ext_iff.1 h
          simpa using hz.1
        have hcast : ((r / 2 : ℂ)).re = (r / 2 : ℝ) := by
          have := show (r / 2 : ℂ) = (↑(r / 2) : ℂ) from by norm_cast
          rw [this, Complex.ofReal_re]
        have hreal : (r / 2 : ℝ) = 0 := by linarith [hre, hcast]
        linarith [hr, hreal]
      have hhalfmem : (r / 2 : ℂ) ∈ W ∩ D' := hrball hhalf
      exact ⟨(r / 2 : ℂ), ⟨hhalfmem.1, ⟨hhalfmem.2, hhalfne⟩⟩⟩
    have hDpsubset : D' \ {0} ⊆ {t | f (L t) = 0} \ {0} := by
      intro x hx
      have hfx : f (L x) = 0 := by simpa using hsupp hx.1
      have hxne : x ≠ 0 := by simpa using hx.2
      exact ⟨hfx, hxne⟩
    have hDpclosure : closure (D' \ {0}) ⊆ closure ({t | f (L t) = 0} \ {0}) :=
      closure_mono hDpsubset
    exact hDpclosure hpclosure
  -- 1-D identity theorem: g = 0 on all of D.
  have hzero : ∀ t ∈ D, f (L t) = 0 :=
    hga.eqOn_zero_of_preconnected_of_mem_closure hDpc h0inD hclosure
  rw [← hL1]
  exact hzero 1 h1inD

end OMAProofs.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1

open OMAProofs.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1

/-- The engine leaf H1 of reduction `R_..._R1_H2_R1` (#235168): a
    complex-differentiable function on `orderedTube 2` that vanishes on a
    nonempty open subset vanishes on the whole tube. -/
theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf hvanish
  -- `f : Hierarchy.OPEComplexTimes 2 → ℂ` is definitionally `(Fin 2 → ℂ) → ℂ`.
  -- Translate `DifferentiableOn` from `Hierarchy.orderedTube 2` to the local `tube2`.
  have hf2 : DifferentiableOn ℂ f tube2 := by
    intro x hx
    have hxH : x ∈ Hierarchy.orderedTube 2 := by simpa [tube2_eq] using hx
    rw [tube2_eq]
    exact hf x hxH
  obtain ⟨U, hUopen, hUnon, hUsub, hUzero⟩ := hvanish
  -- Translate `U ⊆ Hierarchy.orderedTube 2` to `U ⊆ tube2`.
  have hUsub2 : U ⊆ tube2 := by
    rw [tube2_eq]
    exact hUsub
  have hvanish2 : ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ tube2 ∧ ∀ z ∈ U, f z = 0 :=
    ⟨U, hUopen, hUnon, hUsub2, hUzero⟩
  have hzero : ∀ z ∈ tube2, f z = 0 := multiVarIdentityTheorem f hf2 hvanish2
  intro z hz
  have hzt : z ∈ tube2 := by simpa [tube2_eq] using hz
  exact hzero z hzt

