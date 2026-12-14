import OMAStatements.S_mo_141467
import Mathlib
-- Credit: @pankajarm

open Set

namespace OMA.X197w7A

lemma hasDerivAt_sqrt_mul (y : ℝ → ℝ) (x : ℝ) (hx : 0 < x) (hy : DifferentiableAt ℝ y x) :
    HasDerivAt (fun t => Real.sqrt t * y t)
      ((x * deriv y x + (1 / 2 : ℝ) * y x) / Real.sqrt x) x := by
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have h := hs.mul hy.hasDerivAt
  refine h.congr_deriv ?_
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  rw [eq_div_iff hsx.ne']
  have : 1 / (2 * Real.sqrt x) * y x * Real.sqrt x = (1/2) * y x := by
    field_simp
  linear_combination (deriv y x) * hss + this

lemma deriv_sqrt_mul (y : ℝ → ℝ) (x : ℝ) (hx : 0 < x) (hy : DifferentiableAt ℝ y x) :
    deriv (fun t => Real.sqrt t * y t) x
      = (x * deriv y x + (1 / 2 : ℝ) * y x) / Real.sqrt x :=
  (hasDerivAt_sqrt_mul y x hx hy).deriv

lemma cont_h (y : ℝ → ℝ) (hy : Continuous y) : Continuous (fun t => Real.sqrt t * y t) :=
  Real.continuous_sqrt.mul hy

lemma diffOn_h (y : ℝ → ℝ) (hy : Differentiable ℝ y) :
    DifferentiableOn ℝ (fun t => Real.sqrt t * y t) (interior (Ici (0:ℝ))) := by
  intro x hx
  rw [interior_Ici] at hx
  exact (hasDerivAt_sqrt_mul y x hx (hy x)).differentiableAt.differentiableWithinAt

lemma pos_zero (y : ℝ → ℝ) (hy : Differentiable ℝ y)
    (h : ∀ x : ℝ, 0 < x → x * deriv y x + (1 / 2 : ℝ) * y x = 0) (h0 : y 0 = 0) :
    ∀ x : ℝ, 0 < x → y x = 0 := by
  intro x hx
  have hc := (cont_h y hy.continuous).continuousOn (s := Ici (0:ℝ))
  have hd := diffOn_h y hy
  have hder : ∀ t ∈ interior (Ici (0:ℝ)), deriv (fun t => Real.sqrt t * y t) t = 0 := by
    intro t ht
    rw [interior_Ici] at ht
    rw [deriv_sqrt_mul y t ht (hy t), h t ht, zero_div]
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc hd (fun t ht => (hder t ht).ge)
  have ha := antitoneOn_of_deriv_nonpos (convex_Ici 0) hc hd (fun t ht => (hder t ht).le)
  have h1 := hm (self_mem_Ici) (mem_Ici.mpr hx.le) hx.le
  have h2 := ha (self_mem_Ici) (mem_Ici.mpr hx.le) hx.le
  simp only [Real.sqrt_zero, zero_mul, h0] at h1 h2
  have : Real.sqrt x * y x = 0 := le_antisymm h2 h1
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 (Real.sqrt_pos.mpr hx).ne'
  · exact h3

lemma hyp_true : ∀ y : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) y →
        (∀ x : ℝ, x * deriv y x + (1 / 2 : ℝ) * y x = 0) →
        ∀ x : ℝ, y x = 0 := by
  intro y hy h
  have hd : Differentiable ℝ y := hy.differentiable (by simp)
  have h0 : y 0 = 0 := by have := h 0; linarith
  have hp := pos_zero y hd (fun x _ => h x) h0
  set z : ℝ → ℝ := fun t => y (-t) with hz
  have hzd : Differentiable ℝ z := hd.comp (differentiable_neg)
  have hzder : ∀ t, deriv z t = - deriv y (-t) := by
    intro t
    have : HasDerivAt z (deriv y (-t) * (-1)) t :=
      (hd (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
    rw [this.deriv]; ring
  have hn := pos_zero z hzd (fun x _ => by
    rw [hzder]; have := h (-x); simp only [hz]; linarith) (by simp [hz, h0])
  intro x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := hn (-x) (by linarith); simpa [hz] using this
  · rw [hx, h0]
  · exact hp x hx

lemma concl_false : ¬ (∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
          ∀ x : ℝ, -(x * deriv g x + (1 / 2 : ℝ) * g x) = f x) := by
  intro H
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨g, hg, hgc, hgeq⟩ := H b b.contDiff b.hasCompactSupport
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hc := (cont_h g hd.continuous).continuousOn (s := Ici (0:ℝ))
  have hdo := diffOn_h g hd
  have ha := antitoneOn_of_deriv_nonpos (convex_Ici 0) hc hdo (by
    intro t ht
    rw [interior_Ici] at ht
    rw [deriv_sqrt_mul g t ht (hd t)]
    have := hgeq t
    have hb : 0 ≤ b t := b.nonneg
    apply div_nonpos_of_nonpos_of_nonneg _ (Real.sqrt_nonneg _)
    linarith)
  -- g vanishes for large x
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, R ≤ x → g x = 0 := by
    obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
    refine ⟨R + 1, fun x hx => ?_⟩
    by_contra hne
    have hx' : x ∈ Metric.closedBall (0:ℝ) R := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
    have := le_abs_self x
    linarith
  have hzero : ∀ x, 0 < x → Real.sqrt x * g x = 0 := by
    intro x hx
    have h1 := ha (self_mem_Ici) (mem_Ici.mpr hx.le) hx.le
    simp only [Real.sqrt_zero, zero_mul] at h1
    have hRx : (0:ℝ) ≤ max x R := le_trans hx.le (le_max_left _ _)
    have h2 := ha (mem_Ici.mpr hx.le) (mem_Ici.mpr hRx) (le_max_left _ _)
    simp only [hR _ (le_max_right _ _), mul_zero] at h2
    exact le_antisymm h1 h2
  have hev : (fun t => Real.sqrt t * g t) =ᶠ[nhds (3 / 2 : ℝ)] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 3 / 2 by norm_num)] with t ht
    exact hzero t ht
  have hder := deriv_sqrt_mul g (3 / 2) (by norm_num) (hd _)
  rw [hev.deriv_eq, deriv_const] at hder
  have hb1 : b (3 / 2) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (x := (3/2:ℝ)) (by norm_num))
  have := hgeq (3 / 2)
  rw [hb1] at this
  have hs : 0 < Real.sqrt (3 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have : (3 / 2 * deriv g (3 / 2) + 1 / 2 * g (3 / 2)) / Real.sqrt (3 / 2) = 0 := hder.symm
  rw [div_eq_zero_iff] at this
  rcases this with h | h <;> [linarith; linarith]

end OMA.X197w7A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141467.main) :=
  fun H => OMA.X197w7A.concl_false (H OMA.X197w7A.hyp_true)
