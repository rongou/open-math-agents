import OMAStatements.S_mo_436881
import Mathlib
-- Credit: @pankajarm

open Set

namespace OMA.X180w5B

noncomputable def cc (x : ℝ) : ℝ := Real.cos (Real.pi * x / 4)

noncomputable def sg (x : ℝ) : ℝ := Real.smoothTransition ((x ^ 2 - 1) / (5 / 4))

noncomputable def ff (x : ℝ) : ℝ := 1 - sg x * (1 - cc x)

theorem ff_contDiff : ContDiff ℝ (2 + 1) ff := by
  unfold ff sg cc
  have h1 : ContDiff ℝ (2 + 1) (fun x : ℝ => Real.smoothTransition ((x ^ 2 - 1) / (5 / 4))) :=
    (Real.smoothTransition.contDiff (n := 3)).comp (by fun_prop)
  have h2 : ContDiff ℝ (2 + 1) (fun x : ℝ => Real.cos (Real.pi * x / 4)) :=
    Real.contDiff_cos.comp (by fun_prop)
  exact contDiff_const.sub (h1.mul (contDiff_const.sub h2))

theorem ff_diff : Differentiable ℝ ff := (contDiff_succ_iff_deriv.mp ff_contDiff).1

theorem ff'_cd : ContDiff ℝ (1 + 1) (deriv ff) := (contDiff_succ_iff_deriv.mp ff_contDiff).2.2

theorem ff'_diff : Differentiable ℝ (deriv ff) := (contDiff_succ_iff_deriv.mp ff'_cd).1

theorem ff''_cont : Continuous (deriv (deriv ff)) :=
  (contDiff_succ_iff_deriv.mp ff'_cd).2.2.continuous

theorem ff_cont : Continuous ff := ff_diff.continuous

theorem ff_one {x : ℝ} (hx : x ^ 2 ≤ 1) : ff x = 1 := by
  unfold ff sg
  rw [Real.smoothTransition.zero_of_nonpos (by apply div_nonpos_of_nonpos_of_nonneg <;> linarith)]
  ring

theorem ff_cc {x : ℝ} (hx : 9 / 4 ≤ x ^ 2) : ff x = cc x := by
  unfold ff sg
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

theorem cc_pos {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) : 0 < cc x := by
  unfold cc
  apply Real.cos_pos_of_mem_Ioo
  obtain ⟨h1, h2⟩ := hx
  have hp := Real.pi_pos
  constructor <;> nlinarith

theorem ff_pos {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) : 0 < ff x := by
  have h1 := cc_pos hx
  have h2 : cc x ≤ 1 := Real.cos_le_one _
  have h3 := Real.smoothTransition.nonneg ((x ^ 2 - 1) / (5 / 4))
  have h4 := Real.smoothTransition.le_one ((x ^ 2 - 1) / (5 / 4))
  unfold ff
  unfold sg
  nlinarith

theorem ff_two : ff 2 = 0 := by
  rw [ff_cc (by norm_num)]
  unfold cc
  rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]

theorem ff_mtwo : ff (-2) = 0 := by
  rw [ff_cc (by norm_num)]
  unfold cc
  rw [show Real.pi * (-2) / 4 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]

theorem cc_hasDeriv (x : ℝ) :
    HasDerivAt cc (-Real.sin (Real.pi * x / 4) * (Real.pi / 4)) x := by
  have h : HasDerivAt (fun x : ℝ => Real.pi * x / 4) (Real.pi / 4) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const 4
  exact h.cos

theorem cc_deriv : deriv cc = fun x => -Real.sin (Real.pi * x / 4) * (Real.pi / 4) := by
  funext x; exact (cc_hasDeriv x).deriv

theorem cc_deriv2 (x : ℝ) : deriv (deriv cc) x = -(Real.pi / 4) ^ 2 * cc x := by
  rw [cc_deriv]
  have h : HasDerivAt (fun x : ℝ => Real.pi * x / 4) (Real.pi / 4) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const 4
  have := ((h.sin).neg).mul_const (Real.pi / 4)
  rw [show (fun x => -Real.sin (Real.pi * x / 4) * (Real.pi / 4)) =
    (fun y => (-fun x => Real.sin (Real.pi * x / 4)) y * (Real.pi / 4)) from rfl, this.deriv]
  unfold cc; ring

theorem ff_ev_cc {x : ℝ} (hx : 9 / 4 < x ^ 2) : ff =ᶠ[nhds x] cc := by
  have ho : IsOpen {z : ℝ | 9 / 4 < z ^ 2} := isOpen_lt continuous_const (by fun_prop)
  filter_upwards [ho.mem_nhds hx] with z hz
  exact ff_cc (le_of_lt hz)

theorem ff_ev_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : ff =ᶠ[nhds x] fun _ => 1 := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  obtain ⟨h1, h2⟩ := hz
  exact ff_one (by nlinarith)

theorem ff_deriv_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : deriv ff x = 0 := by
  rw [(ff_ev_one hx).deriv_eq]; simp

theorem ff_deriv2_out {x : ℝ} (hx : 9 / 4 < x ^ 2) :
    deriv (deriv ff) x = -(Real.pi / 4) ^ 2 * ff x := by
  have h1 : deriv ff =ᶠ[nhds x] deriv cc := (ff_ev_cc hx).deriv
  rw [h1.deriv_eq, cc_deriv2, ff_cc (le_of_lt hx)]

noncomputable def gg (x : ℝ) : ℝ :=
  if 9 / 4 < x ^ 2 then -(Real.pi / 4) ^ 2 else deriv (deriv ff) x / ff x

theorem gg_in {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) : gg x = deriv (deriv ff) x / ff x := by
  unfold gg
  split_ifs with h
  · rw [ff_deriv2_out h, mul_div_assoc, div_self (ff_pos hx).ne', mul_one]
  · rfl

theorem gg_mul {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) : gg x * ff x = deriv (deriv ff) x := by
  rw [gg_in hx, div_mul_cancel₀ _ (ff_pos hx).ne']

theorem gg_cont : Continuous gg := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ioo (-2 : ℝ) 2
  · have hev : gg =ᶠ[nhds x] fun z => deriv (deriv ff) z / ff z := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact gg_in hz
    refine ContinuousAt.congr ?_ hev.symm
    exact ff''_cont.continuousAt.div ff_cont.continuousAt (ff_pos hx).ne'
  · have hx2 : 9 / 4 < x ^ 2 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with h | h <;> nlinarith
    have hev : gg =ᶠ[nhds x] fun _ => -(Real.pi / 4) ^ 2 := by
      have ho : IsOpen {z : ℝ | 9 / 4 < z ^ 2} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds hx2] with z hz
      unfold gg
      rw [if_pos hz]
    exact ContinuousAt.congr continuousAt_const hev.symm

end OMA.X180w5B

open OMA.X180w5B in
theorem OMA.solution : type_of% @OMA.S_mo_436881.main := by
  have hdx : ∀ y x : ℝ, deriv (fun z => ff z * ff y) x = deriv ff x * ff y := fun y x =>
    deriv_mul_const (ff_diff x) _
  have hdy : ∀ x y : ℝ, deriv (fun z => ff x * ff z) y = ff x * deriv ff y := fun x y =>
    deriv_const_mul _ (ff_diff y)
  have hdx2 : ∀ y x : ℝ, deriv (fun z => deriv ff z * ff y) x = deriv (deriv ff) x * ff y :=
    fun y x => deriv_mul_const (ff'_diff x) _
  have hdy2 : ∀ x y : ℝ, deriv (fun z => ff x * deriv ff z) y = ff x * deriv (deriv ff) y :=
    fun x y => deriv_const_mul _ (ff'_diff y)
  refine ⟨fun z => gg z.1 + gg z.2, fun x y _ => ff x * ff y, fun x y => ff x * ff y,
    ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact (gg_cont.comp continuous_fst).add (gg_cont.comp continuous_snd)
  · exact (ff_cont.comp continuous_fst).mul (ff_cont.comp (continuous_fst.comp continuous_snd))
  · intro x y t hx hy _
    have e1 : (fun z => OMA.S_mo_436881.dx (fun x y _ => ff x * ff y) z y t) =
        fun z => deriv ff z * ff y := by
      funext z; exact hdx y z
    have e2 : (fun z => OMA.S_mo_436881.dy (fun x y _ => ff x * ff y) x z t) =
        fun z => ff x * deriv ff z := by
      funext z; exact hdy x z
    refine ⟨differentiableAt_const _, (ff_diff x).mul_const _, (ff_diff y).const_mul _,
      ?_, ?_, ?_⟩
    · rw [e1]; exact (ff'_diff x).mul_const _
    · rw [e2]; exact (ff'_diff y).const_mul _
    · have e3 : OMA.S_mo_436881.dx (OMA.S_mo_436881.dx (fun x y _ => ff x * ff y)) x y t =
          deriv (deriv ff) x * ff y := by
        unfold OMA.S_mo_436881.dx
        simp only [hdx]
        exact hdx2 y x
      have e4 : OMA.S_mo_436881.dy (OMA.S_mo_436881.dy (fun x y _ => ff x * ff y)) x y t =
          ff x * deriv (deriv ff) y := by
        unfold OMA.S_mo_436881.dy
        simp only [hdy]
        exact hdy2 x y
      rw [e3, e4, deriv_const, ← gg_mul hx, ← gg_mul hy]
      ring
  · intro x y t hx hy _ hb
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    rcases hb with h | h | h | h <;> subst h <;> simp [ff_two, ff_mtwo]
  · intro x y t hx hy _ a b _
    have e1 : OMA.S_mo_436881.dx (fun x y _ => ff x * ff y) x y t = 0 := by
      unfold OMA.S_mo_436881.dx; rw [hdx, ff_deriv_zero hx]; ring
    have e2 : OMA.S_mo_436881.dy (fun x y _ => ff x * ff y) x y t = 0 := by
      unfold OMA.S_mo_436881.dy; rw [hdy, ff_deriv_zero hy]; ring
    rw [e1, e2]; ring
  · intro x y hx hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    show ff x * ff y = 1
    rw [ff_one (by nlinarith), ff_one (by nlinarith), mul_one]
