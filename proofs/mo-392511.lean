import OMAStatements.S_mo_392511

open OMA.S_mo_392511

namespace OMA.P_mo_392511

def P (t : ℂ) : Frame where
  toFun x := (x.1, x.2 + t * (starRingEnd ℂ) x.1)
  invFun x := (x.1, x.2 - t * (starRingEnd ℂ) x.1)
  map_add' a b := by
    ext <;> simp <;> ring
  map_smul' c a := by
    ext <;> simp [Complex.ext_iff] <;> ring_nf <;> simp
  left_inv a := by
    ext <;> simp
  right_inv a := by
    ext <;> simp

lemma P_symm (t : ℂ) (x : V) : (P t).symm x = (x.1, x.2 - t * (starRingEnd ℂ) x.1) := rfl

def wf (x y : V) : ℝ :=
  x.1.re * y.1.im - x.1.im * y.1.re + (x.2.re * y.2.im - x.2.im * y.2.re)

noncomputable def w : Form := LinearMap.mk₂ ℝ wf
  (fun a b c => by simp [wf]; ring)
  (fun c a b => by simp [wf]; ring)
  (fun a b c => by simp [wf]; ring)
  (fun c a b => by simp [wf]; ring)

lemma w_apply (x y : V) : w x y = wf x y := rfl

end OMA.P_mo_392511

open OMA.P_mo_392511 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392511.main) := by
  intro h
  have hP : ∀ x : V, DifferentiableOn ℂ (fun t => P t x) (Metric.ball 0 1) := by
    intro x
    show DifferentiableOn ℂ (fun t : ℂ => ((x.1, x.2 + t * (starRingEnd ℂ) x.1) : ℂ × ℂ)) _
    fun_prop
  have halt : ∀ x, w x x = 0 := by
    intro x; rw [w_apply]; simp [wf]; ring
  have hK0 : KahlerAt (P 0) w := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp only [P_symm, w_apply, wf, zero_mul, sub_zero]
      simp
      ring
    · intro x hx
      simp only [P_symm, w_apply, wf, zero_mul, sub_zero]
      simp
      by_contra hc
      apply hx
      have h1 : x.1.re = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
      have h2 : x.1.im = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
      have h3 : x.2.re = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
      have h4 : x.2.im = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re, sq_nonneg x.2.im]
      exact Prod.ext (Complex.ext h1 h2) (Complex.ext h3 h4)
  obtain ⟨r, hr, hK⟩ := h P hP w halt hK0
  set s : ℝ := min r 1 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsr : s < r := by
    have := min_le_left r 1; linarith
  have hs1 : s < 1 := by
    have := min_le_right r 1; linarith
  have hn : ‖Complex.I * (s : ℂ)‖ = s := by
    simp [abs_of_pos hs0]
  have hJ := (hK (Complex.I * (s : ℂ)) (by rw [hn]; exact hs0) (by rw [hn]; exact hsr)
    (by rw [hn]; exact hs1)).1 ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ))
  simp only [P_symm, w_apply, wf] at hJ
  simp at hJ
  linarith
