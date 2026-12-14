import OMAStatements.S_mo_302356

open OMA.S_mo_302356
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_302356.main := by
  rintro ⟨P, hP⟩
  obtain ⟨b⟩ : Nonempty (ContDiffBump (0 : ℝ)) := ⟨default⟩
  have hb1 : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb2 : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  obtain ⟨F, hF⟩ : ∃ F : TestFunction, ∀ x, F.val x = b x :=
    ⟨Subtype.mk (b : ℝ → ℝ) ⟨hb1, hb2⟩, fun _ => rfl⟩
  obtain ⟨g, hg, hc, hE⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x, g x - deriv (deriv g) x = b x :=
    ⟨(P (P F)).val, (P (P F)).property.1, (P (P F)).property.2,
      fun x => (hP F x).trans (hF x)⟩
  have hd : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg).1
  have hd2 : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).1
  have hw' : ∀ x, HasDerivAt (fun x => Real.exp x * (deriv g x - g x))
      (-(Real.exp x * b x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => Real.exp x * (deriv g x - g x))
        (Real.exp x * (deriv g x - g x) + Real.exp x * (deriv (deriv g) x - deriv g x)) x :=
      (Real.hasDerivAt_exp x).mul (((hd2 x).hasDerivAt).sub ((hd x).hasDerivAt))
    have h2 : -(Real.exp x * b x) =
        Real.exp x * (deriv g x - g x) + Real.exp x * (deriv (deriv g) x - deriv g x) := by
      rw [← hE x]; ring
    rw [h2]; exact h1
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ → ℝ, (∀ x, w x = Real.exp x * (deriv g x - g x)) ∧
      ∀ x, HasDerivAt w (-(Real.exp x * b x)) x :=
    ⟨fun x => Real.exp x * (deriv g x - g x), fun _ => rfl, hw'⟩
  have hwd : Differentiable ℝ w := fun x => (hw x).differentiableAt
  have hanti : Antitone w := antitone_of_deriv_nonpos hwd (fun x => by
    rw [(hw x).deriv]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos x).le (b.nonneg' x)))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (show IsCompact (tsupport g) from hc).isBounded
  have hz : ∀ y : ℝ, R < |y| → w y = 0 := by
    intro y hy
    have hn : y ∉ tsupport g := fun hm => by
      have h := hR hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
      linarith
    rw [hw0, deriv_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport hn]
    simp
  have hall : ∀ x, w x = 0 := by
    intro x
    have hp : (0 : ℝ) ≤ |R| + |x| + 1 := by positivity
    have h1 : w (|R| + |x| + 1) = 0 :=
      hz _ (by rw [abs_of_nonneg hp]; linarith [le_abs_self R, abs_nonneg x])
    have h2 : w (-(|R| + |x| + 1)) = 0 :=
      hz _ (by rw [abs_neg, abs_of_nonneg hp]; linarith [le_abs_self R, abs_nonneg x])
    have h3 := hanti (show x ≤ |R| + |x| + 1 by linarith [le_abs_self x, abs_nonneg R])
    have h4 := hanti (show -(|R| + |x| + 1) ≤ x by linarith [neg_abs_le x, abs_nonneg R])
    linarith
  have hfin : deriv w 0 = 0 := by
    have h : w = fun _ => (0 : ℝ) := funext hall
    rw [h]; simp
  rw [(hw 0).deriv] at hfin
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  rw [hb0] at hfin
  norm_num [Real.exp_zero] at hfin
