import OMAStatements.S_mo_453718
import Mathlib
open Set OMA.S_mo_453718
private lemma upper {X Y : Type*} [TopologicalSpace X] [SeminormedAddCommGroup Y] {K : Set X} (hc : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) : ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ K, ‖f x‖ ≤ b := by
  obtain ⟨b, hb⟩ := (hc.image_of_continuousOn hf.norm).bddAbove
  exact ⟨max b 0, le_max_right .., fun x hx => (hb ⟨x, hx, rfl⟩).trans (le_max_left ..)⟩
private lemma bounded {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) : ∀ x ∈ K, f x ≤ supK K f := by
  intro x hx
  exact le_csSup ((hc.image_of_continuousOn hf).insert 0).bddAbove (Or.inr ⟨x,hx,rfl⟩)
theorem OMA.solution : type_of% @OMA.S_mo_453718.main := by
  intro d n _ _ F K hK hc
  obtain ⟨a,ha,hax⟩ := upper (f := fun x => (F.fiber x).symm.toContinuousLinearMap) hc (F.hi.mono hK)
  obtain ⟨b,hb,hbx⟩ := upper (f := fun x => (F.tensor x).symm.toContinuousLinearMap) hc (F.hj.mono hK)
  obtain ⟨g,hg,hgx⟩ := upper (f := F.gamma) hc (F.hg.mono hK)
  refine ⟨1+a+b+g*a, by positivity, ?_⟩
  intro s hs
  have hd := hs.continuousOn_fderiv_of_isOpen F.isOpen (by simp)
  have hf := (F.hf.clm_apply hs.continuousOn).norm.mono hK
  have ht := (F.ht.clm_apply (hd.add (F.hg.clm_apply hs.continuousOn))).norm.mono hK
  let R := max (supK K (fun x => ‖F.fiber x (s x)‖)) (supK K (fun x => ‖F.tensor x (cov F s x)‖))
  have hR : 0 ≤ R := (le_csSup ((hc.image_of_continuousOn hf).insert 0).bddAbove (mem_insert ..)).trans (le_max_left ..)
  change _ ≤ (1+a+b+g*a)*R
  apply csSup_le ⟨0, mem_insert ..⟩
  rintro z (hz | ⟨x,hx,rfl⟩)
  · subst z; positivity
  have hv : ‖F.fiber x (s x)‖ ≤ R := (bounded hc hf x hx).trans (le_max_left ..)
  have hq : ‖F.tensor x (cov F s x)‖ ≤ R := (bounded hc ht x hx).trans (le_max_right ..)
  have h₁ : ‖s x‖ ≤ a*R := calc
    _ = _ := congrArg (fun v => ‖v‖) ((F.fiber x).symm_apply_apply (s x)).symm
    _ ≤ _ := ((F.fiber x).symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul (hax x hx) hv (norm_nonneg _) ha)
  have h₂ : ‖cov F s x‖ ≤ b*R := calc
    _ = _ := congrArg (fun v => ‖v‖) ((F.tensor x).symm_apply_apply (cov F s x)).symm
    _ ≤ _ := ((F.tensor x).symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul (hbx x hx) hq (norm_nonneg _) hb)
  apply max_le
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hg ha] : a ≤ 1+a+b+g*a) hR)
  · apply ciSup_le
    intro i
    have he : fderiv ℝ s x = cov F s x - F.gamma x (s x) := by simp [cov]
    calc
      _ ≤ ‖fderiv ℝ s x‖ * ‖Pi.single i (1:ℝ)‖ := (fderiv ℝ s x).le_opNorm _
      _ = ‖fderiv ℝ s x‖ := by rw [Pi.norm_single (G := fun _ : Fin d => ℝ), norm_one, mul_one]
      _ ≤ ‖cov F s x‖ + ‖F.gamma x (s x)‖ := he ▸ norm_sub_le ..
      _ ≤ b*R+g*(a*R) := add_le_add h₂ (((F.gamma x).le_opNorm _).trans (mul_le_mul (hgx x hx) h₁ (norm_nonneg _) hg))
      _ ≤ _ := by nlinarith [mul_nonneg ha hR]
