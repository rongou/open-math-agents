import OMAStatements.S_mo_118619
import Mathlib
open MeasureTheory Set OMA.S_mo_118619

private lemma vanish {u : ℝ → ℝ} (hu : L2half u)
    (hc : ∀ x, 0 ≤ x → u x = u 0) : u 0 = 0 := by
  have he : u =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => u 0 :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => hc x (le_of_lt hx))
  simpa [Measure.restrict_apply_univ, Real.volume_Ioi] using
    (memLp_const_iff (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)).mp (MemLp.ae_eq he hu)

private lemma flat {u d : ℝ → ℝ} (hp : Primitive u d)
    (hd : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), d x = 0) : ∀ x, 0 ≤ x → u x = u 0 := by
  intro x hx
  have ha := hp 0 x le_rfl hx
  rw [intervalIntegral.integral_of_le hx] at ha
  have he : d =ᵐ[volume.restrict (Ioc 0 x)] fun _ => 0 :=
    ae_mono (Measure.restrict_mono (fun _ hy => hy.1) le_rfl) hd
  rw [integral_congr_ae he] at ha
  exact sub_eq_zero.mp (by simpa using ha)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118619.main) := by
  intro sol
  obtain ⟨v,d,e,h,hv,hd,_,_,hp,hq,_,he,hr⟩ := sol 1 one_pos 0 0 MemLp.zero MemLp.zero (by intro a b _ _; simp) 1
  have cd := flat hq (by filter_upwards [he] with x hx; simpa using hx)
  have zd := vanish hd cd
  have cv := flat hp (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (cd x (le_of_lt hx)).trans zd))
  have zv := vanish hv cv
  simp [zv,zd] at hr
