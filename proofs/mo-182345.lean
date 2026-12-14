import OMAStatements.S_mo_182345
open MeasureTheory

set_option maxHeartbeats 1200000 in
/-- The semigroup may vanish for every positive time. The integral then sees only a null set. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182345.main) := by
  intro h
  let Z (t : ℝ) : ℝ →L[ℝ] ℝ := if t = 0 then ContinuousLinearMap.id ℝ ℝ else 0
  have sem (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) : Z (t+u) = (Z t).comp (Z u) := by
    by_cases a : t = 0
    · subst t; simp [Z]
    by_cases b : u = 0
    · subst u; simp [Z]
    have c : t+u ≠ 0 := by intro he; apply a; linarith
    simp [Z,a,b,c]
  have ae : (fun s : ℝ => Z (1-s) 1 + Z (1+s) 1) =ᵐ[volume] 0 := by
    filter_upwards [volume.ae_ne 1, volume.ae_ne (-1)] with x h₁ h₂
    simp [Z, show 1-x ≠ 0 by intro hh; apply h₁; linarith, show 1+x ≠ 0 by intro hh; apply h₂; linarith]
  have bad : 0 ≤ (∫ s in 0..1, Z (1-s) 1 + Z (1+s) 1) - 1 := h ℝ (fun _ _ hxy => by simpa [Real.norm_eq_abs] using hxy) Z
    (by simp [Z]) sem (by intro t ht f hf; by_cases e : t = 0 <;> simp [Z,e,hf]) 1 zero_le_one
    ((intervalIntegrable_const).congr_ae (ae_restrict_of_ae ae.symm))
  rw [intervalIntegral.integral_congr_ae (ae.mono fun _ hx _ => hx)] at bad
  change 0 ≤ (∫ _ in 0..1, (0:ℝ)) - 1 at bad
  norm_num at bad

