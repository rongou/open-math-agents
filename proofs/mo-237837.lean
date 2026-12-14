import OMAStatements.S_mo_237837
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_237837

noncomputable abbrev L2 := lp (fun _ : ℕ => ℂ) 2

/-- Underlying function of the right shift. -/
def shf (x : ℕ → ℂ) : ℕ → ℂ := fun n => if n = 0 then 0 else x (n - 1)

theorem shf_succ (x : ℕ → ℂ) (n : ℕ) : shf x (n + 1) = x n := by simp [shf]

theorem shf_zero (x : ℕ → ℂ) : shf x 0 = 0 := by simp [shf]

theorem two_pos' : 0 < (2 : ENNReal).toReal := by norm_num

theorem shf_summable_iff (x : ℕ → ℂ) :
    Summable (fun n => ‖shf x n‖ ^ (2 : ENNReal).toReal) ↔
      Summable (fun n => ‖x n‖ ^ (2 : ENNReal).toReal) := by
  rw [← summable_nat_add_iff 1]
  simp only [shf_succ]

theorem shf_mem (x : L2) : Memℓp (shf (x : ℕ → ℂ)) 2 := by
  rw [memℓp_gen_iff two_pos', shf_summable_iff]
  exact (memℓp_gen_iff two_pos').1 (lp.memℓp x)

/-- The right shift as a linear map. -/
noncomputable def shiftLin : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨shf (x : ℕ → ℂ), shf_mem x⟩
  map_add' x y := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply, shf]
    split_ifs <;> simp
  map_smul' c x := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, shf, RingHom.id_apply]
    split_ifs <;> simp

theorem shiftLin_apply (x : L2) (n : ℕ) : (shiftLin x : ℕ → ℂ) n = shf (x : ℕ → ℂ) n := rfl

theorem shiftLin_norm (x : L2) : ‖shiftLin x‖ = ‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum two_pos' (shiftLin x)
  have h2 := lp.norm_rpow_eq_tsum two_pos' x
  have hs : Summable (fun n => ‖(shiftLin x : ℕ → ℂ) n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff two_pos').1 (lp.memℓp _)
  rw [hs.tsum_eq_zero_add] at h1
  simp only [shiftLin_apply, shf_succ, shf_zero, norm_zero] at h1
  have h0 : (0 : ℝ) ^ (2 : ENNReal).toReal = 0 := by
    rw [Real.zero_rpow two_pos'.ne']
  rw [h0, zero_add, ← h2] at h1
  have := (Real.rpow_left_injOn two_pos'.ne').eq_iff (Set.mem_Ici.2 (norm_nonneg (shiftLin x)))
    (Set.mem_Ici.2 (norm_nonneg x))
  exact this.1 h1

/-- The right shift as a continuous linear map. -/
noncomputable def shiftL : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous shiftLin 1 (fun x => by rw [shiftLin_norm, one_mul])

theorem shiftL_apply (x : L2) (n : ℕ) : (shiftL x : ℕ → ℂ) n = shf (x : ℕ → ℂ) n := rfl

theorem shiftL_ne (x : L2) (hx : x ≠ 0) : shiftL x ≠ 0 := by
  intro h
  apply hx
  ext n
  have := congrArg (fun y : L2 => (y : ℕ → ℂ) (n + 1)) h
  simpa [shiftL_apply, shf_succ] using this

noncomputable def e0 : L2 := lp.single 2 0 (1 : ℂ)

theorem e0_ne : e0 ≠ 0 := by
  intro h
  have := congrArg (fun y : L2 => (y : ℕ → ℂ) 0) h
  simp [e0] at this

theorem h1_ne (t : ℝ) (x : L2) (hx : x ≠ 0) :
    ((1 - t : ℝ) : ℂ) • x + ((t : ℝ) : ℂ) • shiftL x ≠ 0 := by
  intro h
  have hc : ∀ n, ((1 - t : ℝ) : ℂ) * (x : ℕ → ℂ) n
      + ((t : ℝ) : ℂ) * shf (x : ℕ → ℂ) n = 0 := by
    intro n
    have := congrArg (fun y : L2 => (y : ℕ → ℂ) n) h
    simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      shiftL_apply, lp.coeFn_zero, Pi.zero_apply] using this
  by_cases ht : t = 1
  · subst ht
    apply hx
    ext n
    have := hc (n + 1)
    simpa [shf_succ] using this
  · have h1t : ((1 - t : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      intro h'
      exact ht (by linarith)
    apply hx
    ext n
    simp only [lp.coeFn_zero, Pi.zero_apply]
    induction n with
    | zero =>
      have := hc 0
      rw [shf_zero, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left h1t
    | succ n ih =>
      have := hc (n + 1)
      rw [shf_succ, ih, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left h1t

theorem h2_ne (t : ℝ) (x : L2) (hx : x ≠ 0) :
    ((1 - t : ℝ) : ℂ) • shiftL x + ((t : ℝ) : ℂ) • e0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun y : L2 => (y : ℕ → ℂ) 0) h
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      shiftL_apply, lp.coeFn_zero, Pi.zero_apply, shf_zero, e0, lp.single_apply,
      Pi.single_eq_same, mul_zero, zero_add, mul_one, Complex.ofReal_eq_zero] at h0
  subst h0
  apply shiftL_ne x hx
  simpa using h

/-- First homotopy: from the identity to the shift. -/
noncomputable def hom1 : ContinuousMap.Homotopy (ContinuousMap.id {x : L2 // x ≠ 0})
    ⟨fun x => ⟨shiftL x.1, shiftL_ne x.1 x.2⟩,
      (shiftL.continuous.comp continuous_subtype_val).subtype_mk _⟩ where
  toFun p := ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) • p.2.1 + (((p.1 : ℝ) : ℝ) : ℂ) • shiftL p.2.1,
    h1_ne _ _ p.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc1 : Continuous fun p : unitInterval × {x : L2 // x ≠ 0} => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hx : Continuous fun p : unitInterval × {x : L2 // x ≠ 0} => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hc2 : Continuous fun p : unitInterval × {x : L2 // x ≠ 0} => ((1 - (p.1 : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    exact (hc2.smul hx).add (hc1.smul (shiftL.continuous.comp hx))
  map_zero_left x := by ext1; simp
  map_one_left x := by ext1; simp

/-- Second homotopy: from the shift to the constant `e0`. -/
noncomputable def hom2 : ContinuousMap.Homotopy
    (⟨fun x => ⟨shiftL x.1, shiftL_ne x.1 x.2⟩,
      (shiftL.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        C({x : L2 // x ≠ 0}, {x : L2 // x ≠ 0}))
    (ContinuousMap.const _ ⟨e0, e0_ne⟩) where
  toFun p := ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) • shiftL p.2.1 + (((p.1 : ℝ) : ℝ) : ℂ) • e0,
    h2_ne _ _ p.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc1 : Continuous fun p : unitInterval × {x : L2 // x ≠ 0} => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hx : Continuous fun p : unitInterval × {x : L2 // x ≠ 0} => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hc2 : Continuous fun p : unitInterval × {x : L2 // x ≠ 0} => ((1 - (p.1 : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    exact (hc2.smul (shiftL.continuous.comp hx)).add (hc1.smul continuous_const)
  map_zero_left x := by ext1; simp
  map_one_left x := by ext1; simp

theorem contr : ContractibleSpace {x : lp (fun _ : ℕ => ℂ) 2 // x ≠ 0} := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨⟨e0, e0_ne⟩, ⟨hom1.trans hom2⟩⟩

end OMA.S_mo_237837

theorem OMA.solution : type_of% @OMA.S_mo_237837.main := OMA.S_mo_237837.contr
