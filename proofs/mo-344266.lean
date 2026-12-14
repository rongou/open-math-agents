import OMAStatements.S_mo_344266

open OMA.S_mo_344266 Filter MeasureTheory

namespace OMA.MO344266

universe u v w

noncomputable instance : DenselyNormedField (ULift.{u} ℝ) where
  __ := (inferInstance : Field (ULift.{u} ℝ))
  __ := (inferInstance : NormedAddCommGroup (ULift.{u} ℝ))
  norm_mul := fun x y => norm_mul x.down y.down
  lt_norm_lt := by
    intro a b ha hab
    obtain ⟨x, hx⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) a b ha hab
    exact ⟨ULift.up x, hx⟩

noncomputable instance : StarRing (ULift.{u} ℝ) := starRingOfComm

noncomputable instance : RCLike (ULift.{u} ℝ) where
  re := {toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl}
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax := by intro z; apply ULift.ext; change z.down + 0 * 0 = z.down; ring
  ofReal_re_ax := fun _ => rfl
  ofReal_im_ax := fun _ => rfl
  mul_re_ax := by intro z w; change z.down * w.down = z.down * w.down - 0 * 0; ring
  mul_im_ax := by intros; simp
  conj_re_ax := fun _ => rfl
  conj_im_ax := by intros; simp
  conj_I_ax := by apply ULift.ext; change (0 : ℝ) = -0; simp
  norm_sq_eq_def_ax := by intro z; change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0; rw [Real.norm_eq_abs, sq_abs]; ring
  mul_im_I_ax := by intros; simp
  toPartialOrder := inferInstance
  le_iff_re_im := by intros; change (_ ≤ _) ↔ (_ ≤ _) ∧ (0 : ℝ) = 0; simp
  toDecidableEq := Classical.decEq _

noncomputable instance liftScalars {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace (ULift.{u} ℝ) (ULift.{w} E) where
  __ := ULift.module
  norm_smul_le := fun a x => norm_smul_le a.down x.down

abbrev V := C(unitInterval, ℝ)

noncomputable abbrev ev : V →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : unitInterval)

noncomputable abbrev W := ev.toLinearMap.ker

noncomputable instance : CompleteSpace W := ev.isClosed_ker.completeSpace_coe

noncomputable def coord : V := ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def incl : W →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun f => coord * (f : V)
      map_add' := fun f g => by change coord * ((f : V) + (g : V)) = _; rw [mul_add]
      map_smul' := fun a f => by
        ext x
        change (x : ℝ) * (a * (f : V) x) = a * ((x : ℝ) * (f : V) x)
        ring }
    ‖coord‖ (fun f => norm_mul_le coord (f : V))

lemma incl_apply (f : W) (x : unitInterval) : incl f x = (x : ℝ) * (f : V) x := rfl

lemma at_zero (f : W) : (f : V) 0 = 0 := f.property

lemma incl_inj : Function.Injective incl := by
  intro f g h
  apply Subtype.ext
  ext x
  by_cases hx : x = 0
  · simp [hx, at_zero]
  · have he := congrArg (fun k : V => k x) h
    rw [incl_apply, incl_apply] at he
    exact mul_left_cancel₀ (unitInterval.coe_ne_zero.mpr hx) he

lemma no_preimage : ¬ ∃ f : W, incl f = coord := by
  rintro ⟨f, hf⟩
  let b : (0 : ℝ) ≤ 1 := by norm_num
  let p : ℝ → unitInterval := Set.projIcc 0 1 b
  have hc : Continuous (fun x : ℝ => (f : V) (p x)) :=
    (f : V).continuous.comp continuous_projIcc
  have hs : IsClosed {x : ℝ | (f : V) (p x) = 1} := isClosed_eq hc continuous_const
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | (f : V) (p x) = 1} := by
    intro x hx
    have he := congrArg (fun k : V => k (p x)) hf
    have hp : (p x : ℝ) = x := by
      change ↑(Set.projIcc 0 1 b x) = x
      rw [Set.projIcc_of_mem b ⟨hx.1.le, hx.2.le⟩]
    change incl f (p x) = (p x : ℝ) at he
    rw [incl_apply, hp] at he
    exact mul_left_cancel₀ hx.1.ne' (he.trans (mul_one x).symm)
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have he : (f : V) (p 0) = 1 := hs.closure_subset (closure_mono hsub h0)
  have hp0 : p 0 = 0 := by
    apply Subtype.ext
    change ↑(Set.projIcc 0 1 b 0) = (0 : ℝ)
    rw [Set.projIcc_of_mem b unitInterval.zero_mem]
  rw [hp0, at_zero] at he
  norm_num at he

noncomputable def approx (t : ℝ) : W :=
  ⟨⟨fun x => min 1 ((x : ℝ) / t), continuous_const.min (continuous_subtype_val.div_const t)⟩,
   by change min 1 ((0 : ℝ) / t) = 0; simp⟩

lemma approx_norm (t : ℝ) (ht : 0 < t) : ‖approx t‖ ≤ 1 := by
  change ‖((approx t : W) : V)‖ ≤ 1
  apply (ContinuousMap.norm_le _ (by norm_num)).2
  intro x
  change ‖min 1 ((x : ℝ) / t)‖ ≤ 1
  rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg x.property.1 ht.le))]
  exact min_le_left _ _

lemma approx_error (t : ℝ) (ht : 0 < t) : ‖coord - incl (approx t)‖ ≤ t := by
  apply (ContinuousMap.norm_le _ ht.le).2
  intro x
  change ‖(x : ℝ) - (x : ℝ) * min 1 ((x : ℝ) / t)‖ ≤ t
  by_cases hx : t ≤ (x : ℝ)
  · rw [min_eq_left ((le_div_iff₀ ht).2 (by simpa using hx)), mul_one, sub_self, norm_zero]
    exact ht.le
  · have h0 : 0 ≤ (x : ℝ) := x.property.1
    have hh : 0 ≤ min 1 ((x : ℝ) / t) := le_min zero_le_one (div_nonneg h0 ht.le)
    have hp := mul_nonneg h0 hh
    have hq := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) ((x : ℝ) / t)) h0
    rw [mul_one] at hq
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hq)]
    linarith

noncomputable def inclLift : ULift.{w} W →L[ULift.{u} ℝ] ULift.{v} V :=
  LinearMap.mkContinuous
    { toFun := fun f => ULift.up (incl f.down)
      map_add' := fun f g => by apply ULift.ext; exact incl.map_add f.down g.down
      map_smul' := fun a f => by apply ULift.ext; exact incl.map_smul a.down f.down }
    ‖coord‖ (fun f => norm_mul_le coord (f.down : V))

lemma inclLift_inj : Function.Injective (inclLift.{u,v,w}) := by
  intro f g h
  apply ULift.ext
  apply incl_inj
  exact congrArg (fun k : ULift.{v} V => k.down) h

noncomputable abbrev normLift := @interpolationNorm (ULift.{u} ℝ) (ULift.{v} V) (ULift.{w} W)
  inferInstance inferInstance inferInstance liftScalars liftScalars inclLift.{u,v,w}

noncomputable abbrev kLift := @kFunctional (ULift.{u} ℝ) (ULift.{v} V) (ULift.{w} W)
  inferInstance inferInstance inferInstance liftScalars liftScalars inclLift.{u,v,w}

lemma finite_norm : normLift.{u,v,w} (ULift.up coord) < ⊤ := by
  unfold normLift interpolationNorm
  rw [eLpNorm, if_neg (by simp), if_pos rfl]
  apply eLpNormEssSup_lt_top_of_ae_bound (C := 2)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  change 0 < t at ht
  let i := inclLift.{u,v,w}
  let z : ULift.{v} V := ULift.up coord
  change ‖t⁻¹ * kLift.{u,v,w} t z‖ ≤ 2
  have hn (f : ULift.{w} W) : 0 ≤ ‖z - i f‖ + t * ‖f‖ := by positivity
  have h₀ : 0 ≤ kLift.{u,v,w} t z := le_ciInf hn
  have hb : BddBelow (Set.range (fun f : ULift.{w} W => ‖z - i f‖ + t * ‖f‖)) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; exact hn f⟩
  have h₁ : kLift.{u,v,w} t z ≤ 2 * t := by
    calc
      kLift.{u,v,w} t z ≤ ‖z - i (ULift.up (approx t))‖ + t * ‖(ULift.up (approx t) : ULift.{w} W)‖ := ciInf_le hb _
      _ = ‖coord - incl (approx t)‖ + t * ‖approx t‖ := rfl
      _ ≤ 2 * t := by linarith [approx_error t ht, mul_le_mul_of_nonneg_left (approx_norm t ht) ht.le]
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) h₀), ← div_eq_inv_mul]
  exact (div_le_iff₀ ht).2 h₁

noncomputable abbrev spaceLift := @interpolationSpace (ULift.{u} ℝ) (ULift.{v} V) (ULift.{w} W)
  inferInstance inferInstance inferInstance liftScalars liftScalars inclLift.{u,v,w}

noncomputable abbrev decompLift := @decompositionSpace (ULift.{u} ℝ) (ULift.{v} V) (ULift.{w} W)
  inferInstance inferInstance inferInstance liftScalars liftScalars inclLift.{u,v,w}

lemma unequal (θ : ℕ → ℝ) (α : ℝ) : spaceLift.{u,v,w} ≠ decompLift.{u,v,w} θ α := by
  intro h
  have hmem : (ULift.up coord : ULift.{v} V) ∈ spaceLift.{u,v,w} := finite_norm.{u,v,w}
  rw [h] at hmem
  obtain ⟨f, _, hf⟩ := hmem
  exact no_preimage ⟨f.down, congrArg (fun k : ULift.{v} V => k.down) hf⟩

def scale (n : ℕ) : ℝ := (n : ℝ) + 1

lemma scale_mono : StrictMono scale := by
  intro a b hab
  unfold scale
  have h : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  linarith

lemma scale_ratio : ∃ B : ℝ, ∀ n, scale (n + 1) / scale n ≤ B := by
  refine ⟨2, fun n => ?_⟩
  unfold scale
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  linarith [Nat.cast_nonneg (α := ℝ) n]

end OMA.MO344266

open OMA.MO344266

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344266.main) := by
  intro h
  have he := @h (ULift ℝ) (ULift V) (ULift W) inferInstance inferInstance inferInstance liftScalars liftScalars
    inferInstance inferInstance inclLift inclLift_inj.{0} scale scale_mono (by simp [scale]) scale_ratio
    (1/2) (by norm_num) (by norm_num)
  exact unequal _ _ he.1
