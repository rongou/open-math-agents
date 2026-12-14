import OMAStatements.S_mo_484449
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace OMA.S_mo_484449

/- Quotient out all measurements of zero-trace variations. The quotient
may only be seminormed. Hahn-Banach still gives a norming functional. -/
lemma dualBound {V F H : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : V →ₗ[ℝ] F) (A : V →ₗ[ℝ] H) (f : F) (a b : ℝ≥0∞)
    (ha : ∀ v, T v = f → a ≤ ENNReal.ofReal (‖A v‖ ^ 2))
    (hb : ∀ L : F →ₗ[ℝ] ℝ, (∀ v, (L (T v)) ^ 2 ≤ ‖A v‖ ^ 2) →
      ENNReal.ofReal ((L f) ^ 2) ≤ b) : a ≤ b := by
  by_cases hf : f ∈ T.range
  · obtain ⟨v, rfl⟩ := hf
    let S := T.ker.map A
    let q := S.mkQ.comp A
    have approx : a ≤ ENNReal.ofReal (‖q v‖ ^ 2) := by
      have lim : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ 2)) (𝓝[>] ‖q v‖)
          (𝓝 (ENNReal.ofReal (‖q v‖ ^ 2))) :=
        (ENNReal.continuous_ofReal.comp (continuous_id.pow 2)).continuousWithinAt
      apply ge_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨m, hm, lt⟩ := Submodule.Quotient.norm_mk_lt (q v)
        (sub_pos.mpr (show ‖q v‖ < t from ht))
      obtain ⟨w, hw, ew⟩ := (Submodule.Quotient.eq S).mp
        (show Submodule.Quotient.mk m = S.mkQ (A v) from hm)
      have tv : T (w + v) = T v := by rw [map_add, LinearMap.mem_ker.mp hw, zero_add]
      refine (ha _ tv).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [map_add, ew, sub_add_cancel]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    refine approx.trans ?_
    by_cases hz : ‖q v‖ = 0
    · simp [hz]
    obtain ⟨D, hd, hv⟩ := exists_dual_vector ℝ (q v) hz
    have sur : T.rangeRestrict.range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
    obtain ⟨R, hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective sur
    obtain ⟨L, hl⟩ := ((D.toLinearMap.comp q).comp R).exists_extend
    have eq (x : V) : L (T x) = D (q x) := by
      have e : T (R (T.rangeRestrict x)) = T x :=
        congrArg Subtype.val (LinearMap.congr_fun hr (T.rangeRestrict x))
      have eqQ : q (R (T.rangeRestrict x)) = q x := by
        apply (Submodule.Quotient.eq S).mpr
        exact ⟨R (T.rangeRestrict x) - x, LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self]),
          map_sub A _ _⟩
      exact (LinearMap.congr_fun hl (T.rangeRestrict x)).trans (congrArg D eqQ)
    have norming : L (T v) = ‖q v‖ := (eq v).trans hv
    rw [← norming]
    apply hb
    intro x
    rw [eq, ← sq_abs, ← Real.norm_eq_abs]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (D.le_opNorm _).trans
    rw [hd, one_mul]
    exact Submodule.Quotient.norm_mk_le S (A x)
  · obtain ⟨L, hn, hker⟩ := Submodule.exists_le_ker_of_notMem hf
    by_contra! lt
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ne_top_of_lt lt)
    have bound := hb (((m + 1 : ℝ) / L f) • L) (by
      intro v
      have z : L (T v) = 0 := LinearMap.mem_ker.mp (hker ⟨v, rfl⟩)
      simp [z])
    rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hn] at bound
    apply hm.not_ge
    refine le_trans ?_ bound
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (m : ℝ)])

variable {n : ℕ} {k : WithTop ℕ∞} {g u : E n → ℝ}

lemma hadd (hg : ContDiff ℝ 2 g) (hu : ContDiff ℝ 2 u) :
    hess (g + u) = hess g + hess u := by
  have e : fderiv ℝ (g + u) = fderiv ℝ g + fderiv ℝ u :=
    funext fun x => fderiv_add (hg.differentiable (by decide) x)
      (hu.differentiable (by decide) x)
  funext x
  unfold hess
  rw [e, fderiv_add ((hg.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)
    ((hu.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)]
  rfl

lemma hscale (hg : ContDiff ℝ 2 g) (c : ℝ) :
    hess (c • g) = c • hess g := by
  have e : fderiv ℝ (c • g) = c • fderiv ℝ g :=
    funext fun x => fderiv_const_smul (hg.differentiable (by decide) x) c
  funext x
  unfold hess
  rw [e, fderiv_const_smul ((hg.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)]
  rfl

lemma hcont (hg : ContDiff ℝ 2 g) : Continuous (hess g) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin n => ℝ)).comp
  apply continuous_pi
  intro ij
  have h := ((hg.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuous
  exact (h.clm_apply continuous_const).clm_apply continuous_const

lemma energy_eq (μ : Measure (E n)) (v : E n → ℝ) :
    energy μ v = eLpNorm (hess v) 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have frob (x : E n) : ENNReal.ofReal (∑ ij : Fin n × Fin n, (hess v x ij) ^ 2) =
      ‖hess v x‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  norm_num [energy, ENNReal.rpow_two, frob]

def domain (μ : Measure (E n)) (hk : 2 ≤ k) : Submodule ℝ (E n → ℝ) where
  carrier := {v | ContDiff ℝ k v ∧ MemLp (hess v) 2 μ}
  zero_mem' := by
    refine ⟨contDiff_const, ?_⟩
    have h := hscale (g := (0 : E n → ℝ)) contDiff_const 0
    simp only [zero_smul] at h
    rw [h]
    exact MemLp.zero
  add_mem' := by
    rintro v w ⟨hv, av⟩ ⟨hw, aw⟩
    exact ⟨hv.add hw, (hadd (hv.of_le hk) (hw.of_le hk)).symm ▸ av.add aw⟩
  smul_mem' := by
    rintro c v ⟨hv, av⟩
    exact ⟨hv.const_smul c, (hscale (hv.of_le hk) c).symm ▸ av.const_smul c⟩

def measureH (μ : Measure (E n)) (hk : 2 ≤ k) :
    domain μ hk →ₗ[ℝ] Lp (Mat n) 2 μ where
  toFun v := v.property.2.toLp (hess v.val)
  map_add' v w := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (hadd (v.property.1.of_le hk) (w.property.1.of_le hk)))
  map_smul' c v := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (hscale (v.property.1.of_le hk) c))

lemma cost (μ : Measure (E n)) (hk : 2 ≤ k) (v : domain μ hk) :
    energy μ v.val = ENNReal.ofReal (‖measureH μ hk v‖ ^ 2) := by
  change energy μ v.val = ENNReal.ofReal (‖v.property.2.toLp (hess v.val)‖ ^ 2)
  rw [energy_eq, ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_toLp,
    ENNReal.ofReal_toReal v.property.2.2.ne]

end OMA.S_mo_484449

open OMA.S_mo_484449

theorem OMA.solution : type_of% @OMA.S_mo_484449.main := by
  intro n M μ k hk f
  let T : domain μ hk →ₗ[ℝ] (M → ℝ) :=
    { toFun := fun v x => v.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply le_antisymm
  · apply dualBound T (measureH μ hk) f
    · intro v hv
      exact iInf_le_of_le v.val (iInf_le_of_le v.property.1 (iInf_le_of_le hv (cost μ hk v).le))
    · intro L hL
      apply le_iSup_of_le L
      suffices h : test M μ k L from le_iSup_of_le h le_rfl
      intro g hg
      by_cases hm : MemLp (hess g) 2 μ
      · let v : domain μ hk := ⟨g, hg, hm⟩
        exact (ENNReal.ofReal_le_ofReal (hL v)).trans (cost μ hk v).ge
      · have e : eLpNorm (hess g) 2 μ = ⊤ := by
          by_contra ne
          exact hm ⟨(hcont (hg.of_le hk)).aestronglyMeasurable, lt_top_iff_ne_top.mpr ne⟩
        simp [energy_eq, e]
  · refine iSup_le fun L => iSup_le fun hL => le_iInf fun g => le_iInf fun hg => le_iInf fun he => ?_
    rw [← he]
    exact hL g hg
