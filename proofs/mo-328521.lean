import OMAStatements.S_mo_328521

open Filter Topology

namespace OMA.S_mo_328521

lemma value_eq (f : DiskFn) (z : ℂ) (h : z ∈ Metric.closedBall (0:ℂ) 1) :
    value f z = f ⟨z, h⟩ := by
  unfold value; rw [dif_pos h]

lemma value_add (f g : DiskFn) : value (f + g) = value f + value g := by
  funext z; simp only [value, Pi.add_apply]; split_ifs <;> simp

lemma value_smul (c : ℂ) (f : DiskFn) : value (c • f) = c • value f := by
  funext z; simp only [value, Pi.smul_apply]; split_ifs <;> simp

lemma value_zero : value (0 : DiskFn) = 0 := by
  funext z; unfold value; split_ifs <;> simp

lemma isDerivative_add {f g f' g' : DiskFn} (h : IsDerivative f g) (h' : IsDerivative f' g') :
    IsDerivative (f + f') (g + g') := by
  intro z hz; rw [value_add, value_add]; exact (h z hz).add (h' z hz)

lemma isDerivative_smul (c : ℂ) {f g : DiskFn} (h : IsDerivative f g) :
    IsDerivative (c • f) (c • g) := by
  intro z hz; rw [value_smul, value_smul]; exact (h z hz).const_smul c

lemma isDerivative_zero : IsDerivative 0 0 := by
  intro z hz; rw [value_zero]; exact hasDerivAt_const z (0:ℂ)

lemma exists_seq (x : Disk) : ∃ u : ℕ → Disk, (∀ n, (u n : ℂ) ∈ Metric.ball (0:ℂ) 1) ∧
    Tendsto u atTop (𝓝 x) := by
  have hx : (x : ℂ) ∈ closure (Metric.ball (0:ℂ) 1) := by
    rw [closure_ball (0:ℂ) one_ne_zero]; exact x.2
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  refine ⟨fun n => ⟨v n, Metric.ball_subset_closedBall (hv n)⟩, hv, ?_⟩
  exact tendsto_subtype_rng.mpr hlim

lemma ext_ball {f g : DiskFn} (h : ∀ z (hz : z ∈ Metric.ball (0:ℂ) 1),
    f ⟨z, Metric.ball_subset_closedBall hz⟩ = g ⟨z, Metric.ball_subset_closedBall hz⟩) :
    f = g := by
  ext x
  obtain ⟨u, hu, hlim⟩ := exists_seq x
  have h1 := (f.continuous.tendsto x).comp hlim
  have h2 := (g.continuous.tendsto x).comp hlim
  have : (f ∘ u) = (g ∘ u) := by funext n; exact h _ (hu n)
  rw [this] at h1; exact tendsto_nhds_unique h1 h2

lemma isDerivative_unique {f g₁ g₂ : DiskFn} (h₁ : IsDerivative f g₁) (h₂ : IsDerivative f g₂) :
    g₁ = g₂ := by
  apply ext_ball
  intro z hz
  have := (h₁ z hz).unique (h₂ z hz)
  rwa [value_eq _ _ (Metric.ball_subset_closedBall hz),
    value_eq _ _ (Metric.ball_subset_closedBall hz)] at this

noncomputable def Dop (V : Submodule ℂ DiskFn) (hV : Invariant V) : V →ₗ[ℂ] V where
  toFun f := ⟨(hV f f.2).choose, (hV f f.2).choose_spec.1⟩
  map_add' f g := by
    apply Subtype.ext
    exact isDerivative_unique (hV _ (f+g).2).choose_spec.2
      (isDerivative_add (hV _ f.2).choose_spec.2 (hV _ g.2).choose_spec.2)
  map_smul' c f := by
    apply Subtype.ext
    exact isDerivative_unique (hV _ (c • f).2).choose_spec.2
      (isDerivative_smul c (hV _ f.2).choose_spec.2)

lemma Dop_spec (V : Submodule ℂ DiskFn) (hV : Invariant V) (f : V) :
    IsDerivative f (Dop V hV f) := (hV f f.2).choose_spec.2

lemma isDerivative_of_tendsto {u v : ℕ → DiskFn} {f g : DiskFn} (hu : Tendsto u atTop (𝓝 f))
    (hv : Tendsto v atTop (𝓝 g)) (h : ∀ n, IsDerivative (u n) (v n)) : IsDerivative f g := by
  intro z hz
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun n => value (u n))
    (f' := fun n => value (v n)) Metric.isOpen_ball ?_
    (Eventually.of_forall fun n x hx => h n x hx) ?_ hz
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn x hx
    rw [value_eq _ _ (Metric.ball_subset_closedBall hx),
      value_eq _ _ (Metric.ball_subset_closedBall hx), dist_comm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hn
  · intro x hx
    have : (fun n => value (u n) x) = fun n => u n ⟨x, Metric.ball_subset_closedBall hx⟩ :=
      funext fun n => value_eq _ _ _
    rw [this, value_eq _ _ (Metric.ball_subset_closedBall hx)]
    exact ((continuous_eval_const _).tendsto f).comp hu

lemma lip {f g : DiskFn} (h : IsDerivative f g) (z w : Disk) :
    ‖f z - f w‖ ≤ ‖g‖ * ‖(z:ℂ) - w‖ := by
  have hb : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ w ∈ Metric.ball (0:ℂ) 1,
      ‖value f z - value f w‖ ≤ ‖g‖ * ‖z - w‖ := by
    intro z hz w hw
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := value g) (fun x hx => (h x hx).hasDerivWithinAt) ?_ (convex_ball 0 1) hw hz
    intro x hx
    rw [value_eq _ _ (Metric.ball_subset_closedBall hx)]
    exact ContinuousMap.norm_coe_le_norm _ _
  obtain ⟨u, hu, hul⟩ := exists_seq z
  obtain ⟨v, hv, hvl⟩ := exists_seq w
  have t1 : Tendsto (fun n => ‖f (u n) - f (v n)‖) atTop (𝓝 ‖f z - f w‖) :=
    (((f.continuous.tendsto z).comp hul).sub ((f.continuous.tendsto w).comp hvl)).norm
  have t2 : Tendsto (fun n => ‖g‖ * ‖(u n : ℂ) - v n‖) atTop (𝓝 (‖g‖ * ‖(z:ℂ) - w‖)) :=
    ((((continuous_subtype_val.tendsto z).comp hul).sub
      ((continuous_subtype_val.tendsto w).comp hvl)).norm).const_mul _
  refine le_of_tendsto_of_tendsto' t1 t2 fun n => ?_
  have := hb _ (hu n) _ (hv n)
  rwa [value_eq _ _ (Metric.ball_subset_closedBall (hu n)),
    value_eq _ _ (Metric.ball_subset_closedBall (hv n))] at this

lemma finiteDim (V : Submodule ℂ DiskFn) (hc : IsClosed (V : Set DiskFn)) (hV : Invariant V) :
    FiniteDimensional ℂ V := by
  have : CompleteSpace V := hc.completeSpace_coe
  have hcont : Continuous (Dop V hV) := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro u x y hu hy
    apply Subtype.ext
    refine (isDerivative_unique (Dop_spec V hV x) ?_).symm
    exact isDerivative_of_tendsto (u := fun n => (u n : DiskFn))
      (v := fun n => ((Dop V hV (u n)) : DiskFn))
      ((continuous_subtype_val.tendsto x).comp hu) ((continuous_subtype_val.tendsto y).comp hy)
      (fun n => Dop_spec V hV (u n))
  let D : V →L[ℂ] V := ⟨Dop V hV, hcont⟩
  set C := ‖D‖
  set S : Set DiskFn := (V : Set DiskFn) ∩ Metric.closedBall 0 1 with hSdef
  have hlipS : ∀ f ∈ S, ∀ z w : Disk, ‖f z - f w‖ ≤ C * ‖(z:ℂ) - w‖ := by
    rintro f ⟨hfV, hf1⟩ z w
    refine (lip (Dop_spec V hV ⟨f, hfV⟩) z w).trans ?_
    gcongr
    have := D.le_opNorm ⟨f, hfV⟩
    have h1 : ‖(⟨f, hfV⟩ : V)‖ ≤ 1 := mem_closedBall_zero_iff.mp hf1
    calc ‖((Dop V hV ⟨f,hfV⟩ : V) : DiskFn)‖ = ‖D ⟨f,hfV⟩‖ := rfl
      _ ≤ C * ‖(⟨f, hfV⟩ : V)‖ := this
      _ ≤ C * 1 := by gcongr
      _ = C := mul_one C
  let e := ContinuousMap.isometryEquivBoundedOfCompact Disk ℂ
  have hK : IsCompact (closure (e '' S)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:ℂ) 1)
      (isCompact_closedBall _ _)
    · rintro _ x ⟨f, ⟨_, hf1⟩, rfl⟩
      show f x ∈ Metric.closedBall (0:ℂ) 1
      rw [mem_closedBall_zero_iff]
      exact (ContinuousMap.norm_coe_le_norm f x).trans (mem_closedBall_zero_iff.mp hf1)
    · apply Metric.equicontinuous_of_continuity_modulus (fun r => C * r)
      · simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul C
      rintro x y ⟨_, f, hf, rfl⟩
      show dist (f x) (f y) ≤ C * dist x y
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact hlipS f hf x y
  have hS : IsCompact S := by
    apply (hK.image e.symm.continuous).of_isClosed_subset (hc.inter Metric.isClosed_closedBall)
    intro f hf; exact ⟨e f, subset_closure ⟨f, hf, rfl⟩, e.symm_apply_apply f⟩
  have hB : IsCompact (Metric.closedBall (0:V) 1) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hS using 1
    ext f; constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hg)⟩
    · rintro ⟨hfV, hf1⟩
      exact ⟨⟨f, hfV⟩, mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hf1), rfl⟩
  exact FiniteDimensional.of_isCompact_closedBall₀ ℂ one_pos hB

lemma hasDerivAt_expv {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n) (z : ℂ) (i : Fin n) :
    HasDerivAt (fun z : ℂ => NormedSpace.exp (z • A) v i)
      (A (NormedSpace.exp (z • A) v) i) z := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) A z
  have h2 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • A) v)
      ((A * NormedSpace.exp (z • A)) v) z :=
    (ContinuousLinearMap.apply ℂ (Vec n) v).hasFDerivAt.comp_hasDerivAt z h1
  exact hasDerivAt_pi.mp h2 i

lemma comp_sum {n : ℕ} (A : Vec n →L[ℂ] Vec n) (w : Vec n) (i : Fin n) :
    A w i = ∑ j, A (fun k => if j = k then 1 else 0) i * w j := by
  show A.toLinearMap w i = _
  rw [A.toLinearMap.pi_apply_eq_sum_univ w]
  simp [Finset.sum_apply, mul_comm]

lemma isDerivative_coord {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n) (i : Fin n) :
    IsDerivative (coordinate A v i)
      (∑ j, (A (fun k => if j = k then 1 else 0) i) • coordinate A v j) := by
  intro z hz
  have hz' := Metric.ball_subset_closedBall hz
  rw [value_eq _ _ hz']
  have e1 : value (coordinate A v i) =ᶠ[𝓝 z] fun z => NormedSpace.exp (z • A) v i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [value_eq _ _ (Metric.ball_subset_closedBall hw)]; rfl
  have key : (∑ j, (A (fun k => if j = k then 1 else 0) i) • coordinate A v j) ⟨z, hz'⟩ =
      A (NormedSpace.exp (z • A) v) i := by
    rw [comp_sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rfl
  rw [key]
  exact (hasDerivAt_expv A v z i).congr_of_eventuallyEq e1

lemma invariant_span {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n) :
    Invariant (Submodule.span ℂ (Set.range (coordinate A v))) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨_, ?_, isDerivative_coord A v i⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  | zero => exact ⟨0, Submodule.zero_mem _, isDerivative_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, hgd⟩ := hx
    obtain ⟨g', hg', hgd'⟩ := hy
    exact ⟨g + g', Submodule.add_mem _ hg hg', isDerivative_add hgd hgd'⟩
  | smul c x _ hx =>
    obtain ⟨g, hg, hgd⟩ := hx
    exact ⟨c • g, Submodule.smul_mem _ c hg, isDerivative_smul c hgd⟩

lemma exp_mul_exp_neg {n : ℕ} (A : Vec n →L[ℂ] Vec n) (z : ℂ) :
    NormedSpace.exp (z • A) * NormedSpace.exp ((-z) • A) = 1 := by
  have hc : Commute (z • A : Vec n →L[ℂ] Vec n) ((-z) • A) := by
    rw [neg_smul z A]; exact (Commute.refl (z • A : Vec n →L[ℂ] Vec n)).neg_right
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hc
    (by simp [NormedSpace.expSeries_radius_eq_top])
    (by simp [NormedSpace.expSeries_radius_eq_top])]
  rw [neg_smul z A, add_neg_cancel]
  exact NormedSpace.exp_zero

lemma forward (V : Submodule ℂ DiskFn) (hV : Invariant V) [FiniteDimensional ℂ V] :
    ∃ (n : ℕ) (A : Vec n →L[ℂ] Vec n) (v : Vec n),
      V = Submodule.span ℂ (Set.range (coordinate A v)) := by
  set n := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => b.repr (Dop V hV (b i)) j
  let A : Vec n →L[ℂ] Vec n := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  let F : ℂ → Vec n := fun z i => value (b i) z
  have hA : ∀ w i, A w i = ∑ j, M i j * w j := by
    intro w i; simp [A, Matrix.mulVec, dotProduct]
  have hDb : ∀ i, ((Dop V hV (b i)) : DiskFn) = ∑ j, M i j • (b j : DiskFn) := by
    intro i
    have h := congrArg Subtype.val (b.sum_repr (Dop V hV (b i)))
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    exact h.symm
  have hF : ∀ z ∈ Metric.ball (0:ℂ) 1, HasDerivAt F (A (F z)) z := by
    intro z hz
    have hz' := Metric.ball_subset_closedBall hz
    have hv : ∀ f : DiskFn, value f z = f ⟨z, hz'⟩ := fun f => value_eq f z hz'
    apply hasDerivAt_pi.mpr
    intro i
    refine (Dop_spec V hV (b i) z hz).congr_deriv ?_
    rw [hv, hDb i, hA]
    simp [F, hv]
  let E : ℂ → (Vec n →L[ℂ] Vec n) := fun z => NormedSpace.exp ((-z) • A)
  have hE : ∀ z, HasDerivAt E (-(E z * A)) z := by
    intro z
    have := (hasDerivAt_exp_smul_const (𝕂 := ℂ) A (-z)).scomp z (hasDerivAt_neg z)
    exact this.congr_deriv (by rw [neg_one_smul])
  have hG : ∀ z ∈ Metric.ball (0:ℂ) 1, HasDerivAt (fun z => E z (F z)) 0 z := by
    intro z hz
    refine ((hE z).clm_apply (hF z hz)).congr_deriv ?_
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, neg_add_cancel]
  have hconst : ∀ z ∈ Metric.ball (0:ℂ) 1, E z (F z) = F 0 := by
    intro z hz
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => E z (F z))
      (f' := fun _ => 0) (C := 0)
      (fun x hx => (hG x hx).hasDerivWithinAt) (fun x hx => by simp) (convex_ball 0 1)
      (Metric.mem_ball_self one_pos) hz
    have h0 : E 0 (F 0) = F 0 := by
      have e0 : ((-0:ℂ)) • A = 0 := by ext; simp
      show NormedSpace.exp ((-0:ℂ) • A) (F 0) = F 0
      rw [e0, NormedSpace.exp_zero]; rfl
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    rw [this, h0]
  have hsol : ∀ z ∈ Metric.ball (0:ℂ) 1, F z = NormedSpace.exp (z • A) (F 0) := by
    intro z hz
    rw [← hconst z hz]
    show F z = NormedSpace.exp (z • A) (NormedSpace.exp ((-z) • A) (F z))
    rw [← ContinuousLinearMap.mul_apply, exp_mul_exp_neg]; rfl
  have hcoord : ∀ i, coordinate A (F 0) i = (b i : DiskFn) := by
    intro i
    apply ext_ball
    intro z hz
    show NormedSpace.exp (z • A) (F 0) i = _
    rw [← hsol z hz]
    exact value_eq _ _ _
  refine ⟨n, A, F 0, ?_⟩
  have : Set.range (coordinate A (F 0)) = V.subtype '' Set.range b := by
    rw [← Set.range_comp]; congr 1; funext i; exact hcoord i
  rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]

lemma aeval_apply_disk (f : DiskFn) (q : Polynomial ℂ) (z : Disk) :
    (Polynomial.aeval f q) z = q.eval (f z) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

lemma const_of_mul (V : Submodule ℂ DiskFn) [FiniteDimensional ℂ V]
    (hm : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V) (f : DiskFn) (hf : f ∈ V) :
    ∃ c : ℂ, ∀ z : Disk, f z = c := by
  let L : Module.End ℂ V :=
    { toFun := fun g => ⟨f * g, hm f hf g g.2⟩
      map_add' := fun g h => Subtype.ext (mul_add f g h)
      map_smul' := fun c g => Subtype.ext (mul_smul_comm c f (g:DiskFn)) }
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℂ L
  have hpow : ∀ k (g : V), ((L ^ k) g : DiskFn) = f ^ k * g := by
    intro k; induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ', Module.End.mul_apply]
      show f * ((L^k) g : DiskFn) = _
      rw [ih, pow_succ', mul_assoc]
  have haeval : ∀ q : Polynomial ℂ, ∀ g : V,
      ((Polynomial.aeval L q) g : DiskFn) = Polynomial.aeval f q * g := by
    intro q g
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, add_mul]
    | monomial k a =>
      simp [Polynomial.aeval_monomial, hpow, Algebra.smul_def, mul_assoc]
  have h0 := haeval p ⟨f, hf⟩
  rw [hp] at h0
  have hne : Polynomial.X * p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hpm.ne_zero
  have hroot : ∀ z : Disk, f z ∈ {w | (Polynomial.X * p).IsRoot w} := by
    intro z
    have := congrArg (fun h : DiskFn => h z) h0
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, ContinuousMap.zero_apply,
      ContinuousMap.mul_apply, aeval_apply_disk] at this
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X]
    rw [this, mul_comm]
  haveI : PreconnectedSpace Disk :=
    Subtype.preconnectedSpace (convex_closedBall (0:ℂ) 1).isPreconnected
  refine ⟨f ⟨0, by simp⟩, fun z => ?_⟩
  exact isPreconnected_univ.constant_of_mapsTo
    (Polynomial.finite_setOfPred_isRoot hne).isDiscrete f.continuous.continuousOn
    (fun z _ => hroot z) (Set.mem_univ z) (Set.mem_univ _)

end OMA.S_mo_328521

open OMA.S_mo_328521 in
theorem OMA.solution : type_of% @OMA.S_mo_328521.main := by
  intro V hc
  refine ⟨⟨fun hV => ?_, ?_⟩, fun hV => ?_, fun hV hm => ?_⟩
  · haveI := finiteDim V hc hV; exact forward V hV
  · rintro ⟨n, A, v, rfl⟩; exact invariant_span A v
  · haveI := finiteDim V hc hV
    exact ⟨LinearMap.toContinuousLinearMap (Dop V hV), fun f => Dop_spec V hV f⟩
  · haveI := finiteDim V hc hV
    exact const_of_mul V hm
