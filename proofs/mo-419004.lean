import OMAStatements.S_mo_419004

open Diffeology Filter Topology

namespace OMA

def LocGood {E : Type*} [TopologicalSpace E] (p : E → Bool) (x : E) : Prop :=
  ∃ b : Bool, ∀ᶠ y in 𝓝 x, p y = b → ∀ᶠ z in 𝓝 y, p z = b

lemma LocGood.congr {E : Type*} [TopologicalSpace E] {p q : E → Bool} {x : E}
    (h : ∀ᶠ y in 𝓝 x, p y = q y) (hp : LocGood p x) : LocGood q x := by
  obtain ⟨b, hb⟩ := hp
  refine ⟨b, ?_⟩
  filter_upwards [hb, eventually_eventually_nhds.2 h, h] with y hy hy2 hy3 hqy
  filter_upwards [hy (hy3.trans hqy), hy2] with z hz1 hz2
  rw [← hz2, hz1]

lemma LocGood.comp {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {p : F → Bool}
    {f : E → F} {x : E} {v : Set E} (hv : IsOpen v) (hx : x ∈ v) (hf : ContinuousOn f v)
    (hp : LocGood p (f x)) : LocGood (p ∘ f) x := by
  obtain ⟨b, hb⟩ := hp
  refine ⟨b, ?_⟩
  have hc : ContinuousAt f x := hf.continuousAt (hv.mem_nhds hx)
  filter_upwards [hc.eventually hb, hv.mem_nhds hx] with y hy hyv hpy
  have hcy : ContinuousAt f y := hf.continuousAt (hv.mem_nhds hyv)
  exact hcy.eventually (hy hpy)

noncomputable def coreD : DiffeologicalSpace.CorePlotsOn Bool where
  isPlotOn {_n} {u} _ p := ∀ x ∈ u, LocGood p x
  isPlotOn_congr := by
    intro n u hu p q h
    constructor
    · intro hp x hx
      exact (hp x hx).congr (Filter.mem_of_superset (hu.mem_nhds hx) (fun y hy => h hy))
    · intro hq x hx
      exact (hq x hx).congr (Filter.mem_of_superset (hu.mem_nhds hx) (fun y hy => (h hy).symm))
  isPlot_const := by
    intro n c x _
    exact ⟨c, Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl⟩
  isPlotOn_reparam := by
    intro n m u v hu hv p f hmaps hp hf x hx
    exact LocGood.comp hv hx hf.continuousOn (hp _ (hmaps hx))
  locality := by
    intro n u hu p h x hx
    obtain ⟨v, _, hxv, hv⟩ := h x hx
    exact hv x hxv

noncomputable def coreT : DiffeologicalSpace.CorePlotsOn Bool where
  isPlotOn {_n} {_u} _ _ := True
  isPlotOn_congr := by intros; exact Iff.rfl
  isPlot_const := by intros; trivial
  isPlotOn_reparam := by intros; trivial
  locality := by intros; trivial

theorem isPlot_D {n} (p : EuclideanSpace ℝ (Fin n) → Bool) :
    @IsPlot _ (DiffeologicalSpace.ofCorePlotsOn coreD) _ p ↔ ∀ x, LocGood p x := by
  unfold IsPlot DiffeologicalSpace.ofCorePlotsOn
  simp [coreD]

theorem isPlot_T {n} (p : EuclideanSpace ℝ (Fin n) → Bool) :
    @IsPlot _ (DiffeologicalSpace.ofCorePlotsOn coreT) _ p := by
  unfold IsPlot DiffeologicalSpace.ofCorePlotsOn
  simp [coreT]



noncomputable def stepQ (b : Bool) (y : (EuclideanSpace ℝ (Fin 1))) : Bool := if 0 ≤ y 0 then b else !b

lemma not_isOpen_half : ¬ IsOpen {y : (EuclideanSpace ℝ (Fin 1)) | 0 ≤ y 0} := by
  intro h
  have hc : IsClosed {y : (EuclideanSpace ℝ (Fin 1)) | 0 ≤ y 0} :=
    isClosed_le continuous_const (by fun_prop)
  rcases isClopen_iff.1 ⟨hc, h⟩ with h0 | h1
  · have : (0 : (EuclideanSpace ℝ (Fin 1))) ∈ {y : (EuclideanSpace ℝ (Fin 1)) | 0 ≤ y 0} := by simp
    rw [h0] at this; exact this
  · have : (EuclideanSpace.single 0 (-1) : (EuclideanSpace ℝ (Fin 1))) ∈ {y : (EuclideanSpace ℝ (Fin 1)) | 0 ≤ y 0} := by rw [h1]; trivial
    norm_num at this

lemma locGood_stepQ (b : Bool) (x : (EuclideanSpace ℝ (Fin 1))) : LocGood (stepQ b) x := by
  refine ⟨!b, Eventually.of_forall fun y hy => ?_⟩
  have hy0 : y 0 < 0 := by
    by_contra h
    simp only [stepQ, not_lt.1 h, if_true] at hy
    cases b <;> simp at hy
  have : IsOpen {z : (EuclideanSpace ℝ (Fin 1)) | z 0 < 0} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [this.mem_nhds hy0] with z hz
  simp [stepQ, not_le.2 hz]

lemma dTop_eq_top (D : DiffeologicalSpace Bool) (hD : ∀ b, @IsPlot _ D _ (stepQ b)) :
    D.dTopology = ⊤ := by
  refine top_unique (TopologicalSpace.le_def.2 fun U hU => ?_)
  rw [TopologicalSpace.isOpen_top_iff]
  replace hU := (@isOpen_iff_preimages_plots Bool D U).1 hU
  by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
  · right; ext c; cases c <;> simp [*]
  · exfalso; apply not_isOpen_half
    convert hU 1 (stepQ true) (hD true) using 1
    ext y; by_cases h : 0 ≤ y 0 <;> simp [stepQ, h, ht, hf]
  · exfalso; apply not_isOpen_half
    convert hU 1 (stepQ false) (hD false) using 1
    ext y; by_cases h : 0 ≤ y 0 <;> simp [stepQ, h, ht, hf]
  · left; ext c; cases c <;> simp [*]

lemma smooth_iff (D : DiffeologicalSpace Bool) (hD : ∀ b, @IsPlot _ D _ (stepQ b))
    (f : Bool → ℝ) : @DSmooth Bool ℝ D _ f ↔ f false = f true := by
  constructor
  · intro hf
    by_contra hne
    have hp := (@IsPlot.dSmooth_comp Bool ℝ D _ 1 (stepQ true) f (hD true) hf)
    have hc : Continuous (f ∘ stepQ true) := (isPlot_iff_contDiff.1 hp).continuous
    apply not_isOpen_half
    convert hc.isOpen_preimage _ (isClosed_singleton (x := f false)).isOpen_compl using 1
    ext y; by_cases h : 0 ≤ y 0 <;> simp [stepQ, h, Ne.symm hne]
  · intro h
    have : f = fun _ => f false := by funext c; cases c <;> simp [h]
    rw [this]; exact dSmooth_const

open Classical in
lemma not_locGood_dense {A : Set ℝ} (hA : Dense A) (hA' : Dense Aᶜ) (x : ℝ) :
    ¬ LocGood (fun t => decide (t ∈ A)) x := by
  rintro ⟨b, hb⟩
  set B : Set ℝ := {t | decide (t ∈ A) = b}
  have hB : Dense B ∧ Dense Bᶜ := by
    cases b
    · have : B = Aᶜ := by ext t; simp [B]
      rw [this, compl_compl]; exact ⟨hA', hA⟩
    · have : B = A := by ext t; simp [B]
      rw [this]; exact ⟨hA, hA'⟩
  have f1 : ∃ᶠ t in 𝓝 x, t ∈ B := mem_closure_iff_frequently.1 (hB.1 x)
  obtain ⟨y, hy, hyB⟩ := (hb.and_frequently f1).exists
  have f2 : ∃ᶠ t in 𝓝 y, t ∈ Bᶜ := mem_closure_iff_frequently.1 (hB.2 y)
  obtain ⟨z, hz, hzB⟩ := ((hy hyB).and_frequently f2).exists
  exact hzB hz

open Classical in
lemma not_isPlot_rat :
    ¬ @IsPlot _ (DiffeologicalSpace.ofCorePlotsOn coreD) _
      (fun y : (EuclideanSpace ℝ (Fin 1)) => decide (y 0 ∈ {t : ℝ | Irrational t})) := by
  rw [isPlot_D]
  intro h
  have h1 := LocGood.comp (f := fun t : ℝ => t • (EuclideanSpace.single 0 1 : (EuclideanSpace ℝ (Fin 1)))) isOpen_univ
    (Set.mem_univ (0 : ℝ)) (by fun_prop) (h _)
  refine not_locGood_dense dense_irrational ?_ 0 (h1.congr (Eventually.of_forall fun t => ?_))
  · have : {t : ℝ | Irrational t}ᶜ = Set.range ((↑) : ℚ → ℝ) := by
      ext t; simp [Irrational]
    rw [this]; exact Rat.denseRange_cast
  · simp

end OMA
theorem OMA.solution : type_of% @OMA.S_mo_419004.main := by
  have hD : ∀ b, @IsPlot _ (DiffeologicalSpace.ofCorePlotsOn OMA.coreD) _ (OMA.stepQ b) :=
    fun b => (OMA.isPlot_D _).2 (OMA.locGood_stepQ b)
  have hT : ∀ b, @IsPlot _ (DiffeologicalSpace.ofCorePlotsOn OMA.coreT) _ (OMA.stepQ b) :=
    fun b => OMA.isPlot_T _
  refine ⟨DiffeologicalSpace.ofCorePlotsOn OMA.coreT, DiffeologicalSpace.ofCorePlotsOn OMA.coreD,
    OMA.dTop_eq_top _ hT, OMA.dTop_eq_top _ hD, OMA.smooth_iff _ hT, OMA.smooth_iff _ hD, ?_⟩
  intro hid
  exact OMA.not_isPlot_rat
    ((@dSmooth_iff Bool Bool (DiffeologicalSpace.ofCorePlotsOn OMA.coreT)
      (DiffeologicalSpace.ofCorePlotsOn OMA.coreD) id).1 hid 1 _
      (OMA.isPlot_T _))
