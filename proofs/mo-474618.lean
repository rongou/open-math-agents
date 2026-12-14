import OMAStatements.S_mo_474618

/-
Crux. Let P be the doubled Prüfer surface and W its open set of points of
nonzero height. For A ⊆ ℝ, let U(A) be W together with the seam fibers
labeled by elements of A. Let g : C(W, ℝ) be 1 on positive height and 0 on
negative height. There exists A ⊆ ℝ such that, for every f : C(U(A), ℝ)
and every h : C(U(Aᶜ), ℝ), there exists z ∈ W with f(z) - h(z) ≠ g(z).
-/

noncomputable section

open Set Topology TopologicalSpace Function Filter

universe u

namespace Prufer

inductive Surface : Type u
  | interior (x y : ℝ) (hy : y ≠ 0)
  | seam (a t : ℝ)

def horizontal : Surface.{u} → ℝ
  | .interior x _ _ => x
  | .seam a _ => a

def height : Surface.{u} → ℝ
  | .interior _ y _ => y
  | .seam _ _ => 0

def draw (a : ℝ) (p : ℝ × ℝ) : Surface.{u} :=
  if h : p.2 = 0 then .seam a p.1 else .interior (a + p.1 * |p.2|) p.2 h

def coords (a : ℝ) : Surface.{u} → ℝ × ℝ
  | .interior x y _ => ((x - a) / |y|, y)
  | .seam _ t => (t, 0)

def chart (a : ℝ) : PartialEquiv Surface.{u} (ℝ × ℝ) where
  toFun := coords.{u} a
  invFun := draw.{u} a
  source := {z | height.{u} z ≠ 0 ∨ horizontal.{u} z = a}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := by
    rintro ⟨t,y⟩ -
    by_cases h : y = 0
    · simp [draw, h, height, horizontal]
    · simp [draw, h, height]
  left_inv' := by
    intro z hz
    cases z with
    | interior x y hy =>
      simp [coords, draw, hy, abs_ne_zero.mpr hy]
    | seam b t =>
      have h : b = a := by simpa [height, horizontal] using hz
      simp [coords, draw, h]
  right_inv' := by
    rintro ⟨t,y⟩ -
    by_cases h : y = 0
    · simp [draw, coords, h]
    · simp [draw, coords, h, abs_ne_zero.mpr h]

@[simp] lemma height_draw (a : ℝ) (p : ℝ × ℝ) : height.{u} (draw.{u} a p) = p.2 := by
  by_cases h : p.2 = 0 <;> simp [draw, height, h]

@[simp] lemma horizontal_draw (a : ℝ) (p : ℝ × ℝ) :
    horizontal.{u} (draw.{u} a p) = a + p.1 * |p.2| := by
  by_cases h : p.2 = 0 <;> simp [draw, horizontal, h]

lemma transitionSource (a b : ℝ) :
    ((chart.{u} a).symm.trans (chart.{u} b)).source = {p | p.2 ≠ 0 ∨ a = b} := by
  ext p
  change (_ ∧ (height.{u} (draw.{u} a p) ≠ 0 ∨ horizontal.{u} (draw.{u} a p) = b)) ↔ _
  simp only [chart, mem_univ, true_and, height_draw, horizontal_draw, mem_setOf_eq]
  by_cases h : p.2 = 0 <;> simp [h]

lemma transitionContinuous (a b : ℝ) :
    ContinuousOn ((chart.{u} a).symm.trans (chart.{u} b))
      (((chart.{u} a).symm.trans (chart.{u} b)).source) := by
  by_cases h : a = b
  · subst b
    apply continuous_id.continuousOn.congr
    intro p _
    exact (chart.{u} a).right_inv (show p ∈ (chart.{u} a).target from trivial)
  · rw [transitionSource.{u}]
    have hFirst : ContinuousOn (fun p : ℝ × ℝ => (a + p.1 * |p.2| - b) / |p.2|)
        {p | p.2 ≠ 0 ∨ a = b} := by
      apply ContinuousOn.div
      · fun_prop
      · exact continuous_snd.abs.continuousOn
      · intro p hp
        exact abs_ne_zero.mpr (hp.resolve_right h)
    refine (hFirst.prodMk continuous_snd.continuousOn).congr ?_
    intro p hp
    simp [chart, draw, coords, hp.resolve_right h]

def core : ChartedSpaceCore (ℝ × ℝ) Surface.{u} where
  atlas := range chart.{u}
  chartAt z := chart.{u} (horizontal.{u} z)
  mem_chart_source z := Or.inr rfl
  chart_mem_atlas z := mem_range_self _
  open_source := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [transitionSource.{u}]
    by_cases h : a = b
    · simpa [h] using (isOpen_univ : IsOpen (univ : Set (ℝ × ℝ)))
    · simpa [h] using (isOpen_ne_fun (f := Prod.snd) (g := fun _ : ℝ × ℝ => (0 : ℝ))
        continuous_snd continuous_const)
  continuousOn_toFun := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact transitionContinuous.{u} a b

instance : TopologicalSpace Surface.{u} := core.toTopologicalSpace
instance : ChartedSpace (ℝ × ℝ) Surface.{u} := core.toChartedSpace

def localChart (a : ℝ) : OpenPartialHomeomorph Surface.{u} (ℝ × ℝ) :=
  core.openPartialHomeomorph (chart.{u} a) (mem_range_self _)

lemma continuous_draw (a : ℝ) : Continuous (draw.{u} a) := by
  apply continuousOn_univ.mp
  exact (localChart.{u} a).continuousOn_symm

lemma isOpenMap_draw (a : ℝ) : IsOpenMap (draw.{u} a) :=
  fun _ hs => (localChart.{u} a).isOpen_image_symm_of_subset_target hs (subset_univ _)

lemma isOpen_iff_draw (s : Set Surface.{u}) :
    IsOpen s ↔ ∀ a, IsOpen (draw.{u} a ⁻¹' s) := by
  refine ⟨fun h a => h.preimage (continuous_draw.{u} a), fun h => ?_⟩
  have he : s = ⋃ a, draw.{u} a '' (draw.{u} a ⁻¹' s) := by
    ext z
    constructor
    · intro hz
      refine mem_iUnion.2 ⟨horizontal.{u} z, coords.{u} (horizontal.{u} z) z, ?_, ?_⟩
      · change draw.{u} (horizontal.{u} z) (coords.{u} (horizontal.{u} z) z) ∈ s
        have hh : draw.{u} (horizontal.{u} z) (coords.{u} (horizontal.{u} z) z) = z :=
          (chart.{u} (horizontal.{u} z)).left_inv (Or.inr rfl)
        rwa [hh]
      · exact (chart.{u} (horizontal.{u} z)).left_inv (Or.inr rfl)
    · intro hz
      rcases mem_iUnion.1 hz with ⟨a, p, hp, rfl⟩
      exact hp
  rw [he]
  exact isOpen_iUnion fun a => isOpenMap_draw.{u} a _ (h a)

lemma continuous_of_draw {Y : Type*} [TopologicalSpace Y] {f : Surface.{u} → Y}
    (h : ∀ a, Continuous (f ∘ draw.{u} a)) : Continuous f :=
  continuous_def.2 fun s hs => (isOpen_iff_draw.{u} _).2 fun a => hs.preimage (h a)

lemma continuous_horizontal : Continuous horizontal.{u} :=
  continuous_of_draw fun a => by
    simp only [comp_def, horizontal_draw]
    fun_prop
lemma continuous_height : Continuous height.{u} :=
  continuous_of_draw fun a => by simpa only [comp_def, height_draw] using continuous_snd

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Surface.{u} := by
  let e := ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomeomorph
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) := e.chartedSpace
  exact ChartedSpace.comp _ (ℝ × ℝ) _

lemma draw_injective (a : ℝ) : Injective (draw.{u} a) :=
  fun _ _ h => calc
    _ = coords.{u} a (draw.{u} a _) := ((chart.{u} a).right_inv trivial).symm
    _ = coords.{u} a (draw.{u} a _) := congrArg (coords.{u} a) h
    _ = _ := (chart.{u} a).right_inv trivial

instance : T2Space Surface.{u} := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : horizontal.{u} x = horizontal.{u} y
  · let a := horizontal.{u} x
    have hx : draw.{u} a (coords.{u} a x) = x := (chart.{u} a).left_inv (Or.inr rfl)
    have hy : draw.{u} a (coords.{u} a y) = y := (chart.{u} a).left_inv (Or.inr h.symm)
    have hp : coords.{u} a x ≠ coords.{u} a y := fun hp => hxy (hx.symm.trans ((congrArg (draw.{u} a) hp).trans hy))
    obtain ⟨s, t, hs, ht, hxs, hyt, hst⟩ := t2_separation hp
    exact ⟨draw.{u} a '' s, draw.{u} a '' t, isOpenMap_draw.{u} a _ hs, isOpenMap_draw.{u} a _ ht,
      ⟨_, hxs, hx⟩, ⟨_, hyt, hy⟩, hst.image (draw_injective.{u} a).injOn (subset_univ s) (subset_univ t)⟩
  · obtain ⟨s, t, hs, ht, hxs, hyt, hst⟩ := t2_separation h
    exact ⟨horizontal.{u} ⁻¹' s, horizontal.{u} ⁻¹' t, hs.preimage continuous_horizontal.{u},
      ht.preimage continuous_horizontal.{u}, hxs, hyt, hst.preimage horizontal.{u}⟩

def overlap : Opens Surface.{u} :=
  ⟨{z | height.{u} z ≠ 0}, isOpen_ne_fun continuous_height.{u} continuous_const⟩

def overlapHomeo : {p : ℝ × ℝ // p.2 ≠ 0} ≃ₜ overlap.{u} where
  toFun p := ⟨draw.{u} 0 p.1, by simpa [overlap] using p.2⟩
  invFun z := ⟨coords.{u} 0 z.1, by
    have he := (chart.{u} 0).left_inv (show z.1 ∈ (chart.{u} 0).source from Or.inl z.2)
    have hh := congrArg height.{u} he
    change height.{u} (draw.{u} 0 (coords.{u} 0 z.1)) = height.{u} z.1 at hh
    rw [height_draw.{u}] at hh
    exact fun h => z.2 (hh ▸ h)⟩
  left_inv p := Subtype.ext ((chart.{u} 0).right_inv (show p.1 ∈ (chart.{u} 0).target from trivial))
  right_inv z := Subtype.ext ((chart.{u} 0).left_inv (show z.1 ∈ (chart.{u} 0).source from Or.inl z.2))
  continuous_toFun := ((continuous_draw.{u} 0).comp continuous_subtype_val).subtype_mk
    (fun p => by simpa [overlap] using p.2)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (localChart.{u} 0).continuousOn.comp_continuous continuous_subtype_val (fun z => Or.inl z.2)


def seams (A : Set ℝ) : Set Surface.{u} :=
  {z | match z with
    | .interior _ _ _ => False
    | .seam a _ => a ∈ A}

lemma isClosed_seams (A : Set ℝ) : IsClosed (seams.{u} A) := by
  rw [← isOpen_compl_iff]
  apply (isOpen_iff_draw.{u} _).2
  intro a
  rw [preimage_compl]
  rw [isOpen_compl_iff]
  classical
  have he : draw.{u} a ⁻¹' seams.{u} A = if a ∈ A then {p | p.2 = 0} else ∅ := by
    ext p
    by_cases hA : a ∈ A <;> by_cases hp : p.2 = 0 <;> simp [seams, draw, hA, hp]
  rw [he]
  split
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_empty

def withSeams (A : Set ℝ) : Opens Surface.{u} :=
  ⟨(seams.{u} Aᶜ)ᶜ, (isClosed_seams.{u} _).isOpen_compl⟩

lemma overlap_le (A : Set ℝ) : overlap.{u} ≤ withSeams.{u} A := by
  intro z hz
  cases z with
  | interior => exact not_false
  | seam => exact False.elim (hz rfl)

lemma seam_mem (a t : ℝ) (A : Set ℝ) : Surface.seam.{u} a t ∈ withSeams.{u} A ↔ a ∈ A := by
  change ¬ (a ∉ A) ↔ a ∈ A
  exact not_not

lemma cover (A : Set ℝ) : withSeams.{u} A ⊔ withSeams.{u} Aᶜ = ⊤ := by
  ext z
  change z ∈ withSeams.{u} A ∨ z ∈ withSeams.{u} Aᶜ ↔ True
  cases z with
  | interior => exact iff_true_intro (Or.inl not_false)
  | seam a t => simp only [seam_mem, mem_compl_iff, or_not, iff_true]

lemma interWith (A : Set ℝ) : withSeams.{u} A ⊓ withSeams.{u} Aᶜ = overlap.{u} := by
  apply le_antisymm _ (le_inf (overlap_le.{u} _) (overlap_le.{u} _))
  intro z hz
  cases z with
  | interior x y hy => exact hy
  | seam a t =>
    exact False.elim (((seam_mem.{u} a t Aᶜ).1 hz.2) ((seam_mem.{u} a t A).1 hz.1))

lemma secondCountable_index (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] :
    ∃ f : ℝ → C(Y, ℝ), Surjective f := by
  obtain ⟨d, hc, hd⟩ := exists_countable_dense Y
  let e : C(Y, ℝ) → (d → ℝ) := fun f x => f x
  have he : Injective e := fun f g h => by
    apply ContinuousMap.ext
    exact fun x => congrFun (f.continuous.ext_on hd g.continuous
      (fun y hy => congrFun h ⟨y, hy⟩)) x
  have hcard : Cardinal.mk C(Y, ℝ) ≤ Cardinal.mk ℝ := calc
    _ ≤ Cardinal.mk (d → ℝ) := Cardinal.mk_le_of_injective he
    _ = Cardinal.mk ℝ ^ Cardinal.mk d := (Cardinal.power_def ℝ d).symm
    _ ≤ Cardinal.mk ℝ ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_left (by rw [Cardinal.mk_real]; exact Cardinal.continuum_ne_zero)
        hc.le_aleph0
    _ = _ := by rw [Cardinal.mk_real, Cardinal.continuum_power_aleph0]
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp hcard
  exact ⟨invFun i, invFun_surjective i.injective⟩

lemma overlap_index : ∃ f : ℝ → C(↥overlap.{u}, ℝ), Surjective f := by
  obtain ⟨g, hg⟩ := secondCountable_index {p : ℝ × ℝ // p.2 ≠ 0}
  refine ⟨fun a => (g a).comp ⟨overlapHomeo.{u}.symm, overlapHomeo.{u}.symm.continuous⟩, fun f => ?_⟩
  obtain ⟨a, ha⟩ := hg (f.comp ⟨overlapHomeo.{u}, overlapHomeo.{u}.continuous⟩)
  refine ⟨a, ?_⟩
  change (g a).comp ⟨overlapHomeo.{u}.symm, overlapHomeo.{u}.symm.continuous⟩ = f
  rw [ha]
  ext p
  change f (overlapHomeo.{u} (overlapHomeo.symm p)) = f p
  rw [Homeomorph.apply_symm_apply]

def approaching (a r : ℝ) (n : ℕ) : Surface.{u} :=
  draw.{u} a (0, r / ((n : ℝ) + 1))

lemma approaching_height (a r : ℝ) (n : ℕ) :
    height.{u} (approaching.{u} a r n) = r / ((n : ℝ) + 1) := height_draw.{u} _ _

lemma approaching_tendsto (a r : ℝ) :
    Tendsto (approaching.{u} a r) atTop (𝓝 (.seam a 0)) := by
  have ht : Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  have hp : Tendsto (fun n : ℕ => ((0 : ℝ), r / ((n : ℝ) + 1)))
      atTop (𝓝 (0, 0)) := tendsto_const_nhds.prodMk_nhds ht
  have hd := ((continuous_draw.{u} a).tendsto (0, 0)).comp hp
  have hzero : draw.{u} a (0, 0) = Surface.seam.{u} a 0 := by simp [draw]
  rw [hzero] at hd
  exact hd

def approachIn (a r : ℝ) (hr : r ≠ 0) (n : ℕ) : ↥overlap.{u} :=
  ⟨approaching.{u} a r n, by
    change height.{u} (approaching.{u} a r n) ≠ 0
    rw [approaching_height.{u}]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact div_ne_zero hr hn.ne'⟩

def jump (a : ℝ) (f : C(↥overlap.{u}, ℝ)) (n : ℕ) : ℝ :=
  f (approachIn.{u} a 1 one_ne_zero n) - f (approachIn.{u} a (-1) (neg_ne_zero.mpr one_ne_zero) n)

def restrictTo (U V : Opens Surface.{u}) (h : U ≤ V) : C(↥V, ℝ) → C(↥U, ℝ) :=
  fun f => f.comp ⟨Set.inclusion h, continuous_inclusion h⟩

lemma tendsto_restrict (a r : ℝ) (hr : r ≠ 0) {U : Opens Surface.{u}}
    (h : overlap.{u} ≤ U) (ha : Surface.seam.{u} a 0 ∈ U) (f : C(↥U, ℝ)) :
    Tendsto (fun n => restrictTo.{u} overlap.{u} U h f (approachIn.{u} a r hr n))
      atTop (𝓝 (f ⟨Surface.seam.{u} a 0, ha⟩)) := by
  apply (f.continuous.tendsto _).comp
  apply tendsto_subtype_rng.2
  exact approaching_tendsto.{u} a r

lemma jump_restrict (a : ℝ) {U : Opens Surface.{u}}
    (h : overlap.{u} ≤ U) (ha : Surface.seam.{u} a 0 ∈ U) (f : C(↥U, ℝ)) :
    Tendsto (jump.{u} a (restrictTo.{u} overlap.{u} U h f)) atTop (𝓝 0) := by
  unfold jump
  simpa only [sub_self] using
    (tendsto_restrict.{u} a 1 one_ne_zero h ha f).sub
      (tendsto_restrict.{u} a (-1) (neg_ne_zero.mpr one_ne_zero) h ha f)

def upperIndicator : C(↥overlap.{u}, ℝ) where
  toFun z := if 0 < height.{u} z.1 then 1 else 0
  continuous_toFun := by
    have hC : Continuous (fun z : ↥overlap.{u} => height.{u} z.1) :=
      continuous_height.comp continuous_subtype_val
    have h : IsClopen {z : ↥overlap.{u} | 0 < height.{u} z.1} := by
      refine ⟨?_, isOpen_lt continuous_const hC⟩
      have he : {z : ↥overlap.{u} | 0 < height.{u} z.1}ᶜ = {z | height.{u} z.1 < 0} := by
        ext z
        simp only [mem_compl_iff, mem_setOf_eq, not_lt]
        exact le_iff_lt_or_eq.trans (or_iff_left z.2)
      rw [← isOpen_compl_iff, he]
      exact isOpen_lt hC continuous_const
    exact continuous_if (by simp [h.frontier_eq]) continuous_const.continuousOn
      continuous_const.continuousOn

lemma upperIndicator_pos (a : ℝ) (n : ℕ) :
    upperIndicator.{u} (approachIn.{u} a 1 one_ne_zero n) = 1 := by
  change (if 0 < height.{u} (approaching.{u} a 1 n) then (1 : ℝ) else 0) = 1
  rw [approaching_height.{u}, if_pos (by positivity)]

lemma upperIndicator_neg (a : ℝ) (n : ℕ) :
    upperIndicator.{u} (approachIn.{u} a (-1) (neg_ne_zero.mpr one_ne_zero) n) = 0 := by
  change (if 0 < height.{u} (approaching.{u} a (-1) n) then (1 : ℝ) else 0) = 0
  rw [approaching_height.{u}, if_neg (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) (by positivity)))]

lemma obstruction :
    ∃ (A : Set ℝ), ¬ NormalSpace Surface.{u} ∧
      ¬ ∃ (fU : C(↥(withSeams.{u} A), ℝ)) (fV : C(↥(withSeams.{u} Aᶜ), ℝ)),
        ∀ z : ↥overlap.{u}, restrictTo.{u} overlap.{u} (withSeams.{u} A) (overlap_le.{u} A) fU z -
          restrictTo.{u} overlap.{u} (withSeams.{u} Aᶜ) (overlap_le.{u} Aᶜ) fV z = upperIndicator.{u} z := by
  obtain ⟨c, hc⟩ := overlap_index.{u}
  let A : Set ℝ := {a | ¬ Tendsto (jump.{u} a (c a)) atTop (𝓝 0)}
  refine ⟨A, ?_, ?_⟩
  · intro hnormal
    letI := hnormal
    have hdisj : Disjoint (seams.{u} A) (seams.{u} Aᶜ) := by
      apply Set.disjoint_left.2
      intro z hz hz'
      cases z with
      | interior => exact hz
      | seam => exact hz' hz
    obtain ⟨F, h0, h1, _⟩ :=
      exists_continuous_zero_one_of_isClosed (isClosed_seams.{u} A) (isClosed_seams.{u} Aᶜ) hdisj
    let f : C(↥overlap.{u}, ℝ) :=
      upperIndicator.{u} * F.comp ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨a, ha⟩ := hc f
    have ht : Tendsto (jump.{u} a (c a)) atTop (𝓝 (F (.seam a 0))) := by
      rw [ha]
      refine ((F.continuous.tendsto _).comp (approaching_tendsto.{u} a 1)).congr fun n => ?_
      change F (approaching.{u} a 1 n) =
        upperIndicator.{u} (approachIn.{u} a 1 one_ne_zero n) * F (approaching.{u} a 1 n) -
          upperIndicator.{u} (approachIn.{u} a (-1) (neg_ne_zero.mpr one_ne_zero) n) *
            F (approaching.{u} a (-1) n)
      rw [upperIndicator_pos.{u}, upperIndicator_neg.{u}, one_mul, zero_mul, sub_zero]
    by_cases hA : a ∈ A
    · have hv : F (.seam a 0) = 0 := h0 (show Surface.seam.{u} a 0 ∈ seams.{u} A from hA)
      rw [hv] at ht
      exact hA ht
    · have hz : Tendsto (jump.{u} a (c a)) atTop (𝓝 0) := not_not.mp hA
      have hv : F (.seam a 0) = 1 := h1 (show Surface.seam.{u} a 0 ∈ seams.{u} Aᶜ from hA)
      exact zero_ne_one ((tendsto_nhds_unique hz ht).trans hv)
  · rintro ⟨fU, fV, hUV⟩
    let f := restrictTo.{u} overlap.{u} (withSeams.{u} A) (overlap_le.{u} A) fU
    let g := restrictTo.{u} overlap.{u} (withSeams.{u} Aᶜ) (overlap_le.{u} Aᶜ) fV
    obtain ⟨a, ha⟩ := hc f
    by_cases hA : a ∈ A
    · apply hA
      rw [ha]
      exact jump_restrict.{u} a _ ((seam_mem.{u} a 0 A).2 hA) fU
    · have hz : Tendsto (jump.{u} a (c a)) atTop (𝓝 0) := not_not.mp hA
      have hg := jump_restrict.{u} a (overlap_le.{u} Aᶜ) ((seam_mem.{u} a 0 Aᶜ).2 hA) fV
      have ht : Tendsto (jump.{u} a (c a)) atTop (𝓝 1) := by
        rw [ha]
        have hh : Tendsto (fun n => jump.{u} a g n + 1) atTop (𝓝 1) := by
          simpa only [zero_add] using hg.add (tendsto_const_nhds (x := (1 : ℝ)))
        refine hh.congr fun n => ?_
        have hpos := hUV (approachIn.{u} a 1 one_ne_zero n)
        have hneg := hUV (approachIn.{u} a (-1) (neg_ne_zero.mpr one_ne_zero) n)
        rw [upperIndicator_pos.{u}] at hpos
        rw [upperIndicator_neg.{u}] at hneg
        change f (approachIn.{u} a 1 one_ne_zero n) - g (approachIn.{u} a 1 one_ne_zero n) = 1 at hpos
        change f (approachIn.{u} a (-1) (neg_ne_zero.mpr one_ne_zero) n) -
          g (approachIn.{u} a (-1) (neg_ne_zero.mpr one_ne_zero) n) = 0 at hneg
        change jump.{u} a g n + 1 = jump.{u} a f n
        unfold jump
        linarith
      exact zero_ne_one (tendsto_nhds_unique hz ht)

end Prufer

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace

namespace Prufer

variable {X : Type u} [TopologicalSpace X]

private abbrev site (X : Type u) [TopologicalSpace X] := Opens.grothendieckTopology X
private abbrev coeff (X : Type u) [TopologicalSpace X] :=
  OMA.S_mo_474618.continuousRealSheaf (TopCat.of X)

private def freeGen : Opens X ⥤ Sheaf (site X) AddCommGrpCat :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf (site X) _

private def degZero (U : Opens X) : (coeff X).H' 0 U ≃+ (coeff X).obj.obj (op U) := by
  let L := AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ
  let R := sheafificationAdjunction (site X) AddCommGrpCat
  let e := (L.comp R).homEquiv (yoneda.obj U) (coeff X)
  let ev : (((coeff X).H' 0 U : AddCommGrpCat) : Type u) ≃ _ :=
    (Ext.addEquiv₀ : Ext (freeGen.obj U) (coeff X) 0 ≃+ _).toEquiv.trans (e.trans yonedaEquiv)
  refine AddEquiv.mk' ev ?_
  intro p q
  let L' := R.homAddEquiv (yoneda.obj U ⋙ AddCommGrpCat.free) (coeff X)
  let b : Ext (freeGen.obj U) (coeff X) 0 ≃+
      (yoneda.obj U ⋙ AddCommGrpCat.free ⟶ (coeff X).obj) := Ext.addEquiv₀.trans L'
  let eval (α : yoneda.obj U ⋙ AddCommGrpCat.free ⟶ (coeff X).obj) :=
    α.app (op U) (FreeAbelianGroup.of (𝟙 U))
  exact congrArg eval (map_add b p q)

private lemma degZero_map {U V : Opens X} (f : U ⟶ V) (x : (coeff X).H' 0 V) :
    degZero U (((coeff X).cohomologyPresheaf 0).map f.op x) = (coeff X).obj.map f.op (degZero V x) := by
  let L := AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ
  let R := sheafificationAdjunction (site X) AddCommGrpCat
  have hm : (ConcreteCategory.hom (((coeff X).cohomologyPresheaf 0).map f.op)) x =
      (Ext.mk₀ (freeGen.map f)).comp x (zero_add 0) := rfl
  rw [hm]
  unfold degZero
  change yonedaEquiv ((L.comp R).homEquiv (yoneda.obj U) (coeff X)
    (Ext.addEquiv₀ ((Ext.mk₀ (freeGen.map f)).comp x (zero_add 0)))) = _
  have hx : Ext.addEquiv₀ ((Ext.mk₀ (freeGen.map f)).comp x (zero_add 0)) =
      freeGen.map f ≫ Ext.addEquiv₀ x := by
    apply (Ext.mk₀_bijective (freeGen.obj U) (coeff X)).injective
    simp only [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀]
    exact congrArg (fun y : (coeff X).H' 0 V =>
      (Ext.mk₀ (freeGen.map f)).comp y (zero_add 0)) (Ext.mk₀_addEquiv₀_apply x).symm
  refine (congrArg (fun g : freeGen.obj U ⟶ coeff X =>
    yonedaEquiv ((L.comp R).homEquiv (yoneda.obj U) (coeff X) g)) hx).trans ?_
  let F : ((Opens X)ᵒᵖ ⥤ Type u) ⥤ Sheaf (site X) AddCommGrpCat :=
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf (site X) _
  change yonedaEquiv ((L.comp R).homEquiv (yoneda.obj U) (coeff X)
    (F.map (yoneda.map f) ≫ Ext.addEquiv₀ x)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality
    ((L.comp R).homEquiv (yoneda.obj V) (coeff X) (Ext.addEquiv₀ x)) f).symm

private def topFreeIso : freeGen.obj (⊤ : Opens X) ≅
    (constantSheaf (site X) AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ)) := by
  let e : yoneda.obj (⊤ : Opens X) ≅ (Functor.const _).obj (PUnit : Type u) :=
    NatIso.ofComponents (fun U => by
      change (U.unop ⟶ (⊤ : Opens X)) ≅ (PUnit : Type u)
      letI : Unique (U.unop ⟶ (⊤ : Opens X)) :=
        ⟨⟨homOfLE le_top⟩, fun _ => Subsingleton.elim _ _⟩
      exact Equiv.toIso (Equiv.ofUnique _ _)) (by
      intro U V f
      ext x
      change PUnit.unit = PUnit.unit
      rfl)
  let e' : AddCommGrpCat.free.obj (PUnit : Type u) ≅ AddCommGrpCat.of (ULift ℤ) := by
    change AddCommGrpCat.of (FreeAbelianGroup PUnit) ≅ _
    exact (FreeAbelianGroup.equivFinsupp PUnit |>.trans
      ((Finsupp.uniqueAddEquiv PUnit.unit).trans AddEquiv.ulift.symm)).toAddCommGrpIso
  apply (presheafToSheaf (site X) AddCommGrpCat).mapIso
  exact (Functor.isoWhiskerRight e AddCommGrpCat.free).trans
    ((Functor.constComp _ _ _).trans ((Functor.const _).mapIso e'))

private lemma topDegOne (h : Subsingleton ((coeff X).H 1)) : Subsingleton ((coeff X).H' 1 (⊤ : Opens X)) := by
  letI := h
  let e := (extFunctor 1).mapIso (topFreeIso (X := X)).op
  let e' : (coeff X).H 1 ≃+ (coeff X).H' 1 (⊤ : Opens X) :=
    (e.app (coeff X)).addCommGroupIsoToAddEquiv
  exact e'.symm.injective.subsingleton

private lemma cover_difference (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (hH : Subsingleton ((coeff X).H 1))
    (g : C(↥(U ⊓ V), ℝ)) :
    ∃ (fU : C(↥U, ℝ)) (fV : C(↥V, ℝ)), ∀ (z : ↥(U ⊓ V)),
      fU ⟨z.1, z.2.1⟩ - fV ⟨z.1, z.2.2⟩ = g z := by
  let S := Opens.mayerVietorisSquare U V
  letI : Subsingleton ((coeff X).H' 1 S.X₄) := by
    change Subsingleton ((coeff X).H' 1 (U ⊔ V))
    rw [hUV]
    exact topDegOne hH
  let G : (coeff X).obj.obj (op S.X₁) :=
    TopCat.ofHom ((⟨Homeomorph.ulift.symm, Homeomorph.ulift.symm.continuous⟩ :
      C(ℝ, ULift ℝ)).comp g)
  let x : (coeff X).H' 0 S.X₁ := (degZero S.X₁).symm G
  let K := ShortComplex.mk (S.fromBiprod (coeff X) 0) (S.δ (coeff X) 0 1 rfl)
    (S.fromBiprod_δ (coeff X) 0 1 rfl)
  have hExact : K.Exact := (S.sequence_exact (coeff X) 0 1 rfl).exact 1
  obtain ⟨y, hy⟩ := ((ShortComplex.ab_exact_iff_function_exact K).1 hExact x).1 (Subsingleton.elim _ _)
  obtain ⟨⟨xU, xV⟩, rfl⟩ :=
    (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective y
  change S.fromBiprod (coeff X) 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨xU, xV⟩) = x at hy
  have he := congrArg (degZero S.X₁) hy
  rw [S.fromBiprod_biprodIsoProd_inv_apply, map_sub, degZero_map, degZero_map,
    AddEquiv.apply_symm_apply] at he
  let FU : C(↥U, ULift ℝ) := TopCat.Hom.hom (degZero U xU)
  let FV : C(↥V, ULift ℝ) := TopCat.Hom.hom (degZero V xV)
  refine ⟨(⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩ : C(ULift ℝ, ℝ)).comp FU, (⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩ : C(ULift ℝ, ℝ)).comp FV, ?_⟩
  intro z
  exact congrArg (fun (f : (coeff X).obj.obj (op S.X₁)) => (TopCat.Hom.hom f z).down) he

end Prufer

namespace Prufer

private lemma surface_counterexample :
    ¬ ParacompactSpace Surface.{u} ∧ ¬ Subsingleton ((coeff Surface.{u}).H 1) := by
  obtain ⟨A, hn, hdiff⟩ := obstruction.{u}
  refine ⟨?_, fun hH => ?_⟩
  · intro hp
    letI := hp
    exact hn inferInstance
  · let U := withSeams.{u} A
    let V := withSeams.{u} Aᶜ
    let g := restrictTo (U ⊓ V) overlap (le_of_eq (interWith.{u} A)) upperIndicator
    obtain ⟨fU, fV, hf⟩ := cover_difference U V (cover A) hH g
    apply hdiff
    refine ⟨fU, fV, fun z => ?_⟩
    exact hf ⟨z.1, overlap_le A z.2, overlap_le Aᶜ z.2⟩

end Prufer

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474618.main) := by
  intro h
  exact Prufer.surface_counterexample.2
    (h 2 Prufer.Surface Prufer.surface_counterexample.1 1 (by decide))
