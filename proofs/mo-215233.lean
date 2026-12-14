import OMAStatements.S_mo_215233

open Set Filter Topology

namespace OMA.CircleExample

universe u v

structure Total (B : Type) : Type u where
  base : B
  point : Circle

theorem total_eq {B : Type} {x y : Total.{u} B}
    (hb : x.base = y.base) (hc : x.point = y.point) : x = y := by
  cases x; cases y; cases hb; cases hc; rfl

def pack {B : Type} (z : B × Circle) : Total.{u} B := ⟨z.1, z.2⟩

def Large {B : Type} [TopologicalSpace B] [Zero B] (U : Set (Total.{u} B)) : Prop :=
  ∃ (W S : Set B), IsOpen W ∧ 0 ∈ W ∧ S.Countable ∧
    ∀ b ∈ W \ S, ∀ c : Circle, Total.mk b c ∈ U

-- At the central fiber, every open neighborhood contains whole nearby fibers
-- with at most countably many exceptions.
instance {B : Type} [TopologicalSpace B] [Zero B] : TopologicalSpace (Total.{u} B) where
  IsOpen U := IsOpen (pack ⁻¹' U) ∧ ((∃ c : Circle, Total.mk 0 c ∈ U) → Large U)
  isOpen_univ := by
    refine ⟨by simp, fun _ => ⟨univ, ∅, isOpen_univ, mem_univ _, countable_empty, ?_⟩⟩
    simp
  isOpen_inter := by
    intro U V hU hV
    refine ⟨hU.1.inter hV.1, ?_⟩
    rintro ⟨c, hcU, hcV⟩
    obtain ⟨W, S, hW, h0W, hS, hUS⟩ := hU.2 ⟨c, hcU⟩
    obtain ⟨X, T, hX, h0X, hT, hVT⟩ := hV.2 ⟨c, hcV⟩
    refine ⟨W ∩ X, S ∪ T, hW.inter hX, ⟨h0W, h0X⟩, hS.union hT, ?_⟩
    intro b hb d
    exact ⟨hUS b ⟨hb.1.1, fun h => hb.2 (Or.inl h)⟩ d,
      hVT b ⟨hb.1.2, fun h => hb.2 (Or.inr h)⟩ d⟩
  isOpen_sUnion := by
    intro A hA
    refine ⟨by rw [preimage_sUnion]; exact isOpen_iUnion (fun U => isOpen_iUnion (fun hU => (hA U hU).1)), ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨U, hU, hcU⟩ := mem_sUnion.mp hc
    obtain ⟨W, S, hW, h0W, hS, hUS⟩ := (hA U hU).2 ⟨c, hcU⟩
    exact ⟨W, S, hW, h0W, hS, fun b hb d => mem_sUnion.mpr ⟨U, hU, hUS b hb d⟩⟩

section
variable {B : Type} [TopologicalSpace B] [Zero B]

theorem continuous_pack : Continuous (pack (B := B) : B × Circle → Total.{u} B) :=
  continuous_def.mpr fun _ h => h.1

theorem continuous_base : Continuous (Total.base : Total.{u} B → B) :=
  continuous_def.mpr fun W hW =>
    ⟨continuous_fst.isOpen_preimage W hW, fun ⟨_c, hc⟩ =>
      ⟨W, ∅, hW, hc, countable_empty, fun _b hb _d => hb.1⟩⟩

def enlarge (V : Set (B × Circle)) (K : Set B) : Set (Total.{u} B) :=
  {z | (z.base, z.point) ∈ V ∨ z.base ∉ K}

theorem open_enlarge {V : Set (B × Circle)} {K : Set B}
    (hV : IsOpen V) (hK : IsClosed K) (hC : K.Countable) : IsOpen (enlarge.{u} V K) := by
  refine ⟨hV.union (continuous_fst.isOpen_preimage _ hK.isOpen_compl), ?_⟩
  exact fun _ => ⟨univ, K, isOpen_univ, mem_univ _, hC, fun b hb c => Or.inr hb.2⟩

variable [T2Space B]

-- The bases of a convergent sequence and its limit fit in the exceptional set.
theorem continuous_coordinates {X : Type} [TopologicalSpace X] [SequentialSpace X]
    {f : X → Total.{u} B} (hf : Continuous f) : Continuous (fun x => ((f x).base, (f x).point)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a x ha
  have ht : Tendsto (fun n => f (a n)) atTop (𝓝 (f x)) := (hf.tendsto x).comp ha
  let g : ℕ → B := fun n => (f (a n)).base
  have hg : Tendsto g atTop (𝓝 (f x).base) := (continuous_base.tendsto (f x)).comp ht
  let K : Set B := insert (f x).base (range g)
  have hK : IsClosed K := hg.isCompact_insert_range.isClosed
  have hC : K.Countable := (countable_range g).insert _
  apply tendsto_nhds.mpr
  intro V hV hx
  have h := ht.eventually_mem ((open_enlarge hV hK hC).mem_nhds (show f x ∈ enlarge V K from Or.inl hx))
  filter_upwards [h] with n hn
  have hmem : (f (a n)).base ∈ K := mem_insert_of_mem _ (mem_range_self (f := g) n)
  exact hn.resolve_right (fun hnot => hnot hmem)

variable {D : Type v} [TopologicalSpace D]

def projection (k : B ≃ₜ D) : C(Total.{u} B, D) :=
  ⟨k ∘ Total.base, k.continuous.comp continuous_base⟩

theorem diskSeq (n : ℕ) : SequentialSpace ↥(TopCat.disk.{0} n) := by
  unfold TopCat.disk
  infer_instance

theorem serre (k : B ≃ₜ D) : OMA.S_mo_215233.IsSerreFibration (projection.{u} k) := by
  intro n f H h
  let _ := diskSeq n
  have hc := continuous_coordinates f.continuous
  refine ⟨⟨fun z => ⟨k.symm (H z), (f z.1).point⟩,
    continuous_pack.comp ((k.symm.continuous.comp H.continuous).prodMk (continuous_snd.comp (hc.comp continuous_fst)))⟩, ?_, ?_⟩
  · intro x
    change Total.mk (k.symm (H (x, 0))) (f x).point = f x
    refine total_eq ?_ rfl
    change k.symm (H (x, 0)) = (f x).base
    rw [← h x]
    exact k.symm_apply_apply _
  · intro z
    exact k.apply_symm_apply _

theorem fibers (k : B ≃ₜ D) (b : D) : Nonempty ({z : Total.{u} B // projection k z = b} ≃ₜ Circle) := by
  let j : Circle → {z : Total.{u} B // projection k z = b} := fun c => ⟨⟨k.symm b, c⟩, k.apply_symm_apply _⟩
  have hb (z : {z : Total.{u} B // projection k z = b}) : z.val.base = k.symm b :=
    k.injective (z.property.trans (k.apply_symm_apply b).symm)
  refine ⟨{ toFun := fun z => z.val.point
            invFun := j
            left_inv := ?_
            right_inv := fun c => rfl
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · intro z
    exact Subtype.ext (total_eq (hb z).symm rfl)
  · apply continuous_def.mpr
    intro V hV
    let U := enlarge (Prod.snd ⁻¹' V) {k.symm b}
    have hU : IsOpen U := open_enlarge (continuous_snd.isOpen_preimage _ hV) isClosed_singleton (countable_singleton _)
    convert continuous_subtype_val.isOpen_preimage U hU using 1
    ext z
    change z.val.point ∈ V ↔ z.val.point ∈ V ∨ z.val.base ∉ ({k.symm b} : Set B)
    simp [hb z]
  · exact (continuous_pack.comp (continuous_const.prodMk continuous_id)).subtype_mk _

end

section
variable {B : Type} [TopologicalSpace B] [Zero B] {D : Type v} [TopologicalSpace D]

theorem no_triv (hB : ∀ W : Set B, IsOpen W → 0 ∈ W → ¬ W.Countable) (k : B ≃ₜ D)
    (e : Bundle.Trivialization Circle (projection k : Total.{u} B → D))
    (he : k 0 ∈ e.baseSet) : False := by
  let x : Total.{u} B := ⟨0, 1⟩
  have hx : x ∈ e.source := e.mem_source.mpr he
  let d := -(e x).2
  have hd : d ≠ (e x).2 := Circle.neg_ne_self _
  let V : Set (D × Circle) := Prod.snd ⁻¹' ({d}ᶜ : Set Circle)
  let U : Set (Total.{u} B) := e.source ∩ e ⁻¹' V
  have hV : IsOpen V := continuous_snd.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hU : IsOpen U := by
    let e' : OpenPartialHomeomorph (Total.{u} B) (D × Circle) := e.toOpenPartialHomeomorph
    change IsOpen (e'.source ∩ e' ⁻¹' V)
    exact e'.continuousOn.isOpen_inter_preimage e'.open_source hV
  have hxU : x ∈ U := ⟨hx, hd.symm⟩
  have hLarge : Large U := hU.2 ⟨1, hxU⟩
  obtain ⟨W, S, hW, h0W, hS, hfull⟩ := hLarge
  have hNot := hB (W ∩ k ⁻¹' e.baseSet) (hW.inter (k.continuous.isOpen_preimage _ e.open_baseSet)) ⟨h0W, he⟩
  have hns : ∃ b ∈ W ∩ k ⁻¹' e.baseSet, b ∉ S := by
    by_contra hh
    apply hNot
    apply hS.mono
    intro b hb
    by_contra hbS
    exact hh ⟨b, hb, hbS⟩
  obtain ⟨b, hb, hbS⟩ := hns
  let y := e.toOpenPartialHomeomorph.symm (k b, d)
  have hy : k y.base = k b := e.proj_symm_apply' hb.2
  have hy' : e y = (k b,d) := e.apply_symm_apply' hb.2
  have hyU : y ∈ U := by
    have hyy : y = ⟨b, y.point⟩ := total_eq (k.injective hy) rfl
    exact hyy ▸ hfull b ⟨hb.1, hbS⟩ y.point
  have hne : (e y).2 ≠ d := hyU.2
  exact hne (congrArg Prod.snd hy')

end

abbrev Base := ↥(Icc (-1 : ℝ) 1)
instance : Zero Base := ⟨⟨0, by norm_num [mem_Icc]⟩⟩

theorem base_large (W : Set Base) (hW : IsOpen W) (h0 : 0 ∈ W) : ¬ W.Countable := by
  let f := projIcc (-1 : ℝ) 1 (by norm_num)
  have hf : Continuous f := continuous_projIcc
  have hz : f 0 = (0 : Base) := projIcc_of_mem _ (by norm_num [mem_Icc])
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hf.isOpen_preimage W hW) 0 (by simpa [hz] using h0)
  let s := min r 1
  have hs : 0 < s := lt_min hr zero_lt_one
  intro hC
  have hI : Ioo (0 : ℝ) s ⊆ Subtype.val '' W := by
    intro x hx
    have hmem : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], (hx.2.trans_le (min_le_right _ _)).le⟩
    refine ⟨f x, hsub ?_, congrArg Subtype.val (projIcc_of_mem _ hmem)⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2.trans_le (min_le_left r 1)
  exact (not_le_of_gt hs) (Cardinal.Real.Ioo_countable_iff.mp ((hC.image Subtype.val).mono hI))

def Cell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => Empty

def endpoint (b : Bool) : Base :=
  ⟨if b then 1 else -1, by cases b <;> norm_num [mem_Icc]⟩

noncomputable def clamp : ℝ → Base := projIcc (-1 : ℝ) 1 (by norm_num)

theorem dist_one (x : Fin 1 → ℝ) : dist x 0 = |x 0| := by
  have hx : x = Function.const (Fin 1) (x 0) := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  conv_lhs => rw [hx]
  exact (dist_pi_const (β := Fin 1) (x 0) 0).trans (by simp)

noncomputable def edge : PartialEquiv (Fin 1 → ℝ) Base where
  toFun x := clamp (x 0)
  invFun b _ := b.val
  source := Metric.ball 0 1
  target := {b | b.val ∈ Ioo (-1 : ℝ) 1}
  map_source' := by
    intro x hx
    have h : |x 0| < 1 := by simpa only [Metric.mem_ball, dist_one] using hx
    rw [abs_lt] at h
    change (clamp (x 0)).val ∈ Ioo (-1 : ℝ) 1
    rw [clamp, projIcc_of_mem _ ⟨h.1.le, h.2.le⟩]
    exact h
  map_target' := by
    intro b hb
    change -1 < b.val ∧ b.val < 1 at hb
    simpa only [Metric.mem_ball, dist_one, abs_lt] using hb
  left_inv' := by
    intro x hx
    funext i
    have h : |x 0| < 1 := by simpa only [Metric.mem_ball, dist_one] using hx
    rw [abs_lt] at h
    change (clamp (x 0)).val = x i
    rw [clamp, projIcc_of_mem _ ⟨h.1.le, h.2.le⟩, show i = 0 from Subsingleton.elim _ _]
  right_inv' := by
    intro b _
    exact projIcc_of_mem _ b.property

noncomputable def characteristic : (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) Base
  | 0, i => {
      toFun := fun _ => endpoint i
      invFun := fun _ => 0
      source := Metric.ball 0 1
      target := {endpoint i}
      map_source' := by simp
      map_target' := by simp
      left_inv' := fun _ _ => Subsingleton.elim _ _
      right_inv' := fun _ h => (mem_singleton_iff.mp h).symm }
  | 1, _ => edge
  | _ + 2, i => nomatch i

noncomputable def liftChar (n : ℕ) (i : ULift.{v} (Cell n)) : PartialEquiv (Fin n → ℝ) (ULift.{v} Base) :=
  (characteristic n i.down).transEquiv Equiv.ulift.symm

theorem open_zero (i : ULift.{v} (Cell 0)) : (liftChar 0 i) '' Metric.ball 0 1 = {ULift.up (endpoint i.down)} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_singleton _
  · intro hz
    exact ⟨0, by simp, (mem_singleton_iff.mp hz).symm⟩

theorem open_one (i : ULift.{v} (Cell 1)) : (liftChar 1 i) '' Metric.ball 0 1 = ULift.down ⁻¹' edge.target := by
  exact (liftChar 1 i).image_source_eq_target

-- The closed interval has two vertices and one edge.
noncomputable instance : CWComplex (univ : Set (ULift.{v} Base)) := by
  refine CWComplex.mkFinite univ (fun n => ULift.{v} (Cell n)) liftChar ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    rcases n with (_ | _ | n)
    · omega
    · omega
    · exact inferInstanceAs (IsEmpty (ULift Empty))
  · intro n
    rcases n with (_ | _ | n)
    · exact inferInstanceAs (Finite (ULift Bool))
    · exact inferInstanceAs (Finite (ULift Unit))
    · exact inferInstanceAs (Finite (ULift Empty))
  · rintro (_ | _ | n) i
    · rfl
    · rfl
    · exact i.down.elim
  · rintro (_ | _ | n) i
    · change ContinuousOn (fun _ : Fin 0 → ℝ => (ULift.up (endpoint i.down) : ULift.{v} Base)) _
      exact continuousOn_const
    · change ContinuousOn (fun x : Fin 1 → ℝ => (ULift.up (clamp (x 0)) : ULift.{v} Base)) _
      have hu : Continuous (ULift.up : Base → ULift.{v} Base) := continuous_uliftUp
      have hc : Continuous clamp := continuous_projIcc
      exact (hu.comp (hc.comp (continuous_apply (0 : Fin 1)))).continuousOn
    · exact i.down.elim
  · rintro (_ | _ | n) i
    · change ContinuousOn (fun _ : ULift.{v} Base => (0 : Fin 0 → ℝ)) _
      exact continuousOn_const
    · change ContinuousOn (fun b : ULift.{v} Base => fun _ : Fin 1 => b.down.val) _
      have hd : Continuous (ULift.down : ULift.{v} Base → Base) := continuous_uliftDown
      have hv : Continuous (Subtype.val : Base → ℝ) := continuous_subtype_val
      have hc : Continuous (fun b : ULift.{v} Base => fun _ : Fin 1 => b.down.val) :=
        continuous_pi (fun _ => hv.comp hd)
      exact hc.continuousOn
    · exact i.down.elim
  · intro a _ b _ h
    change Disjoint ((liftChar a.1 a.2) '' Metric.ball 0 1) ((liftChar b.1 b.2) '' Metric.ball 0 1)
    rcases a with ⟨(_ | _ | n), ⟨i⟩⟩ <;> rcases b with ⟨(_ | _ | m), ⟨j⟩⟩
    · rw [open_zero, open_zero, disjoint_singleton]
      cases i <;> cases j <;> first | exact (h rfl).elim | norm_num [endpoint]
    · rw [open_zero, open_one, disjoint_singleton_left]
      cases i <;> simp [endpoint, edge]
    · exact j.elim
    · rw [open_one, open_zero, disjoint_singleton_right]
      cases j <;> simp [endpoint, edge]
    · exact (h (by first | rfl | (cases i; cases j; rfl))).elim
    · exact j.elim
    · exact i.elim
    · exact i.elim
    · exact i.elim
  · rintro (_ | _ | n) i x hx
    · have hx0 : x = 0 := Subsingleton.elim _ _
      subst x
      have hh : dist (0 : Fin 0 → ℝ) 0 = 1 := hx
      simp at hh
    · change dist x 0 = 1 at hx
      rw [dist_one] at hx
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with h | h
      · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨⟨true⟩, 0, by simp, ?_⟩⟩⟩
        apply congrArg ULift.up
        change endpoint true = clamp (x 0)
        simp [clamp, h, endpoint]
      · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨⟨false⟩, 0, by simp, ?_⟩⟩⟩
        apply congrArg ULift.up
        change endpoint false = clamp (x 0)
        simp [clamp, h, endpoint]
    · exact i.down.elim
  · apply eq_univ_of_forall
    rintro ⟨x⟩
    refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨⟨()⟩, Function.const _ x.val, ?_, ?_⟩⟩
    · simpa only [Metric.mem_closedBall, dist_one, Function.const_apply, abs_le, mem_Icc] using x.property
    · exact congrArg ULift.up (projIcc_of_mem (by norm_num) x.property)

end OMA.CircleExample

open OMA.CircleExample in
theorem OMA.solution : type_of% @OMA.S_mo_215233.main := by
  intro h
  obtain ⟨e, he⟩ := h (Total Base) (ULift Base) (projection Homeomorph.ulift.symm)
    (serre Homeomorph.ulift.symm) (fibers Homeomorph.ulift.symm) (ULift.up (0 : Base))
  exact no_triv base_large Homeomorph.ulift.symm e he