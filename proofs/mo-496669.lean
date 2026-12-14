import OMAStatements.S_mo_496669
open OMA.S_mo_496669
open Set Topology Filter Metric TopologicalSpace

namespace MC496669

abbrev E := Fin 2 → ℝ
abbrev J := Icc (-1 : ℝ) 1
abbrev D := closedBall (0 : E) 1
abbrev O : Set E := {x | ‖x‖ < 1}

lemma Oball : O = ball (0 : E) 1 := by ext x; simp [O, mem_ball, dist_zero_right]
abbrev X := J ⊕ (ℕ × ℕ × O)

noncomputable def s (n : ℕ) : ℝ := -1 + ((n : ℝ) + 1)⁻¹

noncomputable def p (n : ℕ) : J := ⟨s n, by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  change -1 ≤ s n ∧ s n ≤ 1
  unfold s
  exact ⟨by linarith [inv_pos.mpr h], by linarith⟩⟩

def v (b : Bool) : J := if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

noncomputable def q (n k : ℕ) (u : E) : X := by
  classical
  exact if h : ‖u‖ < 1 then Sum.inr (n,k,⟨u,h⟩) else Sum.inl (p n)

noncomputable def Q : J ⊕ (Σ _ : ℕ × ℕ, D) → X
  | .inl x => .inl x
  | .inr ⟨(n,k),u⟩ => q n k u

noncomputable local instance xtop : TopologicalSpace X := TopologicalSpace.coinduced Q inferInstance

lemma op (U : Set X) :
    IsOpen U ↔ IsOpen (Sum.inl ⁻¹' U : Set J) ∧
      ∀ n k, IsOpen ((fun u : D => q n k u) ⁻¹' U) := by
  change IsOpen (Q ⁻¹' U) ↔ _
  rw [isOpen_sum_iff, isOpen_sigma_iff]
  exact ⟨fun h => ⟨h.1, fun n k => h.2 (n,k)⟩,
    fun h => ⟨h.1, fun i => h.2 i.1 i.2⟩⟩

lemma cl (U : Set X) :
    IsClosed U ↔ IsClosed (Sum.inl ⁻¹' U : Set J) ∧
      ∀ n k, IsClosed ((fun u : D => q n k u) ⁻¹' U) := by
  simp only [← isOpen_compl_iff, op, preimage_compl]

lemma ci : Continuous (Sum.inl : J → X) := by
  rw [continuous_def]
  exact fun U h => ((op U).1 h).1

lemma cq (n k : ℕ) : Continuous (fun u : D => q n k u) := by
  rw [continuous_def]
  exact fun U h => ((op U).1 h).2 n k

noncomputable def pr : X → J
  | .inl x => x
  | .inr (n,_,_) => p n

lemma cpr : Continuous pr := by
  rw [continuous_def]
  intro U hU
  apply (op _).2
  refine ⟨hU, fun n k => ?_⟩
  have hh : (fun u : D => pr (q n k u)) = fun _ => p n := by
    funext u
    unfold q
    split <;> rfl
  change IsOpen ((fun u : D => pr (q n k u)) ⁻¹' U)
  rw [hh]
  exact continuous_const.isOpen_preimage _ hU

def emb (n k : ℕ) (u : O) : X := Sum.inr (n,k,u)

lemma emb_open (n k : ℕ) : IsOpenMap (emb n k) := by
  intro U hU
  apply (op _).2
  refine ⟨?_, fun m j => ?_⟩
  · convert isOpen_empty (X := J) using 1
    ext x
    simp [emb]
  · have hh : ∃ V : Set E, IsOpen V ∧ Subtype.val ⁻¹' V = U :=
      isOpen_induced_iff.mp hU
    obtain ⟨V,hV,rfl⟩ := hh
    by_cases h : (m,j) = (n,k)
    · cases Prod.mk.inj h with
      | intro h₁ h₂ =>
        subst m
        subst j
        convert ((by rw [Oball]; exact isOpen_ball : IsOpen O).inter hV).preimage (continuous_subtype_val : Continuous (Subtype.val : D → E)) using 1
        ext u
        by_cases hu : (u : E) ∈ O <;> simp [q, emb, show ‖(u : E)‖ < 1 ↔ (u : E) ∈ O by rfl, hu]
    · convert isOpen_empty (X := D) using 1
      ext u
      by_cases hu : (u : E) ∈ O
      · simp [q, emb, show ‖(u : E)‖ < 1 ↔ (u : E) ∈ O by rfl, hu]
        grind
      · simp [q, emb, show ‖(u : E)‖ < 1 ↔ (u : E) ∈ O by rfl, hu]

lemma emb_cont (n k : ℕ) : Continuous (emb n k) := by
  have hh : emb n k = (fun u : D => q n k u) ∘
      (fun u : O => (⟨u.val, ball_subset_closedBall (Oball ▸ u.property)⟩ : D)) := by
    funext u
    change emb n k u = q n k u
    unfold q
    rw [dif_pos (show ‖(u : E)‖ < 1 from u.property)]
    rfl
  rw [hh]
  exact (cq n k).comp (continuous_subtype_val.subtype_mk _)

lemma emb_inj (n k : ℕ) : Function.Injective (emb n k) := by
  intro a b h
  simpa [emb] using h

lemma emb_iso (n k : ℕ) : IsOpenEmbedding (emb n k) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (emb_cont n k) (emb_inj n k) (emb_open n k)

lemma sheet_closed (n k : ℕ) {S : Set E} (hc : IsClosed S) (hs : S ⊆ O) :
    IsClosed (emb n k '' (Subtype.val ⁻¹' S : Set O)) := by
  apply (cl _).2
  constructor
  · convert isClosed_empty (X := J) using 1
    ext x
    simp [emb]
  · intro m j
    by_cases h : (m,j) = (n,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      convert hc.preimage (continuous_subtype_val : Continuous (Subtype.val : D → E)) using 1
      ext w
      by_cases hw : ‖(w : E)‖ < 1
      · simp only [mem_preimage, q, dif_pos hw, mem_image, emb, Sum.inr.injEq, Prod.mk.injEq,
          true_and]
        exact ⟨fun ⟨a,ha,he⟩ => by subst a; exact ha, fun ha => ⟨⟨w,hw⟩,ha,rfl⟩⟩
      · simp only [mem_preimage, q, dif_neg hw, mem_image, emb, reduceCtorEq, and_false,
          exists_false, false_iff]
        exact fun h => hw (hs h)
    · convert isClosed_empty (X := D) using 1
      ext w
      by_cases hw : ‖(w : E)‖ < 1
      · simp only [mem_preimage, q, dif_pos hw, mem_image, emb, Sum.inr.injEq, Prod.mk.injEq,
          mem_empty_iff_false]
        grind
      · simp [q, emb, hw]

lemma t2 : T2Space X := by
  apply t2Space_iff_nhds.2
  intro x y hxy
  have aux : ∀ (n k : ℕ) (u : O) (z : X), emb n k u ≠ z →
      ∃ U ∈ 𝓝 (emb n k u), ∃ V ∈ 𝓝 z, Disjoint U V := by
    intro n k u z hne
    by_cases hz : z ∈ range (emb n k)
    · obtain ⟨w,rfl⟩ := hz
      have h' : u ≠ w := fun e => hne (congrArg _ e)
      obtain ⟨U,hU,V,hV,hUV⟩ := t2Space_iff_nhds.mp (inferInstance : T2Space O) h'
      refine ⟨_, (emb_open n k).image_mem_nhds hU, _, (emb_open n k).image_mem_nhds hV, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hab⟩
      have hh := emb_inj n k hab
      subst b
      exact Set.disjoint_left.mp hUV ha hb
    · let r : ℝ := (1-‖(u : E)‖)/2
      have hu : ‖(u : E)‖ < 1 := u.property
      have hs : closedBall (u : E) r ⊆ O := by
        intro w hw
        change ‖w‖ < 1
        rw [mem_closedBall, dist_eq_norm] at hw
        have h' := norm_add_le (w - (u : E)) (u : E)
        rw [sub_add_cancel] at h'
        dsimp [r] at hw
        linarith
      let S : Set X := emb n k '' (Subtype.val ⁻¹' closedBall (u : E) r : Set O)
      refine ⟨S, ?_, Sᶜ, (sheet_closed n k isClosed_closedBall hs).isOpen_compl.mem_nhds
        (fun h => hz (image_subset_range _ _ h)), disjoint_compl_right⟩
      exact mem_of_superset ((emb_open n k).image_mem_nhds
        ((isOpen_ball.preimage continuous_subtype_val).mem_nhds
          (show (u : E) ∈ ball (u : E) r from mem_ball_self (by dsimp [r]; linarith))))
        (image_mono (preimage_mono ball_subset_closedBall))
  cases x with
  | inr x => exact aux x.1 x.2.1 x.2.2 y hxy
  | inl a =>
    cases y with
    | inl b =>
      have h : a ≠ b := fun e => hxy (congrArg Sum.inl e)
      obtain ⟨U,hU,V,hV,hd⟩ := t2Space_iff_nhds.mp (inferInstance : T2Space J) h
      exact ⟨_, cpr.continuousAt hU, _, cpr.continuousAt hV, hd.preimage pr⟩
    | inr b =>
      obtain ⟨U,hU,V,hV,hd⟩ := aux b.1 b.2.1 b.2.2 (Sum.inl a) hxy.symm
      exact ⟨V,hV,U,hU,hd.symm⟩

noncomputable local instance : T2Space X := t2
 
def cells : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => ℕ × ℕ
  | _+3 => Empty

def clampJ (x : ℝ) : J := ⟨max (-1) (min 1 x), by constructor <;> simp⟩

lemma clamp_eq {x : ℝ} (h : x ∈ J) : (clampJ x : ℝ) = x := by
  exact (congrArg (max (-1)) (min_eq_right h.2)).trans (max_eq_right h.1)

lemma normOne (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton]
  exact Real.norm_eq_abs _

noncomputable def m : (n : ℕ) → cells n → PartialEquiv (Fin n → ℝ) X
  | 0,b => {
    toFun := fun _ => Sum.inl (v b)
    invFun := fun _ => 0
    source := ball 0 1
    target := {Sum.inl (v b)}
    map_source' := by simp
    map_target' := by simp
    left_inv' := fun _ _ => Subsingleton.elim _ _
    right_inv' := by simp }
  | 1,_ => {
    toFun := fun x => Sum.inl (clampJ (x 0))
    invFun := fun z _ => (pr z).val
    source := ball 0 1
    target := Sum.inl '' {x : J | x.val ∈ Ioo (-1 : ℝ) 1}
    map_source' := by
      intro x hx
      have h : |x 0| < 1 := by simpa [mem_ball, dist_zero_right, normOne] using hx
      have hh := abs_lt.mp h
      refine ⟨_, ?_, rfl⟩
      change -1 < (clampJ (x 0)).val ∧ (clampJ (x 0)).val < 1
      rwa [clamp_eq ⟨hh.1.le, hh.2.le⟩]
    map_target' := by
      rintro _ ⟨x,hx,rfl⟩
      change (fun _ : Fin 1 => x.val) ∈ ball 0 1
      rwa [mem_ball, dist_zero_right, normOne, abs_lt]
    left_inv' := by
      intro x hx
      have h : -1 < x 0 ∧ x 0 < 1 := abs_lt.mp (by simpa [mem_ball, dist_zero_right, normOne] using hx)
      funext i
      fin_cases i
      exact clamp_eq ⟨h.1.le,h.2.le⟩
    right_inv' := by
      rintro _ ⟨x,hx,rfl⟩
      exact congrArg Sum.inl (Subtype.ext (clamp_eq x.property)) }
  | 2,i => {
    toFun := q i.1 i.2
    invFun := fun x => match x with | .inl _ => 0 | .inr z => z.2.2.val
    source := ball 0 1
    target := range (emb i.1 i.2)
    map_source' := fun u hu => ⟨⟨u,Oball.symm ▸ hu⟩, by simp only [q, emb, dif_pos (show ‖u‖ < 1 by simpa [mem_ball, dist_zero_right] using hu)]⟩
    map_target' := by rintro _ ⟨u,rfl⟩; exact Oball ▸ u.property
    left_inv' := by intro u hu; simp only [q, dif_pos (show ‖u‖ < 1 by simpa [mem_ball, dist_zero_right] using hu)]
    right_inv' := by
      rintro _ ⟨u,rfl⟩
      change q i.1 i.2 u = emb i.1 i.2 u
      unfold q
      rw [dif_pos (show ‖(u : E)‖ < 1 from u.property)]
      rfl }
  | _+3,i => i.elim

lemma cellOne (x : J) : Sum.inl x ∈ m 1 () '' closedBall 0 1 := by
  refine ⟨fun _ => x.val, ?_, congrArg Sum.inl (Subtype.ext (clamp_eq x.property))⟩
  rw [mem_closedBall, dist_zero_right, normOne, abs_le]
  exact x.property

lemma cellTwo (n k : ℕ) : m 2 (n,k) '' closedBall 0 1 =
    range (fun u : D => q n k u) := by
  ext z
  exact ⟨fun ⟨u,hu,h⟩ => ⟨⟨u,hu⟩,h⟩, fun ⟨u,h⟩ => ⟨u,u.property,h⟩⟩

noncomputable def cw : CWComplex (univ : Set X) where
  cell := cells
  map := m
  source_eq := by
    intro n i
    rcases n with _|_|_|n <;> first | rfl | exact i.elim
  continuousOn := by
    intro n i
    rcases n with _|_|_|n
    · exact continuous_const.continuousOn
    · apply Continuous.continuousOn
      exact ci.comp (((continuous_const.max (continuous_const.min (continuous_apply 0)))).subtype_mk _)
    · exact continuousOn_iff_continuous_restrict.2 (cq i.1 i.2)
    · exact i.elim
  continuousOn_symm := by
    intro n i
    rcases n with _|_|_|n
    · exact continuous_const.continuousOn
    · exact (continuous_pi fun _ => continuous_subtype_val.comp cpr).continuousOn
    · apply continuousOn_iff_continuous_restrict.2
      let e := (emb_iso i.1 i.2).toHomeomorph
      have hh : ((m 2 i).target.domRestrict (m 2 i).symm) = Subtype.val ∘ e.symm := by
        funext z
        have h := congrArg Subtype.val (e.apply_symm_apply z)
        change emb i.1 i.2 (e.symm z) = z.val at h
        change (m 2 i).symm z.val = _
        rw [← h]
        rfl
      rw [hh]
      exact (continuous_subtype_val : Continuous (Subtype.val : O → E)).comp e.symm.continuous
    · exact i.elim
  pairwiseDisjoint' := by
    intro a _ b _ hab
    obtain ⟨n,i⟩ := a
    obtain ⟨l,j⟩ := b
    change Disjoint (m n i '' ball 0 1) (m l j '' ball 0 1)
    rw [Set.disjoint_left]
    rintro z ⟨u,hu,rfl⟩ ⟨w,hw,he⟩
    rcases n with _|_|_|n <;> rcases l with _|_|_|l
    all_goals try exact i.elim
    all_goals try exact j.elim
    all_goals try simp only [mem_ball, dist_zero_right] at hu
    all_goals try simp only [mem_ball, dist_zero_right] at hw
    all_goals simp only [m, PartialEquiv.coe_mk, q, dif_pos hu, dif_pos hw, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at he
    · cases i <;> cases j <;> first | exact hab rfl | exact (by
        have hh := congrArg Subtype.val he
        norm_num [v] at hh)
    · have h : |w 0| < 1 := by rwa [normOne] at hw
      have hh := congrArg Subtype.val he
      rw [clamp_eq ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩] at hh
      cases i <;> simp [v] at hh <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
    · have h : |u 0| < 1 := by rwa [normOne] at hu
      have hh := congrArg Subtype.val he
      rw [clamp_eq ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩] at hh
      cases j <;> simp [v] at hh <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
    · cases i; cases j; exact hab rfl
    · exact hab (by cases i; cases j; simp_all)
  mapsTo' := by
    classical
    intro n i
    rcases n with _|_|_|n
    · refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      simp [sphere_eq_empty_of_subsingleton] at hx
    · refine ⟨fun m => match m with | 0 => (Finset.univ : Finset Bool) | _+1 => ∅, ?_⟩
      intro x hx
      have h : |x 0| = 1 := by simpa [dist_zero_right, normOne] using hx
      have h' : x 0 = -1 ∨ x 0 = 1 := by
        rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at h
        tauto
      rcases h' with h' | h'
      · refine mem_iUnion.2 ⟨0,mem_iUnion.2 ⟨by decide,mem_iUnion.2 ⟨false,mem_iUnion.2 ⟨@Finset.mem_univ Bool _ false,?_⟩⟩⟩⟩
        exact ⟨0, by simp, by simp [m,v,clampJ,h']⟩
      · refine mem_iUnion.2 ⟨0,mem_iUnion.2 ⟨by decide,mem_iUnion.2 ⟨true,mem_iUnion.2 ⟨@Finset.mem_univ Bool _ true,?_⟩⟩⟩⟩
        exact ⟨0, by simp, by simp [m,v,clampJ,h']⟩
    · refine ⟨fun m => match m with | 1 => (Finset.univ : Finset Unit) | _ => ∅, ?_⟩
      intro x hx
      have h : ¬ ‖x‖ < 1 := by
        have h' : ‖x‖ = 1 := by simpa [dist_zero_right] using hx
        rw [h']; exact lt_irrefl _
      refine mem_iUnion.2 ⟨1,mem_iUnion.2 ⟨by decide,mem_iUnion.2 ⟨(),mem_iUnion.2 ⟨@Finset.mem_univ Unit _ (),?_⟩⟩⟩⟩
      simpa only [m, PartialEquiv.coe_mk, q, dif_neg h] using cellOne (p i.1)
    · exact i.elim
  closed' := by
    intro U _ h
    apply (cl _).2
    refine ⟨?_,fun n k => ?_⟩
    · convert (h 1 ()).preimage ci using 1
      ext x
      exact ⟨fun hx => ⟨hx,cellOne x⟩,fun hx => hx.1⟩
    · convert (h 2 (n,k)).preimage (cq n k) using 1
      ext u
      rw [cellTwo]
      exact ⟨fun hu => ⟨hu,mem_range_self u⟩,fun hu => hu.1⟩
  union' := by
    apply eq_univ_of_forall
    intro z
    cases z with
    | inl x => exact mem_iUnion.2 ⟨1,mem_iUnion.2 ⟨(),cellOne x⟩⟩
    | inr i =>
      refine mem_iUnion.2 ⟨2,mem_iUnion.2 ⟨(i.1,i.2.1),?_⟩⟩
      rw [cellTwo]
      exact ⟨⟨i.2.2,ball_subset_closedBall (Oball ▸ i.2.2.property)⟩,
        by simp only [q,dif_pos (show ‖(i.2.2 : E)‖ < 1 from i.2.2.property)]⟩

noncomputable local instance : CWComplex (univ : Set X) := cw

def vert : X := Sum.inl (v false)

def ix : (n : ℕ) → Set (cells n)
  | 0 => {false}
  | _+1 => ∅

noncomputable def sub : CWComplex.Subcomplex (univ : Set X) where
  carrier := {vert}
  I := ix
  closed' := isClosed_singleton
  union' := by
    rw [empty_union]
    ext x
    simp only [mem_iUnion, RelCWComplex.openCell]
    change (∃ (n : ℕ) (j : ix n),
      x ∈ m n j.val '' ball 0 1) ↔ x = vert
    constructor
    · rintro ⟨n,⟨j,hj⟩,u,hu,rfl⟩
      cases n with
      | zero => have hh : j = false := hj; subst j; rfl
      | succ n => exact (notMem_empty _ hj).elim
    · rintro rfl
      exact ⟨0,⟨false,rfl⟩,0,mem_ball_self zero_lt_one,rfl⟩

def Good {Z : Type*} [TopologicalSpace Z] (z : Z) := IsCountablyGenerated (𝓝 z)

lemma good_open {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {g : Z → W} (hg : IsOpenEmbedding g) (z : Z) :
    Good (g z) ↔ Good z := by
  constructor
  · intro h
    letI : IsCountablyGenerated (𝓝 (g z)) := h
    unfold Good
    rw [hg.isInducing.nhds_eq_comap]
    infer_instance
  · intro h
    letI : IsCountablyGenerated (𝓝 z) := h
    unfold Good
    rw [← hg.map_nhds_eq]
    infer_instance

lemma lims : Tendsto s atTop (𝓝 (-1)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  unfold s
  simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add (tendsto_inv_atTop_zero.comp h)

lemma limv : Tendsto (fun n => Sum.inl (p n) : ℕ → X) atTop (𝓝 vert) := by
  apply ci.continuousAt.tendsto.comp
  exact tendsto_subtype_rng.2 lims

def badSet : Set X := insert vert (range fun n => Sum.inl (p n))

lemma badCount : badSet.Countable := (countable_range _).insert _

lemma outside_good {x : X} (hx : x ∉ badSet) : Good x := by
  cases x with
  | inr w =>
    exact (good_open (emb_iso w.1 w.2.1) w.2.2).2 (by unfold Good; infer_instance)
  | inl w =>
    let S : Set J := Subtype.val ⁻¹' insert (-1) (range s)
    have hS : IsClosed S := lims.isCompact_insert_range.isClosed.preimage continuous_subtype_val
    have hh : ∀ n, p n ∈ S := fun n => Or.inr (mem_range_self n)
    have hw : w ∈ Sᶜ := by
      intro h
      apply hx
      rcases h with h | ⟨n,h⟩
      · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
      · exact Or.inr ⟨n,congrArg Sum.inl (Subtype.ext h)⟩
    let g : (Sᶜ : Set J) → X := fun u => Sum.inl u.val
    have ho : IsOpenMap g := by
      intro U hU
      have hV : IsOpen (Subtype.val '' U : Set J) :=
        hS.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap U hU
      apply (op _).2
      constructor
      · convert hV using 1
        ext u
        simp [g]
      · intro n k
        convert isOpen_empty (X := D) using 1
        ext u
        by_cases hu : ‖(u : E)‖ < 1
        · simp [g,q,hu]
        · simp [g,q,hu]
          exact fun a => (a (hh n)).elim
    have hg : IsOpenEmbedding g := IsOpenEmbedding.of_continuous_injective_isOpenMap
      (ci.comp continuous_subtype_val) (fun a b h => Subtype.ext (Sum.inl.inj h)) ho
    exact (good_open hg ⟨w,hw⟩).2 (by unfold Good; infer_instance)

lemma q_near (n k : ℕ) {U : Set X} (hU : U ∈ 𝓝 (Sum.inl (p n) : X)) :
    ∃ u : O, emb n k u ∈ U := by
  have hw : (1 : E) ∈ closure O := by
    rw [Oball, closure_ball 0 one_ne_zero, mem_closedBall, dist_zero_right]
    simp [Pi.norm_def]
  have hwD : (1 : E) ∈ closedBall (0 : E) 1 :=
    closure_minimal (Oball ▸ ball_subset_closedBall) isClosed_closedBall hw
  let w : D := ⟨1,hwD⟩
  have hq : q n k w = Sum.inl (p n) := by
    have h : ¬ ‖(1 : E)‖ < 1 := by simp [Pi.norm_def]
    exact dif_neg h
  have hpre := (cq n k).continuousAt (x := w) (hq.symm ▸ hU)
  obtain ⟨V,hVU,hV,hWV⟩ := _root_.mem_nhds_iff.1 hpre
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨u,huW,hu⟩ := mem_closure_iff.1 hw W hW hWV
  refine ⟨⟨u,hu⟩, ?_⟩
  have hh : (⟨u,ball_subset_closedBall (Oball ▸ hu)⟩ : D) ∈ Subtype.val ⁻¹' W := huW
  simpa only [mem_preimage,q,dif_pos (show ‖u‖ < 1 from hu),emb] using hVU hh

lemma attached_bad (n : ℕ) : ¬ Good (Sum.inl (p n) : X) := by
  classical
  intro h
  letI : IsCountablyGenerated (𝓝 (Sum.inl (p n) : X)) := h
  obtain ⟨U,hU⟩ := (𝓝 (Sum.inl (p n) : X)).exists_antitone_basis
  choose u hu using fun k => q_near n k (hU.mem k)
  let F : Set X := range fun k => emb n k (u k)
  have hc : IsClosed F := by
    apply (cl _).2
    constructor
    · convert isClosed_empty (X := J) using 1
      ext w
      simp [F,emb]
    · intro m j
      by_cases hm : m = n
      · subst m
        convert (isClosed_singleton (x := ((u j : O) : E))).preimage
          (continuous_subtype_val : Continuous (Subtype.val : D → E)) using 1
        ext w
        by_cases hw : ‖(w : E)‖ < 1
        · simp [F,q,emb,hw,Subtype.ext_iff,eq_comm]
        · simp [F,q,emb,hw]
          exact fun he => hw (he.symm ▸ (u j).property)
      · convert isClosed_empty (X := D) using 1
        ext w
        by_cases hw : ‖(w : E)‖ < 1 <;> simp [F,q,emb,hw,hm,Ne.symm hm]
  have hh : Fᶜ ∈ 𝓝 (Sum.inl (p n)) := hc.isOpen_compl.mem_nhds (by simp [F,emb])
  obtain ⟨k,hk⟩ := hU.mem_iff.1 hh
  exact hk (hu k) (mem_range_self k)

abbrev P := Ioo (0 : ℝ) 1

def inc : P → ClosedTime := fun t => ⟨t.val,t.property.1.le,t.property.2.le⟩

lemma incOpen : IsOpenEmbedding inc := by
  let W : Set ClosedTime := Subtype.val ⁻¹' Ioo (0 : ℝ) 1
  let e : P ≃ₜ W := {
    toFun := fun t => ⟨inc t,t.property⟩
    invFun := fun t => ⟨t.val.val,t.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact ((isOpen_Ioo.preimage continuous_subtype_val : IsOpen W).isOpenEmbedding_subtypeVal).comp
    e.isOpenEmbedding

def posMap {A B : Type} (f : A → B) (x : A × P) : Cylinder f :=
  Sum.inl (x.1, ⟨x.2.val,x.2.property.1.le,x.2.property.2⟩)

lemma qcont {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : A → B) :
    Continuous (cylinderQ f) := continuous_coinduced_rng

lemma posSpec {A B : Type} (f : A → B) (x : A × P) :
    cylinderQ f (Sum.inl (x.1,inc x.2)) = posMap f x := by
  simp [cylinderQ,inc,posMap,x.2.property.2]
  rfl

lemma posOpen {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : A → B) :
    IsOpenEmbedding (posMap f) := by
  let g : A × P → (A × ClosedTime) ⊕ B := Sum.inl ∘ fun x => (x.1,inc x.2)
  have hg : IsOpenEmbedding g := IsOpenEmbedding.inl.comp (IsOpenEmbedding.id.prodMap incOpen)
  have he : posMap f = cylinderQ f ∘ g := funext fun x => (posSpec f x).symm
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · rw [he]; exact (qcont f).comp hg.continuous
  · intro x y h
    injection h with h
    exact Prod.ext (congrArg (fun w : A × HalfTime => w.1) h) (Subtype.ext (congrArg (fun x : A × HalfTime => x.2.val) h))
  · intro U hU
    change IsOpen (cylinderQ f ⁻¹' (posMap f '' U))
    convert hg.isOpenMap U hU using 1
    ext z
    constructor
    · rintro ⟨x,hx,heq⟩
      cases z with
      | inr b => simp [posMap,cylinderQ] at heq
      | inl z =>
        obtain ⟨a,t⟩ := z
        by_cases hz : t.val < 1
        · refine ⟨x,hx,?_⟩
          have hh : cylinderQ f (Sum.inl (a,t)) = Sum.inl (a,⟨t.val,t.property.1,hz⟩) := by
            simp [cylinderQ,hz]
            rfl
          rw [hh] at heq
          have hp := Sum.inl.inj heq
          exact congrArg Sum.inl (Prod.ext (congrArg (fun w : A × HalfTime => w.1) hp)
            (Subtype.ext (congrArg (fun w : A × HalfTime => w.2.val) hp)))
        · simp [posMap,cylinderQ,hz] at heq
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(posSpec f x).symm⟩

lemma good_prod {A : Type} [TopologicalSpace A] (a : A) (t : P) :
    Good (a,t) ↔ Good a := by
  unfold Good
  rw [nhds_prod_eq]
  constructor
  · intro h
    letI : IsCountablyGenerated (𝓝 a ×ˢ 𝓝 t) := h
    have h' : map Prod.fst (𝓝 a ×ˢ 𝓝 t) = 𝓝 a := map_fst_prod _ _
    rw [← h']
    infer_instance
  · intro h
    letI : IsCountablyGenerated (𝓝 a) := h
    infer_instance

lemma impossible : ¬ HasMappingCylinderNeighborhood (sub : Set X) := by
  classical
  rintro ⟨N,hN,hYN,A,top,f,hf,e,he,hU⟩
  let Y : Set X := sub
  let U := (Subtype.val ∘ e) '' cylinderInterior f
  have hy : vert ∈ Y := rfl
  have hv : vert ∈ U :=
    ⟨cylinderTarget f ⟨vert,hy⟩, trivial, he ⟨vert,hy⟩⟩
  have hlim : ∀ᶠ n in atTop, (Sum.inl (p n) : X) ∈ U := limv (hU.mem_nhds hv)
  obtain ⟨n,hn⟩ := hlim.exists
  have hnY : (Sum.inl (p n) : X) ∉ Y := by
    intro h
    have heq : s n = -1 := congrArg (fun x => (pr x).val) (show Sum.inl (p n) = vert from h)
    unfold s at heq
    linarith [inv_pos.mpr (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
  let g : A × P → X := Subtype.val ∘ e ∘ posMap f
  have hgg : IsEmbedding g :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (posOpen f).isEmbedding)
  have hr : range g = U \ Y := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨⟨posMap f x,x.2.property.1,rfl⟩,?_⟩
      intro hx
      have h := he ⟨g x,hx⟩
      have hh := e.injective (Subtype.ext h)
      cases hh
    · rintro ⟨⟨z,hz,rfl⟩,hzY⟩
      cases z with
      | inl z =>
        exact ⟨(z.1,⟨z.2.val,hz,z.2.property.2⟩),rfl⟩
      | inr y =>
        exfalso
        apply hzY
        change (e (cylinderTarget f y)).val ∈ Y
        rw [he y]
        exact y.property
  have hg : IsOpenEmbedding g := ⟨hgg, hr.symm ▸ hU.sdiff sub.closed'⟩
  obtain ⟨x,hx⟩ : (Sum.inl (p n) : X) ∈ range g := hr.symm ▸ ⟨hn,hnY⟩
  have hb : ¬ Good x.1 := by
    intro h
    exact attached_bad n (hx ▸ (good_open hg x).2 ((good_prod x.1 x.2).2 h))
  have hmaps : MapsTo (fun t : P => g (x.1,t)) univ badSet := by
    intro t _
    by_contra ht
    exact hb ((good_prod x.1 t).1 ((good_open hg (x.1,t)).1 (outside_good ht)))
  have hc : (univ : Set P).Countable := hmaps.countable_of_injOn (by
    intro a _ b _ hab
    exact congrArg Prod.snd (hgg.injective hab)) badCount
  have hc' : (Ioo (0 : ℝ) 1).Countable := by
    simpa only [image_univ, Subtype.range_coe] using Set.Countable.image hc (Subtype.val : P → ℝ)
  exact (not_lt_of_ge (Cardinal.Real.Ioo_countable_iff.mp hc')) zero_lt_one

end MC496669

theorem OMA.solution : type_of% @OMA.S_mo_496669.main := by
  exact ⟨MC496669.X, MC496669.xtop, MC496669.t2, MC496669.cw, MC496669.sub, MC496669.impossible⟩
