import OMAStatements.S_mo_487781

namespace OMA.S_mo_487781
open unitInterval Set Topology

abbrev VP {v e : ℕ} (p : Fin e → Fin v × Fin v) (i : Fin v) : realize p :=
  Quot.mk (attaching p) (Sum.inl i)
abbrev EP {v e : ℕ} (p : Fin e → Fin v × Fin v) (j : Fin e) (s : I) : realize p :=
  Quot.mk (attaching p) (Sum.inr (j, s))

@[local simp] lemma EP_zero {v e : ℕ} (p : Fin e → Fin v × Fin v) (j : Fin e) :
    EP p j 0 = VP p (p j).1 := Quot.sound ⟨j, Or.inl ⟨rfl,rfl⟩⟩
@[local simp] lemma EP_one {v e : ℕ} (p : Fin e → Fin v × Fin v) (j : Fin e) :
    EP p j 1 = VP p (p j).2 := Quot.sound ⟨j, Or.inr ⟨rfl,rfl⟩⟩

lemma EP_cont {v e : ℕ} (p : Fin e → Fin v × Fin v) (j : Fin e) :
    Continuous (EP p j) := by
  change Continuous (fun s : I => Quot.mk (attaching p) (Sum.inr (j,s)))
  exact continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))

section
variable {v e : ℕ} (p : Fin e → Fin v × Fin v)

noncomputable def cellKey : Cells v e → Cells v e
  | .inl i => .inl i
  | .inr (j,s) => if s = 0 then .inl (p j).1 else if s = 1 then .inl (p j).2 else .inr (j,s)

lemma cellKey_rel {x y : Cells v e} (h : attaching p x y) : cellKey p x = cellKey p y := by
  rcases h with ⟨j, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> simp [cellKey]
noncomputable def pointKey : realize p → Cells v e := Quot.lift (cellKey p) (fun _ _ => cellKey_rel p)

abbrev edgeInts (j : Fin e) : Set (realize p) := EP p j '' Ioo (0 : I) 1

lemma int_eq {j k : Fin e} {s t : I} (hs : s ∈ Ioo (0 : I) 1)
    (h : EP p j s = EP p k t) : j = k ∧ s = t := by
  have hh := congrArg (pointKey p) h
  change cellKey p (.inr (j,s)) = cellKey p (.inr (k,t)) at hh
  by_cases h0 : t = 0
  · simp [cellKey, hs.1.ne', hs.2.ne, h0] at hh
  by_cases h1 : t = 1
  · simp [cellKey, hs.1.ne', hs.2.ne, h1] at hh
  simpa [cellKey, hs.1.ne', hs.2.ne, h0,h1] using hh

lemma int_not_vertex {j : Fin e} {s : I} (hs : s ∈ Ioo (0 : I) 1) :
    EP p j s ∉ range (VP p) := by
  rintro ⟨i,h⟩
  have hh := congrArg (pointKey p) h
  change cellKey p (.inl i) = cellKey p (.inr (j,s)) at hh
  simp [cellKey, hs.1.ne', hs.2.ne] at hh

lemma point_cases (x : realize p) : x ∈ range (VP p) ∨ ∃ j, x ∈ edgeInts p j := by
  induction x using Quot.ind with | mk z =>
  rcases z with i | ⟨j,s⟩
  · exact Or.inl ⟨i,rfl⟩
  change EP p j s ∈ _ ∨ _
  by_cases h0 : s = 0
  · subst s; exact Or.inl ⟨_, (EP_zero p j).symm⟩
  by_cases h1 : s = 1
  · subst s; exact Or.inl ⟨_, (EP_one p j).symm⟩
  exact Or.inr ⟨j,s,⟨lt_of_le_of_ne s.property.1 (Ne.symm h0),
    lt_of_le_of_ne s.property.2 h1⟩,rfl⟩

lemma open_edgeInt (j : Fin e) : IsOpen (edgeInts p j) := by
  apply (isQuotientMap_quot_mk (r := attaching p)).isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  constructor
  · convert (isOpen_empty : IsOpen (∅ : Set (Fin v))) using 1
    ext i
    constructor
    · rintro ⟨s,hs,h⟩
      exact (int_not_vertex p hs ⟨i,h.symm⟩).elim
    · simp
  · have ho : IsOpen (Ioo (0 : I) 1) :=
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_subtype_val
    convert ((isOpen_discrete ({j} : Set (Fin e))).prod ho) using 1
    ext ⟨k,t⟩
    constructor
    · rintro ⟨s,hs,h⟩
      obtain ⟨rfl,rfl⟩ := int_eq p hs h
      exact ⟨rfl, hs⟩
    · intro h
      obtain ⟨hk,ht⟩ := h
      change k = j at hk
      subst k
      exact ⟨t,ht,rfl⟩

lemma same_mk_nontrivial {x y : Cells v e} (h : Quot.mk (attaching p) x = Quot.mk (attaching p) y)
    (hne : x ≠ y) : ∃ i, cellKey p y = Sum.inl i := by
  have hk := congrArg (pointKey p) h
  change cellKey p x = cellKey p y at hk
  rcases y with i | ⟨j,s⟩
  · exact ⟨i,rfl⟩
  by_cases h0 : s = 0
  · simp [cellKey,h0]
  by_cases h1 : s = 1
  · simp [cellKey,h1]
  rcases x with i | ⟨k,t⟩
  · simp [cellKey,h0,h1] at hk
  have he := int_eq p ⟨lt_of_le_of_ne s.property.1 (Ne.symm h0), lt_of_le_of_ne s.property.2 h1⟩ h.symm
  obtain ⟨rfl,rfl⟩ := he
  exact (hne rfl).elim

lemma finite_special : {x : Cells v e | ∃ i, cellKey p x = Sum.inl i}.Finite := by
  refine (((finite_range (@Sum.inl (Fin v) (Fin e × I))).union
    (finite_range (fun j : Fin e => (Sum.inr (j,0) : Cells v e)))).union
    (finite_range (fun j : Fin e => (Sum.inr (j,1) : Cells v e)))).subset ?_
  rintro (i | ⟨j,s⟩) ⟨k,hk⟩
  · exact Or.inl (Or.inl ⟨i,rfl⟩)
  by_cases h0 : s = 0
  · exact Or.inl (Or.inr ⟨j,by rw [h0]⟩)
  by_cases h1 : s = 1
  · exact Or.inr ⟨j,by rw [h1]⟩
  simp [cellKey,h0,h1] at hk

lemma mk_closed : @IsClosedMap (Cells v e) (realize p)
    (letI : TopologicalSpace (Fin v) := ⊥; letI : TopologicalSpace (Fin e) := ⊥; inferInstance)
    inferInstance (Quot.mk (attaching p)) := by
  intro s hs
  apply (isQuotientMap_quot_mk (r := attaching p)).isClosed_preimage.mp
  let mk := Quot.mk (attaching p)
  change IsClosed (mk ⁻¹' (mk '' s))
  let u := mk ⁻¹' (mk '' s)
  have hf : (u \ s).Finite := (finite_special p).subset (by
    rintro x ⟨⟨y,hy,he⟩, hx⟩
    exact same_mk_nontrivial p he (by rintro rfl; exact hx hy))
  have he : u = s ∪ (u \ s) := by
    ext x
    have hsub : s ⊆ u := fun x hx => ⟨x,hx,rfl⟩
    simp only [mem_union, mem_sdiff]
    by_cases h : x ∈ s <;> aesop
  rw [show mk ⁻¹' (mk '' s) = u from rfl, he]
  exact hs.union hf.isClosed

instance realize_T2 : T2Space (realize p) := by
  constructor
  intro x y hxy
  let : TopologicalSpace (Fin v) := ⊥
  let : TopologicalSpace (Fin e) := ⊥
  let mk := Quot.mk (attaching p)
  have hc (z : realize p) : IsClosed (mk ⁻¹' {z}) := by
    obtain ⟨a, rfl⟩ := Quot.mk_surjective z
    apply Set.Finite.isClosed
    refine ((finite_special p).union (finite_singleton a)).subset ?_
    intro b hb
    change mk b = mk a at hb
    by_cases h : a = b
    · exact Or.inr h.symm
    exact Or.inl (same_mk_nontrivial p hb.symm h)
  obtain ⟨u,w,hu,hw,hxu,hyw,hd⟩ := normal_separation (hc x) (hc y)
    (disjoint_left.2 fun z hz hz' => hxy (hz.symm.trans hz'))
  refine ⟨(mk '' uᶜ)ᶜ,(mk '' wᶜ)ᶜ,(mk_closed p _ hu.isClosed_compl).isOpen_compl,
    (mk_closed p _ hw.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨a,ha,rfl⟩
    exact ha (hxu rfl)
  · rintro ⟨a,ha,rfl⟩
    exact ha (hyw rfl)
  · refine disjoint_left.2 ?_
    intro z hz hwz
    obtain ⟨a,rfl⟩ := Quot.mk_surjective z
    classical
    exact disjoint_left.1 hd (by by_contra h; exact hz ⟨a,h,rfl⟩)
      (by by_contra h; exact hwz ⟨a,h,rfl⟩)

instance realize_compact : CompactSpace (realize p) := by
  change CompactSpace (Quot (attaching p))
  infer_instance

end

noncomputable def midI : I := ⟨1/2, by constructor <;> norm_num⟩
lemma mid_int : midI ∈ Ioo (0 : I) 1 := by
  constructor
  · show (0 : ℝ) < (1 : ℝ) / 2
    norm_num
  · show (1 : ℝ) / 2 < (1 : ℝ)
    norm_num

lemma preconnected_int_I : IsPreconnected (Ioo (0 : I) 1) := by
  let f : ℝ → I := projIcc 0 1 zero_le_one
  have he : f '' Ioo (0 : ℝ) 1 = Ioo (0 : I) 1 := by
    ext s
    constructor
    · rintro ⟨r,hr,rfl⟩
      have h : r ∈ I := ⟨hr.1.le,hr.2.le⟩
      rw [show f r = ⟨r,h⟩ from projIcc_of_mem zero_le_one h]
      exact hr
    · intro hs
      exact ⟨(s : ℝ),hs,projIcc_of_mem zero_le_one s.property⟩
  rw [← he]
  exact isPreconnected_Ioo.image f (continuous_projIcc (h := zero_le_one)).continuousOn

lemma collapse_edges_bound {n : ℕ} {r : Bool} {y x : MarkedGraph n r}
    (h : collapsesOneEdge y x) : y.1.val.2.1 ≤ x.1.val.2.1 + 1 := by
  classical
  obtain ⟨d,q,_,hq,hv,hfib,_⟩ := h
  let p := ends y.1.val
  let p' := ends x.1.val
  change C(realize p, realize p') at q
  change q '' range (VP p) = range (VP p') at hv
  change ∀ a b, q a = q b ↔ a = b ∨ (a ∈ range (EP p d) ∧ b ∈ range (EP p d)) at hfib
  have hq' : Function.Surjective (fun a : realize p => q a) := hq
  let D := {j : Fin y.1.val.2.1 // j ≠ d}
  let U : D → Set (realize p') := fun j => q '' edgeInts p j.val
  have outside (j : D) {z} (hz : z ∈ edgeInts p j.val) : z ∉ range (EP p d) := by
    rintro ⟨s,hs⟩
    rcases hz with ⟨t,ht,rfl⟩
    exact j.prop (int_eq p ht hs.symm).1
  have unique (j : D) {a b : realize p} (ha : a ∈ edgeInts p j.val) (he : q a = q b) : a = b := by
    rcases (hfib a b).mp he with h | ⟨h,_⟩
    · exact h
    · exact (outside j ha h).elim
  have hop (j : D) : IsOpen (U j) := by
    have hquot : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hq' q.continuous
    apply hquot.isOpen_preimage.mp
    convert open_edgeInt p j.val using 1
    ext z
    constructor
    · rintro ⟨a,ha,he⟩
      rwa [← unique j ha he]
    · exact fun hz => ⟨z,hz,rfl⟩
  have hdis {j k : D} (z) (ha : z ∈ U j) (hb : z ∈ U k) : j = k := by
    obtain ⟨a,ha,ha'⟩ := ha
    obtain ⟨b,hb,hb'⟩ := hb
    have hab := unique j ha (ha'.trans hb'.symm)
    subst b
    obtain ⟨s,hs,rfl⟩ := ha
    obtain ⟨t,ht,he⟩ := hb
    exact Subtype.ext (int_eq p hs he.symm).1
  have covered {z : realize p'} (hz : z ∉ range (VP p')) : ∃ j, z ∈ U j := by
    obtain ⟨a,rfl⟩ := hq' z
    rcases point_cases p a with ha | ⟨j,hj⟩
    · exact (hz (hv ▸ (show q a ∈ q '' range (VP p) from ⟨a,ha,rfl⟩))).elim
    by_cases h : j = d
    · subst j
      have he : q a = q (EP p d 0) := (hfib _ _).2 (Or.inr ⟨by
        obtain ⟨s,_,rfl⟩ := hj; exact ⟨s,rfl⟩,⟨0,rfl⟩⟩)
      apply (hz ?_).elim
      change q a ∈ range (VP p')
      rw [he, EP_zero, ← hv]
      exact ⟨_,⟨_,rfl⟩,rfl⟩
    exact ⟨⟨j,h⟩,a,hj,rfl⟩
  have hmid (j : D) : q (EP p j.val midI) ∉ range (VP p') := by
    rw [← hv]
    rintro ⟨b,⟨i,rfl⟩,he⟩
    exact int_not_vertex p mid_int ⟨i,(unique j ⟨midI,mid_int,rfl⟩ he.symm).symm⟩
  have hlabel (j : D) : ∃ k, q (EP p j.val midI) ∈ edgeInts p' k := by
    rcases point_cases p' (q (EP p j.val midI)) with h | h
    · exact (hmid j h).elim
    · exact h
  choose label hl using hlabel
  have inj : Function.Injective label := by
    intro j k he
    by_contra hn
    let V := ⋃ l : {l : D // l ≠ j}, U l.val
    have hov : IsOpen V := isOpen_iUnion fun l => hop l.val
    have hs : edgeInts p' (label j) ⊆ U j ∪ V := by
      rintro z ⟨s,hs,rfl⟩
      obtain ⟨l,hl⟩ := covered (int_not_vertex p' hs)
      by_cases h : l = j
      · exact Or.inl ((congrArg U h) ▸ hl)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨l,h⟩,hl⟩)
    have hcon : IsPreconnected (edgeInts p' (label j)) :=
      preconnected_int_I.image _ (EP_cont p' _).continuousOn
    have h1 : (edgeInts p' (label j) ∩ U j).Nonempty :=
      ⟨_,hl j,_,⟨midI,mid_int,rfl⟩,rfl⟩
    have h2 : (edgeInts p' (label j) ∩ V).Nonempty := by
      refine ⟨q (EP p k.val midI), ?_, mem_iUnion.mpr ⟨⟨k,Ne.symm hn⟩,?_⟩⟩
      · exact (congrArg (edgeInts p') he.symm) ▸ hl k
      · exact ⟨_,⟨midI,mid_int,rfl⟩,rfl⟩
    obtain ⟨z,_,hzu,hzv⟩ := hcon _ _ (hop j) hov hs h1 h2
    obtain ⟨l,hl⟩ := mem_iUnion.mp hzv
    exact l.prop (hdis z hl hzu)
  have hcard := Fintype.card_le_of_injective label inj
  change Fintype.card {j : Fin y.1.val.2.1 // ¬ j = d} ≤ Fintype.card (Fin x.1.val.2.1) at hcard
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

lemma handshake (G : FiniteGraph) (r : Bool) (h : admissible r G) : 3 * G.1 ≤ 2 * G.2.1 := by
  classical
  let f : Fin G.2.1 × Bool → Fin G.1 := fun p => if p.2 = true then (ends G p.1).2 else (ends G p.1).1
  have hsum : (∑ i : Fin G.1, Fintype.card {p // f p = i}) = G.2.1 * 2 := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    simp
  have hb (i : Fin G.1) : 3 ≤ Fintype.card {p // f p = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact h.2.1 i
  calc
    3 * G.1 = ∑ _ : Fin G.1, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin G.1, Fintype.card {p // f p = i} := Finset.sum_le_sum (fun i _ => hb i)
    _ = 2 * G.2.1 := hsum.trans (Nat.mul_comm _ _)

lemma continuous_slices {A B C : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A × B → C}
    (h : ∀ a, Continuous (fun b => f (a,b))) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply ((h x.1).comp continuous_snd).continuousAt.congr
  have hx : ∀ᶠ y in nhds x, y.1 = x.1 :=
    (continuous_fst.continuousAt (x := x)) ((isOpen_discrete ({x.1} : Set A)).mem_nhds (by simp))
  filter_upwards [hx] with y hy
  change f (x.1, y.2) = f (y.1, y.2)
  rw [hy]

noncomputable def glue {v e : ℕ} (p : Fin e → Fin v × Fin v)
    {X : Type} [TopologicalSpace X] (a : Fin v → X) (b : Fin e → I → X)
    (hb : ∀ j, Continuous (b j)) (h0 : ∀ j, b j 0 = a (p j).1)
    (h1 : ∀ j, b j 1 = a (p j).2) : C(realize p, X) := by
  let f : Cells v e → X := Sum.elim a (fun y => b y.1 y.2)
  have hf : ∀ x y, attaching p x y → f x = f y := by
    rintro x y ⟨j, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    exacts [h0 j, h1 j]
  refine ⟨Quot.lift f hf, continuous_quot_lift hf ?_⟩
  exact continuous_sum_dom.mpr ⟨continuous_of_discreteTopology, continuous_slices hb⟩

lemma realize_ext {v e : ℕ} {p : Fin e → Fin v × Fin v} {X : Type} {f g : realize p → X}
    (h0 : ∀ i, f (VP p i) = g (VP p i)) (h1 : ∀ j s, f (EP p j s) = g (EP p j s)) : f = g := by
  funext x
  induction x using Quot.ind with
  | mk y => cases y with
    | inl i => exact h0 i
    | inr z => exact h1 z.1 z.2

noncomputable def glueH {v e : ℕ} (p : Fin e → Fin v × Fin v)
    {X : Type} [TopologicalSpace X] (a : Fin v → I → X) (b : Fin e → I × I → X)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ j, Continuous (b j))
    (h0 : ∀ j t, b j (t,0) = a (p j).1 t)
    (h1 : ∀ j t, b j (t,1) = a (p j).2 t) : C(I × realize p, X) := by
  refine ⟨fun z => glue p (a · z.1) (fun j s => b j (z.1,s))
    (fun j => (hb j).comp (continuous_const.prodMk continuous_id))
    (fun j => h0 j z.1) (fun j => h1 j z.1) z.2, ?_⟩
  apply (isQuotientMap_quot_mk (r := attaching p)).continuous_lift_prod_right
  have h : Continuous (Sum.elim (fun z : Fin v × I => a z.1 z.2)
      (fun z : (Fin e × I) × I => b z.1.1 (z.2,z.1.2))) := by
    apply continuous_sum_dom.mpr
    constructor
    · exact continuous_slices ha
    · have hh : Continuous (fun z : Fin e × (I × I) => b z.1 z.2) := continuous_slices hb
      exact hh.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  convert (h.comp (Homeomorph.sumProdDistrib (X := Fin v) (Y := Fin e × I) (Z := I)).continuous).comp continuous_swap using 1
  funext ⟨t,z⟩
  cases z <;> rfl

abbrev T (_ : Fin 3) : Fin 2 × Fin 2 := (0,1)
abbrev R (_ : Fin 2) : Fin 1 × Fin 1 := (0,0)

noncomputable def clampI (x : ℝ) : I := projIcc 0 1 zero_le_one x
lemma clamp_cont : Continuous clampI := continuous_projIcc (h := zero_le_one)
lemma clamp_zero {x : ℝ} : clampI x = 0 ↔ x ≤ 0 := projIcc_eq_zero
lemma clamp_one {x : ℝ} : clampI x = 1 ↔ 1 ≤ x := projIcc_eq_one
@[local simp] lemma clamp_at0 : clampI 0 = 0 := clamp_zero.mpr le_rfl
@[local simp] lemma clamp_at1 : clampI 1 = 1 := clamp_one.mpr le_rfl
@[local simp] lemma clamp_val (s : I) : clampI (s : ℝ) = s := projIcc_of_mem zero_le_one s.property

noncomputable def walkT (j : Fin 3) (x : ℝ) : realize T :=
  if x ≤ 1 then EP T j (clampI x) else EP T 0 (clampI (2-x))
lemma walk_cont (j : Fin 3) : Continuous (walkT j) := by
  change Continuous ((Iic (1 : ℝ)).piecewise
    (fun x => EP T j (clampI x)) (fun x => EP T 0 (clampI (2-x))))
  apply Continuous.piecewise
  · intro x hx
    rw [frontier_Iic] at hx
    rw [mem_singleton_iff.mp hx]
    norm_num
  · exact (EP_cont T j).comp clamp_cont
  · exact (EP_cont T 0).comp (clamp_cont.comp (continuous_const.sub continuous_id))

@[local simp] lemma walk0 (j : Fin 3) : walkT j 0 = VP T 0 := by norm_num [walkT]
@[local simp] lemma walk2 (j : Fin 3) : walkT j 2 = VP T 0 := by norm_num [walkT]

noncomputable def thetaF : C(realize R, realize T) :=
  glue R (fun _ => VP T 0) (fun j s => walkT j.succ (2*(s : ℝ)))
    (fun j => (walk_cont j.succ).comp (continuous_const.mul continuous_subtype_val))
    (fun j => by simp) (fun j => by simp)

noncomputable def thetaQ : C(realize T, realize R) :=
  glue T (fun _ => VP R 0) (Fin.cases (fun _ => VP R 0) (EP R))
    (Fin.cases continuous_const (EP_cont R))
    (Fin.cases rfl (fun j => by simp)) (Fin.cases rfl (fun j => by simp))

lemma thetaQ_z (s : I) : thetaQ (EP T 0 s) = VP R 0 := rfl
lemma thetaQ_s (j : Fin 2) (s : I) : thetaQ (EP T j.succ s) = EP R j s := rfl

noncomputable def thetaHV : Fin 2 → I → realize T :=
  Fin.cases (fun _ => VP T 0) (fun _ t => EP T 0 (clampI (1-(t : ℝ))))

noncomputable def thetaHE : Fin 3 → I × I → realize T :=
  Fin.cases (fun z => EP T 0 (clampI ((1-(z.1 : ℝ))*(z.2 : ℝ))))
    (fun j z => walkT j.succ ((1+(z.1 : ℝ))*(z.2 : ℝ)))

noncomputable def thetaTH : C(I × realize T, realize T) := by
  refine glueH T thetaHV thetaHE ?_ ?_ ?_ ?_
  · intro i
    refine Fin.cases continuous_const (fun _ => ?_) i
    exact (EP_cont T 0).comp (clamp_cont.comp (continuous_const.sub continuous_subtype_val))
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (EP_cont T 0).comp (clamp_cont.comp (by fun_prop))
    · exact (walk_cont k.succ).comp (by fun_prop)
  · intro j t
    refine Fin.cases ?_ (fun k => ?_) j
    · change EP T 0 (clampI ((1-(t : ℝ))*((0 : I) : ℝ))) = VP T 0
      simp
    · change walkT k.succ ((1+(t : ℝ))*((0 : I) : ℝ)) = VP T 0
      simp
  · intro j t
    refine Fin.cases ?_ (fun k => ?_) j
    · change EP T 0 (clampI ((1-(t : ℝ))*((1 : I) : ℝ))) = EP T 0 (clampI (1-(t : ℝ)))
      simp
    · change walkT k.succ ((1+(t : ℝ))*((1 : I) : ℝ)) = EP T 0 (clampI (1-(t : ℝ)))
      rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, walkT]
      split
      · rename_i h
        have hv : (t : ℝ) = 0 := le_antisymm (by linarith) t.property.1
        simp [hv]
      · congr 2; ring

noncomputable def thetaRH : C(I × realize R, realize R) :=
  glueH R (fun _ _ => VP R 0) (fun j z => EP R j (clampI ((1+(z.1 : ℝ))*(z.2 : ℝ))))
    (fun _ => continuous_const) (fun j => (EP_cont R j).comp (clamp_cont.comp (by fun_prop)))
    (fun j t => by simp) (fun j t => by simp [clamp_one.mpr (by linarith [t.property.1] : (1 : ℝ) ≤ 1 + (t : ℝ))])

noncomputable def thetaHEquiv : ContinuousMap.HomotopyEquiv (realize R) (realize T) := by
  refine ⟨thetaF, thetaQ, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨thetaRH, ?_, ?_⟩⟩
    · apply congrFun (realize_ext (p := R) ?_ ?_)
      · intro i; fin_cases i; rfl
      · intro j s
        change EP R j (clampI ((1+((0 : I) : ℝ))*(s : ℝ))) = EP R j s
        simp
    · apply congrFun (realize_ext (p := R) ?_ ?_)
      · intro i; rfl
      · intro j s
        change EP R j (clampI ((1+((1 : I) : ℝ))*(s : ℝ))) = thetaQ (walkT j.succ (2*(s : ℝ)))
        rw [show ((1 : I) : ℝ) = 1 from rfl, show (1 : ℝ) + 1 = 2 by norm_num, walkT]
        split
        · rw [thetaQ_s]
        · rename_i h
          rw [thetaQ_z, clamp_one.mpr (le_of_lt (lt_of_not_ge h)), EP_one]
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨thetaTH, ?_, ?_⟩⟩
    · apply congrFun (realize_ext (p := T) ?_ ?_)
      · intro i
        refine Fin.cases rfl (fun k => ?_) i
        change EP T 0 (clampI (1-((0 : I) : ℝ))) = VP T k.succ
        fin_cases k
        simp
      · intro j s
        refine Fin.cases ?_ (fun k => ?_) j
        · change EP T 0 (clampI ((1-((0 : I) : ℝ))*(s : ℝ))) = EP T 0 s
          simp
        · change walkT k.succ ((1+((0 : I) : ℝ))*(s : ℝ)) = EP T k.succ s
          simp [walkT, s.property.2]
    · apply congrFun (realize_ext (p := T) ?_ ?_)
      · intro i
        refine Fin.cases rfl (fun k => ?_) i
        change EP T 0 (clampI (1-((1 : I) : ℝ))) = VP T 0
        simp
      · intro j s
        refine Fin.cases ?_ (fun k => ?_) j
        · change EP T 0 (clampI ((1-((1 : I) : ℝ))*(s : ℝ))) = VP T 0
          simp
        · change walkT k.succ ((1+((1 : I) : ℝ))*(s : ℝ)) = walkT k.succ (2*(s : ℝ))
          norm_num

abbrev thetaGraph : FiniteGraph := by
  refine ⟨2, 3, ?_⟩
  let g : Graph (Fin 2) (Fin 3) := {
    vertexSet := univ
    edgeSet := univ
    IsLink := fun _ a b => a ≠ b
    isLink_symm := by intro e he; exact ⟨fun _ _ h => Ne.symm h⟩
    eq_or_eq_of_isLink_of_isLink := by
      intro e a b c d hab hcd
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
    edge_mem_iff_exists_isLink := by
      intro e
      exact ⟨fun _ => ⟨0, 1, by decide⟩, fun _ => mem_univ _⟩
    left_mem_of_isLink := by intros; exact mem_univ _ }
  exact ⟨g, rfl, fun _ => ⟨(0, 1), (by decide : (0 : Fin 2) ≠ 1)⟩⟩

noncomputable abbrev P : Fin 3 → Fin 2 × Fin 2 := ends thetaGraph

lemma theta_end (j : Fin 3) : P j = (0,1) ∨ P j = (1,0) := by
  have h : (P j).1 ≠ (P j).2 := Classical.choose_spec (thetaGraph.2.2.property.2 j)
  rcases he : P j with ⟨a,b⟩
  rw [he] at h
  fin_cases a <;> fin_cases b <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact (h rfl).elim

noncomputable def revT (j : Fin 3) (s : I) : I := if (P j).1 = 0 then s else unitInterval.symm s
lemma revT_cont (j : Fin 3) : Continuous (revT j) := by
  by_cases h : (P j).1 = 0
  · rw [show revT j = id from funext (fun s => if_pos h)]
    exact continuous_id
  · rw [show revT j = unitInterval.symm from funext (fun s => if_neg h)]
    exact unitInterval.continuous_symm

noncomputable def orientT : C(realize T, realize P) :=
  glue T (VP P) (fun j s => EP P j (revT j s)) (fun j => (EP_cont P j).comp (revT_cont j))
    (fun j => by rcases theta_end j with h|h <;> simp [revT, h])
    (fun j => by rcases theta_end j with h|h <;> simp [revT, h])
noncomputable def unorientT : C(realize P, realize T) :=
  glue P (VP T) (fun j s => EP T j (revT j s)) (fun j => (EP_cont T j).comp (revT_cont j))
    (fun j => by rcases theta_end j with h|h <;> simp [revT, h])
    (fun j => by rcases theta_end j with h|h <;> simp [revT, h])

noncomputable def orientHomeo : realize T ≃ₜ realize P := by
  have h (j : Fin 3) (s : I) : revT j (revT j s) = s := by
    by_cases hj : (P j).1 = 0 <;> simp [revT,hj]
  refine ⟨⟨orientT, unorientT, ?_, ?_⟩, orientT.continuous, unorientT.continuous⟩
  · exact congrFun (realize_ext (p := T) (f := unorientT ∘ orientT) (g := id)
      (fun i => rfl) (fun j s => congrArg (EP T j) (h j s)))
  · exact congrFun (realize_ext (p := P) (f := orientT ∘ unorientT) (g := id)
      (fun i => rfl) (fun j s => congrArg (EP P j) (h j s)))

lemma connectedT : IsConnected (univ : Set (realize T)) := by
  have he : (⋃ j : Fin 3, range (EP T j)) = univ := by
    apply eq_univ_of_forall
    intro x
    induction x using Quot.ind with | mk z =>
    rcases z with i|⟨j,s⟩
    · apply mem_iUnion.mpr
      refine ⟨0, ?_⟩
      change VP T i ∈ range (EP T 0)
      fin_cases i
      · exact ⟨0, EP_zero T 0⟩
      · exact ⟨1, EP_one T 0⟩
    · exact mem_iUnion.mpr ⟨j,s,rfl⟩
  refine ⟨⟨VP T 0,mem_univ _⟩,?_⟩
  rw [← he]
  exact isPreconnected_iUnion ⟨VP T 0,mem_iInter.mpr (fun j => ⟨0,EP_zero T j⟩)⟩
    (fun j => isPreconnected_range (EP_cont T j))

lemma theta_adm : admissible false thetaGraph := by
  refine ⟨?_,?_,by simp⟩
  · change IsConnected (univ : Set (realize P))
    simpa only [image_univ, orientHomeo.surjective.range_eq] using
      connectedT.image orientHomeo orientHomeo.continuous.continuousOn
  · change ∀ v : Fin 2, 3 ≤ Nat.card {p : Fin 3 × Bool // (if p.2 = true then (P p.1).2 else (P p.1).1) = v}
    intro v
    let f : Fin 3 → {p : Fin 3 × Bool // (if p.2 = true then (P p.1).2 else (P p.1).1) = v} :=
      fun j => ⟨(j, (P j).1 ≠ v), by
        rcases theta_end j with h|h <;> fin_cases v <;> simp [h]⟩
    have hf : Function.Injective f := fun a b h => congrArg (fun z => z.val.1) h
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

noncomputable def markedTheta : MarkedGraph 2 false :=
  ⟨⟨thetaGraph,theta_adm⟩, thetaHEquiv.trans orientHomeo.toHomotopyEquiv⟩

end OMA.S_mo_487781

open OMA.S_mo_487781

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487781.main) := by
  intro h
  obtain ⟨l,y,hy,_⟩ := h 2 (by decide) false 1 1 (by decide) (fun _ => markedTheta)
    (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim) (fun _ => rfl)
  have hv : y.1.val.1 - 1 = 2 := hy.1
  have he : y.1.val.2.1 ≤ 4 := collapse_edges_bound hy.2
  have hd := handshake y.1.val false y.1.property
  omega