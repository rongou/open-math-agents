import OMAStatements.S_mo_127561

open OMA.S_mo_127561

namespace OMA.P_mo_127561

open Classical

/-! ### Section 1: Elementary finite-set order embedding and simplicial helpers -/

private def geomMk {X : SSet} (a : RawReal X) : GeomReal X :=
  Quot.mk (GeomRel X) a

private lemma geomReal_exists_rep {X : SSet} (p : GeomReal X) :
    ∃ a : RawReal X, geomMk a = p :=
  Quot.exists_rep p

private lemma monoMap_comp_const {m n : ℕ} (α : MonoMap m n) (i : Fin (m + 1)) :
    MonoMap.comp α (MonoMap.const i) = MonoMap.const (α.toFun i) := by
  cases α; rfl

private lemma vertex_map {X : SSet} {m n : ℕ} (α : MonoMap m n) (x : X.obj n)
    (i : Fin (m + 1)) :
    X.vertex (X.map α x) i = X.vertex x (α.toFun i) := by
  unfold SSet.vertex
  rw [← X.map_comp, monoMap_comp_const]

private lemma vertex_hom {X Y : SSet} (f : SSetHom X Y) {n : ℕ} (x : X.obj n)
    (i : Fin (n + 1)) :
    Y.vertex (f.app n x) i = f.app 0 (X.vertex x i) := by
  unfold SSet.vertex
  exact (f.natural (MonoMap.const i) x).symm

private lemma monoMap_ext {m n : ℕ} {α β : MonoMap m n}
    (h : α.toFun = β.toFun) : α = β := by
  cases α; cases β; cases h; rfl

private lemma stdSimplex_ext {n : ℕ} {s t : StdSimplex n}
    (h : ∀ i, s.1 i = t.1 i) : s = t :=
  Subtype.ext (funext h)

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Sorted list of elements of `S ⊆ Fin (n + 1)`. -/
private noncomputable def finsetList {n : ℕ} (S : Finset (Fin (n + 1))) : List (Fin (n + 1)) :=
  (List.finRange (n + 1)).filter (fun i => decide (i ∈ S))

private lemma mem_finsetList {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    i ∈ finsetList S ↔ i ∈ S := by
  unfold finsetList
  simp [List.mem_finRange]

private lemma pairwise_lt_finsetList {n : ℕ} (S : Finset (Fin (n + 1))) :
    List.Pairwise (· < ·) (finsetList S) :=
  (List.pairwise_lt_finRange (n + 1)).filter _

private lemma nodup_finsetList {n : ℕ} (S : Finset (Fin (n + 1))) :
    (finsetList S).Nodup :=
  (List.nodup_finRange (n + 1)).filter _

private lemma finsetList_toFinset {n : ℕ} (S : Finset (Fin (n + 1))) :
    (finsetList S).toFinset = S := by
  ext i
  rw [List.mem_toFinset, mem_finsetList]

private lemma length_finsetList {n : ℕ} (S : Finset (Fin (n + 1))) :
    (finsetList S).length = S.card := by
  have h := (List.toFinset_card_of_nodup (nodup_finsetList S)).symm
  rwa [finsetList_toFinset S] at h

/-- Strictly monotone enumeration of a nonempty finset `S ⊆ Fin (n + 1)`. -/
private noncomputable def finsetEmb {n : ℕ} (S : Finset (Fin (n + 1))) (hNe : S.Nonempty) :
    MonoMap (S.card - 1) n where
  toFun := fun j =>
    (finsetList S).get ⟨j.1, by rw [length_finsetList]; have := hNe.card_pos; omega⟩
  mono := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact le_of_lt ((List.pairwise_iff_get.mp (pairwise_lt_finsetList S)) _ _ hlt)

private lemma finsetEmb_strictMono {n : ℕ} (S : Finset (Fin (n + 1))) (hNe : S.Nonempty) :
    StrictMono (finsetEmb S hNe).toFun := by
  intro i j hlt
  exact (List.pairwise_iff_get.mp (pairwise_lt_finsetList S)) _ _ hlt

private lemma finsetEmb_injective {n : ℕ} (S : Finset (Fin (n + 1))) (hNe : S.Nonempty) :
    Function.Injective (finsetEmb S hNe).toFun :=
  (finsetEmb_strictMono S hNe).injective

private lemma finsetEmb_le_iff {n : ℕ} (S : Finset (Fin (n + 1))) (hNe : S.Nonempty)
    (i j : Fin ((S.card - 1) + 1)) :
    (finsetEmb S hNe).toFun i ≤ (finsetEmb S hNe).toFun j ↔ i ≤ j :=
  (finsetEmb_strictMono S hNe).le_iff_le

private lemma finsetEmb_mem {n : ℕ} (S : Finset (Fin (n + 1))) (hNe : S.Nonempty)
    (j : Fin ((S.card - 1) + 1)) :
    (finsetEmb S hNe).toFun j ∈ S := by
  rw [← mem_finsetList]
  exact List.get_mem _ _

private lemma finsetEmb_range {n : ℕ} (S : Finset (Fin (n + 1))) (hNe : S.Nonempty) :
    Set.range (finsetEmb S hNe).toFun = (S : Set (Fin (n + 1))) := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact finsetEmb_mem S hNe j
  · intro hi
    have hiL : i ∈ finsetList S := (mem_finsetList S i).mpr hi
    rcases List.mem_iff_get.mp hiL with ⟨idx, rfl⟩
    have hlt : idx.1 < (S.card - 1) + 1 := by
      have hlen : idx.1 < (finsetList S).length := idx.2
      have hL : (finsetList S).length = S.card := length_finsetList S
      have := hNe.card_pos
      omega
    exact ⟨⟨idx.1, hlt⟩, rfl⟩

/-! ### Section 2: Quotient topology, open restrictions, and Whitehead's lemma for `UnitI` -/

private abbrev rawFiberTop (X : SSet) (n : ℕ) : TopologicalSpace (X.obj n × StdSimplex n) :=
  @instTopologicalSpaceProd (X.obj n) (StdSimplex n) ⊥ inferInstance

private abbrev rawTop (X : SSet) : TopologicalSpace (RawReal X) :=
  @instTopologicalSpaceSigma ℕ (fun n => X.obj n × StdSimplex n) (rawFiberTop X)

private lemma isQuotientMap_geomReal (X : SSet) :
    @Topology.IsQuotientMap (RawReal X) (GeomReal X) (rawTop X) inferInstance geomMk :=
  @isQuotientMap_quot_mk (RawReal X) (rawTop X) (GeomRel X)

private lemma continuous_prod_bot_left {A B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {f : A × B → Z} (hf : ∀ a : A, Continuous (fun b : B => f (a, b))) :
    @Continuous (A × B) Z (@instTopologicalSpaceProd A B ⊥ inferInstance) _ f := by
  let _ : TopologicalSpace A := ⊥
  rw [continuous_def]
  intro U hU
  have hEq : f ⁻¹' U = ⋃ a : A, ({a} : Set A) ×ˢ ((fun b => f (a, b)) ⁻¹' U) := by
    ext ⟨a, b⟩
    simp
  rw [hEq]
  refine isOpen_iUnion (fun a => ?_)
  have hSing : IsOpen ({a} : Set A) := trivial
  exact hSing.prod ((hf a).isOpen_preimage U hU)

private lemma continuous_from_geomReal {X : SSet} {Z : Type*} [TopologicalSpace Z]
    (g : GeomReal X → Z)
    (hg : ∀ (n : ℕ) (x : X.obj n),
      Continuous (fun t : StdSimplex n => g (geomMk ⟨n, x, t⟩))) :
    Continuous g := by
  let _ : ∀ k, TopologicalSpace (X.obj k × StdSimplex k) := rawFiberTop X
  rw [(isQuotientMap_geomReal X).continuous_iff]
  rw [continuous_sigma_iff]
  intro n
  exact continuous_prod_bot_left (fun x => hg n x)

private lemma continuous_geomReal_mk_slice {X : SSet} (n : ℕ) (x : X.obj n) :
    Continuous (fun t : StdSimplex n => geomMk ⟨n, x, t⟩) := by
  let _ : ∀ k, TopologicalSpace (X.obj k × StdSimplex k) := rawFiberTop X
  have hq : Continuous (geomMk (X := X)) := (isQuotientMap_geomReal X).continuous
  have hSlice : Continuous (fun t : StdSimplex n => (⟨n, x, t⟩ : RawReal X)) := by
    have h1 : @Continuous (StdSimplex n) (X.obj n × StdSimplex n) inferInstance (rawFiberTop X n)
        (fun t => (x, t)) := by
      let _ : TopologicalSpace (X.obj n) := ⊥
      exact continuous_const.prodMk continuous_id
    have h2 : @Continuous (X.obj n × StdSimplex n) (RawReal X) (rawFiberTop X n) (rawTop X)
        (fun p => ⟨n, p⟩) :=
      @continuous_sigmaMk ℕ (fun k => X.obj k × StdSimplex k) (rawFiberTop X) n
    exact h2.comp h1
  exact hq.comp hSlice

private lemma continuous_geomReal_map {X Y : SSet} (f : SSetHom X Y) :
    Continuous (GeomReal.map f) := by
  refine continuous_from_geomReal (GeomReal.map f) (fun n x => ?_)
  exact continuous_geomReal_mk_slice n (f.app n x)

private lemma isQuotientMap_isOpen_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : Topology.IsQuotientMap q) (S : Set B) :
    IsOpen S ↔ IsOpen (q ⁻¹' S) :=
  eq_iff_iff.mp (congrArg (fun τ : TopologicalSpace B => τ.IsOpen S) hq.eq_coinduced)

private lemma isQuotientMap_restrict_open {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : Topology.IsQuotientMap q) {U : Set B} (hU : IsOpen U) :
    Topology.IsQuotientMap (fun x : { a : A // q a ∈ U } => (⟨q x.1, x.2⟩ : U)) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨⟨?_⟩, ?_⟩
  · ext S
    constructor
    · intro hS
      have hcont : Continuous (fun x : { a : A // q a ∈ U } => (⟨q x.1, x.2⟩ : U)) :=
        (hq.continuous.comp continuous_subtype_val).subtype_mk _
      exact hS.preimage hcont
    · intro hS
      have hOpenA : IsOpen (q ⁻¹' U) := hU.preimage hq.continuous
      have hImgOpen : IsOpen (Subtype.val ''
          ((fun x : { a : A // q a ∈ U } => (⟨q x.1, x.2⟩ : U)) ⁻¹' S)) :=
        hOpenA.isOpenMap_subtype_val _ hS
      have hEq : q ⁻¹' (Subtype.val '' S) =
          Subtype.val '' ((fun x : { a : A // q a ∈ U } => (⟨q x.1, x.2⟩ : U)) ⁻¹' S) := by
        ext a
        constructor
        · rintro ⟨⟨b, hb⟩, hbS, hqab⟩
          have haU : q a ∈ U := hqab ▸ hb
          refine ⟨⟨a, haU⟩, ?_, rfl⟩
          have hsub : (⟨q a, haU⟩ : U) = ⟨b, hb⟩ := Subtype.ext hqab.symm
          rwa [Set.mem_preimage, hsub]
        · rintro ⟨⟨a', ha'U⟩, ha'S, rfl⟩
          exact ⟨⟨q a', ha'U⟩, ha'S, rfl⟩
      have hOpenB : IsOpen (Subtype.val '' S) := by
        rw [isQuotientMap_isOpen_iff hq, hEq]
        exact hImgOpen
      have hPre : Subtype.val ⁻¹' (Subtype.val '' S) = S :=
        Set.preimage_image_eq S Subtype.val_injective
      rw [← hPre]
      exact hOpenB.preimage continuous_subtype_val
  · intro ⟨b, hb⟩
    rcases hq.surjective b with ⟨a, rfl⟩
    exact ⟨⟨a, hb⟩, rfl⟩

private lemma unitI_compact_nbhd {u₀ : UnitI} {J : Set UnitI} (hJ : IsOpen J) (hu₀ : u₀ ∈ J) :
    ∃ N : Set UnitI, IsCompact N ∧ N ⊆ J ∧ u₀ ∈ interior N := by
  rw [isOpen_induced_iff] at hJ
  rcases hJ with ⟨V, hVopen, hVeq⟩
  have hu₀V : u₀.1 ∈ V := by
    have : u₀ ∈ Subtype.val ⁻¹' V := by rwa [hVeq]
    exact this
  rw [Metric.isOpen_iff] at hVopen
  rcases hVopen u₀.1 hu₀V with ⟨ε, hεpos, hBall⟩
  let δ : ℝ := ε / 2
  have hδeq : δ = ε / 2 := rfl
  have hδpos : 0 < δ := half_pos hεpos
  let N : Set UnitI := Subtype.val ⁻¹' Set.Icc (u₀.1 - δ) (u₀.1 + δ)
  have hNclosed : IsClosed N := isClosed_Icc.preimage continuous_subtype_val
  have hCompactUnitI : CompactSpace UnitI := isCompact_iff_compactSpace.mp isCompact_Icc
  have hNcompact : IsCompact N := hNclosed.isCompact
  have hNsub : N ⊆ J := by
    intro u hu
    rw [← hVeq]
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : u₀.1 - δ ≤ u.1 := hu.1
    have h2 : u.1 ≤ u₀.1 + δ := hu.2
    constructor <;> linarith
  have hOpenSub : IsOpen (Subtype.val ⁻¹' Set.Ioo (u₀.1 - δ) (u₀.1 + δ) : Set UnitI) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hSubN : (Subtype.val ⁻¹' Set.Ioo (u₀.1 - δ) (u₀.1 + δ) : Set UnitI) ⊆ N :=
    fun _ hu => ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hu₀Int : u₀ ∈ interior N :=
    interior_maximal hSubN hOpenSub ⟨by linarith, by linarith⟩
  exact ⟨N, hNcompact, hNsub, hu₀Int⟩

private lemma isQuotientMap_prod_unitI {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (fun p : A × UnitI => (q p.1, p.2)) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨⟨?_⟩, ?_⟩
  · ext W
    constructor
    · intro hW
      exact hW.preimage (hq.continuous.prodMap continuous_id)
    · intro hPre
      rw [isOpen_iff_forall_mem_open]
      intro ⟨b₀, u₀⟩ hmem
      rcases hq.surjective b₀ with ⟨a₀, rfl⟩
      have ha₀ : (a₀, u₀) ∈ (fun p : A × UnitI => (q p.1, p.2)) ⁻¹' W := hmem
      rcases isOpen_prod_iff.mp hPre a₀ u₀ ha₀ with ⟨U₀, J, hU₀, hJ, ha₀U₀, hu₀J, hSub⟩
      rcases unitI_compact_nbhd hJ hu₀J with ⟨N, hNcomp, hNsub, hu₀Int⟩
      let V : Set B := { b : B | ∀ u ∈ N, (b, u) ∈ W }
      have hVopen : IsOpen V := by
        rw [isQuotientMap_isOpen_iff hq, isOpen_iff_forall_mem_open]
        intro a ha
        have hCover : ∀ u : UnitI,
            ∃ Uu : Set A, ∃ Ju : Set UnitI, IsOpen Uu ∧ IsOpen Ju ∧
              (u ∈ N → a ∈ Uu ∧ u ∈ Ju ∧
                Uu ×ˢ Ju ⊆ (fun p : A × UnitI => (q p.1, p.2)) ⁻¹' W) := by
          intro u
          by_cases hu : u ∈ N
          · rcases isOpen_prod_iff.mp hPre a u (ha u hu) with ⟨Uu, Ju, h1, h2, h3, h4, h5⟩
            exact ⟨Uu, Ju, h1, h2, fun _ => ⟨h3, h4, h5⟩⟩
          · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, fun h => (hu h).elim⟩
        choose Uu Ju hUuOpen hJuOpen hSpec using hCover
        have hNcover : N ⊆ ⋃ u ∈ N, Ju u := by
          intro u hu
          exact Set.mem_iUnion₂.mpr ⟨u, hu, (hSpec u hu).2.1⟩
        have hFin := hNcomp.elim_finite_subcover_image (fun u _ => hJuOpen u) hNcover
        rcases hFin with ⟨t, htSub, htFin, htCov⟩
        let Ua : Set A := ⋂ u ∈ t, Uu u
        have hUaOpen : IsOpen Ua :=
          htFin.isOpen_biInter (fun u _ => hUuOpen u)
        have haUa : a ∈ Ua :=
          Set.mem_iInter₂.mpr (fun u hu => (hSpec u (htSub hu)).1)
        refine ⟨Ua, ?_, hUaOpen, haUa⟩
        intro a' ha' u huN
        rcases Set.mem_iUnion₂.mp (htCov huN) with ⟨v, hv, huJv⟩
        have ha'Uv : a' ∈ Uu v := Set.mem_iInter₂.mp ha' v hv
        exact (hSpec v (htSub hv)).2.2 (Set.mk_mem_prod ha'Uv huJv)
      have hqb₀V : q a₀ ∈ V := fun u hu => hSub (Set.mk_mem_prod ha₀U₀ (hNsub hu))
      refine ⟨V ×ˢ interior N, ?_, hVopen.prod isOpen_interior, ⟨hqb₀V, hu₀Int⟩⟩
      rintro ⟨b, u⟩ ⟨hb, hu⟩
      exact hb u (interior_subset hu)
  · intro ⟨b, u⟩
    rcases hq.surjective b with ⟨a, rfl⟩
    exact ⟨(a, u), rfl⟩

/-! ### Section 3: Complement weight and characterization of `|B| ⊆ |X|` -/

private noncomputable def rawComplWeight {X : SSet} (B : SubSSet X) (p : RawReal X) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (p.1 + 1) => ¬ B.mem 0 (X.vertex p.2.1 i)), p.2.2.1 i

private lemma rawComplWeight_nonneg {X : SSet} (B : SubSSet X) (p : RawReal X) :
    0 ≤ rawComplWeight B p :=
  Finset.sum_nonneg (fun i _ => p.2.2.2.1 i)

private lemma rawComplWeight_push {X : SSet} (B : SubSSet X) {m n : ℕ}
    (α : MonoMap m n) (x : X.obj n) (t : StdSimplex m) :
    rawComplWeight B ⟨n, x, pushSimplex α t⟩ = rawComplWeight B ⟨m, X.map α x, t⟩ := by
  unfold rawComplWeight pushSimplex
  dsimp only
  have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => ¬ B.mem 0 (X.vertex x j)),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => α.toFun i = j), t.1 i =
      ∑ i ∈ (Finset.univ.filter (fun i : Fin (m + 1) => ¬ B.mem 0 (X.vertex (X.map α x) i))).filter
        (fun i => α.toFun i = j), t.1 i := by
    intro j hj
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [vertex_map]
    constructor
    · intro hEq
      refine ⟨?_, hEq⟩
      rw [hEq]
      exact (Finset.mem_filter.mp hj).2
    · exact And.right
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_fiberwise_of_maps_to (g := α.toFun) ?_ _
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rwa [vertex_map] at hi

private noncomputable def complWeight {X : SSet} (B : SubSSet X) : GeomReal X → ℝ :=
  Quot.lift (rawComplWeight B) (by
    intro a b h
    cases h with
    | step α x t => exact rawComplWeight_push B α x t)

private lemma complWeight_nonneg {X : SSet} (B : SubSSet X) (p : GeomReal X) :
    0 ≤ complWeight B p := by
  rcases geomReal_exists_rep p with ⟨a, rfl⟩
  exact rawComplWeight_nonneg B a

private lemma continuous_complWeight {X : SSet} (B : SubSSet X) :
    Continuous (complWeight B) := by
  refine continuous_from_geomReal (complWeight B) (fun n x => ?_)
  change Continuous (fun t : StdSimplex n =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i)), t.1 i)
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact (continuous_apply i).comp continuous_subtype_val

private lemma complWeight_eq_zero_of_mem {X : SSet} (B : SubSSet X) {p : GeomReal X}
    (hp : p ∈ realizeSubSet B) : complWeight B p = 0 := by
  rcases hp with ⟨q, rfl⟩
  rcases geomReal_exists_rep q with ⟨⟨n, ⟨x, hBx⟩, t⟩, rfl⟩
  change rawComplWeight B ⟨n, x, t⟩ = 0
  unfold rawComplWeight
  have hEmpty : Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    push Not
    exact B.closed (MonoMap.const i) x hBx
  rw [hEmpty, Finset.sum_empty]

private lemma mem_realizeSubSet_of_complWeight_eq_zero {X : SSet} (B : SubSSet X)
    (hFull : IsFullSubSSet B) {p : GeomReal X} (hw : complWeight B p = 0) :
    p ∈ realizeSubSet B := by
  rcases geomReal_exists_rep p with ⟨⟨n, x, t⟩, rfl⟩
  change rawComplWeight B ⟨n, x, t⟩ = 0 at hw
  have hwSum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i)), t.1 i = 0 :=
    hw
  have ht0 : ∀ i : Fin (n + 1), ¬ B.mem 0 (X.vertex x i) → t.1 i = 0 := by
    intro i hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => ¬ B.mem 0 (X.vertex x j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => t.2.1 j)).mp hwSum i hmem
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => B.mem 0 (X.vertex x i))
  have hSumS : ∑ i ∈ S, t.1 i = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (n + 1) => B.mem 0 (X.vertex x i)) t.1
    rw [hwSum, add_zero] at hsplit
    rw [hsplit, t.2.2]
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    rw [hEmp, Finset.sum_empty] at hSumS
    exact zero_ne_one hSumS
  let ι : MonoMap (S.card - 1) n := finsetEmb S hSne
  let y : X.obj (S.card - 1) := X.map ι x
  have hBy : B.mem (S.card - 1) y := by
    rw [hFull (S.card - 1) y]
    intro j
    rw [vertex_map]
    exact (Finset.mem_filter.mp (finsetEmb_mem S hSne j)).2
  let s : StdSimplex (S.card - 1) := ⟨fun j => t.1 (ι.toFun j), ⟨fun j => t.2.1 (ι.toFun j), by
    have hBij : ∑ j : Fin ((S.card - 1) + 1), t.1 (ι.toFun j) = ∑ i ∈ S, t.1 i := by
      refine Finset.sum_bij (fun j _ => ι.toFun j) (fun j _ => finsetEmb_mem S hSne j)
        (fun _ _ _ _ h => finsetEmb_injective S hSne h) ?_ (fun _ _ => rfl)
      intro i hi
      have hiR : i ∈ Set.range ι.toFun := by rwa [finsetEmb_range S hSne]
      rcases hiR with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_univ j, rfl⟩
    rw [hBij, hSumS]⟩⟩
  have hPush : pushSimplex ι s = t := by
    refine stdSimplex_ext (fun i => ?_)
    change ∑ j ∈ Finset.univ.filter (fun j : Fin ((S.card - 1) + 1) => ι.toFun j = i),
      t.1 (ι.toFun j) = t.1 i
    by_cases hi : i ∈ S
    · have hiR : i ∈ Set.range ι.toFun := by rwa [finsetEmb_range S hSne]
      rcases hiR with ⟨j₀, rfl⟩
      have hFilt : Finset.univ.filter (fun j : Fin ((S.card - 1) + 1) => ι.toFun j = ι.toFun j₀) =
          {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (finsetEmb_injective S hSne).eq_iff
      rw [hFilt, Finset.sum_singleton]
    · have hNotB : ¬ B.mem 0 (X.vertex x i) := by
        intro hB
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hB⟩)
      have hFilt : Finset.univ.filter (fun j : Fin ((S.card - 1) + 1) => ι.toFun j = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hEq
        apply hi
        rw [← hEq]
        exact finsetEmb_mem S hSne j
      rw [hFilt, Finset.sum_empty, ht0 i hNotB]
  refine ⟨geomMk ⟨S.card - 1, ⟨y, hBy⟩, s⟩, ?_⟩
  change geomMk ⟨S.card - 1, y, s⟩ = geomMk ⟨n, x, t⟩
  rw [← hPush]
  exact (Quot.sound (GeomRel.step ι x s)).symm

private lemma complWeight_pos_iff {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (p : GeomReal X) :
    p ∉ realizeSubSet B ↔ 0 < complWeight B p := by
  constructor
  · intro hp
    have hnn := complWeight_nonneg B p
    rcases lt_or_eq_of_le hnn with hpos | heq
    · exact hpos
    · exfalso
      exact hp (mem_realizeSubSet_of_complWeight_eq_zero B hFull heq.symm)
  · intro hpos hp
    linarith [complWeight_eq_zero_of_mem B hp]

private lemma isOpen_compl_realizeSubSet {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B) :
    IsOpen { p : GeomReal X | p ∉ realizeSubSet B } := by
  have hEq : { p : GeomReal X | p ∉ realizeSubSet B } =
      complWeight B ⁻¹' Set.Ioi (0 : ℝ) := by
    ext p
    exact complWeight_pos_iff B hFull p
  rw [hEq]
  exact isOpen_Ioi.preimage (continuous_complWeight B)

/-! ### Section 4: Canonical inclusion `i` and retraction `r` -/

private lemma complWeight_of_complSub {X : SSet} (B : SubSSet X)
    (q : GeomReal (complSubSSet B).toSSet) :
    complWeight B (GeomReal.map (complSubSSet B).inclHom q) = 1 := by
  rcases geomReal_exists_rep q with ⟨⟨n, ⟨x, hCx⟩, t⟩, rfl⟩
  change rawComplWeight B ⟨n, x, t⟩ = 1
  unfold rawComplWeight
  have hAll : Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i)) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro i _
    exact hCx i
  rw [hAll]
  exact t.2.2

private def canonicalIncl {X : SSet} (B : SubSSet X) :
    GeomReal (complSubSSet B).toSSet → RealCompl X B :=
  fun q => ⟨GeomReal.map (complSubSSet B).inclHom q, fun hmem => by
    have h0 := complWeight_eq_zero_of_mem B hmem
    have h1 := complWeight_of_complSub B q
    linarith⟩

private lemma continuous_canonicalIncl {X : SSet} (B : SubSSet X) :
    Continuous (canonicalIncl B) :=
  (continuous_geomReal_map (complSubSSet B).inclHom).subtype_mk _

private noncomputable def complVerts {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i))

private lemma complVerts_nonempty {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n)
    (t : StdSimplex n) (hW : 0 < rawComplWeight B ⟨n, x, t⟩) :
    (complVerts B x).Nonempty := by
  by_contra hEmp
  rw [Finset.not_nonempty_iff_eq_empty] at hEmp
  change 0 < ∑ i ∈ complVerts B x, t.1 i at hW
  rw [hEmp, Finset.sum_empty] at hW
  exact lt_irrefl 0 hW

private noncomputable abbrev complEmb {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n)
    (hNe : (complVerts B x).Nonempty) :
    MonoMap ((complVerts B x).card - 1) n :=
  finsetEmb (complVerts B x) hNe

private lemma complEmb_mem_complSub {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n)
    (hNe : (complVerts B x).Nonempty) :
    (complSubSSet B).mem ((complVerts B x).card - 1) (X.map (complEmb B x hNe) x) := by
  intro j
  rw [vertex_map]
  exact (Finset.mem_filter.mp (finsetEmb_mem (complVerts B x) hNe j)).2

private noncomputable def retractSimplex {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n)
    (t : StdSimplex n) (hW : 0 < rawComplWeight B ⟨n, x, t⟩) :
    StdSimplex ((complVerts B x).card - 1) :=
  let hNe := complVerts_nonempty B x t hW
  let ι := complEmb B x hNe
  let W := rawComplWeight B ⟨n, x, t⟩
  ⟨fun j => t.1 (ι.toFun j) / W,
   ⟨fun j => div_nonneg (t.2.1 (ι.toFun j)) (le_of_lt hW), by
     dsimp only
     rw [← sum_div_eq]
     have hBij : ∑ j : Fin (((complVerts B x).card - 1) + 1), t.1 (ι.toFun j) = W := by
       change ∑ j, t.1 (ι.toFun j) = ∑ i ∈ complVerts B x, t.1 i
       refine Finset.sum_bij (fun j _ => ι.toFun j)
         (fun j _ => finsetEmb_mem (complVerts B x) hNe j)
         (fun _ _ _ _ h => finsetEmb_injective (complVerts B x) hNe h) ?_ (fun _ _ => rfl)
       intro i hi
       have hiR : i ∈ Set.range ι.toFun := by
         rw [finsetEmb_range (complVerts B x) hNe]
         exact hi
       rcases hiR with ⟨j, rfl⟩
       exact ⟨j, Finset.mem_univ j, rfl⟩
     rw [hBij, div_self (ne_of_gt hW)]⟩⟩

private noncomputable def rawRetract {X : SSet} (B : SubSSet X) (a : RawReal X)
    (hW : 0 < rawComplWeight B a) : GeomReal (complSubSSet B).toSSet :=
  let hNe := complVerts_nonempty B a.2.1 a.2.2 hW
  geomMk
    ⟨(complVerts B a.2.1).card - 1,
     ⟨X.map (complEmb B a.2.1 hNe) a.2.1, complEmb_mem_complSub B a.2.1 hNe⟩,
     retractSimplex B a.2.1 a.2.2 hW⟩

private lemma rawRetract_step {X : SSet} (B : SubSSet X) {m n : ℕ}
    (α : MonoMap m n) (x : X.obj n) (t : StdSimplex m)
    (hW1 : 0 < rawComplWeight B ⟨n, x, pushSimplex α t⟩)
    (hW2 : 0 < rawComplWeight B ⟨m, X.map α x, t⟩) :
    rawRetract B ⟨n, x, pushSimplex α t⟩ hW1 = rawRetract B ⟨m, X.map α x, t⟩ hW2 := by
  have hW_eq : rawComplWeight B ⟨n, x, pushSimplex α t⟩ = rawComplWeight B ⟨m, X.map α x, t⟩ :=
    rawComplWeight_push B α x t
  let hNe_n := complVerts_nonempty B x (pushSimplex α t) hW1
  let hNe_m := complVerts_nonempty B (X.map α x) t hW2
  let ι_n := complEmb B x hNe_n
  let ι_m := complEmb B (X.map α x) hNe_m
  have hMapIn : ∀ a : Fin (((complVerts B (X.map α x)).card - 1) + 1),
      α.toFun (ι_m.toFun a) ∈ Set.range ι_n.toFun := by
    intro a
    rw [finsetEmb_range (complVerts B x) hNe_n]
    have ha := (Finset.mem_filter.mp (finsetEmb_mem (complVerts B (X.map α x)) hNe_m a)).2
    rw [vertex_map] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  let βFun : Fin (((complVerts B (X.map α x)).card - 1) + 1) →
      Fin (((complVerts B x).card - 1) + 1) :=
    fun a => Classical.choose (hMapIn a)
  have hβSpec : ∀ a, ι_n.toFun (βFun a) = α.toFun (ι_m.toFun a) :=
    fun a => Classical.choose_spec (hMapIn a)
  have hβMono : ∀ a₁ a₂, a₁ ≤ a₂ → βFun a₁ ≤ βFun a₂ := by
    intro a₁ a₂ hle
    have h1 : ι_n.toFun (βFun a₁) ≤ ι_n.toFun (βFun a₂) := by
      rw [hβSpec, hβSpec]
      exact α.mono _ _ (ι_m.mono _ _ hle)
    exact (finsetEmb_le_iff (complVerts B x) hNe_n _ _).mp h1
  let β : MonoMap ((complVerts B (X.map α x)).card - 1) ((complVerts B x).card - 1) :=
    ⟨βFun, hβMono⟩
  have hComp : MonoMap.comp ι_n β = MonoMap.comp α ι_m :=
    monoMap_ext (funext hβSpec)
  have hSimplexEq : pushSimplex β (retractSimplex B (X.map α x) t hW2) =
      retractSimplex B x (pushSimplex α t) hW1 := by
    refine stdSimplex_ext (fun b => ?_)
    change ∑ a ∈ Finset.univ.filter (fun a => βFun a = b),
        (t.1 (ι_m.toFun a) / rawComplWeight B ⟨m, X.map α x, t⟩) =
      (∑ i ∈ Finset.univ.filter (fun i => α.toFun i = ι_n.toFun b), t.1 i) /
        rawComplWeight B ⟨n, x, pushSimplex α t⟩
    rw [← sum_div_eq, hW_eq]
    congr 1
    refine Finset.sum_bij (fun a _ => ι_m.toFun a) ?_
      (fun _ _ _ _ h => finsetEmb_injective (complVerts B (X.map α x)) hNe_m h) ?_
      (fun _ _ => rfl)
    · intro a ha
      have hβeq : βFun a = b := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hβSpec, hβeq]
    · intro i hi
      have hαi : α.toFun i = ι_n.toFun b := (Finset.mem_filter.mp hi).2
      have hiT : i ∈ complVerts B (X.map α x) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [vertex_map, hαi]
        exact (Finset.mem_filter.mp (finsetEmb_mem (complVerts B x) hNe_n b)).2
      have hiR : i ∈ Set.range ι_m.toFun := by
        rw [finsetEmb_range (complVerts B (X.map α x)) hNe_m]
        exact hiT
      rcases hiR with ⟨a, rfl⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      apply finsetEmb_injective (complVerts B x) hNe_n
      exact (hβSpec a).trans hαi
  let y_n : (complSubSSet B).toSSet.obj ((complVerts B x).card - 1) :=
    ⟨X.map ι_n x, complEmb_mem_complSub B x hNe_n⟩
  have hObjEq : (complSubSSet B).toSSet.map β y_n =
      ⟨X.map ι_m (X.map α x), complEmb_mem_complSub B (X.map α x) hNe_m⟩ := by
    apply Subtype.ext
    change X.map β (X.map ι_n x) = X.map ι_m (X.map α x)
    rw [← X.map_comp, ← X.map_comp, hComp]
  unfold rawRetract
  dsimp only
  rw [← hSimplexEq, ← hObjEq]
  exact Quot.sound (GeomRel.step β y_n (retractSimplex B (X.map α x) t hW2))

private noncomputable def retractOpt {X : SSet} (B : SubSSet X) :
    GeomReal X → Option (GeomReal (complSubSSet B).toSSet) :=
  Quot.lift (fun a => if h : 0 < rawComplWeight B a then some (rawRetract B a h) else none) (by
    intro a b hrel
    cases hrel with
    | @step m n α x t =>
      have hW_eq := rawComplWeight_push B α x t
      by_cases h1 : 0 < rawComplWeight B ⟨n, x, pushSimplex α t⟩
      · have h2 : 0 < rawComplWeight B ⟨m, X.map α x, t⟩ := hW_eq ▸ h1
        rw [dif_pos h1, dif_pos h2, rawRetract_step B α x t h1 h2]
      · have h2 : ¬ 0 < rawComplWeight B ⟨m, X.map α x, t⟩ := hW_eq ▸ h1
        rw [dif_neg h1, dif_neg h2])

private lemma retractOpt_isSome {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (p : RealCompl X B) : (retractOpt B p.1).isSome := by
  rcases p with ⟨p, hp⟩
  rcases geomReal_exists_rep p with ⟨a, rfl⟩
  have hW : 0 < rawComplWeight B a := (complWeight_pos_iff B hFull (geomMk a)).mp hp
  change (if h : 0 < rawComplWeight B a then some (rawRetract B a h) else none).isSome
  rw [dif_pos hW]
  rfl

private noncomputable def canonicalRetract {X : SSet} (B : SubSSet X)
    (hFull : IsFullSubSSet B) (p : RealCompl X B) : GeomReal (complSubSSet B).toSSet :=
  (retractOpt B p.1).get (retractOpt_isSome B hFull p)

private lemma canonicalRetract_mk {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (a : RawReal X) (ha : geomMk a ∉ realizeSubSet B) :
    canonicalRetract B hFull ⟨geomMk a, ha⟩ =
      rawRetract B a ((complWeight_pos_iff B hFull (geomMk a)).mp ha) := by
  unfold canonicalRetract
  have hW : 0 < rawComplWeight B a := (complWeight_pos_iff B hFull (geomMk a)).mp ha
  have hOpt : retractOpt B (geomMk a) = some (rawRetract B a hW) := by
    change (if h : 0 < rawComplWeight B a then some (rawRetract B a h) else none) = _
    rw [dif_pos hW]
  simp [hOpt]

private lemma isOpen_rawSlice {X : SSet} (n : ℕ) (x : X.obj n) :
    @IsOpen (RawReal X) (rawTop X) { a : RawReal X | ∃ h : a.1 = n, h ▸ a.2.1 = x } := by
  let _ : ∀ k, TopologicalSpace (X.obj k × StdSimplex k) := rawFiberTop X
  rw [isOpen_sigma_iff]
  intro k
  by_cases hkn : k = n
  · subst hkn
    have hEq : Sigma.mk k ⁻¹' { a : RawReal X | ∃ h : a.1 = k, h ▸ a.2.1 = x } =
        ({x} : Set (X.obj k)) ×ˢ Set.univ := by
      ext ⟨x', t⟩; simp
    rw [hEq]
    let _ : TopologicalSpace (X.obj k) := ⊥
    exact (show IsOpen ({x} : Set (X.obj k)) from trivial).prod isOpen_univ
  · have hEq : Sigma.mk k ⁻¹' { a : RawReal X | ∃ h : a.1 = n, h ▸ a.2.1 = x } = ∅ := by
      ext ⟨x', t⟩; simp [hkn]
    rw [hEq]
    exact isOpen_empty

private lemma isOpen_rawSlice_simplex {X : SSet} (n : ℕ) {V : Set (StdSimplex n)} (hV : IsOpen V) :
    @IsOpen (RawReal X) (rawTop X) { a : RawReal X | ∃ h : a.1 = n, (h ▸ a.2.2 : StdSimplex n) ∈ V } := by
  let _ : ∀ k, TopologicalSpace (X.obj k × StdSimplex k) := rawFiberTop X
  rw [isOpen_sigma_iff]
  intro k
  by_cases hkn : k = n
  · subst hkn
    have hEq : Sigma.mk k ⁻¹' { a : RawReal X | ∃ h : a.1 = k, (h ▸ a.2.2 : StdSimplex k) ∈ V } =
        Set.univ ×ˢ V := by
      ext ⟨x', t⟩; simp
    rw [hEq]
    let _ : TopologicalSpace (X.obj k) := ⊥
    exact isOpen_univ.prod hV
  · have hEq : Sigma.mk k ⁻¹' { a : RawReal X | ∃ h : a.1 = n, (h ▸ a.2.2 : StdSimplex n) ∈ V } = ∅ := by
      ext ⟨x', t⟩; simp [hkn]
    rw [hEq]
    exact isOpen_empty

private lemma continuous_canonicalRetract {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B) :
    Continuous (canonicalRetract B hFull) := by
  let _ : ∀ k, TopologicalSpace (X.obj k × StdSimplex k) := rawFiberTop X
  have hqU := isQuotientMap_restrict_open (isQuotientMap_geomReal X)
    (isOpen_compl_realizeSubSet B hFull)
  rw [hqU.continuous_iff]
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨n, x, t₀⟩, ht₀⟩
  have hW₀ : 0 < rawComplWeight B ⟨n, x, t₀⟩ :=
    (complWeight_pos_iff B hFull (geomMk ⟨n, x, t₀⟩)).mp ht₀
  let hNe := complVerts_nonempty B x t₀ hW₀
  let ι := complEmb B x hNe
  let Nset : Set { a : RawReal X // geomMk a ∉ realizeSubSet B } :=
    { a | ∃ h : a.1.1 = n, h ▸ a.1.2.1 = x }
  have hNopen : IsOpen Nset := (isOpen_rawSlice n x).preimage continuous_subtype_val
  have hMemN : (⟨⟨n, x, t₀⟩, ht₀⟩ :
      { a : RawReal X // geomMk a ∉ realizeSubSet B }) ∈ Nset :=
    ⟨rfl, rfl⟩
  let projT : Nset → StdSimplex n := fun a => a.2.1 ▸ a.1.1.2.2
  have hProjCont : Continuous projT := by
    rw [continuous_def]
    intro V hV
    rw [isOpen_induced_iff]
    refine ⟨Subtype.val ⁻¹' { a : RawReal X | ∃ h : a.1 = n, (h ▸ a.2.2 : StdSimplex n) ∈ V },
      (isOpen_rawSlice_simplex n hV).preimage continuous_subtype_val, ?_⟩
    ext ⟨⟨⟨k, x', t⟩, ha⟩, ⟨hkn, hxx⟩⟩
    subst hkn
    simp [projT]
  let wMap : Nset → ℝ := fun a => ∑ i ∈ complVerts B x, (projT a).1 i
  have hwCont : Continuous wMap :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_subtype_val.comp hProjCont))
  have hwPos : ∀ a : Nset, 0 < wMap a := by
    rintro ⟨⟨⟨k, x', t⟩, ha⟩, ⟨hkn, hxx⟩⟩
    subst hkn
    dsimp only at hxx
    subst hxx
    have hW : 0 < rawComplWeight B ⟨k, x', t⟩ :=
      (complWeight_pos_iff B hFull (geomMk ⟨k, x', t⟩)).mp ha
    simpa [wMap, projT, rawComplWeight, complVerts] using hW
  let simplexMap : Nset → StdSimplex ((complVerts B x).card - 1) := fun a =>
    ⟨fun j => (projT a).1 (ι.toFun j) / wMap a, by
      rcases a with ⟨⟨⟨k, x', t⟩, ha⟩, ⟨hkn, hxx⟩⟩
      subst hkn
      dsimp only at hxx
      subst hxx
      have hW : 0 < rawComplWeight B ⟨k, x', t⟩ :=
        (complWeight_pos_iff B hFull (geomMk ⟨k, x', t⟩)).mp ha
      exact (retractSimplex B x' t hW).2⟩
  have hSimplexCont : Continuous simplexMap := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi (fun j => ?_)
    exact (((continuous_apply (ι.toFun j)).comp (continuous_subtype_val.comp hProjCont)).div
      hwCont (fun a => ne_of_gt (hwPos a)))
  let y₀ : (complSubSSet B).toSSet.obj ((complVerts B x).card - 1) :=
    ⟨X.map ι x, complEmb_mem_complSub B x hNe⟩
  have hCompCont : Continuous (fun a : Nset =>
      geomMk (X := (complSubSSet B).toSSet)
        ⟨(complVerts B x).card - 1, y₀, simplexMap a⟩) :=
    (continuous_geomReal_mk_slice ((complVerts B x).card - 1) y₀).comp hSimplexCont
  have hOnN : ContinuousOn (canonicalRetract B hFull ∘
      (fun a : { a : RawReal X // geomMk a ∉ realizeSubSet B } =>
        (⟨geomMk a.1, a.2⟩ : RealCompl X B))) Nset := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : Nset.domRestrict (canonicalRetract B hFull ∘
        (fun a : { a : RawReal X // geomMk a ∉ realizeSubSet B } =>
          (⟨geomMk a.1, a.2⟩ : RealCompl X B))) =
        (fun a : Nset =>
          geomMk (X := (complSubSSet B).toSSet)
            ⟨(complVerts B x).card - 1, y₀, simplexMap a⟩) := by
      ext ⟨⟨⟨k, x', t⟩, ha⟩, ⟨hkn, hxx⟩⟩
      subst hkn
      dsimp only at hxx
      subst hxx
      change canonicalRetract B hFull ⟨geomMk ⟨k, x', t⟩, ha⟩ = _
      rw [canonicalRetract_mk B hFull ⟨k, x', t⟩ ha]
      unfold rawRetract
      rfl
    rw [hEq]
    exact hCompCont
  exact hOnN.continuousAt (hNopen.mem_nhds hMemN)

private lemma canonicalRetract_incl {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (q : GeomReal (complSubSSet B).toSSet) :
    canonicalRetract B hFull (canonicalIncl B q) = q := by
  rcases geomReal_exists_rep q with ⟨⟨n, ⟨x, hCx⟩, t⟩, rfl⟩
  have hNotMem : geomMk ⟨n, x, t⟩ ∉ realizeSubSet B :=
    (canonicalIncl B (geomMk ⟨n, ⟨x, hCx⟩, t⟩)).2
  change canonicalRetract B hFull ⟨geomMk ⟨n, x, t⟩, hNotMem⟩ =
    geomMk (X := (complSubSSet B).toSSet) ⟨n, ⟨x, hCx⟩, t⟩
  rw [canonicalRetract_mk B hFull ⟨n, x, t⟩ hNotMem]
  unfold rawRetract
  dsimp only
  have hAll : complVerts B x = Finset.univ := by
    unfold complVerts
    rw [Finset.filter_eq_self]
    intro i _
    exact hCx i
  have hW1 : rawComplWeight B ⟨n, x, t⟩ = 1 := by
    unfold rawComplWeight
    change ∑ i ∈ complVerts B x, t.1 i = 1
    rw [hAll]
    exact t.2.2
  have hWpos : 0 < rawComplWeight B ⟨n, x, t⟩ := by rw [hW1]; exact zero_lt_one
  have hNe := complVerts_nonempty B x t hWpos
  let ι := complEmb B x hNe
  have hPush : pushSimplex ι (retractSimplex B x t hWpos) = t := by
    refine stdSimplex_ext (fun i => ?_)
    change ∑ j ∈ Finset.univ.filter (fun j => ι.toFun j = i),
      (t.1 (ι.toFun j) / rawComplWeight B ⟨n, x, t⟩) = t.1 i
    have hiR : i ∈ Set.range ι.toFun := by
      rw [finsetEmb_range (complVerts B x) hNe, hAll, Finset.coe_univ]
      trivial
    rcases hiR with ⟨j₀, rfl⟩
    have hFilt : Finset.univ.filter (fun j => ι.toFun j = ι.toFun j₀) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (finsetEmb_injective (complVerts B x) hNe).eq_iff
    rw [hFilt, Finset.sum_singleton, hW1, div_one]
  let xC : (complSubSSet B).toSSet.obj n := ⟨x, hCx⟩
  have hStep := (Quot.sound (GeomRel.step ι xC (retractSimplex B x t hWpos))).symm
  rw [hPush] at hStep
  exact hStep

/-! ### Section 5: Strong deformation retraction `H` -/

private noncomputable def deformSimplex {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n)
    (t : StdSimplex n) (hW : 0 < rawComplWeight B ⟨n, x, t⟩) (u : UnitI) : StdSimplex n :=
  let W := rawComplWeight B ⟨n, x, t⟩
  ⟨fun i =>
    if B.mem 0 (X.vertex x i) then
      (1 - u.1) * t.1 i
    else
      (1 - u.1) * t.1 i + u.1 * (t.1 i / W),
   ⟨fun i => by
      dsimp only
      have hu0 : 0 ≤ u.1 := u.2.1
      have hu1 : 0 ≤ 1 - u.1 := sub_nonneg.mpr u.2.2
      by_cases hB : B.mem 0 (X.vertex x i)
      · rw [if_pos hB]
        exact mul_nonneg hu1 (t.2.1 i)
      · rw [if_neg hB]
        exact add_nonneg (mul_nonneg hu1 (t.2.1 i))
          (mul_nonneg hu0 (div_nonneg (t.2.1 i) (le_of_lt hW))),
    by
      dsimp only
      have hSplit :
          ∑ i : Fin (n + 1),
            (if B.mem 0 (X.vertex x i) then (1 - u.1) * t.1 i
             else (1 - u.1) * t.1 i + u.1 * (t.1 i / W)) =
          ∑ i : Fin (n + 1), (1 - u.1) * t.1 i +
          ∑ i : Fin (n + 1), (if ¬ B.mem 0 (X.vertex x i) then u.1 * (t.1 i / W) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hB : B.mem 0 (X.vertex x i)
        · simp [hB]
        · simp [hB]
      rw [hSplit, ← Finset.mul_sum, t.2.2, mul_one, ← Finset.sum_filter,
        ← Finset.mul_sum, ← sum_div_eq]
      change (1 - u.1) + u.1 * (W / W) = 1
      rw [div_self (ne_of_gt hW), mul_one]
      ring⟩⟩

private lemma rawComplWeight_deform {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n)
    (t : StdSimplex n) (hW : 0 < rawComplWeight B ⟨n, x, t⟩) (u : UnitI) :
    rawComplWeight B ⟨n, x, deformSimplex B x t hW u⟩ =
      (1 - u.1) * rawComplWeight B ⟨n, x, t⟩ + u.1 := by
  unfold rawComplWeight deformSimplex
  dsimp only
  have hCong :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i)),
        (if B.mem 0 (X.vertex x i) then (1 - u.1) * t.1 i
         else (1 - u.1) * t.1 i + u.1 * (t.1 i / rawComplWeight B ⟨n, x, t⟩)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i)),
        ((1 - u.1) * t.1 i + u.1 * (t.1 i / rawComplWeight B ⟨n, x, t⟩)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_neg (Finset.mem_filter.mp hi).2]
  rw [hCong, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← sum_div_eq]
  change (1 - u.1) * rawComplWeight B ⟨n, x, t⟩ +
    u.1 * (rawComplWeight B ⟨n, x, t⟩ / rawComplWeight B ⟨n, x, t⟩) =
    (1 - u.1) * rawComplWeight B ⟨n, x, t⟩ + u.1
  rw [div_self (ne_of_gt hW), mul_one]

private lemma rawComplWeight_deform_pos {X : SSet} (B : SubSSet X) {n : ℕ} (x : X.obj n)
    (t : StdSimplex n) (hW : 0 < rawComplWeight B ⟨n, x, t⟩) (u : UnitI) :
    0 < rawComplWeight B ⟨n, x, deformSimplex B x t hW u⟩ := by
  rw [rawComplWeight_deform]
  rcases eq_or_lt_of_le u.2.1 with hu0 | hupos
  · rw [← hu0]; linarith
  · have h1 : 0 ≤ (1 - u.1) * rawComplWeight B ⟨n, x, t⟩ :=
      mul_nonneg (sub_nonneg.mpr u.2.2) (le_of_lt hW)
    linarith

private lemma pushSimplex_deform {X : SSet} (B : SubSSet X) {m n : ℕ}
    (α : MonoMap m n) (x : X.obj n) (t : StdSimplex m)
    (hW1 : 0 < rawComplWeight B ⟨n, x, pushSimplex α t⟩)
    (hW2 : 0 < rawComplWeight B ⟨m, X.map α x, t⟩) (u : UnitI) :
    pushSimplex α (deformSimplex B (X.map α x) t hW2 u) =
      deformSimplex B x (pushSimplex α t) hW1 u := by
  have hW_eq : rawComplWeight B ⟨n, x, pushSimplex α t⟩ = rawComplWeight B ⟨m, X.map α x, t⟩ :=
    rawComplWeight_push B α x t
  refine stdSimplex_ext (fun j => ?_)
  change ∑ i ∈ Finset.univ.filter (fun i => α.toFun i = j),
      (if B.mem 0 (X.vertex (X.map α x) i) then (1 - u.1) * t.1 i
       else (1 - u.1) * t.1 i + u.1 * (t.1 i / rawComplWeight B ⟨m, X.map α x, t⟩)) =
    if B.mem 0 (X.vertex x j) then
      (1 - u.1) * (∑ i ∈ Finset.univ.filter (fun i => α.toFun i = j), t.1 i)
    else
      (1 - u.1) * (∑ i ∈ Finset.univ.filter (fun i => α.toFun i = j), t.1 i) +
        u.1 * ((∑ i ∈ Finset.univ.filter (fun i => α.toFun i = j), t.1 i) /
          rawComplWeight B ⟨n, x, pushSimplex α t⟩)
  by_cases hBj : B.mem 0 (X.vertex x j)
  · rw [if_pos hBj, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hα : α.toFun i = j := (Finset.mem_filter.mp hi).2
    rw [vertex_map, hα, if_pos hBj]
  · rw [if_neg hBj, hW_eq, Finset.mul_sum, sum_div_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hα : α.toFun i = j := (Finset.mem_filter.mp hi).2
    rw [vertex_map, hα, if_neg hBj]

private noncomputable def deformTot {X : SSet} (B : SubSSet X) :
    GeomReal X → UnitI → GeomReal X :=
  Quot.lift
    (fun a u =>
      if h : 0 < rawComplWeight B a then
        geomMk ⟨a.1, a.2.1, deformSimplex B a.2.1 a.2.2 h u⟩
      else
        geomMk a)
    (by
      intro a b hrel
      funext u
      cases hrel with
      | @step m n α x t =>
        have hW_eq := rawComplWeight_push B α x t
        by_cases h1 : 0 < rawComplWeight B ⟨n, x, pushSimplex α t⟩
        · have h2 : 0 < rawComplWeight B ⟨m, X.map α x, t⟩ := hW_eq ▸ h1
          rw [dif_pos h1, dif_pos h2]
          change geomMk ⟨n, x, deformSimplex B x (pushSimplex α t) h1 u⟩ =
            geomMk ⟨m, X.map α x, deformSimplex B (X.map α x) t h2 u⟩
          rw [← pushSimplex_deform B α x t h1 h2 u]
          exact Quot.sound (GeomRel.step α x (deformSimplex B (X.map α x) t h2 u))
        · have h2 : ¬ 0 < rawComplWeight B ⟨m, X.map α x, t⟩ := hW_eq ▸ h1
          rw [dif_neg h1, dif_neg h2]
          exact Quot.sound (GeomRel.step α x t))

private lemma deformTot_mem_compl {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (p : RealCompl X B) (u : UnitI) :
    deformTot B p.1 u ∉ realizeSubSet B := by
  rw [complWeight_pos_iff B hFull]
  rcases p with ⟨p, hp⟩
  rcases geomReal_exists_rep p with ⟨a, rfl⟩
  have hW : 0 < rawComplWeight B a := (complWeight_pos_iff B hFull (geomMk a)).mp hp
  change 0 < complWeight B (if h : 0 < rawComplWeight B a then
      geomMk ⟨a.1, a.2.1, deformSimplex B a.2.1 a.2.2 h u⟩
    else geomMk a)
  rw [dif_pos hW]
  exact rawComplWeight_deform_pos B a.2.1 a.2.2 hW u

private noncomputable def canonicalHomotopy {X : SSet} (B : SubSSet X)
    (hFull : IsFullSubSSet B) (pu : RealCompl X B × UnitI) : RealCompl X B :=
  ⟨deformTot B pu.1.1 pu.2, deformTot_mem_compl B hFull pu.1 pu.2⟩

private lemma continuous_canonicalHomotopy {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B) :
    Continuous (canonicalHomotopy B hFull) := by
  let _ : ∀ k, TopologicalSpace (X.obj k × StdSimplex k) := rawFiberTop X
  have hqU := isQuotientMap_restrict_open (isQuotientMap_geomReal X)
    (isOpen_compl_realizeSubSet B hFull)
  have hqProd := isQuotientMap_prod_unitI hqU
  rw [hqProd.continuous_iff]
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨⟨n, x, t₀⟩, ht₀⟩, u₀⟩
  let Nset : Set ({ a : RawReal X // geomMk a ∉ realizeSubSet B } × UnitI) :=
    { p | ∃ h : p.1.1.1 = n, h ▸ p.1.1.2.1 = x }
  have hNopen : IsOpen Nset :=
    ((isOpen_rawSlice n x).preimage continuous_subtype_val).preimage continuous_fst
  have hMemN : ((⟨⟨n, x, t₀⟩, ht₀⟩ :
      { a : RawReal X // geomMk a ∉ realizeSubSet B }), u₀) ∈ Nset :=
    ⟨rfl, rfl⟩
  let projT : Nset → StdSimplex n := fun p => p.2.1 ▸ p.1.1.1.2.2
  have hProjCont : Continuous projT := by
    rw [continuous_def]
    intro V hV
    rw [isOpen_induced_iff]
    refine ⟨(fun p : { a : RawReal X // geomMk a ∉ realizeSubSet B } × UnitI =>
        p.1.1) ⁻¹' { a : RawReal X | ∃ h : a.1 = n, (h ▸ a.2.2 : StdSimplex n) ∈ V },
      (isOpen_rawSlice_simplex n hV).preimage (continuous_subtype_val.comp continuous_fst), ?_⟩
    ext ⟨⟨⟨⟨k, x', t⟩, ha⟩, u⟩, ⟨hkn, hxx⟩⟩
    subst hkn
    simp [projT]
  let coordMap : Nset → (Fin (n + 1) → ℝ) := fun p => (projT p).1
  have hCoordCont : Continuous coordMap := continuous_subtype_val.comp hProjCont
  let uMap : Nset → ℝ := fun p => p.1.2.1
  have huCont : Continuous uMap :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  let wMap : Nset → ℝ := fun p => ∑ i ∈ complVerts B x, coordMap p i
  have hwCont : Continuous wMap :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).comp hCoordCont)
  have hwPos : ∀ p : Nset, 0 < wMap p := by
    rintro ⟨⟨⟨⟨k, x', t⟩, ha⟩, u⟩, ⟨hkn, hxx⟩⟩
    subst hkn
    dsimp only at hxx
    subst hxx
    have hW : 0 < rawComplWeight B ⟨k, x', t⟩ :=
      (complWeight_pos_iff B hFull (geomMk ⟨k, x', t⟩)).mp ha
    simpa [wMap, coordMap, projT, rawComplWeight, complVerts] using hW
  let defMap : Nset → StdSimplex n := fun p =>
    ⟨fun i =>
      if B.mem 0 (X.vertex x i) then
        (1 - uMap p) * coordMap p i
      else
        (1 - uMap p) * coordMap p i + uMap p * (coordMap p i / wMap p),
     by
      rcases p with ⟨⟨⟨⟨k, x', t⟩, ha⟩, u⟩, ⟨hkn, hxx⟩⟩
      subst hkn
      dsimp only at hxx
      subst hxx
      have hW : 0 < rawComplWeight B ⟨k, x', t⟩ :=
        (complWeight_pos_iff B hFull (geomMk ⟨k, x', t⟩)).mp ha
      exact (deformSimplex B x' t hW u).2⟩
  have hDefCont : Continuous defMap := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi (fun i => ?_)
    by_cases hBi : B.mem 0 (X.vertex x i)
    · simp only [if_pos hBi]
      exact (continuous_const.sub huCont).mul ((continuous_apply i).comp hCoordCont)
    · simp only [if_neg hBi]
      exact ((continuous_const.sub huCont).mul ((continuous_apply i).comp hCoordCont)).add
        (huCont.mul (((continuous_apply i).comp hCoordCont).div hwCont (fun p => ne_of_gt (hwPos p))))
  have hCompCont : Continuous (fun p : Nset => geomMk ⟨n, x, defMap p⟩) :=
    (continuous_geomReal_mk_slice n x).comp hDefCont
  have hOnN : ContinuousOn
      (fun p : { a : RawReal X // geomMk a ∉ realizeSubSet B } × UnitI =>
        (canonicalHomotopy B hFull (⟨geomMk p.1.1, p.1.2⟩, p.2)).1) Nset := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : Nset.domRestrict
        (fun p : { a : RawReal X // geomMk a ∉ realizeSubSet B } × UnitI =>
          (canonicalHomotopy B hFull (⟨geomMk p.1.1, p.1.2⟩, p.2)).1) =
        (fun p : Nset => geomMk ⟨n, x, defMap p⟩) := by
      ext ⟨⟨⟨⟨k, x', t⟩, ha⟩, u⟩, ⟨hkn, hxx⟩⟩
      subst hkn
      dsimp only at hxx
      subst hxx
      have hW : 0 < rawComplWeight B ⟨k, x', t⟩ :=
        (complWeight_pos_iff B hFull (geomMk ⟨k, x', t⟩)).mp ha
      change (if h : 0 < rawComplWeight B ⟨k, x', t⟩ then
        geomMk ⟨k, x', deformSimplex B x' t h u⟩
      else geomMk ⟨k, x', t⟩) = _
      rw [dif_pos hW]
      rfl
    rw [hEq]
    exact hCompCont
  exact hOnN.continuousAt (hNopen.mem_nhds hMemN)

private lemma canonicalHomotopy_zero {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (p : RealCompl X B) :
    canonicalHomotopy B hFull (p, ⟨0, le_refl 0, zero_le_one⟩) = p := by
  apply Subtype.ext
  rcases p with ⟨p, hp⟩
  rcases geomReal_exists_rep p with ⟨⟨n, x, t⟩, rfl⟩
  have hW : 0 < rawComplWeight B ⟨n, x, t⟩ := (complWeight_pos_iff B hFull (geomMk ⟨n, x, t⟩)).mp hp
  let u0 : UnitI := ⟨0, le_refl 0, zero_le_one⟩
  change (if h : 0 < rawComplWeight B ⟨n, x, t⟩ then
      geomMk ⟨n, x, deformSimplex B x t h u0⟩
    else geomMk ⟨n, x, t⟩) = geomMk ⟨n, x, t⟩
  rw [dif_pos hW]
  refine congrArg (fun s => geomMk ⟨n, x, s⟩) (stdSimplex_ext fun i => ?_)
  unfold deformSimplex
  by_cases hB : B.mem 0 (X.vertex x i) <;> simp [hB, u0]

private lemma canonicalHomotopy_one {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (p : RealCompl X B) :
    canonicalHomotopy B hFull (p, ⟨1, zero_le_one, le_refl 1⟩) =
      canonicalIncl B (canonicalRetract B hFull p) := by
  apply Subtype.ext
  rcases p with ⟨p, hp⟩
  rcases geomReal_exists_rep p with ⟨⟨n, x, t⟩, rfl⟩
  have hW : 0 < rawComplWeight B ⟨n, x, t⟩ :=
    (complWeight_pos_iff B hFull (geomMk ⟨n, x, t⟩)).mp hp
  let u1 : UnitI := ⟨1, zero_le_one, le_refl 1⟩
  change deformTot B (geomMk ⟨n, x, t⟩) u1 =
    GeomReal.map (complSubSSet B).inclHom (canonicalRetract B hFull ⟨geomMk ⟨n, x, t⟩, hp⟩)
  rw [canonicalRetract_mk B hFull ⟨n, x, t⟩ hp]
  change (if h : 0 < rawComplWeight B ⟨n, x, t⟩ then
      geomMk ⟨n, x, deformSimplex B x t h u1⟩
    else geomMk ⟨n, x, t⟩) = _
  rw [dif_pos hW]
  let hNe := complVerts_nonempty B x t hW
  let ι := complEmb B x hNe
  have hPush : pushSimplex ι (retractSimplex B x t hW) = deformSimplex B x t hW u1 := by
    refine stdSimplex_ext (fun i => ?_)
    change ∑ j ∈ Finset.univ.filter (fun j => ι.toFun j = i),
        (t.1 (ι.toFun j) / rawComplWeight B ⟨n, x, t⟩) =
      if B.mem 0 (X.vertex x i) then (1 - 1) * t.1 i
      else (1 - 1) * t.1 i + 1 * (t.1 i / rawComplWeight B ⟨n, x, t⟩)
    by_cases hBi : B.mem 0 (X.vertex x i)
    · rw [if_pos hBi, sub_self, zero_mul]
      have hFilt : Finset.univ.filter (fun j => ι.toFun j = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hEq
        have hj : ¬ B.mem 0 (X.vertex x (ι.toFun j)) :=
          (Finset.mem_filter.mp (finsetEmb_mem (complVerts B x) hNe j)).2
        rw [hEq] at hj
        exact hj hBi
      rw [hFilt, Finset.sum_empty]
    · rw [if_neg hBi, sub_self, zero_mul, zero_add, one_mul]
      have hiR : i ∈ Set.range ι.toFun := by
        rw [finsetEmb_range (complVerts B x) hNe]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hBi⟩
      rcases hiR with ⟨j₀, rfl⟩
      have hFilt : Finset.univ.filter (fun j => ι.toFun j = ι.toFun j₀) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (finsetEmb_injective (complVerts B x) hNe).eq_iff
      rw [hFilt, Finset.sum_singleton]
  rw [← hPush]
  exact Quot.sound (GeomRel.step ι x (retractSimplex B x t hW))

private lemma canonicalHomotopy_rel {X : SSet} (B : SubSSet X) (hFull : IsFullSubSSet B)
    (q : GeomReal (complSubSSet B).toSSet) (u : UnitI) :
    canonicalHomotopy B hFull (canonicalIncl B q, u) = canonicalIncl B q := by
  apply Subtype.ext
  rcases geomReal_exists_rep q with ⟨⟨n, ⟨x, hCx⟩, t⟩, rfl⟩
  have hW1 : rawComplWeight B ⟨n, x, t⟩ = 1 := by
    unfold rawComplWeight
    have hAll : Finset.univ.filter (fun i : Fin (n + 1) => ¬ B.mem 0 (X.vertex x i)) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro i _
      exact hCx i
    rw [hAll]
    exact t.2.2
  have hW : 0 < rawComplWeight B ⟨n, x, t⟩ := by rw [hW1]; exact zero_lt_one
  change (if h : 0 < rawComplWeight B ⟨n, x, t⟩ then
      geomMk ⟨n, x, deformSimplex B x t h u⟩
    else geomMk ⟨n, x, t⟩) = geomMk ⟨n, x, t⟩
  rw [dif_pos hW]
  refine congrArg (fun s => geomMk ⟨n, x, s⟩) (stdSimplex_ext fun i => ?_)
  unfold deformSimplex
  dsimp only
  rw [if_neg (hCx i), hW1, div_one]
  ring

/-! ### Section 6: Barycentric subdivision, functoriality, and `G`-equivariance -/

private lemma sdSub_isFull {V : Type} (K : SimplicialComplex V) (L : SubComplex K) :
    IsFullSubSSet (sdSub L) := by
  intro n c
  constructor
  · intro hc i _
    exact hc i
  · intro h i
    exact h i ⟨0, Nat.zero_lt_one⟩

private lemma complHom_id {X : SSet} (B : SubSSet X) :
    complHom (StrictPairHom.id B) = SSetHom.id (complSubSSet B).toSSet :=
  rfl

private lemma complHom_comp {X Y Z : SSet} {B : SubSSet X} {C : SubSSet Y} {D : SubSSet Z}
    (g : StrictPairHom C D) (f : StrictPairHom B C) :
    complHom (StrictPairHom.comp g f) = SSetHom.comp (complHom g) (complHom f) :=
  rfl

private lemma act_app_mul {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    (g h : G) (n : ℕ) (x : X.obj n) :
    (A.act (g * h)).app n x = (A.act g).app n ((A.act h).app n x) := by
  rw [A.act_mul]
  rfl

private lemma act_app_one {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    (n : ℕ) (x : X.obj n) :
    (A.act 1).app n x = x := by
  rw [A.act_one]
  rfl

private lemma nonTrivStabSub_invariant {G : Type} [Group G] {X : SSet} (A : SSetAction G X) :
    IsInvariantSub A (nonTrivStabSub A) := by
  intro g n x ⟨h, hhne, hfix⟩
  refine ⟨g * h * g⁻¹, ?_, ?_⟩
  · intro hEq
    apply hhne
    have h1 : g * h = g := by
      have := congrArg (· * g) hEq
      simpa [mul_assoc] using this
    exact mul_left_cancel (h1.trans (mul_one g).symm)
  · rw [← act_app_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, act_app_mul, hfix]

private lemma actsFreelyOn_compl_nonTrivStab {G : Type} [Group G] {X : SSet}
    (A : SSetAction G X) :
    ActsFreelyOn A (complSubSSet (nonTrivStabSub A)) := by
  intro g n x hx hfix
  by_contra hg
  apply hx ⟨0, Nat.zero_lt_succ n⟩
  refine ⟨g, hg, ?_⟩
  rw [← vertex_hom, hfix]

private lemma complSubSSet_invariant {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    {B : SubSSet X} (hInv : IsInvariantSub A B) :
    IsInvariantSub A (complSubSSet B) := by
  intro g n x hx i hB
  apply hx i
  have h1 := hInv g⁻¹ 0 (X.vertex ((A.act g).app n x) i) hB
  rw [vertex_hom, ← act_app_mul, inv_mul_cancel, act_app_one] at h1
  exact h1

private lemma act_preserves_vert_mem {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    {B : SubSSet X} (hInv : IsInvariantSub A B) (g : G) {n : ℕ} (x : X.obj n)
    (i : Fin (n + 1)) :
    B.mem 0 (X.vertex ((A.act g).app n x) i) ↔ B.mem 0 (X.vertex x i) := by
  constructor
  · intro hB
    have h1 := hInv g⁻¹ 0 _ hB
    rw [vertex_hom, ← act_app_mul, inv_mul_cancel, act_app_one] at h1
    exact h1
  · intro hB
    rw [vertex_hom]
    exact hInv g 0 _ hB

private lemma complVerts_act {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    {B : SubSSet X} (hInv : IsInvariantSub A B) (g : G) {n : ℕ} (x : X.obj n) :
    complVerts B ((A.act g).app n x) = complVerts B x := by
  unfold complVerts
  ext i
  simp [act_preserves_vert_mem A hInv g x i]

private lemma rawComplWeight_act {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    {B : SubSSet X} (hInv : IsInvariantSub A B) (g : G) {n : ℕ} (x : X.obj n)
    (t : StdSimplex n) :
    rawComplWeight B ⟨n, (A.act g).app n x, t⟩ = rawComplWeight B ⟨n, x, t⟩ := by
  unfold rawComplWeight
  change ∑ i ∈ complVerts B ((A.act g).app n x), t.1 i = ∑ i ∈ complVerts B x, t.1 i
  rw [complVerts_act A hInv g x]

private lemma canonicalIncl_equivariant {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    {B : SubSSet X} (hInvC : IsInvariantSub A (complSubSSet B))
    (g : G) (q : GeomReal (complSubSSet B).toSSet) :
    (canonicalIncl B (GeomReal.map (subActHom A (complSubSSet B) hInvC g) q)).1 =
      GeomReal.map (A.act g) (canonicalIncl B q).1 := by
  rcases geomReal_exists_rep q with ⟨a, rfl⟩
  rfl

private lemma canonicalRetract_equivariant {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    {B : SubSSet X} (hFull : IsFullSubSSet B) (hInv : IsInvariantSub A B)
    (hInvC : IsInvariantSub A (complSubSSet B))
    (g : G) (p p' : RealCompl X B) (hp' : p'.1 = GeomReal.map (A.act g) p.1) :
    canonicalRetract B hFull p' =
      GeomReal.map (subActHom A (complSubSSet B) hInvC g) (canonicalRetract B hFull p) := by
  rcases p with ⟨p, hp⟩
  rcases p' with ⟨p', hp'mem⟩
  dsimp only at hp'
  subst hp'
  rcases geomReal_exists_rep p with ⟨⟨n, x, t⟩, rfl⟩
  have hga : geomMk ⟨n, (A.act g).app n x, t⟩ ∉ realizeSubSet B := hp'mem
  change canonicalRetract B hFull ⟨geomMk ⟨n, (A.act g).app n x, t⟩, hga⟩ =
    GeomReal.map (subActHom A (complSubSSet B) hInvC g)
      (canonicalRetract B hFull ⟨geomMk ⟨n, x, t⟩, hp⟩)
  rw [canonicalRetract_mk B hFull ⟨n, (A.act g).app n x, t⟩ hga,
    canonicalRetract_mk B hFull ⟨n, x, t⟩ hp]
  unfold rawRetract
  dsimp only
  have hW : 0 < rawComplWeight B ⟨n, x, t⟩ :=
    (complWeight_pos_iff B hFull (geomMk ⟨n, x, t⟩)).mp hp
  have hWg : 0 < rawComplWeight B ⟨n, (A.act g).app n x, t⟩ :=
    (complWeight_pos_iff B hFull (geomMk ⟨n, (A.act g).app n x, t⟩)).mp hga
  have hT : complVerts B ((A.act g).app n x) = complVerts B x := complVerts_act A hInv g x
  have hCard : (complVerts B ((A.act g).app n x)).card - 1 = (complVerts B x).card - 1 := by
    rw [hT]
  change geomMk (X := (complSubSSet B).toSSet) _ =
    geomMk (X := (complSubSSet B).toSSet) _
  congr 1
  apply Sigma.ext hCard
  have hEmbEq : HEq (complEmb B ((A.act g).app n x) (complVerts_nonempty B _ t hWg))
      (complEmb B x (complVerts_nonempty B x t hW)) := by
    have hGen : ∀ {S₁ S₂ : Finset (Fin (n + 1))} (hS : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
        HEq (finsetEmb S₁ h₁) (finsetEmb S₂ h₂) := by
      intro S₁ S₂ hS h₁ h₂
      subst hS
      exact HEq.rfl
    exact hGen hT _ _
  have hObjEq : HEq
      (⟨X.map (complEmb B ((A.act g).app n x) (complVerts_nonempty B _ t hWg)) ((A.act g).app n x),
        complEmb_mem_complSub B ((A.act g).app n x) (complVerts_nonempty B _ t hWg)⟩ :
        (complSubSSet B).toSSet.obj ((complVerts B ((A.act g).app n x)).card - 1))
      ((subActHom A (complSubSSet B) hInvC g).app ((complVerts B x).card - 1)
        ⟨X.map (complEmb B x (complVerts_nonempty B x t hW)) x,
          complEmb_mem_complSub B x (complVerts_nonempty B x t hW)⟩) := by
    have hSub : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
        (α₁ : MonoMap k₁ n) (α₂ : MonoMap k₂ n) (hα : HEq α₁ α₂)
        (h₁ : (complSubSSet B).mem k₁ (X.map α₁ ((A.act g).app n x)))
        (h₂ : (complSubSSet B).mem k₂ ((A.act g).app k₂ (X.map α₂ x))),
        HEq (⟨X.map α₁ ((A.act g).app n x), h₁⟩ : (complSubSSet B).toSSet.obj k₁)
            (⟨(A.act g).app k₂ (X.map α₂ x), h₂⟩ : (complSubSSet B).toSSet.obj k₂) := by
      intro k₁ k₂ hk α₁ α₂ hα h₁ h₂
      subst hk
      cases eq_of_heq hα
      exact heq_of_eq (Subtype.ext ((A.act g).natural α₁ x).symm)
    exact hSub hCard _ _ hEmbEq _ _
  have hSimpEq : HEq (retractSimplex B ((A.act g).app n x) t hWg)
      (retractSimplex B x t hW) := by
    have hW_eq := rawComplWeight_act A hInv g x t
    have hGen : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
        (s₁ : StdSimplex k₁) (s₂ : StdSimplex k₂)
        (hs : ∀ j : Fin (k₁ + 1), s₁.1 j = s₂.1 (hk ▸ j)),
        HEq s₁ s₂ := by
      intro k₁ k₂ hk s₁ s₂ hs
      subst hk
      exact heq_of_eq (stdSimplex_ext hs)
    refine hGen hCard _ _ (fun j => ?_)
    change t.1 ((complEmb B ((A.act g).app n x) _).toFun j) /
        rawComplWeight B ⟨n, (A.act g).app n x, t⟩ =
      t.1 ((complEmb B x _).toFun (hCard ▸ j)) / rawComplWeight B ⟨n, x, t⟩
    rw [hW_eq]
    congr 2
    have hFn : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (α₁ : MonoMap k₁ n) (α₂ : MonoMap k₂ n)
        (hα : HEq α₁ α₂) (j : Fin (k₁ + 1)), α₁.toFun j = α₂.toFun (hk ▸ j) := by
      intro k₁ k₂ hk α₁ α₂ hα j
      subst hk
      cases eq_of_heq hα
      rfl
    exact congrArg t.1 (hFn hCard _ _ hEmbEq j)
  have hPair : ∀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
      (a₁ : α₁) (a₂ : α₂) (b₁ : β₁) (b₂ : β₂),
      HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁, b₁) (a₂, b₂) := by
    intro α₁ α₂ β₁ β₂ hα hβ a₁ a₂ b₁ b₂ ha hb
    subst hα; subst hβ
    cases eq_of_heq ha; cases eq_of_heq hb
    exact HEq.rfl
  exact hPair (congrArg (complSubSSet B).toSSet.obj hCard) (congrArg StdSimplex hCard)
    _ _ _ _ hObjEq hSimpEq

private lemma canonicalHomotopy_equivariant {G : Type} [Group G] {X : SSet} (A : SSetAction G X)
    {B : SubSSet X} (hFull : IsFullSubSSet B) (hInv : IsInvariantSub A B)
    (g : G) (p p' : RealCompl X B) (u : UnitI) (hp' : p'.1 = GeomReal.map (A.act g) p.1) :
    (canonicalHomotopy B hFull (p', u)).1 =
      GeomReal.map (A.act g) (canonicalHomotopy B hFull (p, u)).1 := by
  rcases p with ⟨p, hp⟩
  rcases p' with ⟨p', hp'mem⟩
  dsimp only at hp'
  subst hp'
  rcases geomReal_exists_rep p with ⟨⟨n, x, t⟩, rfl⟩
  have hW : 0 < rawComplWeight B ⟨n, x, t⟩ :=
    (complWeight_pos_iff B hFull (geomMk ⟨n, x, t⟩)).mp hp
  have hWg : 0 < rawComplWeight B ⟨n, (A.act g).app n x, t⟩ :=
    (complWeight_pos_iff B hFull (geomMk ⟨n, (A.act g).app n x, t⟩)).mp hp'mem
  change (if h : 0 < rawComplWeight B ⟨n, (A.act g).app n x, t⟩ then
      geomMk ⟨n, (A.act g).app n x, deformSimplex B ((A.act g).app n x) t h u⟩
    else geomMk ⟨n, (A.act g).app n x, t⟩) =
    GeomReal.map (A.act g) (if h : 0 < rawComplWeight B ⟨n, x, t⟩ then
      geomMk ⟨n, x, deformSimplex B x t h u⟩
    else geomMk ⟨n, x, t⟩)
  rw [dif_pos hWg, dif_pos hW]
  change geomMk ⟨n, (A.act g).app n x, deformSimplex B ((A.act g).app n x) t hWg u⟩ =
    geomMk ⟨n, (A.act g).app n x, deformSimplex B x t hW u⟩
  refine congrArg (fun s => geomMk ⟨n, (A.act g).app n x, s⟩) (stdSimplex_ext fun i => ?_)
  unfold deformSimplex
  have hW_eq := rawComplWeight_act A hInv g x t
  have hMem_eq := act_preserves_vert_mem A hInv g x i
  by_cases hBi : B.mem 0 (X.vertex x i)
  · simp [hBi, hMem_eq.mpr hBi]
  · simp [hBi, hMem_eq.not.mpr hBi, hW_eq]

end OMA.P_mo_127561

theorem OMA.solution : type_of% @OMA.S_mo_127561.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro X B hFull
    exact ⟨OMA.P_mo_127561.canonicalIncl B,
      OMA.P_mo_127561.canonicalRetract B hFull,
      OMA.P_mo_127561.canonicalHomotopy B hFull,
      fun _ => rfl,
      OMA.P_mo_127561.continuous_canonicalIncl B,
      OMA.P_mo_127561.continuous_canonicalRetract B hFull,
      OMA.P_mo_127561.continuous_canonicalHomotopy B hFull,
      OMA.P_mo_127561.canonicalRetract_incl B hFull,
      OMA.P_mo_127561.canonicalHomotopy_zero B hFull,
      OMA.P_mo_127561.canonicalHomotopy_one B hFull,
      OMA.P_mo_127561.canonicalHomotopy_rel B hFull⟩
  · intro V K L
    exact OMA.P_mo_127561.sdSub_isFull K L
  · intro X B
    exact OMA.P_mo_127561.complHom_id B
  · intro X Y Z B C D g f
    exact OMA.P_mo_127561.complHom_comp g f
  · intro G _ X A
    refine ⟨OMA.P_mo_127561.nonTrivStabSub_invariant A,
      OMA.P_mo_127561.actsFreelyOn_compl_nonTrivStab A, ?_⟩
    intro B hFull hInv
    have hInvC := OMA.P_mo_127561.complSubSSet_invariant A hInv
    exact ⟨hInvC,
      OMA.P_mo_127561.canonicalIncl B,
      OMA.P_mo_127561.canonicalRetract B hFull,
      OMA.P_mo_127561.canonicalHomotopy B hFull,
      fun _ => rfl,
      OMA.P_mo_127561.continuous_canonicalIncl B,
      OMA.P_mo_127561.continuous_canonicalRetract B hFull,
      OMA.P_mo_127561.continuous_canonicalHomotopy B hFull,
      OMA.P_mo_127561.canonicalRetract_incl B hFull,
      OMA.P_mo_127561.canonicalHomotopy_zero B hFull,
      OMA.P_mo_127561.canonicalHomotopy_one B hFull,
      OMA.P_mo_127561.canonicalHomotopy_rel B hFull,
      OMA.P_mo_127561.canonicalIncl_equivariant A hInvC,
      OMA.P_mo_127561.canonicalRetract_equivariant A hFull hInv hInvC,
      OMA.P_mo_127561.canonicalHomotopy_equivariant A hFull hInv⟩
