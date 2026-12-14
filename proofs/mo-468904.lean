import OMAStatements.S_mo_468904

/-!
The proof uses discrete monodromy for the triangle presentation. Paths in
one chart transport by the two endpoint transitions. Subdivision gives a word
for every path, and the reverse map uses paths from the basepoint to each
chart centre. Normalizing by routes identifies the closed words with the
quotient presentation. Finally we linearize its defining words over the integers.

The reference requested in the author's comment is W. Fulton, On the Fundamental
Group of the Complement of a Node Curve, Ann. Math. 111 (1980), 407–409,
https://doi.org/10.2307/1971204. As suggested by Marco Golla in the comments
on https://mathoverflow.net/questions/468904, apply the nodal complement theorem
to the smooth projective branch curve together with the transverse line at
infinity. The two meridians have the single homology relation d m + l = 0,
so the abelian complement group is infinite cyclic on m. The unbranched cover
corresponds to nℤ since m advances one sheet. Filling the smooth ramification
divisor kills the lift of m^n by the local power map, hence kills that generator.
This reference concerns the generic case only. The general computation below
does not depend on this argument.
-/

namespace OMA.S_mo_468904

open Topology Filter Set unitInterval Bundle
noncomputable section

variable {X J : Type} [TopologicalSpace X]

namespace Cover
variable (A : Cover X J)

def loops (b : X) : Subgroup A.G where
  carrier := {g | A.Walk (A.idx b) (A.idx b) g}
  one_mem' := .nil _
  mul_mem' u v := .comp v u
  inv_mem' u := .rev u

lemma triangle {i j k : J} {x : X} (hi : x ∈ A.U i) (hj : x ∈ A.U j) (hk : x ∈ A.U k) :
    A.edge j k x * A.edge i j x = A.edge i k x := by
  have e := PresentedGroup.one_of_mem (rels := A.relations)
    (x := A.letter j k x * A.letter i j x * (A.letter i k x)⁻¹)
    ⟨i, j, k, x, hi, hj, hk, rfl⟩
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at e
  exact e

lemma diagonal {i : J} {x : X} (hi : x ∈ A.U i) : A.edge i i x = 1 :=
  mul_right_cancel ((A.triangle hi hi hi).trans (one_mul _).symm)

variable [LocallyPathConnectedSpace X]

local instance : TopologicalSpace A.G := ⊥
local instance : DiscreteTopology A.G := ⟨rfl⟩

def core : FiberBundleCore J X A.G where
  baseSet := A.U
  isOpen_baseSet := A.op
  indexAt := A.idx
  mem_baseSet_at := A.mem
  coordChange i j x v := A.edge i j x * v
  coordChange_self i x hx v := by rw [A.diagonal hx, one_mul]
  coordChange_comp i j k x hx v := by rw [← mul_assoc, A.triangle hx.1.1 hx.1.2 hx.2]
  continuousOn_coordChange i j := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.congr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (((A.op i).inter (A.op j)).pathComponentIn p.1 |>.mem_nhds
        (mem_pathComponentIn_self hp.1)), continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_discrete {p.2} |>.mem_nhds (Set.mem_singleton _))] with q hq hv
    change A.edge i j p.1 * p.2 = A.edge i j q.1 * q.2
    change q.2 = p.2 at hv
    have hqp : q.1 ∈ A.U i ∩ A.U j := (show JoinedIn (A.U i ∩ A.U j) p.1 q.1 from hq).mem.2
    unfold edge letter
    rw [hv, dif_pos hp.1, dif_pos hqp]
    congr 3
    apply Subtype.ext
    exact congrArg (fun s => (i,j,s)) (pathComponentIn_congr hq).symm

abbrev Q (x y : X) := Path.Homotopic.Quotient x y

theorem cov : IsCoveringMap A.core.proj := FiberBundle.isCoveringMap

def pt (x : X) (v : A.G) : A.core.proj ⁻¹' ({x} : Set X) := ⟨⟨x,v⟩, rfl⟩

def Moves {x y : X} (p : Q x y) (g : A.G) : Prop :=
  ∀ v, A.cov.monodromy p (A.pt x v) = A.pt y (g * v)

variable {A} {x y z : X} {g h : A.G}

lemma Moves.comp {p : Q x y} {q : Q y z} (hp : A.Moves p g) (hq : A.Moves q h) :
    A.Moves (p.trans q) (h*g) := by
  intro v
  rw [A.cov.monodromy_trans_apply, hp, hq, mul_assoc]

lemma Moves.unique {p : Q x y} (hp : A.Moves p g) (hq : A.Moves p h) : g = h := by
  have e := (hp 1).symm.trans (hq 1)
  rw [mul_one, mul_one] at e
  exact congrArg (fun t : A.core.proj ⁻¹' ({y} : Set X) => (show A.G from t.val.snd)) e

lemma Moves.rev {p : Q x y} (hp : A.Moves p g) : A.Moves p.symm g⁻¹ := by
  intro v
  have e := A.cov.monodromy_trans_apply p p.symm (A.pt x (g⁻¹ * v))
  rw [Path.Homotopic.Quotient.trans_symm, A.cov.monodromy_refl, hp, mul_inv_cancel_left] at e
  exact e.symm

variable (A)

lemma small (i : J) (p : Path x y) (hp : ∀ t, p t ∈ A.U i) :
    A.Moves (.mk p) (A.edge i (A.idx y) y * A.edge (A.idx x) i x) := by
  intro v
  let e := A.pt x v
  have h0 : p.toContinuousMap 0 = A.core.proj e.val := p.source
  let l := A.cov.liftPath p.toContinuousMap e.val h0
  have hl : ∀ t, (l t).proj = p t := fun t => congrFun (A.cov.liftPath_lifts _ _ h0) t
  have hc : Continuous (fun t => (A.core.localTriv i (l t)).2) := by
    apply Continuous.snd
    apply (A.core.localTriv i).continuousOn.comp_continuous l.continuous
    intro t
    rw [Bundle.Trivialization.mem_source]
    change (l t).proj ∈ A.U i
    rw [hl]
    exact hp t
  have lc : IsLocallyConstant (fun t => (A.core.localTriv i (l t)).2) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds (mem_singleton _))
  have eq := lc.apply_eq_of_preconnectedSpace 0 1
  have l0 : l 0 = e.val := A.cov.liftPath_zero _ _ h0
  have l1 := (hl 1).trans p.target
  rw [l0, FiberBundleCore.localTriv_apply, FiberBundleCore.localTriv_apply] at eq
  change A.edge (A.idx x) i x * v = A.edge (A.idx (l 1).proj) i (l 1).proj * (show A.G from (l 1).snd) at eq
  rw [l1] at eq
  have hy : y ∈ A.U i := p.target ▸ hp 1
  apply Subtype.ext
  change l 1 = ⟨y, _⟩
  have hv : (show A.G from (l 1).snd) = ((A.edge i (A.idx y) y * A.edge (A.idx x) i x) * v : A.G) := by
    rw [mul_assoc, eq, ← mul_assoc, A.triangle (A.mem y) hy (A.mem y), A.diagonal (A.mem y), one_mul]
  exact Bundle.TotalSpace.ext l1 (heq_of_eq hv)

omit [LocallyPathConnectedSpace X] in
lemma inductionQ (P : ∀ {x y : X}, Q x y → Prop)
    (hs : ∀ {x y : X} (i : J) (p : Path x y), (∀ t, p t ∈ A.U i) → P (.mk p))
    (hc : ∀ {x y z : X} {p : Q x y} {q : Q y z}, P p → P q → P (p.trans q))
    (p : Q x y) : P p := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨t, ht, hm, ⟨n,hn⟩, hu⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (A.op i).preimage p.continuous)
      (fun s _ => mem_iUnion.mpr ⟨A.idx (p s), A.mem _⟩)
  have h : ∀ m, P (.mk (p.subpath 0 (t m))) := by
    intro m
    induction m with
    | zero =>
      rw [ht, Path.subpath_self]
      exact hs (A.idx (p 0)) _ (fun _ => A.mem _)
    | succ m ih =>
      obtain ⟨i, hi⟩ := hu m
      have e : Path.Homotopic.Quotient.mk (p.subpath 0 (t (m+1))) =
          (Path.Homotopic.Quotient.mk (p.subpath 0 (t m))).trans
            (.mk (p.subpath (t m) (t (m+1)))) :=
        (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩).symm
      rw [e]
      apply hc ih
      apply hs i
      intro s
      have hh : (p.subpath (t m) (t (m+1))) s ∈ range (p.subpath (t m) (t (m+1))) := ⟨s,rfl⟩
      rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ m))] at hh
      obtain ⟨r, hr, he⟩ := hh
      rw [← he]
      exact hi hr
  have hn' := h n
  rw [hn n le_rfl, Path.subpath_zero_one] at hn'
  have castP : ∀ {a b : X} (ha : a = x) (hb : b = y), P (.mk (p.cast ha hb)) → P (.mk p) := by
    rintro _ _ rfl rfl
    exact id
  exact castP _ _ hn'

lemma readPath (p : Q x y) :
    ∃ g, A.Walk (A.idx x) (A.idx y) g ∧ A.Moves p g := by
  refine A.inductionQ (fun {a b} q => ∃ g, A.Walk (A.idx a) (A.idx b) g ∧ A.Moves q g) ?_ ?_ p
  · intro a b i r hr
    have ha : a ∈ A.U i := r.source ▸ hr 0
    have hb : b ∈ A.U i := r.target ▸ hr 1
    exact ⟨_, .comp (.step _ _ _ (A.mem a) ha) (.step _ _ _ hb (A.mem b)), A.small i r hr⟩
  · rintro a b c r s ⟨_,u,hu⟩ ⟨_,v,hv⟩
    exact ⟨_, .comp u v, hu.comp hv⟩

lemma inside (i : J) (hx : x ∈ A.U i) (hy : y ∈ A.U i) :
    ∃ p : Q x y, A.Moves p (A.edge i (A.idx y) y * A.edge (A.idx x) i x) := by
  let _ := A.disk i
  have hc : IsSimplyConnected (A.U i) := inferInstanceAs (SimplyConnectedSpace (A.U i))
  obtain ⟨p,hp⟩ := hc.isPathConnected.joinedIn x hx y hy
  exact ⟨_, A.small i p hp⟩

omit [LocallyPathConnectedSpace X] in
lemma invert {i j : J} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    (A.edge i j x)⁻¹ = A.edge j i x :=
  inv_eq_of_mul_eq_one_right ((A.triangle hj hi hj).trans (A.diagonal hj))

lemma realize {i j : J} (w : A.Walk i j g) :
    ∀ {a b : X}, a ∈ A.U i → b ∈ A.U j →
    ∃ p : Q a b, A.Moves p (A.edge j (A.idx b) b * g * A.edge (A.idx a) i a) := by
  induction w with
  | nil i =>
    intro a b ha hb
    rw [mul_one]
    exact A.inside i ha hb
  | step i j c hi hj =>
    intro a b ha hb
    obtain ⟨p,hp⟩ := A.inside i ha hi
    obtain ⟨q,hq⟩ := A.inside j hj hb
    refine ⟨p.trans q, ?_⟩
    have e := hp.comp hq
    rw [← mul_assoc, mul_assoc (A.edge j _ b), A.triangle hi (A.mem c) hj] at e
    exact e
  | @comp i j k u v _ _ ih ik =>
    intro a b ha hb
    let _ := A.disk j
    obtain ⟨⟨c,hc⟩⟩ := (inferInstance : Nonempty (A.U j))
    obtain ⟨p,hp⟩ := ih ha hc
    obtain ⟨q,hq⟩ := ik hc hb
    have e := hp.comp hq
    rw [mul_assoc (A.edge k _ b * v), ← mul_assoc (A.edge (A.idx c) _ c),
      ← mul_assoc (A.edge (A.idx c) _ c), A.triangle hc (A.mem c) hc, A.diagonal hc,
      one_mul, ← mul_assoc, mul_assoc (A.edge k _ b)] at e
    exact ⟨_, e⟩
  | @rev i j u _ ih =>
    intro a b ha hb
    obtain ⟨p,hp⟩ := ih hb ha
    have e := hp.rev
    rw [mul_inv_rev, mul_inv_rev, A.invert (A.mem b) hb, A.invert ha (A.mem a), ← mul_assoc] at e
    exact ⟨_, e⟩

section Decode
omit [LocallyPathConnectedSpace X]
variable [PathConnectedSpace X] (b : X)

def center (i : J) : A.U i := by
  let _ := A.disk i
  exact Classical.choice (inferInstance : Nonempty (A.U i))

def spoke (i : J) (a : A.U i) : Path (A.center i) a := by
  let _ := A.disk i
  exact PathConnectedSpace.somePath _ _

def stem (i : J) (a : X) : Q b a := by
  classical
  exact if ha : a ∈ A.U i then
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b (A.center i).val)).trans
      (.mk ((A.spoke i ⟨a,ha⟩).map continuous_subtype_val))
    else .mk (PathConnectedSpace.somePath b a)

open Path.Homotopic.Quotient in
lemma along (i : J) (p : Path x y) (hp : ∀ t, p t ∈ A.U i) :
    (A.stem b i x).trans (.mk p) = A.stem b i y := by
  let _ := A.disk i
  have hx : x ∈ A.U i := p.source ▸ hp 0
  have hy : y ∈ A.U i := p.target ▸ hp 1
  let q : Path (⟨x,hx⟩ : A.U i) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  have he := (SimplyConnectedSpace.paths_homotopic
    ((A.spoke i ⟨x,hx⟩).trans q) (A.spoke i ⟨y,hy⟩)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A.U i, X))
  rw [Path.map_trans] at he
  unfold stem
  rw [dif_pos hx, dif_pos hy, trans_assoc]
  exact congrArg _ (Path.Homotopic.Quotient.eq.mpr he)

def tag (i j : J) (a : X) : FundamentalGroup X b :=
  FundamentalGroup.fromPath ((A.stem b i a).trans (A.stem b j a).symm)

open Path.Homotopic.Quotient in
lemma tag_eq (i j : J) (a : X) :
    (A.tag b i j a).toPath.trans (A.stem b j a) = A.stem b i a := by
  change ((A.stem b i a).trans (A.stem b j a).symm).trans _ = _
  rw [trans_assoc, symm_trans, trans_refl]

omit [PathConnectedSpace X] in
open Path.Homotopic.Quotient in
lemma cancelEnd {a c d : X} {p q : Q a c} (r : Q c d) (e : p.trans r = q.trans r) :
    p = q := by
  have h := congrArg (fun s : Q a d => s.trans r.symm) e
  simpa only [trans_assoc, trans_symm, trans_refl] using h

open Path.Homotopic.Quotient in
lemma stable {i j : J} (h : JoinedIn (A.U i ∩ A.U j) x y) :
    A.tag b i j x = A.tag b i j y := by
  obtain ⟨p,hp⟩ := h
  suffices (A.tag b i j x).toPath = (A.tag b i j y).toPath from
    congrArg FundamentalGroup.fromPath this
  apply cancelEnd (A.stem b j y)
  rw [A.tag_eq, ← A.along b j p (fun t => (hp t).2), ← trans_assoc, A.tag_eq]
  exact A.along b i p (fun t => (hp t).1)

def assign (l : A.Letter) : FundamentalGroup X b := by
  classical
  exact if h : l.val.2.2.Nonempty then A.tag b l.val.1 l.val.2.1 h.choose else 1

lemma evaluate {i j : J} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    FreeGroup.lift (A.assign b) (A.letter i j x) = A.tag b i j x := by
  have h : (pathComponentIn (A.U i ∩ A.U j) x).Nonempty :=
    ⟨x, mem_pathComponentIn_self ⟨hi,hj⟩⟩
  unfold letter
  rw [dif_pos (show x ∈ A.U i ∩ A.U j from ⟨hi,hj⟩), FreeGroup.lift_apply_of]
  unfold assign
  simp only [dif_pos h]
  exact (A.stable b (i := i) (j := j) (x := x) (y := h.choose) h.choose_spec).symm

open Path.Homotopic.Quotient in
lemma respects : ∀ r ∈ A.relations, FreeGroup.lift (A.assign b) r = 1 := by
  rintro _ ⟨i,j,k,a,hi,hj,hk,rfl⟩
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one, A.evaluate b hj hk, A.evaluate b hi hj,
    A.evaluate b hi hk]
  suffices (A.tag b i j a).toPath.trans (A.tag b j k a).toPath = (A.tag b i k a).toPath from
    congrArg FundamentalGroup.fromPath this
  apply cancelEnd (A.stem b k a)
  rw [trans_assoc, A.tag_eq, A.tag_eq, A.tag_eq]

def decode : A.G →* FundamentalGroup X b := PresentedGroup.toGroup (A.respects b)

lemma decode_edge {i j : J} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    A.decode b (A.edge i j x) = A.tag b i j x := by
  have e := A.evaluate b hi hj
  unfold decode edge letter at *
  rw [dif_pos (show x ∈ A.U i ∩ A.U j from ⟨hi,hj⟩), FreeGroup.lift_apply_of] at e
  rw [dif_pos (show x ∈ A.U i ∩ A.U j from ⟨hi,hj⟩)]
  exact (PresentedGroup.toGroup.of (A.respects b)).trans e

end Decode

variable [PathConnectedSpace X] (b : X)

open Path.Homotopic.Quotient in
lemma recover (p : Q x y) : ∀ u, A.Moves p u →
    (A.decode b u).toPath.trans (A.stem b (A.idx y) y) =
    (A.stem b (A.idx x) x).trans p := by
  refine A.inductionQ (fun {a c} q => ∀ u, A.Moves q u →
    (A.decode b u).toPath.trans (A.stem b (A.idx c) c) =
      (A.stem b (A.idx a) a).trans q) ?_ ?_ p
  · intro a c i r hr u hu
    have ha : a ∈ A.U i := r.source ▸ hr 0
    have hc : c ∈ A.U i := r.target ▸ hr 1
    rw [hu.unique (A.small i r hr), map_mul, A.decode_edge b hc (A.mem c),
      A.decode_edge b (A.mem a) ha]
    change ((A.tag b (A.idx a) i a).toPath.trans (A.tag b i (A.idx c) c).toPath).trans _ = _
    rw [trans_assoc, A.tag_eq, ← A.along b i r hr, ← trans_assoc, A.tag_eq]
  · intro a c d r s hr hs u hu
    obtain ⟨v,_,hv⟩ := A.readPath r
    obtain ⟨w,_,hw⟩ := A.readPath s
    rw [hu.unique (hv.comp hw), map_mul]
    change ((A.decode b v).toPath.trans (A.decode b w).toPath).trans _ = _
    rw [trans_assoc, hs w hw, ← trans_assoc, hr v hv, trans_assoc]

def word (p : FundamentalGroup X b) : A.loops b :=
  ⟨(A.readPath p.toPath).choose, (A.readPath p.toPath).choose_spec.1⟩

omit [PathConnectedSpace X] in
lemma moves_word (p : FundamentalGroup X b) : A.Moves p.toPath (A.word b p).val :=
  (A.readPath p.toPath).choose_spec.2

open Path.Homotopic.Quotient in
lemma faithful : Function.Injective (A.word b) := by
  intro p q e
  have h := A.recover b p.toPath _ (A.moves_word b p)
  rw [e, A.recover b q.toPath _ (A.moves_word b q)] at h
  have h' := congrArg (fun r : Q b b => (A.stem b (A.idx b) b).symm.trans r) h
  simp only [← trans_assoc, symm_trans, refl_trans] at h'
  exact congrArg FundamentalGroup.fromPath h'.symm

omit [PathConnectedSpace X] in
lemma full : Function.Surjective (A.word b) := by
  intro g
  obtain ⟨p,hp⟩ := A.realize g.property (A.mem b) (A.mem b)
  rw [A.diagonal (A.mem b), one_mul, mul_one] at hp
  exact ⟨FundamentalGroup.fromPath p, Subtype.ext ((A.moves_word b _).unique hp)⟩

def compute : FundamentalGroup X b ≃* A.loops b where
  toEquiv := Equiv.ofBijective _ ⟨A.faithful b, A.full b⟩
  map_mul' p q := Subtype.ext ((A.moves_word b (p*q)).unique
    ((A.moves_word b q).comp (A.moves_word b p)))

end Cover

lemma bOne_iso {H K : Type} [Group H] [Group K] (e : H ≃* K) :
    bOne H = bOne K := by
  let d : Abelianization H ≃* Abelianization K :=
    { Abelianization.map e.toMonoidHom with
      invFun := Abelianization.map e.symm.toMonoidHom
      left_inv := by
        intro a
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator H) a
        change Abelianization.map _ (Abelianization.map _ (Abelianization.of x)) = Abelianization.of x
        rw [Abelianization.map_of, Abelianization.map_of]
        exact congrArg Abelianization.of (e.symm_apply_apply x)
      right_inv := by
        intro a
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator K) a
        change Abelianization.map _ (Abelianization.map _ (Abelianization.of x)) = Abelianization.of x
        rw [Abelianization.map_of, Abelianization.map_of]
        exact congrArg Abelianization.of (e.apply_symm_apply x) }
  exact (MulEquiv.toAdditive d).toIntLinearEquiv.rank_eq

section Charts
variable [ChartedSpace Model X]

lemma diskAt (x : X) (V : Set X) (hV : V ∈ 𝓝 x) :
    ∃ W : Set X, x ∈ W ∧ IsOpen W ∧ ContractibleSpace W ∧ W ⊆ V := by
  let e := chartAt Model x
  have hx : x ∈ e.source := mem_chart_source Model x
  have hy := e.map_source hx
  have h : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds hy)
      ((e.symm.continuousAt hy).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let B := Metric.ball (e x) r
  have hm : e x ∈ B := Metric.mem_ball_self hr
  have hB : B ⊆ e.symm.source := fun _ ha => (hs ha).1
  refine ⟨e.symm '' B, ⟨_,hm,e.left_inv hx⟩, e.symm.isOpen_image_of_subset_source
    Metric.isOpen_ball hB, ?_, ?_⟩
  · exact (e.symm.homeomorphOfImageSubsetSource hB rfl).contractibleSpace_iff.mp
      ((convex_ball (e x) r).contractibleSpace ⟨_,hm⟩)
  · rintro _ ⟨a,ha,rfl⟩
    exact (hs ha).2

lemma atlasExists : Nonempty (Cover X X) := by
  choose U hU using fun x : X => diskAt x univ univ_mem
  exact ⟨⟨U, fun i => (hU i).2.1, fun i => (hU i).2.2.1, id, fun x => (hU x).1⟩⟩

lemma localPaths : LocallyPathConnectedSpace X := by
  apply LocallyPathConnectedSpace.of_bases (ι := Set X)
    (p := fun x U => x ∈ U ∧ IsOpen U ∧ ContractibleSpace U)
    (s := fun _ U => U)
  · intro x
    refine ⟨fun {V} => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨W,hx,ho,hc,hW⟩ := diskAt x V h
      exact ⟨W, ⟨hx,ho,hc⟩,hW⟩
    · rintro ⟨W,⟨hx,ho,_⟩,hW⟩
      exact mem_of_superset (ho.mem_nhds hx) hW
  · rintro x W ⟨_,_,hc⟩
    let _ := hc
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
end Charts

namespace Cover
variable (A : Cover X J) (b : X)

lemma routesExist [LocallyPathConnectedSpace X] [PathConnectedSpace X] :
    Nonempty (A.Routes b) := by
  classical
  have hw : ∀ i, ∃ g, A.Walk (A.idx b) i g := by
    intro i
    let c := A.center i
    obtain ⟨g,hg,_⟩ := A.readPath (.mk (PathConnectedSpace.somePath b c.val))
    exact ⟨_, .comp hg (.step _ _ _ (A.mem _) c.property)⟩
  choose t ht using hw
  refine ⟨⟨fun i => if i = A.idx b then 1 else t i, if_pos rfl, ?_⟩⟩
  intro i
  split
  · next h => rw [h]; exact .nil _
  · exact ht i

variable (R : A.Routes b)

def normGen (a : A.Letter) : A.G :=
  (R.t a.val.2.1)⁻¹ * PresentedGroup.of a * R.t a.val.1

lemma normLetter {i j : J} {x : X} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    FreeGroup.lift (A.normGen b R) (A.letter i j x) =
    (R.t j)⁻¹ * A.edge i j x * R.t i := by
  unfold edge letter
  rw [dif_pos (show x ∈ A.U i ∩ A.U j from ⟨hi,hj⟩), FreeGroup.lift_apply_of]
  rfl

lemma normRespects : ∀ r ∈ A.relations, FreeGroup.lift (A.normGen b R) r = 1 := by
  rintro _ ⟨i,j,k,a,hi,hj,hk,rfl⟩
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one, A.normLetter b R hj hk,
    A.normLetter b R hi hj, A.normLetter b R hi hk, ← A.triangle hi hj hk]
  group

def normalize : A.G →* A.G := PresentedGroup.toGroup (A.normRespects b R)

lemma normalize_walk {i j : J} {u : A.G} (w : A.Walk i j u) :
    A.normalize b R u = (R.t j)⁻¹ * u * R.t i := by
  induction w with
  | nil => simp
  | step i j x hi hj =>
    unfold normalize edge letter
    rw [dif_pos (show x ∈ A.U i ∩ A.U j from ⟨hi,hj⟩)]
    exact PresentedGroup.toGroup.of (A.normRespects b R)
  | comp _ _ ih ik => rw [map_mul, ih, ik]; group
  | rev _ ih => rw [map_inv, ih]; group

lemma norm_loop (u : A.G) : A.normalize b R u ∈ A.loops b := by
  induction u using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one]; exact (A.loops b).one_mem
    | of a =>
      obtain ⟨⟨i,j,s⟩,x,hx,hs⟩ := a
      change s = pathComponentIn (A.U i ∩ A.U j) x at hs
      subst s
      have w : A.Walk i j (A.edge i j x) := .step i j x hx.1 hx.2
      have e := A.normalize_walk b R w
      have h : A.normalize b R (A.edge i j x) ∈ A.loops b := by
        rw [e]
        exact Walk.comp (R.ok i) (Walk.comp w (Walk.rev (R.ok j)))
      unfold edge letter at h
      rw [dif_pos hx] at h
      exact h
    | inv_of a ih => rw [map_inv, map_inv]; exact (A.loops b).inv_mem ih
    | mul u v hu hv => rw [map_mul, map_mul]; exact (A.loops b).mul_mem hu hv

def project : A.G →* A.Result b R := QuotientGroup.mk' _

lemma project_route (i : J) : A.project b R (R.t i) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (mem_range_self i))

lemma project_norm : (A.project b R).comp (A.normalize b R) = A.project b R := by
  apply PresentedGroup.ext
  intro a
  rw [MonoidHom.comp_apply]
  unfold normalize
  rw [PresentedGroup.toGroup.of]
  unfold normGen
  rw [map_mul, map_mul, map_inv, A.project_route, A.project_route, inv_one, one_mul, mul_one]

lemma kill_le : A.kill b R ≤ (A.normalize b R).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, A.normalize_walk b R (R.ok i), R.starts,
    inv_mul_cancel, one_mul]

def collapse : A.loops b ≃* A.Result b R := by
  apply MulEquiv.ofBijective ((A.project b R).comp (A.loops b).subtype)
  constructor
  · intro u v h
    have e := congrArg (QuotientGroup.lift (A.kill b R) (A.normalize b R) (A.kill_le b R)) h
    change A.normalize b R u.val = A.normalize b R v.val at e
    rw [A.normalize_walk b R u.property, A.normalize_walk b R v.property] at e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel e))
  · intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (A.kill b R) y
    exact ⟨⟨_,A.norm_loop b R u⟩, DFunLike.congr_fun (A.project_norm b R) u⟩

end Cover

namespace Cover
lemma finite_data (A : Cover X J) (b : X) (R : A.Routes b) [Finite J] [Finite A.Letter] :
    A.relations.Finite ∧ (range R.t).Finite := by
  refine ⟨?_, finite_range _⟩
  let f := fun a : A.Letter × A.Letter × A.Letter =>
    FreeGroup.of a.1 * FreeGroup.of a.2.1 * (FreeGroup.of a.2.2)⁻¹
  apply (finite_range f).subset
  rintro _ ⟨i,j,k,x,hi,hj,hk,rfl⟩
  unfold letter
  rw [dif_pos (show x ∈ A.U j ∩ A.U k from ⟨hj,hk⟩),
    dif_pos (show x ∈ A.U i ∩ A.U j from ⟨hi,hj⟩),
    dif_pos (show x ∈ A.U i ∩ A.U k from ⟨hi,hk⟩)]
  exact ⟨(_,_,_),rfl⟩
end Cover

namespace Cover
variable (A : Cover X J) (b : X) (R : A.Routes b)

variable (w : A.Words)

def countHom : FreeGroup A.Letter →* Multiplicative (A.Cokernel w) :=
  (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (A.rows w))).comp
    (FreeGroup.lift (fun a => Multiplicative.ofAdd (FreeAbelianGroup.of a)))

lemma count_zero {u : FreeGroup A.Letter} (hu : u ∈ A.relations ∪ range w) :
    A.countHom w u = 1 := by
  apply Multiplicative.toAdd.injective
  change (↑(A.exponent u) : A.Cokernel w) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨u,hu,rfl⟩)

def cnt : A.G →* Multiplicative (A.Cokernel w) :=
  QuotientGroup.lift (Subgroup.normalClosure A.relations) (A.countHom w)
    (Subgroup.normalClosure_le_normal (fun _ h => MonoidHom.mem_ker.mpr (A.count_zero w (.inl h))))

def down (hw : A.Lifts b R w) : Additive (Abelianization (A.Result b R)) →+ A.Cokernel w :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (QuotientGroup.lift (A.kill b R) (A.cnt w)
    (Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i,rfl⟩
      change A.cnt w (R.t i) = 1
      rw [← hw i]
      exact A.count_zero w (.inr ⟨i,rfl⟩)))))

def raw : FreeGroup A.Letter →* Abelianization (A.Result b R) :=
  Abelianization.of.comp ((A.project b R).comp (PresentedGroup.mk A.relations))

def linear : FreeAbelianGroup A.Letter →+ Additive (Abelianization (A.Result b R)) :=
  FreeAbelianGroup.lift (fun a => Additive.ofMul (A.raw b R (FreeGroup.of a)))

lemma linear_count (u : FreeGroup A.Letter) :
    A.linear b R (A.exponent u) = Additive.ofMul (A.raw b R u) := by
  induction u using FreeGroup.induction_on with
  | C1 => simp [exponent]
  | of a => simp [linear, exponent]
  | inv_of a ih =>
    unfold exponent at *
    simp [linear]
  | mul a c ha hc =>
    unfold exponent at *
    simp [ha,hc]

def up (hw : A.Lifts b R w) : A.Cokernel w →+ Additive (Abelianization (A.Result b R)) :=
  QuotientAddGroup.lift _ (A.linear b R) ((AddSubgroup.closure_le _).mpr (by
    rintro _ ⟨u,hu,rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, A.linear_count]
    unfold raw
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    rcases hu with hu | ⟨i,rfl⟩
    · rw [PresentedGroup.one_of_mem hu, map_one, map_one]
      rfl
    · rw [hw i, A.project_route, map_one]
      rfl))

lemma down_raw (hw : A.Lifts b R w) (u : FreeGroup A.Letter) :
    A.down b R w hw (Additive.ofMul (A.raw b R u)) = (↑(A.exponent u) : A.Cokernel w) := by
  rfl

lemma raw_surj : Function.Surjective (A.raw b R) := by
  intro y
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (commutator (A.Result b R)) y
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (A.kill b R) v
  obtain ⟨z,rfl⟩ := PresentedGroup.mk_surjective A.relations u
  exact ⟨z,rfl⟩

lemma exp_surj : Function.Surjective A.exponent := by
  intro y
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact ⟨1, by simp [exponent]⟩
  | of a => exact ⟨FreeGroup.of a, by simp [exponent]⟩
  | neg a ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u⁻¹, by rw [← hu]; simp [exponent]⟩
  | add a c ha hc =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hc
    exact ⟨u*v, by simp [exponent]⟩

lemma rank_formula (hw : A.Lifts b R w) :
    bOne (A.Result b R) = Module.rank ℤ (A.Cokernel w) := by
  let e : Additive (Abelianization (A.Result b R)) ≃+ A.Cokernel w :=
    { A.down b R w hw with
      invFun := A.up b R w hw
      left_inv := by
        intro a
        obtain ⟨v,rfl⟩ := Additive.ofMul.surjective a
        obtain ⟨u,rfl⟩ := A.raw_surj b R v
        exact A.linear_count b R u
      right_inv := by
        intro a
        obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (A.rows w) a
        obtain ⟨u,rfl⟩ := A.exp_surj v
        change A.down b R w hw (A.linear b R (A.exponent u)) = _
        rw [A.linear_count]
        exact A.down_raw b R w hw u }
  exact e.toIntLinearEquiv.rank_eq

end Cover

end
end OMA.S_mo_468904

open OMA.S_mo_468904 Set

theorem OMA.solution : type_of% @OMA.S_mo_468904.main := by
  intro f n _ _ hc charts
  let _ : LocallyPathConnectedSpace (surface f n) := localPaths
  let _ : PathConnectedSpace (surface f n) :=
    pathConnectedSpace_iff_connectedSpace.mpr (isConnected_iff_connectedSpace.mp hc)
  refine ⟨atlasExists, ?_⟩
  intro b J A
  refine ⟨A.routesExist b, ?_⟩
  intro R
  let e := (A.compute b).trans (A.collapse b R)
  refine ⟨⟨e⟩, ?_, ?_⟩
  · exact Classical.axiomOfChoice (fun i => PresentedGroup.mk_surjective A.relations (R.t i))
  · intro w hw
    refine ⟨(bOne_iso e).trans (A.rank_formula b R w hw), ?_⟩
    intro hj he
    exact (A.finite_data b R).1.union (finite_range w)
