import OMAReductions.R_wp_connellys_blooming_conjecture_R1

/-!
# Finite distance tests for a fixed polyhedral net

Reduction of wp-connellys-blooming-conjecture.R1.H2.
Credit: @Eloitor

Choose one distance interval for each pair of material points. On each
plate the interval is a singleton. For distinct points with one in the
interior, its lower endpoint is positive. Its upper endpoint tends to zero
as the second point approaches the first. All choices precede sampling.

For a finite sample T and tolerance ε, take a finite ε/4-net V in the
ambient ball containing the sampled endpoints. Vertices of a finite graph
are maps T → V satisfying the distance bounds up to ε. Join two maps if
each point moves by at most ε. Every two-coloring separating the endpoints
must have a bichromatic edge. We require no compatibility between graphs.

The two geometric cases distinguish an embedded development from one
where distinct boundary points touch. Neither permits additional hinges.
The lemma tests_of_blooming checks that any genuine motion supplies the
bounds and passes all tests. The main implication only needs the tests.

Geometric background: Demaine et al., Continuous Blooming of Convex
Polyhedra, https://arxiv.org/abs/0906.2461.
-/

namespace OMA.R_wp_connellys_blooming_conjecture_R1_H2_R2

open Set Filter Topology Metric OMA.S_wp_connellys_blooming_conjecture

/-- A continuous real separator for two distinct components of a closed
subspace of a compact Hausdorff space, defined on the whole ambient space. -/
lemma separator {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {K : Set X} (hK : IsClosed K) (a b : K) (h : b ∉ connectedComponent a) :
    ∃ p : C(X, ℝ), p a = 0 ∧ p b = 1 ∧ ∀ z ∈ K, p z = 0 ∨ p z = 1 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at h
  obtain ⟨⟨U, hU, ha⟩, hb⟩ := not_forall.mp h
  have hc := hK.isClosedMap_subtype_val
  obtain ⟨p,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
    (hc U hU.isClosed) (hc Uᶜ hU.isOpen.isClosed_compl)
    (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  refine ⟨p, h0 (mem_image_of_mem _ ha), h1 (mem_image_of_mem _ hb), ?_⟩
  intro z hz
  by_cases hu : (⟨z,hz⟩ : K) ∈ U
  · exact Or.inl (h0 ⟨⟨z,hz⟩,hu,rfl⟩)
  · exact Or.inr (h1 ⟨⟨z,hz⟩,hu,rfl⟩)

/-- Compactness turns simultaneous finite tests at every positive tolerance
into simultaneous exact tests. The index set need not be countable. -/
lemma compact_tests {X I : Type*} [TopologicalSpace X] {C : Set X} (hc : IsCompact C)
    (test : I → ℝ → Set X) (closed : ∀ i ε, IsClosed (test i ε))
    (mono : ∀ i, Monotone (test i))
    (finite : ∀ T : Finset I, ∀ ε : ℝ, 0 < ε → ∃ z ∈ C, ∀ i ∈ T, z ∈ test i ε) :
    ∃ z ∈ C, ∀ i ε, 0 < ε → z ∈ test i ε := by
  classical
  let J := I × {ε : ℝ // 0 < ε}
  let A (j : J) := test j.1 j.2.val
  have hfin (s : Finset J) : (C ∩ ⋂ j ∈ s, A j).Nonempty := by
    obtain ⟨ε,hε,hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ s, ε ≤ j.2.val := by
      by_cases hs : s.Nonempty
      · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun j => j.2.val) hs
        exact ⟨_, j.2.property, hmin⟩
      · exact ⟨1,one_pos,fun j hj => (hs ⟨j,hj⟩).elim⟩
    obtain ⟨z,hz,ht⟩ := finite (s.image Prod.fst) ε hε
    exact ⟨z,hz,mem_iInter₂.mpr fun j hj =>
      mono j.1 (hle j hj) (ht _ (Finset.mem_image_of_mem _ hj))⟩
  obtain ⟨z,hz,hA⟩ := hc.inter_iInter_nonempty A (fun j => closed _ _) hfin
  exact ⟨z,hz,fun i ε hε => mem_iInter.mp hA (i,⟨ε,hε⟩)⟩

/-- Finite samples suffice. The intermediate frames may jump and need
satisfy the distance constraints only approximately, on the sampled set.
The bounds must be fixed before choosing the sample and tolerance. -/
lemma sampled_cuts {I Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (lo hi : I → I → ℝ)
    (K : Set (I → Y)) (hK : ∀ f, f ∈ K ↔
      ∀ x y, lo x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ hi x y)
    (a b : K)
    (cuts :
      ∀ T : Finset I, ∀ ε : ℝ, 0 < ε →
        ∀ V : Finset Y,
        (∀ y, ∃ v ∈ V, dist y v ≤ ε / 4) →
        ∀ ends : ∀ x : T, a.val x ∈ V ∧ b.val x ∈ V,
        let ok := fun f : T → V => ∀ x y : T,
          lo x y ≤ dist (f x) (f y) + ε ∧ dist (f x) (f y) ≤ hi x y + ε
        ∀ c : (T → V) → Prop, c (fun x => ⟨a.val x,(ends x).1⟩) →
          ¬ c (fun x => ⟨b.val x,(ends x).2⟩) →
          ∃ f g : T → V, c f ∧ ¬ c g ∧ ok f ∧ ok g ∧ ∀ x, dist (f x) (g x) ≤ ε) :
    b ∈ connectedComponent a := by
  classical
  have hc : IsClosed K := by
    have e : K = ⋂ x, ⋂ y, {f : I → Y |
        lo x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ hi x y} := by
      ext f
      simp only [hK, mem_iInter, mem_ofPred_eq]
    rw [e]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    have hd := (continuous_apply (A := fun _ : I => Y) x).dist (continuous_apply y)
    exact (isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)
  by_contra hn
  obtain ⟨p,h0,h1,hp⟩ := separator hc a b hn
  let X := I → Y
  -- Keep the two sides of the separator in a closed subset of the product.
  -- No diagonal pair over K belongs to it.
  let C : Set (X × X) := {z | p z.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p z.2}
  have hC : IsCompact C :=
    ((isClosed_le (p.continuous.comp continuous_fst) continuous_const).inter
      (isClosed_le continuous_const (p.continuous.comp continuous_snd)) : IsClosed C).isCompact
  let test (i : I × I) (ε : ℝ) : Set (X × X) := {z |
    dist (z.1 i.1) (z.2 i.1) ≤ ε ∧
    lo i.1 i.2 ≤ dist (z.1 i.1) (z.1 i.2) + ε ∧
    dist (z.1 i.1) (z.1 i.2) ≤ hi i.1 i.2 + ε}
  have closed (i : I × I) (ε : ℝ) : IsClosed (test i ε) := by
    have f (x : I) : Continuous (fun z : X × X => z.1 x) :=
      (continuous_apply x).comp continuous_fst
    have g (x : I) : Continuous (fun z : X × X => z.2 x) :=
      (continuous_apply x).comp continuous_snd
    have d := (f i.1).dist (f i.2)
    exact (isClosed_le ((f i.1).dist (g i.1)) continuous_const).inter
      ((isClosed_le continuous_const (d.add continuous_const)).inter
        (isClosed_le d continuous_const))
  have mono (i : I × I) : Monotone (test i) := by
    rintro ε δ h z ⟨hm,hl,hu⟩
    exact ⟨hm.trans h, hl.trans (add_le_add_right h _), hu.trans (add_le_add_right h _)⟩
  have finite (T : Finset (I × I)) (ε : ℝ) (hε : 0 < ε) :
      ∃ z ∈ C, ∀ i ∈ T, z ∈ test i ε := by
    let S := T.image Prod.fst ∪ T.image Prod.snd
    obtain ⟨U,_,hu,hcov⟩ := finite_cover_balls_of_compact
      (isCompact_univ : IsCompact (univ : Set Y)) (show 0 < ε / 4 by positivity)
    let V := hu.toFinset ∪ (S.image a.val ∪ S.image b.val)
    have cover (y : Y) : ∃ v ∈ V, dist y v ≤ ε / 4 := by
      obtain ⟨v,hv,hy⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
      exact ⟨v,Finset.mem_union_left _ (hu.mem_toFinset.mpr hv), (mem_ball.mp hy).le⟩
    have ends (x : S) : a.val x ∈ V ∧ b.val x ∈ V :=
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ x.property)),
       Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.property))⟩
    -- A sampled frame has the first color if some extension is on the
    -- low side. The extension need not itself satisfy the bounds.
    let c (f : S → V) := ∃ u : X, p u ≤ 1 / 2 ∧ ∀ x : S, u x = (f x).val
    have ca : c (fun x => ⟨a.val x,(ends x).1⟩) :=
      ⟨a.val,by rw [h0]; norm_num,fun _ => rfl⟩
    by_cases cb : c (fun x => ⟨b.val x,(ends x).2⟩)
    -- If the second endpoint also has the first color, it already gives
    -- a crossing pair agreeing exactly on this sample.
    · obtain ⟨u,hu',he⟩ := cb
      refine ⟨(u,b.val), ⟨hu',by change 1 / 2 ≤ p b.val; rw [h1]; norm_num⟩, ?_⟩
      intro i hiT
      have ex : u i.1 = b.val i.1 :=
        he ⟨i.1,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiT)⟩
      have ey : u i.2 = b.val i.2 :=
        he ⟨i.2,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiT)⟩
      have h := (hK b.val).mp b.property i.1 i.2
      simp only [test, mem_ofPred_eq, ex, ey, dist_self]
      exact ⟨hε.le,h.1.trans (le_add_of_nonneg_right hε.le),h.2.trans (le_add_of_nonneg_right hε.le)⟩
    obtain ⟨f,g,cf,cg,hf,_,hd⟩ := cuts S ε hε V cover ends c ca cb
    obtain ⟨u,hpu,eu⟩ := cf
    let v (i : I) := if hi : i ∈ S then (g ⟨i,hi⟩).val else b.val i
    have ev (x : S) : v x = (g x).val := by simp only [v,dif_pos x.property]
    have hpv : 1 / 2 ≤ p v := le_of_not_gt fun h => cg ⟨v,h.le,ev⟩
    refine ⟨(u,v), ⟨hpu,hpv⟩, ?_⟩
    intro i hiT
    let x : S := ⟨i.1,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiT)⟩
    let y : S := ⟨i.2,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiT)⟩
    change dist (u x) (v x) ≤ ε ∧ lo x y ≤ dist (u x) (u y) + ε ∧
      dist (u x) (u y) ≤ hi x y + ε
    rw [eu,eu,ev]
    exact ⟨hd x,hf x y⟩
  -- A limiting pair agrees at every coordinate and satisfies all exact
  -- bounds, contradicting the separator.
  obtain ⟨⟨f,g⟩,⟨hf,hg⟩,ht⟩ := compact_tests hC test closed mono finite
  have he : f = g := by
    funext x
    apply dist_le_zero.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact (ht (x,x) ε hε).1
  have hfK : f ∈ K := (hK f).mpr fun x y =>
    ⟨le_of_forall_pos_le_add fun ε hε => (ht (x,y) ε hε).2.1,
     le_of_forall_pos_le_add fun ε hε => (ht (x,y) ε hε).2.2⟩
  change p f ≤ 1 / 2 at hf
  change 1 / 2 ≤ p g at hg
  rw [← he] at hg
  rcases hp f hfK with h | h <;> linarith

/-- The diagonal control on the upper envelope upgrades the product
topology to joint continuity in the placement and material arguments. -/
lemma joint {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    (e : X → I → Space) (hc : ∀ i, Continuous fun f => e f i)
    (hi : I → I → ℝ) (hd : ∀ i, Tendsto (hi i) (𝓝 i) (𝓝 0))
    (hu : ∀ f i j, dist (e f i) (e f j) ≤ hi i j) :
    Continuous (fun z : X × I => e z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,x⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun z : X × I => hi x z.2) (𝓝 (f,x)) (𝓝 0) :=
    (hd x).comp continuous_snd.continuousAt
  have h₂ : Tendsto (fun z : X × I => dist (e z.1 x) (e f x)) (𝓝 (f,x)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hc x).comp continuous_fst).continuousAt
  have h := h₁.add h₂
  rw [zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall ?_) h
  intro z
  exact (dist_triangle _ (e z.1 x) _).trans
    (add_le_add (by rw [dist_comm]; exact hu z.1 x z.2) le_rfl)

/-- A bipartition of a preconnected metric space with two inhabited
parts has arbitrarily short crossing edges. -/
lemma short_crossing {Z : Type*} [MetricSpace Z] [PreconnectedSpace Z]
    (s : Set Z) {a b : Z} (ha : a ∈ s) (hb : b ∉ s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ s, ∃ w ∉ s, dist z w < δ := by
  by_contra! h
  have ho : IsOpen s := Metric.isOpen_iff.mpr fun z hz =>
    ⟨δ,hδ,fun w hw => by
      by_contra hn
      exact (h z hz w hn).not_gt (mem_ball'.mp hw)⟩
  have hc : IsOpen sᶜ := Metric.isOpen_iff.mpr fun w hw =>
    ⟨δ,hδ,fun z hz hzs => (h z hzs w hw).not_gt (mem_ball.mp hz)⟩
  exact hb ((IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨a,ha⟩).symm ▸ mem_univ b)

/-- Discretizing a genuine continuous family costs at most twice the
covering radius per distance. The rounding fixes the endpoint samples. -/
lemma round_family {I Y Z : Type*} [MetricSpace I] [CompactSpace I] [MetricSpace Y]
    [MetricSpace Z] [CompactSpace Z] [PreconnectedSpace Z]
    (lo hi : I → I → ℝ) (u : Z → I → Y)
    (hc : Continuous (fun p : Z × I => u p.1 p.2))
    (bounds : ∀ z x y, lo x y ≤ dist (u z x) (u z y) ∧ dist (u z x) (u z y) ≤ hi x y)
    (a b : Z) :
      ∀ T : Finset I, ∀ ε : ℝ, 0 < ε →
        ∀ V : Finset Y,
        (∀ y, ∃ v ∈ V, dist y v ≤ ε / 4) →
        ∀ ends : ∀ x : T, u a x ∈ V ∧ u b x ∈ V,
        let ok := fun f : T → V => ∀ x y : T,
          lo x y ≤ dist (f x) (f y) + ε ∧ dist (f x) (f y) ≤ hi x y + ε
        ∀ c : (T → V) → Prop, c (fun x => ⟨u a x,(ends x).1⟩) →
          ¬ c (fun x => ⟨u b x,(ends x).2⟩) →
          ∃ f g : T → V, c f ∧ ¬ c g ∧ ok f ∧ ok g ∧ ∀ x, dist (f x) (g x) ≤ ε
    := by
  classical
  intro T ε hε V cover ends ok c ca cb
  have pick (y : Y) : ∃ v : V, dist y v.val ≤ ε / 4 ∧ (y ∈ V → v.val = y) := by
    by_cases h : y ∈ V
    · exact ⟨⟨y,h⟩,by simp [show 0 ≤ ε / 4 by positivity],fun _ => rfl⟩
    obtain ⟨v,hv,hd⟩ := cover y
    exact ⟨⟨v,hv⟩,hd,fun h' => (h h').elim⟩
  choose q hq hfix using pick
  let r (z : Z) (x : T) := q (u z x)
  have he (z : Z) (x : T) : dist (u z x) (r z x).val ≤ ε / 4 := hq _
  have he' (z : Z) (x : T) : dist (r z x).val (u z x) ≤ ε / 4 := by
    rw [dist_comm]; exact he _ _
  have good (z : Z) : ok (r z) := by
    intro x y
    obtain ⟨hl,hu⟩ := bounds z x.val y.val
    change lo x y ≤ dist (r z x).val (r z y).val + ε ∧
      dist (r z x).val (r z y).val ≤ hi x y + ε
    constructor
    · linarith only [hε,hl,he z x,he' z y,
        dist_triangle4 (u z x) (r z x).val (r z y).val (u z y)]
    · linarith only [hε,hu,he' z x,he z y,
        dist_triangle4 (r z x).val (u z x) (u z y) (r z y).val]
  have ha : c (r a) := by
    rw [show r a = fun x => ⟨u a x,(ends x).1⟩ from
      funext fun x => Subtype.ext (hfix _ (ends x).1)]
    exact ca
  have hb : ¬ c (r b) := by
    rw [show r b = fun x => ⟨u b x,(ends x).2⟩ from
      funext fun x => Subtype.ext (hfix _ (ends x).2)]
    exact cb
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (ε / 2) (by positivity)
  obtain ⟨z,hz,w,hw,d⟩ := short_crossing {z | c (r z)} (a := a) (b := b) ha hb hδ
  refine ⟨r z,r w,hz,hw,good z,good w,?_⟩
  intro x
  have hzw : dist (u z x) (u w x) < ε / 2 :=
    hclose (a := (z,x.val)) (b := (w,x.val)) (by rwa [dist_prod_same_right])
  change dist (r z x).val (r w x).val ≤ ε
  linarith only [hzw,he' z x,he w x,
    dist_triangle4 (r z x).val (u z x) (u w x) (r w x).val]

/-- The order of quantifiers in the tests is necessary for any actual
blooming. Use the minimum and maximum distance over the entire motion,
even for pairs which are very close to a seam. -/
lemma tests_of_blooming {P : Set Space} {D : Set Paper} {folded flat : Paper → Space}
    (disk : IsCutDisk D folded) (bloom : HasBlooming P D folded flat) :
    ∃ (R : ℝ) (lo hi : D → D → ℝ) (A B : D → closedBall (0 : Space) R),
      (∀ x, (A x).val = folded x ∧ (B x).val = flat x) ∧
      (∀ x, Tendsto (hi x) (𝓝 x) (𝓝 0)) ∧
      (∀ x y : D, x.val ∈ interior D → x ≠ y → 0 < lo x y) ∧
      (∀ F : Set Space, IsExposed ℝ P F → Module.finrank ℝ (vectorSpan ℝ F) = 2 →
        ∀ U : Set Paper, IsPreconnected U → U ⊆ interior D →
          MapsTo folded U (intrinsicInterior ℝ F) →
          ∀ x y : D, x.val ∈ U → y.val ∈ U →
            lo x y = dist (folded x) (folded y) ∧ hi x y = lo x y) ∧
      (∀ x y, (lo x y ≤ dist (A x) (A y) ∧ dist (A x) (A y) ≤ hi x y) ∧
        (lo x y ≤ dist (B x) (B y) ∧ dist (B x) (B y) ≤ hi x y)) ∧
      ∀ T : Finset D, ∀ ε : ℝ, 0 < ε →
        ∀ V : Finset (closedBall (0 : Space) R),
        (∀ y, ∃ v ∈ V, dist y v ≤ ε / 4) →
        ∀ ends : ∀ x : T, A x ∈ V ∧ B x ∈ V,
        let ok := fun f : T → V => ∀ x y : T,
          lo x y ≤ dist (f x) (f y) + ε ∧ dist (f x) (f y) ≤ hi x y + ε
        ∀ c : (T → V) → Prop, c (fun x => ⟨A x,(ends x).1⟩) →
          ¬ c (fun x => ⟨B x,(ends x).2⟩) →
          ∃ f g : T → V, c f ∧ ¬ c g ∧ ok f ∧ ok g ∧ ∀ x, dist (f x) (g x) ≤ ε
    := by
  classical
  obtain ⟨motion,hc,hs,ht,hlegal⟩ := bloom
  obtain ⟨homeo⟩ := disk.1
  let : CompactSpace D := homeo.symm.compactSpace
  let Z := Icc (0 : ℝ) 1
  let a : Z := ⟨0,left_mem_Icc.mpr zero_le_one⟩
  let b : Z := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  let e (z : Z) (x : D) := motion z x
  have he : Continuous (fun p : Z × D => e p.1 p.2) := by
    have hc' := continuousOn_iff_continuous_domRestrict.mp hc
    exact hc'.comp (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd) :
      Continuous (fun p : Z × D => (p.1.val,p.2.val))).subtype_mk
      (fun p => show (p.1.val,p.2.val) ∈ Z ×ˢ D from ⟨p.1.property,p.2.property⟩))
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp
    (isCompact_range he).isBounded
  let u (z : Z) (x : D) : closedBall (0 : Space) R := ⟨e z x,hR ⟨(z,x),rfl⟩⟩
  have hu : Continuous (fun p : Z × D => u p.1 p.2) := he.subtype_mk _
  let d (x y : D) (z : Z) := dist (e z x) (e z y)
  have he' (x : D) : Continuous (fun z => e z x) :=
    he.comp (continuous_id.prodMk continuous_const)
  have hd (x y : D) : Continuous (d x y) := (he' x).dist (he' y)
  have bounds (x y : D) : ∃ l h : Z, ∀ z, d x y l ≤ d x y z ∧ d x y z ≤ d x y h := by
    have hn : (univ : Set Z).Nonempty := ⟨a,mem_univ _⟩
    obtain ⟨l,_,hl⟩ := isCompact_univ.exists_isMinOn hn (hd x y).continuousOn
    obtain ⟨h,_,hh⟩ := isCompact_univ.exists_isMaxOn hn (hd x y).continuousOn
    exact ⟨l,h,fun z => ⟨hl (mem_univ z),hh (mem_univ z)⟩⟩
  choose l h hb using bounds
  let lo (x y : D) := d x y (l x y)
  let hi (x y : D) := d x y (h x y)
  refine ⟨R,lo,hi,u a,u b,fun x => ⟨hs x.property,ht x.property⟩,?_,?_,?_,
    fun x y => ⟨hb x y a,hb x y b⟩,round_family lo hi u hu (fun z x y => hb x y z) a b⟩
  · intro x
    apply Metric.tendsto_nhds_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous he) ε hε
    refine ⟨δ,hδ,?_⟩
    intro y hy
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ hi x y from dist_nonneg)]
    exact hclose (a := (h x y,x)) (b := (h x y,y))
      (by rw [dist_prod_same_left,dist_comm]; exact hy)
  · intro x y hx hne
    apply dist_pos.mpr
    intro eq
    exact hne (Subtype.ext ((hlegal _ (l x y).property).2 x hx y y.property eq))
  · intro F hF dim U hU hsub hmap x y hx hy
    have frozen (z : Z) : d x y z = dist (folded x) (folded y) :=
      (hlegal _ z.property).1 F hF dim U hU hsub hmap x hx y hy
    exact ⟨frozen _,(frozen _).trans (frozen _).symm⟩

/-- Embedded planar developments. -/
def H1 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
    IsNet P D folded flat → InjOn flat D →
    ∃ (R : ℝ) (lo hi : D → D → ℝ) (A B : D → closedBall (0 : Space) R),
      (∀ x, (A x).val = folded x ∧ (B x).val = flat x) ∧
      (∀ x, Tendsto (hi x) (𝓝 x) (𝓝 0)) ∧
      (∀ x y : D, x.val ∈ interior D → x ≠ y → 0 < lo x y) ∧
      (∀ F : Set Space, IsExposed ℝ P F → Module.finrank ℝ (vectorSpan ℝ F) = 2 →
        ∀ U : Set Paper, IsPreconnected U → U ⊆ interior D →
          MapsTo folded U (intrinsicInterior ℝ F) →
          ∀ x y : D, x.val ∈ U → y.val ∈ U →
            lo x y = dist (folded x) (folded y) ∧ hi x y = lo x y) ∧
      (∀ x y, (lo x y ≤ dist (A x) (A y) ∧ dist (A x) (A y) ≤ hi x y) ∧
        (lo x y ≤ dist (B x) (B y) ∧ dist (B x) (B y) ≤ hi x y)) ∧
      ∀ T : Finset D, ∀ ε : ℝ, 0 < ε →
        ∀ V : Finset (closedBall (0 : Space) R),
        (∀ y, ∃ v ∈ V, dist y v ≤ ε / 4) →
        ∀ ends : ∀ x : T, A x ∈ V ∧ B x ∈ V,
        let ok := fun f : T → V => ∀ x y : T,
          lo x y ≤ dist (f x) (f y) + ε ∧ dist (f x) (f y) ≤ hi x y + ε
        ∀ c : (T → V) → Prop, c (fun x => ⟨A x,(ends x).1⟩) →
          ¬ c (fun x => ⟨B x,(ends x).2⟩) →
          ∃ f g : T → V, c f ∧ ¬ c g ∧ ok f ∧ ok g ∧ ∀ x, dist (f x) (g x) ≤ ε

/-- Developments with boundary contact. -/
def H2 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
    IsNet P D folded flat → ¬ InjOn flat D →
    ∃ (R : ℝ) (lo hi : D → D → ℝ) (A B : D → closedBall (0 : Space) R),
      (∀ x, (A x).val = folded x ∧ (B x).val = flat x) ∧
      (∀ x, Tendsto (hi x) (𝓝 x) (𝓝 0)) ∧
      (∀ x y : D, x.val ∈ interior D → x ≠ y → 0 < lo x y) ∧
      (∀ F : Set Space, IsExposed ℝ P F → Module.finrank ℝ (vectorSpan ℝ F) = 2 →
        ∀ U : Set Paper, IsPreconnected U → U ⊆ interior D →
          MapsTo folded U (intrinsicInterior ℝ F) →
          ∀ x y : D, x.val ∈ U → y.val ∈ U →
            lo x y = dist (folded x) (folded y) ∧ hi x y = lo x y) ∧
      (∀ x y, (lo x y ≤ dist (A x) (A y) ∧ dist (A x) (A y) ≤ hi x y) ∧
        (lo x y ≤ dist (B x) (B y) ∧ dist (B x) (B y) ≤ hi x y)) ∧
      ∀ T : Finset D, ∀ ε : ℝ, 0 < ε →
        ∀ V : Finset (closedBall (0 : Space) R),
        (∀ y, ∃ v ∈ V, dist y v ≤ ε / 4) →
        ∀ ends : ∀ x : T, A x ∈ V ∧ B x ∈ V,
        let ok := fun f : T → V => ∀ x y : T,
          lo x y ≤ dist (f x) (f y) + ε ∧ dist (f x) (f y) ≤ hi x y + ε
        ∀ c : (T → V) → Prop, c (fun x => ⟨A x,(ends x).1⟩) →
          ¬ c (fun x => ⟨B x,(ends x).2⟩) →
          ∃ f g : T → V, c f ∧ ¬ c g ∧ ok f ∧ ok g ∧ ∀ x, dist (f x) (g x) ≤ ε

/-- Turn bounded pointwise configurations into legal continuous maps.
The lower bounds exclude interior collisions, while degenerate intervals
give exactly the rigid distances on each original plate. -/
lemma lift_tests (P : Set Space) (D : Set Paper) (folded flat : Paper → Space)
    (S : Set C(D, Space)) (hS : ∀ f, f ∈ S ↔ ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos)
    (a b : S) (ha : ∀ x : D, a.val x = folded x) (hb : ∀ x : D, b.val x = flat x)
    (tests :
    ∃ (R : ℝ) (lo hi : D → D → ℝ) (A B : D → closedBall (0 : Space) R),
      (∀ x, (A x).val = folded x ∧ (B x).val = flat x) ∧
      (∀ x, Tendsto (hi x) (𝓝 x) (𝓝 0)) ∧
      (∀ x y : D, x.val ∈ interior D → x ≠ y → 0 < lo x y) ∧
      (∀ F : Set Space, IsExposed ℝ P F → Module.finrank ℝ (vectorSpan ℝ F) = 2 →
        ∀ U : Set Paper, IsPreconnected U → U ⊆ interior D →
          MapsTo folded U (intrinsicInterior ℝ F) →
          ∀ x y : D, x.val ∈ U → y.val ∈ U →
            lo x y = dist (folded x) (folded y) ∧ hi x y = lo x y) ∧
      (∀ x y, (lo x y ≤ dist (A x) (A y) ∧ dist (A x) (A y) ≤ hi x y) ∧
        (lo x y ≤ dist (B x) (B y) ∧ dist (B x) (B y) ≤ hi x y)) ∧
      ∀ T : Finset D, ∀ ε : ℝ, 0 < ε →
        ∀ V : Finset (closedBall (0 : Space) R),
        (∀ y, ∃ v ∈ V, dist y v ≤ ε / 4) →
        ∀ ends : ∀ x : T, A x ∈ V ∧ B x ∈ V,
        let ok := fun f : T → V => ∀ x y : T,
          lo x y ≤ dist (f x) (f y) + ε ∧ dist (f x) (f y) ≤ hi x y + ε
        ∀ c : (T → V) → Prop, c (fun x => ⟨A x,(ends x).1⟩) →
          ¬ c (fun x => ⟨B x,(ends x).2⟩) →
          ∃ f g : T → V, c f ∧ ¬ c g ∧ ok f ∧ ok g ∧ ∀ x, dist (f x) (g x) ≤ ε
    ) : connectedComponent a = connectedComponent b := by
  classical
  obtain ⟨R,lo,hi,A,B,hAB,hd,hsep,hrigid,hab,cuts⟩ := tests
  let Y := closedBall (0 : Space) R
  let K : Set (D → Y) := {f | ∀ x y, lo x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ hi x y}
  let a' : K := ⟨A, fun x y => (hab x y).1⟩
  let b' : K := ⟨B, fun x y => (hab x y).2⟩
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have link := sampled_cuts lo hi K (fun _ => Iff.rfl) a' b' cuts
  let e (f : K) (x : D) : Space := (f.val x).val
  have hc (x : D) : Continuous (fun f : K => e f x) :=
    continuous_subtype_val.comp ((continuous_apply x).comp continuous_subtype_val)
  have he := joint e hc hi hd (fun f i j => (f.property i j).2)
  let m (f : K) : C(D, Space) :=
    ⟨e f, he.comp (continuous_const.prodMk continuous_id)⟩
  have hm : Continuous m := ContinuousMap.continuous_of_continuous_uncurry m he
  have legal (f : K) : m f ∈ S := by
    let pos (x : Paper) := if hx : x ∈ D then e f ⟨x,hx⟩ else 0
    have agree (x : D) : pos x = e f x := by simp only [pos, dif_pos x.property]
    refine (hS _).mpr ⟨pos, agree, ?_, ?_⟩
    · intro F hF dim U hU hsub hmap x hx y hy
      let i : D := ⟨x,interior_subset (hsub hx)⟩
      let j : D := ⟨y,interior_subset (hsub hy)⟩
      obtain ⟨hl,hu⟩ := hrigid F hF dim U hU hsub hmap i j hx hy
      have h := f.property i j
      change dist (pos i) (pos j) = dist (folded i) (folded j)
      rw [agree,agree,← hl]
      exact le_antisymm (h.2.trans_eq hu) h.1
    · intro x hx y hy eq
      let i : D := ⟨x,interior_subset hx⟩
      let j : D := ⟨y,hy⟩
      by_contra hne
      have hpos := hsep i j hx (fun h => hne (congrArg Subtype.val h))
      have hdist : lo i j ≤ dist (e f i) (e f j) := (f.property i j).1
      rw [← agree, ← agree, show pos i = pos j from eq, dist_self] at hdist
      exact hpos.not_ge hdist
  let L : K → S := fun f => ⟨m f,legal f⟩
  have hL : Continuous L := hm.subtype_mk _
  have ea : L a' = a := Subtype.ext (ContinuousMap.ext fun x => (hAB x).1.trans (ha x).symm)
  have eb : L b' = b := Subtype.ext (ContinuousMap.ext fun x => (hAB x).2.trans (hb x).symm)
  have hp := hL.mapsTo_connectedComponent a' link
  rw [ea,eb] at hp
  exact (connectedComponent_eq_iff_mem.mpr hp).symm

theorem main : H1 → H2 → OMA.R_wp_connellys_blooming_conjecture_R1.H2 := by
  intro embedded touching vertices P full D folded flat net S a b ha hb
  apply lift_tests P D folded flat S (fun _ => Iff.rfl) a b ha hb
  by_cases h : InjOn flat D
  · exact embedded vertices full D folded flat net h
  · exact touching vertices full D folded flat net h

end OMA.R_wp_connellys_blooming_conjecture_R1_H2_R2
