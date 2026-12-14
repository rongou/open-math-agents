import OMAStatements.S_mo_352189

/-! Credit: @bigdegenenergy

The special case is a concentric exhaustion in smooth Euclidean coordinates,
including the bounded-radius case. For the remainder, it suffices to extend a
Euclidean change of coordinates from a neighborhood of a closed ball, agreeing
on the open ball. Compactness lets the next chart contain that closed ball's
image and the next compact set to be covered. Only normalization is proved here;
the relative extension is left as a hypothesis.
-/

namespace OMA.R_mo_352189_R1

open scoped Manifold ContDiff
open Set

universe u

/-- Smooth normalization of a concentric Euclidean exhaustion. -/
def H1 : Prop :=
  ∀ (n : ℕ) (r : ℕ → ℝ), (∀ i, 0 < r i) →
    let E := EuclideanSpace ℝ (Fin n)
    ∃ b : OpenPartialHomeomorph E E,
      b.source = univ ∧ b.target = (⋃ i, Metric.ball 0 (r i)) ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ b ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ b.symm b.target

/-- The remaining local task: preserve coordinates on an open ball, given a
smooth coordinate change on a neighborhood of its closed ball. -/
def H2 : Prop :=
  ∀ (n : ℕ),
    let E := EuclideanSpace ℝ (Fin n)
    ∀ (e : PartialDiffeomorph (𝓡 n) (𝓡 n) E E ∞) (r : ℝ),
      0 < r → Metric.closedBall 0 r ⊆ e.source →
      ∃ d : Diffeomorph (𝓡 n) (𝓡 n) E E ∞, EqOn d e (Metric.ball 0 r)

section

private theorem round_union {n : ℕ} (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) :
    (⋃ i, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) = univ ∨
    ∃ R > 0, (⋃ i, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) = Metric.ball 0 R := by
  by_cases h : BddAbove (range r)
  · right
    refine ⟨sSup (range r), (hr 0).trans_le (le_csSup h (mem_range_self 0)), ?_⟩
    ext x
    simp only [mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.trans_le (le_csSup h (mem_range_self i))
    · intro hx
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge (csSup_le (range_nonempty r) (by rintro _ ⟨i, rfl⟩; exact hn i))) hx
  · left
    apply eq_univ_of_forall
    intro x
    rw [mem_iUnion]
    by_contra hn
    push Not at hn
    exact h ⟨dist x 0, by
      rintro _ ⟨i, rfl⟩
      exact le_of_not_gt (fun hi => hn i (Metric.mem_ball.mpr hi))⟩

private theorem concentric_case : H1 := by
  intro n r hr
  rcases round_union (n := n) r hr with hall | ⟨R, hR, hball⟩
  · exact ⟨OpenPartialHomeomorph.refl _, rfl, hall.symm, contMDiff_id,
      contMDiff_id.contMDiffOn⟩
  · let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) R
    have hbt : b.target = Metric.ball 0 R := OpenPartialHomeomorph.univBall_target _ hR
    refine ⟨b, OpenPartialHomeomorph.univBall_source _ _, hbt.trans hball.symm,
      ContDiff.contMDiff OpenPartialHomeomorph.contDiff_univBall, ?_⟩
    rw [hbt]
    exact ContDiffOn.contMDiffOn OpenPartialHomeomorph.contDiffOn_univBall_symm

/-- Compose the glued bijection and its inverse with a smooth parametrization
of their Euclidean range. -/
private theorem finish_gluing {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {f : M → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → M}
    (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) (hg : ContMDiffOn (𝓡 n) (𝓡 n) ∞ g (range f))
    (hgf : Function.LeftInverse g f) (hfg : ∀ y ∈ range f, f (g y) = y)
    (b : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hbs : b.source = univ) (hbt : b.target = range f)
    (hb : ContMDiff (𝓡 n) (𝓡 n) ∞ b)
    (hb' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ b.symm b.target) :
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) := by
  have hs y : y ∈ b.source := hbs.symm ▸ mem_univ y
  have ht x : f x ∈ b.target := hbt.symm ▸ mem_range_self x
  refine ⟨{ toEquiv := ⟨b.symm ∘ f, g ∘ b, ?_, ?_⟩
            contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · intro x
    simp only [Function.comp_apply]
    rw [b.right_inv (ht x), hgf x]
  · intro y
    simp only [Function.comp_apply]
    rw [hfg (b y) (hbt ▸ b.map_source (hs y)), b.left_inv (hs y)]
  · exact contMDiffOn_univ.mp (hb'.comp hf.contMDiffOn (fun x _ => ht x))
  · exact contMDiffOn_univ.mp (hg.comp hb.contMDiffOn (fun y _ => hbt ▸ b.map_source (hs y)))

private theorem glue {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (h1 : H1) (V : ℕ → TopologicalSpace.Opens M) (r : ℕ → ℝ)
    (e : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hV : Monotone V) (hcover : (⋃ i, (V i : Set M)) = univ) (hr : ∀ i, 0 < r i)
    (he : ∀ i, (V i : Set M) ⊆ (e i).source ∧ (e i) '' (V i : Set M) = Metric.ball 0 (r i) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (e i) (e i).source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (e i).symm (e i).target)
    (hstep : ∀ i, EqOn (e (i + 1)) (e i) (V i : Set M)) :
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) := by
  classical
  have compat (i j : ℕ) (hij : i ≤ j) : EqOn (e j) (e i) (V i : Set M) := by
    induction j, hij using Nat.le_induction with
    | base => intro x hx; rfl
    | succ j hij ih =>
      intro x hx
      exact (hstep j (hV hij hx)).trans (ih hx)
  have covered (x : M) : ∃ i, x ∈ V i := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  let f : M → EuclideanSpace ℝ (Fin n) := fun x => e (covered x).choose x
  have feq (i : ℕ) : EqOn f (e i) (V i : Set M) := by
    intro x hx
    let j := (covered x).choose
    have hj : x ∈ V j := (covered x).choose_spec
    exact (compat j (max i j) (le_max_right i j) hj).symm.trans
      (compat i (max i j) (le_max_left i j) hx)
  have fs : ContMDiff (𝓡 n) (𝓡 n) ∞ f :=
    contMDiff_of_contMDiffOn_iUnion_of_isOpen
      (fun i => (he i).2.2.1.congr_mono (feq i) (he i).1) (fun i => (V i).isOpen) hcover
  have fi : Function.Injective f := by
    intro x y hxy
    obtain ⟨i, hi⟩ := covered x
    obtain ⟨j, hj⟩ := covered y
    have hx := hV (le_max_left i j) hi
    have hy := hV (le_max_right i j) hj
    exact (e (max i j)).injOn ((he _).1 hx) ((he _).1 hy)
      ((feq _ hx).symm.trans (hxy.trans (feq _ hy)))
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i => Metric.ball 0 (r i)
  have imageB (i : ℕ) : f '' (V i : Set M) = B i :=
    ((feq i).image_eq).trans (he i).2.1
  have rang : range f = ⋃ i, B i := by
    calc
      range f = f '' (⋃ i, (V i : Set M)) := by rw [hcover, image_univ]
      _ = ⋃ i, B i := by simp only [image_iUnion, imageB]
  letI : Nonempty M := ⟨(e 0).symm 0⟩
  let g := Function.invFun f
  have gleft : Function.LeftInverse g f := Function.leftInverse_invFun fi
  have gright (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ range f) : f (g y) = y :=
    Function.invFun_eq hy
  have local_inv (i : ℕ) (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ B i) :
      y ∈ (e i).target ∧ g y = (e i).symm y := by
    obtain ⟨x, hx, rfl⟩ : y ∈ (e i) '' (V i : Set M) := (he i).2.1.symm ▸ hy
    have hs := (he i).1 hx
    refine ⟨(e i).map_source hs, ?_⟩
    rw [← feq i hx, gleft x, feq i hx, (e i).left_inv hs]
  have gs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ g (range f) := by
    rw [rang, contMDiffOn_iUnion_iff_of_isOpen (fun _ => Metric.isOpen_ball)]
    intro i
    exact (he i).2.2.2.congr_mono (fun y hy => (local_inv i y hy).2)
      (fun y hy => (local_inv i y hy).1)
  obtain ⟨b, hbs, hbt, hb, hb'⟩ := h1 n r hr
  exact finish_gluing fs gs gleft gright b hbs (hbt.trans rang.symm) hb hb'

/-- Regard an entire cell parametrization as a partial diffeomorphism into `M`. -/
private theorem cell_chart {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (U : TopologicalSpace.Opens M)
    (d : Diffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) U ∞) :
    ∃ e : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      e.source = univ ∧ e.target = (U : Set M) := by
  let p := U.openPartialHomeomorphSubtypeCoe ⟨d 0⟩
  let q : PartialDiffeomorph (𝓡 n) (𝓡 n) U M ∞ :=
    { toPartialEquiv := p.toPartialEquiv
      open_source := p.open_source
      open_target := p.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := by
        intro x hx
        apply (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp
        apply contMDiffWithinAt_id.congr
        · intro y hy
          exact p.right_inv hy
        · exact p.right_inv hx }
  refine ⟨d.toPartialDiffeomorph.trans q, ?_, ?_⟩
  · change (univ ∩ (d ⁻¹' p.source)) = univ
    simp [p, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
  · change (p.target ∩ (p.symm ⁻¹' univ)) = (U : Set M)
    simp [p, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

private theorem compact_in_round_image {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
    {K : Set M} (hK : IsCompact K) (hKt : K ⊆ e.target) (t : ℝ) :
    ∃ r > max t 0, K ⊆ e '' Metric.ball 0 r := by
  let p := e.toOpenPartialHomeomorph
  have hb := (hK.image_of_continuousOn (p.symm.continuousOn.mono hKt)).isBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  refine ⟨max R (max t 0) + 1, by linarith [le_max_right R (max t 0)], ?_⟩
  intro x hx
  refine ⟨p.symm x, ?_, p.right_inv (hKt hx)⟩
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hR (mem_image_of_mem _ hx))).trans_lt
    (by linarith [le_max_left R (max t 0)]))

private theorem continue_chart {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (h2 : H2) (e b : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
    (hs : e.source = univ) (hb : b.source = univ) {r : ℝ} (hr : 0 < r)
    (hfit : e '' Metric.closedBall 0 r ⊆ b.target) :
    ∃ c : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      c.source = univ ∧ c.target = b.target ∧ EqOn c e (Metric.ball 0 r) := by
  let p := e.trans b.symm
  have hdom : Metric.closedBall 0 r ⊆ p.source := by
    intro x hx
    change x ∈ e.source ∧ e x ∈ b.target
    exact ⟨hs.symm ▸ mem_univ x, hfit (mem_image_of_mem e hx)⟩
  obtain ⟨d, hd⟩ := h2 n p r hr hdom
  refine ⟨d.toPartialDiffeomorph.trans b, ?_, ?_, ?_⟩
  · change univ ∩ (d ⁻¹' b.source) = univ
    simp [hb]
  · change b.target ∩ (b.symm ⁻¹' univ) = b.target
    simp
  · intro x hx
    change b (d x) = e x
    have hh := hd hx
    change d x = b.symm (e x) at hh
    rw [hh]
    exact b.toPartialEquiv.right_inv (hfit (mem_image_of_mem e (Metric.ball_subset_closedBall hx)))

/-- Choose charts recursively, containing the next compact set and keeping the
previous coordinates on their chosen ball. -/
private theorem build_atlas {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SigmaCompactSpace M]
    (h1 : H1) (h2 : H2) (U : ℕ → TopologicalSpace.Opens M) (hU : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = univ)
    (hc : ∀ i, Nonempty (Diffeomorph (𝓡 n) (𝓡 n) (U i) (EuclideanSpace ℝ (Fin n)) ∞)) :
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let C := PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞
  let K := compactCovering M
  have get_chart (S : Set M) (hS : IsCompact S) : ∃ b : C, b.source = univ ∧ S ⊆ b.target := by
    obtain ⟨j, hj⟩ := hS.elim_directed_cover (fun j => (U j : Set M)) (fun j => (U j).isOpen)
      (hcover.symm ▸ subset_univ S) (fun i j => ⟨max i j, hU (le_max_left i j), hU (le_max_right i j)⟩)
    obtain ⟨b, hbs, hbt⟩ := cell_chart (U j) (hc j).some.symm
    exact ⟨b, hbs, hbt.symm ▸ hj⟩
  let G := fun (i : ℕ) (p : C × ℝ) => p.1.source = univ ∧ 0 < p.2 ∧
    K i ⊆ p.1 '' Metric.ball 0 p.2
  have seed : ∃ p, G 0 p := by
    obtain ⟨b, hbs, hbt⟩ := get_chart (K 0) (isCompact_compactCovering M 0)
    obtain ⟨r, hr, hfit⟩ := compact_in_round_image b (isCompact_compactCovering M 0) hbt 0
    exact ⟨(b, r), hbs, hr.trans_le' (le_max_right 0 0), hfit⟩
  have step (i : ℕ) (p : C × ℝ) (hp : G i p) : ∃ q, G (i + 1) q ∧ p.2 ≤ q.2 ∧
      EqOn q.1 p.1 (Metric.ball 0 p.2) := by
    have hcompact : IsCompact (p.1 '' Metric.closedBall 0 p.2) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (p.1.contMDiffOn.continuousOn.mono (hp.1.symm ▸ subset_univ _))
    have hK := isCompact_compactCovering M (i + 1)
    obtain ⟨b, hbs, hbt⟩ := get_chart _ (hcompact.union hK)
    obtain ⟨c, hcs, hct, hagree⟩ := continue_chart h2 p.1 b hp.1 hbs hp.2.1
      (subset_union_left.trans hbt)
    obtain ⟨s, hs, hfit⟩ := compact_in_round_image c hK
      (hct.symm ▸ subset_union_right.trans hbt) p.2
    exact ⟨(c, s), ⟨hcs, (le_max_right p.2 0).trans_lt hs, hfit⟩,
      ((le_max_left p.2 0).trans_lt hs).le, hagree⟩
  let a : (i : ℕ) → {p : C × ℝ // G i p} := fun i =>
    Nat.rec (motive := fun j => {p : C × ℝ // G j p}) ⟨seed.choose, seed.choose_spec⟩
      (fun j p => ⟨(step j p.val p.property).choose, (step j p.val p.property).choose_spec.1⟩) i
  let e : ℕ → OpenPartialHomeomorph E M := fun i => (a i).val.1.toOpenPartialHomeomorph
  let r : ℕ → ℝ := fun i => (a i).val.2
  have es (i : ℕ) : (e i).source = univ := (a i).property.1
  have hs (i : ℕ) (x : E) : x ∈ (e i).source := (es i).symm ▸ mem_univ x
  have agrees (i : ℕ) : r i ≤ r (i + 1) ∧ EqOn (e (i + 1)) (e i) (Metric.ball 0 (r i)) :=
    (step i (a i).val (a i).property).choose_spec.2
  let V : ℕ → TopologicalSpace.Opens M := fun i =>
    ⟨e i '' Metric.ball 0 (r i), (e i).isOpen_image_of_subset_source Metric.isOpen_ball (fun x _ => hs i x)⟩
  apply glue h1 V r (fun i => (e i).symm)
  · apply monotone_nat_of_le_succ
    intro i y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ e i '' Metric.ball 0 (r i) := hy
    exact ⟨x, Metric.ball_subset_ball (agrees i).1 hx, (agrees i).2 hx⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ : ∃ i, x ∈ K i := mem_iUnion.mp ((iUnion_compactCovering M).symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, (a i).property.2.2 hi⟩
  · exact fun i => (a i).property.2.1
  · intro i
    have hv : (V i : Set M) ⊆ (e i).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact (e i).map_source (hs i x)
    refine ⟨hv, ?_, (a i).val.1.contMDiffOn_invFun, (a i).val.1.contMDiffOn_toFun⟩
    change (e i).symm '' (e i '' Metric.ball 0 (r i)) = _
    rw [image_image]
    exact ((show EqOn ((e i).symm ∘ e i) id (Metric.ball 0 (r i)) from
      fun x _ => (e i).left_inv (hs i x)).image_eq).trans (image_id _)
  · intro i y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ e i '' Metric.ball 0 (r i) := hy
    calc
      (e (i + 1)).symm (e i x) = (e (i + 1)).symm (e (i + 1) x) :=
        congrArg (e (i + 1)).symm ((agrees i).2 hx).symm
      _ = x := (e (i + 1)).left_inv (hs (i + 1) x)
      _ = (e i).symm (e i x) := ((e i).left_inv (hs i x)).symm

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_352189.main := by
  intro h1 h2 n M _ _ _ _ _ U hU hcover hc
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  haveI : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact build_atlas h1 h2 U hU hcover hc

end OMA.R_mo_352189_R1
