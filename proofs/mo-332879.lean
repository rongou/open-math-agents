import OMAStatements.S_mo_332879

/-
Crux. For every compact Hausdorff topological space X and every continuous
map p : X → [0,1], assume that for every x : X there are open sets U ⊆ X
and V ⊆ [0,1] with x ∈ U, p x ∈ V, and a continuous map
T : U × V → X such that p (T (y,t)) = t for all y ∈ U and t ∈ V,
and T (y,p y) = y for all y ∈ U with p y ∈ V. Then for every s,t ∈ [0,1],
the fibers p ⁻¹' {s} and p ⁻¹' {t} are homotopy equivalent.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators

namespace OMA
namespace MO332879

private abbrev Phase := Set.Icc (0 : ℝ) 1

private noncomputable def blend (a : ℝ) (s t : Phase) : Phase :=
  Set.projIcc 0 1 zero_le_one ((1 - a) * (s : ℝ) + a * (t : ℝ))

private lemma continuous_blend {D : Type*} [TopologicalSpace D]
    {a : D → ℝ} {s t : D → Phase} (ha : Continuous a) (hs : Continuous s)
    (ht : Continuous t) : Continuous (fun d => blend (a d) (s d) (t d)) := by
  apply continuous_projIcc.comp
  fun_prop

private lemma blend_self (a : ℝ) (s : Phase) : blend a s s = s := by
  unfold blend
  rw [show (1 - a) * (s : ℝ) + a * (s : ℝ) = (s : ℝ) by ring]
  exact Set.projIcc_of_mem _ s.property

private lemma blend_zero (s t : Phase) : blend 0 s t = s := by
  simpa [blend] using Set.projIcc_of_mem zero_le_one s.property

private lemma blend_one (s t : Phase) : blend 1 s t = t := by
  simpa [blend] using Set.projIcc_of_mem zero_le_one t.property

private structure LocalMove {X : Type*} [TopologicalSpace X] (p : X → Phase) (x : X) where
  carrier : Set X
  times : Set Phase
  move : X × Phase → X
  open_carrier : IsOpen carrier
  open_times : IsOpen times
  mem_carrier : x ∈ carrier
  maps_carrier : MapsTo p carrier times
  cont : ContinuousOn move (carrier ×ˢ times)
  level : ∀ y ∈ carrier, ∀ t ∈ times, p (move (y, t)) = t
  same : ∀ y ∈ carrier, p y ∈ times → move (y, p y) = y

private lemma extendMove {X : Type*} [TopologicalSpace X] {p : X → Phase}
    {x : X} (L : LocalMove p x) {w : X → ℝ}
    (hw : tsupport w ⊆ L.carrier)
    {q r : X × Phase → Phase} (hr : Continuous r)
    (hqr : ∀ d, d.1 ∉ tsupport w → q d = r d)
    (hrself : ∀ y, r (y, p y) = p y)
    {W : Set (X × Phase)} (hW : IsOpen W)
    (hdiag : ∀ y, (y, p y) ∈ W)
    {F : X × Phase → X} (hF : ContinuousOn F W)
    (hFself : ∀ y, F (y, p y) = y)
    (hFlevel : ∀ d ∈ W, p (F d) = q d) :
    ∃ W' : Set (X × Phase), IsOpen W' ∧ (∀ y, (y, p y) ∈ W') ∧
      ∃ G : X × Phase → X, ContinuousOn G W' ∧
        (∀ y, G (y, p y) = y) ∧ ∀ d ∈ W', p (G d) = r d := by
  classical
  let E : Set (X × Phase) := W ∩ (fun d => (F d, r d)) ⁻¹' (L.carrier ×ˢ L.times)
  let O : Set (X × Phase) := W ∩ Prod.fst ⁻¹' (tsupport w)ᶜ
  have hE : IsOpen E := (hF.prodMk hr.continuousOn).isOpen_inter_preimage hW
    (L.open_carrier.prod L.open_times)
  have hO : IsOpen O := hW.inter ((isClosed_tsupport w).isOpen_compl.preimage continuous_fst)
  let G : X × Phase → X := fun d =>
    if d.1 ∈ tsupport w then L.move (F d, r d) else F d
  have hGE : EqOn G (fun d => L.move (F d, r d)) E := by
    intro d hd
    by_cases h : d.1 ∈ tsupport w
    · simp [G, h]
    · have he := hd.2
      have ht : p (F d) = r d := (hFlevel d hd.1).trans (hqr d h)
      simpa [G, h, ← ht] using (L.same (F d) he.1 (ht ▸ he.2)).symm
  have hGO : EqOn G F O := by
    intro d hd
    have h : d.1 ∉ tsupport w := hd.2
    simp [G, h]
  refine ⟨E ∪ O, hE.union hO, ?_, G, ?_, ?_, ?_⟩
  · intro y
    by_cases h : y ∈ tsupport w
    · apply Or.inl
      exact ⟨hdiag y, by simpa only [hFself, hrself, mem_preimage, mem_prod] using
        (And.intro (hw h) (L.maps_carrier (hw h)))⟩
    · exact Or.inr ⟨hdiag y, h⟩
  · rw [continuousOn_union_iff_of_isOpen hE hO]
    exact ⟨(L.cont.comp ((hF.prodMk hr.continuousOn).mono inter_subset_left)
      (fun _ hd => hd.2)).congr hGE, (hF.mono inter_subset_left).congr hGO⟩
  · intro y
    by_cases h : y ∈ tsupport w
    · have ht : p y ∈ L.times := L.maps_carrier (hw h)
      simp [G, h, hFself, hrself, L.same y (hw h) ht]
    · simp [G, h, hFself]
  · intro d hd
    rcases hd with he | ho
    · rw [hGE he]
      exact L.level (F d) he.2.1 (r d) he.2.2
    · rw [hGO ho, hFlevel d ho.1, hqr d ho.2]

private lemma transport {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {p : X → Phase} (hp : Continuous p) (h : ∀ x, Nonempty (LocalMove p x)) :
    ∃ W : Set (X × Phase), IsOpen W ∧ (∀ x, (x, p x) ∈ W) ∧
      ∃ F : X × Phase → X, ContinuousOn F W ∧
        (∀ y, F (y, p y) = y) ∧ ∀ d ∈ W, p (F d) = d.2 := by
  classical
  let L (x : X) := Classical.choice (h x)
  let U : X → Set X := fun x => (L x).carrier
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun x => (L x).open_carrier) (fun x _ => mem_iUnion.2 ⟨x, (L x).mem_carrier⟩)
  let level (J : Finset X) (d : X × Phase) : Phase :=
    blend (∑ i ∈ J, w i d.1) (p d.1) d.2
  have hlevel (J : Finset X) : Continuous (level J) := by
    apply continuous_blend _ (hp.comp continuous_fst) continuous_snd
    exact continuous_finset_sum _ (fun i _ => (w i).continuous.comp continuous_fst)
  have hself (J : Finset X) (y : X) : level J (y, p y) = p y := blend_self _ _
  have hstage (J : Finset X) :
      ∃ W : Set (X × Phase), IsOpen W ∧ (∀ x, (x, p x) ∈ W) ∧
        ∃ F : X × Phase → X, ContinuousOn F W ∧
          (∀ y, F (y, p y) = y) ∧ ∀ d ∈ W, p (F d) = level J d := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨univ, isOpen_univ, fun _ => mem_univ _, Prod.fst,
        continuous_fst.continuousOn, fun _ => rfl, fun d _ => ?_⟩
      simp [level, blend_zero]
    | insert i J hi ih =>
      obtain ⟨W, hW, hd, F, hF, hFs, hFl⟩ := ih
      refine extendMove (L i) (hw i) (hlevel _) (fun d hdi => ?_) (hself _)
        hW hd hF hFs hFl
      have hz : w i d.1 = 0 := notMem_support.mp (fun hs => hdi (subset_closure hs))
      simp [level, Finset.sum_insert hi, hz]
  let J := w.locallyFinite.finite_nonempty_of_compact.toFinset
  obtain ⟨W, hW, hdiag, F, hF, hFs, hFl⟩ := hstage J
  refine ⟨W, hW, hdiag, F, hF, hFs, fun d hd => (hFl d hd).trans ?_⟩
  have he : ∑ i ∈ J, w i d.1 = 1 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact w.sum_eq_one (mem_univ d.1)
    · intro i hi
      exact Set.Finite.mem_toFinset _ |>.2 ⟨d.1, hi⟩
  simpa only [level, he] using blend_one (p d.1) d.2

private abbrev Fiber {X : Type*} (p : X → Phase) (s : Phase) := {x : X // p x = s}

private noncomputable def fiberEquivOn {X : Type*} [TopologicalSpace X]
    {p : X → Phase} {W : Set (X × Phase)} {F : X × Phase → X}
    (hF : ContinuousOn F W) (hFs : ∀ x, F (x, p x) = x)
    (hFl : ∀ d ∈ W, p (F d) = d.2)
    {V : Set Phase}
    (hV : ∀ x t, p x ∈ V → t ∈ V → (x, t) ∈ W)
    (hc : ∀ (u : Phase) {s t}, s ∈ V → t ∈ V → blend (u : ℝ) s t ∈ V)
    {s t : Phase} (hs : s ∈ V) (ht : t ∈ V) :
    ContinuousMap.HomotopyEquiv (Fiber p s) (Fiber p t) := by
  let move {a b : Phase} (ha : a ∈ V) (hb : b ∈ V) :
      C(Fiber p a, Fiber p b) :=
    { toFun := fun x => ⟨F (x, b), hFl _ (hV _ _ (x.property.symm ▸ ha) hb)⟩
      continuous_toFun := (hF.comp_continuous
        (continuous_subtype_val.prodMk continuous_const)
        (fun x => hV _ _ (x.property.symm ▸ ha) hb)).subtype_mk _ }
  have hom {a b : Phase} (ha : a ∈ V) (hb : b ∈ V) :
      ((move hb ha).comp (move ha hb)).Homotopic (ContinuousMap.id (Fiber p a)) := by
    let k : Phase × Fiber p a → X × Phase := fun d => (d.2, blend (d.1 : ℝ) a b)
    have hk : Continuous k :=
      (continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_blend (continuous_subtype_val.comp continuous_fst)
          continuous_const continuous_const)
    have hkW : ∀ d, k d ∈ W := fun d => hV _ _ (d.2.property.symm ▸ ha) (hc d.1 ha hb)
    let g : Phase × Fiber p a → X × Phase := fun d => (F (k d), a)
    have hg : Continuous g := (hF.comp_continuous hk hkW).prodMk continuous_const
    have hgW (d) : g d ∈ W := hV _ _ ((hFl _ (hkW d)).symm ▸ hc d.1 ha hb) ha
    apply Nonempty.intro
    refine ContinuousMap.Homotopy.symm
      { toFun := fun d => ⟨F (g d), hFl _ (hgW d)⟩
        continuous_toFun := (hF.comp_continuous hg hgW).subtype_mk _
        map_zero_left := fun x => Subtype.ext ?_
        map_one_left := fun x => Subtype.ext ?_ }
    · change F (F (↑x, blend (0 : ℝ) a b), a) = ↑x
      have hx : F (↑x, a) = ↑x :=
        (congrArg (fun v => F ((x : X), v)) x.property.symm).trans (hFs x)
      rw [blend_zero, hx, hx]
    · change F (F (↑x, blend (1 : ℝ) a b), a) = F (F (↑x, b), a)
      rw [blend_one]
  exact ⟨move hs ht, move ht hs, hom hs ht, hom ht hs⟩

private lemma blend_mem_ball (c : Phase) (r : ℝ) (u : Phase) {s t : Phase}
    (hs : s ∈ Metric.ball c r) (ht : t ∈ Metric.ball c r) :
    blend (u : ℝ) s t ∈ Metric.ball c r := by
  have hu : 0 ≤ (u : ℝ) := u.property.1
  have hu' : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.property.2
  have he : 1 - (u : ℝ) + (u : ℝ) = 1 := sub_add_cancel _ _
  have hmem := (convex_Icc (0 : ℝ) 1) s.property t.property hu' hu he
  have hb := (convex_ball (c : ℝ) r)
    (show (s : ℝ) ∈ Metric.ball (c : ℝ) r from hs)
    (show (t : ℝ) ∈ Metric.ball (c : ℝ) r from ht) hu' hu he
  change (blend (u : ℝ) s t : ℝ) ∈ Metric.ball (c : ℝ) r
  have hmem' : (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) ∈ Icc 0 1 := hmem
  rw [blend, Set.projIcc_of_mem zero_le_one hmem']
  exact hb

private lemma equivalentFibers {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {p : X → Phase} (hp : Continuous p) (h : ∀ x, Nonempty (LocalMove p x))
    (s t : Phase) : Nonempty (ContinuousMap.HomotopyEquiv (Fiber p s) (Fiber p t)) := by
  obtain ⟨W, hW, hdiag, F, hF, hFs, hFl⟩ := transport hp h
  let Q : Set (Phase × Phase) := ((fun d : X × Phase => (p d.1, d.2)) '' Wᶜ)ᶜ
  have hQ : IsOpen Q :=
    ((hp.prodMap continuous_id).isClosedMap _ hW.isClosed_compl).isOpen_compl
  have hQdiag (a : Phase) : (a, a) ∈ Q := by
    rintro ⟨⟨x, b⟩, hxb, he⟩
    change (p x, b) = (a, a) at he
    have hEq : b = p x := (congrArg Prod.snd he).trans (congrArg Prod.fst he).symm
    exact hxb (hEq.symm ▸ hdiag x)
  have near (a : Phase) :
      ∃ V : Set Phase, IsOpen V ∧ a ∈ V ∧
        ∀ b ∈ V, Nonempty (ContinuousMap.HomotopyEquiv (Fiber p a) (Fiber p b)) := by
    obtain ⟨U₁, U₂, hU₁, ha₁, hU₂, ha₂, hbox⟩ :=
      mem_nhds_prod_iff'.mp (hQ.mem_nhds (hQdiag a))
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp (hU₁.inter hU₂) a ⟨ha₁, ha₂⟩
    have hB : a ∈ Metric.ball a ε := Metric.mem_ball_self hε
    refine ⟨Metric.ball a ε, Metric.isOpen_ball, hB, fun b hb => ⟨?_⟩⟩
    refine fiberEquivOn hF hFs hFl (V := Metric.ball a ε) ?_ (blend_mem_ball a ε) hB hb
    intro x v hx hv
    have hmem : (p x, v) ∈ Q := hbox ⟨(hεsub hx).1, (hεsub hv).2⟩
    by_contra hn
    exact hmem ⟨(x, v), hn, rfl⟩
  let S : Set Phase := {a | Nonempty (ContinuousMap.HomotopyEquiv (Fiber p s) (Fiber p a))}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha => by
    obtain ⟨V, hV, haV, h⟩ := near a
    exact mem_of_superset (hV.mem_nhds haV) fun b hb =>
      ha.map2 ContinuousMap.HomotopyEquiv.trans (h b hb)
  have hcompl : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun a ha => by
    obtain ⟨V, hV, haV, h⟩ := near a
    apply mem_of_superset (hV.mem_nhds haV)
    intro b hb hbs
    exact ha (hbs.map2 ContinuousMap.HomotopyEquiv.trans
      ((h b hb).map ContinuousMap.HomotopyEquiv.symm))
  have huniv : S = univ := IsClopen.eq_univ ⟨by simpa only [compl_compl] using hcompl.isClosed_compl, hopen⟩
    ⟨s, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
  show t ∈ S
  rw [huniv]
  exact mem_univ t

private abbrev Slab (E : Type*) : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ univ

private lemma inverseOnSlab {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : ℝ × E} (hz : z ∈ Slab E)
    {F : ℝ × E → ℝ × G} (hF : ContDiffWithinAt ℝ 1 F (Slab E) z)
    (hFfst : ∀ u ∈ Slab E, (F u).1 = u.1)
    (e : (ℝ × E) ≃L[ℝ] (ℝ × G))
    (he : HasFDerivWithinAt F (e : (ℝ × E) →L[ℝ] (ℝ × G)) (Slab E) z)
    (hefst : ∀ u, (e u).1 = u.1)
    {U : Set (ℝ × E)} (hU : U ∈ 𝓝 z) :
    ∃ K : OpenPartialHomeomorph (ℝ × E) (ℝ × G),
      z ∈ K.source ∧ K.source ⊆ U ∧
      EqOn K F (K.source ∩ Slab E) ∧ ∀ u, (K u).1 = u.1 := by
  let D : ℝ × E → ℝ × G := F - e
  have hD : ContDiffWithinAt ℝ 1 D (Slab E) z :=
    hF.sub e.contDiff.contDiffWithinAt
  have hDzero : fderivWithin ℝ D (Slab E) z = 0 := by
    have h := he.sub e.hasFDerivAt.hasFDerivWithinAt
    rw [sub_self] at h
    exact h.fderivWithin ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) z hz)
  have hcont := hD.continuousWithinAt_fderivWithin
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) one_ne_zero hz
  have hder : ∀ᶠ y in 𝓝[Slab E] z,
      HasFDerivWithinAt D (fderivWithin ℝ D (Slab E) y) (Slab E) y := by
    have h := hD.eventually (by simp)
    rw [insert_eq_of_mem hz] at h
    exact h.mono fun _ hy => (hy.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  let N := ‖(e.symm : (ℝ × G) →L[ℝ] (ℝ × E))‖₊
  have hN : N ≠ 0 := by
    intro hn
    have hzero : (e.symm : (ℝ × G) →L[ℝ] (ℝ × E)) = 0 := nnnorm_eq_zero.mp hn
    have hzero' : e.symm (e (1, 0)) = 0 := DFunLike.congr_fun hzero _
    have h10 : (1 : ℝ) = 0 := congrArg Prod.fst ((e.symm_apply_apply (1, 0)).symm.trans hzero')
    exact one_ne_zero h10
  obtain ⟨c, hc0, hcN⟩ := exists_between (show (0 : NNReal) < N⁻¹ from inv_pos.mpr (pos_iff_ne_zero.mpr hN))
  have hconv : Convex ℝ (Slab E) := (convex_Icc _ _).prod convex_univ
  obtain ⟨V, hV, hLip⟩ := hconv.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
    hder hcont c (by simpa only [hDzero, nnnorm_zero] using hc0)
  obtain ⟨r₀, hr₀, hVr₀⟩ := Metric.mem_nhdsWithin_iff.mp hV
  obtain ⟨r₁, hr₁, hUr₁⟩ := Metric.mem_nhds_iff.mp hU
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let P : ℝ × E → ℝ × E := fun u => ((projIcc 0 1 zero_le_one u.1).val, u.2)
  have hP : LipschitzWith 1 P := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    exact max_le_max (by simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc zero_le_one).dist_le_mul u.1 v.1) le_rfl
  have hPfix {u : ℝ × E} (hu : u ∈ Slab E) : P u = u := by
    change ((projIcc 0 1 zero_le_one u.1 : Phase).val, u.2) = u
    rw [projIcc_of_mem zero_le_one hu.1]
  have hPball : MapsTo P (Metric.ball z r) V := fun u hu => by
    apply hVr₀
    refine ⟨?_, ⟨(projIcc 0 1 zero_le_one u.1).property, mem_univ _⟩⟩
    have hh := hP.mapsTo_ball one_ne_zero z r hu
    exact Metric.ball_subset_ball (min_le_left r₀ r₁)
      (by simpa only [hPfix hz, NNReal.coe_one, one_mul] using hh)
  let Kfun : ℝ × E → ℝ × G := fun u => e u + D (P u)
  have heq : EqOn (Kfun - ⇑e) (D ∘ P) univ := by
    intro u _
    simp [Kfun, add_sub_cancel_left]
  have hap : ApproximatesLinearOn Kfun (e : (ℝ × E) →L[ℝ] (ℝ × G))
      (Metric.ball z r) c := by
    apply LipschitzOnWith.approximatesLinearOn
    intro u hu v hv
    change edist ((Kfun - ⇑e) u) ((Kfun - ⇑e) v) ≤ _
    rw [heq (mem_univ u), heq (mem_univ v)]
    simpa only [mul_one] using (hLip.comp hP.lipschitzOnWith hPball) hu hv
  let K := hap.toOpenPartialHomeomorph Kfun (Metric.ball z r) (Or.inr hcN) Metric.isOpen_ball
  refine ⟨K, Metric.mem_ball_self hr, ?_, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_right r₀ r₁)).trans hUr₁
  · intro u hu
    change e u + D (P u) = F u
    simp [D, hPfix hu.2, add_sub_cancel]
  · intro u
    change (e u).1 + (D (P u)).1 = u.1
    have hmem : P u ∈ Slab E := ⟨(projIcc 0 1 zero_le_one u.1).property, mem_univ _⟩
    change (e u).1 + ((F (P u)).1 - (e (P u)).1) = u.1
    rw [hFfst _ hmem, hefst, hefst, sub_self, add_zero]

private lemma splitVertical {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : ℝ × E →L[ℝ] H) (hD : Surjective (fun v => D (0, v))) :
    ∃ (K : Submodule ℝ E) (P : E →L[ℝ] K)
      (L : (ℝ × E) ≃L[ℝ] (ℝ × (H × K))),
      ∀ u, L u = (u.1, (D u, P u.2)) := by
  let D₀ : E →L[ℝ] H := D.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let K := D₀.ker
  obtain ⟨J, hJ⟩ := K.exists_isCompl
  let P : E →L[ℝ] K := (K.projectionOnto J hJ).toContinuousLinearMap
  have pzero {v : E} : P v = 0 ↔ v ∈ J := K.projectionOnto_apply_eq_zero_iff hJ
  have pon (k : K) : P k = k := K.projectionOnto_apply_left hJ k
  have hsurj : Surjective (D₀.prod P) := by
    rintro ⟨h, k⟩
    obtain ⟨v, hv⟩ := hD h
    have hv' : D₀ v = h := hv
    let w : K := k - P v
    have hDw : D₀ w = 0 := w.property
    refine ⟨v + w, Prod.ext ?_ ?_⟩
    · change D₀ (v + w) = h
      rw [map_add, hv', hDw, add_zero]
    · change P (v + w) = k
      rw [map_add, pon, add_comm, sub_add_cancel]
  let L := (ContinuousLinearMap.fst ℝ ℝ E).prod
    (D.prod (P.comp (ContinuousLinearMap.snd ℝ ℝ E)))
  have hLker : L.ker = ⊥ := by
    apply bot_unique
    rintro ⟨t, v⟩ hv
    change L (t, v) = 0 at hv
    have ht : t = 0 := congrArg Prod.fst hv
    subst t
    have h₁ : v ∈ K := congrArg (fun d : ℝ × (H × K) => d.2.1) hv
    have h₂ : v ∈ J := pzero.mp (congrArg (fun d : ℝ × (H × K) => d.2.2) hv)
    have hk : v ∈ K ⊓ J := ⟨h₁, h₂⟩
    rw [hJ.inf_eq_bot] at hk
    simpa [(Submodule.mem_bot ℝ).mp hk]
  have hLsurj : Surjective L := by
    rintro ⟨t, h, k⟩
    obtain ⟨v, hv⟩ := hsurj (h - D (t, 0), k)
    have hv₁ : D (0, v) = h - D (t, 0) := congrArg Prod.fst hv
    have hv₂ : P v = k := congrArg Prod.snd hv
    refine ⟨(t, v), Prod.ext rfl (Prod.ext ?_ hv₂)⟩
    change D (t, v) = h
    rw [show (t, v) = (t, 0) + (0, v) by simp, map_add, hv₁, add_comm, sub_add_cancel]
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨LinearMap.ker_eq_bot.mp hLker, hLsurj⟩).toContinuousLinearEquiv
  exact ⟨K, P, e, fun _ => rfl⟩

private lemma surjectiveDifference {E F H : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ H]
    (L : E →L[ℝ] H) (R : F →L[ℝ] H) (h : L.range ⊔ R.range = ⊤) :
    Surjective (fun v : E × F => L v.1 - R v.2) := by
  intro h₀
  have hh : h₀ ∈ L.range ⊔ R.range := h.symm ▸ Submodule.mem_top
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, he⟩ := (Submodule.mem_sup).mp hh
  exact ⟨(v, -w), by simpa using he⟩

open OMA.S_mo_332879

private abbrev Incidence {A B M : Type*} (i : A → M) (j : Phase × B → M) :=
  {d : Phase × (A × B) // i d.2.1 = j (d.1, d.2.2)}

private lemma closedIncidence {A B M : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M] [T2Space M]
    {i : A → M} {j : Phase × B → M} (hi : Continuous i) (hj : Continuous j) :
    IsClosed {d : Phase × (A × B) | i d.2.1 = j (d.1, d.2.2)} := by
  apply isClosed_eq
  · exact hi.comp (continuous_fst.comp continuous_snd)
  · exact hj.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

private noncomputable def incidenceFiberHomeomorph {A B M : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M] [T2Space M]
    {i : A → M} {j : Phase × B → M} [CompactSpace (Incidence i j)]
    {f : M → ℝ} (hi : IsEmbedding i) (hA : range i = f ⁻¹' {0})
    {s : Phase} (hj : Injective (fun y => j (s, y))) :
    Fiber (fun d : Incidence i j => d.val.1) s ≃ₜ Intersection f (fun y => j (s, y)) := by
  let p (d : Incidence i j) := d.val.1
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  letI : CompactSpace (Fiber p s) :=
    isCompact_iff_compactSpace.mp (isClosed_eq hp continuous_const).isCompact
  have heq (d : Fiber p s) : i d.val.val.2.1 = j (s, d.val.val.2.2) := by
    have h := d.val.property
    change i d.val.val.2.1 = j (p d.val, d.val.val.2.2) at h
    rw [d.property] at h
    exact h
  let G : Fiber p s → Intersection f (fun y => j (s, y)) :=
    fun d => ⟨i d.val.val.2.1, ⟨hA ▸ mem_range_self _, ⟨d.val.val.2.2, (heq d).symm⟩⟩⟩
  have hG : Continuous G :=
    (hi.continuous.comp (continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
  have hinj : Injective G := by
    intro d e hd
    have h₁ : d.val.val.2.1 = e.val.val.2.1 := hi.injective (congrArg Subtype.val hd)
    have h₂ : d.val.val.2.2 = e.val.val.2.2 := hj ((heq d).symm.trans ((congrArg i h₁).trans (heq e)))
    exact Subtype.ext (Subtype.ext (Prod.ext (d.property.trans e.property.symm) (Prod.ext h₁ h₂)))
  have hsurj : Surjective G := by
    intro v
    obtain ⟨x, hx⟩ : v.val ∈ range i := hA.symm ▸ v.property.1
    obtain ⟨y, hy⟩ := v.property.2
    exact ⟨⟨⟨(s, (x, y)), hx.trans hy.symm⟩, rfl⟩, Subtype.ext hx⟩
  exact (Equiv.ofBijective G ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hG hG.isClosedMap

private lemma moveOfChart {P E H K : Type*}
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace H] [TopologicalSpace K]
    [Zero H] {R : Phase → P → Prop}
    (e : OpenPartialHomeomorph P E) (k : OpenPartialHomeomorph (ℝ × E) (ℝ × (H × K)))
    (d : {d : Phase × P // R d.1 d.2})
    (hd : d.val.2 ∈ e.source) (hk : ((d.val.1 : ℝ), e d.val.2) ∈ k.source)
    (hsrc : ∀ u ∈ k.source, u.2 ∈ e.target)
    (hfst : ∀ u, (k u).1 = u.1)
    (hR : ∀ u ∈ k.source, ∀ h : u.1 ∈ Icc (0 : ℝ) 1,
      R ⟨u.1, h⟩ (e.symm u.2) ↔ (k u).2.1 = 0) :
    Nonempty (LocalMove (fun x : {x : Phase × P // R x.1 x.2} => x.val.1) d) := by
  classical
  let X := {x : Phase × P // R x.1 x.2}
  let c : X → ℝ × E := fun x => ((x.val.1 : ℝ), e x.val.2)
  let U₀ : Set X := (fun x : X => x.val.2) ⁻¹' e.source
  have hU₀ : IsOpen U₀ := e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
  have hc : ContinuousOn c U₀ := by
    apply ContinuousOn.prodMk
    · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
    · exact e.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
        (mapsTo_preimage _ _)
  let U₁ := U₀ ∩ c ⁻¹' k.source
  have hU₁ : IsOpen U₁ := hc.isOpen_inter_preimage hU₀ k.open_source
  have hkc : ContinuousOn (k ∘ c) U₁ :=
    k.continuousOn.comp (hc.mono inter_subset_left) (fun _ h => h.2)
  have hd₁ : d ∈ U₁ := ⟨hd, hk⟩
  obtain ⟨V, N, hV, hzV, hN, hzN, hVN⟩ := mem_nhds_prod_iff'.mp
    (show k.target ∈ 𝓝 ((k (c d)).1, (k (c d)).2) from
      k.open_target.mem_nhds (k.map_source hk))
  let U := U₁ ∩ (k ∘ c) ⁻¹' (V ×ˢ N)
  let T : Set Phase := Subtype.val ⁻¹' V
  have hU : IsOpen U := hkc.isOpen_inter_preimage hU₁ (hV.prod hN)
  have hT : IsOpen T := hV.preimage continuous_subtype_val
  have hdU : d ∈ U := ⟨hd₁, hzV, hzN⟩
  have hUT : MapsTo (fun x : X => x.val.1) U T := by
    intro x hx
    have hv : (k (c x)).1 ∈ V := hx.2.1
    rwa [hfst] at hv
  have hzero (x : X) (hx : x ∈ U) : (k (c x)).2.1 = 0 := by
    apply (hR (c x) hx.1.2 x.val.1.property).mp
    change R x.val.1 (e.symm (e x.val.2))
    rw [e.left_inv hx.1.1]
    exact x.property
  let w : X × Phase → ℝ × (H × K) := fun q => ((q.2 : ℝ), (k (c q.1)).2)
  let W := U ×ˢ T
  have hw : MapsTo w W k.target :=
    fun q hq => hVN ⟨hq.2, hq.1.2.2⟩
  have hcw : ContinuousOn w W := by
    apply ContinuousOn.prodMk
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn
    · exact continuous_snd.comp_continuousOn
        (hkc.comp continuous_fst.continuousOn (fun _ h => h.1.1))
  let v := k.symm ∘ w
  have hv : MapsTo v W k.source := k.symm.mapsTo.comp hw
  have hvc : ContinuousOn v W := k.symm.continuousOn.comp hcw hw
  have hvt (q : X × Phase) (hq : q ∈ W) : (v q).1 = (q.2 : ℝ) :=
    (hfst (v q)).symm.trans (congrArg Prod.fst (k.right_inv (hw hq)))
  have hmove (q : X × Phase) (hq : q ∈ W) : R q.2 (e.symm (v q).2) := by
    have hqv : (v q).1 ∈ Icc (0 : ℝ) 1 := (hvt q hq).symm ▸ q.2.property
    have hzero' : (k (v q)).2.1 = 0 :=
      (congrArg (fun z : ℝ × (H × K) => z.2.1) (k.right_inv (hw hq))).trans (hzero q.1 hq.1)
    have hq' : (⟨(v q).1, hqv⟩ : Phase) = q.2 := Subtype.ext (hvt q hq)
    rw [← hq']
    exact (hR (v q) (hv hq) hqv).mpr hzero'
  let move (q : X × Phase) : X :=
    if hq : q ∈ W then ⟨(q.2, e.symm (v q).2), hmove q hq⟩ else q.1
  refine ⟨⟨U, T, move, hU, hT, hdU, hUT, ?_, ?_, ?_⟩⟩
  · have hb : ContinuousOn (fun q : X × Phase => (q.2, e.symm (v q).2)) W :=
      continuous_snd.continuousOn.prodMk
        (e.symm.continuousOn.comp (continuous_snd.comp_continuousOn hvc)
          (fun _ hq => hsrc _ (hv hq)))
    have heq : EqOn (Subtype.val ∘ move) (fun q : X × Phase => (q.2, e.symm (v q).2)) W := by
      intro q hq
      simp [move, hq]
    exact IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr (hb.congr heq)
  · intro x hx t ht
    have hq : (x, t) ∈ W := ⟨hx, ht⟩
    simp [move, hq]
  · intro x hx ht
    have hq : (x, x.val.1) ∈ W := ⟨hx, ht⟩
    have hw' : w (x, x.val.1) = k (c x) := by
      apply Prod.ext
      · exact (hfst (c x)).symm
      · rfl
    have hv' : v (x, x.val.1) = c x := by
      change k.symm (w (x, x.val.1)) = c x
      rw [hw', k.left_inv hx.1.2]
    apply Subtype.ext
    simp [move, hq, hv', c, e.left_inv hx.1.1]

private lemma incidenceLocalMoves {m a b : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M]
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin a)) A]
    [IsManifold (𝓡 a) ∞ A]
    {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin b)) B]
    [IsManifold (𝓡 b) ∞ B]
    {i : A → M} {j : Phase × B → M}
    (hi : ContMDiff (𝓡 a) (𝓡 m) ∞ i)
    (hj : ContMDiff ((𝓡∂ 1).prod (𝓡 b)) (𝓡 m) ∞ j)
    (hB : ∀ s, ContMDiff (𝓡 b) (𝓡 m) ∞ (fun y ↦ j (s, y)))
    (htrans : ∀ s, Transverse (a := a) (b := b) (m := m) i (fun y ↦ j (s, y)))
    (d : Incidence i j) :
    Nonempty (LocalMove (fun x : Incidence i j => x.val.1) d) := by
  let EA := EuclideanSpace ℝ (Fin a)
  let EB := EuclideanSpace ℝ (Fin b)
  let EM := EuclideanSpace ℝ (Fin m)
  let E := EA × EB
  let s := d.val.1
  let x := d.val.2.1
  let y := d.val.2.2
  have hxy : i x = j (s, y) := d.property
  let eA := chartAt EA x
  let eB := chartAt EB y
  let eM := chartAt EM (i x)
  have hx : x ∈ eA.source := mem_chart_source EA x
  have hy : y ∈ eB.source := mem_chart_source EB y
  have hm : i x ∈ eM.source := mem_chart_source EM (i x)
  let z : ℝ × E := ((s : ℝ), (eA x, eB y))
  have hz : z ∈ Slab E := ⟨s.property, mem_univ _⟩
  let p : ℝ → Phase := Set.projIcc 0 1 zero_le_one
  have hp : p (s : ℝ) = s := Set.projIcc_of_mem _ s.property
  let uA : EA → EM := fun v => eM (i (eA.symm v))
  let uB : ℝ × EB → EM := fun w => eM (j (p w.1, eB.symm w.2))
  let g : ℝ × E → EM := fun u => uA u.2.1 - uB (u.1, u.2.2)
  have hcA : ContMDiffAt (𝓡 a) (𝓡 a) 1 eA.symm (eA x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (eA.map_source hx)
  have hcB : ContMDiffAt (𝓡 b) (𝓡 b) 1 eB.symm (eB y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (eB.map_source hy)
  have hcM : ContMDiffAt (𝓡 m) (𝓡 m) 1 eM (i x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (i x)) hm
  have hczA : ContDiffAt ℝ 1 uA (eA x) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have hia := (hi.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) x
    have hia' := hia.comp_of_eq hcA (eA.left_inv hx)
    exact hcM.comp_of_eq hia' (congrArg i (eA.left_inv hx))
  have hproj₁ : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) 1 Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt
  have hprojB : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓡 b) 1 (fun u => u.2.2) z :=
    contMDiffAt_iff_contDiffAt.mpr
      ((ContinuousLinearMap.snd ℝ EA EB).comp (ContinuousLinearMap.snd ℝ ℝ E)).contDiff.contDiffAt
  have hcp : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) 1 p (Icc (0 : ℝ) 1) z.1 :=
    contMDiffOn_projIcc _ s.property
  have hcp' := hcp.comp z hproj₁.contMDiffWithinAt (mapsTo_fst_prod : MapsTo Prod.fst (Slab E) (Icc (0 : ℝ) 1))
  have hcb' := hcB.comp z hprojB
  have hj1 := (hj.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) (s, y)
  have hpar : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) ((𝓡∂ 1).prod (𝓡 b)) 1
      (fun u : ℝ × E => (p u.1, eB.symm u.2.2)) (Slab E) z :=
    hcp'.prodMk hcb'.contMDiffWithinAt
  have hpar_eq : (p z.1, eB.symm z.2.2) = (s, y) := Prod.ext hp (eB.left_inv hy)
  have hjc := hj1.comp_contMDiffWithinAt_of_eq hpar hpar_eq
  have hBC : ContDiffWithinAt ℝ 1 (fun u : ℝ × E => uB (u.1, u.2.2)) (Slab E) z := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact hcM.comp_contMDiffWithinAt_of_eq hjc ((congrArg j hpar_eq).trans hxy.symm)
  have hprojA : ContDiffAt ℝ 1 (fun u : ℝ × E => u.2.1) z :=
    ((ContinuousLinearMap.fst ℝ EA EB).comp (ContinuousLinearMap.snd ℝ ℝ E)).contDiff.contDiffAt
  have hAc : ContDiffAt ℝ 1 (fun u : ℝ × E => uA u.2.1) z :=
    hczA.comp (g := uA) z hprojA
  have hCD : ContDiffWithinAt ℝ 1 g (Slab E) z := hAc.contDiffWithinAt.sub hBC
  let D := fderivWithin ℝ g (Slab E) z
  have hD : HasFDerivWithinAt g D (Slab E) z :=
    (hCD.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  let D₁ : EA →L[ℝ] EM := mfderiv (𝓡 a) (𝓡 m) i x
  let D₂ : EB →L[ℝ] EM := mfderiv (𝓡 b) (𝓡 m) (fun y => j (s, y)) y
  have hD₁ : HasFDerivAt uA D₁ (eA x) := by
    have h := ((hi x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    change HasFDerivWithinAt uA D₁ (range (𝓡 a)) (eA x) at h
    rwa [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
  have hD₂ : HasFDerivAt (fun v => eM (j (s, eB.symm v))) D₂ (eB y) := by
    have h := ((hB s y).mdifferentiableAt (by simp)).hasMFDerivAt.2
    let u₂ : EB → EM := fun v => (chartAt EM (j (s, y))) (j (s, eB.symm v))
    change HasFDerivWithinAt u₂ D₂ (range (𝓡 b)) (eB y) at h
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
    have heq : u₂ = fun v => eM (j (s, eB.symm v)) := by
      change (fun v => (chartAt EM (j (s, y))) (j (s, eB.symm v))) = _
      rw [← hxy]
    rwa [heq] at h
  let v₀ := z.2
  let ι : E → ℝ × E := fun v => ((s : ℝ), v)
  have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ E) v₀ :=
    (hasFDerivAt_const (x := v₀) (c := (s : ℝ))).prodMk (hasFDerivAt_id v₀)
  have hDvertical := hD.comp_hasFDerivAt v₀ hι
    (Filter.Eventually.of_forall fun v => (show ι v ∈ Slab E from ⟨s.property, mem_univ _⟩))
  have hfiber : HasFDerivAt (g ∘ ι) ((D₁.comp (ContinuousLinearMap.fst ℝ EA EB)) -
      (D₂.comp (ContinuousLinearMap.snd ℝ EA EB))) v₀ := by
    change HasFDerivAt (fun v : E => uA v.1 - eM (j (p (s : ℝ), eB.symm v.2))) _ v₀
    rw [hp]
    exact (hD₁.comp v₀ (ContinuousLinearMap.fst ℝ EA EB).hasFDerivAt).sub
      (hD₂.comp v₀ (ContinuousLinearMap.snd ℝ EA EB).hasFDerivAt)
  have hvertical (v : E) : D (0, v) = D₁ v.1 - D₂ v.2 :=
    DFunLike.congr_fun (hDvertical.unique hfiber) v
  have hspan : D₁.range ⊔ D₂.range = ⊤ := htrans s x y hxy
  have hsurj : Surjective (fun v : E => D (0, v)) := by
    intro w
    obtain ⟨v, hv⟩ := surjectiveDifference D₁ D₂ hspan w
    exact ⟨v, (hvertical v).trans hv⟩
  obtain ⟨K, P, L, hL⟩ := splitVertical D hsurj
  let F : ℝ × E → ℝ × (EM × K) := fun u => (u.1, (g u, P u.2))
  let P' := P.comp (ContinuousLinearMap.snd ℝ ℝ E)
  let T := ContinuousLinearMap.fst ℝ ℝ E
  have hF : ContDiffWithinAt ℝ 1 F (Slab E) z :=
    T.contDiff.contDiffWithinAt.prodMk (hCD.prodMk P'.contDiff.contDiffWithinAt)
  have hFder : HasFDerivWithinAt F (L : (ℝ × E) →L[ℝ] (ℝ × (EM × K))) (Slab E) z := by
    have heq : (L : (ℝ × E) →L[ℝ] (ℝ × (EM × K))) = T.prod (D.prod P') :=
      ContinuousLinearMap.ext hL
    rw [heq]
    exact T.hasFDerivAt.hasFDerivWithinAt.prodMk (hD.prodMk P'.hasFDerivAt.hasFDerivWithinAt)
  let e := eA.prod eB
  have he : (x, y) ∈ e.source := ⟨hx, hy⟩
  have het : z.2 ∈ e.target := e.map_source he
  have heC : ContinuousAt (fun u : ℝ × E => e.symm u.2) z :=
    (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds het)).comp continuous_snd.continuousAt
  have hpC : ContinuousAt (fun u : ℝ × E => p u.1) z :=
    continuous_projIcc.continuousAt.comp continuous_fst.continuousAt
  have hAinv : e.symm z.2 = (x, y) := e.left_inv he
  let U : Set (ℝ × E) := {u | u.2 ∈ e.target ∧
    i (e.symm u.2).1 ∈ eM.source ∧ j (p u.1, (e.symm u.2).2) ∈ eM.source}
  have hU : U ∈ 𝓝 z := by
    have hca : ContinuousAt (fun u : ℝ × E => i (e.symm u.2).1) z :=
      hi.continuous.continuousAt.comp (continuous_fst.continuousAt.comp heC)
    have hcb : ContinuousAt (fun u : ℝ × E => j (p u.1, (e.symm u.2).2)) z :=
      hj.continuous.continuousAt.comp (hpC.prodMk (continuous_snd.continuousAt.comp heC))
    have h₁ := continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds het)
    have h₂ := hca.preimage_mem_nhds (eM.open_source.mem_nhds
      (show i (e.symm z.2).1 ∈ eM.source by rw [hAinv]; exact hm))
    have h₃ := hcb.preimage_mem_nhds (eM.open_source.mem_nhds
      (show j (p z.1, (e.symm z.2).2) ∈ eM.source by rw [hAinv, show p z.1 = s from hp, ← hxy]; exact hm))
    filter_upwards [h₁, h₂, h₃] with u hu₁ hu₂ hu₃
    exact ⟨hu₁, hu₂, hu₃⟩
  obtain ⟨k, hk, hku, hkF, hkfst⟩ :=
    inverseOnSlab hz hF (fun _ _ => rfl) L hFder (fun u => congrArg Prod.fst (hL u)) hU
  apply moveOfChart (R := fun t ab => i ab.1 = j (t, ab.2)) e k d he hk
    (fun u hu => (hku hu).1) hkfst
  intro u hu hs
  have hp' : p u.1 = (⟨u.1, hs⟩ : Phase) := Set.projIcc_of_mem _ hs
  rw [hkF (show u ∈ k.source ∩ Slab E from ⟨hu, hs, mem_univ _⟩)]
  change i (e.symm u.2).1 = j (⟨u.1, hs⟩, (e.symm u.2).2) ↔
    eM (i (e.symm u.2).1) - eM (j (p u.1, (e.symm u.2).2)) = 0
  rw [← hp', sub_eq_zero]
  exact (eM.injOn.eq_iff (hku hu).2.1 (hku hu).2.2).symm

end MO332879
end OMA

open OMA.MO332879 OMA.S_mo_332879

theorem OMA.solution : type_of% @OMA.S_mo_332879.main := by
  intro m a b M _ _ A _ _ B _ _ _ _ _ _ _ _ _ _ _ _ _ f hf i hi hA j hj hB htrans s t
  have hRange : IsClosed (range i) := hA.symm ▸ (isClosed_singleton.preimage hf.continuous)
  letI : CompactSpace (range i) := isCompact_iff_compactSpace.mp hRange.isCompact
  letI : CompactSpace A := hi.1.toHomeomorph.symm.compactSpace
  let X := Incidence i j
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (closedIncidence hi.1.continuous hj.continuous).isCompact
  obtain ⟨H⟩ := equivalentFibers (X := X) (continuous_fst.comp continuous_subtype_val)
    (incidenceLocalMoves hi.2.1 hj (fun u => (hB u).2.1) htrans) s t
  let eₛ := incidenceFiberHomeomorph hi.1 hA (s := s) (hB s).1.injective
  let eₜ := incidenceFiberHomeomorph hi.1 hA (s := t) (hB t).1.injective
  exact ⟨(eₛ.symm.toHomotopyEquiv.trans H).trans eₜ.toHomotopyEquiv⟩
