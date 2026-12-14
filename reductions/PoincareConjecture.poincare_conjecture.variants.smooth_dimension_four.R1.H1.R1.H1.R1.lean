import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1

/-!
# A compact h-cobordism from a regular cone end

Freedman and Quinn, *Topology of 4-Manifolds*, §7.1, obtain the cobordism by
cutting a small coordinate ball out of the cone on a homotopy four-sphere.
The two inputs below isolate the cone point theorem and the extraction of
nested product neighborhoods from a chart there. The rest of the construction
uses only elementary topology. It also works in arbitrary dimension.

The outer and inner inclusions are the actual end inclusions, and the boundary
is computed for a single Euclidean half-space atlas. No smoothing assumption
or homeomorphism of the two links is used.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1

open Set Metric Topology ContinuousMap WithLp
open scoped unitInterval ContinuousMap Manifold

/-- The cone-point input in Freedman–Quinn §7.1. The cone is the one-point compactification
of a half-infinite product, with the added point as its vertex. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    CompactSpace M ∧ ∃ c : EuclideanSpace ℝ (Fin 5) → OnePoint (M × NNReal),
      IsOpenEmbedding c ∧ c 0 = OnePoint.infty

/-- Extract interleaved product tails from a Euclidean chart at the compactified end.
The target link is any compact Hausdorff space. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M],
    (∃ c : EuclideanSpace ℝ (Fin 5) → OnePoint (M × NNReal),
      IsOpenEmbedding c ∧ c 0 = OnePoint.infty) →
    let S := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
    ∃ f : S × ℝ → M × ℝ, IsOpenEmbedding f ∧ (∀ q, (f q).2 < 0) ∧
      IsClosed (f '' {q : S × ℝ | q.2 ≤ 0}) ∧
      ∃ a b : ℝ, a ≤ b ∧ {p : M × ℝ | p.2 < a} ⊆ f '' {q : S × ℝ | q.2 < 0} ∧
        f '' {q : S × ℝ | q.2 < 0} ⊆ {p : M × ℝ | p.2 < b} ∧
        {p : M × ℝ | p.2 < b} ⊆ range f

/-- Interleaving two pairs of product tails makes both slices homotopy equivalences into the ambient cylinder. -/
lemma collar_end_maps {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (a b : ℝ) (hab : a ≤ b)
    (h₁ : {p : X × ℝ | p.2 < a} ⊆ f '' {q : Y × ℝ | q.2 < 0})
    (h₂ : f '' {q : Y × ℝ | q.2 < 0} ⊆ {p : X × ℝ | p.2 < b})
    (h₃ : {p : X × ℝ | p.2 < b} ⊆ range f) :
    (∃ u : X ≃ₕ (X × ℝ), ∀ x, u x = (x,0)) ∧
    (∃ v : Y ≃ₕ (X × ℝ), ∀ y, v y = f (y,0)) := by
  let IsEquivalence {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Prop := ∃ e : A ≃ₕ B, e.toFun = f
  have of_homotopic {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) (f : C(A, B)) (h : e.toFun.Homotopic f) :
      IsEquivalence f := by
    refine ⟨⟨f, e.invFun, ?_, ?_⟩, rfl⟩
    · exact ((Homotopic.refl _).comp h.symm).trans e.left_inv
    · exact (h.symm.comp (Homotopic.refl _)).trans e.right_inv
  have of_left_right {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (l r : C(B,A))
      (hl : (l.comp f).Homotopic (ContinuousMap.id A))
      (hr : (f.comp r).Homotopic (ContinuousMap.id B)) : IsEquivalence f := by
    have hlr : l.Homotopic r :=
      ((Homotopic.refl l).comp hr.symm).trans (hl.comp (Homotopic.refl r))
    exact ⟨⟨f, l, hl, ((Homotopic.refl f).comp hlr).trans hr⟩, rfl⟩
  have cancel_right {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] (f : C(A,B)) (g : C(B,C)) (hf : IsEquivalence f)
      (hgf : IsEquivalence (g.comp f)) : IsEquivalence g := by
    obtain ⟨u, rfl⟩ := hf
    obtain ⟨v, hv⟩ := hgf
    apply of_homotopic (u.symm.trans v)
    change (v.toFun.comp u.invFun).Homotopic g
    rw [hv]
    exact (Homotopic.refl g).comp u.right_inv
  have cancel_left {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] (f : C(A,B)) (g : C(B,C)) (hg : IsEquivalence g)
      (hgf : IsEquivalence (g.comp f)) : IsEquivalence f := by
    obtain ⟨u, rfl⟩ := hg
    obtain ⟨v, hv⟩ := hgf
    apply of_homotopic (v.trans u.symm)
    change (u.invFun.comp v.toFun).Homotopic f
    rw [hv]
    exact u.left_inv.comp (Homotopic.refl f)
  have two_out_of_six {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] (f : C(A,B)) (g : C(B,C)) (h : C(C,D))
      (hgf : IsEquivalence (g.comp f)) (hhg : IsEquivalence (h.comp g)) :
      IsEquivalence f ∧ IsEquivalence g ∧ IsEquivalence h := by
    obtain ⟨u, hu⟩ := hgf
    obtain ⟨v, hv⟩ := hhg
    have hg : IsEquivalence g := by
      apply of_left_right g (v.invFun.comp h) (f.comp u.invFun)
      · have hp := v.left_inv
        rw [hv] at hp
        exact hp
      · have hp := u.right_inv
        rw [hu] at hp
        exact hp
    exact ⟨cancel_left _ _ hg ⟨u, hu⟩, hg, cancel_right _ _ hg ⟨v, hv⟩⟩
  let inclusion {X : Type} [TopologicalSpace X] {U V : Set X} (h : U ⊆ V) : C(U,V) :=
    ⟨Set.inclusion h, continuous_inclusion h⟩
  have interleaved_inclusions {X : Type} [TopologicalSpace X] {U V W Z : Set X}
      (huv : U ⊆ V) (hvw : V ⊆ W) (hwz : W ⊆ Z)
      (hu : IsEquivalence (inclusion (huv.trans hvw)))
      (hv : IsEquivalence (inclusion (hvw.trans hwz))) :
      IsEquivalence (inclusion huv) ∧ IsEquivalence (inclusion hvw) ∧
        IsEquivalence (inclusion hwz) :=
    two_out_of_six (inclusion huv) (inclusion hvw) (inclusion hwz) hu hv
  let tail (X : Type) (a : ℝ) : Set (X × ℝ) := {p | p.2 < a}
  have tail_mono {X : Type} {a b : ℝ} (h : a ≤ b) : tail X a ⊆ tail X b :=
    fun _ hp ↦ lt_of_lt_of_le hp h
  let realSlice (X : Type) [TopologicalSpace X] (a : ℝ) : X ≃ₕ (X × ℝ) := {
    toFun := ⟨fun x ↦ (x,a), continuous_id.prodMk continuous_const⟩
    invFun := ⟨Prod.fst, continuous_fst⟩
    left_inv := Homotopic.refl _
    right_inv := by
      refine ⟨⟨⟨fun p : I × (X × ℝ) ↦ (p.2.1, (1 - (p.1 : ℝ)) * a + p.1 * p.2.2), ?_⟩, ?_, ?_⟩⟩
      · fun_prop
      · intro p
        simp
      · intro p
        simp
  }
  let tailSlice (X : Type) [TopologicalSpace X] {a b : ℝ} (ha : a < b) : X ≃ₕ tail X b := {
    toFun := ⟨fun x ↦ ⟨(x,a), ha⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
    invFun := ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
    left_inv := Homotopic.refl _
    right_inv := by
      refine ⟨⟨⟨fun p : I × tail X b ↦ ⟨(p.2.val.1, (1 - (p.1 : ℝ)) * a + p.1 * p.2.val.2), ?_⟩,
        ?_⟩, ?_, ?_⟩⟩
      · exact (convex_Iio b) ha p.2.property (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)
      · fun_prop
      · intro p
        apply Subtype.ext
        simp
      · intro p
        apply Subtype.ext
        simp
  }
  have tail_into_tail {X : Type} [TopologicalSpace X] {a b : ℝ} (hab : a ≤ b) :
      IsEquivalence (inclusion (tail_mono (X := X) hab)) := by
    let u := tailSlice X (a := a-1) (b := a) (by linarith)
    apply cancel_right u.toFun
    · exact ⟨u, rfl⟩
    · exact ⟨tailSlice X (a := a-1) (b := b) (by linarith), rfl⟩
  have tail_into_full {X : Type} [TopologicalSpace X] (a : ℝ) : IsEquivalence (⟨Subtype.val, continuous_subtype_val⟩ :
      C(tail X a, X × ℝ)) := by
    let u := tailSlice X (a := a-1) (b := a) (by linarith)
    apply cancel_right u.toFun
    · exact ⟨u, rfl⟩
    · exact ⟨realSlice X (a-1), rfl⟩
  have equivalence_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
      [TopologicalSpace C] {f : C(A,B)} {g : C(B,C)} (hf : IsEquivalence f) (hg : IsEquivalence g) :
      IsEquivalence (g.comp f) := by
    obtain ⟨u, rfl⟩ := hf
    obtain ⟨v, rfl⟩ := hg
    exact ⟨u.trans v, rfl⟩
  have end_chart_equivalence (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f)
      (a b c : ℝ) (hab : a ≤ b)
      (h₁ : tail X a ⊆ f '' tail Y c) (h₂ : f '' tail Y c ⊆ tail X b)
      (h₃ : tail X b ⊆ range f) : IsEquivalence (⟨f, hf.continuous⟩ : C(Y × ℝ, X × ℝ)) := by
    let v : C(f '' tail Y c, range f) := inclusion (h₂.trans h₃)
    have hv : IsEquivalence v := by
      let u := hf.isEmbedding.homeomorphImage (tail Y c)
      apply cancel_right u.toHomotopyEquiv.toFun v
      · exact ⟨u.toHomotopyEquiv, rfl⟩
      · have hcomp := equivalence_comp (tail_into_full (X := Y) c)
            (show IsEquivalence hf.isEmbedding.toHomeomorph.toHomotopyEquiv.toFun from
              ⟨hf.isEmbedding.toHomeomorph.toHomotopyEquiv, rfl⟩)
        exact hcomp
    have hi := (interleaved_inclusions h₁ h₂ h₃ (tail_into_tail hab) hv).2.2
    let j : C(range f, X × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    have hj : IsEquivalence j := cancel_right (inclusion h₃) j hi (tail_into_full b)
    exact equivalence_comp
      (show IsEquivalence hf.isEmbedding.toHomeomorph.toHomotopyEquiv.toFun from
        ⟨hf.isEmbedding.toHomeomorph.toHomotopyEquiv, rfl⟩) hj
  obtain ⟨v,hv⟩ := end_chart_equivalence f hf a b 0 hab h₁ h₂ h₃
  refine ⟨⟨realSlice X 0, fun _ ↦ rfl⟩, ⟨(realSlice Y 0).trans v,?_⟩⟩
  intro y
  change v.toFun (y,0) = f (y,0)
  rw [hv]
  rfl

/-- Clamping the two disjoint collars gives a deformation retraction onto the cut region. -/
lemma cut_retraction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (ht : ∀ q, (f q).2 < 0)
    (hc : IsClosed (f '' {q : Y × ℝ | q.2 ≤ 0})) :
    let W := {p : X × ℝ | p.2 ≤ 0 ∧ p ∉ f '' {q : Y × ℝ | q.2 < 0}}
    ∃ e : W ≃ₕ (X × ℝ), e.toFun = ⟨Subtype.val,continuous_subtype_val⟩ := by
  classical
  let tail (X : Type) (a : ℝ) : Set (X × ℝ) := {p | p.2 < a}
  let closedLower (Y : Type) : Set (Y × ℝ) := {q | q.2 ≤ 0}
  let lowerFlow (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f)
      (u : I) (p : X × ℝ) : X × ℝ := by
    classical
    exact if hp : p ∈ range f then
      let q := hf.isEmbedding.toHomeomorph.symm ⟨p,hp⟩
      f (q.1, q.2 + (u : ℝ) * max (-q.2) 0)
    else p
  have lowerFlow_image (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f)
      (u : I) (q : Y × ℝ) :
      lowerFlow f hf u (f q) = f (q.1, q.2 + (u : ℝ) * max (-q.2) 0) := by
    classical
    simp [lowerFlow]
  have lowerFlow_fixed (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f)
      (u : I) {p : X × ℝ} (hp : p ∉ f '' tail Y 0) : lowerFlow f hf u p = p := by
    classical
    by_cases h : p ∈ range f
    · obtain ⟨q,rfl⟩ := h
      have hq : 0 ≤ q.2 := le_of_not_gt (fun hn ↦ hp ⟨q,hn,rfl⟩)
      simp [lowerFlow_image, max_eq_right (neg_nonpos.mpr hq)]
    · simp only [lowerFlow, dif_neg h]
  have lowerFlow_zero (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (p : X × ℝ) :
      lowerFlow f hf 0 p = p := by
    classical
    by_cases h : p ∈ range f
    · obtain ⟨q,rfl⟩ := h
      simp [lowerFlow_image]
    · simp only [lowerFlow, dif_neg h]
  have lowerFlow_one_outside (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (p : X × ℝ) :
      lowerFlow f hf 1 p ∉ f '' tail Y 0 := by
    classical
    by_cases h : p ∈ range f
    · obtain ⟨q,rfl⟩ := h
      rw [lowerFlow_image f hf]
      rintro ⟨z,hz,he⟩
      obtain rfl := hf.injective he
      change q.2 + (↑(1 : I) : ℝ) * max (-q.2) 0 < 0 at hz
      change q.2 + 1 * max (-q.2) 0 < 0 at hz
      rw [one_mul] at hz
      linarith [le_max_left (-q.2) 0]
    · rw [lowerFlow_fixed f hf _ (fun h' ↦ h (image_subset_range _ _ h'))]
      exact fun h' ↦ h (image_subset_range _ _ h')
  have continuous_lowerFlow (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f)
      (hc : IsClosed (f '' closedLower Y)) :
      Continuous (fun p : I × (X × ℝ) ↦ lowerFlow f hf p.1 p.2) := by
    classical
    let R : Set (I × (X × ℝ)) := Prod.snd ⁻¹' range f
    have hR : IsOpen R := hf.isOpen_range.preimage continuous_snd
    have hr : ContinuousOn (fun p : I × (X × ℝ) ↦ lowerFlow f hf p.1 p.2) R := by
      rw [continuousOn_iff_continuous_domRestrict]
      let k (p : R) := hf.isEmbedding.toHomeomorph.symm ⟨p.val.2,p.property⟩
      have hk : Continuous k := hf.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      change Continuous (fun p : R ↦ lowerFlow f hf p.val.1 p.val.2)
      have hform : ∀ p : R, lowerFlow f hf p.val.1 p.val.2 =
          f ((k p).1, (k p).2 + (p.val.1 : ℝ) * max (-(k p).2) 0) := by
        intro p
        have hp : p.val.2 ∈ range f := p.property
        simp only [lowerFlow, dif_pos hp, k]
      simp_rw [hform]
      fun_prop (disch := assumption)
    let O : Set (I × (X × ℝ)) := Prod.snd ⁻¹' (f '' closedLower Y)ᶜ
    have hO : IsOpen O := hc.isOpen_compl.preimage continuous_snd
    have ho : ContinuousOn (fun p : I × (X × ℝ) ↦ lowerFlow f hf p.1 p.2) O := by
      apply continuous_snd.continuousOn.congr
      intro p hp
      apply lowerFlow_fixed f hf
      rintro ⟨q,hq,h⟩
      exact hp ⟨q,show q.2 ≤ 0 from (show q.2 < 0 from hq).le,h⟩
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ R
    · exact hr.continuousAt (hR.mem_nhds hp)
    · apply ho.continuousAt (hO.mem_nhds ?_)
      exact fun h ↦ hp (image_subset_range _ _ h)
  let upperFlow (u : I) (p : X × ℝ) : X × ℝ := (p.1, p.2 - (u : ℝ) * max p.2 0)
  let region (f : Y × ℝ → X × ℝ) : Set (X × ℝ) :=
    {p | p.2 ≤ 0 ∧ p ∉ f '' tail Y 0}
  let cutFlow (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f)
      (u : I) (p : X × ℝ) := lowerFlow f hf u (upperFlow u p)
  have cutFlow_fixed (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (u : I)
      {p : X × ℝ} (hp : p ∈ region f) : cutFlow f hf u p = p := by
    have hu : upperFlow u p = p := by simp [upperFlow, max_eq_right hp.1]
    dsimp only [cutFlow]
    rw [hu,lowerFlow_fixed f hf u hp.2]
  have cutFlow_mem (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (ht : ∀ q, (f q).2 < 0)
      (p : X × ℝ) : cutFlow f hf 1 p ∈ region f := by
    refine ⟨?_,lowerFlow_one_outside f hf _⟩
    by_cases h : upperFlow 1 p ∈ range f
    · obtain ⟨q,hq⟩ := h
      dsimp only [cutFlow]
      rw [← hq,lowerFlow_image f hf]
      exact (ht _).le
    · dsimp only [cutFlow]
      rw [lowerFlow_fixed f hf 1 (fun h' ↦ h (image_subset_range _ _ h'))]
      simpa [upperFlow] using le_max_left p.2 0
  change ∃ e : region f ≃ₕ (X × ℝ), e.toFun = ⟨Subtype.val,continuous_subtype_val⟩
  have hH : Continuous (fun p : I × (X × ℝ) ↦ cutFlow f hf p.1 p.2) := by
    unfold cutFlow
    have hu : Continuous (fun p : I × (X × ℝ) ↦ upperFlow p.1 p.2) := by
      unfold upperFlow
      fun_prop
    exact (continuous_lowerFlow f hf hc).comp (continuous_fst.prodMk hu)
  let r : C(X × ℝ, region f) :=
    ⟨fun p ↦ ⟨cutFlow f hf 1 p, cutFlow_mem f hf ht p⟩,
      (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨⟨⟨Subtype.val,continuous_subtype_val⟩,r,?_,?_⟩,rfl⟩
  · have hh : r.comp ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id (region f) := by
      apply ContinuousMap.ext
      intro p
      exact Subtype.ext (cutFlow_fixed f hf 1 p.property)
    rw [hh]
  · apply Homotopic.symm
    refine ⟨⟨⟨fun p ↦ cutFlow f hf p.1 p.2,hH⟩, ?_, ?_⟩⟩
    · intro p
      simp [cutFlow,upperFlow,lowerFlow_zero]
    · intro p
      rfl

variable {A B H : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]

theorem push_chart (f : A → B) (hf : IsOpenEmbedding f) (a : A)
    (c : OpenPartialHomeomorph A H) (ha : a ∈ c.source) :
    ∃ d : OpenPartialHomeomorph B H, f a ∈ d.source ∧ d (f a) = c a := by
  let _ : Nonempty A := ⟨a⟩
  let e := hf.toOpenPartialHomeomorph f
  have he : e.symm (f a) = a := hf.toOpenPartialHomeomorph_left_inv f
  refine ⟨e.symm.trans c,⟨?_,?_⟩,?_⟩
  · change f a ∈ e.target
    simpa [e] using (mem_range_self a : f a ∈ range f)
  · change e.symm (f a) ∈ c.source
    rwa [he]
  · change c (e.symm (f a)) = c a
    rw [he]

theorem pull_chart (f : A → B) (hf : IsOpenEmbedding f) (a : A)
    (c : OpenPartialHomeomorph B H) (ha : f a ∈ c.source) :
    ∃ d : OpenPartialHomeomorph A H, a ∈ d.source ∧ d a = c (f a) := by
  let _ : Nonempty A := ⟨a⟩
  let e := hf.toOpenPartialHomeomorph f
  refine ⟨e.trans c,⟨?_,?_⟩,?_⟩
  · change a ∈ e.source
    simp [e]
  · exact ha
  · rfl

theorem choose_boundary_atlas (n : ℕ) (Z : Type) [TopologicalSpace Z] (B : Set Z)
    (hc : ∀ p : Z, ∃ c : OpenPartialHomeomorph Z (EuclideanHalfSpace (n+1)),
      p ∈ c.source ∧ ((c p).val 0 = 0 ↔ p ∈ B)) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (n+1)) Z, (𝓡∂ (n+1)).boundary Z = B := by
  classical
  choose c hs hb using hc
  let atlas : ChartedSpace (EuclideanHalfSpace (n+1)) Z :=
    { chartAt := c, atlas := range c, mem_chart_source := hs, chart_mem_atlas := mem_range_self }
  refine ⟨atlas,?_⟩
  apply Set.ext
  intro p
  change (extChartAt (𝓡∂ (n+1)) p p ∈ frontier _) ↔ p ∈ B
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (c p p).val 0 ↔ _
  rw [eq_comm]
  exact hb p

/-- Glue the inner and outer charts on the cut. In both half-space coordinate systems the normal coordinate vanishes exactly on the respective slice. -/
lemma collar_cut_atlas (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (ht : ∀ q, (f q).2 < 0)
    (hc : IsClosed (f '' {q : Y × ℝ | q.2 ≤ 0})) :
    let W := {p : X × ℝ | p.2 ≤ 0 ∧ p ∉ f '' {q : Y × ℝ | q.2 < 0}}
    ∃ _ : ChartedSpace (EuclideanHalfSpace (n+1)) W,
      (𝓡∂ (n+1)).boundary W = {p : W | p.val.2 = 0 ∨ p.val ∈ f '' {q : Y × ℝ | q.2 = 0}} := by
  classical
  let tail (X : Type) (a : ℝ) : Set (X × ℝ) := {p | p.2 < a}
  let closedLower (Y : Type) : Set (Y × ℝ) := {q | q.2 ≤ 0}
  let region (f : Y × ℝ → X × ℝ) : Set (X × ℝ) :=
    {p | p.2 ≤ 0 ∧ p ∉ f '' tail Y 0}
  let flatten (n : ℕ) :
      ((EuclideanSpace ℝ (Fin n)) × EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace (n + 1) := {
    toFun p := ⟨toLp 2 (Fin.cons (p.2.val 0) (ofLp p.1)), p.2.property⟩
    invFun z := (toLp 2 (fun i ↦ z.val i.succ), ⟨toLp 2 (fun _ ↦ z.val 0), z.property⟩)
    left_inv p := by
      apply Prod.ext
      · ext i
        simp
      · apply Subtype.ext
        ext i
        fin_cases i
        rfl
    right_inv z := by
      apply Subtype.ext
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply (PiLp.continuous_toLp 2 _).comp
      exact Continuous.finCons ((PiLp.continuous_apply 2 _ 0).comp
        (continuous_subtype_val.comp continuous_snd)) ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    continuous_invFun := by
      apply Continuous.prodMk
      · apply (PiLp.continuous_toLp 2 _).comp
        exact continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtype_val
      · apply Continuous.subtype_mk
        apply (PiLp.continuous_toLp 2 _).comp
        exact continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  }
  let height (v : (EuclideanHalfSpace 1)) : ℝ := v.val 0
  let half (a : ℝ) (ha : 0 ≤ a) : (EuclideanHalfSpace 1) := ⟨toLp 2 (fun _ ↦ a),ha⟩
  have height_half (a : ℝ) (ha : 0 ≤ a) : height (half a ha) = a := rfl
  have half_height (v : (EuclideanHalfSpace 1)) : half (height v) v.property = v := by
    apply Subtype.ext
    ext i
    fin_cases i
    rfl
  have height_embedding : IsEmbedding height := by
    let g (t : ℝ) := half (max t 0) (le_max_right t 0)
    have hg : Continuous g := by
      unfold g half
      fun_prop
    have hh : Continuous height := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    apply Function.LeftInverse.isEmbedding (f := g) (g := height) _ hg hh
    intro t
    unfold g
    have h : 0 ≤ height t := t.property
    simpa only [max_eq_left h] using half_height t
  let upCoord {X : Type} (v : X × (EuclideanHalfSpace 1)) : X × ℝ := (v.1, height v.2)
  let downCoord {X : Type} (v : X × (EuclideanHalfSpace 1)) : X × ℝ := (v.1, -height v.2)
  have upCoord_embedding {X : Type} [TopologicalSpace X] : IsEmbedding (upCoord (X := X)) :=
    IsEmbedding.id.prodMap height_embedding
  have downCoord_embedding {X : Type} [TopologicalSpace X] : IsEmbedding (downCoord (X := X)) :=
    IsEmbedding.id.prodMap ((Homeomorph.neg ℝ).isEmbedding.comp height_embedding)
  let inner (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (ht : ∀ q, (f q).2 < 0)
      (v : Y × (EuclideanHalfSpace 1)) : region f :=
    ⟨f (upCoord v), (ht _).le, by
      rintro ⟨q,hq,he⟩
      obtain rfl := hf.injective he
      exact (not_lt_of_ge v.2.property) hq⟩
  have inner_range (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (ht : ∀ q, (f q).2 < 0) :
      range (inner f hf ht) = Subtype.val ⁻¹' range f := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨upCoord v,rfl⟩
    · rintro ⟨q,hq⟩
      have hpos : 0 ≤ q.2 := le_of_not_gt (fun hn ↦ p.property.2 ⟨q,hn,hq⟩)
      exact ⟨(q.1,half q.2 hpos),Subtype.ext hq⟩
  have inner_open (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (ht : ∀ q, (f q).2 < 0) :
      IsOpenEmbedding (inner f hf ht) := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp ?_, ?_⟩
    · exact hf.isEmbedding.comp upCoord_embedding
    · rw [inner_range f hf ht]
      exact hf.isOpen_range.preimage continuous_subtype_val
  let outerDomain (f : Y × ℝ → X × ℝ) : Set (X × (EuclideanHalfSpace 1)) :=
    downCoord ⁻¹' (f '' closedLower Y)ᶜ
  let outer (f : Y × ℝ → X × ℝ) (q : outerDomain f) : region f :=
    ⟨downCoord q.val, neg_nonpos.mpr q.val.2.property, by
      rintro ⟨v,hv,he⟩
      exact q.property ⟨v,(show v.2 < 0 from hv).le,he⟩⟩
  have outer_range (f : Y × ℝ → X × ℝ) :
      range (outer f) = Subtype.val ⁻¹' (f '' closedLower Y)ᶜ := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨v,rfl⟩
      exact v.property
    · intro hp
      let v : X × (EuclideanHalfSpace 1) := (p.val.1,half (-p.val.2) (neg_nonneg.mpr p.property.1))
      have he : downCoord v = p.val := Prod.ext rfl (neg_neg _)
      have hv : v ∈ outerDomain f := by
        change downCoord v ∉ _
        rwa [he]
      exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  have outer_open (f : Y × ℝ → X × ℝ) (hc : IsClosed (f '' closedLower Y)) :
      IsOpenEmbedding (outer f) := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp ?_, ?_⟩
    · exact downCoord_embedding.comp IsEmbedding.subtypeVal
    · rw [outer_range f]
      exact hc.isOpen_compl.preimage continuous_subtype_val
  have half_product_chart (n : ℕ) {X : Type} [TopologicalSpace X]
      [ChartedSpace ((EuclideanSpace ℝ (Fin n))) X] (q : X × (EuclideanHalfSpace 1)) :
      ∃ c : OpenPartialHomeomorph (X × (EuclideanHalfSpace 1)) (EuclideanHalfSpace (n+1)),
        q ∈ c.source ∧ (c q).val 0 = height q.2 := by
    let c := ((chartAt ((EuclideanSpace ℝ (Fin n))) q.1).prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))).trans
      (flatten n).toOpenPartialHomeomorph
    refine ⟨c,⟨⟨mem_chart_source _ _,Set.mem_univ _⟩,Set.mem_univ _⟩,rfl⟩
  change ∃ _ : ChartedSpace (EuclideanHalfSpace (n+1)) (region f),
    (𝓡∂ (n+1)).boundary (region f) = {p : region f | p.val.2 = 0 ∨ p.val ∈ f '' {q : Y × ℝ | q.2 = 0}}
  apply choose_boundary_atlas
  intro p
  by_cases hp : p.val ∈ range f
  · obtain ⟨v,rfl⟩ : p ∈ range (inner f hf ht) := by rwa [inner_range f hf ht]
    obtain ⟨c,hs,hh⟩ := half_product_chart n v
    obtain ⟨d,hd,he⟩ := push_chart _ (inner_open f hf ht) v c hs
    refine ⟨d,hd,?_⟩
    rw [he,hh]
    change height v.2 = 0 ↔ (f (upCoord v)).2 = 0 ∨ f (upCoord v) ∈ f '' _
    constructor
    · exact fun hz ↦ Or.inr ⟨upCoord v,hz,rfl⟩
    · rintro (hz | ⟨q,hq,heq⟩)
      · exact ((ht (upCoord v)).ne hz).elim
      · obtain rfl := hf.injective heq
        exact hq
  · have ho : p ∈ range (outer f) := by
      rw [outer_range f]
      exact fun he ↦ hp (image_subset_range _ _ he)
    obtain ⟨v,rfl⟩ := ho
    obtain ⟨c,hs,hh⟩ := half_product_chart n v.val
    have hu : IsOpen (outerDomain f) := hc.isOpen_compl.preimage downCoord_embedding.continuous
    obtain ⟨k,hk,hv⟩ := pull_chart Subtype.val hu.isOpenEmbedding_subtypeVal v c hs
    obtain ⟨d,hd,he⟩ := push_chart _ (outer_open f hc) v k hk
    refine ⟨d,hd,?_⟩
    rw [he,hv,hh]
    change height v.val.2 = 0 ↔ -height v.val.2 = 0 ∨ downCoord v.val ∈ f '' _
    constructor
    · intro hz
      exact Or.inl (by rw [hz,neg_zero])
    · rintro (hz | hi)
      · exact neg_eq_zero.mp hz
      · exact (hp (image_subset_range _ _ hi)).elim

/-- Cancel a homotopy equivalence after a map, retaining that exact map as the forward witness. -/
lemma cancel_target {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A,B)) (g : C(B,C)) (hg : ∃ u : B ≃ₕ C, u.toFun = g)
    (hgf : ∃ v : A ≃ₕ C, v.toFun = g.comp f) : ∃ w : A ≃ₕ B, w.toFun = f := by
  obtain ⟨u,rfl⟩ := hg
  obtain ⟨v,hv⟩ := hgf
  let w := v.trans u.symm
  have hw : w.toFun.Homotopic f := by
    change (u.invFun.comp v.toFun).Homotopic f
    rw [hv]
    exact u.left_inv.comp (Homotopic.refl f)
  refine ⟨⟨f,w.invFun,?_,?_⟩,rfl⟩
  · exact ((Homotopic.refl _).comp hw.symm).trans w.left_inv
  · exact (hw.symm.comp (Homotopic.refl _)).trans w.right_inv

/-- A compact inner cross-section cuts out a compact h-cobordism in any dimension. -/
lemma cobordism_from_end (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (f : Y × ℝ → X × ℝ) (hf : IsOpenEmbedding f) (ht : ∀ q, (f q).2 < 0)
    (hc : IsClosed (f '' {q : Y × ℝ | q.2 ≤ 0})) (a b : ℝ) (hab : a ≤ b)
    (h₁ : {p : X × ℝ | p.2 < a} ⊆ f '' {q : Y × ℝ | q.2 < 0})
    (h₂ : f '' {q : Y × ℝ | q.2 < 0} ⊆ {p : X × ℝ | p.2 < b})
    (h₃ : {p : X × ℝ | p.2 < b} ⊆ range f) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace (n+1)) W) (i : X → W) (j : Y → W),
      IsClosedEmbedding i ∧ IsClosedEmbedding j ∧ Disjoint (range i) (range j) ∧
      range i ∪ range j = (𝓡∂ (n+1)).boundary W ∧
      (∃ h : X ≃ₕ W, ⇑h.toFun = i) ∧ (∃ h : Y ≃ₕ W, ⇑h.toFun = j) := by
  classical
  let tail (X : Type) (a : ℝ) : Set (X × ℝ) := {p | p.2 < a}
  let closedLower (Y : Type) : Set (Y × ℝ) := {q | q.2 ≤ 0}
  let region (f : Y × ℝ → X × ℝ) : Set (X × ℝ) :=
    {p | p.2 ≤ 0 ∧ p ∉ f '' tail Y 0}
  /- Every vertical line meets the compact inner cross-section. -/
  let _ : CompactSpace X := by
    let k : Y → X := fun y ↦ (f (y,0)).1
    have hk : Continuous k := continuous_fst.comp (hf.continuous.comp (continuous_id.prodMk continuous_const))
    have hs : Function.Surjective k := by
      intro x
      by_contra hn
      let l : ℝ → X × ℝ := fun t ↦ (x,t)
      have hl : Continuous l := continuous_const.prodMk continuous_id
      let U : Set ℝ := l ⁻¹' (f '' tail Y 0)
      have ho : IsOpen U := (hf.isOpenMap _ (isOpen_lt continuous_snd continuous_const)).preimage hl
      have heq : U = l ⁻¹' (f '' closedLower Y) := by
        apply Set.ext
        intro t
        constructor
        · rintro ⟨q,hq,h⟩
          exact ⟨q,(show q.2 < 0 from hq).le,h⟩
        · rintro ⟨⟨y,z⟩,hz,h⟩
          rcases lt_or_eq_of_le (show z ≤ 0 from hz) with hz | rfl
          · exact ⟨(y,z),hz,h⟩
          · exact (hn ⟨y,congrArg Prod.fst h⟩).elim
      have hcl : IsClosed U := heq ▸ hc.preimage hl
      have hU : U = univ := (show IsClopen U from ⟨hcl, ho⟩).eq_univ
        ⟨a-1,h₁ (show (l (a-1)).2 < a by dsimp [l]; linarith)⟩
      have hz : (0 : ℝ) ∈ U := hU ▸ mem_univ _
      obtain ⟨q,_,hq⟩ := hz
      exact (ht q).ne (congrArg Prod.snd hq)
    exact hs.compactSpace hk
  let _ : CompactSpace (region f) := by
    apply isCompact_iff_compactSpace.mp
    apply (isCompact_univ.prod (isCompact_Icc (α := ℝ) (a := a) (b := 0))).of_isClosed_subset
    · exact (isClosed_le continuous_snd continuous_const).inter
        (hf.isOpenMap _ (isOpen_lt continuous_snd continuous_const)).isClosed_compl
    · intro p hp
      exact ⟨mem_univ _, le_of_not_gt (fun hn ↦ hp.2 (h₁ hn)), hp.1⟩
  obtain ⟨c,hc'⟩ := collar_cut_atlas n f hf ht hc
  let i : C(X, region f) := ⟨fun x ↦ ⟨(x,0), le_rfl, by
    rintro ⟨q,_,hq⟩
    have := ht q
    rw [hq] at this
    exact lt_irrefl _ this⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let j : C(Y, region f) := ⟨fun y ↦ ⟨f (y,0), (ht _).le, by
    rintro ⟨q,hq,h⟩
    obtain rfl := hf.injective h
    exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < 0 from hq)⟩,
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let k : C(region f, X × ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have hk : ∃ w : region f ≃ₕ (X × ℝ), w.toFun = k := cut_retraction f hf ht hc
  obtain ⟨⟨sx,hsx⟩,⟨sy,hsy⟩⟩ := collar_end_maps f hf a b hab h₁ h₂ h₃
  have hi := cancel_target i k hk ⟨sx,ContinuousMap.ext hsx⟩
  have hj := cancel_target j k hk ⟨sy,ContinuousMap.ext hsy⟩
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  refine ⟨region f,inferInstance,inferInstance,inferInstance,c,i,j,
    i.continuous.isClosedEmbedding ?_, j.continuous.isClosedEmbedding ?_,
    ?_, ?_, ⟨u,congrArg DFunLike.coe hu⟩, ⟨v,congrArg DFunLike.coe hv⟩⟩
  · intro x x' h
    exact congrArg (fun p : region f ↦ p.val.1) h
  · intro y y' h
    exact congrArg Prod.fst (hf.injective (congrArg Subtype.val h))
  · rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    have hxy : f (y,0) = (x,0) := congrArg Subtype.val h
    have hneg := ht (y,0)
    rw [hxy] at hneg
    exact lt_irrefl _ hneg
  · rw [hc']
    apply Set.ext
    intro p
    constructor
    · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨(y,0),rfl,rfl⟩
    · rintro (h | ⟨⟨y,t⟩,ht,h⟩)
      · exact Or.inl ⟨p.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      · change t = 0 at ht
        subst t
        exact Or.inr ⟨y, Subtype.ext h⟩

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1.H1 := by
  intro cone coordinates M _ _ _ e
  obtain ⟨hcompact,hcone⟩ := cone M e
  let _ := hcompact
  obtain ⟨f,hf,ht,hc,a,b,hab,h₁,h₂,h₃⟩ := coordinates M hcone
  exact cobordism_from_end 4 f hf ht hc a b hab h₁ h₂ h₃

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1
