import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3

/-!
# A single homotopy obstruction for the exterior of a chart ball

Credit: @Ethant35. Compactness already has a merged proof in R3.H1.R1.H1.
For a compact homotopy n-sphere M we reduce to nullhomotopy of maps from
the (n-1)-sphere into one puncture P. No higher homotopy groups are inputs.

First we prove the extension property for compact subsets of n-dimensional
coordinate space. We extend near the prescribed compact set by Tietze in
charts. We cut coordinate boxes one axis at a time, filling the separating
face by induction on dimension. A uniform neighborhood of the prescribed
data allows us to stop subdivision. For dimensions below n we give the
fillings unconditionally by perturbing smooth approximations. We transport
the sphere extension along a homotopy equivalence, keeping the prescribed
map fixed, and avoid the puncture in a chart. Only the full n-dimensional
boxes use the remaining homotopy obstruction.

Separately we prove that a proper compact subset of M has nullhomotopic
inclusion. We perturb a map into the sphere to have a finite fiber over a
pole. This uses a local regular-value argument in each chart and requires
no smooth structure on M. We then move the compact set off the finite
fiber by maps homotopic to the identity. Stereographic projection contracts
the resulting map.

Finally the extension property lets us map M into P identically on the
exterior. Radial projection gives a retraction onto that exterior, so the
nullhomotopy of the inclusion yields its contraction.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2

open Set Metric Topology MeasureTheory
open scoped ContinuousMap

-- Local extension in charts.

lemma paste_closed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) {f g : X → Y}
    (hf : ContinuousOn f s) (hg : ContinuousOn g t) (he : EqOn f g (s ∩ t)) :
    ∃ h, ContinuousOn h (s ∪ t) ∧ EqOn h f s ∧ EqOn h g t := by
  classical
  let h := s.piecewise f g
  have h₁ : EqOn h f s := s.piecewise_eqOn f g
  have h₂ : EqOn h g t := by
    intro x hx
    by_cases xs : x ∈ s
    · exact (h₁ xs).trans (he ⟨xs, hx⟩)
    · exact Set.piecewise_eq_of_notMem _ _ _ xs
  exact ⟨h, (hf.congr h₁).union_of_isClosed (hg.congr h₂) hs ht, h₁, h₂⟩

lemma chart_extend {X Y E : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E] [Nonempty E] [TietzeExtension.{0,0} E]
    (χ : E → Y) (hχ : IsOpenEmbedding χ) (s : Set X) (hs : IsClosed s)
    (f : X → Y) (hf : ContinuousOn f s) (hm : MapsTo f s (range χ)) :
    ∃ g, Continuous g ∧ EqOn g f s := by
  let e := hχ.toOpenPartialHomeomorph χ
  have ht : e.target = range χ := hχ.toOpenPartialHomeomorph_target χ
  have hc : ContinuousOn (e.symm ∘ f) s :=
    e.continuousOn_symm.comp hf (by rw [ht]; exact hm)
  let v : C(s, E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨u, hu⟩ := v.exists_restrict_eq hs
  refine ⟨χ ∘ u, hχ.continuous.comp u.continuous, ?_⟩
  intro x hx
  have hv : u x = e.symm (f x) := DFunLike.congr_fun hu ⟨x, hx⟩
  change χ (u x) = f x
  rw [hv]
  exact e.right_inv (by rw [ht]; exact hm hx)

lemma expand_one {X Y E : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E] [Nonempty E] [TietzeExtension.{0,0} E]
    (χ : E → Y) (hχ : IsOpenEmbedding χ) (s t : Set X) (hs : IsClosed s)
    (ht : IsClosed t) (f : X → Y) (hf : ContinuousOn f s)
    (hm : MapsTo f t (range χ)) :
    ∃ (u : Set X) (g : X → Y), IsClosed u ∧ s ⊆ u ∧ t ⊆ interior u ∧
      ContinuousOn g u ∧ EqOn g f s := by
  have hc := hf.preimage_isClosed_of_isClosed hs hχ.isOpen_range.isClosed_compl
  obtain ⟨v, hv, hv₁, hv₂⟩ := normal_exists_closure_subset ht hc.isOpen_compl
    (show t ⊆ (s ∩ f ⁻¹' (range χ)ᶜ)ᶜ from fun _ hx h => h.2 (hm hx))
  obtain ⟨g, cg, hg⟩ := chart_extend χ hχ (s ∩ closure v) (hs.inter isClosed_closure)
    f (hf.mono inter_subset_left) (by
      intro x hx
      by_contra h
      exact hv₂ hx.2 ⟨hx.1, h⟩)
  obtain ⟨r, cr, hr, _⟩ := paste_closed hs isClosed_closure hf cg.continuousOn hg.symm
  exact ⟨s ∪ closure v, r, hs.union isClosed_closure, subset_union_left,
    hv₁.trans (interior_maximal (subset_closure.trans subset_union_right) hv), cr, hr⟩

-- Compact induction retains a closed set of prescribed values at each stage.
lemma extend_near {X Y E : Type} [TopologicalSpace X] [T4Space X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (K : Set X) (hk : IsCompact K) (f : X → Y) (hf : ContinuousOn f K) :
    ∃ (u : Set X) (g : X → Y), IsClosed u ∧ K ⊆ interior u ∧ ContinuousOn g u ∧ EqOn g f K := by
  let P := fun t : Set X => ∀ s : Set X, IsClosed s → K ⊆ s →
    ∀ v : X → Y, ContinuousOn v s → EqOn v f K →
    ∃ (u : Set X) (g : X → Y), IsClosed u ∧ s ⊆ u ∧ t ⊆ interior u ∧
      ContinuousOn g u ∧ EqOn g v s
  have hp : P K := by
    refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro s hs _ v hv _
      exact ⟨s, v, hs, Subset.rfl, empty_subset _, hv, fun _ _ => rfl⟩
    · intro t t' h ht' s hs hks v hv eq
      obtain ⟨u, g, hu, hsu, hi, cg, hg⟩ := ht' s hs hks v hv eq
      exact ⟨u, g, hu, hsu, h.trans hi, cg, hg⟩
    · intro t t' ht ht' s hs hks v hv eq
      obtain ⟨u, g, hu, hsu, hi, cg, hg⟩ := ht s hs hks v hv eq
      obtain ⟨w, r, hw, huw, hi', cr, hr⟩ := ht' u hu (hks.trans hsu) g cg
        ((hg.mono hks).trans eq)
      exact ⟨w, r, hw, hsu.trans huw, union_subset (hi.trans (interior_mono huw)) hi',
        cr, (hr.mono hsu).trans hg⟩
    · intro x hx
      obtain ⟨χ, hχ, h₀⟩ :=
        OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart
          E (f x)
      have hc := hf.preimage_isClosed_of_isClosed hk.isClosed hχ.isOpen_range.isClosed_compl
      obtain ⟨w, hw, hw₁, hw₂⟩ := normal_exists_closure_subset
        (isClosed_singleton (x := x)) hc.isOpen_compl
        (singleton_subset_iff.mpr fun h => h.2 ⟨0, h₀⟩)
      refine ⟨K ∩ closure w, inter_mem_nhdsWithin _ (Filter.mem_of_superset
        (hw.mem_nhds (hw₁ (mem_singleton x))) subset_closure), ?_⟩
      intro s hs hks v hv eq
      refine expand_one χ hχ s _ hs (hk.isClosed.inter isClosed_closure)
        v hv ?_
      intro y hy
      rw [eq hy.1]
      by_contra h
      exact hw₂ hy.2 ⟨hy.1, h⟩
  obtain ⟨u, g, hu, _, hi, cg, hg⟩ := hp K hk.isClosed Subset.rfl f hf (fun _ _ => rfl)
  exact ⟨u, g, hu, hi, cg, hg⟩

-- Induction parameters and faces of coordinate boxes.

lemma axes_mono {ι : Type} [Fintype ι] (a b c d : ι → ℝ) (h₁ : a ≤ c) (h₂ : d ≤ b) :
    (Finset.univ.filter fun i => c i < d i) ⊆ (Finset.univ.filter fun i => a i < b i) := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_lt (h₁ i) (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (h₂ i))⟩

lemma axes_lt {ι : Type} [Fintype ι] (a b c d : ι → ℝ) (h₁ : a ≤ c) (h₂ : d ≤ b)
    (i : ι) (hi : a i < b i) (he : c i = d i) :
    (Finset.univ.filter fun j => c j < d j).card <
      (Finset.univ.filter fun j => a j < b j).card := by
  apply Finset.card_lt_card
  refine ⟨axes_mono a b c d h₁ h₂, fun hs => ?_⟩
  have h := (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))).2
  exact (ne_of_lt h) he

lemma coord_closed {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    IsClosed {x : ι → ℝ | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)} := by
  have h : {x : ι → ℝ | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)} =
      ⋃ i, {x : ι → ℝ | a i < b i ∧ (x i = a i ∨ x i = b i)} := by ext; simp
  rw [h]
  apply isClosed_iUnion_of_finite
  intro i
  by_cases hi : a i < b i
  · simpa only [hi, true_and, ofPred_or] using
      ((isClosed_eq (continuous_apply i) (continuous_const (y := a i))).union
        (isClosed_eq (continuous_apply i) (continuous_const (y := b i))))
  · simp [hi]

lemma small_box {ι : Type} [Fintype ι] (a b x y : ι → ℝ) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ j, b j - a j ≤ δ) :
    y ∈ closedBall x δ := by
  rw [mem_closedBall, dist_pi_le_iff hδ.le]
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1 i, hx.2 i, hy.1 i, hy.2 i, hsmall i]

lemma cut_weight {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (i : ι) (δ : ℝ) (hδ : 0 < δ) (hi : δ < b i - a i) :
    let c := a i + δ
    let w := fun x y : ι → ℝ => ∑ j, ⌈(y j - x j) / δ⌉₊
    w a (Function.update b i c) < w a b ∧ w (Function.update a i c) b < w a b := by
  let c := a i + δ
  have hm : 1 < ⌈(b i - a i) / δ⌉₊ := by
    by_contra! hn
    have h := Nat.ceil_le.mp hn
    norm_num at h
    exact (not_le.mpr hi) ((div_le_iff₀ hδ).mp h |>.trans (by simp))
  have hr : ⌈(b i - c) / δ⌉₊ < ⌈(b i - a i) / δ⌉₊ := by
    have he : (b i - a i) / δ = (b i - c) / δ + 1 := by
      dsimp [c]
      field_simp
      ring
    rw [he, Nat.ceil_add_one (div_nonneg (by dsimp [c]; linarith) hδ.le)]
    exact Nat.lt_succ_self _
  have hl : ⌈(c - a i) / δ⌉₊ < ⌈(b i - a i) / δ⌉₊ := by
    simpa [c, div_self hδ.ne'] using hm
  dsimp only
  constructor
  · apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j; simpa [c] using hl.le
      · simp [Function.update_of_ne hj]
    · exact ⟨i, Finset.mem_univ _, by simpa [c] using hl⟩
  · apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j; simpa [c] using hr.le
      · simp [Function.update_of_ne hj]
    · exact ⟨i, Finset.mem_univ _, by simpa [c] using hr⟩

-- Control of boundaries under one axial cut.

lemma cut_geometry {ι : Type} [DecidableEq ι] (a b : ι → ℝ) (h : a ≤ b) (i : ι)
    (c : ℝ) (h₁ : a i < c) (h₂ : c < b i) :
    let u := Function.update b i c
    let v := Function.update a i c
    let R := fun l r : ι → ℝ => {x : ι → ℝ | ∃ j, l j < r j ∧ (x j = l j ∨ x j = r j)}
    a ≤ u ∧ u ≤ b ∧ a ≤ v ∧ v ≤ b ∧ Icc a b = Icc a u ∪ Icc v b ∧
    Icc a u ∩ Icc v b ⊆ R a u ∩ R v b ∧
    (Icc a u ∩ R a b ⊆ R a u) ∧ (Icc v b ∩ R a b ⊆ R v b) := by
  let u := Function.update b i c
  let v := Function.update a i c
  have hu : a ≤ u := le_update_iff.mpr ⟨h₁.le, fun j _ => h j⟩
  have hu' : u ≤ b := update_le_iff.mpr ⟨h₂.le, fun j _ => le_rfl⟩
  have hv : a ≤ v := le_update_iff.mpr ⟨h₁.le, fun j _ => le_rfl⟩
  have hv' : v ≤ b := update_le_iff.mpr ⟨h₂.le, fun j _ => h j⟩
  have hu₀ : u i = c := by simp [u]
  have hv₀ : v i = c := by simp [v]
  refine ⟨hu, hu', hv, hv', ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ (union_subset (Icc_subset_Icc le_rfl hu') (Icc_subset_Icc hv le_rfl))
    intro x hx
    rcases le_total (x i) c with hxi | hxi
    · exact Or.inl ⟨hx.1, le_update_iff.mpr ⟨hxi, fun j _ => hx.2 j⟩⟩
    · exact Or.inr ⟨update_le_iff.mpr ⟨hxi, fun j _ => hx.1 j⟩, hx.2⟩
  · intro x hx
    have he : x i = c :=
      le_antisymm ((hx.1.2 i).trans_eq hu₀) (hv₀.symm.trans_le (hx.2.1 i))
    exact ⟨⟨i, h₁.trans_eq hu₀.symm, Or.inr (he.trans hu₀.symm)⟩,
      ⟨i, hv₀.trans_lt h₂, Or.inl (he.trans hv₀.symm)⟩⟩
  · rintro x ⟨hx, j, hj, he⟩
    by_cases hji : j = i
    · subst j
      have hxc := (hx.2 i).trans_eq hu₀
      exact ⟨i, h₁.trans_eq hu₀.symm, Or.inl (he.resolve_right (ne_of_lt (hxc.trans_lt h₂)))⟩
    · exact ⟨j, by simpa [Function.update_of_ne hji] using hj,
        by simpa [Function.update_of_ne hji] using he⟩
  · rintro x ⟨hx, j, hj, he⟩
    by_cases hji : j = i
    · subst j
      have hcx := hv₀.symm.trans_le (hx.1 i)
      exact ⟨i, hv₀.trans_lt h₂, Or.inr (he.resolve_left (ne_of_gt (h₁.trans_le hcx)))⟩
    · exact ⟨j, by simpa [Function.update_of_ne hji] using hj,
        by simpa [Function.update_of_ne hji] using he⟩

-- The subdivision argument.

-- On a closed set of data we retain boundary values and all points having
-- a uniform buffer. Adding a separator increases the protected region.
lemma buffered_fill {ι Y : Type} [Fintype ι] [TopologicalSpace Y] (L U : ι → ℝ)
    (hLU : L ≤ U) (δ : ℝ) (hδ : 0 < δ)
    (partialFill : ∀ a b : ι → ℝ, L ≤ a → b ≤ U → a ≤ b →
      ∀ s : Set (ι → ℝ), IsClosed s → s ⊆ Icc a b →
      s ⊆ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)} →
      ∀ f : (ι → ℝ) → Y, ContinuousOn f s → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f s)
    (A : Set (ι → ℝ)) (hA : IsClosed A) (f₀ : (ι → ℝ) → Y) (hf₀ : ContinuousOn f₀ A) :
    ∃ g, ContinuousOn g (Icc L U) ∧
      ∀ x ∈ Icc L U, closedBall x δ ⊆ A → g x = f₀ x := by
  classical
  let R := fun a b : ι → ℝ => {x : ι → ℝ | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
  let w := fun a b : ι → ℝ => ∑ j, ⌈(b j - a j) / δ⌉₊
  let P := fun a b : ι → ℝ => ∀ s : Set (ι → ℝ), IsClosed s →
    ∀ f : (ι → ℝ) → Y, ContinuousOn f s →
    ∃ g, ContinuousOn g (Icc a b) ∧
      ∀ x ∈ Icc a b, x ∈ s → (x ∈ R a b ∨ closedBall x δ ⊆ s) → g x = f x
  have step : ∀ k : ℕ, ∀ a b, L ≤ a → b ≤ U → a ≤ b → w a b = k → P a b := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b ha hb hab hw s hs f hf
      by_cases small : ∀ j, b j - a j ≤ δ
      · by_cases h : Icc a b ⊆ s
        · exact ⟨f, hf.mono h, fun _ _ _ _ => rfl⟩
        obtain ⟨g, cg, hg⟩ := partialFill a b ha hb hab (s ∩ Icc a b ∩ R a b)
          ((hs.inter isClosed_Icc).inter (coord_closed a b))
          (inter_subset_left.trans inter_subset_right) inter_subset_right f
          (hf.mono (inter_subset_left.trans inter_subset_left))
        refine ⟨g, cg, fun x hx hxs hx' => hg ⟨⟨hxs, hx⟩, hx'.resolve_right ?_⟩⟩
        exact fun hz => h fun y hy => hz (small_box a b x y hx hy hδ small)
      push Not at small
      obtain ⟨i, hi⟩ := small
      let c := a i + δ
      let u := Function.update b i c
      let v := Function.update a i c
      let T := Icc a u ∩ Icc v b
      obtain ⟨hau, hub, hav, hvb, cover, edge, carry₁, carry₂⟩ :=
        cut_geometry a b hab i c (by dsimp [c]; linarith) (by dsimp [c]; linarith)
      have ct : IsClosed T := isClosed_Icc.inter isClosed_Icc
      obtain ⟨m, cm, hm⟩ := partialFill a u ha (hub.trans hb) hau (s ∩ T)
        (hs.inter ct) (inter_subset_right.trans inter_subset_left)
        (fun _ hx => (edge hx.2).1) f (hf.mono inter_subset_left)
      obtain ⟨f', cf', hfs, _⟩ := paste_closed hs ct hf (cm.mono inter_subset_left) hm.symm
      obtain ⟨hw₁, hw₂⟩ := cut_weight a b i δ hδ hi
      obtain ⟨g, cg, eg⟩ := ih (w a u) (hw₁.trans_eq hw) a u ha (hub.trans hb) hau rfl
        (s ∪ T) (hs.union ct) f' cf'
      obtain ⟨r, cr, er⟩ := ih (w v b) (hw₂.trans_eq hw) v b (ha.trans hav) hb hvb rfl
        (s ∪ T) (hs.union ct) f' cf'
      have share : EqOn g r T := by
        intro x hx
        exact (eg x hx.1 (.inr hx) (.inl (edge hx).1)).trans
          (er x hx.2 (.inr hx) (.inl (edge hx).2)).symm
      obtain ⟨z, cz, ez₁, ez₂⟩ := paste_closed isClosed_Icc isClosed_Icc cg cr share
      refine ⟨z, cover.symm ▸ cz, ?_⟩
      intro x hx hxs hy
      rw [cover] at hx
      rcases hx with hl | hr
      · rw [ez₁ hl, eg x hl (.inl hxs) (hy.imp (fun h => carry₁ ⟨hl, h⟩)
          (fun h => h.trans subset_union_left)), hfs hxs]
      · rw [ez₂ hr, er x hr (.inl hxs) (hy.imp (fun h => carry₂ ⟨hr, h⟩)
          (fun h => h.trans subset_union_left)), hfs hxs]
  obtain ⟨g, cg, hg⟩ := step (w L U) L U le_rfl le_rfl hLU rfl A hA f₀ hf₀
  exact ⟨g, cg, fun x hx hy => hg x hx (hy (mem_closedBall_self hδ.le)) (Or.inr hy)⟩

-- Extension from a subset of the relative boundary by first filling each facet.

lemma fill_faces {ι Y : Type} [Fintype ι] [TopologicalSpace Y]
    (a b : ι → ℝ) (hab : a ≤ b)
    (lower : ∀ c d : ι → ℝ, c ≤ d →
      (Finset.univ.filter fun j => c j < d j).card <
        (Finset.univ.filter fun j => a j < b j).card →
      ∀ s : Set (ι → ℝ), IsClosed s → s ⊆ Icc c d →
      ∀ f : (ι → ℝ) → Y, ContinuousOn f s → ∃ g, ContinuousOn g (Icc c d) ∧ EqOn g f s)
    (whole : ∀ f : (ι → ℝ) → Y,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (s : Set (ι → ℝ)) (hs : IsClosed s) (hsb : s ⊆ Icc a b)
    (hr : s ⊆ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)})
    (f : (ι → ℝ) → Y) (hf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f s := by
  classical
  let J := Finset.univ.filter fun i => a i < b i
  let face := fun i r => Icc (Function.update a i r) (Function.update b i r)
  have addFace (i : ι) (hi : i ∈ J) (r : ℝ) (hr₁ : a i ≤ r) (hr₂ : r ≤ b i)
      (t : Set (ι → ℝ)) (ht : IsClosed t) (v : (ι → ℝ) → Y) (cv : ContinuousOn v t) :
      ∃ g, ContinuousOn g (t ∪ face i r) ∧ EqOn g v t := by
    have h₁ : a ≤ Function.update a i r := le_update_iff.mpr ⟨hr₁, fun j _ => le_rfl⟩
    have h₂ : Function.update b i r ≤ b := update_le_iff.mpr ⟨hr₂, fun j _ => le_rfl⟩
    have h₃ : Function.update a i r ≤ Function.update b i r := by
      intro j
      by_cases he : j = i
      · simp [he]
      · simpa [Function.update_of_ne he] using hab j
    have hd := axes_lt a b _ _ h₁ h₂ i (Finset.mem_filter.mp hi).2 (by simp)
    obtain ⟨g, cg, hg⟩ := lower _ _ h₃ hd (t ∩ face i r)
      (ht.inter isClosed_Icc) inter_subset_right v (cv.mono inter_subset_left)
    obtain ⟨w, cw, hw, _⟩ := paste_closed ht isClosed_Icc cv cg hg.symm
    exact ⟨w, cw, hw⟩
  have stage (I : Finset ι) (hi : I ⊆ J) :
      ∃ (t : Set (ι → ℝ)) (v : (ι → ℝ) → Y), IsClosed t ∧ s ⊆ t ∧
        ContinuousOn v t ∧ EqOn v f s ∧
        ∀ i ∈ I, face i (a i) ⊆ t ∧ face i (b i) ⊆ t := by
    induction I using Finset.induction_on with
    | empty => exact ⟨s, f, hs, Subset.rfl, hf, fun _ _ => rfl, by simp⟩
    | @insert i I _ ih =>
      obtain ⟨hi', hI⟩ := Finset.insert_subset_iff.mp hi
      obtain ⟨t, v, ht, hst, cv, hv, hfaces⟩ := ih hI
      obtain ⟨w, cw, hw⟩ := addFace i hi' (a i) le_rfl (hab i) t ht v cv
      obtain ⟨z, cz, hz⟩ := addFace i hi' (b i) (hab i) le_rfl _
        (ht.union isClosed_Icc) w cw
      refine ⟨_, z, (ht.union isClosed_Icc).union isClosed_Icc,
        hst.trans (subset_union_left.trans subset_union_left), cz,
        (hz.mono (hst.trans subset_union_left)).trans ((hw.mono hst).trans hv), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact ⟨subset_union_right.trans subset_union_left, subset_union_right⟩
      · exact ⟨(hfaces j hj').1.trans (subset_union_left.trans subset_union_left),
          (hfaces j hj').2.trans (subset_union_left.trans subset_union_left)⟩
  obtain ⟨t, v, _, _, cv, hv, hfaces⟩ := stage J (Finset.Subset.refl _)
  have memFace (x : ι → ℝ) (hx : x ∈ Icc a b) (i : ι) :
      x ∈ face i (x i) :=
    ⟨update_le_iff.mpr ⟨le_rfl, fun j _ => hx.1 j⟩, le_update_iff.mpr ⟨le_rfl, fun j _ => hx.2 j⟩⟩
  obtain ⟨g, cg, eg⟩ := whole v (cv.mono (by
    rintro x ⟨hx, i, hi, he⟩
    have hi' : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hm := memFace x hx i
    rcases he with he | he
    · rw [he] at hm
      exact (hfaces i hi').1 hm
    · rw [he] at hm
      exact (hfaces i hi').2 hm))
  exact ⟨g, cg, (eg.mono (subset_inter hsb hr)).trans hv⟩

-- Extension over boxes and then the whole coordinate space.

lemma fill_closed {ι Y E : Type} [Fintype ι] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (whole : ∀ a b : ι → ℝ, a ≤ b → ∀ f : (ι → ℝ) → Y,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (a b : ι → ℝ) (hab : a ≤ b)
    (s : Set (ι → ℝ)) (hs : IsClosed s) (hsb : s ⊆ Icc a b)
    (f : (ι → ℝ) → Y) (hf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f s := by
  let dim := fun l r : ι → ℝ => (Finset.univ.filter fun j => l j < r j).card
  suffices step : ∀ k : ℕ, ∀ l r : ι → ℝ, l ≤ r → dim l r = k →
      ∀ A : Set (ι → ℝ), IsClosed A → A ⊆ Icc l r →
      ∀ v : (ι → ℝ) → Y, ContinuousOn v A → ∃ g, ContinuousOn g (Icc l r) ∧ EqOn g v A from
    step _ a b hab rfl s hs hsb f hf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l r hlr he A hA hAr v cv
    have hk : IsCompact A := isCompact_Icc.of_isClosed_subset hA hAr
    obtain ⟨u, w, hu, hin, cw, ew⟩ := extend_near (E := E) A hk v cv
    obtain ⟨δ, hδ, hbuf⟩ := hk.exists_cthickening_subset_open isOpen_interior hin
    have hboxes : ∀ x y : ι → ℝ, l ≤ x → y ≤ r → x ≤ y →
        ∀ t : Set (ι → ℝ), IsClosed t → t ⊆ Icc x y →
        t ⊆ {z | ∃ i, x i < y i ∧ (z i = x i ∨ z i = y i)} →
        ∀ q : (ι → ℝ) → Y, ContinuousOn q t → ∃ g, ContinuousOn g (Icc x y) ∧ EqOn g q t := by
      intro x y hl hr hxy
      apply fill_faces x y hxy _ (whole x y hxy)
      intro c d hcd hlt
      have hdim : dim x y ≤ k :=
        (Finset.card_le_card (axes_mono l r x y hl hr)).trans_eq he
      exact ih _ (lt_of_lt_of_le hlt hdim) c d hcd rfl
    obtain ⟨g, cg, eg⟩ := buffered_fill l r hlr δ hδ hboxes u hu w cw
    exact ⟨g, cg, fun x hx => (eg x (hAr hx)
      ((closedBall_subset_cthickening hx δ).trans (hbuf.trans interior_subset))).trans (ew hx)⟩

lemma fill_compact {ι Y E : Type} [Fintype ι] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (whole : ∀ a b : ι → ℝ, a ≤ b → ∀ f : (ι → ℝ) → Y,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (K : Set (ι → ℝ)) (hk : IsCompact K) (f : (ι → ℝ) → Y) (hf : ContinuousOn f K) :
    ∃ g, Continuous g ∧ EqOn g f K := by
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall 0
  let R := max r 0
  have hr₀ : 0 ≤ R := le_max_right _ _
  let a := fun _ : ι => -R
  let b := fun _ : ι => R
  have hab : a ≤ b := fun _ => neg_le_self hr₀
  have hK : K ⊆ Icc a b := by
    intro x hx
    have hd := (dist_pi_le_iff hr₀).mp ((mem_closedBall.mp (hr hx)).trans (le_max_left _ _))
    have he (i : ι) : -R ≤ x i ∧ x i ≤ R := by
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] using hd i
    exact ⟨fun i => (he i).1, fun i => (he i).2⟩
  obtain ⟨g, cg, eg⟩ := fill_closed (E := E) whole a b hab K hk.isClosed hK f hf
  let p := fun x : ι → ℝ => fun i => max (a i) (min (b i) (x i))
  have cp : Continuous p := by unfold p; fun_prop
  have hp (x : ι → ℝ) : p x ∈ Icc a b :=
    ⟨fun i => le_max_left _ _, fun i => max_le (hab i) (min_le_left _ _)⟩
  refine ⟨g ∘ p, cg.comp_continuous cp hp, ?_⟩
  intro x hx
  have hx' := hK hx
  have pe : p x = x := by
    ext i
    exact (congrArg (max (a i)) (min_eq_right (hx'.2 i))).trans (max_eq_right (hx'.1 i))
  exact (congrArg g pe).trans (eg hx)

-- Pasting extensions over compact pieces and an exhaustion.

lemma transfer_patch {X D Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace D] [T2Space D] [TopologicalSpace Y] [Nonempty Y]
    (he : ∀ K : Set D, IsCompact K → ∀ f : D → Y, ContinuousOn f K →
      ∃ g, Continuous g ∧ EqOn g f K)
    (W : Set X) (hw : IsCompact W) (q : X → D)
    (cq : ContinuousOn q W) (iq : InjOn q W)
    (s : Set X) (hs : IsClosed s) (f : X → Y) (cf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (s ∪ W) ∧ EqOn g f s := by
  classical
  let T := s ∩ W
  have : CompactSpace T := isCompact_iff_compactSpace.mp (hw.inter_left hs)
  let e := T.domRestrict q
  have ce : Continuous e :=
    continuousOn_iff_continuous_domRestrict.mp (cq.mono inter_subset_right)
  have ie : Function.Injective e :=
    fun x y h => Subtype.ext (iq x.property.2 y.property.2 h)
  have emb := ce.isClosedEmbedding ie
  let F := Function.extend e (T.domRestrict f) (fun _ => Classical.arbitrary Y)
  have fe : F ∘ e = T.domRestrict f := funext (ie.extend_apply (T.domRestrict f) (fun _ => Classical.arbitrary Y))
  have cF : ContinuousOn F (range e) := by
    rw [← Set.image_univ, emb.isEmbedding.isInducing.continuousOn_image_iff, fe, continuousOn_univ]
    exact continuousOn_iff_continuous_domRestrict.mp (cf.mono inter_subset_left)
  obtain ⟨g, cg, eg⟩ := he _ (isCompact_range ce) _ cF
  have eq : EqOn f (g ∘ q) (s ∩ W) := by
    intro x hx
    let t : T := ⟨x, hx⟩
    exact ((eg (show e t ∈ range e from ⟨t, rfl⟩)).trans (congrFun fe t)).symm
  obtain ⟨v, cv, ev, _⟩ := paste_closed hs hw.isClosed cf (cg.comp_continuousOn cq) eq
  exact ⟨v, cv, ev⟩

lemma cover_patches {X D Y : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    [TopologicalSpace D] [T2Space D] [TopologicalSpace Y] [Nonempty Y]
    (he : ∀ K : Set D, IsCompact K → ∀ f : D → Y, ContinuousOn f K →
      ∃ g, Continuous g ∧ EqOn g f K)
    (charts : ∀ x : X, ∃ u ∈ 𝓝 x, ∃ q : X → D, ContinuousOn q u ∧ InjOn q u)
    (K : Set X) (hk : IsCompact K) (s : Set X) (hs : IsClosed s)
    (f : X → Y) (cf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (s ∪ K) ∧ EqOn g f s := by
  let P := fun A : Set X => ∀ t : Set X, IsClosed t → ∀ v : X → Y, ContinuousOn v t →
    ∃ (w : Set X) (g : X → Y), IsClosed w ∧ t ⊆ w ∧ A ⊆ w ∧ ContinuousOn g w ∧ EqOn g v t
  have p : P K := by
    refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro t ht v cv
      exact ⟨t, v, ht, Subset.rfl, empty_subset _, cv, fun _ _ => rfl⟩
    · intro A B hab hB t ht v cv
      obtain ⟨w, g, hw, htw, hbw, cg, eg⟩ := hB t ht v cv
      exact ⟨w, g, hw, htw, hab.trans hbw, cg, eg⟩
    · intro A B hA hB t ht v cv
      obtain ⟨u, z, hu, htu, hau, cz, ez⟩ := hA t ht v cv
      obtain ⟨w, g, hw, huw, hbw, cg, eg⟩ := hB u hu z cz
      exact ⟨w, g, hw, htu.trans huw, union_subset (hau.trans huw) hbw, cg,
        (eg.mono htu).trans ez⟩
    · intro x _
      obtain ⟨u, hux, q, cq, iq⟩ := charts x
      obtain ⟨b, hbx, hb, hbu⟩ := exists_mem_nhds_isClosed_subset hux
      refine ⟨K ∩ b, inter_mem_nhdsWithin _ hbx, ?_⟩
      intro t ht v cv
      have hsub : K ∩ b ⊆ u := inter_subset_right.trans hbu
      obtain ⟨g, cg, eg⟩ := transfer_patch he _ (hk.inter_right hb) q
        (cq.mono hsub) (iq.mono hsub) t ht v cv
      exact ⟨t ∪ (K ∩ b), g, ht.union (hk.isClosed.inter hb),
        subset_union_left, subset_union_right, cg, eg⟩
  obtain ⟨w, g, _, hsw, hkw, cg, eg⟩ := p s hs f cf
  exact ⟨g, cg.mono (union_subset hsw hkw), eg⟩

-- General position in a chart, relative to prescribed compact data.

-- A small translation of a smooth approximation has no zeros. Turn on
-- the perturbation only where the original norm may be small.
lemma avoid_zero {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ D < Module.finrank ℝ E) (K : Set D) (hk : IsCompact K)
    (f : D → E) (cf : Continuous f) (hf : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : D → E, Continuous g ∧ (∀ x, g x ≠ 0) ∧ EqOn g f K := by
  have h0 : (0 : E) ∉ f '' K := by
    rintro ⟨x, hx, he⟩
    exact hf x hx he
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp
    ((hk.image cf).isClosed.isOpen_compl.mem_nhds h0)
  have hr' : 0 < r/4 := by linarith
  obtain ⟨v, cv, hv, _⟩ := cf.exists_contDiff_approx 1 (ε := fun _ => r/4)
    continuous_const (fun _ => hr')
  have hdense := ContDiff.dense_compl_range_of_finrank_lt_finrank
    (show ContDiff ℝ 1 v from cv) hd
  obtain ⟨z, hz, hzn⟩ := hdense.exists_dist_lt 0 hr'
  rw [dist_zero_left] at hzn
  have hdisj : Disjoint K {x | ‖f x‖ ≤ r/2} := by
    refine Set.disjoint_left.mpr fun x hx he => ?_
    change ‖f x‖ ≤ r/2 at he
    exact hrK (show f x ∈ ball 0 r by rw [mem_ball, dist_zero_right]; linarith)
      ⟨x, hx, rfl⟩
  obtain ⟨u, u₀, u₁, hu⟩ := exists_continuous_zero_one_of_isClosed hk.isClosed
    (isClosed_le cf.norm continuous_const) hdisj
  let d := fun x => v x - f x - z
  refine ⟨fun x => f x + u x • d x, cf.add (u.continuous.smul
    ((cv.continuous.sub cf).sub continuous_const)), ?_, ?_⟩
  · intro x he
    change f x + u x • d x = 0 at he
    by_cases h : ‖f x‖ ≤ r/2
    · have hx : u x = 1 := u₁ h
      rw [hx, one_smul] at he
      apply hz
      refine ⟨x, sub_eq_zero.mp ?_⟩
      dsimp [d] at he
      rwa [show v x - z = f x + (v x - f x - z) by abel]
    · have h₁ := hv x
      rw [dist_eq_norm] at h₁
      have hd' : ‖d x‖ < r/2 :=
        (norm_sub_le (v x - f x) z).trans_lt (by linarith)
      have he' : f x = -(u x • d x) := eq_neg_of_add_eq_zero_left he
      apply h
      calc
        ‖f x‖ = ‖u x‖ * ‖d x‖ := by rw [he', norm_neg, norm_smul]
        _ ≤ 1 * ‖d x‖ := mul_le_mul_of_nonneg_right
          (by rw [Real.norm_of_nonneg (hu x).1]; exact (hu x).2) (norm_nonneg _)
        _ ≤ r/2 := by rw [one_mul]; exact hd'.le
  · intro x hx
    have hu' : u x = 0 := u₀ hx
    change f x + u x • d x = f x
    rw [hu', zero_smul, add_zero]

lemma zero_free_extension {X D E : Type} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < Module.finrank ℝ E)
    (K : Set X) (hk : IsCompact K) (f : X → E) (cf : ContinuousOn f K)
    (hf : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : X → E, Continuous g ∧ (∀ x, g x ≠ 0) ∧ EqOn g f K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let e := K.domRestrict q
  have ce : Continuous e := cq.comp continuous_subtype_val
  let v : C(K, E) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp cf⟩
  obtain ⟨F, hF⟩ := v.exists_extension' (ce.isClosedEmbedding
    (show Function.Injective e from fun _ _ h => Subtype.ext (iq h)))
  have he (x : X) (hx : x ∈ K) : F (q x) = f x := congrFun hF ⟨x,hx⟩
  obtain ⟨G, cG, nz, eG⟩ := avoid_zero hd _ (hk.image cq) F F.continuous (by
    rintro _ ⟨x, hx, rfl⟩
    rw [he x hx]
    exact hf x hx)
  exact ⟨G ∘ q, cG.comp cq, fun x => nz (q x),
    fun x hx => (eG (mem_image_of_mem q hx)).trans (he x hx)⟩

-- Low-dimensional extension into a homotopy sphere.

lemma sphere_extension {X D E : Type} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < Module.finrank ℝ E)
    (K : Set X) (hk : IsCompact K) (f : X → sphere (0 : E) 1) (cf : ContinuousOn f K) :
    ∃ g, Continuous g ∧ EqOn g f K := by
  have hu (x : X) : ‖(f x).val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using (f x).property
  obtain ⟨v, cv, nz, ev⟩ := zero_free_extension q cq iq hd K hk
    (fun x => (f x).val) (continuous_subtype_val.comp_continuousOn cf) (by
      intro x _ h
      have he := hu x
      rw [h, norm_zero] at he
      exact zero_ne_one he)
  have cn : Continuous (fun x => NormedSpace.normalize (v x)) :=
    (cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv
  have hmem (x : X) : NormedSpace.normalize (v x) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize (nz x)
  refine ⟨_, cn.subtype_mk hmem, ?_⟩
  intro x hx
  apply Subtype.ext
  change NormedSpace.normalize (v x) = (f x).val
  rw [ev hx]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (hu x)

-- Preserve the prescribed data when pulling an extension back along a
-- homotopy equivalence. A neighborhood of the cylinder contains a full
-- cylinder above a smaller neighborhood of its compact base.
lemma pull_extension {X Y Z E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (e : Y ≃ₕ Z) (K : Set X) (hk : IsCompact K) (f : X → Y) (cf : ContinuousOn f K)
    (g : X → Z) (cg : Continuous g) (eg : EqOn g (e ∘ f) K) :
    ∃ v, Continuous v ∧ EqOn v f K := by
  obtain ⟨H⟩ := e.left_inv
  let A := ({0} : Set unitInterval) ×ˢ (univ : Set X)
  let B := (univ : Set unitInterval) ×ˢ K
  have ca : IsClosed A := isClosed_singleton.prod isClosed_univ
  have cb : IsClosed B := isClosed_univ.prod hk.isClosed
  let v := fun z : unitInterval × X => e.invFun (g z.2)
  let w := fun z : unitInterval × X => H (z.1, f z.2)
  have cv : Continuous v := e.invFun.continuous.comp (cg.comp continuous_snd)
  have cw : ContinuousOn w B := H.continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (cf.comp continuous_snd.continuousOn (fun _ h => h.2)))
  have vw : EqOn v w (A ∩ B) := by
    rintro ⟨t,x⟩ ⟨⟨ht,_⟩, _, hx⟩
    change t = 0 at ht
    change e.invFun (g x) = H (t, f x)
    rw [ht, H.apply_zero, eg hx]
    rfl
  obtain ⟨j, cj, ej₁, ej₂⟩ := paste_closed ca cb cv.continuousOn cw vw
  obtain ⟨u, h, _, hA, ch, eh⟩ := extend_near (E := E) _
    ((ca.union cb).isCompact) j cj
  obtain ⟨a,b,_,hb,ha',hb',hu⟩ := generalized_tube_lemma
    (isCompact_univ (X := unitInterval)) hk isOpen_interior (subset_union_right.trans hA)
  obtain ⟨p, ep₀, ep₁, hp⟩ := exists_continuous_zero_one_of_isClosed hb.isClosed_compl hk.isClosed
    (Set.disjoint_left.mpr fun _ hnot hx => hnot (hb' hx))
  let t := fun x => (⟨p x, hp x⟩ : unitInterval)
  let l := fun x => (t x, x)
  have cl : Continuous l := (p.continuous.subtype_mk hp).prodMk continuous_id
  have hl (x : X) : l x ∈ u := by
    by_cases hx : x ∈ b
    · exact interior_subset (hu ⟨ha' (mem_univ _), hx⟩)
    · have he : t x = 0 := Subtype.ext (ep₀ hx)
      exact interior_subset (hA (Or.inl ⟨he, mem_univ _⟩))
  refine ⟨h ∘ l, ch.comp_continuous cl hl, ?_⟩
  intro x hx
  have he : t x = 1 := Subtype.ext (ep₁ hx)
  have hm : l x ∈ B := ⟨mem_univ _, hx⟩
  refine (eh (Or.inr hm)).trans ((ej₂ hm).trans ?_)
  change H (t x, f x) = f x
  rw [he, H.apply_one]
  rfl

-- Removing a point while fixing a compact set of prescribed data.

lemma avoid_point {X D E M : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < Module.finrank ℝ E)
    (p : M) (K : Set X) (hk : IsCompact K) (f : X → M)
    (cf : Continuous f) (hf : ∀ x ∈ K, f x ≠ p) :
    ∃ g : X → M, Continuous g ∧ (∀ x, g x ≠ p) ∧ EqOn g f K := by
  obtain ⟨χ, hχ, h₀⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart
      E p
  have hs : f ⁻¹' {p} ⊆ (f ⁻¹' range χ) ∩ Kᶜ := by
    intro x hx
    change f x = p at hx
    exact ⟨⟨0, h₀.trans hx.symm⟩, fun h => hf x h hx⟩
  obtain ⟨W, hw, hzw, hwc⟩ := normal_exists_closure_subset
    (isClosed_singleton.preimage cf)
    ((hχ.isOpen_range.preimage cf).inter hk.isClosed.isOpen_compl) hs
  let A := Wᶜ ∩ closure W
  let e := hχ.toOpenPartialHomeomorph χ
  have hmap : MapsTo f A e.target := by
    rw [show e.target = range χ from hχ.toOpenPartialHomeomorph_target χ]
    exact fun _ h => (hwc h.2).1
  have cr : ContinuousOn (e.symm ∘ f) A :=
    e.continuousOn_symm.comp cf.continuousOn hmap
  have nz (x : X) (hx : x ∈ A) : (e.symm ∘ f) x ≠ 0 := by
    intro he
    have eq : f x = p := (e.right_inv (hmap hx)).symm.trans ((congrArg χ he).trans h₀)
    exact hx.1 (hzw eq)
  have ca : IsCompact A := (hw.isClosed_compl.inter isClosed_closure).isCompact
  obtain ⟨v, cv, nv, ev⟩ := zero_free_extension q cq iq hd A ca _ cr nz
  have ee : EqOn f (χ ∘ v) A := by
    intro x hx
    exact (e.right_inv (hmap hx)).symm.trans (congrArg χ (ev hx).symm)
  obtain ⟨g, cg, eg₁, eg₂⟩ := paste_closed hw.isClosed_compl isClosed_closure
    cf.continuousOn (hχ.continuous.comp cv).continuousOn ee
  have hh : Wᶜ ∪ closure W = univ := eq_univ_of_forall fun x =>
    or_iff_not_imp_left.mpr fun hx => subset_closure (not_not.mp hx)
  rw [hh, continuousOn_univ] at cg
  refine ⟨g, cg, ?_, eg₁.mono ?_⟩
  · intro x he
    by_cases hx : x ∈ W
    · have hv : χ (v x) = χ 0 := (eg₂ (subset_closure hx)).symm.trans (he.trans h₀.symm)
      exact nv x (hχ.injective hv)
    · exact hx (hzw ((eg₁ hx).symm.trans he))
  · exact fun _ hx hxw => (hwc (subset_closure hxw)).2 hx

-- Unconditional filling in dimensions strictly below the manifold dimension.

lemma extend_low {X D M : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (n : ℕ) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < n)
    (p : M) (K : Set X) (hk : IsCompact K) (f : X → ↥(({p} : Set M)ᶜ))
    (cf : ContinuousOn f K) :
    ∃ g, Continuous g ∧ EqOn g f K := by
  have : TietzeExtension.{0,0} (EuclideanSpace ℝ (Fin n)) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have : TietzeExtension.{0,0} (EuclideanSpace ℝ (Fin (n+1))) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin (n+1)) ℝ).toHomeomorph
  let j := fun x => (f x).val
  have cj : ContinuousOn j K := continuous_subtype_val.comp_continuousOn cf
  obtain ⟨v, cv, ev⟩ := sphere_extension q cq iq
    (E := EuclideanSpace ℝ (Fin (n+1))) (by rw [finrank_euclideanSpace_fin]; omega)
    K hk (e ∘ j) (e.continuous.comp_continuousOn cj)
  obtain ⟨w, cw, ew⟩ := pull_extension (E := EuclideanSpace ℝ (Fin n)) e K hk j cj v cv ev
  obtain ⟨g, cg, ng, eg⟩ := avoid_point q cq iq
    (E := EuclideanSpace ℝ (Fin n)) (by rwa [finrank_euclideanSpace_fin])
    p K hk w cw (fun x hx => by rw [ew hx]; exact (f x).property)
  have hg (x : X) : g x ∈ ({p} : Set M)ᶜ := ng x
  exact ⟨_, cg.subtype_mk hg, fun x hx => Subtype.ext ((eg hx).trans (ew hx))⟩

lemma extend_low_box {ι M : Type} [Fintype ι] (n : ℕ) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) (p : M)
    (a b : ι → ℝ) (hd : (Finset.univ.filter fun i => a i < b i).card < n)
    (K : Set (ι → ℝ)) (hk : IsClosed K) (hK : K ⊆ Icc a b)
    (f : (ι → ℝ) → ↥(({p} : Set M)ᶜ)) (cf : ContinuousOn f K) :
    ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f K := by
  classical
  let J := Finset.univ.filter fun i => a i < b i
  let q := fun x : Icc a b => fun i : J => x.val i.val
  have cq : Continuous q := continuous_pi fun i =>
    (continuous_apply i.val).comp continuous_subtype_val
  have iq : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    ext i
    by_cases hi : a i < b i
    · exact congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    · exact le_antisymm ((x.property.2 i).trans ((not_lt.mp hi).trans (y.property.1 i)))
        ((y.property.2 i).trans ((not_lt.mp hi).trans (x.property.1 i)))
  have hj : Module.finrank ℝ (J → ℝ) < n := by
    rw [Module.finrank_pi, Fintype.card_coe]
    exact hd
  let v : Icc a b → ι → ℝ := Subtype.val
  obtain ⟨r, cr, er⟩ := extend_low n e q cq iq hj p (v ⁻¹' K)
    (hk.preimage continuous_subtype_val).isCompact (f ∘ v)
    (cf.comp continuous_subtype_val.continuousOn (fun _ h => h))
  let g := Function.extend v r f
  have hg (x : Icc a b) : g (v x) = r x := Subtype.val_injective.extend_apply r f x
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr (cr.congr (fun x => (hg x).symm)), ?_⟩
  intro x hx
  exact (hg ⟨x, hK hx⟩).trans (er (show (⟨x,hK hx⟩ : Icc a b) ∈ v ⁻¹' K from hx))

-- Extending into the puncture, using only the top-dimensional obstruction.

lemma extend_manifold (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (p : M) [Nonempty ↥(({p} : Set M)ᶜ)]
    (top : ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
      ∀ f : (Fin n → ℝ) → ↥(({p} : Set M)ᶜ),
      let B := Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (A : Set M) (ha : IsClosed A) (f : M → ↥(({p} : Set M)ᶜ)) (cf : ContinuousOn f A) :
    ∃ g, Continuous g ∧ EqOn g f A := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let U : TopologicalSpace.Opens M := ⟨({p} : Set M)ᶜ, isClosed_singleton.isOpen_compl⟩
  have : TietzeExtension.{0,0} E :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have full : ∀ a b : Fin n → ℝ, a ≤ b → ∀ v : (Fin n → ℝ) → U,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn v B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g v B := by
    intro a b _ v
    dsimp only
    by_cases h : ∀ i, a i < b i
    · simpa only [h, true_and] using! top a b h v
    · have hd : (Finset.univ.filter fun i => a i < b i).card < n := by
        apply lt_of_lt_of_eq _ (show (Finset.univ : Finset (Fin n)).card = n by simp)
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun he => h fun i => ?_⟩
        exact (Finset.mem_filter.mp (he (Finset.mem_univ i))).2
      intro cv
      exact extend_low_box n e p a b hd _ (isClosed_Icc.inter (coord_closed a b))
        inter_subset_left v cv
  have charts : ∀ x : M, ∃ u ∈ 𝓝 x, ∃ q : M → (Fin n → ℝ), ContinuousOn q u ∧ InjOn q u := by
    intro x
    let c := chartAt E x
    let L := EuclideanSpace.equiv (Fin n) ℝ
    exact ⟨c.source, c.open_source.mem_nhds (mem_chart_source _ x), L ∘ c,
      L.continuous.comp_continuousOn c.continuousOn,
      fun _ ha' _ hb' h => c.injOn ha' hb' (L.injective h)⟩
  obtain ⟨g, cg, hg⟩ := cover_patches (fill_compact (E := E) full) charts
    univ isCompact_univ A ha f cf
  rw [union_univ, continuousOn_univ] at cg
  exact ⟨g, cg, hg⟩

-- The cone on the unit sphere and full-dimensional boxes.

lemma cone_fill {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [ProperSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : ContinuousOn f (sphere 0 1))
    (hnull : ∀ v : C(sphere (0 : E) 1,Y), v.Nullhomotopic) :
    ∃ g, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  classical
  let S := sphere (0 : E) 1
  let D := closedBall (0 : E) 1
  let v : C(S,Y) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨y, hy⟩ := hnull v
  obtain ⟨H⟩ := hy.symm
  have hu (x : S) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hn (t : unitInterval) (x : S) : ‖t.val • x.val‖ = t.val := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1, hu, mul_one]
  let q : C(unitInterval × S, D) :=
    ⟨fun z => ⟨z.1.val • z.2.val, mem_closedBall_zero_iff.mpr
      ((hn _ _).trans_le z.1.property.2)⟩, by fun_prop⟩
  have sur : Function.Surjective q := by
    intro z
    by_cases hz : z.val = 0
    · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
      refine ⟨(0,⟨x,hx⟩), Subtype.ext ?_⟩
      change (0 : ℝ) • x = z.val
      rw [zero_smul,hz]
    · exact ⟨(⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩,
        ⟨NormedSpace.normalize z.val, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩),
        Subtype.ext (NormedSpace.norm_smul_normalize _)⟩
  have hq : IsQuotientMap q := .of_surjective_continuous sur q.continuous
  have factors : Function.FactorsThrough H.toContinuousMap q := by
    rintro ⟨t,x⟩ ⟨s,z⟩ h
    have e : t.val • x.val = s.val • z.val := congrArg Subtype.val h
    have e' := congrArg norm e
    rw [hn, hn] at e'
    have eq : t = s := Subtype.ext e'
    subst s
    by_cases ht : t.val = 0
    · have he : t = 0 := Subtype.ext ht
      change H (t,x) = H (t,z)
      rw [he, H.apply_zero, H.apply_zero]
      rfl
    · have hz : x = z := Subtype.ext ((smul_right_inj ht).mp e)
      rw [hz]
  let w := hq.lift H.toContinuousMap factors
  let g := Function.extend (Subtype.val : D → E) w f
  have hg (x : D) : g x.val = w x := Subtype.val_injective.extend_apply w f x
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr
    (w.continuous.congr (fun x => (hg x).symm)), ?_⟩
  intro x hx
  let z : S := ⟨x,hx⟩
  have he : g (q (1,z)).val = f x := (hg _).trans
    ((DFunLike.congr_fun (hq.lift_comp H.toContinuousMap factors) (1,z)).trans (H.apply_one z))
  change g ((1 : ℝ) • x) = f x at he
  rwa [one_smul] at he

lemma coordinate_frontier {ι : Type} [Fintype ι] (a b : ι → ℝ) (h : ∀ i, a i < b i) :
    (interior (Icc a b)).Nonempty ∧
      frontier (Icc a b) = Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i} := by
  have hi : interior (Icc a b) = {x | ∀ i, a i < x i ∧ x i < b i} := by
    rw [← pi_univ_Icc, interior_pi_set (finite_univ)]
    ext; simp [mem_pi, interior_Icc]
  constructor
  · rw [hi]
    exact ⟨fun i => (a i + b i)/2, fun i => by dsimp; constructor <;> linarith [h i]⟩
  · rw [← closure_sdiff_interior, isClosed_Icc.closure_eq, hi]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨hx, ?_⟩
      by_contra! hh
      exact hx' (fun i => ⟨lt_of_le_of_ne (hx.1 i) (hh i).1.symm, lt_of_le_of_ne (hx.2 i) (hh i).2⟩)
    · rintro ⟨hx, i, he⟩
      exact ⟨hx, fun hh => he.elim (ne_of_gt (hh i).1) (ne_of_lt (hh i).2)⟩

-- Transfer from maps on the sphere to the top-dimensional box problem.

lemma box_sphere (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    ∃ L : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n),
      L '' Icc a b = closedBall 0 1 ∧
      L '' (Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i}) = sphere 0 1 := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let h := e.toHomeomorph
  obtain ⟨hi, hf⟩ := coordinate_frontier a b hab
  have hc : Convex ℝ (h '' Icc a b) := (convex_Icc a b).linear_image e.toLinearEquiv.toLinearMap
  have hn : (interior (h '' Icc a b)).Nonempty := by
    rw [← h.image_interior]
    exact hi.image _
  have hk := (isCompact_Icc (a := a) (b := b)).image h.continuous
  obtain ⟨v, _, h₁, h₂⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hk.isBounded
  refine ⟨h.trans v, ?_, ?_⟩
  · rw [hk.isClosed.closure_eq] at h₁
    exact (image_image v h _).symm.trans h₁
  · rw [← hf]
    exact (image_image v h _).symm.trans (by rw [h.image_frontier]; exact h₂)

lemma top_fill (n : ℕ) [NeZero n] {Y : Type} [TopologicalSpace Y]
    (hnull : ∀ v : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,Y), v.Nullhomotopic)
    (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) (f : (Fin n → ℝ) → Y) :
    let B := Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i}
    ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B := by
  intro B cf
  obtain ⟨L, hd, hs⟩ := box_sphere n a b hab
  have hm : MapsTo L.symm (sphere 0 1) B := by
    rw [← hs]
    rintro _ ⟨x, hx, rfl⟩
    rwa [L.symm_apply_apply]
  obtain ⟨g, cg, eg⟩ := cone_fill (f ∘ L.symm)
    (cf.comp L.symm.continuous.continuousOn hm) hnull
  refine ⟨g ∘ L, cg.comp L.continuous.continuousOn ?_, ?_⟩
  · intro x hx
    rw [← hd]
    exact mem_image_of_mem L hx
  · intro x hx
    have h : L x ∈ sphere 0 1 := by rw [← hs]; exact mem_image_of_mem L hx
    exact (eg h).trans (congrArg f (L.symm_apply_apply x))

-- A regular value on one Euclidean chart.

lemma small_regular_value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : ContDiff ℝ 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z : E, ‖z‖ < ε ∧ ∀ x, f x = z → (fderiv ℝ f x).det ≠ 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let S := {x | (fderiv ℝ f x).det = 0}
  have hμ : (Measure.addHaar : Measure E) (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (f' := fderiv ℝ f)
      (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ h => h)
  have hball : ¬ball (0 : E) ε ⊆ f '' S := by
    intro h
    exact (IsOpen.measure_pos Measure.addHaar isOpen_ball
      (nonempty_ball.mpr hε)).ne' (measure_mono_null h hμ)
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hball
  rw [mem_ball, dist_zero_right] at hz
  exact ⟨z, hz, fun x he hn => hz' ⟨x, hn, he⟩⟩

lemma finite_regular_fiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : ContDiff ℝ 1 f)
    (z : E) (hz : ∀ x, f x = z → (fderiv ℝ f x).det ≠ 0)
    (K : Set E) (hk : IsCompact K) :
    (K ∩ f ⁻¹' {z}).Finite := by
  have hc := hk.inter_right ((isClosed_singleton (x := z)).preimage hf.continuous)
  refine hc.induction_on (p := fun s => s.Finite) finite_empty
    (fun _ _ h hfin => hfin.subset h) (fun _ _ => Set.Finite.union) ?_
  intro x hx
  let L := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero (hz x hx.2)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (L : E →L[ℝ] E) x := hf.hasStrictFDerivAt one_ne_zero
  let e := hs.toOpenPartialHomeomorph f
  refine ⟨_, inter_mem_nhdsWithin _ (e.open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source), Set.Subsingleton.finite ?_⟩
  intro a ha b hb
  exact e.injOn ha.2 hb.2 ((show f a = z from ha.1.2).trans (show f b = z from hb.1.2).symm)

lemma approximate_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → E, Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      ∀ K : Set E, IsCompact K → (K ∩ g ⁻¹' {0}).Finite := by
  obtain ⟨v, hv, hv', _⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => ε/2)
    continuous_const (fun _ => half_pos hε)
  obtain ⟨z, hz, hr⟩ := small_regular_value v hv _ (half_pos hε)
  refine ⟨fun x => v x - z, hv.continuous.sub continuous_const, ?_, ?_⟩
  · intro x
    have hh := hv' x
    rw [dist_eq_norm] at hh
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · intro K hk
    apply (finite_regular_fiber v hv z hr K hk).subset
    exact fun _ h => ⟨h.1, sub_eq_zero.mp h.2⟩

-- Modifications fixed on a protected region.

lemma shrink_set {M : Type} [TopologicalSpace M] [NormalSpace M]
    {A B : Set M} (ha : IsClosed A) (hb : IsOpen B) (hab : A ⊆ B) :
    ∃ C, IsClosed C ∧ A ⊆ interior C ∧ C ⊆ B := by
  obtain ⟨u, hu, h₁, h₂⟩ := normal_exists_closure_subset ha hb hab
  exact ⟨closure u, isClosed_closure, h₁.trans (interior_maximal subset_closure hu), h₂⟩

lemma modify_chart {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (D : Set M) (hd : IsClosed D) (hdχ : D ⊆ range χ)
    (f : M → E) (cf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → E, Continuous g ∧ (∀ x ∈ D, ‖g x - f x‖ < ε) ∧
      (D ∩ g ⁻¹' {0}).Finite := by
  let e := hχ.toOpenPartialHomeomorph χ
  have ce : ContinuousOn e.symm D :=
    e.continuousOn_symm.mono (by rw [show e.target = range χ from
      hχ.toOpenPartialHomeomorph_target χ]; exact hdχ)
  let u : C(D,E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp ce⟩
  obtain ⟨v, hv⟩ := u.exists_restrict_eq hd
  have ev (x : M) (hx : x ∈ D) : χ (v x) = x := by
    have ht : v x = e.symm x := DFunLike.congr_fun hv ⟨x,hx⟩
    rw [ht]
    exact hχ.toOpenPartialHomeomorph_right_inv χ (hdχ hx)
  obtain ⟨w, cw, hw, fw⟩ := approximate_finite (f ∘ χ) (cf.comp hχ.continuous) ε hε
  refine ⟨w ∘ v, cw.comp v.continuous, ?_, ?_⟩
  · intro x hx
    have h := hw (v x)
    simpa only [Function.comp_apply, ev x hx] using h
  · have fin := fw _ (hd.isCompact.image v.continuous)
    apply Set.Finite.of_finite_image (f := v)
    · exact fin.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨mem_image_of_mem _ hx.1, hx.2⟩)
    · intro x hx y hy h
      exact (ev x hx.1).symm.trans ((congrArg χ h).trans (ev y hy.1))

lemma chart_blend {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ) (D : Set M) (hd : IsClosed D) (hdχ : D ⊆ range χ)
    (P N : Set M) (hp : IsClosed P) (hn : IsClosed N) (hnD : N ⊆ interior D)
    (hpn : Disjoint P N) (f : M → E) (cf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → E, Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧ EqOn g f P ∧
      (N ∩ g ⁻¹' {0}).Finite := by
  have he : Disjoint (P ∪ (interior D)ᶜ) N := by
    refine Set.disjoint_left.mpr ?_
    rintro x (h | h) hx
    · exact Set.disjoint_left.mp hpn h hx
    · exact h (hnD hx)
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed
    (hp.union isOpen_interior.isClosed_compl) hn he
  obtain ⟨v, cv, hv, fv⟩ := modify_chart χ hχ D hd hdχ f cf ε hε
  let g := fun x => f x + u x • (v x - f x)
  have eg (x : M) (hx : x ∈ P ∪ (interior D)ᶜ) : g x = f x := by
    have hz : u x = 0 := hu₀ hx
    simp only [g, hz, zero_smul, add_zero]
  refine ⟨g, cf.add (u.continuous.smul (cv.sub cf)), ?_, fun _ h => eg _ (.inl h), ?_⟩
  · intro x
    by_cases hx : x ∈ interior D
    · rw [show g x - f x = u x • (v x - f x) by unfold g; abel, norm_smul,
        Real.norm_of_nonneg (hu x).1]
      exact ((mul_le_mul_of_nonneg_right (hu x).2 (norm_nonneg _)).trans_eq
        (one_mul _)).trans_lt (hv x (interior_subset hx))
    · rw [eg x (.inr hx), sub_self, norm_zero]
      exact hε
  · apply fv.subset
    intro x hx
    have hu' : u x = 1 := hu₁ hx.1
    have h : g x = 0 := hx.2
    have he' : g x = v x := by unfold g; rw [hu', one_smul]; abel
    exact ⟨interior_subset (hnD hx.1), he'.symm.trans h⟩

-- Finite fibers on compact topological manifolds.

lemma extend_good_region {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (C D : Set M) (hc : IsClosed C) (hd : IsClosed D) (hcd : C ⊆ interior D) (hdχ : D ⊆ range χ)
    (B U : Set M) (hb : IsClosed B) (hu : IsOpen U) (hbu : B ⊆ U)
    (f : M → E) (cf : Continuous f) (fin : (U ∩ f ⁻¹' {0}).Finite)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : M → E) (V : Set M), Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      IsOpen V ∧ B ∪ C ⊆ V ∧ (V ∩ g ⁻¹' {0}).Finite := by
  let Z := (U ∩ f ⁻¹' {0}) \ B
  have hZ : IsClosed Z := (fin.subset (show Z ⊆ U ∩ f ⁻¹' {0} from sdiff_subset)).isClosed
  obtain ⟨L, hl, hbl, hlu⟩ := shrink_set hb (hu.inter hZ.isOpen_compl)
    (show B ⊆ U ∩ Zᶜ from fun _ h => ⟨hbu h, fun hz => hz.2 h⟩)
  obtain ⟨P, hp, hbp, hpl⟩ := shrink_set hb isOpen_interior hbl
  obtain ⟨N, hn, hcn, hnd⟩ := shrink_set (hc.inter isOpen_interior.isClosed_compl)
    (isOpen_interior.inter hp.isOpen_compl)
    (show C ∩ (interior L)ᶜ ⊆ interior D ∩ Pᶜ from
      fun _ h => ⟨hcd h.1, fun hx => h.2 (hpl hx)⟩)
  have hpn : Disjoint P N := Set.disjoint_left.mpr fun _ hx hy => (hnd hy).2 hx
  let T := L ∩ (interior P)ᶜ
  have h0 : (0 : E) ∉ f '' T := by
    rintro ⟨x, hx, hz⟩
    have hv := hlu hx.1
    exact hv.2 ⟨⟨hv.1, hz⟩, fun h => hx.2 (hbp h)⟩
  have ht : IsCompact T := (hl.inter isOpen_interior.isClosed_compl).isCompact
  obtain ⟨δ, hδ, hsep⟩ := Metric.mem_nhds_iff.mp
    ((ht.image cf).isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨g, cg, hg, eg, fg⟩ := chart_blend χ hχ D hd hdχ P N hp hn
    (hnd.trans inter_subset_left) hpn f cf (min ε δ) (lt_min hε hδ)
  let V := interior P ∪ interior N ∪ (g ⁻¹' {0})ᶜ
  refine ⟨g, V, cg, fun x => (hg x).trans_le (min_le_left _ _),
    (isOpen_interior.union isOpen_interior).union (isClosed_singleton.preimage cg).isOpen_compl,
    ?_, ?_⟩
  · rintro x (h | h)
    · exact Or.inl (Or.inl (hbp h))
    by_cases hx : x ∈ interior P
    · exact Or.inl (Or.inl hx)
    by_cases hx' : x ∈ interior L
    · right
      intro hz
      change g x = 0 at hz
      have hd' := (hg x).trans_le (min_le_right _ _)
      rw [hz, zero_sub, norm_neg] at hd'
      exact hsep (show f x ∈ ball 0 δ by rw [mem_ball, dist_zero_right]; exact hd')
        ⟨x, ⟨interior_subset hx', hx⟩, rfl⟩
    · exact Or.inl (Or.inr (hcn ⟨h, hx'⟩))
  · apply (fin.union fg).subset
    rintro x ⟨((hx | hx) | hx), hz⟩
    · have hxp := interior_subset hx
      exact Or.inl ⟨(hlu (interior_subset (hpl hxp))).1, (eg hxp).symm.trans hz⟩
    · exact Or.inr ⟨interior_subset hx, hz⟩
    · exact (hx hz).elim

lemma finite_approximation {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    [ChartedSpace E M] (f₀ : M → E) (cf₀ : Continuous f₀) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ g : M → E, Continuous g ∧ (∀ x, ‖g x - f₀ x‖ < ε₀) ∧ (g ⁻¹' {0}).Finite := by
  let P := fun s : Set M => ∀ B U : Set M, IsClosed B → IsOpen U → B ⊆ U →
    ∀ f : M → E, Continuous f → (U ∩ f ⁻¹' {0}).Finite → ∀ ε : ℝ, 0 < ε →
    ∃ (g : M → E) (V : Set M), Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      IsOpen V ∧ B ∪ closure s ⊆ V ∧ (V ∩ g ⁻¹' {0}).Finite
  have all : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro B U _ hu hB f cf fin ε hε
      exact ⟨f, U, cf, by intro x; simpa using hε, hu, by simpa using hB, fin⟩
    · intro s t h ht B U hb hu hbu f cf fin ε hε
      obtain ⟨g, V, cg, hg, hv, hV, fg⟩ := ht B U hb hu hbu f cf fin ε hε
      exact ⟨g, V, cg, hg, hv, (union_subset_union_right _ (closure_mono h)).trans hV, fg⟩
    · intro s t hs ht B U hb hu hbu f cf fin ε hε
      obtain ⟨g, V, cg, hg, hv, hV, fg⟩ := hs B U hb hu hbu f cf fin _ (half_pos hε)
      obtain ⟨w, W, cw, hw, ho, hW, fw⟩ := ht _ V (hb.union isClosed_closure) hv hV
        g cg fg _ (half_pos hε)
      refine ⟨w, W, cw, ?_, ho, ?_, fw⟩
      · intro x
        exact (norm_sub_le_norm_sub_add_norm_sub (w x) (g x) (f x)).trans_lt
          (by linarith [hg x, hw x])
      · rw [closure_union, ← union_assoc]
        exact hW
    · intro x _
      obtain ⟨χ, hχ, h₀⟩ :=
        OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E x
      obtain ⟨D, hd, hxd, hdχ⟩ := shrink_set (isClosed_singleton (x := x)) hχ.isOpen_range
        (singleton_subset_iff.mpr ⟨0, h₀⟩)
      obtain ⟨C, hc, hxc, hcd⟩ := shrink_set isClosed_singleton isOpen_interior hxd
      refine ⟨C, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
        (hxc (mem_singleton x))), ?_⟩
      intro B U hb hu hbu f cf fin ε hε
      rw [hc.closure_eq]
      exact extend_good_region χ hχ C D hc hd hcd hdχ B U hb hu hbu f cf fin ε hε
  obtain ⟨g, V, cg, hg, _, hV, fg⟩ := all ∅ ∅ isClosed_empty isOpen_empty Subset.rfl
    f₀ cf₀ (by simp) ε₀ hε₀
  have hv : V = univ := eq_univ_of_forall fun x => hV (.inr (subset_closure (mem_univ x)))
  exact ⟨g, cg, hg, by simpa [hv] using fg⟩

-- Produce a representative missing all but finitely many preimages of a pole.

lemma shift_spherical {M E : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(M, sphere (0 : E) 1)) (d : M → E) (cd : Continuous d)
    (hd : ∀ x, ‖d x‖ < 1) :
    ∃ g : C(M, sphere (0 : E) 1), f.Homotopic g ∧
      ∀ x, (g x).val = NormedSpace.normalize ((f x).val + d x) := by
  let v := fun p : unitInterval × M => (f p.2).val + p.1.val • d p.2
  have cv : Continuous v :=
    (continuous_subtype_val.comp (f.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (cd.comp continuous_snd))
  have hu (x : M) : ‖(f x).val‖ = 1 := mem_sphere_zero_iff_norm.mp (f x).property
  have nz (p : unitInterval × M) : v p ≠ 0 := by
    intro he
    have h : (f p.2).val = -(p.1.val • d p.2) := eq_neg_of_add_eq_zero_left he
    have small : ‖(f p.2).val‖ < 1 := by
      rw [h, norm_neg, norm_smul, Real.norm_of_nonneg p.1.property.1]
      exact ((mul_le_mul_of_nonneg_right p.1.property.2 (norm_nonneg _)).trans_eq
        (one_mul _)).trans_lt (hd p.2)
    exact (ne_of_lt small) (hu p.2)
  have cn : Continuous (fun p => NormedSpace.normalize (v p)) :=
    (cv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (nz p))).smul cv
  let h := fun p => (⟨NormedSpace.normalize (v p),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (nz p))⟩ : sphere (0 : E) 1)
  have ch : Continuous h := cn.subtype_mk _
  let g : C(M, sphere (0 : E) 1) :=
    ⟨fun x => h (1,x), ch.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ⟨⟨⟨h, ch⟩, ?_, fun _ => rfl⟩⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change NormedSpace.normalize ((f x).val + (0 : ℝ) • d x) = (f x).val
    rw [zero_smul, add_zero, NormedSpace.normalize_eq_self_of_norm_eq_one (hu x)]
  · intro x
    change NormedSpace.normalize ((f x).val + (1 : ℝ) • d x) = _
    rw [one_smul]

-- Coordinate splitting adapted from Abdul Jaleel Kavungal, PR 6293.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean#L143-L243 (via LTS Wiki)
lemma finite_pole (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : C(M, sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    ∃ (g : C(M, sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
      (p : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      f.Homotopic g ∧ (g ⁻¹' {p}).Finite := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin (n+1))
  have : TietzeExtension.{0,0} E :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  let pad : E → F := fun x => WithLp.toLp 2
    (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 (fun i => x i))
  have pad_tail (x : E) (i : Fin n) : pad x i.succ = x i :=
    Fin.cons_succ (α := fun _ : Fin (n+1) => ℝ) 0 (fun i => x i) i
  have cp : Continuous pad := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
    apply continuous_pi
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cons_zero]
      exact continuous_const
    · simp only [Fin.cons_succ]
      exact (EuclideanSpace.proj i).continuous
  have hp : pad 0 = 0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.cons_zero (α := fun _ : Fin (n+1) => ℝ) 0 (fun j => (0 : E) j)
    · exact pad_tail 0 j
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp (cp.continuousAt (x := 0)) 1 zero_lt_one
  let tail := fun x : M => (WithLp.toLp 2 (fun i : Fin n => (f x).val i.succ) : E)
  have ct : Continuous tail := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    exact continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous.comp
      (continuous_subtype_val.comp f.continuous)
  obtain ⟨u, cu, hu, hfin⟩ := finite_approximation tail ct ε hε
  let d := fun x => pad (u x - tail x)
  have hd (x : M) : ‖d x‖ < 1 := by
    have hv := he (show dist (u x - tail x) 0 < ε by rw [dist_zero_right]; exact hu x)
    simpa only [hp, dist_zero_right] using hv
  obtain ⟨g, hg, eg⟩ := shift_spherical f d (cp.comp (cu.sub ct)) hd
  let p : sphere (0 : F) 1 := ⟨EuclideanSpace.single (0 : Fin (n+1)) (1 : ℝ), by simp [F]⟩
  refine ⟨g, p, hg, hfin.subset ?_⟩
  intro x hx
  change g x = p at hx
  change u x = 0
  have heq := eg x
  rw [hx] at heq
  have mul := NormedSpace.norm_smul_normalize ((f x).val + d x)
  rw [← heq] at mul
  ext i
  have hh := congrArg (fun y : F => y i.succ) mul
  have hp₀ : p.val i.succ = 0 := by simp [p]
  change ‖(f x).val + d x‖ * p.val i.succ = (f x).val i.succ + pad (u x - tail x) i.succ at hh
  rw [hp₀, mul_zero, pad_tail] at hh
  change 0 = (f x).val i.succ + (u x i - (f x).val i.succ) at hh
  change u x i = 0
  linarith

-- The complement of a finite set is dense and remains connected.

lemma sphere_connected {n : ℕ} (hn : 5 ≤ n) {M : Type} [TopologicalSpace M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) : ConnectedSpace M := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n+1))) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr _ zero_le_one)
  have pc : PathConnectedSpace M := by
    rw [pathConnectedSpace_iff]
    obtain ⟨H⟩ := e.left_inv
    have h (x : M) : Joined (e.invFun (e x)) x := ⟨H.evalAt x⟩
    refine ⟨⟨e.invFun (Classical.arbitrary _)⟩, fun x y => ?_⟩
    exact (h x).symm.trans (((PathConnectedSpace.joined (e x) (e y)).map
      e.invFun.continuous).trans (h y))
  infer_instance

lemma dense_away {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [TopologicalSpace M] [ChartedSpace E M] {S : Set M} (hs : S.Finite) : Dense Sᶜ := by
  intro x
  obtain ⟨χ, hχ, h₀⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E x
  have hd : Dense (χ ⁻¹' S)ᶜ := (hs.preimage hχ.injective.injOn).countable.dense_compl ℝ
  have hm : χ '' (χ ⁻¹' S)ᶜ ⊆ Sᶜ := by rintro _ ⟨y, hy, rfl⟩; exact hy
  exact closure_mono hm (image_closure_subset_closure_image hχ.continuous ⟨0, hd 0, h₀⟩)

lemma finite_complement_connected {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [PreconnectedSpace M]
    (hr : 1 < Module.rank ℝ E) {S : Set M} (hs : S.Finite) : IsPreconnected Sᶜ := by
  have hd := dense_away (E := E) hs
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdisj
  let U := Sᶜ ∩ u
  let V := Sᶜ ∩ v
  have ou : IsOpen U := hs.isClosed.isOpen_compl.inter hu
  have ov : IsOpen V := hs.isClosed.isOpen_compl.inter hv
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ Sᶜ ∩ (u ∩ v) := ⟨hx.1, hx.2, hy.2⟩
    rw [hdisj] at hx'
    exact hx'
  have cov : Sᶜ ⊆ U ∪ V := by
    intro x hx
    exact (huv hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  have op : IsOpen (closure U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨χ, hχ, h₀⟩ :=
      OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E x
    have xr : x ∈ range χ := ⟨0,h₀⟩
    have he : IsPreconnected (range χ ∩ Sᶜ) := by
      have hp := (hs.preimage hχ.injective.injOn).countable.isPathConnected_compl_of_one_lt_rank hr
      have eq : χ '' (χ ⁻¹' S)ᶜ = range χ ∩ Sᶜ := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, rfl⟩,hy⟩
        · rintro ⟨⟨y,rfl⟩,hy⟩
          exact ⟨y,hy,rfl⟩
      rw [← eq]
      exact hp.isConnected.isPreconnected.image _ hχ.continuous.continuousOn
    have hn : range χ ∩ Sᶜ ⊆ U := by
      rcases he.subset_or_subset ou ov dis (inter_subset_right.trans cov) with h | h
      · exact h
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx _ hχ.isOpen_range xr
      exact (Set.disjoint_left.mp dis hy' (h ⟨hy,hy'.1⟩)).elim
    have hc : range χ ⊆ closure U :=
      (hd.open_subset_closure_inter hχ.isOpen_range).trans (closure_mono (by
        exact hn))
    exact Filter.mem_of_superset (hχ.isOpen_range.mem_nhds xr) hc
  rcases isClopen_iff.mp (show IsClopen (closure U) from ⟨isClosed_closure, op⟩) with h | h
  · right
    intro x hx
    rcases cov hx with hu' | hv'
    · have h' := subset_closure hu'
      rw [h] at h'
      exact h'.elim
    · exact hv'.2
  · left
    intro x hx
    rcases cov hx with hu' | hv'
    · exact hu'.2
    have hc : x ∈ closure U := by rw [h]; exact mem_univ _
    obtain ⟨_, h₁, h₂⟩ := mem_closure_iff.mp hc _ ov hv'
    exact (Set.disjoint_left.mp dis h₂ h₁).elim

-- Move one forbidden point in a chart, by a map homotopic to the identity.

lemma translate_in_chart {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (a b : E) (ha : a ∈ ball 0 (1/4)) (hb : b ∈ ball 0 (1/4)) :
    ∃ g : C(M,M), (ContinuousMap.id M).Homotopic g ∧
      (∀ z, g z = χ b → z = χ a) ∧ ∀ z, g z = z ∨ g z ∈ range χ := by
  let A := χ '' closedBall 0 1
  let C := χ '' closedBall 0 2
  let U := χ '' ball 0 2
  have ca : IsClosed A := ((isCompact_closedBall _ _).image hχ.continuous).isClosed
  have cc : IsClosed C := ((isCompact_closedBall _ _).image hχ.continuous).isClosed
  have ou : IsOpen U := hχ.isOpenMap _ isOpen_ball
  have auc : U ⊆ C := image_mono ball_subset_closedBall
  have au : A ⊆ U := image_mono (closedBall_subset_ball (by norm_num))
  obtain ⟨u, u₀, u₁, hu⟩ := exists_continuous_zero_one_of_isClosed ou.isClosed_compl ca
    (Set.disjoint_left.mpr fun _ hx hy => hx (au hy))
  let e := hχ.toOpenPartialHomeomorph χ
  have hct : C ⊆ e.target := by
    rw [show e.target = range χ from hχ.toOpenPartialHomeomorph_target χ]
    exact image_subset_range _ _
  let p := fun z : unitInterval × M => z.2
  let t := fun z : unitInterval × M => z.1.val
  have cp : Continuous p := continuous_snd
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  let w := fun z => χ (e.symm (p z) + (t z * u (p z)) • (b - a))
  have cw : ContinuousOn w (p ⁻¹' C) := by
    refine hχ.continuous.comp_continuousOn (ContinuousOn.add ?_ ?_)
    · exact e.continuousOn_symm.comp cp.continuousOn (fun _ h => hct h)
    · exact ((ct.mul (u.continuous.comp cp)).smul continuous_const).continuousOn
  have wp : EqOn w p ((p ⁻¹' C) ∩ (p ⁻¹' Uᶜ)) := by
    intro z hz
    have h : u (p z) = 0 := u₀ hz.2
    unfold w
    rw [h, mul_zero, zero_smul, add_zero]
    exact e.right_inv (hct hz.1)
  obtain ⟨H, ch, hw, hp⟩ := paste_closed (cc.preimage cp) (ou.isClosed_compl.preimage cp)
    cw cp.continuousOn wp
  have he : (p ⁻¹' C) ∪ (p ⁻¹' Uᶜ) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : p z ∈ U
    · exact Or.inl (auc h)
    · exact Or.inr h
  rw [he, continuousOn_univ] at ch
  let g : C(M,M) := ⟨fun x => H (1,x), ch.comp (continuous_const.prodMk continuous_id)⟩
  have h₀ (x : M) : H (0,x) = x := by
    by_cases hx : x ∈ U
    · rw [hw (show (0,x) ∈ p ⁻¹' C from auc hx)]
      change χ (e.symm x + ((0 : ℝ) * u x) • (b-a)) = x
      rw [zero_mul, zero_smul, add_zero]
      exact e.right_inv (hct (auc hx))
    · exact hp (show (0,x) ∈ p ⁻¹' Uᶜ from hx)
  have h₁ (x : M) (hx : x ∈ U) : g x = χ (e.symm x + u x • (b-a)) := by
    change H (1,x) = _
    rw [hw (show (1,x) ∈ p ⁻¹' C from auc hx)]
    change χ (e.symm x + ((1 : ℝ) * u x) • (b-a)) = _
    rw [one_mul]
  refine ⟨g, ⟨⟨⟨H,ch⟩, h₀, fun _ => rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    have hxu : x ∈ U := by
      by_contra hn
      have hfixed : g x = x := hp (show (1,x) ∈ p ⁻¹' Uᶜ from hn)
      exact hn ⟨b, ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 2) hb, hx.symm.trans hfixed⟩
    have hit := hχ.injective ((h₁ x hxu).symm.trans hx)
    have back : χ (e.symm x) = x := e.right_inv (hct (auc hxu))
    have bound : ‖e.symm x‖ ≤ 1 := by
      have hba : ‖b - a‖ < 1/2 := by
        rw [mem_ball, dist_zero_right] at ha hb
        exact (norm_sub_le _ _).trans_lt (by linarith)
      have normu : ‖u x • (b-a)‖ ≤ ‖b-a‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hu x).1]
        exact (mul_le_mul_of_nonneg_right (hu x).2 (norm_nonneg _)).trans_eq (one_mul _)
      rw [mem_ball, dist_zero_right] at hb
      rw [show e.symm x = b - u x • (b-a) from eq_sub_of_add_eq hit]
      exact (norm_sub_le _ _).trans (by linarith)
    have hxA : x ∈ A := ⟨e.symm x, mem_closedBall_zero_iff.mpr bound, back⟩
    rw [show u x = 1 from u₁ hxA, one_smul] at hit
    have hh : e.symm x = a := by
      rw [eq_sub_of_add_eq hit]
      abel
    exact back.symm.trans (congrArg χ hh)
  · intro x
    by_cases hx : x ∈ U
    · exact Or.inr ⟨_, (h₁ x hx).symm⟩
    · exact Or.inl (hp (show (1,x) ∈ p ⁻¹' Uᶜ from hx))

-- Moving a proper compact subset away from a finite set.

lemma chart_off_set {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {S : Set M} (hs : IsClosed S) {x : M} (hx : x ∉ S) :
    ∃ χ : E → M, IsOpenEmbedding χ ∧ χ 0 = x ∧ range χ ⊆ Sᶜ := by
  let U : TopologicalSpace.Opens M := ⟨Sᶜ, hs.isOpen_compl⟩
  obtain ⟨v, hv, h₀⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart
      E (⟨x,hx⟩ : U)
  exact ⟨Subtype.val ∘ v, U.isOpenEmbedding'.comp hv, congrArg Subtype.val h₀,
    by rintro _ ⟨y,rfl⟩; exact (v y).property⟩

lemma push_another {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Nontrivial E] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [PreconnectedSpace M] (hr : 1 < Module.rank ℝ E)
    (K : Set M) (S : Set M) (hs : S.Finite)
    (seed : ∃ y ∈ Sᶜ, ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧
      ∀ z ∈ K, f z ∉ S ∧ f z ≠ y)
    (x : M) (hx : x ∉ S) :
    ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧ ∀ z ∈ K, f z ∉ S ∧ f z ≠ x := by
  let P := fun y => ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧
    ∀ z ∈ K, f z ∉ S ∧ f z ≠ y
  let A := {y | y ∉ S ∧ P y}
  let B := {y | y ∉ S ∧ ¬ P y}
  have localMove (y : M) (hy : y ∉ S) :
      ∃ U ∈ 𝓝 y, U ⊆ Sᶜ ∧ ∀ v ∈ U, ∀ w ∈ U, P v → P w := by
    obtain ⟨χ, hχ, h₀, hsub⟩ := chart_off_set (E := E) hs.isClosed hy
    refine ⟨χ '' ball 0 (1/4), (hχ.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self (by norm_num), h₀⟩, (image_subset_range _ _).trans hsub, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨f, hf, hfk⟩
    obtain ⟨g, hg, hpre, hfix⟩ := translate_in_chart χ hχ a b ha hb
    refine ⟨g.comp f, hg.comp hf, ?_⟩
    intro z hz
    obtain ⟨hz', hza⟩ := hfk z hz
    refine ⟨?_, fun h => hza (hpre (f z) h)⟩
    change g (f z) ∉ S
    rcases hfix (f z) with h | h
    · rwa [h]
    · exact hsub h
  have oa : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy, py⟩
    obtain ⟨U, hu, hsub, hm⟩ := localMove y hy
    exact Filter.mem_of_superset hu fun z hz =>
      ⟨hsub hz, hm y (mem_of_mem_nhds hu) z hz py⟩
  have ob : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy, py⟩
    obtain ⟨U, hu, hsub, hm⟩ := localMove y hy
    exact Filter.mem_of_superset hu fun z hz =>
      ⟨hsub hz, fun pz => py (hm z hz y (mem_of_mem_nhds hu) pz)⟩
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have cov : Sᶜ ⊆ A ∪ B := fun y hy =>
    (Classical.em (P y)).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩)
  rcases (finite_complement_connected hr hs).subset_or_subset oa ob dis cov with ha | hb
  · exact (ha hx).2
  · obtain ⟨y,hy,py⟩ := seed
    exact ((hb hy).2 py).elim

lemma push_finite {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Nontrivial E] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [PreconnectedSpace M] (hr : 1 < Module.rank ℝ E)
    (K : Set M) (hk : IsCompact K) (hproper : Kᶜ.Nonempty) (S : Set M) (hs : S.Finite) :
    ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧
      (∀ z ∈ K, f z ∉ S) ∧ (f '' K)ᶜ.Nonempty := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨ContinuousMap.id M, .refl _, by simp, ?_⟩
    simpa using hproper
  | @insert x S hx hs ih =>
    obtain ⟨g, hg, eg, hmiss⟩ := ih
    obtain ⟨y, hy, hy'⟩ := (dense_away (E := E) hs).exists_mem_open
      (hk.image g.continuous).isClosed.isOpen_compl hmiss
    obtain ⟨f, hf, ef⟩ := push_another hr K S hs
      ⟨y, hy, g, hg, fun z hz => ⟨eg z hz, fun h => hy' ⟨z,hz,h⟩⟩⟩ x hx
    refine ⟨f, hf, ?_, x, ?_⟩
    · intro z hz
      exact fun h => (mem_insert_iff.mp h).elim (ef z hz).2 (ef z hz).1
    · rintro ⟨z, hz, h⟩
      exact (ef z hz).2 h

-- A proper compact subset of a connected manifold in top dimension.

lemma missing_point_null {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : C(X, sphere (0 : E) 1)) (p : sphere (0 : E) 1) (hp : ∀ x, g x ≠ p) :
    g.Nullhomotopic := by
  have hu : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  let e := stereographic hu
  have hs (x : X) : g x ∈ e.source := by
    rw [show e.source = {p}ᶜ from stereographic_source hu]
    exact hp x
  have ht : Continuous e.symm := by
    apply continuousOn_univ.mp
    rw [← show e.target = univ from stereographic_target hu]
    exact e.continuousOn_symm
  let v : C(X, _) := ⟨e ∘ g, e.continuousOn.comp_continuous g.continuous hs⟩
  let w : C(_, sphere (0 : E) 1) := ⟨e.symm, ht⟩
  have he : w.comp v = g := ContinuousMap.ext fun x => e.left_inv (hs x)
  rw [← he]
  exact ((id_nullhomotopic _).comp_left v).comp_right w

-- A finite pole can be missed by precomposing with a map homotopic to the
-- identity. Stereographic projection then contracts the restricted map.
lemma proper_compact_null (n : ℕ) (hn : 5 ≤ n) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (K : Set M) (hk : IsCompact K) (hp : Kᶜ.Nonempty) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K,M)).Nullhomotopic := by
  have : ConnectedSpace M := sphere_connected hn e
  have : NeZero n := ⟨by omega⟩
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨g, p, hg, hfin⟩ := finite_pole n M e.toFun
  obtain ⟨r, hr', er, _⟩ := push_finite hr K hk hp _ hfin
  let i : C(K,M) := ⟨Subtype.val, continuous_subtype_val⟩
  have him : (e.toFun.comp i).Homotopic (g.comp (r.comp i)) :=
    hg.comp (hr'.comp (.refl i))
  obtain ⟨z, hz⟩ := missing_point_null (g.comp (r.comp i)) p (fun x => er x.val x.property)
  exact ⟨e.invFun z, (e.left_inv.symm.comp (.refl i)).trans
    ((ContinuousMap.Homotopic.refl e.invFun).comp (him.trans hz))⟩

-- Retraction from the puncture onto a chart exterior.

-- The retraction in the parent proof of contractible_closed_complement_of_chart_ball
-- is extracted here with a weaker premise and without any contraction of the puncture.
-- Credit: Abdul Jaleel Kavungal, PR 6293.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean#L267-L352 (via LTS Wiki)
lemma radial_retraction {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace M] [T2Space M] (χ : E → M) (hχ : IsOpenEmbedding χ) :
    ∃ ret : C(↥(({χ 0} : Set M)ᶜ), ↥((χ '' ball 0 1)ᶜ)),
      ∀ y, y.val ∈ (χ '' ball 0 1)ᶜ → (ret y).val = y.val := by
  classical
  let P : Set M := ({χ 0} : Set M)ᶜ
  let K : Set M := (χ '' ball 0 1)ᶜ
  let C : Set M := χ '' closedBall 0 1
  have Cclosed : IsClosed C := ((isCompact_closedBall (0 : E) 1).image hχ.continuous).isClosed
  let e := hχ.toOpenPartialHomeomorph χ
  have right_inv {y : M} (hy : y ∈ Set.range χ) : χ (e.symm y) = y :=
    hχ.toOpenPartialHomeomorph_right_inv χ hy
  let rad (z : E) : E := max 1 ‖z‖⁻¹ • z
  have rad_id {z : E} (hz : 1 ≤ ‖z‖) : rad z = z := by
    simp only [rad, max_eq_left (inv_le_one_of_one_le₀ hz), one_smul]
  have rad_norm {z : E} (hn : z ≠ 0) : 1 ≤ ‖rad z‖ := by
    by_cases hz : 1 ≤ ‖z‖
    · simpa only [rad_id hz] using hz
    · have hpos := norm_pos_iff.mpr hn
      have hi := (one_le_inv₀ hpos).mpr (le_of_not_ge hz)
      change 1 ≤ ‖max 1 ‖z‖⁻¹ • z‖
      rw [max_eq_right hi, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
  have rad_cont {z : E} (hn : z ≠ 0) : ContinuousAt rad z :=
    (continuousAt_const.sup (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hn))).smul
      continuousAt_id
  let r (y : P) : M :=
    if y.val ∈ Set.range χ then χ (rad (e.symm y.val)) else y.val
  have outside_fixed (y : P) (hy : y.val ∈ K) : r y = y.val := by
    by_cases h : y.val ∈ Set.range χ
    · have hb : 1 ≤ ‖e.symm y.val‖ := by
        apply le_of_not_gt
        intro hz
        exact hy ⟨_, mem_ball_zero_iff.mpr hz, right_inv h⟩
      simp only [r, if_pos h, rad_id hb, right_inv h]
    · simp only [r, if_neg h]
  have nz (y : P) (hy : y.val ∈ Set.range χ) : e.symm y.val ≠ 0 := by
    intro hz
    have hn : y.val ≠ χ 0 := y.prop
    exact hn ((right_inv hy).symm.trans (congrArg χ hz))
  have r_mem (y : P) : r y ∈ K := by
    by_cases h : y.val ∈ Set.range χ
    · rintro ⟨z, hz, heq⟩
      have hrad : z = rad (e.symm y.val) := hχ.injective (by simpa only [r, if_pos h] using heq)
      rw [hrad] at hz
      exact (not_lt_of_ge (rad_norm (nz y h))) (mem_ball_zero_iff.mp hz)
    · rintro ⟨z, _, heq⟩
      exact h ⟨z, by simpa only [r, if_neg h] using heq⟩
  have ball_sub_C : χ '' ball 0 1 ⊆ C := Set.image_mono ball_subset_closedBall
  have r_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y.val ∈ Set.range χ
    · have he : y.val ∈ e.symm.source := by
        change y.val ∈ (hχ.toOpenPartialHomeomorph χ).target
        rwa [hχ.toOpenPartialHomeomorph_target]
      have hc : ContinuousAt (fun x : P => χ (rad (e.symm x.val))) y :=
        hχ.continuous.continuousAt.comp (f := fun x : P => rad (e.symm x.val)) (x := y)
          ((rad_cont (nz y hy)).comp (f := fun x : P => e.symm x.val) (x := y)
            ((e.symm.continuousAt he).comp (f := fun x : P => x.val) (x := y)
              continuous_subtype_val.continuousAt))
      apply hc.congr_of_eventuallyEq
      filter_upwards [(hχ.isOpen_range.preimage continuous_subtype_val).mem_nhds hy] with x hx
      exact if_pos hx
    · have hyC : y.val ∈ Cᶜ := fun ⟨z, _, heq⟩ => hy ⟨z, heq⟩
      apply (continuous_subtype_val.continuousAt : ContinuousAt ((↑) : P → M) y).congr_of_eventuallyEq
      filter_upwards [(Cclosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hyC] with x hx
      exact outside_fixed x (fun hin => hx (ball_sub_C hin))
  exact ⟨⟨fun y => ⟨r y, r_mem y⟩, r_cont.subtype_mk _⟩, outside_fixed⟩

-- Concluding the chart exterior result.

/-- The compactness input is exactly the already solved R3.H1.R1.H1 (also R2.H1). -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → CompactSpace M

/-- Vanishing in just dimension n-1 for one puncture. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
    ∃ p : M, ∀ v : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ↥(({p} : Set M)ᶜ)),
      v.Nullhomotopic

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.H1 := by
  classical
  intro compact vanishing n hn M _ _ _ e
  have : CompactSpace M := compact n hn M e
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hp⟩ := vanishing n hn M e
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨χ, hχ, h₀⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E p
  subst p
  let K : Set M := (χ '' ball 0 1)ᶜ
  let P : Set M := ({χ 0} : Set M)ᶜ
  have ck : IsClosed K := (hχ.isOpenMap _ isOpen_ball).isClosed_compl
  have hpk : χ 0 ∈ Kᶜ := fun h => h ⟨0, mem_ball_self zero_lt_one, rfl⟩
  have hkp : K ⊆ P := by
    rintro x hx he
    change x = χ 0 at he
    exact hpk (he ▸ hx)
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have : Nonempty P := ⟨⟨χ a, fun h => ha (hχ.injective h)⟩⟩
  let f : M → P := fun x => if h : x ∈ P then ⟨x,h⟩ else Classical.arbitrary P
  have ef (x : M) (hx : x ∈ K) : (f x).val = x := by simp [f, hkp hx]
  have cf : ContinuousOn f K := by
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact continuous_id.continuousOn.congr (fun x hx => ef x hx)
  obtain ⟨g, cg, eg⟩ := extend_manifold n M e (χ 0) (top_fill n hp) K ck f cf
  obtain ⟨ret, hr⟩ := radial_retraction χ hχ
  let r := ret.comp (⟨g,cg⟩ : C(M,P))
  let i : C(K,M) := ⟨Subtype.val, continuous_subtype_val⟩
  have ri : r.comp i = ContinuousMap.id K := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    have h : (g x.val).val = x.val := (congrArg Subtype.val (eg x.property)).trans (ef _ x.property)
    exact (hr (g x.val) (show (g x.val).val ∈ K by rw [h]; exact x.property)).trans h
  refine ⟨χ, hχ, ck.isCompact, (contractible_iff_id_nullhomotopic K).mpr ?_⟩
  rw [← ri]
  exact (proper_compact_null n hn M e K ck.isCompact ⟨_,hpk⟩).comp_right r

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2
