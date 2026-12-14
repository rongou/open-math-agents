import OMAStatements.S_mo_296585

/-!
The contact translations form a third Jordan curve. For the cyclic ordering
in which the sum of two curves lies in the closed Jordan disk of the third,
unique contact forces the two maximizing parameters of every linear functional
to agree. The two hypotheses ask for the cyclic Jordan disk containment and the
convex-hull consequence of unique maximizing points.

Original question: https://mathoverflow.net/questions/296585
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_296585_R1

open OMA.S_mo_296585 Set
open scoped Pointwise

/-- For three matched Jordan curves adding to zero, some pairwise sum lies
in a compact region with the reflected third curve as frontier. -/
def H1 : Prop :=
  ∀ a b c : Circle → Plane, Topology.IsEmbedding a → Topology.IsEmbedding b →
    Topology.IsEmbedding c →
    (∀ s, a s + b s + c s = 0) →
    (∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z) →
    (∃ K : Set Plane, IsCompact K ∧ range a + range b ⊆ K ∧
      frontier K = range (fun s => -c s)) ∨
    (∃ K : Set Plane, IsCompact K ∧ range b + range c ⊆ K ∧
      frontier K = range (fun s => -a s)) ∨
    (∃ K : Set Plane, IsCompact K ∧ range c + range a ⊆ K ∧
      frontier K = range (fun s => -b s))

/-- A Jordan curve on which every nonzero linear functional has a unique
maximizer is the frontier of its convex hull, which is a convex body. -/
def H2 : Prop :=
  ∀ a : Circle → Plane, Topology.IsEmbedding a →
    (∀ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 →
      ∀ i j : Circle, (∀ s, ℓ (a s) ≤ ℓ (a i)) →
        (∀ s, ℓ (a s) ≤ ℓ (a j)) → i = j) →
    IsConvexBody (convexHull ℝ (range a)) ∧
      range a = frontier (convexHull ℝ (range a))

section

private theorem max_on_frontier {K : Set Plane} (hK : IsClosed K)
    {x : Plane} (hx : x ∈ K) {ℓ : Plane →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hmax : ∀ y ∈ K, ℓ y ≤ ℓ x) : x ∈ frontier K := by
  rw [frontier, hK.closure_eq]
  refine ⟨hx, fun hi => ?_⟩
  let f : Plane →L[ℝ] ℝ := ⟨ℓ, ℓ.continuous_of_finiteDimensional⟩
  have ho : IsOpen (f '' interior K) :=
    f.isOpenMap (LinearMap.surjective hℓ) _ isOpen_interior
  have hmem : f x ∈ f '' interior K := mem_image_of_mem _ hi
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho _ hmem
  have hball : f x + ε / 2 ∈ Metric.ball (f x) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  obtain ⟨y, hy, he⟩ := hsub hball
  have hle := hmax y (interior_subset hy)
  change ℓ y = ℓ x + ε / 2 at he
  linarith

private theorem bound_on_hull {a : Circle → Plane} {x : Plane}
    {ℓ : Plane →ₗ[ℝ] ℝ} (h : ∀ s, ℓ (a s) ≤ ℓ x) :
    ∀ y ∈ convexHull ℝ (range a), ℓ y ≤ ℓ x := by
  have hc : Convex ℝ (ℓ ⁻¹' Iic (ℓ x)) :=
    (convex_Iic _).is_linear_preimage ℓ.isLinear
  exact convexHull_min (by rintro _ ⟨s, rfl⟩; exact h s) hc

private theorem frontier_has_max {K : Set Plane} (hK : IsConvexBody K)
    {x : Plane} (hx : x ∈ frontier K) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ y ∈ K, ℓ y ≤ ℓ x := by
  have hnot := (show x ∉ interior K from (mem_sdiff _).mp hx |>.2)
  obtain ⟨ℓ, hl⟩ := geometric_hahn_banach_open_point hK.2.1.interior isOpen_interior hnot
  refine ⟨ℓ.toLinearMap, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hK.2.2
    intro hzero
    have hlt := hl z hz
    change ℓ.toLinearMap z < ℓ.toLinearMap x at hlt
    simp [hzero] at hlt
  · have hsub : interior K ⊆ ℓ ⁻¹' Iic (ℓ x) :=
      fun y hy => (hl y hy).le
    have hclosed : IsClosed (ℓ ⁻¹' Iic (ℓ x)) := isClosed_Iic.preimage ℓ.continuous
    have hlimit := closure_minimal hsub hclosed
    rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2,
      hK.1.isClosed.closure_eq] at hlimit
    exact hlimit

private theorem ordered_case (hbody : H2)
    {a b c : Circle → Plane} (ha : Topology.IsEmbedding a)
    (hb : Topology.IsEmbedding b) (hc : Topology.IsEmbedding c)
    (hdiag : ∀ s, a s + b s + c s = 0)
    (hunique : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z)
    {K : Set Plane} (hK : IsCompact K) (hsub : range a + range b ⊆ K)
    (hfront : frontier K = range (fun s => -c s)) :
    ∃ A B C : Set Plane, IsConvexBody A ∧ IsConvexBody B ∧ IsConvexBody C ∧
      range a = frontier A ∧ range b = frontier B ∧ range c = frontier C ∧
      ∀ s, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
        SupportsAt ℓ A (a s) ∧ SupportsAt ℓ B (b s) ∧ SupportsAt ℓ C (c s) := by
  have haMax : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ∃ i, ∀ s, ℓ (a s) ≤ ℓ (a i) := by
    intro ℓ
    obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn
      (univ_nonempty : (univ : Set Circle).Nonempty)
      (ℓ.continuous_of_finiteDimensional.comp ha.continuous).continuousOn
    exact ⟨i, fun s => hi (mem_univ s)⟩
  have hbMax : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ∃ i, ∀ s, ℓ (b s) ≤ ℓ (b i) := by
    intro ℓ
    obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn
      (univ_nonempty : (univ : Set Circle).Nonempty)
      (ℓ.continuous_of_finiteDimensional.comp hb.continuous).continuousOn
    exact ⟨i, fun s => hi (mem_univ s)⟩
  have point_mem (i j : Circle) : a i + b j ∈ K :=
    hsub (mem_add.mpr ⟨_, mem_range_self i, _, mem_range_self j, rfl⟩)
  have align (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (i j : Circle)
      (hi : ∀ s, ℓ (a s) ≤ ℓ (a i)) (hj : ∀ s, ℓ (b s) ≤ ℓ (b j)) : i = j := by
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨_, point_mem i j⟩
      ℓ.continuous_of_finiteDimensional.continuousOn
    have hxfront := max_on_frontier hK.isClosed hx hℓ (fun _ hy => hmax hy)
    obtain ⟨z, hz⟩ := hfront ▸ hxfront
    have hxsum : x = a z + b z := by
      have hd := hdiag z
      change -c z = x at hz
      linear_combination (norm := abel) -hd - hz
    have hpair : ∀ y ∈ K, ℓ y ≤ ℓ (a i + b j) := by
      intro y hy
      apply (hmax hy).trans
      rw [hxsum, map_add, map_add]
      exact add_le_add (hi z) (hj z)
    have hij := max_on_frontier hK.isClosed (point_mem i j) hℓ hpair
    obtain ⟨t, ht⟩ := hfront ▸ hij
    exact (hunique i j t (by
      change -c t = a i + b j at ht
      linear_combination (norm := abel) -ht)).1
  have hau (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (i j : Circle)
      (hi : ∀ s, ℓ (a s) ≤ ℓ (a i)) (hj : ∀ s, ℓ (a s) ≤ ℓ (a j)) : i = j := by
    obtain ⟨k, hk⟩ := hbMax ℓ
    exact (align ℓ hℓ i k hi hk).trans (align ℓ hℓ j k hj hk).symm
  have hbu (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (i j : Circle)
      (hi : ∀ s, ℓ (b s) ≤ ℓ (b i)) (hj : ∀ s, ℓ (b s) ≤ ℓ (b j)) : i = j := by
    obtain ⟨k, hk⟩ := haMax ℓ
    exact (align ℓ hℓ k i hk hi).symm.trans (align ℓ hℓ k j hk hj)
  have hcVal (ℓ : Plane →ₗ[ℝ] ℝ) (s : Circle) :
      ℓ (c s) = -(ℓ (a s) + ℓ (b s)) := by
    have h := congrArg ℓ (hdiag s)
    simp only [map_add, map_zero] at h
    linarith
  have hcOpp (ℓ : Plane →ₗ[ℝ] ℝ) (s : Circle) :
      ℓ (c s) = (-ℓ) (a s) + (-ℓ) (b s) := by
    rw [hcVal]; simp; ring
  have hcu (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (i j : Circle)
      (hi : ∀ s, ℓ (c s) ≤ ℓ (c i)) (hj : ∀ s, ℓ (c s) ≤ ℓ (c j)) : i = j := by
    have hn : -ℓ ≠ 0 := neg_ne_zero.mpr hℓ
    obtain ⟨k, hk⟩ := haMax (-ℓ)
    obtain ⟨l, hl⟩ := hbMax (-ℓ)
    have he := align (-ℓ) hn k l hk hl
    subst l
    have hAt (u : Circle) (hu : ∀ s, ℓ (c s) ≤ ℓ (c u)) : u = k := by
      apply hau (-ℓ) hn _ _ _ hk
      intro s
      have hsum := hu k
      rw [hcOpp, hcOpp] at hsum
      linarith [hk s, hl u]
    exact (hAt i hi).trans (hAt j hj).symm
  obtain ⟨hA, hfA⟩ := hbody a ha hau
  obtain ⟨hB, hfB⟩ := hbody b hb hbu
  obtain ⟨hC, hfC⟩ := hbody c hc hcu
  refine ⟨_, _, _, hA, hB, hC, hfA, hfB, hfC, fun s => ?_⟩
  obtain ⟨ℓ, hℓ, hsa⟩ := frontier_has_max hA (hfA ▸ mem_range_self s)
  have hsa' : ∀ t, ℓ (a t) ≤ ℓ (a s) :=
    fun t => hsa _ (subset_convexHull _ _ (mem_range_self t))
  obtain ⟨j, hj⟩ := hbMax ℓ
  have hs_eq := align ℓ hℓ s j hsa' hj
  subst j
  have hsc : ∀ t, (-ℓ) (c t) ≤ (-ℓ) (c s) := by
    intro t
    simp only [LinearMap.neg_apply]
    rw [hcVal, hcVal]
    simpa only [neg_neg] using add_le_add (hsa' t) (hj t)
  refine ⟨ℓ, hℓ, ⟨subset_convexHull _ _ (mem_range_self s), Or.inl hsa⟩,
    ⟨subset_convexHull _ _ (mem_range_self s), Or.inl (bound_on_hull hj)⟩,
    ⟨subset_convexHull _ _ (mem_range_self s), Or.inr ?_⟩⟩
  intro y hy
  have h := bound_on_hull hsc y hy
  simpa only [LinearMap.neg_apply, neg_le_neg_iff] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_296585.main := by
  intro htop hbody γ δ hγ hδ htouch
  let c : Circle → Plane := fun s => δ s - γ s
  have hdiag (s : Circle) : γ s + (-δ s) + c s = 0 := by
    dsimp [c]
    abel
  have hunique (x y z : Circle) (h : γ x + (-δ y) + c z = 0) : x = y ∧ y = z := by
    have he : γ x - γ z + δ z = δ y := by
      dsimp [c] at h
      linear_combination (norm := abel) h
    have hm : δ y ∈ range (fun t => γ t - γ z + δ z) ∩ range δ :=
      ⟨⟨x, he⟩, mem_range_self y⟩
    rw [htouch z, mem_singleton_iff] at hm
    have hy := hδ.injective hm
    subst y
    exact ⟨hγ.injective (by linear_combination (norm := abel) he), rfl⟩
  have hc : Topology.IsEmbedding c := by
    refine ((hδ.continuous.sub hγ.continuous).isClosedEmbedding ?_).isEmbedding
    intro i j hij
    change c i = c j at hij
    exact (hunique i i j (by rw [← hij]; exact hdiag i)).2
  have hb : Topology.IsEmbedding (fun s => -δ s) :=
    (Homeomorph.neg Plane).isEmbedding.comp hδ
  obtain ⟨G, B, hG, hB, hfG, hfB, hsupports⟩ :
      ∃ G B : Set Plane, IsConvexBody G ∧ IsConvexBody B ∧
        range γ = frontier G ∧ range (fun s => -δ s) = frontier B ∧
        ∀ s, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
          SupportsAt ℓ G (γ s) ∧ SupportsAt ℓ B (-δ s) := by
    rcases htop γ (fun s => -δ s) c hγ hb hc hdiag hunique with h | h | h
    · obtain ⟨K, hK, hsub, hf⟩ := h
      obtain ⟨G, B, _, hG, hB, _, hfG, hfB, _, hs⟩ :=
        ordered_case hbody hγ hb hc hdiag hunique hK hsub hf
      exact ⟨G, B, hG, hB, hfG, hfB, fun s => by
        obtain ⟨ℓ, hℓ, hsg, hsb, _⟩ := hs s
        exact ⟨ℓ, hℓ, hsg, hsb⟩⟩
    · obtain ⟨K, hK, hsub, hf⟩ := h
      have hd (s : Circle) : -δ s + c s + γ s = 0 := by
        linear_combination (norm := abel) hdiag s
      have hu (x y z : Circle) (he : -δ x + c y + γ z = 0) : x = y ∧ y = z := by
        obtain ⟨h₁, h₂⟩ := hunique z x y (by linear_combination (norm := abel) he)
        exact ⟨h₂, h₂.symm.trans h₁.symm⟩
      obtain ⟨B, _, G, hB, _, hG, hfB, _, hfG, hs⟩ :=
        ordered_case hbody hb hc hγ hd hu hK hsub hf
      exact ⟨G, B, hG, hB, hfG, hfB, fun s => by
        obtain ⟨ℓ, hℓ, hsb, _, hsg⟩ := hs s
        exact ⟨ℓ, hℓ, hsg, hsb⟩⟩
    · obtain ⟨K, hK, hsub, hf⟩ := h
      have hd (s : Circle) : c s + γ s + (-δ s) = 0 := by
        linear_combination (norm := abel) hdiag s
      have hu (x y z : Circle) (he : c x + γ y + (-δ z) = 0) : x = y ∧ y = z := by
        obtain ⟨h₁, h₂⟩ := hunique y z x (by linear_combination (norm := abel) he)
        exact ⟨h₂.symm.trans h₁.symm, h₁⟩
      obtain ⟨_, G, B, _, hG, hB, _, hfG, hfB, hs⟩ :=
        ordered_case hbody hc hγ hb hd hu hK hsub hf
      exact ⟨G, B, hG, hB, hfG, hfB, fun s => by
        obtain ⟨ℓ, hℓ, _, hsg, hsb⟩ := hs s
        exact ⟨ℓ, hℓ, hsg, hsb⟩⟩
  refine ⟨G, -B, hG, ⟨hB.1.neg, hB.2.1.neg, ?_⟩, hfG, ?_, ?_⟩
  · have h := (Homeomorph.neg Plane).image_interior B
    change (fun x => -x) '' interior B = interior ((fun x => -x) '' B) at h
    rw [Set.image_neg_eq_neg, Set.image_neg_eq_neg] at h
    rw [← h]
    exact hB.2.2.neg
  · have hfront := (Homeomorph.neg Plane).image_frontier B
    change (fun x => -x) '' frontier B = frontier ((fun x => -x) '' B) at hfront
    rw [Set.image_neg_eq_neg, Set.image_neg_eq_neg] at hfront
    rw [← hfront, ← hfB]
    ext x
    change (∃ s, δ s = x) ↔ ∃ s, -δ s = -x
    simp
  · intro s
    obtain ⟨ℓ, hℓ, hAtG, hAtB⟩ := hsupports s
    refine ⟨ℓ, hℓ, hAtG, hAtB.1, ?_⟩
    rcases hAtB.2 with hlo | hhi
    · right
      intro y hy
      simpa using hlo (-y) hy
    · left
      intro y hy
      simpa using hhi (-y) hy

end

end OMA.R_mo_296585_R1
