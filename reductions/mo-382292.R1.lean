import OMAStatements.S_mo_382292

-- Credit: @Deldor14
-- The polygonal witness construction and the 151 bound were suggested by
-- @Sebaci in the problem notes. The construction below needs witnesses only for
-- intersections of at most three sets, and preserves every subfamily's piercing number.

namespace OMA.R_mo_382292_R1

/-- Pairwise intersecting polygonal families with more than 150 members. -/
def H1 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (V : ι → Finset (EuclideanSpace ℝ (Fin 2))),
    150 < I.card →
    (∀ a ∈ I, ∀ b ∈ I, ((convexHull ℝ (V a : Set (EuclideanSpace ℝ (Fin 2)))) ∩
      convexHull ℝ (V b : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) →
    (∀ G ⊆ I, G.card ≤ 100 → ∃ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ∀ a ∈ G, ∃ j, p j ∈ convexHull ℝ (V a : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ a ∈ I, ∃ j, p j ∈ convexHull ℝ (V a : Set (EuclideanSpace ℝ (Fin 2)))

/-- If two polygons are disjoint, the two local points can be anchored, in order,
in those polygons; only the other 98 indices need be tested. -/
def H2 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (V : ι → Finset (EuclideanSpace ℝ (Fin 2))),
    150 < I.card → ∀ a ∈ I, ∀ b ∈ I,
    Disjoint (convexHull ℝ (V a : Set (EuclideanSpace ℝ (Fin 2)))) (convexHull ℝ (V b : Set (EuclideanSpace ℝ (Fin 2)))) →
    (∀ G ⊆ I, G.card ≤ 98 → ∃ x ∈ convexHull ℝ (V a : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ y ∈ convexHull ℝ (V b : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ i ∈ G, x ∈ convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2))) ∨
          y ∈ convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ i ∈ I, ∃ j, p j ∈ convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2)))

lemma through_150 {ι E : Type} (I : Finset ι) (S : ι → Set E)
    (lo : 100 ≤ I.card) (hi : I.card ≤ 150)
    (localTwo : ∀ G ⊆ I, G.card ≤ 100 → ∃ p : Fin 2 → E, ∀ a ∈ G, ∃ j, p j ∈ S a) :
    ∃ p : Fin 3 → E, ∀ a ∈ I, ∃ j, p j ∈ S a := by
  classical
  obtain ⟨G, hGI, hG⟩ := Finset.exists_subset_card_eq lo
  obtain ⟨p, hp⟩ := localTwo G hGI hG.le
  let L := G.filter (fun a => p 0 ∈ S a)
  have pick : ∃ T ⊆ G, 50 ≤ T.card ∧ ∃ x, ∀ a ∈ T, x ∈ S a := by
    by_cases h : 50 ≤ L.card
    · exact ⟨L, Finset.filter_subset _ _, h, p 0, fun a ha => (Finset.mem_filter.mp ha).2⟩
    · refine ⟨G \ L, Finset.sdiff_subset, ?_, p 1, ?_⟩
      · rw [Finset.card_sdiff_of_subset (show L ⊆ G from Finset.filter_subset _ _)]
        omega
      · intro a ha
        obtain ⟨haG, haL⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨j, hj⟩ := hp a haG
        fin_cases j
        · exact (haL (Finset.mem_filter.mpr ⟨haG, hj⟩)).elim
        · exact hj
  obtain ⟨T, hTG, ht, x, hx⟩ := pick
  have hrem : (I \ T).card ≤ 100 := by
    rw [Finset.card_sdiff_of_subset (hTG.trans hGI)]
    omega
  obtain ⟨q, hq⟩ := localTwo _ Finset.sdiff_subset hrem
  refine ⟨Fin.cases x q, fun a ha => ?_⟩
  by_cases ht : a ∈ T
  · exact ⟨0, hx a ht⟩
  · obtain ⟨j, hj⟩ := hq a (Finset.mem_sdiff.mpr ⟨ha, ht⟩)
    exact ⟨j.succ, by simpa using hj⟩

/-- Choose a single point for each nonempty intersection of at most three
members. The convex hull of each member's witnesses has the same nerve. -/
lemma polygonal_model {ι : Type} (I : Finset ι) (S : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hcv : ∀ i ∈ I, Convex ℝ (S i)) :
    ∃ V : ι → Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ i ∈ I, convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S i) ∧
      ∀ G ⊆ I, (⋂ i ∈ G, S i).Nonempty →
        (⋂ i ∈ G, convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  classical
  let w (T : Finset ι) : EuclideanSpace ℝ (Fin 2) :=
    if h : (⋂ i ∈ T, S i).Nonempty then h.choose else 0
  have hw {T : Finset ι} (h : (⋂ i ∈ T, S i).Nonempty) :
      ∀ i ∈ T, w T ∈ S i := by
    simp only [w, dif_pos h]
    exact Set.mem_iInter₂.mp h.choose_spec
  let valid := I.powerset.filter (fun T => T.card ≤ 3 ∧ (⋂ i ∈ T, S i).Nonempty)
  let V (i : ι) := (valid.filter (fun T => i ∈ T)).image w
  refine ⟨V, ?_, ?_⟩
  · intro i hi
    apply convexHull_min _ (hcv i hi)
    intro x hx
    obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp (show x ∈ V i from hx)
    obtain ⟨hvalid, hiT⟩ := Finset.mem_filter.mp ht
    exact hw (Finset.mem_filter.mp hvalid).2.2 i hiT
  · intro G hGI hG
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => convex_convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2))))
    intro T hTG hcard
    have hc : T.card ≤ 3 := by simpa using hcard
    obtain ⟨x, hx⟩ := hG
    have ht : (⋂ i ∈ T, S i).Nonempty := ⟨x, by
      simp only [Set.mem_iInter] at hx ⊢
      exact fun i hi => hx i (hTG hi)⟩
    refine ⟨w T, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    apply subset_convexHull
    apply Finset.mem_image.mpr
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hTG.trans hGI), hc, ht⟩, hi⟩, rfl⟩

lemma transfer {ι E : Type} (I : Finset ι) (S P : ι → Set E)
    (nerve : ∀ G ⊆ I, (⋂ i ∈ G, S i).Nonempty → (⋂ i ∈ G, P i).Nonempty)
    {G : Finset ι} (hGI : G ⊆ I) {k : ℕ} (p : Fin k → E)
    (hp : ∀ a ∈ G, ∃ j, p j ∈ S a) :
    ∃ q : Fin k → E, ∀ a ∈ G, ∃ j, q j ∈ P a := by
  classical
  let C (j : Fin k) := G.filter (fun a => p j ∈ S a)
  have hx (j : Fin k) : ∃ x, ∀ a ∈ C j, x ∈ P a := by
    apply Set.nonempty_iInter₂.mp
    apply nerve _ ((Finset.filter_subset _ _).trans hGI)
    exact ⟨p j, by simpa only [Set.mem_iInter] using
      (fun a (ha : a ∈ C j) => (Finset.mem_filter.mp ha).2)⟩
  choose q hq using hx
  refine ⟨q, fun a ha => ?_⟩
  obtain ⟨j, hj⟩ := hp a ha
  exact ⟨j, hq j a (Finset.mem_filter.mpr ⟨ha, hj⟩)⟩

lemma anchored {ι E : Type} (I : Finset ι) (P : ι → Set E)
    (h : ∀ G ⊆ I, G.card ≤ 100 → ∃ p : Fin 2 → E, ∀ i ∈ G, ∃ j, p j ∈ P i)
    {a b : ι} (ha : a ∈ I) (hb : b ∈ I) (hd : Disjoint (P a) (P b)) :
    ∀ G ⊆ I, G.card ≤ 98 → ∃ x ∈ P a, ∃ y ∈ P b, ∀ i ∈ G, x ∈ P i ∨ y ∈ P i := by
  classical
  intro G hGI hsize
  let T := insert a (insert b G)
  have hTI : T ⊆ I := Finset.insert_subset ha (Finset.insert_subset hb hGI)
  have hT : T.card ≤ 100 := by
    have h₁ := Finset.card_insert_le a (insert b G)
    have h₂ := Finset.card_insert_le b G
    dsimp [T]
    omega
  obtain ⟨p, hp⟩ := h T hTI hT
  obtain ⟨u, hu⟩ := hp a (by simp [T])
  obtain ⟨v, hv⟩ := hp b (by simp [T])
  have huv : u ≠ v := by
    rintro rfl
    exact Set.disjoint_left.mp hd hu hv
  refine ⟨p u, hu, p v, hv, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := hp i (by simp [T, hi])
  have : j = u ∨ j = v := by omega
  rcases this with rfl | rfl
  · exact Or.inl hj
  · exact Or.inr hj

theorem main : H1 → H2 → type_of% @OMA.S_mo_382292.main := by
  classical
  intro hpair hdis F lo hcv htwo
  have small : ∀ G ⊆ F, G.card ≤ 100 → ∃ p : Fin 2 → EuclideanSpace ℝ (Fin 2), ∀ a ∈ G, ∃ j, p j ∈ a := by
    intro G hG hsize
    obtain ⟨T, hGT, hTF, ht⟩ := Finset.exists_subsuperset_card_eq hG hsize lo
    obtain ⟨p, hp⟩ := htwo T hTF ht
    exact ⟨p, fun a ha => hp a (hGT ha)⟩
  by_cases hsize : F.card ≤ 150
  · exact through_150 F id lo hsize small
  obtain ⟨V, hVF, hnerve⟩ := polygonal_model F id hcv
  let P (a : Set (EuclideanSpace ℝ (Fin 2))) := convexHull ℝ (V a : Set (EuclideanSpace ℝ (Fin 2)))
  have polyTwo : ∀ G ⊆ F, G.card ≤ 100 → ∃ p : Fin 2 → EuclideanSpace ℝ (Fin 2), ∀ a ∈ G, ∃ j, p j ∈ P a := by
    intro G hG hsize
    obtain ⟨p, hp⟩ := small G hG hsize
    exact transfer F id P hnerve hG p hp
  have hlarge := Nat.lt_of_not_ge hsize
  have polyThree : ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ a ∈ F, ∃ j, p j ∈ P a := by
    by_cases h : ∀ a ∈ F, ∀ b ∈ F, (P a ∩ P b).Nonempty
    · exact hpair _ F V hlarge h polyTwo
    · push Not at h
      obtain ⟨a, ha, b, hb, hab⟩ := h
      have hd : Disjoint (P a) (P b) := by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact (Set.not_nonempty_iff_eq_empty.mpr hab) ⟨x, hx, hy⟩
      exact hdis _ F V hlarge a ha b hb hd (anchored F P polyTwo ha hb hd)
  obtain ⟨p, hp⟩ := polyThree
  refine ⟨p, fun a ha => ?_⟩
  obtain ⟨j, hj⟩ := hp a ha
  exact ⟨j, hVF a ha hj⟩

end OMA.R_mo_382292_R1
