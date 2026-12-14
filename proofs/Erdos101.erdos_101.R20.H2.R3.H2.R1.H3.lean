import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1

/-! Transport of finite point-line incidences under a collinearity-preserving relabelling. -/
open EuclideanGeometry
open scoped Classical

private lemma incidenceTriple (p a b : ℝ²) (hab : a ≠ b) :
    p ∈ line[ℝ,a,b] ↔ Collinear ℝ ({p,a,b} : Set ℝ²) := by
  constructor
  · intro hp
    rw [collinear_insert_iff_of_mem_affineSpan hp]
    exact collinear_pair ℝ a b
  · intro h
    exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1.H3 := by
  classical
  intro T f inj coll b cap deg
  let U := T.image f
  have transport (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
      ∃ M ∈ linesWithPointsFor 4 (U : Set ℝ²), ∀ p ∈ T, f p ∈ M ↔ p ∈ L := by
    obtain ⟨⟨a, ha, d, hd, had, rfl⟩, hc⟩ := hL
    let M := line[ℝ,f a,f d]
    have inc (p : ℝ²) (hp : p ∈ T) : f p ∈ M ↔ p ∈ line[ℝ,a,d] := by
      rw [incidenceTriple _ _ _ (inj.ne had), incidenceTriple _ _ _ had]
      have h := coll ({p,a,d} : Set ℝ²) (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      simpa only [Set.image_insert_eq, Set.image_singleton] using h
    refine ⟨M, ⟨⟨f a, Finset.mem_image_of_mem _ ha, f d, Finset.mem_image_of_mem _ hd,
      inj.ne had, rfl⟩, ?_⟩, inc⟩
    have he : (M : Set ℝ²) ∩ U = f '' (((line[ℝ,a,d] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ T) := by
      ext y
      constructor
      · rintro ⟨hm, hu⟩
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
        exact ⟨p, ⟨(inc p hp).1 hm, hp⟩, rfl⟩
      · rintro ⟨p, ⟨hl,hp⟩, rfl⟩
        exact ⟨(inc p hp).2 hl, Finset.mem_image_of_mem _ hp⟩
    rw [he, Set.ncard_image_of_injective _ inj]
    exact hc
  refine ⟨?_, ?_, fun L hL => ?_⟩
  · intro s hs _ hcard hcol
    let t := (T : Set ℝ²) ∩ f ⁻¹' s
    have he : f '' t = s := by
      ext y
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact hp.2
      · intro hy
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hs hy)
        exact ⟨p, ⟨hp,hy⟩,rfl⟩
    rw [← he, Set.ncard_image_of_injective _ inj] at hcard
    exact cap t Set.inter_subset_left (T.finite_toSet.subset Set.inter_subset_left) hcard
      ((coll t Set.inter_subset_left).1 (he ▸ hcol))
  · rintro _ hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨A,hb,hA⟩ := deg p hp
    choose g rich inc using fun L : A => transport L (hA L L.property).2
    have hg : Function.Injective g := by
      intro L K he
      obtain ⟨⟨a,ha,d,hd,had,heL⟩,_⟩ := (hA L L.property).2
      have sub (x : ℝ²) (hx : x ∈ T) (hl : x ∈ L.val) : x ∈ K.val := by
        apply (inc K x hx).1
        rw [← he]
        exact (inc L x hx).2 hl
      have aL : a ∈ L.val := heL ▸ left_mem_affineSpan_pair ℝ a d
      have dL : d ∈ L.val := heL ▸ right_mem_affineSpan_pair ℝ a d
      obtain ⟨⟨u,_,v,_,_,heK⟩,_⟩ := (hA K K.property).2
      apply Subtype.ext
      rw [← heL, ← heK]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (heK ▸ sub a ha aL)
        (heK ▸ sub d hd dL) had
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · simpa [Finset.card_image_of_injective _ hg] using hb
    · rintro _ h
      obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(inc L p hp).2 (hA L L.property).1, rich L⟩
  · obtain ⟨M,hm,inc⟩ := transport L hL
    exact ⟨M,hm,fun p hp => (inc p hp).2⟩
