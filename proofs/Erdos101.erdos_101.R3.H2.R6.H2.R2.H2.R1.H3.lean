import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1

-- Credit: @zy32tang
/-
A nonempty coordinate fiber is the injective image of a pencil line
with its pole erased. Compute its size before using the five-point cap.
No formula for the map or choice of coordinate is required.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H3 := by
  intro T L r f i U S cap hr hL baseline inj coord
  obtain ⟨a, b, _, rfl⟩ := baseline
  let points (x : ℝ²) := T.filter (fun y => y ∈ line[ℝ,r,x])
  let fiber (t : ℝ) := S.filter (fun y => y.ofLp i = t)
  have count (x : ℝ²) (hx : x ∈ U) :
      (fiber ((f x).ofLp i)).card + 1 = (points x).card := by
    have retained : (points x).erase r ⊆ U := by
      intro y hy
      obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyT, hyM⟩ := Finset.mem_filter.mp hy'
      refine Finset.mem_filter.mpr ⟨hyT, fun hyL => ?_⟩
      have e : line[ℝ,r,x] = line[ℝ,a,b] :=
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hyM (left_mem_affineSpan_pair ..) hne).symm.trans
          (affineSpan_pair_eq_of_mem_of_mem_of_ne hyL hL hne)
      exact (Finset.mem_filter.mp hx).2 (e ▸ right_mem_affineSpan_pair ℝ r x)
    have eq : fiber ((f x).ofLp i) = ((points x).erase r).image f := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyS, he⟩ := Finset.mem_filter.mp hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyS
        obtain ⟨hzT, hzL⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
          ⟨fun h => hzL (h.symm ▸ hL), Finset.mem_filter.mpr
            ⟨hzT, (coord x hx z hz).mp he⟩⟩, rfl⟩
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hu := retained hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hu,
          (coord x hx z hu).mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2⟩
    have pole : r ∈ points x := Finset.mem_filter.mpr ⟨hr, left_mem_affineSpan_pair ..⟩
    rw [eq, Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr retained))]
    exact Finset.card_erase_add_one pole
  constructor
  · intro t
    change (fiber t).card ≤ 3
    by_cases empty : fiber t = ∅
    · simp [empty]
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hyS, hyt⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyS
    have col : Collinear ℝ (line[ℝ,r,x] : Set ℝ²) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ r x
    rw [← hyt]
    by_contra! h
    have five : 5 ≤ (points x).card := by have := count x hx; omega
    obtain ⟨D, hD, hd⟩ := Finset.exists_subset_card_eq five
    exact cap D (fun _ hz => (Finset.mem_filter.mp (hD hz)).1) D.finite_toSet
      (by rw [Set.ncard_coe_finset, hd]) (col.subset fun _ hz => (Finset.mem_filter.mp (hD hz)).2)
  · intro x hx rich
    have eq : (↑(points x) : Set ℝ²) = (line[ℝ,r,x] : Set ℝ²) ∩ T := by
      ext y
      simp [points, and_comm]
    have four : (points x).card = 4 := by
      rw [← Set.ncard_coe_finset, eq]
      exact rich.2
    change (fiber ((f x).ofLp i)).card = 3
    have := count x hx
    omega
