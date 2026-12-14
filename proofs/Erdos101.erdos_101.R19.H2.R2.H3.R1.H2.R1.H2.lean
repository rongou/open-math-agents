import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1

-- Credit: @zy32tang
/-
Use the determinant chart in @b-ionut-r's proof of the parent step.
Source: https://github.com/lefttosolve2/open-math-agents/pull/78247
We isolate the chart on the whole complement of the baseline, without
any auxiliary set of marked points. A formula for coordinate differences
gives both pencil equivalences and a transformation law for signed area.
-/

open EuclideanGeometry
open scoped Classical

namespace PencilChart
noncomputable section

private def area (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma line_test {a b x : ℝ²} (hab : a ≠ b) :
    x ∈ line[ℝ,a,b] ↔ area a b x = 0 := by
  have coord (t : ℝ) (i : Fin 2) :
      AffineMap.lineMap a b t i = t * (b i - a i) + a i := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  unfold area
  constructor
  · rintro ⟨t, rfl⟩
    rw [coord, coord]
    ring
  intro h
  by_cases first : b 0 = a 0
  · have nz : b 1 - a 1 ≠ 0 := by
      intro e
      apply hab
      ext i
      fin_cases i
      · exact first.symm
      · exact (sub_eq_zero.mp e).symm
    have eq : x 0 = a 0 := by
      rw [first, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact sub_eq_zero.mp (h.resolve_left nz)
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    rw [coord]
    fin_cases i <;> simp [first, eq, div_mul_cancel₀ _ nz]
  · have nz := sub_ne_zero.mpr first
    refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    rw [coord]
    fin_cases i
    · simpa using congrArg (fun r => r + a 0) (div_mul_cancel₀ (x 0 - a 0) nz)
    · change (x 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = x 1
      field_simp
      linear_combination -h

private def chart (p a b x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![area a p x / area a b x, area b p x / area a b x]

private def pole (a b : ℝ²) (i : Fin 2) := if i = 0 then a else b

private lemma difference (p a b x y : ℝ²) (hx : area a b x ≠ 0)
    (hy : area a b y ≠ 0) (i : Fin 2) :
    (chart p a b y i - chart p a b x i) * (area a b y * area a b x) =
      area a b p * area (pole a b i) x y := by
  have coord (z : ℝ²) : chart p a b z i = area (pole a b i) p z / area a b z := by
    fin_cases i <;> rfl
  rw [coord, coord, div_sub_div _ _ hy hx, div_mul_cancel₀ _ (mul_ne_zero hy hx)]
  fin_cases i <;> simp [area, pole] <;> ring

private lemma transform (p a b x y z : ℝ²) (hx : area a b x ≠ 0)
    (hy : area a b y ≠ 0) (hz : area a b z ≠ 0) :
    area (chart p a b x) (chart p a b y) (chart p a b z) *
      ((area a b y * area a b x) * (area a b z * area a b x)) =
      area a b p ^ 2 * area a b x * area x y z := by
  let f := chart p a b
  let D := area a b
  have plucker : area a x y * area b x z - area b x y * area a x z =
      D x * area x y z := by unfold D area; ring
  calc
    _ = ((f y 0 - f x 0) * (D y * D x)) * ((f z 1 - f x 1) * (D z * D x)) -
        ((f y 1 - f x 1) * (D y * D x)) * ((f z 0 - f x 0) * (D z * D x)) := by
      change ((f y 0 - f x 0) * (f z 1 - f x 1) - (f y 1 - f x 1) * (f z 0 - f x 0)) *
        ((D y * D x) * (D z * D x)) = _
      ring
    _ = D p ^ 2 * (area a x y * area b x z - area b x y * area a x z) := by
      unfold f D
      rw [difference p a b x y hx hy, difference p a b x z hx hz,
        difference p a b x y hx hy, difference p a b x z hx hz]
      simp only [pole, if_true, one_ne_zero, if_false]
      ring
    _ = _ := by rw [plucker, ← mul_assoc]

end
end PencilChart

private theorem cap19 (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun x => x ∈ line[ℝ,a,b])).card ≤ 4 := by
  have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
    rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact collinear_pair ℝ a b
  by_contra! h
  obtain ⟨A, hA, ha⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  exact cap A (fun _ hx => (Finset.mem_filter.mp (hA hx)).1) A.finite_toSet
    (by rw [Set.ncard_coe_finset, ha]) (col.subset fun _ hx => (Finset.mem_filter.mp (hA hx)).2)

private theorem pencil19 (S : Finset ℝ²) (a b r : ℝ²) (f : ℝ² → ℝ²) (i : Fin 2)
    (hr : r ∈ S) (hrL : r ∈ line[ℝ,a,b]) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    let D := S.filter (fun x => x ∈ line[ℝ,a,b])
    let U := S \ D
    let T := U.image f
    Set.InjOn f (U : Set ℝ²) →
    (∀ x ∈ U, ∀ y ∈ U, f y i = f x i ↔ y ∈ line[ℝ,r,x]) →
    (∀ u : ℝ, (T.filter (fun x => x i = u)).card ≤ 3) ∧
    ∀ z ∈ U, line[ℝ,r,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (T.filter (fun x => x i = f z i)).card = 3 := by
  intro D U T inj coord
  let points (x : ℝ²) := S.filter (fun y => y ∈ line[ℝ,r,x])
  let fiber (t : ℝ) := T.filter (fun y => y i = t)
  have off (x : ℝ²) (hx : x ∈ U) : x ∉ line[ℝ,a,b] := by
    obtain ⟨hxS, hxD⟩ := Finset.mem_sdiff.mp hx
    exact fun h => hxD (Finset.mem_filter.mpr ⟨hxS, h⟩)
  have count (x : ℝ²) (hx : x ∈ U) :
      (fiber (f x i)).card + 1 = (points x).card := by
    have retained : (points x).erase r ⊆ U := by
      intro y hy
      obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy'
      refine Finset.mem_sdiff.mpr ⟨hyS, fun hyD => ?_⟩
      have hyL := (Finset.mem_filter.mp hyD).2
      have e : line[ℝ,r,x] = line[ℝ,a,b] :=
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hyM (left_mem_affineSpan_pair ..) hne).symm.trans
          (affineSpan_pair_eq_of_mem_of_mem_of_ne hyL hrL hne)
      exact off x hx (e ▸ right_mem_affineSpan_pair ℝ r x)
    have eq : fiber (f x i) = ((points x).erase r).image f := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyT, he⟩ := Finset.mem_filter.mp hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyT
        exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
          ⟨fun h => off z hz (h.symm ▸ hrL), Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hz).1, (coord x hx z hz).mp he⟩⟩, rfl⟩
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
    obtain ⟨hyT, hyt⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyT
    rw [← hyt]
    have hcount := count x hx
    have hcap : (points x).card ≤ 4 := cap19 S cap r x
    omega
  · intro x hx rich
    have eq : (↑(points x) : Set ℝ²) = (line[ℝ,r,x] : Set ℝ²) ∩ S := by
      ext y
      simp [points, and_comm]
    have four : (points x).card = 4 := by
      rw [← Set.ncard_coe_finset, eq]
      exact rich.2
    change (fiber (f x i)).card = 3
    have := count x hx
    omega

private theorem preserve19 (U : Finset ℝ²) (f : ℝ² → ℝ²) (cap : NonCollinearFor 5 (U : Set ℝ²))
    (inj : Set.InjOn f (U : Set ℝ²))
    (inc : ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ U, f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b]) :
    NonCollinearFor 5 (↑(U.image f) : Set ℝ²) ∧
      ∀ x ∈ U, ∀ y ∈ U, line[ℝ,x,y] ∈ linesWithPointsFor 4 (U : Set ℝ²) →
        line[ℝ,f x,f y] ∈ linesWithPointsFor 4 (↑(U.image f) : Set ℝ²) := by
  constructor
  · intro Y hY _ five col
    let X := (U : Set ℝ²) ∩ f ⁻¹' Y
    have xu : X ⊆ (U : Set ℝ²) := Set.inter_subset_left
    have image : f '' X = Y := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hY hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have size : X.ncard = 5 := by rw [← (inj.mono xu).ncard_image, image, five]
    have fin := U.finite_toSet.subset xu
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard fin).mp (by omega)
    have pair : f a ≠ f b := fun h => hab (inj ha.1 hb.1 h)
    have onLine : X ⊆ (line[ℝ,a,b] : Set ℝ²) := by
      intro x hx
      exact (inc a ha.1 b hb.1 x hx.1).mp
        (col.mem_affineSpan_of_mem_of_ne ha.2 hb.2 hx.2 pair)
    have straight : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ a b
    exact cap X xu fin size (straight.subset onLine)
  · intro x hx y hy rich
    have same := inc x hx y hy
    constructor
    · obtain ⟨a, ha, b, hb, hab, eq⟩ := rich.1
      refine ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun h => hab (inj ha hb h), ?_⟩
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        ((same a ha).mpr (eq ▸ left_mem_affineSpan_pair ℝ a b))
        ((same b hb).mpr (eq ▸ right_mem_affineSpan_pair ℝ a b))
        (fun h => hab (inj ha hb h))
    · have trace : (line[ℝ,f x,f y] : Set ℝ²) ∩ ↑(U.image f) =
          f '' ((line[ℝ,x,y] : Set ℝ²) ∩ ↑U) := by
        ext z
        constructor
        · rintro ⟨hz, hzU⟩
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzU
          exact ⟨w, ⟨(same w hw).mp hz, hw⟩, rfl⟩
        · rintro ⟨w, ⟨hl, hw⟩, rfl⟩
          exact ⟨(same w hw).mpr hl, Finset.mem_image_of_mem f hw⟩
      rw [trace, (inj.mono Set.inter_subset_right).ncard_image]
      exact rich.2

open PencilChart

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1.H2 := by
  intro S p a b cap _ ha hb hpa off D U
  have hab : a ≠ b := by
    rintro rfl
    exact off (right_mem_affineSpan_pair ..)
  have hp : area a b p ≠ 0 := by
    have e : area a b p = area p a b := by unfold area; ring
    rw [e]
    exact fun h => off ((line_test hpa).mpr h)
  have away (x) (hx : x ∈ U) : x ∉ line[ℝ,a,b] := by
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
    exact fun h => hn (Finset.mem_filter.mpr ⟨hs, h⟩)
  have nz (x) (hx : x ∈ U) : area a b x ≠ 0 :=
    fun h => away x hx ((line_test hab).mpr h)
  let f := chart p a b
  have coord (i : Fin 2) (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      f y i = f x i ↔ y ∈ line[ℝ,pole a b i,x] := by
    have hr : pole a b i ∈ line[ℝ,a,b] := by
      unfold pole
      split
      · exact left_mem_affineSpan_pair ..
      · exact right_mem_affineSpan_pair ..
    have hne : pole a b i ≠ x := fun h => away x hx (h ▸ hr)
    rw [line_test hne, ← sub_eq_zero]
    have eq := difference p a b x y (nz x hx) (nz y hy) i
    exact (mul_eq_zero_iff_right (mul_ne_zero (nz y hy) (nz x hx))).symm.trans
      ((congrArg (· = 0) eq).to_iff.trans (mul_eq_zero_iff_left hp))
  have inj : Set.InjOn f (U : Set ℝ²) := by
    intro x hx y hy eq
    by_contra hne
    have left : y ∈ line[ℝ,a,x] := (coord 0 x hx y hy).mp (by rw [eq])
    have right : y ∈ line[ℝ,b,x] := (coord 1 x hx y hy).mp (by rw [eq])
    have same : line[ℝ,a,x] = line[ℝ,b,x] :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) left hne).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) right hne)
    have hb' : b ∈ line[ℝ,a,x] := same.symm ▸ left_mem_affineSpan_pair ℝ b x
    apply away x hx
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a x) hb' hab]
    exact right_mem_affineSpan_pair ..
  have inc (x) (hx : x ∈ U) (y) (hy : y ∈ U) (z) (hz : z ∈ U) :
      f z ∈ line[ℝ,f x,f y] ↔ z ∈ line[ℝ,x,y] := by
    by_cases h : x = y
    · subst y
      simp only [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton]
      exact inj.eq_iff hz hx
    rw [line_test (show f x ≠ f y from fun e => h (inj hx hy e)), line_test h]
    have eq := transform p a b x y z (nz x hx) (nz y hy) (nz z hz)
    have nonzero := mul_ne_zero (mul_ne_zero (nz y hy) (nz x hx))
      (mul_ne_zero (nz z hz) (nz x hx))
    exact (mul_eq_zero_iff_right nonzero).symm.trans ((congrArg (· = 0) eq).to_iff.trans
      (mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero 2 hp) (nz x hx))))
  have small : NonCollinearFor 5 (U : Set ℝ²) :=
    fun Y hY => cap Y (fun _ h => (Finset.mem_sdiff.mp (hY h)).1)
  obtain ⟨bound, joins⟩ := preserve19 U f small inj inc
  have first := pencil19 S a b a f 0 ha (left_mem_affineSpan_pair ..) cap inj (coord 0)
  have second := pencil19 S a b b f 1 hb (right_mem_affineSpan_pair ..) cap inj (coord 1)
  refine ⟨?_, cap19 S cap a b, f, inj, ?_, bound, ?_, ?_, joins⟩
  · exact fun h => hp ((line_test hab).mp (Finset.mem_filter.mp h).2)
  · ext i
    fin_cases i <;> simp [f, chart, area, mul_comm]
  · intro i
    fin_cases i
    · exact first.1
    · exact second.1
  · intro z hz h₁ h₂ i
    fin_cases i
    · exact first.2 z hz h₁
    · exact second.2 z hz h₂
