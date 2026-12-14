import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H1_R1

/-! A generic shear identifies four-point lines with fourfold dual crossings. -/

open EuclideanGeometry
open scoped Classical

private lemma coord_ext {p q : ℝ²} (h : p 0 = q 0) (k : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h
  · exact k

private lemma plane_incidence (t x y : ℝ) (p q : ℝ²)
    (hp : (p 0 + t * p 1) * x + p 1 = y)
    (hq : (q 0 + t * q 1) * x + q 1 = y)
    (hn : (q 0 + t * q 1) - (p 0 + t * p 1) ≠ 0) (r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ (r 0 + t * r 1) * x + r 1 = y := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp [AffineMap.lineMap_apply_module]
    linear_combination (1-s)*hp + s*hq
  · intro hr
    let s := ((r 0 + t * r 1) - (p 0 + t * p 1)) /
      ((q 0 + t * q 1) - (p 0 + t * p 1))
    have hs : s * ((q 0 + t * q 1) - (p 0 + t * p 1)) =
        (r 0 + t * r 1) - (p 0 + t * p 1) := div_mul_cancel₀ _ hn
    have hy : (1-s)*p 1 + s*q 1 = r 1 := by
      linear_combination (1-s)*hp + s*hq - hr - x*hs
    refine ⟨s, coord_ext ?_ ?_⟩ <;> simp [AffineMap.lineMap_apply_module]
    · linear_combination hs - t*hy
    · linear_combination hy

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3_H1_R1.H1 := by
  classical
  intro S cap
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  let u := fun p : ℝ² => p 0 + t * p 1
  have hu : Set.InjOn u (S : Set ℝ²) := by
    intro p hp q hq h
    change p 0 + t * p 1 = q 0 + t * q 1 at h
    by_cases e : p 1 = q 1
    · rw [e] at h
      exact coord_ext (by linarith) e
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr e)).2
      linarith
  let f := fun p : ℝ² => (u p, p 1)
  have hf : Set.InjOn f (S : Set ℝ²) := fun _ hp _ hq h => hu hp hq (congrArg Prod.fst h)
  let A := S.image f
  let B := fun v : ℝ × ℝ => S.filter (fun p => u p * v.1 + p 1 = v.2)
  have count (v : ℝ × ℝ) :
      (A.filter (fun p => p.1 * v.1 + p.2 = v.2)).card = (B v).card := by
    have eq : A.filter (fun p => p.1 * v.1 + p.2 = v.2) = (B v).image f := by
      ext z
      simp [A,B,f]
      grind
    rw [eq, Finset.card_image_of_injOn (hf.mono (Finset.filter_subset ..))]
  let D := linesWithPointsFor 4 (S : Set ℝ²)
  have fin : D.Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ, p,q]) S.finite_toSet).subset
    rintro L ⟨⟨p,hp,q,hq,_,e⟩,_⟩
    exact ⟨p,hp,q,hq,e⟩
  have rep (L : D) : ∃ v : ℝ × ℝ, ∀ r : ℝ², r ∈ L.val ↔ u r * v.1 + r 1 = v.2 := by
    obtain ⟨⟨p,hp,q,hq,ne,e⟩,_⟩ := L.property
    have hn : u q - u p ≠ 0 := sub_ne_zero.mpr (fun h => ne (hu hq hp h).symm)
    let x := (p 1 - q 1) / (u q - u p)
    have hx : x * (u q - u p) = p 1 - q 1 := div_mul_cancel₀ _ hn
    refine ⟨(x,u p*x+p 1), fun r => ?_⟩
    rw [← e]
    exact plane_incidence t x _ p q rfl (by change u q*x+q 1 = u p*x+p 1; linarith only [hx]) hn r
  choose v hv using rep
  have vi : Function.Injective v := by
    intro L M h
    apply Subtype.ext
    ext r
    rw [hv L, hv M, h]
  let := fin.fintype
  let W := Finset.univ.image v
  refine ⟨A,W,Finset.card_image_of_injOn hf, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg f (hu hp hq h)

  · intro x y
    rw [count (x,y)]
    by_contra! bad
    obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq (show 5 ≤ (B (x,y)).card by omega)
    obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    have mem := fun r (hr : r ∈ T) => Finset.mem_filter.mp (hT hr)
    have hn := sub_ne_zero.mpr (fun h => ne (hu (mem q hq).1 (mem p hp).1 h).symm)
    apply cap T (fun r hr => (mem r hr).1) T.finite_toSet (by simpa using hc)
    apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).2
    refine ⟨p, q -ᵥ p, ?_⟩
    intro r hr
    have h := (plane_incidence t x y p q (mem p hp).2 (mem q hq).2 hn r).2 (mem r hr).2
    obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    exact ⟨s, hs.symm⟩
  · intro z hz
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hz
    rw [count, ← Set.ncard_coe_finset]
    have eq : (↑(B (v L)) : Set ℝ²) = (L.val : Set ℝ²) ∩ S := by
      ext r
      simp [B,hv L,and_comm]
    rw [eq]
    exact L.property.2
  · simp [W,Finset.card_image_of_injective _ vi,Set.ncard, D]
