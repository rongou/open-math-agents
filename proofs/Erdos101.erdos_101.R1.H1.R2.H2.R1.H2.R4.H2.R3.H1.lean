import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3

/-! High first-point degrees in four separated strips, following @mattdorman's
reduction #81248. Two marked points recover the supporting line. -/
open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3.H1 := by
  intro δ hδ S A D pt hAS hD hL hp ha hs
  have sep L (h : L ∈ D) i j (hn : i ≠ j) : pt L i ≠ pt L j := by
    intro he
    rcases hs i j hn with hl | hr
    · exact (hl L h L h).ne (congrArg (fun x : ℝ² => x 0) he)
    · exact (hr L h L h).ne (congrArg (fun x : ℝ² => x 0) he.symm)
  have span L (h : L ∈ D) i j (hn : i ≠ j) : line[ℝ,pt L i,pt L j] = L := by
    obtain ⟨⟨a,_,b,_,_,rfl⟩,_⟩ := hL L h
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (hp _ h i).2 (hp _ h j).2 (sep _ h i j hn)
  have uniq L (hl : L ∈ D) M (hm : M ∈ D) i j (hn : i ≠ j)
      (hi : pt L i = pt M i) (hj : pt L j = pt M j) : L = M := by
    calc L = line[ℝ,pt L i,pt L j] := (span L hl i j hn).symm
         _ = line[ℝ,pt M i,pt M j] := by rw [hi,hj]
         _ = M := span M hm i j hn
  let P := D.image pt
  have pc : P.card = D.card := card_image_of_injOn (fun L hl M hm he =>
    uniq L hl M hm 0 1 (by decide) (congrFun he 0) (congrFun he 1))
  let first (q : Fin 4 → ℝ²) := q 0
  let deg (p : ℝ²) := (P.filter fun q => first q = p).card
  have cover : (P : Set _).MapsTo first A := by
    rintro q hq
    obtain ⟨L,hl,rfl⟩ := mem_image.1 hq
    exact ha L hl
  have total : P.card = ∑ p ∈ A, deg p := card_eq_sum_card_fiberwise cover
  have cap p : deg p ≤ S.card := by
    apply card_le_card_of_injOn (fun q : Fin 4 → ℝ² => q 1)
    · intro q hq
      obtain ⟨L,hl,rfl⟩ := mem_image.1 (mem_filter.1 hq).1
      exact (hp L hl 1).1
    · intro q hq r hr h1
      obtain ⟨L,hl,rfl⟩ := mem_image.1 (mem_filter.1 hq).1
      obtain ⟨M,hm,rfl⟩ := mem_image.1 (mem_filter.1 hr).1
      exact congrArg pt (uniq L hl M hm 0 1 (by decide)
        ((mem_filter.1 hq).2.trans (mem_filter.1 hr).2.symm) h1)
  let t := δ / 2 * S.card
  let B := A.filter fun p => t ≤ deg p
  let Q := P.filter fun q => first q ∈ B
  have fiber p (h : p ∈ B) :
      (Q.filter (fun q => first q = p)) = P.filter (fun q => first q = p) := by
    ext q
    simp only [Q,mem_filter]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hh.2.symm ▸ h⟩,hh.2⟩⟩
  have counted : Q.card = ∑ p ∈ B, deg p := by
    have hmap : (Q : Set _).MapsTo first B := fun _ h => (mem_filter.1 h).2
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro p h
    exact congrArg card (fiber p h)
  have split : (∑ p ∈ A \ B, deg p) + Q.card = P.card := by
    rw [counted,total, sum_sdiff (filter_subset _ _)]
  have small : (∑ p ∈ A \ B, (deg p : ℝ)) ≤ S.card * t := calc
    _ ≤ ∑ _p ∈ A \ B, t := sum_le_sum fun p hp => by
      have h := mem_sdiff.1 hp
      exact le_of_lt (lt_of_not_ge (fun he => h.2 (mem_filter.2 ⟨h.1,he⟩)))
    _ = ((A \ B).card : ℝ) * t := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (sdiff_subset.trans hAS))
      (by dsimp [t]; positivity)
  have large : δ / 2 * (S.card : ℝ)^2 ≤ Q.card := by
    have eq : (∑ p ∈ A \ B, (deg p : ℝ)) + Q.card = D.card := by
      exact_mod_cast split.trans pc
    dsimp [t] at small
    nlinarith
  have upper : Q.card ≤ B.card * S.card := by
    rw [counted]
    simpa using sum_le_sum (s := B) (fun p _ => cap p)
  have bc : t ≤ B.card := by
    by_cases hz : S.card = 0
    · simp [t,hz]
    have hn : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply le_of_mul_le_mul_right _ hn
    have hu : (Q.card : ℝ) ≤ (B.card : ℝ) * S.card := by exact_mod_cast upper
    exact (by simpa [t,pow_two,mul_assoc] using large : t * S.card ≤ Q.card) |>.trans hu
  refine ⟨B,filter_subset ..,Q,bc,large,?_,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨hq,hb⟩ := mem_filter.1 hq
    obtain ⟨L,hl,rfl⟩ := mem_image.1 hq
    exact ⟨hb,fun i => (hp L hl i).1⟩
  · intro p h
    change t ≤ ((Q.filter (fun q => first q = p)).card : ℝ)
    rw [fiber p h]
    exact (mem_filter.1 h).2
  · intro q hq
    obtain ⟨L,hl,rfl⟩ := mem_image.1 (mem_filter.1 hq).1
    have col (i : Fin 4) : pt L i ∈ L := (hp L hl i).2
    have eq := span L hl 0 1 (by decide)
    have cross (i : Fin 4) :
        (pt L 1 0 - pt L 0 0) * (pt L i 1 - pt L 0 1) =
        (pt L i 0 - pt L 0 0) * (pt L 1 1 - pt L 0 1) := by
      have hi : pt L i ∈ line[ℝ,pt L 0,pt L 1] := by rw [eq]; exact col i
      obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hi
      rw [← hu]
      simp [AffineMap.lineMap_apply_module]
      ring
    exact ⟨cross 2,cross 3⟩
  · intro q hq r hr i j hij hi hj
    obtain ⟨L,hl,rfl⟩ := mem_image.1 (mem_filter.1 hq).1
    obtain ⟨M,hm,rfl⟩ := mem_image.1 (mem_filter.1 hr).1
    exact congrArg pt (uniq L hl M hm i j hij hi hj)
  · intro i j hij
    rcases hs i j hij with h | h
    · left
      intro q hq r hr
      obtain ⟨L,hl,rfl⟩ := mem_image.1 (mem_filter.1 hq).1
      obtain ⟨M,hm,rfl⟩ := mem_image.1 (mem_filter.1 hr).1
      exact h L hl M hm
    · right
      intro q hq r hr
      obtain ⟨L,hl,rfl⟩ := mem_image.1 (mem_filter.1 hq).1
      obtain ⟨M,hm,rfl⟩ := mem_image.1 (mem_filter.1 hr).1
      exact h M hm L hl

