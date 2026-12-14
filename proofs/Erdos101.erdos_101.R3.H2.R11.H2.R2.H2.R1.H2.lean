import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R11.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R11.H2.R2.H2.R1
-- H2 := |B| times the number of tuples (y, z, a, x, x') with x, x' distinct in the fibre of a seeing
-- both poles along four-point lines is at most 4 |B|^2 |T| (E + 12 |B| |T|).
-- Proof: a fibre of a lies in {a} and the lines a b (b in B, b /= a), each with at most 4 points of T
-- (no 5 collinear), so it has at most 4 |B| points. Hence the tuple count is at most
-- 4 |B| |T| (sum over x of |D x|): choose (x, y) with y in D x, then x' in the fibre, then z.
-- Edges (x, y) of D whose line meets an anchor a: y lies on line x a (at most 4 choices) unless x = a,
-- so there are at most 5 |B| |T| of them, and the sum of |D x| is at most E + 12 |B| |T|.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101EF2R

lemma cap_line {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

lemma fiber_le {T B : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²)) (f : ℝ² → ℝ²)
    (hf : ∀ x ∈ T, f x ∈ B ∧ (f x = x ∨ ∃ b ∈ B, f x ≠ b ∧ x ∈ line[ℝ,f x,b]))
    (a : ℝ²) (ha : a ∈ B) :
    (T.filter fun x => f x = a).card ≤ 4 * B.card := by
  have hsub : T.filter (fun x => f x = a) ⊆ {a} ∪ (B.erase a).biUnion
      (fun b => T.filter (fun p => p ∈ line[ℝ, a, b])) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxT, hfx⟩ := hx
    rcases (hf x hxT).2 with h | ⟨b, hb, hne, hxl⟩
    · rw [Finset.mem_union, Finset.mem_singleton]
      left
      rw [← hfx, h]
    · rw [Finset.mem_union, Finset.mem_biUnion]
      right
      refine ⟨b, Finset.mem_erase.mpr ⟨fun h => hne (hfx.trans h.symm), hb⟩,
        Finset.mem_filter.mpr ⟨hxT, ?_⟩⟩
      rw [← hfx]
      exact hxl
  have h1 : ((B.erase a).biUnion (fun b => T.filter (fun p => p ∈ line[ℝ, a, b]))).card ≤
      ∑ b ∈ B.erase a, 4 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => cap_line hnc a b)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha] at h1
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_singleton] at h2
  have : 1 ≤ B.card := Finset.card_pos.mpr ⟨a, ha⟩
  have h3 : (B.card - 1) * 4 + 4 = B.card * 4 := by
    obtain ⟨c, hc⟩ : ∃ c, B.card = c + 1 := ⟨B.card - 1, by omega⟩
    rw [hc]; simp; ring
  omega

lemma anchor_le {T : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²)) (x a : ℝ²) :
    (T.filter fun y => x ≠ y ∧ a ∈ line[ℝ,x,y]).card ≤ 4 + if x = a then T.card else 0 := by
  by_cases hxa : x = a
  · rw [if_pos hxa]
    exact (Finset.card_filter_le _ _).trans (by omega)
  · rw [if_neg hxa]
    refine (Finset.card_le_card ?_).trans ((cap_line hnc x a).trans (by omega))
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    rw [affineSpan_pair_eq_of_right_mem_of_ne hy.2.2 (Ne.symm hxa)]
    exact right_mem_affineSpan_pair ℝ x y

lemma dsum {T : Finset ℝ²} (B : Finset ℝ²) (hnc : NonCollinearFor 5 (T : Set ℝ²)) :
    ∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)).card ≤
    (∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ a ∈ B, a ∉ line[ℝ,x,y]).card) + 12 * B.card * T.card := by
  have hx : ∀ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)).card ≤
      (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ a ∈ B, a ∉ line[ℝ,x,y]).card +
      ∑ a ∈ B, (4 + if x = a then T.card else 0) := by
    intro x _
    have hsub : (T.filter fun y => x ≠ y ∧
        line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆
        (T.filter fun y => x ≠ y ∧
        line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        ∀ a ∈ B, a ∉ line[ℝ,x,y]) ∪
        B.biUnion (fun a => T.filter fun y => x ≠ y ∧ a ∈ line[ℝ,x,y]) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      by_cases hall : ∀ a ∈ B, a ∉ line[ℝ,x,y]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy.1, hy.2.1, hy.2.2, hall⟩)
      · push_neg at hall
        obtain ⟨a, ha, hal⟩ := hall
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_filter.mpr ⟨hy.1, hy.2.1, hal⟩⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    gcongr
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => anchor_le hnc x a)
  refine (Finset.sum_le_sum hx).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  rw [Finset.sum_comm]
  calc ∑ a ∈ B, ∑ x ∈ T, (4 + if x = a then T.card else 0)
      ≤ ∑ a ∈ B, (5 * T.card) := by
        gcongr with a ha
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq']
        split_ifs <;> omega
    _ ≤ 12 * B.card * T.card := by
        rw [Finset.sum_const, smul_eq_mul]
        nlinarith

lemma main_count {α : Type} (T B : Finset α) (f : α → α) (D : α → Finset α) (m : ℕ)
    (hD : ∀ x, D x ⊆ T) (hfib : ∀ a ∈ B, (T.filter fun x => f x = a).card ≤ m) :
    ∑ yz ∈ T.offDiag, ∑ a ∈ B,
      ((T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).offDiag).card ≤
      m * T.card * ∑ x ∈ T, (D x).card := by
  calc ∑ yz ∈ T.offDiag, ∑ a ∈ B,
      ((T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).offDiag).card
      ≤ ∑ yz ∈ T.offDiag, ∑ a ∈ B,
        m * (T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).card := by
        gcongr with yz hyz a ha
        rw [Finset.offDiag_card]
        have h1 : (T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).card ≤ m := by
          refine (Finset.card_le_card ?_).trans (hfib a ha)
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        calc _ ≤ (T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).card *
              (T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).card := Nat.sub_le _ _
          _ ≤ m * _ := Nat.mul_le_mul_right _ h1
    _ ≤ ∑ yz ∈ T.offDiag, m * (T.filter fun x => yz.1 ∈ D x).card := by
        gcongr with yz hyz
        rw [← Finset.mul_sum]
        gcongr
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        gcongr with x hx
        by_cases hP : yz.1 ∈ D x
        · rw [if_pos hP]
          calc ∑ a ∈ B, (if f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x then 1 else 0)
              ≤ ∑ a ∈ B, (if f x = a then 1 else 0) := by
                gcongr with a ha
                split_ifs <;> simp_all
            _ ≤ 1 := by
                rw [Finset.sum_ite_eq]
                split_ifs <;> simp
        · rw [if_neg hP]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro a _
          rw [if_neg]
          tauto
    _ ≤ ∑ yz ∈ T ×ˢ T, m * (T.filter fun x => yz.1 ∈ D x).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun yz hyz => by
          rw [Finset.mem_offDiag] at hyz
          exact Finset.mem_product.mpr ⟨hyz.1, hyz.2.1⟩) (fun _ _ _ => Nat.zero_le _)
    _ = m * T.card * ∑ x ∈ T, (D x).card := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, smul_eq_mul]
        have hsw : ∑ y ∈ T, (T.filter fun x => y ∈ D x).card = ∑ x ∈ T, (D x).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext y
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hD x h, h⟩⟩
        rw [← hsw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring

end OMA.E101EF2R

open OMA.E101EF2R in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R2_H2_R1.H2 := by
  intro T B hnc hBT f hf D
  have hc := main_count T B f D (4 * B.card) (fun x => Finset.filter_subset _ _)
    (fun a ha => by convert fiber_le hnc f hf a ha)
  have hs := dsum B hnc
  have hs' : ∑ x ∈ T, (D x).card ≤ (∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ a ∈ B, a ∉ line[ℝ,x,y]).card) + 12 * B.card * T.card := hs
  calc _ ≤ B.card * (4 * B.card * T.card * ∑ x ∈ T, (D x).card) := by
        convert Nat.mul_le_mul_left B.card hc
    _ ≤ B.card * (4 * B.card * T.card * ((∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ a ∈ B, a ∉ line[ℝ,x,y]).card) + 12 * B.card * T.card)) := by gcongr
    _ = _ := by ring
