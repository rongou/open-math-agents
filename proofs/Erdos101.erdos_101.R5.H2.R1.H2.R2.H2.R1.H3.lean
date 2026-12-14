import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R2.H2.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R5.H2.R1.H2.R2.H2.R1
-- Credit: @MatEE404
-- H3 := a fixed line is a side of at most 3|U| of the coloured triangles.
-- Proof: a side carries points of all four colours and, as no five points of U are collinear,
-- at most four points of U, so the colour map is a bijection from the points of U on the side
-- onto the four colours: each colour occurs exactly once there. If L is the side through the
-- vertices of colours 0 and 1, these two vertices are the unique points of those colours on L
-- and the triangle is determined by its third vertex; the same for the two other sides.

open EuclideanGeometry

namespace OMA.E101E0

lemma col_sub (p q : ℝ²) (A : Finset ℝ²) (h : ∀ x ∈ A, x ∈ line[ℝ, p, q]) :
    Collinear ℝ ((A : Set ℝ²) ∪ {p, q}) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using collinear_pair ℝ p q
  | insert a A ha ih =>
    rw [Finset.coe_insert, Set.insert_union]
    have hA : ∀ x ∈ A, x ∈ line[ℝ, p, q] := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hmem : a ∈ affineSpan ℝ ((A : Set ℝ²) ∪ {p, q}) :=
      affineSpan_mono ℝ Set.subset_union_right (h a (Finset.mem_insert_self a A))
    rw [collinear_insert_iff_of_mem_affineSpan hmem]
    exact ih hA

lemma le4 (U : Finset ℝ²) (hU : NonCollinearFor 5 (U : Set ℝ²)) (x y : ℝ²)
    [DecidablePred (fun z => z ∈ line[ℝ, x, y])] :
    (U.filter (fun z => z ∈ line[ℝ, x, y])).card ≤ 4 := by
  by_contra h
  push Not at h
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq (show 5 ≤ (U.filter (fun z => z ∈ line[ℝ, x, y])).card by omega)
  apply hU (A : Set ℝ²) (fun z hz => (Finset.mem_filter.1 (hA hz)).1) A.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hc)
  exact (col_sub x y A (fun z hz => (Finset.mem_filter.1 (hA hz)).2)).subset Set.subset_union_left

lemma uniq (U : Finset ℝ²) (hU : NonCollinearFor 5 (U : Set ℝ²)) (χ : ℝ → Fin 4) (x y : ℝ²)
    (hall : ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ line[ℝ, x, y])
    (p q : U) (hp : p.val ∈ line[ℝ, x, y]) (hq : q.val ∈ line[ℝ, x, y])
    (hc : χ (p.val 0) = χ (q.val 0)) : p = q := by
  classical
  have hinj := Finset.injOn_of_surjOn_of_card_le (s := U.filter (fun z => z ∈ line[ℝ, x, y]))
    (t := (Finset.univ : Finset (Fin 4))) (fun z : ℝ² => χ (z 0))
    (fun z _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ (by simpa using le4 U hU x y)
  · exact Subtype.ext (hinj (by simp [p.2, hp]) (by simp [q.2, hq]) hc)
  · intro i _
    obtain ⟨r, hr, hrL⟩ := hall i
    exact ⟨r.val, by simp [r.2, hrL], hr⟩

end OMA.E101E0

open OMA.E101E0

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1.H3 := by
  classical
  intro U hU χ S F hF hS L
  have key : ∀ t ∈ S, L ∈ F t → ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L :=
    fun t ht hL => (hS t ht).2.2.2 L hL
  have hsub : S.filter (fun t => L ∈ F t) ⊆
      (S.filter (fun t => L ∈ F t ∧ L = line[ℝ, t.1.val, t.2.1.val]) ∪
        S.filter (fun t => L ∈ F t ∧ L = line[ℝ, t.1.val, t.2.2.val])) ∪
        S.filter (fun t => L ∈ F t ∧ L = line[ℝ, t.2.1.val, t.2.2.val]) := by
    intro t ht
    obtain ⟨ht, hL⟩ := Finset.mem_filter.1 ht
    have hL' := hL
    rw [hF t] at hL'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL'
    rcases hL' with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, hL, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hL, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hL, h⟩)
  have hU' : (Finset.univ : Finset U).card = U.card := by simp
  have b1 : (S.filter (fun t => L ∈ F t ∧ L = line[ℝ, t.1.val, t.2.1.val])).card ≤ U.card := by
    rw [← hU']
    apply Finset.card_le_card_of_injOn (fun t => t.2.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    intro t ht t' ht' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
    obtain ⟨htS, hLt, e⟩ := ht
    obtain ⟨htS', hLt', e'⟩ := ht'
    have hall : ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ line[ℝ, t.1.val, t.2.1.val] := by
      rw [← e]; exact key t htS hLt
    have h1 : t.1 = t'.1 := uniq U hU χ _ _ hall _ _ (left_mem_affineSpan_pair ℝ _ _)
      (by rw [← e, e']; exact left_mem_affineSpan_pair ℝ _ _) (by rw [(hS t htS).1, (hS t' htS').1])
    have h2 : t.2.1 = t'.2.1 := uniq U hU χ _ _ hall _ _ (right_mem_affineSpan_pair ℝ _ _)
      (by rw [← e, e']; exact right_mem_affineSpan_pair ℝ _ _)
      (by rw [(hS t htS).2.1, (hS t' htS').2.1])
    exact Prod.ext h1 (Prod.ext h2 he)
  have b2 : (S.filter (fun t => L ∈ F t ∧ L = line[ℝ, t.1.val, t.2.2.val])).card ≤ U.card := by
    rw [← hU']
    apply Finset.card_le_card_of_injOn (fun t => t.2.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    intro t ht t' ht' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
    obtain ⟨htS, hLt, e⟩ := ht
    obtain ⟨htS', hLt', e'⟩ := ht'
    have hall : ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ line[ℝ, t.1.val, t.2.2.val] := by
      rw [← e]; exact key t htS hLt
    have h1 : t.1 = t'.1 := uniq U hU χ _ _ hall _ _ (left_mem_affineSpan_pair ℝ _ _)
      (by rw [← e, e']; exact left_mem_affineSpan_pair ℝ _ _) (by rw [(hS t htS).1, (hS t' htS').1])
    have h3 : t.2.2 = t'.2.2 := uniq U hU χ _ _ hall _ _ (right_mem_affineSpan_pair ℝ _ _)
      (by rw [← e, e']; exact right_mem_affineSpan_pair ℝ _ _)
      (by rw [(hS t htS).2.2.1, (hS t' htS').2.2.1])
    exact Prod.ext h1 (Prod.ext he h3)
  have b3 : (S.filter (fun t => L ∈ F t ∧ L = line[ℝ, t.2.1.val, t.2.2.val])).card ≤ U.card := by
    rw [← hU']
    apply Finset.card_le_card_of_injOn (fun t => t.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    intro t ht t' ht' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
    obtain ⟨htS, hLt, e⟩ := ht
    obtain ⟨htS', hLt', e'⟩ := ht'
    have hall : ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ line[ℝ, t.2.1.val, t.2.2.val] := by
      rw [← e]; exact key t htS hLt
    have h2 : t.2.1 = t'.2.1 := uniq U hU χ _ _ hall _ _ (left_mem_affineSpan_pair ℝ _ _)
      (by rw [← e, e']; exact left_mem_affineSpan_pair ℝ _ _)
      (by rw [(hS t htS).2.1, (hS t' htS').2.1])
    have h3 : t.2.2 = t'.2.2 := uniq U hU χ _ _ hall _ _ (right_mem_affineSpan_pair ℝ _ _)
      (by rw [← e, e']; exact right_mem_affineSpan_pair ℝ _ _)
      (by rw [(hS t htS).2.2.1, (hS t' htS').2.2.1])
    exact Prod.ext he (Prod.ext h2 h3)
  calc (S.filter (fun t => L ∈ F t)).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ U.card + U.card + U.card := by omega
    _ = 3 * U.card := by ring
