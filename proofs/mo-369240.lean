import OMAStatements.S_mo_369240

namespace OMA.S_mo_369240_aux
open Finset

theorem ie {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (Finset α)) (k : ℕ) :
    (∑ U ∈ E.powerset, (-1 : ℤ) ^ U.card *
      (if (U.biUnion id).card ≤ k then
        (((Fintype.card α - (U.biUnion id).card).choose (k - (U.biUnion id).card) : ℕ) : ℤ) else 0))
    = (((univ.powersetCard k).filter (fun S => ∀ e ∈ E, ¬ e ⊆ S)).card : ℤ) := by
  have h1 : ∀ U : Finset (Finset α), (if (U.biUnion id).card ≤ k then
        (((Fintype.card α - (U.biUnion id).card).choose (k - (U.biUnion id).card) : ℕ) : ℤ) else 0)
      = ∑ S ∈ univ.powersetCard k, if U.biUnion id ⊆ S then (1 : ℤ) else 0 := by
    intro U
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h
    · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h, card_univ]
    · rw [eq_comm]
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hsub
      rw [mem_powersetCard] at hS
      exact h (hS.2 ▸ card_le_card hsub)
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have : E.powerset.filter (fun U => U.biUnion id ⊆ S) = (E.filter (· ⊆ S)).powerset := by
    ext U
    simp only [mem_filter, mem_powerset, Finset.biUnion_subset, id]
    constructor
    · rintro ⟨h1, h2⟩ e he
      exact mem_filter.2 ⟨h1 he, h2 e he⟩
    · intro h
      exact ⟨fun e he => (mem_filter.1 (h he)).1, fun e he => (mem_filter.1 (h he)).2⟩
  rw [this, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  rw [Finset.filter_eq_empty_iff]

end OMA.S_mo_369240_aux

namespace OMA.S_mo_369240_aux
open OMA.S_mo_369240 Finset

theorem third_ne_left {F : Type} [Field F] {n : ℕ} {t : F} (ht : t ≠ 0) {x y : Point F n}
    (h : x ≠ y) : third t x y ≠ x := by
  intro he; apply h; funext i
  have := congrFun he i
  simp only [third] at this
  have : t * (y i - x i) = 0 := by linear_combination this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h ht
  · linear_combination -h

theorem third_ne_right {F : Type} [Field F] {n : ℕ} {t : F} (ht : t ≠ 1) {x y : Point F n}
    (h : x ≠ y) : third t x y ≠ y := by
  intro he; apply h; funext i
  have := congrFun he i
  simp only [third] at this
  have : (1 - t) * (x i - y i) = 0 := by linear_combination this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by linear_combination -h) ht
  · linear_combination h

theorem avoids_iff {F : Type} [Field F] [Fintype F] {n : ℕ} (T : Finset F)
    (S : Finset (Point F n)) : avoids T S ↔ ∀ e ∈ edges n T, ¬ e ⊆ S := by
  classical
  unfold avoids edges
  constructor
  · intro h e he hsub
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_erase] at he
    obtain ⟨t, ht, x, y, ⟨hyx, -⟩, rfl⟩ := he
    have hx : x ∈ S := hsub (by simp)
    have hy : y ∈ S := hsub (by simp)
    have hz : third t x y ∈ S := hsub (by simp)
    exact h t ht x hx y hy (Ne.symm hyx) hz
  · intro h t ht x hx y hy hxy hz
    apply h {x, y, third t x y}
    · simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_erase]
      exact ⟨t, ht, x, y, ⟨Ne.symm hxy, trivial⟩, rfl⟩
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption

end OMA.S_mo_369240_aux

open OMA.S_mo_369240 OMA.S_mo_369240_aux in
theorem OMA.solution : type_of% @OMA.S_mo_369240.main := by
  refine ⟨?_, ?_⟩
  · intro F _ _ n k T _ _
    classical
    have hc : exactCount n k T
        = ((((Finset.univ : Finset (Point F n)).powersetCard k).filter
            (fun S => ∀ e ∈ edges n T, ¬ e ⊆ S)).card : ℤ) := by
      rw [← ie]
      unfold exactCount
      simp only [Fintype.card_fun, Fintype.card_fin]
    rw [hc]
    constructor
    · rintro ⟨S, hS, hav⟩
      norm_cast
      apply Finset.card_pos.2
      exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩,
        (avoids_iff T S).1 hav⟩⟩
    · intro h
      norm_cast at h
      obtain ⟨S, hS⟩ := Finset.card_pos.1 h
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact ⟨S, hS.1.2, (avoids_iff T S).2 hS.2⟩
  · intro n S
    have h11 : (11 : ZMod 11) = 0 := by decide
    have n4 : (4 : ZMod 11) ≠ 0 := by decide
    have n5 : (5 : ZMod 11) ≠ 0 := by decide
    have n7 : (7 : ZMod 11) ≠ 1 := by decide
    have n8 : (8 : ZMod 11) ≠ 1 := by decide
    have m3 : (3 : ZMod 11) ∈ ({3,4,5,7,8,9} : Finset (ZMod 11)) := by decide
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    constructor
    · intro h t ht x hx y hy hxy
      rw [Finset.mem_singleton] at ht
      subst ht
      exact h 3 m3 x hx y hy hxy
    · intro h t ht x hx y hy hxy hz
      have h3 := h 3 (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3 x hx y hy hxy hz
      · -- t = 4
        have e : third 3 x (third 4 x y) = y := by
          funext i; simp only [third]; linear_combination (y i - x i) * h11
        exact h3 x hx _ hz (third_ne_left n4 hxy).symm (by rw [e]; exact hy)
      · -- t = 5
        have e : third 3 (third 5 x y) x = y := by
          funext i; simp only [third]; linear_combination (x i - y i) * h11
        exact h3 _ hz x hx (third_ne_left n5 hxy) (by rw [e]; exact hy)
      · -- t = 7
        have e : third 3 (third 7 x y) y = x := by
          funext i; simp only [third]; linear_combination (x i - y i) * h11
        exact h3 _ hz y hy (third_ne_right n7 hxy) (by rw [e]; exact hx)
      · -- t = 8
        have e : third 3 y (third 8 x y) = x := by
          funext i; simp only [third]; linear_combination (2 * (y i - x i)) * h11
        exact h3 y hy _ hz (third_ne_right n8 hxy).symm (by rw [e]; exact hx)
      · -- t = 9
        have e : third 3 y x = third 9 x y := by
          funext i; simp only [third]; linear_combination (x i - y i) * h11
        exact h3 y hy x hx (Ne.symm hxy) (by rw [e]; exact hz)
