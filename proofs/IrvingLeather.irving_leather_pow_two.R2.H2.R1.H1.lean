-- Credit: @longvvy
import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1
import Mathlib.Tactic
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort

/-! The four-by-four bound via linear extensions of the column relations. -/

open StableMarriage

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1

-- The 24 matchings, indexed by their images in lexicographic order.
private def matching : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
  ![0, 1, 3, 2],
  ![0, 2, 1, 3],
  ![0, 2, 3, 1],
  ![0, 3, 1, 2],
  ![0, 3, 2, 1],
  ![1, 0, 2, 3],
  ![1, 0, 3, 2],
  ![1, 2, 0, 3],
  ![1, 2, 3, 0],
  ![1, 3, 0, 2],
  ![1, 3, 2, 0],
  ![2, 0, 1, 3],
  ![2, 0, 3, 1],
  ![2, 1, 0, 3],
  ![2, 1, 3, 0],
  ![2, 3, 0, 1],
  ![2, 3, 1, 0],
  ![3, 0, 1, 2],
  ![3, 0, 2, 1],
  ![3, 1, 0, 2],
  ![3, 1, 2, 0],
  ![3, 2, 0, 1],
  ![3, 2, 1, 0]]

-- The six possible rankings with a given diagonal entry last.
private def men : Fin 4 → Fin 6 → Fin 4 → Fin 4 :=
  ![![![3, 0, 1, 2],
  ![3, 0, 2, 1],
  ![3, 1, 0, 2],
  ![3, 1, 2, 0],
  ![3, 2, 0, 1],
  ![3, 2, 1, 0]],
  ![![0, 3, 1, 2],
  ![0, 3, 2, 1],
  ![1, 3, 0, 2],
  ![1, 3, 2, 0],
  ![2, 3, 0, 1],
  ![2, 3, 1, 0]],
  ![![0, 1, 3, 2],
  ![0, 2, 3, 1],
  ![1, 0, 3, 2],
  ![1, 2, 3, 0],
  ![2, 0, 3, 1],
  ![2, 1, 3, 0]],
  ![![0, 1, 2, 3],
  ![0, 2, 1, 3],
  ![1, 0, 2, 3],
  ![1, 2, 0, 3],
  ![2, 0, 1, 3],
  ![2, 1, 0, 3]]]

-- Reversing each rank gives the rankings with the diagonal entry first.
private def women (w : Fin 4) (c : Fin 6) (j : Fin 4) : Fin 4 :=
  (men w c j).rev

private theorem matching_complete (a b c d : Fin 4)
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ∃ k : Fin 24, matching k 0 = a ∧ matching k 1 = b ∧
      matching k 2 = c ∧ matching k 3 = d := by
  revert h a b c d
  decide +kernel

private theorem men_complete (w a b c d : Fin 4)
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hw : (![a,b,c,d] : Fin 4 → Fin 4) w = 3) :
    ∃ k : Fin 6, men w k 0 = a ∧ men w k 1 = b ∧
      men w k 2 = c ∧ men w k 3 = d := by
  revert hw h w a b c d
  decide +kernel

private theorem matching_index (a : Equiv.Perm (Fin 4)) : ∃ k, matching k = a := by
  obtain ⟨k, h0, h1, h2, h3⟩ :=
    matching_complete (a 0) (a 1) (a 2) (a 3)
      ⟨fun h => (by decide : (0 : Fin 4) ≠ 1) (a.injective h),
       fun h => (by decide : (0 : Fin 4) ≠ 2) (a.injective h),
       fun h => (by decide : (0 : Fin 4) ≠ 3) (a.injective h),
       fun h => (by decide : (1 : Fin 4) ≠ 2) (a.injective h),
       fun h => (by decide : (1 : Fin 4) ≠ 3) (a.injective h),
       fun h => (by decide : (2 : Fin 4) ≠ 3) (a.injective h)⟩
  exact ⟨k, by funext i; fin_cases i <;> assumption⟩

private theorem men_index (w : Fin 4) (a : Equiv.Perm (Fin 4)) (hw : a w = 3) :
    ∃ k, men w k = a := by
  have hv : (![a 0, a 1, a 2, a 3] : Fin 4 → Fin 4) w = a w := by
    fin_cases w <;> rfl
  obtain ⟨k, h0, h1, h2, h3⟩ :=
    men_complete w (a 0) (a 1) (a 2) (a 3)
      ⟨fun h => (by decide : (0 : Fin 4) ≠ 1) (a.injective h),
       fun h => (by decide : (0 : Fin 4) ≠ 2) (a.injective h),
       fun h => (by decide : (0 : Fin 4) ≠ 3) (a.injective h),
       fun h => (by decide : (1 : Fin 4) ≠ 2) (a.injective h),
       fun h => (by decide : (1 : Fin 4) ≠ 3) (a.injective h),
       fun h => (by decide : (2 : Fin 4) ≠ 3) (a.injective h)⟩ (hv.trans hw)
  exact ⟨k, by funext i; fin_cases i <;> assumption⟩

private theorem linear_ranks (w : Fin 4) (R : Fin 4 → Fin 4 → Prop)
    (hR : WellFounded R) (hw : ∀ j, ¬ R j w) :
    ∃ p : Equiv.Perm (Fin 4), p w = 0 ∧ ∀ j m, R j m → p j < p m := by
  let T := Relation.TransGen R
  have hT : WellFounded T := hR.transGen
  have hn (j : Fin 4) : ¬ T j w := by
    intro hj
    cases hj with
    | single h => exact hw _ h
    | tail _ h => exact hw _ h
  let rel (j m : Fin 4) := j = m ∨ (j = w ∧ m ≠ w) ∨ T j m
  let order : PartialOrder (Fin 4) := {
    le := rel
    lt j m := rel j m ∧ ¬ rel m j
    lt_iff_le_not_ge _ _ := Iff.rfl
    le_refl _ := Or.inl rfl
    le_trans j m k hj hm := by
      rcases hj with rfl | ⟨rfl, hmw⟩ | hj
      · exact hm
      · rcases hm with rfl | ⟨he, _⟩ | hm
        · exact Or.inr (Or.inl ⟨rfl, hmw⟩)
        · exact (hmw he).elim
        · exact Or.inr (Or.inl ⟨rfl, fun he => hn m (he ▸ hm)⟩)
      · rcases hm with rfl | ⟨he, _⟩ | hm
        · exact Or.inr (Or.inr hj)
        · exact (hn j (he ▸ hj)).elim
        · exact Or.inr (Or.inr (hj.trans hm))
    le_antisymm j m hj hm := by
      rcases hj with h | ⟨rfl, hmw⟩ | hj
      · exact h
      · rcases hm with he | ⟨he, _⟩ | hm
        · exact (hmw he).elim
        · exact (hmw he).elim
        · exact (hn m hm).elim
      · rcases hm with h | ⟨he, _⟩ | hm
        · exact h.symm
        · exact (hn j (he ▸ hj)).elim
        · exact (hT.asymmetric j m hj hm).elim }
  letI : PartialOrder (Fin 4) := order
  letI : Fintype (LinearExtension (Fin 4)) := (inferInstance : Fintype (Fin 4))
  let q := (Fintype.orderIsoFinOfCardEq (LinearExtension (Fin 4))
    (show Fintype.card (Fin 4) = 4 by simp)).symm
  let p : Equiv.Perm (Fin 4) := q.toEquiv
  have hl {j m : Fin 4} (h : @LE.le _ order.toLE j m) : (p j : ℕ) ≤ (p m : ℕ) := by
    exact @OrderIso.monotone (LinearExtension (Fin 4)) (Fin 4)
      inferInstance Fin.instLinearOrder.toPreorder q _ _
      ((@toLinearExtension (Fin 4) order).monotone h)
  refine ⟨p, ?_, ?_⟩
  · have hp : (p w).val ≤ (p (p.symm 0)).val := by
      apply hl
      by_cases he : p.symm 0 = w
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl ⟨rfl, he⟩)
    rw [p.apply_symm_apply] at hp
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero hp
  · intro j m hj
    have hjm : (p j : ℕ) ≤ (p m : ℕ) := hl (Or.inr (Or.inr (.single hj)))
    have hne : p j ≠ p m := fun he =>
      have hm : R m m := p.injective he ▸ hj
      hR.asymmetric m m hm hm
    exact lt_of_le_of_ne hjm (fun he => hne (Fin.ext he))


-- A bit is set when the row and column rankings permit the indexed matching.
private def masks : Fin 4 → Fin 4 → Fin 6 → Fin 6 → ℕ :=
  ![
  ![![![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215]], ![![16777215, 16777215, 11451135, 6125055, 798975, 798975], ![16777215, 16777215, 11451135, 6125055, 798975, 798975], ![16777215, 16777215, 15645695, 14514175, 13382655, 13382655], ![16777215, 16777215, 11517695, 6258175, 998655, 998655], ![16777215, 16777215, 15712255, 14647295, 13582335, 13582335], ![16777215, 16777215, 15712255, 14647295, 13582335, 13582335]], ![![15978303, 5326143, 16777215, 5326143, 16777215, 6125055], ![15978303, 5326143, 16777215, 5326143, 16777215, 6125055], ![16244543, 14112063, 16777215, 14112063, 16777215, 14644735], ![15986623, 5367743, 16777215, 5367743, 16777215, 6158335], ![16252863, 14153663, 16777215, 14153663, 16777215, 14678015], ![16252863, 14153663, 16777215, 14153663, 16777215, 14678015]], ![![10652223, 15978303, 10652223, 16777215, 11451135, 16777215], ![10652223, 15978303, 10652223, 16777215, 11451135, 16777215], ![15444543, 16510783, 15444543, 16777215, 15710975, 16777215], ![11964095, 16240575, 11964095, 16777215, 12500735, 16777215], ![16756415, 16773055, 16756415, 16777215, 16760575, 16777215], ![16756415, 16773055, 16756415, 16777215, 16760575, 16777215]]],
  ![![![16777215, 16777215, 7991275, 11984855, 3198915, 3198915], ![16777215, 16777215, 7991275, 11984855, 3198915, 3198915], ![16777215, 16777215, 8126443, 12058583, 3407811, 3407811], ![16777215, 16777215, 16642027, 16703447, 16568259, 16568259], ![16777215, 16777215, 16777195, 16777175, 16777155, 16777155], ![16777215, 16777215, 16777195, 16777175, 16777155, 16777155]], ![![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215]], ![![16774463, 16241943, 16777215, 16241943, 16777215, 16244695], ![16775103, 16250783, 16777215, 16250783, 16777215, 16252895], ![16773183, 11980823, 16777215, 11980823, 16777215, 11984855], ![16775103, 16250783, 16777215, 16250783, 16777215, 16252895], ![16773183, 11980823, 16777215, 11980823, 16777215, 11984855], ![16773823, 11989663, 16777215, 11989663, 16777215, 11993055]], ![![16509483, 16775743, 16509483, 16777215, 16510955, 16777215], ![16772795, 16776895, 16772795, 16777215, 16773115, 16777215], ![7987243, 16773183, 7987243, 16777215, 7991275, 16777215], ![16772795, 16776895, 16772795, 16777215, 16773115, 16777215], ![7987243, 16773183, 7987243, 16777215, 7991275, 16777215], ![8250555, 16774335, 8250555, 16777215, 8253435, 16777215]]],
  ![![![16777215, 16777215, 4194291, 15466477, 2883553, 2883553], ![16777215, 16777215, 16777203, 16777197, 16777185, 16777185], ![16777215, 16777215, 4193523, 15465325, 2881633, 2881633], ![16777215, 16777215, 16777203, 16777197, 16777185, 16777185], ![16777215, 16777215, 4193523, 15465325, 2881633, 2881633], ![16777215, 16777215, 16776435, 16776045, 16775265, 16775265]], ![![16531455, 15481837, 16777215, 15481837, 16777215, 15727597], ![16728063, 15679485, 16777215, 15679485, 16777215, 15728637], ![16519167, 15207277, 16777215, 15207277, 16777215, 15465325], ![16728063, 15679485, 16777215, 15679485, 16777215, 15728637], ![16519167, 15207277, 16777215, 15207277, 16777215, 15465325], ![16715775, 15404925, 16777215, 15404925, 16777215, 15466365]], ![![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215]], ![![16756475, 16756735, 16756475, 16777215, 16776955, 16777215], ![12488435, 16683007, 12488435, 16777215, 12582643, 16777215], ![16756475, 16756735, 16756475, 16777215, 16776955, 16777215], ![3935475, 16519167, 3935475, 16777215, 4193523, 16777215], ![8203515, 16592895, 8203515, 16777215, 8387835, 16777215], ![3935475, 16519167, 3935475, 16777215, 4193523, 16777215]]],
  ![![![16777215, 16777215, 16777167, 16777205, 16777157, 16777157], ![16777215, 16777215, 16580559, 16736245, 16539589, 16539589], ![16777215, 16777215, 16777167, 16777205, 16777157, 16777157], ![16777215, 16777215, 16577487, 16735605, 16535877, 16535877], ![16777215, 16777215, 16774095, 16776565, 16773445, 16773445], ![16777215, 16777215, 16577487, 16735605, 16535877, 16535877]], ![![13631487, 13598717, 16777215, 13598717, 16777215, 16744445], ![1048575, 1015285, 16777215, 1015285, 16777215, 16743925], ![13631487, 13598717, 16777215, 13598717, 16777215, 16744445], ![262143, 220533, 16777215, 220533, 16777215, 16735605], ![12845055, 12803965, 16777215, 12803965, 16777215, 16736125], ![262143, 220533, 16777215, 220533, 16777215, 16735605]], ![![14153695, 14155775, 14153695, 16777215, 16775135, 16777215], ![5371855, 5505023, 5371855, 16777215, 16644047, 16777215], ![14153695, 14155775, 14153695, 16777215, 16775135, 16777215], ![62415, 262143, 62415, 16777215, 16577487, 16777215], ![8844255, 8912895, 8844255, 16777215, 16708575, 16777215], ![62415, 262143, 62415, 16777215, 16577487, 16777215]], ![![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215], ![16777215, 16777215, 16777215, 16777215, 16777215, 16777215]]]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem mask_correct (w m : Fin 4) (x y : Fin 6) (k : Fin 24) :
    (masks w m x y).testBit k.val = true ↔
    ∀ j : Fin 4, matching k j = w ∧ men m x w < men m x (matching k m) →
      women w y j < women w y m := by
  revert x y k
  fin_cases w <;> fin_cases m <;> decide +kernel

private def column (x : Fin 4 → Fin 6) (w : Fin 4) (y : Fin 6) : ℕ :=
  masks w 0 (x 0) y &&& masks w 1 (x 1) y &&&
    masks w 2 (x 2) y &&& masks w 3 (x 3) y

private def pop (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pop mask n + if mask.testBit n then 1 else 0

private theorem pop_eq (mask n : ℕ) :
    ((Finset.range n).filter fun k => mask.testBit k = true).card = pop mask n := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, pop]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem, ih]
      simp
    · exact ih

private def check (x : Fin 4 → Fin 6) : List (Fin 4) → ℕ → Bool
  | [], mask => decide (pop mask 24 ≤ 10)
  | w :: ws, mask =>
    if pop mask 24 ≤ 10 then true
    else (List.finRange 6).all fun y => check x ws (mask &&& column x w y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked (b c d : Fin 6) :
    check ![5,b,c,d] [0,1,2,3] 16777215 = true := by
  revert c d
  fin_cases b <;> decide +kernel

private theorem count_bound (x y : Fin 4 → Fin 6) (h0 : x 0 = 5) (s : Finset (Fin 24))
    (h : ∀ k ∈ s, ∀ w, (column x w (y w)).testBit k.val = true) :
    s.card ≤ 10 := by
  have bound (mask : ℕ) (hs : ∀ k ∈ s, mask.testBit k.val = true)
      (hh : pop mask 24 ≤ 10) : s.card ≤ 10 := by
    rw [← pop_eq] at hh
    rw [← Finset.card_image_of_injective s Fin.val_injective]
    exact (Finset.card_le_card (show s.image Fin.val ⊆ _ from by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, hs k hk⟩)).trans hh
  have step (ws : List (Fin 4)) (mask : ℕ)
      (hs : ∀ k ∈ s, mask.testBit k.val = true) (hc : check x ws mask = true) : s.card ≤ 10 := by
    induction ws generalizing mask with
    | nil => exact bound _ hs (of_decide_eq_true hc)
    | cons w ws ih =>
      by_cases hn : pop mask 24 ≤ 10
      · exact bound _ hs hn
      · rw [check, if_neg hn, List.all_eq_true] at hc
        exact ih _ (fun k hk => by simp [hs k hk, h k hk w]) (hc (y w) (by simp))
  have hx : (![x 0,x 1,x 2,x 3] : Fin 4 → Fin 6) = x := by
    funext w
    fin_cases w <;> rfl
  have hi (k : Fin 24) : (16777215 : ℕ).testBit k.val = true := by
    revert k
    decide +kernel
  apply step [0,1,2,3] 16777215 (fun k _ => hi k)
  rw [← hx, h0]
  exact checked _ _ _

private theorem normalized_bound (s : Finset (Equiv.Perm (Fin 4)))
    (r : Fin 4 → Equiv.Perm (Fin 4))
    (hmax : ∀ w, r w w = 3)
    (hfirst : men 0 5 = r 0)
    (hn : ∀ w, WellFounded (fun j m => ∃ a ∈ s, a j = w ∧ r m w < r m (a m))) :
    s.card ≤ 10 := by
  classical
  have hchoice (w : Fin 4) : ∃ c, men w c = r w ∧ (w = 0 → c = 5) := by
    by_cases hw : w = 0
    · subst w
      exact ⟨5, hfirst, fun _ => rfl⟩
    · obtain ⟨c, hc⟩ := men_index w (r w) (hmax w)
      exact ⟨c, hc, fun h => (hw h).elim⟩
  choose x hx hx0 using hchoice
  let R (w j m : Fin 4) : Prop := ∃ a ∈ s, a j = w ∧ r m w < r m (a m)
  have hRank (w : Fin 4) :
      ∃ c : Fin 6, ∀ j m, R w j m → women w c j < women w c m := by
    have hno (j : Fin 4) : ¬ R w j w := by
      rintro ⟨a, _, _, ha⟩
      rw [hmax] at ha
      exact (not_lt_of_ge (Fin.le_last _)) ha
    obtain ⟨p, hp, hp'⟩ := linear_ranks w (R w) (hn w) hno
    obtain ⟨c, hc⟩ := men_index w (p.trans Fin.revPerm) (by
      change (p w).rev = 3
      rw [hp]
      decide)
    have hw (j : Fin 4) : women w c j = p j := by
      unfold women
      rw [congrFun hc j]
      exact Fin.rev_rev _
    exact ⟨c, fun j m h => by rw [hw, hw]; exact hp' j m h⟩
  choose y hy using hRank
  choose ix hix using matching_index
  have hinj : Function.Injective ix := by
    intro a b hab
    apply Equiv.ext
    intro i
    exact (congrFun (hix a) i).symm.trans (hab ▸ congrFun (hix b) i)
  let f : Equiv.Perm (Fin 4) ↪ Fin 24 := ⟨ix, hinj⟩
  have hbound := count_bound x y (hx0 0 rfl) (s.map f) (by
    intro k hk w
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk
    have hm (m : Fin 4) : (masks w m (x m) (y w)).testBit (f a).val = true := by
      apply (mask_correct w m (x m) (y w) (f a)).mpr
      intro j h
      have hi (i : Fin 4) : matching (f a) i = a i := congrFun (hix a) i
      simp only [hi] at h
      have hxm (i : Fin 4) : men m (x m) i = r m i := congrFun (hx m) i
      rw [hxm, hxm] at h
      exact hy w j m ⟨a, ha, h⟩
    simp [column, hm])
  simpa only [Finset.card_map] using hbound

theorem H1_proof : H1 := by
  classical
  intro s r hc _ hdiag _ _
  by_contra! hn
  have hmax (w : Fin 4) : r w w = 3 := by
    by_contra he
    let j := (r w).symm 3
    have hj : r w j = 3 := (r w).apply_symm_apply _
    have hne : w ≠ j := fun hh => he (hh ▸ hj)
    have hlt := hdiag w j hne
    rw [hj] at hlt
    exact (not_lt_of_ge (Fin.le_last _)) hlt
  -- Relabel both sides to fix row zero's ranking before enumerating profiles.
  let u : Equiv.Perm (Fin 4) := (r 0).trans Fin.revPerm
  have hu (j : Fin 4) : u j = (r 0 j).rev := rfl
  have hu0 : u 0 = 0 := by
    rw [hu, hmax]
    decide
  have hus0 : u.symm 0 = 0 := by
    apply u.injective
    simpa only [Equiv.apply_symm_apply] using hu0.symm
  let rename (a : Equiv.Perm (Fin 4)) := (u.symm.trans a).trans u
  have hrename (a : Equiv.Perm (Fin 4)) (j : Fin 4) : rename a j = u (a (u.symm j)) := rfl
  let emb : Equiv.Perm (Fin 4) ↪ Equiv.Perm (Fin 4) := ⟨rename, by
    intro a b h
    apply Equiv.ext
    intro i
    apply u.injective
    have hh := congrArg (fun f : Equiv.Perm (Fin 4) => f (u i)) h
    simpa only [hrename, Equiv.symm_apply_apply] using hh⟩
  let t := s.map emb
  let rank (i : Fin 4) := u.symm.trans (r (u.symm i))
  have hrank (i j : Fin 4) : rank i j = r (u.symm i) (u.symm j) := rfl
  have ht (w : Fin 4) :
      WellFounded (fun j m => ∃ a ∈ t, a j = w ∧ rank m w < rank m (a m)) := by
    apply Subrelation.wf _ (InvImage.wf u.symm (hn (u.symm w)))
    intro j m h
    obtain ⟨a, ha, haj, ham⟩ := h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    change rename b j = w at haj
    change rank m w < rank m (rename b m) at ham
    refine ⟨b, hb, ?_, ?_⟩
    · rw [hrename] at haj
      simpa only [Equiv.symm_apply_apply] using congrArg u.symm haj
    · simpa only [hrank, hrename, Equiv.symm_apply_apply] using ham
  have hfirst : men 0 5 = rank 0 := by
    funext j
    rw [hrank, hus0]
    have hj : r 0 (u.symm j) = j.rev := by
      have h := u.apply_symm_apply j
      rw [hu] at h
      simpa only [Fin.rev_rev] using congrArg Fin.rev h
    rw [hj]
    fin_cases j <;> decide
  have hbound := normalized_bound t rank (fun w => (hrank w w).trans (hmax _)) hfirst ht
  change (s.map emb).card ≤ 10 at hbound
  rw [Finset.card_map, hc] at hbound
  omega

end OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1

open OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1.H1 := H1_proof
