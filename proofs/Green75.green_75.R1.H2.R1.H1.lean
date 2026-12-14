import OMAReductions.R_Green75_green_75_R1_H2_R1
import Mathlib

-- Step Green75.green_75.R1.H2.R1.H1: hypothesis H1 of reduction Green75.green_75.R1.H2.R1
-- Credit: @ashikul
-- Uses the weighted angular median argument proposed by @Jarshen in desk note #921017.

open Finset Green75

namespace Green75Bounded

/-- A median of a finite multiset of values, represented by a function on a finite set.
Repeated values are allowed. -/
private theorem median {α β : Type*} [LinearOrder β]
    (s : Finset α) (hs : s.Nonempty) (f : α → β) :
    ∃ q ∈ s, 2 * #(s.filter fun x => f x < f q) ≤ #s ∧
      2 * #(s.filter fun x => f q < f x) ≤ #s := by
  classical
  let upper := s.filter fun r => #s < 2 * #(s.filter fun x => f x ≤ f r)
  have hupper : upper.Nonempty := by
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image f hs
    refine ⟨a, mem_filter.mpr ⟨ha, ?_⟩⟩
    rw [filter_eq_self.mpr hmax]
    have := card_pos.mpr hs
    omega
  obtain ⟨q, hq, hmin⟩ := upper.exists_min_image f hupper
  have hq' := mem_filter.mp hq
  refine ⟨q, hq'.1, ?_, ?_⟩
  · by_contra! hlarge
    let lower := s.filter fun x => f x < f q
    have hlower : lower.Nonempty := card_pos.mp (by change 0 < #(s.filter fun x => f x < f q); omega)
    obtain ⟨r, hr, hmax⟩ := lower.exists_max_image f hlower
    have hr' := mem_filter.mp hr
    have hsub : lower ⊆ s.filter (fun x => f x ≤ f r) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hmax x hx⟩
    have hcard := card_le_card hsub
    change #(s.filter fun x => f x < f q) ≤ _ at hcard
    have hrUpper : r ∈ upper := mem_filter.mpr ⟨hr'.1, by omega⟩
    exact (not_lt_of_ge (hmin r hrUpper)) hr'.2
  · have hpartition := card_filter_add_card_filter_not (s := s) (fun x => f x ≤ f q)
    simp only [not_le] at hpartition
    have hweak := hq'.2
    omega

/-- Choose a linear coordinate that separates all points of the finite configuration. -/
private theorem separating_shear (X : Finset (ℝ × ℝ)) :
    ∃ t : ℝ, ∀ a ∈ X, ∀ b ∈ X,
      a.1 + t * a.2 = b.1 + t * b.2 → a = b := by
  classical
  let forbidden := (X ×ˢ X).image (fun z => (z.2.1 - z.1.1) / (z.1.2 - z.2.2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset forbidden
  refine ⟨t, ?_⟩
  intro a ha b hb he
  by_cases h : a.2 = b.2
  · rw [h] at he
    exact Prod.ext (by linarith) h
  · exfalso
    apply ht
    apply mem_image.mpr
    refine ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, ?_⟩
    change (b.1 - a.1) / (a.2 - b.2) = t
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linear_combination -he

/-- At the median direction, neither open side contains more than half of X minus its pivot.
This yields a simultaneous bound by the number of points on this very line minus one. -/
private theorem line_bound (X : Finset (ℝ × ℝ)) (hX : 2 ≤ #X) :
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧
      imbalance X p q ≤ (#{x ∈ X | cross p q x = 0} : ℤ) - 1 := by
  classical
  obtain ⟨t, ht⟩ := separating_shear X
  let u : ℝ × ℝ → ℝ := fun x => x.1 + t * x.2
  obtain ⟨p, hp, hmin⟩ := X.exists_min_image u (card_pos.mp (by omega))
  let Y := X.erase p
  have hcard : #Y = #X - 1 := card_erase_of_mem hp
  have hpos (x : ℝ × ℝ) (hx : x ∈ Y) : 0 < u x - u p := by
    have hx' := mem_erase.mp hx
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hmin x hx'.2)
    intro h
    exact hx'.1 (ht p hp x hx'.2 h).symm
  let slope : ℝ × ℝ → ℝ := fun x => (x.2 - p.2) / (u x - u p)
  have hslope {a b : ℝ × ℝ} (ha : a ∈ Y) (hb : b ∈ Y) :
      slope a < slope b ↔ 0 < cross p a b := by
    dsimp only [slope]
    rw [div_lt_div_iff₀ (hpos a ha) (hpos b hb)]
    dsimp only [u, cross]
    constructor <;> intro h <;> nlinarith only [h]
  obtain ⟨q, hq, hlow, hhigh⟩ := median Y (card_pos.mp (by omega)) slope
  have hq' := mem_erase.mp hq
  refine ⟨p, hp, q, hq'.2, hq'.1.symm, ?_⟩
  have hleft : leftCount X p q ≤ #(Y.filter fun x => slope q < slope x) := by
    apply card_le_card
    intro x hx
    obtain ⟨hxX, hs⟩ := mem_filter.mp hx
    have hxY : x ∈ Y := mem_erase.mpr ⟨by rintro rfl; simpa [cross] using hs, hxX⟩
    exact mem_filter.mpr ⟨hxY, (hslope hq hxY).mpr hs⟩
  have hright : rightCount X p q ≤ #(Y.filter fun x => slope x < slope q) := by
    apply card_le_card
    intro x hx
    obtain ⟨hxX, hs⟩ := mem_filter.mp hx
    have hxY : x ∈ Y := mem_erase.mpr ⟨by rintro rfl; simpa [cross] using hs, hxX⟩
    refine mem_filter.mpr ⟨hxY, (hslope hxY hq).mpr ?_⟩
    unfold cross at hs ⊢
    nlinarith only [hs]
  have hsplit : leftCount X p q + rightCount X p q + #{x ∈ X | cross p q x = 0} = #X := by
    unfold leftCount rightCount
    have hfirst := card_filter_add_card_filter_not (s := X) (fun x => 0 < cross p q x)
    simp only [not_lt] at hfirst
    have hsecond := card_filter_add_card_filter_not (s := X.filter fun x => cross p q x ≤ 0)
      (fun x => cross p q x < 0)
    simp only [not_lt, filter_filter] at hsecond
    have h1 (x) : cross p q x ≤ 0 ∧ cross p q x < 0 ↔ cross p q x < 0 :=
      ⟨And.right, fun h => ⟨h.le, h⟩⟩
    have h2 (x) : cross p q x ≤ 0 ∧ 0 ≤ cross p q x ↔ cross p q x = 0 :=
      ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
    simp only [h1, h2] at hsecond
    omega
  unfold imbalance
  rw [abs_le]
  constructor <;> omega

end Green75Bounded

theorem OMA.solution : OMA.R_Green75_green_75_R1_H2_R1.H1 := by
  classical
  intro X hX hcol
  obtain ⟨p, hp, q, hq, hpq, h⟩ := Green75Bounded.line_bound X hX
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  have := hcol p hp q hq hpq
  omega
