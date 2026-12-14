import OMAReductions.R_oeis_a385409_R1
import Mathlib

/-!
# OEIS A385409, tail. Quantitative growth and gaps at new records

Four disjoint intervals give a polynomial bound for the first k at which
the representation count exceeds n. This part is unconditional.

For a new record at k, look at counts available at positive indices up to
k². Only the band above the old record and up to the new one matters.
The two remaining questions in this finite window concern descent by at
most two and interpolation across a single missing value. The window size
is a sufficient conjectural bound. Neither gap property follows from growth.
-/

namespace OMA.R_oeis_a385409_R1_H2_R1

open Finset OMA.S_oeis_a385409

/-- If a count in the new band is attained, one of the two counts immediately
below it occurs in the window. This allows, for example, gaps of size two. -/
def H1 : Prop :=
  ∀ k i : ℕ, 0 < k → i ∈ Icc 1 (k^2) → 102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    ∃ t ∈ Icc 1 (k^2), solCount t < solCount i ∧ solCount i ≤ solCount t + 2

/-- Two attained counts differing by two can be interpolated when their
upper endpoint lies in the new band. This alone allows gaps of size three. -/
def H2 : Prop :=
  ∀ k i t : ℕ, 0 < k → i ∈ Icc 1 (k^2) → t ∈ Icc 1 (k^2) →
    102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    solCount i = solCount t + 2 →
    ∃ u ∈ Icc 1 (k^2), solCount u + 1 = solCount i

/-- Scaling an entire fiber of the sum of cubes by its sum s embeds it into
the representations of the fourth power of s. -/
lemma scale_fiber (A : Finset (ℕ × ℕ × ℕ × ℕ))
    (ha : ∀ p ∈ A, 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2)
    (s : ℕ) (hs : 0 < s) :
    (A.filter fun p => p.1^3 + p.2.1^3 + p.2.2.1^3 + p.2.2.2^3 = s).card ≤
      solCount (s^2) := by
  unfold solCount
  apply card_le_card_of_injOn (fun p => (s*p.1, s*p.2.1, s*p.2.2.1, s*p.2.2.2))
  · rintro ⟨x, y, z, w⟩ hp
    obtain ⟨hmem, he⟩ := mem_filter.mp hp
    obtain ⟨hx, hxy, hyz, hzw⟩ := ha _ hmem
    change x^3 + y^3 + z^3 + w^3 = s at he
    change 0 < x at hx
    change x < y at hxy
    change y < z at hyz
    change z < w at hzw
    have hw : w ≤ s := (Nat.le_self_pow (by decide : 3 ≠ 0) w).trans (by omega)
    have hbound : ∀ a : ℕ, 0 < a → a ≤ w → s * a ∈ Icc 1 (s^2) := by
      intro a hpos hle
      rw [mem_Icc, sq]
      exact ⟨Nat.mul_pos hs hpos, Nat.mul_le_mul_left s (hle.trans hw)⟩
    refine mem_filter.mpr ⟨?_, Nat.mul_lt_mul_of_pos_left hxy hs,
      Nat.mul_lt_mul_of_pos_left hyz hs, Nat.mul_lt_mul_of_pos_left hzw hs, ?_⟩
    · exact mem_product.mpr ⟨hbound x hx (by omega), mem_product.mpr
        ⟨hbound y (by omega) (by omega), mem_product.mpr
        ⟨hbound z (by omega) hzw.le, hbound w (by omega) le_rfl⟩⟩⟩
    · change (s*x)^3 + (s*y)^3 + (s*z)^3 + (s*w)^3 = (s^2)^2
      calc
        _ = s^3 * (x^3 + y^3 + z^3 + w^3) := by ring
        _ = _ := by rw [he]; ring
  · rintro ⟨x,y,z,w⟩ _ ⟨a,b,c,e⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨Nat.mul_left_cancel hs he.1, Nat.mul_left_cancel hs he.2.1,
      Nat.mul_left_cancel hs he.2.2.1, Nat.mul_left_cancel hs he.2.2.2⟩

/-- An explicit polynomial bound for exceeding an arbitrary multiplicity. -/
lemma large_fiber (n : ℕ) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 100 * (100*n+1)^3 ∧ n < solCount (s^2) := by
  let m := 100*n+1
  let A := Ioc 0 m ×ˢ Ioc m (2*m) ×ˢ Ioc (2*m) (3*m) ×ˢ Ioc (3*m) (4*m)
  let F : ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1^3 + p.2.1^3 + p.2.2.1^3 + p.2.2.2^3
  have ha : ∀ p ∈ A, 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 := by
    simp only [A, mem_product, mem_Ioc]
    intros
    omega
  have hmap : ∀ p ∈ A, F p ∈ Ioc 0 (100*m^3) := by
    rintro ⟨x,y,z,w⟩ hp
    simp only [A, mem_product, mem_Ioc] at hp
    obtain ⟨⟨hx, hx'⟩, ⟨_, hy⟩, ⟨_, hz⟩, _, hw⟩ := hp
    apply mem_Ioc.mpr
    change 0 < x^3 + y^3 + z^3 + w^3 ∧ x^3 + y^3 + z^3 + w^3 ≤ 100*m^3
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ m^3 + (2*m)^3 + (3*m)^3 + (4*m)^3 :=
        add_le_add (add_le_add (add_le_add (Nat.pow_le_pow_left hx' 3)
          (Nat.pow_le_pow_left hy 3)) (Nat.pow_le_pow_left hz 3)) (Nat.pow_le_pow_left hw 3)
      _ = _ := by ring
  have hsize : (Ioc 0 (100*m^3)).card * n < A.card := by
    simp only [A, card_product, Nat.card_Ioc, Nat.sub_zero,
      show 2*m-m=m by omega, show 3*m-2*m=m by omega, show 4*m-3*m=m by omega]
    calc
      _ = 100*n * m^3 := by ring
      _ < m * m^3 := Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (by unfold m; positivity)
      _ = _ := by ring
  obtain ⟨s, hs, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hsize
  obtain ⟨hpos, hle⟩ := mem_Ioc.mp hs
  exact ⟨s, hpos, hle, hc.trans_le (scale_fiber A ha s hpos)⟩

lemma first_crossing (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (100 * (100*n+1)^3)^2 ∧ n < solCount k ∧
      ∀ j : ℕ, 0 < j → j < k → solCount j ≤ n := by
  obtain ⟨s, hs, hle, hc⟩ := large_fiber n
  have h : ∃ k : ℕ, 0 < k ∧ n < solCount k := ⟨s^2, by positivity, hc⟩
  have hv := Nat.find_spec h
  refine ⟨Nat.find h, hv.1, (Nat.find_min' h (m := s^2) ⟨by positivity, hc⟩).trans
    (Nat.pow_le_pow_left hle 2), hv.2, ?_⟩
  intro j hj hjk
  exact le_of_not_gt fun hgt => Nat.find_min h hjk ⟨hj, hgt⟩

/-- If both local gap estimates hold, the first crossing of n yields an
exact witness in its window, hence a polynomial bound also for exact hits. -/
theorem bounded_hit (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 100 < n) :
    ∃ i : ℕ, 0 < i ∧ i ≤ ((100 * (100*n+1)^3)^2)^2 ∧ solCount i = n := by
  obtain ⟨k, hk, hbound, hhigh, hprev⟩ := first_crossing n
  let S := (Icc 1 (k^2)).filter fun i => n ≤ solCount i
  have hkS : k ∈ S := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hk, Nat.le_self_pow (by decide) k⟩, hhigh.le⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image S solCount ⟨k, hkS⟩
  obtain ⟨hiw, hni⟩ := mem_filter.mp hi
  refine ⟨i, (mem_Icc.mp hiw).1, (mem_Icc.mp hiw).2.trans
    (Nat.pow_le_pow_left hbound 2), ?_⟩
  by_contra hne
  have hi102 : 102 ≤ solCount i := by omega
  have htop := hmin k hkS
  have hnew : ∀ j : ℕ, 0 < j → j < k → solCount j < solCount i := by
    intro j hj hjk
    exact (hprev j hj hjk).trans_lt (by omega)
  obtain ⟨t, ht, hlt, hclose⟩ := h₁ k i hk hiw hi102 htop hnew
  have hsmall : solCount t < n := by
    by_contra! h
    exact hlt.not_ge (hmin t (mem_filter.mpr ⟨ht, h⟩))
  obtain ⟨u, hu, he⟩ := h₂ k i t hk hiw ht hi102 htop hnew (by omega)
  have := hmin u (mem_filter.mpr ⟨hu, by omega⟩)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a385409_R1.H2 := by
  intro h₁ h₂ n hn _
  obtain ⟨i, hi, _, he⟩ := bounded_hit h₁ h₂ n hn
  exact ⟨i, hi, he⟩

end OMA.R_oeis_a385409_R1_H2_R1
