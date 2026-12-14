import OMAStatements.S_mo_385193
import Mathlib


/-! Complementary level masses fix the centered second moment. Jensen gives a sharp two-level extremizer through exponent two. An explicit pointwise majorant extends sharpness through exponent 2+1/64. The remaining dual inequalities involve only real levels, a potential and three explicit one-variable candidate curves. -/

namespace RearrangementEstimate
open OMA.S_mo_385193

private theorem weight_outside (w : Law) (hw : Admissible w) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : w x = 0 := by
  by_contra hn
  exact hx (hw.2.1 x (Finsupp.mem_support_iff.mpr hn))

private theorem balance (w : Law) (hw : Admissible w) (x : ℝ) :
    (1-x) * w x = x * w (1-x) := by
  rcases lt_trichotomy x (1/2 : ℝ) with low | eq | high
  · by_cases hx : x < 0
    · rw [weight_outside w hw (x := x) (by intro h; linarith [h.1]),
          weight_outside w hw (x := 1-x) (by intro h; linarith [h.2])]
      ring
    have h := (hw.2.2.2 (1-x) ⟨by linarith, by linarith⟩).1
    rw [show 1-(1-x) = x by ring] at h
    linarith only [h]
  · subst x
    norm_num
  · by_cases hx : 1 < x
    · rw [weight_outside w hw (x := x) (by intro h; linarith [h.2]),
          weight_outside w hw (x := 1-x) (by intro h; linarith [h.1])]
      ring
    have h := (hw.2.2.2 x ⟨high,le_of_not_gt hx⟩).1
    linarith only [h]

theorem centered_second (w : Law) (hw : Admissible w) :
    (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16 := by
  classical
  let r : ℝ → ℝ := fun x => 1-x
  have inv (x : ℝ) : r (r x) = x := by dsimp [r]; ring
  have inj : Function.Injective r := (show Function.LeftInverse r r from inv).injective
  let T := w.support ∪ w.support.image r
  have mem_r {x : ℝ} (hx : x ∈ T) : r x ∈ T := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem r h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rw [inv]
      exact Finset.mem_union_left _ hz
  have t_image : T.image r = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact mem_r hy
    · intro hx
      exact Finset.mem_image.mpr ⟨r x,mem_r hx,inv x⟩
  let g : ℝ → ℝ := fun x => w x * (x - 1/2) * (x - 1)
  have anti (x : ℝ) : g (r x) = -g x := by
    dsimp [g,r]
    linear_combination (x-1/2) * (balance w hw x).symm
  have hs : ∑ x ∈ T, g x = 0 := by
    have e : ∑ x ∈ T, g x = ∑ x ∈ T, g (r x) := by
      conv_lhs => rw [← t_image]
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
    simp_rw [anti] at e
    rw [Finset.sum_neg_distrib] at e
    linarith
  have hsupport : w.support ⊆ T := Finset.subset_union_left
  have hz : ∑ x ∈ w.support, g x = 0 := by
    rw [← hs]
    apply Finset.sum_subset hsupport
    intro x _ hx
    have e : w x = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hx)
    simp [g,e]
  have e (x : ℝ) : w x * (x - 3/4)^2 = g x + w x * (1/16) := by dsimp [g]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,hz,← Finset.sum_mul,hw.2.2.1]
  ring

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem overlap_nonneg (w : Law) (x y : ℝ) : 0 ≤ overlap w x y :=
  le_max_left _ _

theorem overlap_comm (w : Law) (x y : ℝ) : overlap w x y = overlap w y x := by
  unfold overlap
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

private noncomputable def lowerMass (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ s.filter (· < x), m y

private theorem sum_cumulative_differences (s : Finset ℝ) (m F : ℝ → ℝ) :
    (∑ y ∈ s, (F (lowerMass s m y) - F (lowerMass s m y + m y))) =
      F 0 - F (∑ y ∈ s, m y) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun hmem => (lt_irrefl a) (h a hmem)
    have hbelow : ∀ y ∈ s, lowerMass (insert a s) m y = lowerMass s m y := by
      intro y hy
      simp [lowerMass, Finset.filter_insert, not_lt_of_gt (h y hy)]
    have habove : lowerMass (insert a s) m a = ∑ z ∈ s, m z := by
      simp [lowerMass, Finset.filter_insert, Finset.filter_true_of_mem h]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, habove]
    have heq : (∑ y ∈ s, (F (lowerMass (insert a s) m y) -
        F (lowerMass (insert a s) m y + m y))) =
        ∑ y ∈ s, (F (lowerMass s m y) - F (lowerMass s m y + m y)) := by
      exact Finset.sum_congr rfl fun y hy => by rw [hbelow y hy]
    rw [heq, ih, add_comm (m a)]
    ring

private theorem overlap_interval (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = (max a (min b d)) - (max a (min b c)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem sum_overlap_row (w : Law) (hw : Admissible w) (x : ℝ) (hx : x ∈ w.support) :
    (∑ y ∈ w.support, overlap w x y) = w x := by
  classical
  have h0 : 0 ≤ below w x := Finset.sum_nonneg fun y _ => hw.1 y
  have hsum : (∑ z ∈ w.support, w z) = 1 := hw.2.2.1
  have hadd : below w x + w x ≤ 1 := by
    have hxnot : x ∉ w.support.filter (· < x) := by simp
    have hsub : insert x (w.support.filter (· < x)) ⊆ w.support := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (Finset.mem_filter.mp hy).1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hw.1 y)
    rw [Finset.sum_insert hxnot, hsum] at hle
    simpa [below, add_comm] using hle
  let F : ℝ → ℝ := fun t => max (below w x) (min (below w x + w x) (1 - t))
  calc
    (∑ y ∈ w.support, overlap w x y) =
        ∑ y ∈ w.support, (F (lowerMass w.support w y) -
          F (lowerMass w.support w y + w y)) := by
      apply Finset.sum_congr rfl
      intro y _
      exact overlap_interval _ _ _ _ (by linarith [hw.1 x]) (by linarith [hw.1 y])
    _ = F 0 - F (∑ y ∈ w.support, w y) := sum_cumulative_differences _ _ _
    _ = w x := by
      rw [hsum]
      simp [F, min_eq_left hadd, max_eq_right (show below w x ≤ below w x + w x by
        linarith [hw.1 x]), min_eq_right (show 0 ≤ below w x + w x by linarith [hw.1 x]),
        max_eq_left h0]

theorem sum_overlap_col (w : Law) (hw : Admissible w) (y : ℝ) (hy : y ∈ w.support) :
    (∑ x ∈ w.support, overlap w x y) = w y := by
  simpa only [overlap_comm w _ y] using sum_overlap_row w hw y hy

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem spread_le_half_rpow (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (w : Law) (hw : Admissible w)
    (hcentered : (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16) :
    spread p w ≤ (1 / 2 : ℝ) ^ p := by
  classical
  let s := w.support
  let m : ℝ × ℝ → ℝ := fun z => overlap w z.1 z.2
  let d : ℝ × ℝ → ℝ := fun z => (z.1 - z.2)^2
  have hm : (∑ z ∈ s ×ˢ s, m z) = 1 := by
    rw [Finset.sum_product]
    exact (Finset.sum_congr rfl fun x hx => sum_overlap_row w hw x hx).trans hw.2.2.1
  have hmarg (f : ℝ → ℝ) :
      (∑ z ∈ s ×ˢ s, m z * f z.1) = ∑ x ∈ s, w x * f x := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [m, ← Finset.sum_mul]
    rw [sum_overlap_row w hw x hx]
  have hmarg' (f : ℝ → ℝ) :
      (∑ z ∈ s ×ˢ s, m z * f z.2) = ∑ y ∈ s, w y * f y := by
    rw [Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [m, ← Finset.sum_mul]
    rw [sum_overlap_col w hw y hy]
  have hbound : (∑ z ∈ s ×ˢ s, m z * d z) ≤ 1 / 4 := by
    calc
      _ ≤ ∑ z ∈ s ×ˢ s, m z * (2 * (z.1 - 3 / 4)^2 + 2 * (z.2 - 3 / 4)^2) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (overlap_nonneg _ _ _)
        dsimp [d]
        nlinarith [sq_nonneg (z.1 + z.2 - 3 / 2)]
      _ = (∑ z ∈ s ×ˢ s, (2 * (m z * (z.1 - 3 / 4)^2) +
          2 * (m z * (z.2 - 3 / 4)^2))) := by
        exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hmarg (fun t => (t - 3 / 4)^2), hmarg' (fun t => (t - 3 / 4)^2)]
        change 2 * (∑ x ∈ w.support, w x * (x - 3 / 4)^2) +
          2 * (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = _
        norm_num [hcentered]
  have hrpow (t : ℝ) : (t^2) ^ (p / 2) = |t| ^ p := by
    rw [← sq_abs t, ← Real.rpow_natCast_mul (abs_nonneg t)]
    congr 1
    push_cast
    ring
  have hnonneg : 0 ≤ ∑ z ∈ s ×ˢ s, m z * d z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (overlap_nonneg _ _ _) (sq_nonneg _)
  have hJ := (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith)).le_map_sum
    (t := s ×ˢ s) (w := m) (p := d)
    (fun z _ => overlap_nonneg _ _ _) hm (fun z _ => Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, d, hrpow] at hJ
  have hleft : spread p w = ∑ z ∈ s ×ˢ s, m z * |z.1 - z.2| ^ p := by
    rw [Finset.sum_product]
    rfl
  rw [hleft]
  have heq : (1 / 4 : ℝ) ^ (p / 2) = (1 / 2 : ℝ) ^ p := by
    have h := hrpow (1 / 2)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    convert h using 1
    norm_num
  rw [← heq]
  exact hJ.trans (Real.rpow_le_rpow hnonneg hbound (by linarith))

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

private noncomputable def halfLaw : Law := threeLevels (1 / 2) (1 / 2)

private theorem halfLaw_apply (t : ℝ) :
    halfLaw t = if t = 1 ∨ t = 1 / 2 then 1 / 2 else 0 := by
  classical
  by_cases h1 : t = 1
  · subst t
    norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hh : t = 1 / 2
  · subst t
    norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply]
  have h1' : (1 : ℝ) ≠ t := Ne.symm h1
  have hh' : (1 / 2 : ℝ) ≠ t := Ne.symm hh
  norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply,
    h1, hh, h1', hh', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

private theorem halfLaw_support : halfLaw.support = {1, 1 / 2} := by
  classical
  ext t
  rw [Finsupp.mem_support_iff, halfLaw_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h : t = 1 ∨ t = 1 / 2
  · rw [if_pos h]
    exact iff_of_true (by norm_num) h
  · rw [if_neg h]
    exact iff_of_false (not_not_intro rfl) h

theorem threeLevels_half_admissible : Admissible (threeLevels (1 / 2) (1 / 2)) := by
  change Admissible halfLaw
  classical
  refine ⟨fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [halfLaw_apply]
    split <;> norm_num
  · rw [halfLaw_support] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> norm_num
  · rw [halfLaw_support, Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num [halfLaw_apply]
  · have hbelow : (1 : ℝ) - t < 1 / 2 := by linarith [ht.1]
    have hzero : halfLaw (1 - t) = 0 := by
      rw [halfLaw_apply]
      exact if_neg (fun h => h.elim (by intro he; linarith) (by intro he; linarith))
    rw [hzero]
    have hne : t ≠ (1 / 2 : ℝ) := ne_of_gt ht.1
    simp only [halfLaw_apply, or_iff_left hne]
    by_cases h1 : t = 1
    · subst t; norm_num
    · simp [h1]

private theorem halfLaw_below_one : below halfLaw 1 = 1 / 2 := by
  classical
  have hf : halfLaw.support.filter (· < (1 : ℝ)) = {1 / 2} := by
    ext t
    rw [halfLaw_support]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, ht⟩
      · exact (lt_irrefl _ ht).elim
      · rfl
    · intro ht
      subst t
      norm_num
  simp [below, hf, halfLaw_apply]

private theorem halfLaw_below_half : below halfLaw (1 / 2) = 0 := by
  classical
  have hf : halfLaw.support.filter (· < (1 / 2 : ℝ)) = ∅ := by
    ext t
    rw [halfLaw_support]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]
    rintro ⟨rfl | rfl, ht⟩ <;> norm_num at ht
  rw [below, hf, Finset.sum_empty]

theorem spread_threeLevels_half (p : ℝ) :
    spread p (threeLevels (1 / 2) (1 / 2)) = (1 / 2 : ℝ) ^ p := by
  change (∑ x ∈ halfLaw.support, ∑ y ∈ halfLaw.support, overlap halfLaw x y * |x-y| ^ p) = _
  classical
  rw [halfLaw_support]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({1 / 2} : Finset ℝ) by norm_num),
    Finset.sum_singleton]
  norm_num [overlap, halfLaw_below_one, halfLaw_below_half, halfLaw_apply]
  ring

theorem half_attains_spread (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (hcentered : ∀ w : Law, Admissible w →
      (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16) :
    Admissible (threeLevels (1 / 2) (1 / 2)) ∧
      ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels (1 / 2) (1 / 2)) := by
  refine ⟨threeLevels_half_admissible, fun w hw => ?_⟩
  rw [spread_threeLevels_half]
  exact spread_le_half_rpow p hp hp₂ w hw (hcentered w hw)

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem spread_threeLevels_balanced_interior (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 < x) (hx1 : x < 1) :
    spread p (threeLevels x ((1 - x) / (2 - x))) =
      2 * ((1 - x) / (2 - x)) * x ^ p := by
  classical
  let q : ℝ := (1 - x) / (2 - x)
  let z : ℝ := 1 - x
  let w := threeLevels x q
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq2 : q < 1 / 2 := by
    change (1 - x) / (2 - x) < 1 / 2
    apply (div_lt_iff₀ (by linarith : 0 < 2 - x)).2
    nlinarith
  have hz : z < x := by dsimp [z]; linarith
  have hz1 : z < 1 := hz.trans hx1
  have hmassz : (1 - q) * (1 - x) = q := by
    dsimp [q]
    field_simp [show 2 - x ≠ 0 by linarith]
    ring
  have hmassx : (1 - q) * x = 1 - 2*q := by nlinarith only [hmassz]
  have hbase : w = Finsupp.single 1 q + Finsupp.single x (1 - 2*q) + Finsupp.single z q := by
    simp only [w, threeLevels, hmassz, hmassx, z]
  have hwone : w 1 = q := by
    simp [hbase, Finsupp.add_apply, hx1.ne, hz1.ne]
  have hwx : w x = 1 - 2*q := by
    simp [hbase, Finsupp.add_apply, hx1.ne.symm, hz.ne]
  have hwz : w z = q := by
    simp [hbase, Finsupp.add_apply, hz1.ne.symm, hz.ne.symm]
  have hs : w.support = {1, x, z} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_contra! h
      exact ht (by simp [hbase, Finsupp.add_apply,
        Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2])
    · rintro (rfl | rfl | rfl)
      · exact hwone.trans_ne hq.ne'
      · exact hwx.trans_ne (by linarith)
      · exact hwz.trans_ne hq.ne'
  have hbz : below w z = 0 := by
    unfold below
    have hf : w.support.filter (· < z) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl | rfl, ht⟩
      all_goals linarith
    rw [hf, Finset.sum_empty]
  have hbx : below w x = q := by
    unfold below
    have hf : w.support.filter (· < x) = {z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hz⟩
    rw [hf, Finset.sum_singleton, hwz]
  have hb1 : below w 1 = 1 - q := by
    unfold below
    have hf : w.support.filter (· < 1) = {x, z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hx1⟩
        · exact ⟨Or.inr (Or.inr rfl), hz1⟩
    rw [hf, Finset.sum_insert (by simpa using hz.ne.symm), Finset.sum_singleton, hwx, hwz]
    ring
  change spread p w = 2 * q * x ^ p
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({x,z} : Finset ℝ) by
      simp [hx1.ne.symm, hz1.ne.symm]),
    Finset.sum_insert (show x ∉ ({z} : Finset ℝ) by simpa using hz.ne.symm), Finset.sum_singleton]
  simp only [overlap, hbz, hbx, hb1, hwone, hwx, hwz]
  have hA : 1 - q + q = 1 := by ring
  have hB : q + (1 - 2*q) = 1-q := by ring
  have hC : 1 - (1-q) = q := by ring
  have hE : 0 ≤ 1-q := by linarith
  have hF : q ≤ 1-q := by linarith
  have hG : 1-q ≤ 1 := by linarith
  have hH : q ≤ 1 := by linarith
  simp only [hA, hB, hC, sub_self, sub_zero, zero_add, min_self, max_self,
    min_eq_left hG, min_eq_left hH, min_eq_left hF, min_eq_right hF,
    min_eq_right hG, min_eq_right hH, max_eq_right hq.le, max_eq_left hq.le,
    max_eq_right hE, max_eq_left hE, max_eq_right hF, max_eq_left hF,
    Real.zero_rpow hp.ne', abs_zero, mul_zero, zero_mul, zero_add, add_zero]
  simp only [show 1-z = x by dsimp [z]; ring, show z-1 = -x by dsimp [z]; ring,
    abs_neg, abs_of_pos (show 0 < x by linarith)]
  ring

private theorem spread_single (p a : ℝ) (hp : 0 < p) :
    spread p (Finsupp.single a 1) = 0 := by
  classical
  unfold spread
  simp [Finsupp.support_single, Real.zero_rpow hp.ne']

private theorem spread_twoLevels (p a b r : ℝ) (hp : 0 < p)
    (hab : a < b) (hr : 0 < r) (hr1 : r < 1) :
    spread p (Finsupp.single a r + Finsupp.single b (1-r)) =
      2 * min r (1-r) * (b-a)^p := by
  classical
  let w : Law := Finsupp.single a r + Finsupp.single b (1-r)
  have ha : w a = r := by simp [w, Finsupp.add_apply, hab.ne.symm]
  have hb : w b = 1-r := by simp [w, Finsupp.add_apply, hab.ne]
  have hs : w.support = {a,b} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hn
      by_contra! h
      exact hn (by simp [w, Finsupp.add_apply, Ne.symm h.1, Ne.symm h.2])
    · rintro (rfl | rfl)
      · exact ha.trans_ne hr.ne'
      · exact hb.trans_ne (by linarith)
  have hba : below w a = 0 := by
    have hf : w.support.filter (· < a) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, ht⟩ <;> linarith
    rw [below, hf, Finset.sum_empty]
  have hbb : below w b = r := by
    have hf : w.support.filter (· < b) = {a} := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · rfl
        · linarith
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [below, hf, Finset.sum_singleton, ha]
  change spread p w = _
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show a ∉ ({b} : Finset ℝ) by simpa using hab.ne),
    Finset.sum_singleton, sub_self, abs_zero, Real.zero_rpow hp.ne', mul_zero, add_zero, zero_add]
  have hr' : 0 ≤ 1-r := by linarith
  have hh : r + (1-r) = 1 := by ring
  simp only [overlap, ha, hb, hba, hbb, zero_add, hh, sub_self, sub_zero, max_self,
    min_comm (1 : ℝ), max_eq_right (le_min hr.le hr'),
    abs_of_nonneg (sub_nonneg.mpr hab.le), abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub,
    min_self]
  have hmin : 1 - max r (1-r) = min r (1-r) := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [hmin, max_eq_right (le_min hr.le hr')]
  ring

theorem spread_threeLevels_balanced (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x ((1 - x) / (2 - x))) =
      2 * ((1 - x) / (2 - x)) * x ^ p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have h : threeLevels (1 / 2) ((1 - 1 / 2) / (2 - 1 / 2)) =
        Finsupp.single (1 / 2 : ℝ) (2 / 3 : ℝ) + Finsupp.single 1 (1 - 2 / 3 : ℝ) := by
      ext t
      by_cases h1 : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h2 : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg h1, if_neg h2, add_zero]
    rw [h, spread_twoLevels p (1/2) 1 (2/3) hp (by norm_num) (by norm_num) (by norm_num)]
    congr 1 <;> norm_num [min_def]
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    have h : threeLevels 1 ((1 - 1) / (2 - 1)) = Finsupp.single 1 (1 : ℝ) := by
      norm_num [threeLevels]
    rw [h, spread_single _ _ hp]
    norm_num
  exact spread_threeLevels_balanced_interior p x hp hx hx1

theorem spread_threeLevels_zero (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x 0) = 2 * (1-x) * (2*x-1)^p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have h : threeLevels (1 / 2) 0 = Finsupp.single (1 / 2 : ℝ) (1 : ℝ) := by
      ext t
      by_cases ht : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg ht, ite_self, add_zero]
    rw [h, spread_single _ _ hp]
    norm_num [Real.zero_rpow hp.ne']
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    rw [show threeLevels 1 0 = Finsupp.single 1 (1 : ℝ) by norm_num [threeLevels],
      spread_single _ _ hp]
    norm_num
  have hh : threeLevels x 0 = Finsupp.single (1-x) (1-x) + Finsupp.single x (1-(1-x)) := by
    simp [threeLevels, add_comm]
  rw [hh, spread_twoLevels p _ _ _ hp (by linarith) (by linarith) (by linarith)]
  rw [min_eq_left (by linarith), show x - (1-x) = 2*x-1 by ring]

private theorem spread_threeLevels_mass_half_interior (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 < x) (hx1 : x < 1) :
    spread p (threeLevels x (1/2)) = (1-x)*x^p+x*(1-x)^p := by
  classical
  let q : ℝ := (1 - x) / 2
  let z : ℝ := 1 - x
  let w := threeLevels x (1/2)
  have hq : 0 < q := by dsimp [q]; linarith
  have hq2 : q < 1 / 2 := by dsimp [q]; linarith
  have hz : z < x := by dsimp [z]; linarith
  have hz1 : z < 1 := hz.trans hx1
  have hwdef : w = Finsupp.single 1 (1/2) + Finsupp.single x (1/2-q) + Finsupp.single z q := by
    have ht : (1-1/2 : ℝ) * x = 1/2-q := by dsimp [q]; ring
    have ht' : (1-1/2 : ℝ) * (1-x) = q := by dsimp [q]; ring
    simp only [w, threeLevels, ht, ht', z]
  have hwone : w 1 = 1/2 := by
    simp [hwdef, Finsupp.add_apply, hx1.ne, hz1.ne]
  have hwx : w x = 1/2-q := by
    simp [hwdef, Finsupp.add_apply, hx1.ne.symm, hz.ne]
  have hwz : w z = q := by
    simp [hwdef, Finsupp.add_apply, hz1.ne.symm, hz.ne.symm]
  have hs : w.support = {1, x, z} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_contra! h
      exact ht (by simp [hwdef, Finsupp.add_apply,
        Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2])
    · rintro (rfl | rfl | rfl)
      · exact hwone.trans_ne (by norm_num)
      · exact hwx.trans_ne (by linarith)
      · exact hwz.trans_ne hq.ne'
  have hbz : below w z = 0 := by
    unfold below
    have hf : w.support.filter (· < z) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl | rfl, ht⟩
      all_goals linarith
    rw [hf, Finset.sum_empty]
  have hbx : below w x = q := by
    unfold below
    have hf : w.support.filter (· < x) = {z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hz⟩
    rw [hf, Finset.sum_singleton, hwz]
  have hb1 : below w 1 = 1 / 2 := by
    unfold below
    have hf : w.support.filter (· < 1) = {x, z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hx1⟩
        · exact ⟨Or.inr (Or.inr rfl), hz1⟩
    rw [hf, Finset.sum_insert (by simpa using hz.ne.symm), Finset.sum_singleton, hwx, hwz]
    ring

  change spread p w = _
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({x,z} : Finset ℝ) by
      simp [hx1.ne.symm, hz1.ne.symm]),
    Finset.sum_insert (show x ∉ ({z} : Finset ℝ) by simpa using hz.ne.symm), Finset.sum_singleton]
  simp only [overlap, hbz, hbx, hb1, hwone, hwx, hwz, sub_self, abs_zero,
    Real.zero_rpow hp.ne', mul_zero, add_zero, zero_add]
  have hhalf : (1 : ℝ)-1/2=1/2 := by norm_num
  have hmax : 0 ≤ 1/2-q := by linarith
  have hmax' : 0 ≤ (1/2 : ℝ) := by norm_num
  simp only [show (1/2 : ℝ)+1/2=1 by norm_num, show q+(1/2-q)=1/2 by ring,
    hhalf, sub_self, sub_zero, min_self, max_self, min_eq_left hq2.le,
    min_eq_right (show 1-q ≤ 1 by linarith), max_eq_right hq.le, max_eq_left hq.le,
    max_eq_right hmax, max_eq_right hmax',
    max_eq_right (show (1/2 : ℝ) ≤ 1-q by linarith),
    show (1 : ℝ) - (1-q) = q by ring,
    min_eq_left (show (1/2 : ℝ) ≤ 1 by norm_num),
    min_eq_left (show q ≤ 1-q by linarith),
    max_eq_right (show q ≤ 1-q by linarith),
    max_eq_left (show (1/2 : ℝ) - (1-q) ≤ 0 by linarith),
    max_eq_left (show q - (1/2 : ℝ) ≤ 0 by linarith),
    show (1 : ℝ)-q-1/2=1/2-q by ring, zero_mul, add_zero]
  simp only [show 1-z = x by dsimp [z]; ring, show z-1 = -x by dsimp [z]; ring,
    show x-1 = -(1-x) by ring, abs_neg, abs_of_pos (show 0 < x by linarith),
    abs_of_pos (show 0 < 1-x by linarith)]
  dsimp [q]
  ring

theorem spread_threeLevels_mass_half (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x (1/2)) = (1-x)*x^p+x*(1-x)^p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have hh : threeLevels (1/2) (1/2) = Finsupp.single (1/2 : ℝ) (1/2 : ℝ) +
        Finsupp.single 1 (1-1/2 : ℝ) := by
      ext t
      by_cases h1 : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h2 : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg h1, if_neg h2, add_zero]
    rw [hh, spread_twoLevels p (1/2) 1 (1/2) hp (by norm_num) (by norm_num) (by norm_num)]
    rw [show (1 : ℝ)-1/2=1/2 by norm_num, min_self]
    ring
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    have hh : threeLevels 1 (1/2) = Finsupp.single 1 (1 : ℝ) := by
      ext t
      by_cases ht : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, sub_self, mul_zero, Finsupp.single_zero, add_zero,
        Finsupp.add_apply, Finsupp.single_apply, if_neg ht]
    rw [hh, spread_single _ _ hp]
    norm_num [Real.zero_rpow hp.ne']
  exact spread_threeLevels_mass_half_interior p x hp hx hx1

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem threeLevels_admissible (x q : ℝ) (hx : x ∈ Set.Icc (1/2 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Admissible (threeLevels x q) := by
  classical
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  have hcompl : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hpos : ∀ a b t : ℝ, 0 ≤ b → 0 ≤ (Finsupp.single a b : Law) t := by
    intro a b t hb
    rw [Finsupp.single_apply]
    split <;> positivity
  refine ⟨fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simp only [threeLevels, Finsupp.add_apply]
    exact add_nonneg (add_nonneg (hpos _ _ _ hq.1) (hpos _ _ _ (mul_nonneg hq' hx₀)))
      (hpos _ _ _ (mul_nonneg hq' hcompl))
  · have hn := Finsupp.mem_support_iff.mp ht
    by_contra! h
    have hn1 : (1 : ℝ) ≠ t := by rintro rfl; exact h (by norm_num)
    have hnx : x ≠ t := by rintro rfl; exact h ⟨hx₀, hx.2⟩
    have hnz : 1-x ≠ t := by rintro rfl; exact h ⟨hcompl, by linarith⟩
    exact hn (by simp [threeLevels, Finsupp.add_apply, hn1, hnx, hnz])
  · change (threeLevels x q).sum (fun _ m => m) = 1
    unfold threeLevels
    simp only [Finsupp.sum_add_index' (h := fun (_ : ℝ) (v : ℝ) => v)
      (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index (h := fun (_ : ℝ) (v : ℝ) => v) rfl]
    ring
  · have hzt : 1-x ≠ t := by linarith [hx.1, ht.1]
    have hxt' : x ≠ 1-t := by linarith [hx.1, ht.1]
    have h1t' : (1 : ℝ) ≠ 1-t := by linarith [ht.1]
    have hval : threeLevels x q t =
        (if (1 : ℝ) = t then q else 0) + (if x = t then (1-q)*x else 0) := by
      simp only [threeLevels, Finsupp.add_apply, Finsupp.single_apply, if_neg hzt, add_zero]
    have hval' : threeLevels x q (1-t) = if x = t then (1-q)*(1-x) else 0 := by
      simp only [threeLevels, Finsupp.add_apply, Finsupp.single_apply, if_neg hxt',
        if_neg h1t', zero_add, show (1-x = 1-t) ↔ x = t by constructor <;> intro h <;> linarith]
    rw [hval, hval']
    by_cases ht1 : (1 : ℝ) = t
    · subst t
      by_cases hx1 : x = 1
      · subst x
        norm_num
      · simp [hx1]
    · by_cases hxt : x = t
      · subst t
        rw [if_neg ht1, if_pos rfl, if_pos rfl]
        constructor <;> ring
      · simp [ht1, hxt]

private noncomputable def threeCurveMaximum (p x : ℝ) : ℝ :=
  max (max (2 * (1-x) * (2*x-1)^p) (2 * ((1-x)/(2-x)) * x^p))
    ((1-x)*x^p+x*(1-x)^p)

theorem exists_threeCurve_maximizer (p : ℝ) (hp : 0 < p) :
    ∃ x ∈ Set.Icc (1/2 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ y ∈ Set.Icc (1/2 : ℝ) 1, threeCurveMaximum p y ≤ spread p (threeLevels x q) := by
  let K := Set.Icc (1/2 : ℝ) 1
  have hcont : ContinuousOn (threeCurveMaximum p) K := by
    have hr : Continuous (fun z : ℝ => z ^ p) := Real.continuous_rpow_const hp.le
    have hlin : Continuous (fun z : ℝ => 1-z) := continuous_const.sub continuous_id
    have hlin' : Continuous (fun z : ℝ => 2*z-1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hdiv : ContinuousOn (fun z : ℝ => (1-z)/(2-z)) K :=
      hlin.continuousOn.div (continuous_const.sub continuous_id).continuousOn
        (fun z hz => by have hz' := hz.2; linarith)
    unfold threeCurveMaximum
    exact (((continuous_const.mul hlin).mul (hr.comp hlin')).continuousOn.sup
      ((continuousOn_const.mul hdiv).mul hr.continuousOn)).sup
      ((hlin.mul hr).add (continuous_id.mul (hr.comp hlin))).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := threeCurveMaximum p) (show K.Nonempty from ⟨1, by norm_num [K]⟩) hcont
  have hq : (1-x)/(2-x) ∈ Set.Icc (0 : ℝ) 1 := by
    have hden : 0 < 2-x := by linarith [hx.2]
    refine ⟨div_nonneg (by linarith [hx.2]) hden.le, (div_le_iff₀ hden).2 ?_⟩
    linarith
  have zeroMem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have halfMem : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have choose : ∃ q ∈ Set.Icc (0 : ℝ) 1, threeCurveMaximum p x = spread p (threeLevels x q) := by
    unfold threeCurveMaximum
    rcases max_choice (max (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p))
      ((1-x)*x^p+x*(1-x)^p) with h | h
    · rw [h]
      rcases max_choice (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p) with h' | h'
      · exact ⟨0, zeroMem, h'.trans (spread_threeLevels_zero p x hp hx.1 hx.2).symm⟩
      · exact ⟨_, hq, h'.trans (spread_threeLevels_balanced p x hp hx.1 hx.2).symm⟩
    · exact ⟨_, halfMem, h.trans (spread_threeLevels_mass_half p x hp hx.1 hx.2).symm⟩
  obtain ⟨q, hq, he⟩ := choose
  exact ⟨x, hx, q, hq, threeLevels_admissible x q hx hq, fun y hy => (hmax hy).trans_eq he⟩

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem complementary_average (w : Law) (hw : Admissible w) (φ : ℝ → ℝ) :
    (∑ x ∈ w.support, w x * φ x) =
      ∑ x ∈ w.support, w x * (x * φ x + (1-x) * φ (1-x)) := by
  classical
  let r : ℝ → ℝ := fun x => 1-x
  have inv (x : ℝ) : r (r x) = x := by dsimp [r]; ring
  have inj := (show Function.LeftInverse r r from inv).injective
  let T := w.support ∪ w.support.image r
  have mem_r {x : ℝ} (hx : x ∈ T) : r x ∈ T := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem r h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rw [inv]
      exact Finset.mem_union_left _ hz
  have t_image : T.image r = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact mem_r hy
    · intro hx
      exact Finset.mem_image.mpr ⟨r x,mem_r hx,inv x⟩
  let g : ℝ → ℝ := fun x => w x * (1-x) * (φ x - φ (1-x))
  have anti (x : ℝ) : g (r x) = -g x := by
    dsimp [g,r]
    rw [show 1-(1-x) = x by ring]
    linear_combination (φ x - φ (1-x)) * balance w hw x
  have hs : ∑ x ∈ T, g x = 0 := by
    have e : ∑ x ∈ T, g x = ∑ x ∈ T, g (r x) := by
      conv_lhs => rw [← t_image]
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
    simp_rw [anti] at e
    rw [Finset.sum_neg_distrib] at e
    linarith
  have hz : ∑ x ∈ w.support, g x = 0 := by
    rw [← hs]
    apply Finset.sum_subset (show w.support ⊆ T from Finset.subset_union_left)
    intro x _ hx
    have e : w x = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hx)
    simp [g,e]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hz]
  apply Finset.sum_congr rfl
  intro x _
  dsimp [g]
  ring

theorem spread_dual_bound (w : Law) (hw : Admissible w) (p C : ℝ) (φ : ℝ → ℝ)
    (hmajor : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x-y|^p ≤ φ x + φ y)
    (hbudget : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2*(x*φ x+(1-x)*φ (1-x)) ≤ C) :
    spread p w ≤ C := by
  classical
  unfold spread
  calc
    _ ≤ ∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * (φ x + φ y) := by
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hmajor x (hw.2.1 x hx) y (hw.2.1 y hy)) (overlap_nonneg _ _ _)
    _ = 2 * ∑ x ∈ w.support, w x * φ x := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := w.support) (t := w.support)
        (f := fun x y => overlap w x y * φ y)]
      simp only [← Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun x hx => congrArg (· * φ x) (sum_overlap_row w hw x hx)),
        Finset.sum_congr rfl (fun y hy => congrArg (· * φ y) (sum_overlap_col w hw y hy))]
      ring
    _ = ∑ x ∈ w.support, w x * (2*(x*φ x+(1-x)*φ (1-x))) := by
      rw [complementary_average w hw φ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x ∈ w.support, w x * C := by
      exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hbudget x (hw.2.1 x hx)) (hw.1 x)
    _ = C := by rw [← Finset.sum_mul,hw.2.2.1, one_mul]

end RearrangementEstimate

namespace RearrangementEstimate
open OMA.S_mo_385193

private lemma two_rpow_le_one_add (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    (2:ℝ)^e ≤ 1+e := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) he he'
  norm_num at h ⊢
  exact h

private lemma affinePowerDeriv (a b r u : ℝ) (h : a+b*u ≠ 0) :
    HasDerivAt (fun v : ℝ => (a+b*v)^r) (r*(a+b*u)^(r-1)*b) u := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl h)).comp u
    ((hasDerivAt_id u).const_mul b |>.const_add a)

private lemma budget_curvature (e u : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/64)
    (hu : u ∈ Set.Icc (0:ℝ) (1/4)) :
    -4*(1-2*u)*(1-2*u)^e - 4*(1+u)*(1+u)^e
    + 4*(1+e)*(1+u)*(1-2*u)^e + 2*(1+e)*(1-u)*(1+u)^e ≤ 0 := by
  have ha : 0 < 1-2*u := by linarith [hu.2]
  have hb : 1 ≤ 1+u := by linarith [hu.1]
  have ht := two_rpow_le_one_add e he (by linarith)
  have hamin : 1-e ≤ (1-2*u)^e := by
    have ham : (2:ℝ)⁻¹ ≤ 1-2*u := by norm_num; linarith [hu.2]
    have h := Real.rpow_le_rpow (by norm_num) ham he
    rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)] at h
    have hpos := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) e
    apply le_trans _ h
    rw [← one_div]
    apply (le_div_iff₀ hpos).2
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-e by linarith), sq_nonneg e]
  have hamax : (1-2*u)^e ≤ 1 := Real.rpow_le_one ha.le (by linarith [hu.1]) he
  have hbmin : 1 ≤ (1+u)^e := by
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hb he
  have hbmax : (1+u)^e ≤ 1+e :=
    (Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2] : 1+u ≤ 2) he).trans ht
  have h1 := mul_le_mul_of_nonneg_left hamin (show 0 ≤ 4*(1-2*u) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hbmin (show 0 ≤ 4*(1+u) by linarith [hu.1])
  have h3 := mul_le_mul_of_nonneg_left hamax (show 0 ≤ 4*(1+e)*(1+u) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hbmax (show 0 ≤ 2*(1+e)*(1-u) by
    exact mul_nonneg (by positivity) (by linarith [hu.2]))
  have h5 := mul_le_mul_of_nonneg_left (show 1+u ≤ 5/4 by linarith [hu.2])
    (show 0 ≤ 4*e by positivity)
  have h6 := mul_le_mul_of_nonneg_left (show 1-2*u ≤ 1 by linarith [hu.1])
    (show 0 ≤ 4*e by positivity)
  have h7 := mul_le_mul_of_nonneg_left (show 1-u ≤ 1 by linarith [hu.1])
    (show 0 ≤ 4*e+2*e^2 by positivity)
  have h8 := mul_le_mul_of_nonneg_left (show e ≤ 1/2 by linarith) he
  nlinarith [hu.2]

private noncomputable def nearBudget (p u : ℝ) : ℝ :=
  (1+u)*(1-2*u)^p + 2*(1-u)*(1+u)^p - (1-u)

private noncomputable def nearBudgetDeriv (p u : ℝ) : ℝ :=
  (1-2*u)^p - 2*p*(1+u)*(1-2*u)^(p-1)
  - 2*(1+u)^p + 2*p*(1-u)*(1+u)^(p-1) + 1

private lemma nearBudget_hasDeriv (p u : ℝ) (ha : 1-2*u ≠ 0) (hb : 1+u ≠ 0) :
    HasDerivAt (nearBudget p) (nearBudgetDeriv p u) u := by
  have hA : HasDerivAt (fun v : ℝ => (1-2*v)^p) (p*(1-2*u)^(p-1)*(-2)) u := by
    simpa only [neg_mul, sub_eq_add_neg] using affinePowerDeriv 1 (-2) p u
      (by simpa only [neg_mul, sub_eq_add_neg] using ha)
  have hB : HasDerivAt (fun v : ℝ => (1+v)^p) (p*(1+u)^(p-1)) u := by
    simpa using affinePowerDeriv 1 1 p u (by simpa using hb)
  have hf : HasDerivAt (fun v : ℝ => 1+v) 1 u := (hasDerivAt_id u).const_add 1
  have hg : HasDerivAt (fun v : ℝ => 1-v) (-1) u := (hasDerivAt_id u).const_sub 1
  convert! ((hf.mul hA).add ((hg.const_mul 2).mul hB)).sub hg using 1
  simp only [nearBudgetDeriv]
  ring

private lemma nearBudgetDeriv_hasDeriv (p u : ℝ) (ha : 1-2*u ≠ 0) (hb : 1+u ≠ 0) :
    HasDerivAt (nearBudgetDeriv p)
      (p * (-4*(1-2*u)^(p-1)-4*(1+u)^(p-1)
        +4*(p-1)*(1+u)*(1-2*u)^(p-2)+2*(p-1)*(1-u)*(1+u)^(p-2))) u := by
  have hA (r : ℝ) : HasDerivAt (fun v : ℝ => (1-2*v)^r) (r*(1-2*u)^(r-1)*(-2)) u := by
    simpa only [neg_mul, sub_eq_add_neg] using affinePowerDeriv 1 (-2) r u
      (by simpa only [neg_mul, sub_eq_add_neg] using ha)
  have hB (r : ℝ) : HasDerivAt (fun v : ℝ => (1+v)^r) (r*(1+u)^(r-1)) u := by
    simpa using affinePowerDeriv 1 1 r u (by simpa using hb)
  have hf : HasDerivAt (fun v : ℝ => 1+v) 1 u := (hasDerivAt_id u).const_add 1
  have hg : HasDerivAt (fun v : ℝ => 1-v) (-1) u := (hasDerivAt_id u).const_sub 1
  convert! ((((hA p).sub ((hf.const_mul (2*p)).mul (hA (p-1)))).sub
    ((hB p).const_mul 2)).add ((hg.const_mul (2*p)).mul (hB (p-1)))).add_const 1 using 1
  rw [show p-1-1 = p-2 by ring]
  ring

private lemma nearBudget_le (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 2+1/64)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (1/4)) : nearBudget p u ≤ 2 := by
  let K := Set.Icc (0:ℝ) (1/4)
  have hA (z : ℝ) (hz : z ∈ K) : 0 < 1-2*z := by linarith [hz.2]
  have hB (z : ℝ) (hz : z ∈ K) : 0 < 1+z := by linarith [hz.1]
  have h₁ (z : ℝ) (hz : z ∈ K) :=
    nearBudget_hasDeriv p z (hA z hz).ne' (hB z hz).ne'
  have h₂ (z : ℝ) (hz : z ∈ K) :=
    nearBudgetDeriv_hasDeriv p z (hA z hz).ne' (hB z hz).ne'
  have hC (z : ℝ) (hz : z ∈ K) : deriv (nearBudgetDeriv p) z ≤ 0 := by
    rw [(h₂ z hz).deriv]
    have ha := Real.rpow_add_one (hA z hz).ne' (p-2)
    have hb := Real.rpow_add_one (hB z hz).ne' (p-2)
    rw [show p-2+1 = p-1 by ring] at ha hb
    rw [ha,hb]
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    convert! budget_curvature (p-2) z (by linarith) (by linarith) hz using 1
    ring
  have hanti₂ : AntitoneOn (nearBudgetDeriv p) K :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (h₂ z hz).continuousAt.continuousWithinAt)
      (fun z hz => (h₂ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => hC z (interior_subset hz))
  have hzero : (0:ℝ) ∈ K := by norm_num [K]
  have hD (z : ℝ) (hz : z ∈ K) : deriv (nearBudget p) z ≤ 0 := by
    rw [(h₁ z hz).deriv]
    calc
      _ ≤ nearBudgetDeriv p 0 := hanti₂ hzero hz hz.1
      _ = 0 := by simp [nearBudgetDeriv]; ring
  have hanti₁ : AntitoneOn (nearBudget p) K :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (h₁ z hz).continuousAt.continuousWithinAt)
      (fun z hz => (h₁ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => hD z (interior_subset hz))
  exact (hanti₁ hzero hu hu.1).trans_eq (by norm_num [nearBudget])


private theorem normalized_budget (p t : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 2+1/64)
    (ht : t ∈ Set.Icc (1/2:ℝ) 1) :
    t * |4*t-3|^p + (1-t)*(2*(2*t)^p-1) ≤ 1 := by
  by_cases htnear : t ≤ 5/8
  · have hnear := nearBudget_le p hp hp' (2*t-1) ⟨by linarith [ht.1], by linarith⟩
    unfold nearBudget at hnear
    rw [abs_of_nonpos (show 4*t-3 ≤ 0 by linarith)]
    rw [show 1-2*(2*t-1)=-(4*t-3) by ring, show 1+(2*t-1)=2*t by ring] at hnear
    linarith
  let e : ℝ := p-2
  have he : 0 ≤ e := by dsimp [e]; linarith
  have he' : e ≤ 1/64 := by dsimp [e]; linarith
  have hta : 0 ≤ t := by linarith [ht.1]
  have htb : 0 ≤ 1-t := by linarith [ht.2]
  have hs : |4*t-3|^p ≤ (4*t-3)^2 := by
    have ha := abs_nonneg (4*t-3)
    have hb : |4*t-3| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := Real.rpow_le_rpow_of_exponent_ge' ha hb (by norm_num : (0:ℝ) ≤ 2) hp
    simpa only [← Real.rpow_two, sq_abs, Real.rpow_two] using h
  have hr : (2*t)^p ≤ (2*t)^2*(1+e) := by
    have h := (Real.rpow_le_rpow (show 0 ≤ 2*t by positivity) (by linarith [ht.2]) he).trans
      (two_rpow_le_one_add e he (by linarith))
    have hpow : (2*t)^p = (2*t)^2*(2*t)^e := by
      rw [← Real.rpow_two, ← Real.rpow_add (show 0 < 2*t by linarith [ht.1])]
      congr 1
      dsimp [e]
      ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hz : 2*(2*t)^2*e ≤ 1/8 := by
    have hsquare : (2*t)^2 ≤ 4 := by nlinarith [ht.2, mul_nonneg hta htb]
    have := mul_le_mul_of_nonneg_right hsquare he
    linarith
  have hu : (1/4:ℝ) ≤ 2*t-1 := by linarith
  have hsq : (1/16:ℝ) ≤ (2*t-1)^2 := by nlinarith [sq_nonneg (2*t-1-1/4)]
  have hmain := mul_le_mul_of_nonneg_left hs hta
  have haux := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(1-t) by linarith)
  have hslack := mul_le_mul_of_nonneg_right (show (1/8:ℝ) ≤ 2*(2*t-1)^2 by linarith) htb
  have herr := mul_le_mul_of_nonneg_right hz htb
  nlinarith


private noncomputable def halfProfilePotential (p t : ℝ) : ℝ :=
  if 1/2 ≤ t then (1/2 : ℝ)^p / 2 * |4*t-3|^p else (1-t)^p-(1/2 : ℝ)^p / 2

private lemma center_power_domination (p x y : ℝ) (hp : 1 ≤ p) :
    |x-y|^p ≤ (1/2 : ℝ)^p / 2 * |4*x-3|^p +
      (1/2 : ℝ)^p / 2 * |4*y-3|^p := by
  let a := |4*x-3|
  let b := |4*y-3|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have htri : 2*|x-y| ≤ a/2+b/2 := by
    have h := abs_sub_le (4*x-3) 0 (4*y-3)
    rw [sub_zero, zero_sub, abs_neg, show 4*x-3-(4*y-3)=4*(x-y) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at h
    linarith
  have hJ := (convexOn_rpow hp).2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hJ
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ 2*|x-y|) htri (by linarith : 0 ≤ p)
  have hJ' : (a/2+b/2)^p ≤ (a^p+b^p)/2 := by
    rw [show a/2+b/2=(1/2)*a+(1/2)*b by ring,
      show (a^p+b^p)/2=(1/2)*a^p+(1/2)*b^p by ring]
    exact hJ
  have hscale : (1/2 : ℝ)^p * (2*|x-y|)^p = |x-y|^p := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by positivity),
      show (1/2:ℝ)*(2*|x-y|)=|x-y| by ring]
  calc
    _ = (1/2 : ℝ)^p * (2*|x-y|)^p := hscale.symm
    _ ≤ (1/2 : ℝ)^p * ((a^p+b^p)/2) :=
      mul_le_mul_of_nonneg_left (ht.trans hJ') (by positivity)
    _ = _ := by dsimp [a,b]; ring

private lemma mixed_diff_increasing (p x a : ℝ) (hp : 1 ≤ p)
    (hx : x ∈ Set.Icc (1/2:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    (x-a)^p - (1-a)^p ≤ (x-1/2)^p - (1/2 : ℝ)^p := by
  let K := Set.Icc (0:ℝ) (1/2)
  let f := fun t : ℝ => (x-t)^p-(1-t)^p
  have hD (t : ℝ) : HasDerivAt f (-(p*(x-t)^(p-1)) + p*(1-t)^(p-1)) t := by
    have hd (r : ℝ) := (Real.hasDerivAt_rpow_const (p := p) (x := r-t) (Or.inr hp)).comp t
      ((hasDerivAt_id t).const_sub r)
    convert! (hd x).sub (hd 1) using 1
    ring
  have hM : MonotoneOn f K :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hD t).continuousAt.continuousWithinAt)
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hD t).deriv]
        have ht' : t ∈ K := interior_subset ht
        have hpow := Real.rpow_le_rpow (show 0 ≤ x-t by linarith [hx.1, ht'.2])
          (show x-t ≤ 1-t by linarith [hx.2]) (show 0 ≤ p-1 by linarith)
        have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ p by linarith)
        linarith)
  have h := hM ha (show (1/2 : ℝ) ∈ K by norm_num [K]) ha.2
  simpa only [f, show (1:ℝ)-1/2=1/2 by norm_num] using h

theorem halfProfilePotential_major (p : ℝ) (hp : 1 ≤ p) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |x-y|^p ≤ halfProfilePotential p x + halfProfilePotential p y := by
  have hp₀ : 0 ≤ p := by linarith
  have hmixed (u v : ℝ) (hu : u ∈ Set.Icc (1/2 : ℝ) 1)
      (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvl : v < 1/2) :
      |u-v|^p ≤ halfProfilePotential p u + halfProfilePotential p v := by
    have hv' : v ∈ Set.Icc (0:ℝ) (1/2) := ⟨hv.1, hvl.le⟩
    have ha := mixed_diff_increasing p u v hp hu hv'
    have hb := center_power_domination p u (1/2) hp
    rw [abs_of_nonneg (show 0 ≤ u-1/2 by linarith [hu.1])] at hb
    norm_num at hb
    rw [halfProfilePotential, if_pos hu.1, halfProfilePotential, if_neg (not_le.mpr hvl),
      abs_of_nonneg (show 0 ≤ u-v by linarith [hu.1])]
    linarith
  by_cases hx' : 1/2 ≤ x <;> by_cases hy' : 1/2 ≤ y
  · simp only [halfProfilePotential, if_pos hx', if_pos hy']
    exact center_power_domination p x y hp
  · exact hmixed x y ⟨hx', hx.2⟩ hy (lt_of_not_ge hy')
  · simpa only [abs_sub_comm x y, add_comm] using hmixed y x ⟨hy', hy.2⟩ hx (lt_of_not_ge hx')
  · have hdist : |x-y| ≤ 1/2 := abs_le.2 ⟨by linarith [hx.1, lt_of_not_ge hy'],
        by linarith [hy.1, lt_of_not_ge hx']⟩
    have hh := Real.rpow_le_rpow (abs_nonneg _) hdist hp₀
    have hhx := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-x by linarith [lt_of_not_ge hx']) hp₀
    have hhy := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-y by linarith [lt_of_not_ge hy']) hp₀
    simp only [halfProfilePotential, if_neg hx', if_neg hy']
    linarith

theorem halfProfilePotential_budget (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 2+1/64)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    2*(t*halfProfilePotential p t+(1-t)*halfProfilePotential p (1-t)) ≤ (1/2:ℝ)^p := by
  have halfBudget (x : ℝ) (hx : x ∈ Set.Icc (1/2:ℝ) 1) :
      2*(x*halfProfilePotential p x+(1-x)*halfProfilePotential p (1-x)) ≤ (1/2:ℝ)^p := by
    by_cases hx' : x = 1/2
    · subst x
      have hh : (1:ℝ)-1/2=1/2 := by norm_num
      rw [hh, halfProfilePotential, if_pos (le_refl _)]
      norm_num
      linarith
    have hxlow : ¬1/2 ≤ 1-x := by linarith [lt_of_le_of_ne hx.1 (Ne.symm hx')]
    rw [halfProfilePotential, if_pos hx.1, halfProfilePotential, if_neg hxlow,
      show 1-(1-x)=x by ring]
    have h := normalized_budget p x hp hp' hx
    have hscale : (1/2 : ℝ)^p * (2*x)^p = x^p := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by linarith [hx.1]),
        show (1/2:ℝ)*(2*x)=x by ring]
    have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) p)
    calc
      _ = (1/2:ℝ)^p * (x*|4*x-3|^p + (1-x)*(2*(2*x)^p-1)) := by
        rw [← hscale]
        ring
      _ ≤ _ := by simpa only [mul_one] using H
  by_cases ht' : 1/2 ≤ t
  · exact halfBudget t ⟨ht', ht.2⟩
  · have hh := halfBudget (1-t) ⟨by linarith [lt_of_not_ge ht'], by linarith [ht.1]⟩
    rw [show 1-(1-t)=t by ring, add_comm] at hh
    exact hh

end RearrangementEstimate

namespace OMA.R_mo_385193_R1

open OMA.S_mo_385193 RearrangementEstimate

/-- Certify the two-level value in the parameter range where it bounds the explicit curves. -/
def H1 : Prop := ∀ p : ℝ, 2+1/64 < p →
  (∀ x ∈ Set.Icc (1/2 : ℝ) 1, (max (max (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p)) ((1-x)*x^p+x*(1-x)^p)) ≤ (1/2 : ℝ)^p) →
  (∃ φ : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s-t|^p ≤ φ s + φ t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 2*(t*φ t+(1-t)*φ (1-t)) ≤ ((1/2 : ℝ)^p))

/-- Certify an explicit three-level value in the range where such profiles outperform the two-level law. -/
def H2 : Prop := ∀ p : ℝ, 2+1/64 < p →
  (∃ x ∈ Set.Icc (1/2 : ℝ) 1, (1/2 : ℝ)^p < (max (max (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p)) ((1-x)*x^p+x*(1-x)^p))) →
  ∃ y ∈ Set.Icc (1/2 : ℝ) 1, (∃ φ : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s-t|^p ≤ φ s + φ t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 2*(t*φ t+(1-t)*φ (1-t)) ≤ (max (max (2*(1-y)*(2*y-1)^p) (2*((1-y)/(2-y))*y^p)) ((1-y)*y^p+y*(1-y)^p)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_385193.main := by
  classical
  intro hhalf hthree p hp
  have pos : 0 < p := by linarith
  have hh : (1/2 : ℝ) ∈ Set.Icc (1/2 : ℝ) 1 := by norm_num
  have hq : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  by_cases hlow : p ≤ 2
  · exact ⟨_,hh,_,hq,half_attains_spread p pos.le hlow centered_second⟩
  by_cases hnear : p ≤ 2+1/64
  · refine ⟨_,hh,_,hq,threeLevels_half_admissible,fun w hw => ?_⟩
    rw [spread_threeLevels_half]
    exact spread_dual_bound w hw _ _ (halfProfilePotential p) (halfProfilePotential_major p hp.le)
      (halfProfilePotential_budget p (le_of_not_ge hlow) hnear)
  by_cases hc : ∀ x ∈ Set.Icc (1/2 : ℝ) 1, threeCurveMaximum p x ≤ (1/2 : ℝ)^p
  · obtain ⟨φ,hφ,hB⟩ := hhalf p (lt_of_not_ge hnear) hc
    refine ⟨_,hh,_,hq,threeLevels_half_admissible,fun w hw => ?_⟩
    rw [spread_threeLevels_half]
    exact spread_dual_bound w hw _ _ φ hφ hB
  · push_neg at hc
    obtain ⟨y,hy,φ,hφ,hB⟩ := hthree p (lt_of_not_ge hnear) hc
    obtain ⟨x,hx,q,hq',ha,hmax⟩ := exists_threeCurve_maximizer p pos
    exact ⟨x,hx,q,hq',ha,fun w hw => (spread_dual_bound w hw _ _ φ hφ hB).trans (hmax y hy)⟩

end OMA.R_mo_385193_R1

namespace Wrap1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

/-!
Proof of `OMA.R_mo_385193_R1.H1`:
For `p > 2 + 1/64` satisfying the three-curve bound on `[1/2, 1]`, we first deduce `p < 23/10`
and `c = (1/2)^p > 79/400`, then construct the exact tight potential
`φ(x) = U(x) := c/x - c/2 - x^(p-1) + x^p` for `x ≥ 1/2` and `(1-x)^p - c/2` for `x < 1/2`.
We establish the master inequality `Q(x) = p U(x) - (x - m) U'(x) ≥ 0` on `[1/2, 1]` at the
unique critical point `m ∈ (1/2, 3/4)` of `U`, prove the boundary lemma
`F(x) = x (x - 1/2)^p + (1 - x) x^p - c ≤ 0`, and close all four cases (LL, RL, LR, RR)
via compactness and Fermat's theorem on the triangle `1/2 ≤ s ≤ t ≤ 1`.
-/

namespace MO385193H1

noncomputable section

/-! ### 1. Elementary calculus wrappers -/

private lemma monoOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hfc
  · intro x hx
    rw [interior_Icc] at hx
    exact (hfd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x hx).deriv]
    exact hnn x hx

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfc
  intro x hx
  rw [interior_Icc] at hx
  rw [(hfd x hx).deriv]
  exact hpos x hx

private lemma antiOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  have hm : MonotoneOn (fun x => -f x) (Set.Icc a b) :=
    monoOn_of_hasDerivAt_nonneg hfc.neg (fun x hx => (hfd x hx).neg) (fun x hx => by linarith [hnp x hx])
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

private lemma hasDerivAt_const_div_pow (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  have h := (hasDerivAt_const x c).div (hasDerivAt_pow k x) (pow_ne_zero k hx)
  refine h.congr_deriv ?_
  have hpow : x ^ k ≠ 0 := pow_ne_zero k hx
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    field_simp [hx, hpow]
    ring

private lemma rpow_mul_self_sub_one {x a : ℝ} (hx : 0 < x) :
    x * x ^ (a - 1) = x ^ a := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  ring_nf

private lemma rpow_pow_mul_sub {x a : ℝ} (k : ℕ) (hx : 0 < x) :
    x ^ k * x ^ (a - (k : ℝ)) = x ^ a := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]
  ring_nf

private lemma rpow_half_sub_one (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 1) = 2 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  ring

private lemma rpow_half_sub_two (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 2) = 4 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  ring

/-! ### 2. Parameter bounds `p < 23 / 10` and `c = (1/2)^p` lower bounds -/

private lemma p_lt_23_10 {p : ℝ}
    (hc2 : 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) * (3 / 4 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ p) :
    p < 23 / 10 := by
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h34 : (3 / 4 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h32 : (3 / 2 : ℝ) ^ p ≤ 5 / 2 := by
    rw [h34] at hc2
    have hcoeff : 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) = 2 / 5 := by norm_num
    rw [hcoeff] at hc2
    nlinarith
  by_contra hge
  push Not at hge
  have h1 : (3 / 2 : ℝ) ^ (23 / 10 : ℝ) ≤ 5 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hge).trans h32
  have h2 : ((3 / 2 : ℝ) ^ (23 / 10 : ℝ)) ^ (10 : ℕ) ≤ (5 / 2 : ℝ) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h1 10
  have h3 : ((3 / 2 : ℝ) ^ (23 / 10 : ℝ)) ^ (10 : ℕ) = (3 / 2 : ℝ) ^ (23 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [show (23 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((23 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3] at h2
  norm_num at h2

private lemma c_ge_lin {p : ℝ} (hp2 : 2 < p) :
    (1 - (7 / 10 : ℝ) * (p - 2)) / 4 ≤ (1 / 2 : ℝ) ^ p := by
  have he0 : 0 < p - 2 := by linarith
  have hsplit : (1 / 2 : ℝ) ^ p = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (p - 2) := by
    have hp_eq : p = (2 : ℝ) + (p - 2) := by ring
    conv_lhs => rw [hp_eq]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h2]
  have hexp : (1 / 2 : ℝ) ^ (p - 2) = Real.exp (-(p - 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have h1 : 1 - (p - 2) * Real.log 2 ≤ Real.exp (-(p - 2) * Real.log 2) := by
    linarith [Real.add_one_le_exp (-(p - 2) * Real.log 2)]
  rw [hsplit, hexp]
  nlinarith

private lemma c_gt_79_400 {p : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10) :
    (79 / 400 : ℝ) < (1 / 2 : ℝ) ^ p := by
  have h := c_ge_lin hp2
  linarith

private lemma log_three_halves_gt : (2 / 5 : ℝ) < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  by_contra hle
  push Not at hle
  have hpow : (3 / 2 : ℝ) ^ (5 : ℕ) ≤ (Real.exp (2 / 5)) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hle 5
  have hexp5 : (Real.exp (2 / 5)) ^ (5 : ℕ) = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have he1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [hexp5, hexp2] at hpow
  nlinarith [show (3 / 2 : ℝ) ^ (5 : ℕ) = 243 / 32 by norm_num]

/-! ### 3. The exact tight potential `U`, `φ`, and derivatives of `U` -/

private def U (p x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p

private def U1 (p x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) ^ p / x ^ 2 - (p - 1) * x ^ (p - 2) + p * x ^ (p - 1)

private def U2 (p x : ℝ) : ℝ :=
  2 * (1 / 2 : ℝ) ^ p / x ^ 3 - (p - 1) * (p - 2) * x ^ (p - 3) + p * (p - 1) * x ^ (p - 2)

private def U3 (p x : ℝ) : ℝ :=
  -6 * (1 / 2 : ℝ) ^ p / x ^ 4 - (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4) +
    p * (p - 1) * (p - 2) * x ^ (p - 3)

private def U4 (p x : ℝ) : ℝ :=
  24 * (1 / 2 : ℝ) ^ p / x ^ 5 - (p - 1) * (p - 2) * (p - 3) * (p - 4) * x ^ (p - 5) +
    p * (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4)

private def phi (p x : ℝ) : ℝ :=
  if 1 / 2 ≤ x then U p x else (1 - x) ^ p - (1 / 2 : ℝ) ^ p / 2

private lemma U_half (p : ℝ) : U p (1 / 2) = (1 / 2 : ℝ) ^ p / 2 := by
  unfold U
  rw [rpow_half_sub_one p]
  ring

private lemma U_one (p : ℝ) : U p 1 = (1 / 2 : ℝ) ^ p / 2 := by
  unfold U
  rw [Real.one_rpow, Real.one_rpow]
  ring

private lemma U1_half (p : ℝ) : U1 p (1 / 2) = -2 * p * (1 / 2 : ℝ) ^ p := by
  unfold U1
  rw [rpow_half_sub_two p, rpow_half_sub_one p]
  ring

private lemma hasDerivAt_U (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U p) (U1 p x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) ^ p / y) (-(1 / 2 : ℝ) ^ p / x ^ 2) x := by
    have h := hasDerivAt_const_div_pow ((1 / 2 : ℝ) ^ p) 1 hx.ne'
    simpa [pow_one] using h
  have h2 := hasDerivAt_const x ((1 / 2 : ℝ) ^ p / 2)
  have h3 := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')
  have h4 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
  refine (((h1.sub h2).sub h3).add h4).congr_deriv ?_
  unfold U1
  have hsub : p - 1 - 1 = p - 2 := by ring
  rw [hsub]
  ring

private lemma hasDerivAt_U1 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U1 p) (U2 p x) x := by
  have h1 := hasDerivAt_const_div_pow (-(1 / 2 : ℝ) ^ p) 2 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul (p - 1)
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
  have hall := (h1.sub h2).add h3
  refine hall.congr_deriv ?_
  unfold U2
  have hs1 : p - 2 - 1 = p - 3 := by ring
  have hs2 : p - 1 - 1 = p - 2 := by ring
  rw [hs1, hs2]
  ring

private lemma hasDerivAt_U2 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U2 p) (U3 p x) x := by
  have h1 := hasDerivAt_const_div_pow (2 * (1 / 2 : ℝ) ^ p) 3 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 3) (Or.inl hx.ne')).const_mul ((p - 1) * (p - 2))
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul (p * (p - 1))
  have hall := (h1.sub h2).add h3
  refine hall.congr_deriv ?_
  unfold U3
  have hs1 : p - 3 - 1 = p - 4 := by ring
  have hs2 : p - 2 - 1 = p - 3 := by ring
  rw [hs1, hs2]
  ring

private lemma hasDerivAt_U3 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U3 p) (U4 p x) x := by
  have h1 := hasDerivAt_const_div_pow (-6 * (1 / 2 : ℝ) ^ p) 4 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 4) (Or.inl hx.ne')).const_mul ((p - 1) * (p - 2) * (p - 3))
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 3) (Or.inl hx.ne')).const_mul (p * (p - 1) * (p - 2))
  have hall := (h1.sub h2).add h3
  refine hall.congr_deriv ?_
  unfold U4
  have hs1 : p - 4 - 1 = p - 5 := by ring
  have hs2 : p - 3 - 1 = p - 4 := by ring
  rw [hs1, hs2]
  ring

private lemma budget_eq (p : ℝ) {t : ℝ} (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * (t * phi p t + (1 - t) * phi p (1 - t)) = (1 / 2 : ℝ) ^ p := by
  have hhalf : ∀ x : ℝ, 1 / 2 < x →
      2 * (x * phi p x + (1 - x) * phi p (1 - x)) = (1 / 2 : ℝ) ^ p := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hnot : ¬ (1 / 2 ≤ 1 - x) := by linarith
    unfold phi
    rw [if_pos hx.le, if_neg hnot]
    unfold U
    have h1x : 1 - (1 - x) = x := by ring
    rw [h1x]
    have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx_pos
    have hne : x ≠ 0 := hx_pos.ne'
    calc 2 * (x * ((1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p) +
            (1 - x) * (x ^ p - (1 / 2 : ℝ) ^ p / 2))
        = 2 * ((1 / 2 : ℝ) ^ p - x * ((1 / 2 : ℝ) ^ p / 2) - x * x ^ (p - 1) + x * x ^ p +
            (1 - x) * (x ^ p - (1 / 2 : ℝ) ^ p / 2)) := by
              congr 1; field_simp [hne]
      _ = (1 / 2 : ℝ) ^ p := by rw [hmul]; ring
  rcases lt_trichotomy (1 / 2 : ℝ) t with hlt | heq | hgt
  · exact hhalf t hlt
  · rw [← heq]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1]
    unfold phi
    rw [if_pos le_rfl, U_half]
    ring
  · have h := hhalf (1 - t) (by linarith)
    rw [show (1 : ℝ) - (1 - t) = t by ring, add_comm] at h
    exact h

private lemma U_nonneg {p x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hc2 : 2 * ((1 - x) / (2 - x)) * x ^ p ≤ (1 / 2 : ℝ) ^ p) :
    0 ≤ U p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have h2x_pos : 0 < 2 - x := by linarith [hx.2]
  have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx_pos
  have h1 : 2 * (1 - x) * x ^ p ≤ (2 - x) * (1 / 2 : ℝ) ^ p := by
    have := mul_le_mul_of_nonneg_right hc2 h2x_pos.le
    have hlhs : 2 * ((1 - x) / (2 - x)) * x ^ p * (2 - x) = 2 * (1 - x) * x ^ p := by
      field_simp [h2x_pos.ne']
    linarith
  have h2 : 2 * x * U p x = (2 - x) * (1 / 2 : ℝ) ^ p - 2 * (1 - x) * x ^ p := by
    unfold U
    have hne : x ≠ 0 := hx_pos.ne'
    calc 2 * x * ((1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p)
        = (2 - x) * (1 / 2 : ℝ) ^ p - 2 * (x * x ^ (p - 1)) + 2 * x * x ^ p := by
            field_simp [hne]
      _ = (2 - x) * (1 / 2 : ℝ) ^ p - 2 * (1 - x) * x ^ p := by rw [hmul]; ring
  nlinarith

private lemma U2_pos {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : 0 < U2 p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hrp : x ^ (p - 2) = x * x ^ (p - 3) := by
    rw [← rpow_mul_self_sub_one hx_pos]
    congr 2; ring
  have hfac : U2 p x = 2 * (1 / 2 : ℝ) ^ p / x ^ 3 +
      (p - 1) * x ^ (p - 3) * (p * x - (p - 2)) := by
    unfold U2; rw [hrp]; ring
  rw [hfac]
  have hterm1 : 0 < 2 * (1 / 2 : ℝ) ^ p / x ^ 3 := by positivity
  have hlin : 0 < p * x - (p - 2) := by nlinarith [hx.1]
  have hxp3 : 0 < x ^ (p - 3) := Real.rpow_pos_of_pos hx_pos _
  have hterm2 : 0 < (p - 1) * x ^ (p - 3) * (p * x - (p - 2)) := by
    have hp1 : 0 < p - 1 := by linarith
    positivity
  linarith

private lemma U3_neg {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : U3 p x < 0 := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hc_gt := c_gt_79_400 hp2 hp_lt
  have hxp4 : x ^ 4 * x ^ (p - 4) = x ^ p := rpow_pow_mul_sub 4 hx_pos
  have hxp3 : x ^ 4 * x ^ (p - 3) = x * x ^ p := by
    have h3 := rpow_pow_mul_sub (a := p) 3 hx_pos
    norm_num at h3
    calc x ^ 4 * x ^ (p - 3) = x * (x ^ 3 * x ^ (p - 3)) := by ring
      _ = x * x ^ p := by rw [h3]
  have hmul : x ^ 4 * U3 p x =
      -6 * (1 / 2 : ℝ) ^ p + (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) := by
    unfold U3
    have hne : x ^ 4 ≠ 0 := pow_ne_zero 4 hx_pos.ne'
    calc x ^ 4 * (-6 * (1 / 2 : ℝ) ^ p / x ^ 4 - (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4) +
            p * (p - 1) * (p - 2) * x ^ (p - 3))
        = -6 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (p - 3) * (x ^ 4 * x ^ (p - 4)) +
            p * (p - 1) * (p - 2) * (x ^ 4 * x ^ (p - 3)) := by field_simp [hne]
      _ = -6 * (1 / 2 : ℝ) ^ p + (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) := by
            rw [hxp4, hxp3]; ring
  have hxp_le : x ^ p ≤ 1 := Real.rpow_le_one hx_pos.le hx.2 (by linarith)
  have hxp_nn : 0 ≤ x ^ p := Real.rpow_nonneg hx_pos.le p
  have hpx_le : p * x + 3 - p ≤ 3 := by nlinarith [hx.2]
  have hpx_nn : 0 ≤ p * x + 3 - p := by nlinarith [hx.1]
  have hprod1 : (p - 1) * (p - 2) ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have hprod2 : (p - 1) * (p - 2) * x ^ p ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have hprod3 : (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) ≤ (13 / 10 : ℝ) * (3 / 10) * 3 := by
    nlinarith
  have hneg : x ^ 4 * U3 p x < 0 := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  nlinarith

private lemma U4_pos {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : 0 < U4 p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hc_gt := c_gt_79_400 hp2 hp_lt
  have hxp5 : x ^ 5 * x ^ (p - 5) = x ^ p := rpow_pow_mul_sub 5 hx_pos
  have hxp4 : x ^ 5 * x ^ (p - 4) = x * x ^ p := by
    have h4 := rpow_pow_mul_sub (a := p) 4 hx_pos
    norm_num at h4
    calc x ^ 5 * x ^ (p - 4) = x * (x ^ 4 * x ^ (p - 4)) := by ring
      _ = x * x ^ p := by rw [h4]
  have hmul : x ^ 5 * U4 p x =
      24 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (3 - p) * x ^ p * (p * x + 4 - p) := by
    unfold U4
    have hne : x ^ 5 ≠ 0 := pow_ne_zero 5 hx_pos.ne'
    calc x ^ 5 * (24 * (1 / 2 : ℝ) ^ p / x ^ 5 - (p - 1) * (p - 2) * (p - 3) * (p - 4) * x ^ (p - 5) +
            p * (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4))
        = 24 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (p - 3) * (p - 4) * (x ^ 5 * x ^ (p - 5)) +
            p * (p - 1) * (p - 2) * (p - 3) * (x ^ 5 * x ^ (p - 4)) := by field_simp [hne]
      _ = 24 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (3 - p) * x ^ p * (p * x + 4 - p) := by
            rw [hxp5, hxp4]; ring
  have hxp_le : x ^ p ≤ 1 := Real.rpow_le_one hx_pos.le hx.2 (by linarith)
  have hxp_nn : 0 ≤ x ^ p := Real.rpow_nonneg hx_pos.le p
  have hpx_le : p * x + 4 - p ≤ 4 := by nlinarith [hx.2]
  have hpx_nn : 0 ≤ p * x + 4 - p := by nlinarith [hx.1]
  have h1 : (p - 1) * (p - 2) ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have h2 : (p - 1) * (p - 2) * (3 - p) ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have h3 : (p - 1) * (p - 2) * (3 - p) * x ^ p ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have h4 : (p - 1) * (p - 2) * (3 - p) * x ^ p * (p * x + 4 - p) ≤
      (13 / 10 : ℝ) * (3 / 10) * 4 := by nlinarith
  have hpos : 0 < x ^ 5 * U4 p x := by linarith
  have hx5 : 0 < x ^ 5 := by positivity
  nlinarith

/-! ### 4. Critical point `m ∈ (1/2, 3/4)` of `U` -/

private lemma U1_three_fourths_pos {p : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10) :
    0 < U1 p (3 / 4) := by
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h34p : (3 / 4 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h34_m1 : (3 / 4 : ℝ) ^ (p - 1) = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ p := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one]; ring
  have h34_m2 : (3 / 4 : ℝ) ^ (p - 2) = (16 / 9 : ℝ) * (3 / 4 : ℝ) ^ p := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3 / 4)]
    have h2 : (3 / 4 : ℝ) ^ (2 : ℝ) = 9 / 16 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2]; ring
  have hU1_eq : U1 p (3 / 4) =
      (16 / 9 : ℝ) * (1 / 2 : ℝ) ^ p * ((3 / 2 : ℝ) ^ p * (1 - p / 4) - 1) := by
    unfold U1
    rw [h34_m1, h34_m2, h34p]
    ring
  rw [hU1_eq]
  have h32_ge : (9 / 4 : ℝ) * (1 + (2 / 5 : ℝ) * (p - 2)) ≤ (3 / 2 : ℝ) ^ p := by
    have hsplit : (3 / 2 : ℝ) ^ p = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (p - 2) := by
      have hp_eq : p = (2 : ℝ) + (p - 2) := by ring
      conv_lhs => rw [hp_eq]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2)]
      have h2 : (3 / 2 : ℝ) ^ (2 : ℝ) = 9 / 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [h2]
    have hexp : (3 / 2 : ℝ) ^ (p - 2) = Real.exp ((p - 2) * Real.log (3 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; ring_nf
    have hlin : 1 + (p - 2) * Real.log (3 / 2) ≤ Real.exp ((p - 2) * Real.log (3 / 2)) := by
      linarith [Real.add_one_le_exp ((p - 2) * Real.log (3 / 2))]
    have hlog := log_three_halves_gt
    rw [hsplit, hexp]
    nlinarith
  have hprod : 1 < (9 / 4 : ℝ) * (1 + (2 / 5 : ℝ) * (p - 2)) * (1 - p / 4) := by
    nlinarith
  have hpos_fac : 0 < (3 / 2 : ℝ) ^ p * (1 - p / 4) - 1 := by nlinarith
  positivity

private lemma exists_crit_pt {p : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10) :
    ∃ m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), U1 p m = 0 := by
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hneg : U1 p (1 / 2) < 0 := by rw [U1_half]; nlinarith
  have hpos : 0 < U1 p (3 / 4) := U1_three_fourths_pos hp2 hp_lt
  have hcont : ContinuousOn (U1 p) (Set.Icc (1 / 2) (3 / 4)) := fun x hx =>
    (hasDerivAt_U1 p (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Ioo (U1 p (1 / 2)) (U1 p (3 / 4)) := ⟨hneg, hpos⟩
  exact intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hcont hmem

/-! ### 5. Master one-variable inequality `Q x = p U x - (x - m) U' x ≥ 0` on `[1/2, 1]` -/

private def Q (p m x : ℝ) : ℝ := p * U p x - (x - m) * U1 p x
private def Q1 (p m x : ℝ) : ℝ := (p - 1) * U1 p x - (x - m) * U2 p x
private def Q2 (p m x : ℝ) : ℝ := (p - 2) * U2 p x - (x - m) * U3 p x
private def Q3 (p m x : ℝ) : ℝ := (p - 3) * U3 p x + (m - x) * U4 p x

private lemma hasDerivAt_Q (p m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Q p m) (Q1 p m x) x := by
  have h1 := (hasDerivAt_U p hx).const_mul p
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x m)).mul (hasDerivAt_U1 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [Q1]; ring

private lemma hasDerivAt_Q1 (p m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Q1 p m) (Q2 p m x) x := by
  have h1 := (hasDerivAt_U1 p hx).const_mul (p - 1)
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x m)).mul (hasDerivAt_U2 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [Q2]; ring

private lemma hasDerivAt_Q2 (p m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Q2 p m) (Q3 p m x) x := by
  have h1 := (hasDerivAt_U2 p hx).const_mul (p - 2)
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x m)).mul (hasDerivAt_U3 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [Q3]; ring

private lemma Q_nonneg {p m : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) (hm0 : U1 p m = 0)
    (hUm : 0 ≤ U p m) {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 ≤ Q p m x := by
  have hQm : 0 ≤ Q p m m := by unfold Q; nlinarith
  have hQ1m : Q1 p m m = 0 := by unfold Q1; rw [hm0]; ring
  by_cases hxm : m ≤ x
  · -- Right side [m, 1]: Q'' > 0 and Q' m = 0 ⇒ Q' ≥ 0 ⇒ Q x ≥ Q m ≥ 0
    have hQ1_mono : MonotoneOn (Q1 p m) (Set.Icc m 1) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun y hy => (hasDerivAt_Q1 p m (by linarith [hy.1, hm.1])).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_Q1 p m (by linarith [hy.1, hm.1]))
        (fun y hy => ?_)
      have hyIcc : y ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hy.1, hm.1], hy.2.le⟩
      have h2 := U2_pos hp2 hp_lt hyIcc
      have h3 := U3_neg hp2 hp_lt hyIcc
      unfold Q2
      nlinarith [hy.1]
    have hQ_mono : MonotoneOn (Q p m) (Set.Icc m 1) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun y hy => (hasDerivAt_Q p m (by linarith [hy.1, hm.1])).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_Q p m (by linarith [hy.1, hm.1]))
        (fun y hy => ?_)
      have := hQ1_mono ⟨le_rfl, by linarith [hm.2]⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le
      linarith
    have := hQ_mono ⟨le_rfl, by linarith [hm.2]⟩ ⟨hxm, hx.2⟩ hxm
    linarith
  · -- Left side [1/2, m]: Q''' > 0 ⇒ Q'' strictly increasing ⇒ min of Q is at 1/2 or m
    push Not at hxm
    have hQ_cont : ContinuousOn (Q p m) (Set.Icc (1 / 2) m) := fun y hy =>
      (hasDerivAt_Q p m (by linarith [hy.1])).continuousAt.continuousWithinAt
    have hne : (Set.Icc (1 / 2 : ℝ) m).Nonempty := ⟨m, hm.1.le, le_rfl⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hQ_cont
    have hx₀_ge : 0 ≤ Q p m x₀ := by
      by_cases hleft : x₀ = 1 / 2
      · rw [hleft]
        unfold Q
        rw [U_half, U1_half]
        have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
        have hcalc : p * ((1 / 2 : ℝ) ^ p / 2) - (1 / 2 - m) * (-2 * p * (1 / 2 : ℝ) ^ p) =
            p * (1 / 2 : ℝ) ^ p / 2 * (3 - 4 * m) := by ring
        rw [hcalc]
        have h34 : 0 < 3 - 4 * m := by linarith [hm.2]
        positivity
      · by_cases hright : x₀ = m
        · rw [hright]; exact hQm
        · -- Interior minimizer x₀ ∈ (1/2, m) is impossible because Q''' > 0 on [1/2, m]
          exfalso
          have hx₀_oo : x₀ ∈ Set.Ioo (1 / 2) m :=
            ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hleft), lt_of_le_of_ne hx₀_mem.2 hright⟩
          have hloc : IsLocalMin (Q p m) x₀ :=
            hx₀_min.isLocalMin (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2)
          have hQ1x₀ : Q1 p m x₀ = 0 :=
            hloc.hasDerivAt_eq_zero (hasDerivAt_Q p m (by linarith [hx₀_oo.1]))
          -- By MVT on Q1 over [x₀, m], ∃ ξ ∈ (x₀, m) with Q2 ξ = 0
          have hQ1_cont : ContinuousOn (Q1 p m) (Set.Icc x₀ m) := fun y hy =>
            (hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1])).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hQ2ξ⟩ := exists_hasDerivAt_eq_slope (Q1 p m) (Q2 p m) hx₀_oo.2 hQ1_cont
            (fun y hy => hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1]))
          rw [hQ1m, hQ1x₀, sub_self, zero_div] at hQ2ξ
          -- Q2 is strictly increasing on [1/2, m] since Q3 > 0
          have hQ2_smono : StrictMonoOn (Q2 p m) (Set.Icc (1 / 2) m) := by
            refine strictMonoOn_of_hasDerivAt_pos
              (fun y hy => (hasDerivAt_Q2 p m (by linarith [hy.1])).continuousAt.continuousWithinAt)
              (fun y hy => hasDerivAt_Q2 p m (by linarith [hy.1]))
              (fun y hy => ?_)
            have hyIcc : y ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hy.1.le, by linarith [hy.2, hm.2]⟩
            have h3 := U3_neg hp2 hp_lt hyIcc
            have h4 := U4_pos hp2 hp_lt hyIcc
            unfold Q3
            nlinarith [hy.2]
          -- Q1 < 0 on (x₀, m): strictly decreasing on [x₀, ξ] and strictly increasing on [ξ, m]
          have hQ1_neg : ∀ t ∈ Set.Ioo x₀ m, Q1 p m t < 0 := by
            intro t ht
            by_cases htξ : t ≤ ξ
            · have hanti : StrictMonoOn (fun y => -Q1 p m y) (Set.Icc x₀ ξ) := by
                refine strictMonoOn_of_hasDerivAt_pos
                  (fun y hy => ((hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1])).neg).continuousAt.continuousWithinAt)
                  (fun y hy => (hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1])).neg)
                  (fun y hy => ?_)
                have hlt := hQ2_smono ⟨by linarith [hy.1, hx₀_oo.1], by linarith [hy.2, hξ.2]⟩
                  ⟨by linarith [hξ.1, hx₀_oo.1], hξ.2.le⟩ hy.2
                linarith
              have hlt := hanti ⟨le_rfl, hξ.1.le⟩ ⟨ht.1.le, htξ⟩ ht.1
              linarith
            · push Not at htξ
              have hmono : StrictMonoOn (Q1 p m) (Set.Icc ξ m) := by
                refine strictMonoOn_of_hasDerivAt_pos
                  (fun y hy => (hasDerivAt_Q1 p m (by linarith [hy.1, hξ.1, hx₀_oo.1])).continuousAt.continuousWithinAt)
                  (fun y hy => hasDerivAt_Q1 p m (by linarith [hy.1, hξ.1, hx₀_oo.1]))
                  (fun y hy => ?_)
                have hlt := hQ2_smono ⟨by linarith [hξ.1, hx₀_oo.1], hξ.2.le⟩
                  ⟨by linarith [hy.1, hξ.1, hx₀_oo.1], hy.2.le⟩ hy.1
                linarith
              have hlt := hmono ⟨htξ.le, ht.2.le⟩ ⟨hξ.2.le, le_rfl⟩ ht.2
              linarith
          -- MVT on Q over [x₀, m] yields Q m < Q x₀, contradicting hx₀_min
          have hQ_cont' : ContinuousOn (Q p m) (Set.Icc x₀ m) :=
            hQ_cont.mono (Set.Icc_subset_Icc hx₀_mem.1 le_rfl)
          obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (Q p m) (Q1 p m) hx₀_oo.2 hQ_cont'
            (fun y hy => hasDerivAt_Q p m (by linarith [hy.1, hx₀_oo.1]))
          have hη_neg : Q1 p m η < 0 := hQ1_neg η hη
          have hm_sub : 0 < m - x₀ := by linarith [hx₀_oo.2]
          have hQm_lt : Q p m m < Q p m x₀ := by
            have h1 : (Q p m m - Q p m x₀) / (m - x₀) < 0 := by linarith
            have h2 := div_mul_cancel₀ (Q p m m - Q p m x₀) hm_sub.ne'
            nlinarith
          have hle : Q p m x₀ ≤ Q p m m := hx₀_min ⟨hm.1.le, le_rfl⟩
          linarith
    exact hx₀_ge.trans (hx₀_min ⟨hx.1, hxm.le⟩)

/-! ### 6. Boundary lemma `F x = x (x - 1/2)^p + (1 - x) x^p - c ≤ 0` on `[1/2, 1]` -/

private def F (p x : ℝ) : ℝ :=
  x * (x - 1 / 2) ^ p + (1 - x) * x ^ p - (1 / 2 : ℝ) ^ p

private def F1 (p x : ℝ) : ℝ :=
  (x - 1 / 2) ^ p + p * x * (x - 1 / 2) ^ (p - 1) - x ^ p + p * (1 - x) * x ^ (p - 1)

private def G (p u : ℝ) : ℝ :=
  p * u ^ (p - 1) + u ^ p + (p - 1) - 2 * p * u

private def G1 (p u : ℝ) : ℝ :=
  p * ((p - 1) * u ^ (p - 2) + u ^ (p - 1) - 2)

private lemma hasDerivAt_F (p : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt (F p) (F1 p x) x := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x - 1 / 2 := by linarith
  have hd_sub : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x :=
    ((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2))).congr_deriv (by norm_num)
  have hd_r1 := hd_sub.rpow_const (p := p) (Or.inl hxh.ne')
  have ht1 := (hasDerivAt_id x).mul hd_r1
  have hd_1x : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  have ht2 := hd_1x.mul (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx0.ne'))
  have hall := (ht1.add ht2).sub (hasDerivAt_const x ((1 / 2 : ℝ) ^ p))
  refine hall.congr_deriv ?_
  dsimp [F1]; ring

private lemma hasDerivAt_G (p : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G p) (G1 p u) u := by
  have h1 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu.ne')).const_mul p
  have h2 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')
  have h3 := hasDerivAt_const u (p - 1)
  have h4 := (hasDerivAt_id u).const_mul (2 * p)
  refine (((h1.add h2).add h3).sub h4).congr_deriv ?_
  unfold G1
  have hsub : p - 1 - 1 = p - 2 := by ring
  rw [hsub]
  ring

private lemma G_pos {p u : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < G p u := by
  have hcont : ContinuousOn (G p) (Set.Icc u (1 / 2)) := fun y hy =>
    (hasDerivAt_G p (by linarith [hy.1, hu.1])).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (G p) (Set.Icc u (1 / 2)) := by
    refine antiOn_of_hasDerivAt_nonpos hcont
      (fun y hy => hasDerivAt_G p (by linarith [hy.1, hu.1]))
      (fun y hy => ?_)
    have hy0 : 0 < y := by linarith [hy.1, hu.1]
    have hy1 : y ≤ 1 := by linarith [hy.2]
    have h1 : y ^ (p - 2) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by linarith)
    have h2 : y ^ (p - 1) ≤ y := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith : (1 : ℝ) ≤ p - 1)
    have hinner : (p - 1) * y ^ (p - 2) + y ^ (p - 1) - 2 ≤ 0 := by nlinarith [hy.2]
    unfold G1
    nlinarith
  have hle : G p (1 / 2) ≤ G p u := hanti ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le
  have hGhalf : G p (1 / 2) = (2 * p + 1) * (1 / 2 : ℝ) ^ p - 1 := by
    unfold G
    rw [rpow_half_sub_one p]
    ring
  have hc_lin := c_ge_lin hp2
  have hGhalf_pos : 0 < G p (1 / 2) := by
    rw [hGhalf]
    nlinarith
  linarith

private lemma F_nonpos {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : F p x ≤ 0 := by
  have hcont : ContinuousOn (F p) (Set.Icc (1 / 2) 1) := by
    unfold F
    have h1 : ContinuousOn (fun y : ℝ => (y - 1 / 2) ^ p) (Set.Icc (1 / 2) 1) := by
      intro y _
      exact ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by linarith))).continuousWithinAt
    have h2 : ContinuousOn (fun y : ℝ => y ^ p) (Set.Icc (1 / 2) 1) := by
      intro y _
      exact (Real.continuousAt_rpow_const y p (Or.inr (by linarith))).continuousWithinAt
    exact ((continuousOn_id.mul h1).add ((continuousOn_const.sub continuousOn_id).mul h2)).sub
      continuousOn_const
  have hmono : MonotoneOn (F p) (Set.Icc (1 / 2) 1) := by
    refine monoOn_of_hasDerivAt_nonneg hcont
      (fun y hy => hasDerivAt_F p hy.1)
      (fun y hy => ?_)
    have hy0 : 0 < y := by linarith [hy.1]
    set u : ℝ := 1 - 1 / (2 * y)
    have hu_oo : u ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      constructor
      · have : 1 < 2 * y := by linarith [hy.1]
        have : 1 / (2 * y) < 1 := (div_lt_one (by linarith)).mpr this
        linarith
      · have : 2 * y < 2 := by linarith [hy.2]
        have : 1 / 2 < 1 / (2 * y) := by
          rw [one_div_lt_one_div (by norm_num) (by linarith)]
          linarith
        linarith
    have hux : y - 1 / 2 = u * y := by
      dsimp [u]; field_simp [hy0.ne']
    have h1y : 1 - y = (1 - 2 * u) * y := by
      dsimp [u]; field_simp [hy0.ne']; ring
    have hmul_y : y * y ^ (p - 1) = y ^ p := rpow_mul_self_sub_one hy0
    have hfac : F1 p y = y ^ p * G p u := by
      unfold F1 G
      rw [hux, h1y, Real.mul_rpow hu_oo.1.le hy0.le, Real.mul_rpow hu_oo.1.le hy0.le]
      calc u ^ p * y ^ p + p * y * (u ^ (p - 1) * y ^ (p - 1)) - y ^ p +
              p * ((1 - 2 * u) * y) * y ^ (p - 1)
          = u ^ p * y ^ p + p * u ^ (p - 1) * (y * y ^ (p - 1)) - y ^ p +
              p * (1 - 2 * u) * (y * y ^ (p - 1)) := by ring
        _ = y ^ p * (p * u ^ (p - 1) + u ^ p + (p - 1) - 2 * p * u) := by
              rw [hmul_y]; ring
    rw [hfac]
    have hG := G_pos hp2 hp_lt hu_oo
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy0 p
    positivity
  have hle := hmono hx ⟨by norm_num, le_rfl⟩ hx.2
  have hF1 : F p 1 = 0 := by unfold F; ring
  linarith

private lemma F_equiv_U_half {p x : ℝ} (hx : 0 < x) :
    (x - 1 / 2) ^ p - (1 / 2 : ℝ) ^ p / 2 - U p x = F p x / x := by
  have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx
  have hne : x ≠ 0 := hx.ne'
  rw [eq_div_iff hne]
  unfold U F
  calc ((x - 1 / 2) ^ p - (1 / 2 : ℝ) ^ p / 2 -
          ((1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p)) * x
      = x * (x - 1 / 2) ^ p - (1 / 2 : ℝ) ^ p + x * x ^ (p - 1) - x * x ^ p := by
          field_simp [hne]; ring
    _ = x * (x - 1 / 2) ^ p + (1 - x) * x ^ p - (1 / 2 : ℝ) ^ p := by rw [hmul]; ring

/-! ### 7. All four cases of `|s - t|^p ≤ phi p s + phi p t` on `[0, 1]^2` -/

private lemma major_RL {p s v : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) (hv0 : 0 ≤ v) (hv : v < 1 / 2) :
    |s - v| ^ p ≤ phi p s + phi p v := by
  set t : ℝ := 1 - v
  have ht : t ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsv_nn : 0 ≤ s - v := by linarith [hs.1]
  have habs : |s - v| = t - (1 - s) := by
    rw [abs_of_nonneg hsv_nn]; dsimp [t]; ring
  have hnotv : ¬ (1 / 2 ≤ v) := by linarith
  unfold phi
  rw [if_pos hs.1, if_neg hnotv, habs]
  have h1v : 1 - v = t := rfl
  rw [h1v]
  -- r ↦ r^p - (r - (1 - s))^p is monotone on [1/2, 1]
  let h : ℝ → ℝ := fun r => r ^ p - (r - (1 - s)) ^ p
  let h' : ℝ → ℝ := fun r => p * (r ^ (p - 1) - (r - (1 - s)) ^ (p - 1))
  have hcont : ContinuousOn h (Set.Icc (1 / 2) 1) := by
    intro r _
    have hc1 : ContinuousAt (fun y : ℝ => y ^ p) r :=
      Real.continuousAt_rpow_const r p (Or.inr (by linarith))
    have hc2 : ContinuousAt (fun y : ℝ => (y - (1 - s)) ^ p) r :=
      (continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by linarith))
    exact (hc1.sub hc2).continuousWithinAt
  have hmono : MonotoneOn h (Set.Icc (1 / 2) 1) := by
    refine monoOn_of_hasDerivAt_nonneg (f' := h') hcont (fun r hr => ?_) (fun r hr => ?_)
    · have hr0 : 0 < r := by linarith [hr.1]
      have hrs0 : 0 < r - (1 - s) := by linarith [hr.1, hs.1]
      have hd1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hr0.ne')
      have hd2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hrs0.ne')).comp r
        ((hasDerivAt_id r).sub (hasDerivAt_const r (1 - s)))
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp [h']; ring
    · have hrs0 : 0 ≤ r - (1 - s) := by linarith [hr.1, hs.1]
      have hle : r - (1 - s) ≤ r := by linarith [hs.2]
      have hrp := Real.rpow_le_rpow hrs0 hle (by linarith : 0 ≤ p - 1)
      dsimp [h']; nlinarith
  have hstep : h (1 / 2) ≤ h t := hmono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hs0 : 0 < s := by linarith [hs.1]
  have hF := F_nonpos hp2 hp_lt hs
  have hFeq := F_equiv_U_half (p := p) hs0
  have hFdiv : F p s / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hF hs0.le
  have h12 : (1 / 2 : ℝ) - (1 - s) = s - 1 / 2 := by ring
  dsimp [h] at hstep
  rw [h12] at hstep
  linarith

private lemma major_RR_le {p m : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) (hm0 : U1 p m = 0)
    (hc2 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 2 * ((1 - x) / (2 - x)) * x ^ p ≤ (1 / 2 : ℝ) ^ p)
    (hc3 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (1 - x) * x ^ p + x * (1 - x) ^ p ≤ (1 / 2 : ℝ) ^ p)
    {s t : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (hst : s ≤ t) :
    (t - s) ^ p ≤ U p s + U p t := by
  let T : Set (ℝ × ℝ) := {q | 1 / 2 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}
  let H : ℝ × ℝ → ℝ := fun q => (q.2 - q.1) ^ p - U p q.1 - U p q.2
  have hT_sub : T ⊆ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hab, hb⟩
    exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩
  have hT_closed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hT_compact : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hT_closed hT_sub
  have hT_ne : T.Nonempty := ⟨(1 / 2, 1 / 2), le_rfl, le_rfl, by norm_num⟩
  have hU_cont : ContinuousOn (U p) (Set.Icc (1 / 2) 1) := fun x hx =>
    (hasDerivAt_U p (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn H T := by
    intro q hq
    have hq1 : q.1 ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq).1
    have hq2 : q.2 ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq).2
    have h1 : ContinuousAt (fun r : ℝ × ℝ => (r.2 - r.1) ^ p) q :=
      (continuousAt_snd.sub continuousAt_fst).rpow_const (Or.inr (by linarith))
    have h2 : ContinuousAt (fun r : ℝ × ℝ => U p r.1) q :=
      ((hasDerivAt_U p (by linarith [hq1.1])).continuousAt).comp continuousAt_fst
    have h3 : ContinuousAt (fun r : ℝ × ℝ => U p r.2) q :=
      ((hasDerivAt_U p (by linarith [hq2.1])).continuousAt).comp continuousAt_snd
    exact ((h1.sub h2).sub h3).continuousWithinAt
  obtain ⟨⟨s₀, t₀⟩, hq₀_mem, hq₀_max⟩ := hT_compact.exists_isMaxOn hT_ne hH_cont
  have hs₀_Icc : s₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq₀_mem).1
  have ht₀_Icc : t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq₀_mem).2
  have hH_le_zero : H (s₀, t₀) ≤ 0 := by
    by_cases heq : s₀ = t₀
    · dsimp [H]
      rw [heq, sub_self, Real.zero_rpow (by linarith)]
      have hU := U_nonneg ht₀_Icc (hc2 t₀ ht₀_Icc)
      linarith
    · by_cases hs_half : s₀ = 1 / 2
      · dsimp [H]
        rw [hs_half, U_half]
        have ht0 : 0 < t₀ := by linarith [ht₀_Icc.1]
        have hF := F_nonpos hp2 hp_lt ht₀_Icc
        have hFeq := F_equiv_U_half (p := p) ht0
        have hFdiv : F p t₀ / t₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hF ht0.le
        linarith
      · by_cases ht_one : t₀ = 1
        · dsimp [H]
          rw [ht_one, U_one]
          have hs0 : 0 < s₀ := by linarith [hs₀_Icc.1]
          have hmul : s₀ * s₀ ^ (p - 1) = s₀ ^ p := rpow_mul_self_sub_one hs0
          have hc3_s := hc3 s₀ hs₀_Icc
          have hid : s₀ * ((1 - s₀) ^ p - U p s₀ - (1 / 2 : ℝ) ^ p / 2) =
              (1 - s₀) * s₀ ^ p + s₀ * (1 - s₀) ^ p - (1 / 2 : ℝ) ^ p := by
            unfold U
            have hne : s₀ ≠ 0 := hs0.ne'
            calc s₀ * ((1 - s₀) ^ p - ((1 / 2 : ℝ) ^ p / s₀ - (1 / 2 : ℝ) ^ p / 2 -
                    s₀ ^ (p - 1) + s₀ ^ p) - (1 / 2 : ℝ) ^ p / 2)
                = s₀ * (1 - s₀) ^ p - (1 / 2 : ℝ) ^ p + s₀ * s₀ ^ (p - 1) - s₀ * s₀ ^ p := by
                    field_simp [hne]; ring
              _ = (1 - s₀) * s₀ ^ p + s₀ * (1 - s₀) ^ p - (1 / 2 : ℝ) ^ p := by
                    rw [hmul]; ring
          nlinarith
        · -- Interior maximum: 1/2 < s₀ < t₀ < 1
          have hs_gt : 1 / 2 < s₀ := lt_of_le_of_ne hq₀_mem.1 (Ne.symm hs_half)
          have hst_lt : s₀ < t₀ := lt_of_le_of_ne hq₀_mem.2.1 heq
          have ht_lt : t₀ < 1 := lt_of_le_of_ne hq₀_mem.2.2 ht_one
          have hdiff_pos : 0 < t₀ - s₀ := by linarith
          -- Partial derivative w.r.t. s vanishes at s₀
          let gs : ℝ → ℝ := fun r => H (r, t₀)
          have hgs_loc : IsLocalMax gs s₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds hs_gt hst_lt) ?_
            intro r hr
            exact hq₀_max ⟨hr.1.le, hr.2.le, ht₀_Icc.2⟩
          have hgs_deriv : HasDerivAt gs (-p * (t₀ - s₀) ^ (p - 1) - U1 p s₀) s₀ := by
            have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hdiff_pos.ne')).comp s₀
              ((hasDerivAt_const s₀ t₀).sub (hasDerivAt_id s₀))
            have h2 := hasDerivAt_U p (x := s₀) (by linarith)
            have h3 := hasDerivAt_const s₀ (U p t₀)
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hU1_s₀ : U1 p s₀ = -p * (t₀ - s₀) ^ (p - 1) := by
            have := hgs_loc.hasDerivAt_eq_zero hgs_deriv
            linarith
          -- Partial derivative w.r.t. t vanishes at t₀
          let gt : ℝ → ℝ := fun r => H (s₀, r)
          have hgt_loc : IsLocalMax gt t₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds hst_lt ht_lt) ?_
            intro r hr
            exact hq₀_max ⟨hs₀_Icc.1, hr.1.le, hr.2.le⟩
          have hgt_deriv : HasDerivAt gt (p * (t₀ - s₀) ^ (p - 1) - U1 p t₀) t₀ := by
            have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hdiff_pos.ne')).comp t₀
              ((hasDerivAt_id t₀).sub (hasDerivAt_const t₀ s₀))
            have h2 := hasDerivAt_const t₀ (U p s₀)
            have h3 := hasDerivAt_U p (x := t₀) (by linarith)
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hU1_t₀ : U1 p t₀ = p * (t₀ - s₀) ^ (p - 1) := by
            have := hgt_loc.hasDerivAt_eq_zero hgt_deriv
            linarith
          -- Combine Q s₀ ≥ 0 and Q t₀ ≥ 0: m cancels identically!
          have hUm : 0 ≤ U p m := U_nonneg ⟨hm.1.le, by linarith [hm.2]⟩
            (hc2 m ⟨hm.1.le, by linarith [hm.2]⟩)
          have hQs : 0 ≤ Q p m s₀ := Q_nonneg hp2 hp_lt hm hm0 hUm hs₀_Icc
          have hQt : 0 ≤ Q p m t₀ := Q_nonneg hp2 hp_lt hm hm0 hUm ht₀_Icc
          have hpow : (t₀ - s₀) * (t₀ - s₀) ^ (p - 1) = (t₀ - s₀) ^ p :=
            rpow_mul_self_sub_one hdiff_pos
          have hcomb : Q p m s₀ + Q p m t₀ = p * (-H (s₀, t₀)) := by
            unfold Q
            dsimp [H]
            rw [hU1_s₀, hU1_t₀]
            calc p * U p s₀ - (s₀ - m) * (-p * (t₀ - s₀) ^ (p - 1)) +
                    (p * U p t₀ - (t₀ - m) * (p * (t₀ - s₀) ^ (p - 1)))
                = p * (U p s₀ + U p t₀) - p * ((t₀ - s₀) * (t₀ - s₀) ^ (p - 1)) := by ring
              _ = p * (-((t₀ - s₀) ^ p - U p s₀ - U p t₀)) := by rw [hpow]; ring
          nlinarith
  have hle : H (s, t) ≤ H (s₀, t₀) := hq₀_max ⟨hs.1, hst, ht.2⟩
  dsimp [H] at hle
  linarith

private lemma solve_H1 : OMA.R_mo_385193_R1.H1 := by
  intro p hp0 hcurve
  have hp2 : 2 < p := by linarith
  have hc2 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 2 * ((1 - x) / (2 - x)) * x ^ p ≤ (1 / 2 : ℝ) ^ p :=
    fun x hx => (le_max_right _ _).trans ((le_max_left _ _).trans (hcurve x hx))
  have hc3 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (1 - x) * x ^ p + x * (1 - x) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    fun x hx => (le_max_right _ _).trans (hcurve x hx)
  have hp_lt : p < 23 / 10 := p_lt_23_10 (hc2 (3 / 4) (by norm_num))
  obtain ⟨m, hm, hm0⟩ := exists_crit_pt hp2 hp_lt
  refine ⟨phi p, ?_, fun t ht => (budget_eq p ht).le⟩
  intro s hs t ht
  by_cases hs' : 1 / 2 ≤ s <;> by_cases ht' : 1 / 2 ≤ t
  · -- RR
    unfold phi
    rw [if_pos hs', if_pos ht']
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact major_RR_le hp2 hp_lt hm hm0 hc2 hc3 ⟨hs', hs.2⟩ ⟨ht', ht.2⟩ hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), add_comm]
      exact major_RR_le hp2 hp_lt hm hm0 hc2 hc3 ⟨ht', ht.2⟩ ⟨hs', hs.2⟩ hts
  · -- RL
    exact major_RL hp2 hp_lt ⟨hs', hs.2⟩ ht.1 (lt_of_not_ge ht')
  · -- LR
    rw [abs_sub_comm, add_comm]
    exact major_RL hp2 hp_lt ⟨ht', ht.2⟩ hs.1 (lt_of_not_ge hs')
  · -- LL
    have hs_lt : s < 1 / 2 := lt_of_not_ge hs'
    have ht_lt : t < 1 / 2 := lt_of_not_ge ht'
    have hdist : |s - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [ht.1]⟩
    have h1 := Real.rpow_le_rpow (abs_nonneg _) hdist (by linarith : 0 ≤ p)
    have h2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (show 1 / 2 ≤ 1 - s by linarith) (by linarith : 0 ≤ p)
    have h3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (show 1 / 2 ≤ 1 - t by linarith) (by linarith : 0 ≤ p)
    unfold phi
    rw [if_neg hs', if_neg ht']
    linarith

end

end MO385193H1

theorem h1_proof : OMA.R_mo_385193_R1.H1 := MO385193H1.solve_H1
end Wrap1

namespace Wrap2

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

/-!
Proof of `OMA.R_mo_385193_R1.H2`:
For `p > 2 + 1/64` when `threeCurveMaximum p x > (1/2)^p` for some `x ∈ [1/2, 1]`, we pick
the exact maximizer `y = (3p + 1 - √(p^2 + 6p + 1)) / (2p) ∈ (7/10, 1)` of `c2(x)` with value
`M = c2(y) > (1/2)^p`, construct the `C¹`-smooth 4-branch closed-form potential `φ` satisfying
exact budget equality `2 (t φ(t) + (1 - t) φ(1 - t)) = M` on `[0, 1]`, prove `Q_φ ≥ 0` on
`(1 - y, 1)` via unimodality, establish the three boundary inequalities `cond_y`, `E3`, `E4`,
and close `|s - t|^p ≤ φ(s) + φ(t)` on `[0, 1]^2` via compactness + Fermat's theorem.
-/

namespace MO385193H2

noncomputable section

/-! ### 1. Elementary calculus & rpow helpers -/

private lemma monoOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hfc
  · intro x hx
    rw [interior_Icc] at hx
    exact (hfd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x hx).deriv]
    exact hnn x hx

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfc
  intro x hx
  rw [interior_Icc] at hx
  rw [(hfd x hx).deriv]
  exact hpos x hx

private lemma antiOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  have hm : MonotoneOn (fun x => -f x) (Set.Icc a b) :=
    monoOn_of_hasDerivAt_nonneg hfc.neg (fun x hx => (hfd x hx).neg)
      (fun x hx => by linarith [hnp x hx])
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

private lemma strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioo a b, f' x < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  have hm : StrictMonoOn (fun x => -f x) (Set.Icc a b) :=
    strictMonoOn_of_hasDerivAt_pos hfc.neg (fun x hx => (hfd x hx).neg)
      (fun x hx => by linarith [hneg x hx])
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

private lemma hasDerivAt_const_div_pow (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  have h := (hasDerivAt_const x c).div (hasDerivAt_pow k x) (pow_ne_zero k hx)
  refine h.congr_deriv ?_
  have hpow : x ^ k ≠ 0 := pow_ne_zero k hx
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    field_simp [hx, hpow]
    ring

private lemma hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y) (-c / x ^ 2) x := by
  have h := hasDerivAt_const_div_pow c 1 hx
  simpa [pow_one] using h

private lemma rpow_mul_self_sub_one {x a : ℝ} (hx : 0 < x) :
    x * x ^ (a - 1) = x ^ a := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  ring_nf

private lemma rpow_half_sub_one (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 1) = 2 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  ring

private lemma rpow_half_sub_two (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 2) = 4 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  ring

private lemma glue_hasDerivAt {f fl fr : ℝ → ℝ} {a d : ℝ}
    (hl : HasDerivAt fl d a) (hr : HasDerivAt fr d a)
    (heql : f =ᶠ[nhdsWithin a (Set.Iic a)] fl)
    (heqr : f =ᶠ[nhdsWithin a (Set.Ici a)] fr)
    (hfa_l : f a = fl a) (hfa_r : f a = fr a) :
    HasDerivAt f d a := by
  have h1 : HasDerivWithinAt f d (Set.Iic a) a :=
    hl.hasDerivWithinAt.congr_of_eventuallyEq heql hfa_l
  have h2 : HasDerivWithinAt f d (Set.Ici a) a :=
    hr.hasDerivWithinAt.congr_of_eventuallyEq heqr hfa_r
  have hu : HasDerivWithinAt f d (Set.Iic a ∪ Set.Ici a) a := h1.union h2
  rw [Set.Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

/-! ### 2. Witness `y`, quadratic `P`, maximum `M = c2 y`, and `h < M` -/

private def c1 (p x : ℝ) : ℝ := 2 * (1 - x) * (2 * x - 1) ^ p
private def c2 (p x : ℝ) : ℝ := 2 * ((1 - x) / (2 - x)) * x ^ p
private def c3 (p x : ℝ) : ℝ := (1 - x) * x ^ p + x * (1 - x) ^ p
private def hVal (p : ℝ) : ℝ := (1 / 2 : ℝ) ^ p

private def yStar (p : ℝ) : ℝ :=
  (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p)

private def yOther (p : ℝ) : ℝ :=
  (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p)

private def MVal (p : ℝ) : ℝ := c2 p (yStar p)

private def PQuad (p t : ℝ) : ℝ := p * (1 - t) * (2 - t) - t

private lemma yOther_gt_two {p : ℝ} (hp2 : 2 < p) : 2 < yOther p := by
  unfold yOther
  have hΔ : 0 ≤ p ^ 2 + 6 * p + 1 := by nlinarith
  have hsq : (p - 1) ^ 2 < p ^ 2 + 6 * p + 1 := by nlinarith
  have hsqrt : p - 1 < Real.sqrt (p ^ 2 + 6 * p + 1) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ p - 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hp0 : 0 < 2 * p := by linarith
  rw [lt_div_iff₀ hp0]
  linarith

private lemma PQuad_factor {p : ℝ} (hp2 : 2 < p) (t : ℝ) :
    PQuad p t = p * (t - yStar p) * (t - yOther p) := by
  have hΔ : 0 ≤ p ^ 2 + 6 * p + 1 := by nlinarith
  have hsq : Real.sqrt (p ^ 2 + 6 * p + 1) ^ 2 = p ^ 2 + 6 * p + 1 := Real.sq_sqrt hΔ
  have hsum : yStar p + yOther p = (3 * p + 1) / p := by
    unfold yStar yOther
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0]; ring
  have hprod : yStar p * yOther p = 2 := by
    unfold yStar yOther
    have hp0 : p ≠ 0 := by linarith
    have hnum : (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) *
        (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) = 8 * p ^ 2 := by
      have : (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) *
          (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) =
          (3 * p + 1) ^ 2 - Real.sqrt (p ^ 2 + 6 * p + 1) ^ 2 := by ring
      rw [this, hsq]; ring
    calc (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p) *
            ((3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p))
        = ((3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) *
            (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1))) / (4 * p ^ 2) := by ring
      _ = (8 * p ^ 2) / (4 * p ^ 2) := by rw [hnum]
      _ = 2 := by field_simp [hp0]; ring
  unfold PQuad
  have hp0 : p ≠ 0 := by linarith
  calc p * (1 - t) * (2 - t) - t
      = p * (t ^ 2 - ((3 * p + 1) / p) * t + 2) := by field_simp [hp0]; ring
    _ = p * (t ^ 2 - (yStar p + yOther p) * t + yStar p * yOther p) := by rw [hsum, hprod]
    _ = p * (t - yStar p) * (t - yOther p) := by ring

private lemma yStar_eq {p : ℝ} (hp2 : 2 < p) :
    p * (1 - yStar p) * (2 - yStar p) = yStar p := by
  have h := PQuad_factor hp2 (yStar p)
  unfold PQuad at h
  linarith

private lemma lt_yStar_iff {p t : ℝ} (hp2 : 2 < p) (ht : t ≤ 2) :
    t < yStar p ↔ 0 < PQuad p t := by
  rw [PQuad_factor hp2 t]
  have h2 : p * (t - yOther p) < 0 := by nlinarith [yOther_gt_two hp2]
  have hfac : p * (t - yStar p) * (t - yOther p) = (p * (t - yOther p)) * (t - yStar p) := by ring
  rw [hfac]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private lemma yStar_lt_iff {p t : ℝ} (hp2 : 2 < p) (ht : t ≤ 2) :
    yStar p < t ↔ PQuad p t < 0 := by
  rw [PQuad_factor hp2 t]
  have h2 : p * (t - yOther p) < 0 := by nlinarith [yOther_gt_two hp2]
  have hfac : p * (t - yStar p) * (t - yOther p) = (p * (t - yOther p)) * (t - yStar p) := by ring
  rw [hfac]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private lemma yStar_gt_7_10 {p : ℝ} (hp2 : 2 < p) : 7 / 10 < yStar p := by
  rw [lt_yStar_iff hp2 (by norm_num)]
  unfold PQuad; linarith

private lemma yStar_lt_one {p : ℝ} (hp2 : 2 < p) : yStar p < 1 := by
  rw [yStar_lt_iff hp2 (by norm_num)]
  unfold PQuad; norm_num

private lemma MVal_pos {p : ℝ} (hp2 : 2 < p) : 0 < MVal p := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  unfold MVal c2
  have h1 : 0 < 1 - yStar p := by linarith
  have h2 : 0 < 2 - yStar p := by linarith
  have h3 : 0 < yStar p ^ p := Real.rpow_pos_of_pos (by linarith) p
  positivity

private lemma MVal_half_div_one_sub {p : ℝ} (hp2 : 2 < p) :
    MVal p / 2 / (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
  have hy1 := yStar_lt_one hp2
  have h1y : 1 - yStar p ≠ 0 := by linarith
  have h2y : 2 - yStar p ≠ 0 := by linarith
  unfold MVal c2
  field_simp [h1y, h2y]
  ring

private lemma c2_le_MVal {p x : ℝ} (hp2 : 2 < p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    c2 p x ≤ MVal p := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hderiv : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      HasDerivAt (c2 p) (2 * t ^ (p - 1) * PQuad p t / (2 - t) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun r : ℝ => (1 - r) / (2 - r)) (-1 / (2 - t) ^ 2) t := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      have hb : HasDerivAt (fun r : ℝ => 2 - r) (-1) t :=
        ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      refine (ha.div hb h2t).congr_deriv ?_
      field_simp [h2t]; ring
    have hd2 := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0.ne')
    have hmul := (hd1.const_mul 2).mul hd2
    have hfn : (fun r : ℝ => 2 * ((1 - r) / (2 - r)) * r ^ p) = c2 p := rfl
    refine hmul.congr_deriv ?_
    have hrp : t * t ^ (p - 1) = t ^ p := rpow_mul_self_sub_one ht0
    unfold PQuad
    calc 2 * (-1 / (2 - t) ^ 2) * t ^ p + 2 * ((1 - t) / (2 - t)) * (p * t ^ (p - 1))
        = 2 * (-1 / (2 - t) ^ 2) * (t * t ^ (p - 1)) +
            2 * ((1 - t) / (2 - t)) * (p * t ^ (p - 1)) := by rw [hrp]
      _ = 2 * t ^ (p - 1) * (p * (1 - t) * (2 - t) - t) / (2 - t) ^ 2 := by
            field_simp [h2t]; ring
  by_cases hxy : x ≤ yStar p
  · have hmono : MonotoneOn (c2 p) (Set.Icc (1 / 2) (yStar p)) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun t ht => (hderiv t ⟨ht.1, ht.2.trans hy1.le⟩).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨ht.1.le, ht.2.le.trans hy1.le⟩)
        (fun t ht => ?_)
      have hP : 0 < PQuad p t := (lt_yStar_iff hp2 (by linarith [ht.2, hy1])).mp ht.2
      have ht0 : 0 < t := by linarith [ht.1]
      have hrp : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht0 _
      have h2t : 0 < (2 - t) ^ 2 := by nlinarith [ht.2, hy1]
      positivity
    exact hmono ⟨hx.1, hxy⟩ ⟨by linarith, le_rfl⟩ hxy
  · push Not at hxy
    have hanti : AntitoneOn (c2 p) (Set.Icc (yStar p) 1) := by
      refine antiOn_of_hasDerivAt_nonpos
        (fun t ht => (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨by linarith [ht.1], ht.2.le⟩)
        (fun t ht => ?_)
      have hP : PQuad p t < 0 := (yStar_lt_iff hp2 (by linarith [ht.2])).mp ht.1
      have ht0 : 0 < t := by linarith [ht.1]
      have hrp : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht0 _
      have h2t : 0 < (2 - t) ^ 2 := by nlinarith [ht.2]
      have hnum : 2 * t ^ (p - 1) * PQuad p t ≤ 0 := by nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum h2t.le
    exact hanti ⟨le_rfl, hy1.le⟩ ⟨hxy.le, hx.2⟩ hxy.le

private lemma c1_core_le {p x : ℝ} (hp2 : 2 ≤ p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (2 - x) * (2 * x - 1) ^ p ≤ x ^ p := by
  have hx0 : 0 < x := by linarith [hx.1]
  by_cases hxh : x = 1 / 2
  · rw [hxh, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.zero_rpow (by linarith)]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    linarith
  · have h2x1 : 0 < 2 * x - 1 := by
      have : 1 / 2 < x := lt_of_le_of_ne hx.1 (Ne.symm hxh)
      linarith
    have hrat_pos : 0 < (2 * x - 1) / x := div_pos h2x1 hx0
    have hrat_le1 : (2 * x - 1) / x ≤ 1 := by
      rw [div_le_one hx0]; linarith [hx.2]
    have hpow : ((2 * x - 1) / x) ^ p ≤ ((2 * x - 1) / x) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hp2
    have hpow2 : ((2 * x - 1) / x) ^ (2 : ℝ) = (2 * x - 1) ^ 2 / x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    have hquad : (2 - x) * (2 * x - 1) ^ 2 ≤ x ^ 2 := by
      have hid : (2 - x) * (2 * x - 1) ^ 2 - x ^ 2 =
          (1 - x) * ((2 * x - 1) * (2 * x - 3) + (x - 1)) := by ring
      have hfac : (2 * x - 1) * (2 * x - 3) + (x - 1) ≤ 0 := by nlinarith [hx.1, hx.2]
      nlinarith [hx.2]
    have hrat_sq : (2 - x) * ((2 * x - 1) / x) ^ (2 : ℝ) ≤ 1 := by
      rw [hpow2]
      have hx2 : 0 < x ^ 2 := by positivity
      rw [mul_div_assoc', div_le_one hx2]
      exact hquad
    have h2x_pos : 0 < 2 - x := by linarith [hx.2]
    have h1 : (2 - x) * ((2 * x - 1) / x) ^ p ≤ 1 := by nlinarith
    have hdiv : ((2 * x - 1) / x) ^ p = (2 * x - 1) ^ p / x ^ p :=
      Real.div_rpow h2x1.le hx0.le p
    have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
    rw [hdiv, mul_div_assoc', div_le_one hxp_pos] at h1
    exact h1

private lemma c1_le_c2 {p x : ℝ} (hp2 : 2 ≤ p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    c1 p x ≤ c2 p x := by
  have hcore := c1_core_le hp2 hx
  have h2x : 0 < 2 - x := by linarith [hx.2]
  have hcoeff : 0 ≤ 2 * (1 - x) / (2 - x) := by
    have : 0 ≤ 1 - x := by linarith [hx.2]
    positivity
  unfold c1 c2
  have hmul := mul_le_mul_of_nonneg_left hcore hcoeff
  have hlhs : 2 * (1 - x) / (2 - x) * ((2 - x) * (2 * x - 1) ^ p) =
      2 * (1 - x) * (2 * x - 1) ^ p := by field_simp [h2x.ne']
  have hrhs : 2 * (1 - x) / (2 - x) * x ^ p = 2 * ((1 - x) / (2 - x)) * x ^ p := by ring
  linarith

private lemma c3_le_h {p x : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    c3 p x ≤ hVal p := by
  have hh_nn : 0 ≤ hVal p := Real.rpow_nonneg (by norm_num) p
  by_cases hx0 : x = 0
  · unfold c3; rw [hx0, Real.zero_rpow (by linarith)]; linarith
  · by_cases hx1 : x = 1
    · unfold c3; rw [hx1, sub_self, Real.zero_rpow (by linarith)]; linarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have h1x_pos : 0 < 1 - x := by have : x < 1 := lt_of_le_of_ne hx.2 hx1; linarith
      have hconv : ∀ a : ℝ, 0 < a → a ^ p ≤ (3 - p) * a ^ 2 + (p - 2) * a ^ 3 := by
        intro a ha
        have hcv := convexOn_exp.2 (Set.mem_univ (2 * Real.log a)) (Set.mem_univ (3 * Real.log a))
          (show 0 ≤ 3 - p by linarith) (show 0 ≤ p - 2 by linarith) (by ring)
        simp only [smul_eq_mul] at hcv
        have heq : (3 - p) * (2 * Real.log a) + (p - 2) * (3 * Real.log a) = p * Real.log a := by ring
        rw [heq] at hcv
        have hp_eq : a ^ p = Real.exp (p * Real.log a) := by
          rw [Real.rpow_def_of_pos ha]; ring_nf
        have h2_eq : a ^ 2 = Real.exp (2 * Real.log a) := by
          rw [show a ^ 2 = a ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            Real.rpow_def_of_pos ha]; push_cast; ring_nf
        have h3_eq : a ^ 3 = Real.exp (3 * Real.log a) := by
          rw [show a ^ 3 = a ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            Real.rpow_def_of_pos ha]; push_cast; ring_nf
        rw [hp_eq, h2_eq, h3_eq]
        exact hcv
      have ha := hconv (2 * x) (by linarith)
      have hb := hconv (2 * (1 - x)) (by linarith)
      have h2_le : (1 - x) * (2 * x) ^ 2 + x * (2 * (1 - x)) ^ 2 ≤ 1 := by
        have : (1 - x) * (2 * x) ^ 2 + x * (2 * (1 - x)) ^ 2 = 1 - (2 * x - 1) ^ 2 := by ring
        nlinarith
      have h3_le : (1 - x) * (2 * x) ^ 3 + x * (2 * (1 - x)) ^ 3 ≤ 1 := by
        have : (1 - x) * (2 * x) ^ 3 + x * (2 * (1 - x)) ^ 3 = 1 - (4 * x * (1 - x) - 1) ^ 2 := by ring
        nlinarith
      have hcomb : (1 - x) * (2 * x) ^ p + x * (2 * (1 - x)) ^ p ≤ 1 := by
        have hlin1 : (1 - x) * (2 * x) ^ p ≤ (1 - x) * ((3 - p) * (2 * x) ^ 2 + (p - 2) * (2 * x) ^ 3) :=
          mul_le_mul_of_nonneg_left ha h1x_pos.le
        have hlin2 : x * (2 * (1 - x)) ^ p ≤ x * ((3 - p) * (2 * (1 - x)) ^ 2 + (p - 2) * (2 * (1 - x)) ^ 3) :=
          mul_le_mul_of_nonneg_left hb hx_pos.le
        nlinarith
      have hmul : (1 / 2 : ℝ) ^ p * ((1 - x) * (2 * x) ^ p + x * (2 * (1 - x)) ^ p) = c3 p x := by
        unfold c3
        have s1 : (1 / 2 : ℝ) ^ p * (2 * x) ^ p = x ^ p := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ 2 * x)]
          congr 1; ring
        have s2 : (1 / 2 : ℝ) ^ p * (2 * (1 - x)) ^ p = (1 - x) ^ p := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ 2 * (1 - x))]
          congr 1; ring
        calc (1 / 2 : ℝ) ^ p * ((1 - x) * (2 * x) ^ p + x * (2 * (1 - x)) ^ p)
            = (1 - x) * ((1 / 2 : ℝ) ^ p * (2 * x) ^ p) +
                x * ((1 / 2 : ℝ) ^ p * (2 * (1 - x)) ^ p) := by ring
          _ = (1 - x) * x ^ p + x * (1 - x) ^ p := by rw [s1, s2]
      unfold hVal at hh_nn ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcomb hh_nn]

private lemma MVal_ge_c2_three_fourths {p : ℝ} (hp2 : 2 < p) :
    (2 / 5 : ℝ) * (3 / 2 : ℝ) ^ p * hVal p ≤ MVal p := by
  have h := c2_le_MVal hp2 (x := 3 / 4) (by norm_num)
  have h34 : (3 / 4 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * hVal p := by
    unfold hVal
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  unfold c2 at h
  rw [h34] at h
  have hc : 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) = 2 / 5 := by norm_num
  rw [hc] at h
  linarith

private lemma hVal_lt_MVal {p : ℝ} (hp2 : 2 < p)
    (hex : ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      hVal p < max (max (c1 p x) (c2 p x)) (c3 p x)) :
    hVal p < MVal p := by
  by_cases hp3 : p ≤ 3
  · obtain ⟨x, hx, hlt⟩ := hex
    have h1 := c1_le_c2 hp2.le hx
    have h2 := c2_le_MVal hp2 hx
    have h3 := c3_le_h hp2.le hp3 ⟨by linarith [hx.1], hx.2⟩
    rcases lt_max_iff.mp hlt with h12 | h3'
    · rcases lt_max_iff.mp h12 with h1' | h2'
      · linarith
      · linarith
    · linarith
  · push Not at hp3
    have hh_pos : 0 < hVal p := Real.rpow_pos_of_pos (by norm_num) p
    have h32 : (3 / 2 : ℝ) ^ (3 : ℝ) ≤ (3 / 2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hp3.le
    have h32' : (3 / 2 : ℝ) ^ (3 : ℝ) = 27 / 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hM := MVal_ge_c2_three_fourths hp2
    rw [h32'] at h32
    nlinarith

private lemma rpow_one_sub_y_lt_M_half {p : ℝ} (hp2 : 2 < p) :
    (1 - yStar p) ^ p < MVal p / 2 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have h1y : 0 < 1 - yStar p := by linarith
  have h2y : 0 < 2 - yStar p := by linarith
  have hrat : 2 < yStar p / (1 - yStar p) := by
    rw [lt_div_iff₀ h1y]; linarith
  have hpow : 2 < (yStar p / (1 - yStar p)) ^ (p - 1) := by
    have h2 : (yStar p / (1 - yStar p)) ^ (1 : ℝ) ≤ (yStar p / (1 - yStar p)) ^ (p - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h2
    linarith
  have hmul : 2 - yStar p < yStar p * (yStar p / (1 - yStar p)) ^ (p - 1) := by nlinarith
  have hdiv : (yStar p / (1 - yStar p)) ^ (p - 1) = yStar p ^ (p - 1) / (1 - yStar p) ^ (p - 1) :=
    Real.div_rpow (by linarith) h1y.le (p - 1)
  rw [hdiv] at hmul
  have hnum : yStar p * (yStar p ^ (p - 1) / (1 - yStar p) ^ (p - 1)) =
      yStar p ^ p / (1 - yStar p) ^ (p - 1) := by
    rw [← mul_div_assoc, rpow_mul_self_sub_one (by linarith)]
  rw [hnum] at hmul
  have hden : 0 < (1 - yStar p) ^ (p - 1) := Real.rpow_pos_of_pos h1y _
  rw [lt_div_iff₀ hden] at hmul
  have hstep : (2 - yStar p) * (1 - yStar p) ^ p < (1 - yStar p) * yStar p ^ p := by
    have hrp := rpow_mul_self_sub_one (a := p) h1y
    have := mul_lt_mul_of_pos_left hmul h1y
    calc (2 - yStar p) * (1 - yStar p) ^ p
        = (2 - yStar p) * ((1 - yStar p) * (1 - yStar p) ^ (p - 1)) := by rw [hrp]
      _ = (1 - yStar p) * ((2 - yStar p) * (1 - yStar p) ^ (p - 1)) := by ring
      _ < (1 - yStar p) * yStar p ^ p := this
  unfold MVal c2
  have : 2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2 =
      ((1 - yStar p) * yStar p ^ p) / (2 - yStar p) := by ring
  rw [this, lt_div_iff₀ h2y]
  linarith

/-! ### 3. The `C¹`-smooth 4-branch potential `φ`, budget equality, nonnegativity, and gluing -/

private def U (p x : ℝ) : ℝ :=
  MVal p / x - MVal p / 2 - x ^ (p - 1) + x ^ p

private def U1 (p x : ℝ) : ℝ :=
  -MVal p / x ^ 2 - (p - 1) * x ^ (p - 2) + p * x ^ (p - 1)

private def U2 (p x : ℝ) : ℝ :=
  2 * MVal p / x ^ 3 - (p - 1) * (p - 2) * x ^ (p - 3) + p * (p - 1) * x ^ (p - 2)

private def alpha (p : ℝ) : ℝ := (MVal p / 2) / U p (1 / 2)

private def phiL (p t : ℝ) : ℝ :=
  (1 - alpha p) * (MVal p / 2) / t + alpha p * ((1 - t) ^ p - MVal p / 2)

private def phiL1 (p t : ℝ) : ℝ :=
  -(1 - alpha p) * (MVal p / 2) / t ^ 2 - alpha p * p * (1 - t) ^ (p - 1)

private def phi (p t : ℝ) : ℝ :=
  if t ≤ 1 - yStar p then (1 - t) ^ p - MVal p / 2
  else if t ≤ 1 / 2 then phiL p t
  else if t ≤ yStar p then alpha p * U p t
  else U p t

private def phi1 (p t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then phiL1 p t
  else if t ≤ yStar p then alpha p * U1 p t
  else U1 p t

private lemma U_half (p : ℝ) : U p (1 / 2) = 3 / 2 * MVal p - hVal p := by
  unfold U hVal
  rw [rpow_half_sub_one p]
  ring

private lemma U1_half (p : ℝ) : U1 p (1 / 2) = -4 * MVal p - 2 * (p - 2) * hVal p := by
  unfold U1 hVal
  rw [rpow_half_sub_two p, rpow_half_sub_one p]
  ring

private lemma U_one (p : ℝ) : U p 1 = MVal p / 2 := by
  unfold U
  rw [Real.one_rpow, Real.one_rpow]
  ring

private lemma U_yStar {p : ℝ} (hp2 : 2 < p) : U p (yStar p) = 0 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y : 2 - yStar p ≠ 0 := by linarith
  have hmul : yStar p * yStar p ^ (p - 1) = yStar p ^ p := rpow_mul_self_sub_one hy_pos
  have hcalc : yStar p * U p (yStar p) = 0 := by
    unfold U MVal c2
    calc yStar p * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / yStar p -
            2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2 -
            yStar p ^ (p - 1) + yStar p ^ p)
        = (1 - yStar p) * yStar p ^ p - yStar p * yStar p ^ (p - 1) + yStar p * yStar p ^ p := by
            field_simp [hy_pos.ne', h2y]
      _ = 0 := by rw [hmul]; ring
  exact (mul_eq_zero.mp hcalc).resolve_left hy_pos.ne'

private lemma U1_yStar {p : ℝ} (hp2 : 2 < p) : U1 p (yStar p) = 0 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y : 2 - yStar p ≠ 0 := by linarith
  have hyq := yStar_eq hp2
  have hr1 : yStar p * yStar p ^ (p - 1) = yStar p ^ p := rpow_mul_self_sub_one hy_pos
  have hr2 : yStar p ^ 2 * yStar p ^ (p - 2) = yStar p ^ p := by
    have h1 : yStar p * yStar p ^ (p - 2) = yStar p ^ (p - 1) := by
      have := rpow_mul_self_sub_one (a := p - 1) hy_pos
      simpa [show p - 1 - 1 = p - 2 by ring] using this
    calc yStar p ^ 2 * yStar p ^ (p - 2) = yStar p * (yStar p * yStar p ^ (p - 2)) := by ring
      _ = yStar p * yStar p ^ (p - 1) := by rw [h1]
      _ = yStar p ^ p := hr1
  have hcalc : (2 - yStar p) * (yStar p ^ 2 * U1 p (yStar p)) = 0 := by
    unfold U1 MVal c2
    have hy2 : yStar p ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
    have hstep1 : yStar p ^ 2 * (-(2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) / yStar p ^ 2 -
          (p - 1) * yStar p ^ (p - 2) + p * yStar p ^ (p - 1)) =
        -(2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) -
          (p - 1) * (yStar p ^ 2 * yStar p ^ (p - 2)) +
          p * yStar p * (yStar p * yStar p ^ (p - 1)) := by
      field_simp [hy2]
    rw [hstep1, hr2, hr1]
    have hstep2 : (2 - yStar p) * (-(2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) -
          (p - 1) * yStar p ^ p + p * yStar p * yStar p ^ p) =
        yStar p ^ p * (yStar p - p * (1 - yStar p) * (2 - yStar p)) := by
      field_simp [h2y]; ring
    rw [hstep2, hyq]; ring
  have hprod : (2 - yStar p) * yStar p ^ 2 ≠ 0 := mul_ne_zero h2y (pow_ne_zero 2 hy_pos.ne')
  have : ((2 - yStar p) * yStar p ^ 2) * U1 p (yStar p) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hprod

private lemma U_nonneg {p x : ℝ} (hp2 : 2 < p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 ≤ U p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have h2x_pos : 0 < 2 - x := by linarith [hx.2]
  have hc2 := c2_le_MVal hp2 hx
  have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx_pos
  have h1 : 2 * (1 - x) * x ^ p ≤ (2 - x) * MVal p := by
    unfold c2 at hc2
    have := mul_le_mul_of_nonneg_right hc2 h2x_pos.le
    have hlhs : 2 * ((1 - x) / (2 - x)) * x ^ p * (2 - x) = 2 * (1 - x) * x ^ p := by
      field_simp [h2x_pos.ne']
    linarith
  have h2 : 2 * x * U p x = (2 - x) * MVal p - 2 * (1 - x) * x ^ p := by
    unfold U
    have hne : x ≠ 0 := hx_pos.ne'
    calc 2 * x * (MVal p / x - MVal p / 2 - x ^ (p - 1) + x ^ p)
        = (2 - x) * MVal p - 2 * (x * x ^ (p - 1)) + 2 * x * x ^ p := by field_simp [hne]
      _ = (2 - x) * MVal p - 2 * (1 - x) * x ^ p := by rw [hmul]; ring
  nlinarith

private lemma U_half_bounds {p : ℝ} (_hp2 : 2 < p) (hhM : hVal p < MVal p) :
    MVal p / 2 < U p (1 / 2) ∧ U p (1 / 2) < 3 / 2 * MVal p := by
  have hh_pos : 0 < hVal p := Real.rpow_pos_of_pos (by norm_num) p
  rw [U_half]
  constructor <;> linarith

private lemma alpha_bounds {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    1 / 3 < alpha p ∧ alpha p < 1 := by
  have hM := MVal_pos hp2
  obtain ⟨h1, h2⟩ := U_half_bounds hp2 hhM
  have hUpos : 0 < U p (1 / 2) := by linarith
  unfold alpha
  constructor
  · rw [lt_div_iff₀ hUpos]; linarith
  · rw [div_lt_one hUpos]; exact h1

private lemma one_sub_alpha_mul_U_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    (1 - alpha p) * U p (1 / 2) = MVal p - hVal p := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  have ha : alpha p * U p (1 / 2) = MVal p / 2 := div_mul_cancel₀ _ hUpos.ne'
  have hU := U_half p
  linarith

private lemma phiL_one_sub_y {p : ℝ} (hp2 : 2 < p) :
    phiL p (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
  unfold phiL
  rw [show 1 - (1 - yStar p) = yStar p by ring]
  have h := MVal_half_div_one_sub hp2
  rw [mul_div_assoc, h]
  ring

private lemma phiL_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    phiL p (1 / 2) = MVal p / 2 := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  have ha : alpha p * U p (1 / 2) = MVal p / 2 := div_mul_cancel₀ _ hUpos.ne'
  have hU := U_half p
  unfold phiL
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  change (1 - alpha p) * (MVal p / 2) / (1 / 2) + alpha p * (hVal p - MVal p / 2) = MVal p / 2
  rw [hU] at ha
  linarith

private lemma alpha_mul_U_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    alpha p * U p (1 / 2) = MVal p / 2 := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  exact div_mul_cancel₀ _ hUpos.ne'

private lemma phiL1_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    phiL1 p (1 / 2) = alpha p * U1 p (1 / 2) := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  have ha1 := alpha_mul_U_half hp2 hhM
  have ha2 := one_sub_alpha_mul_U_half hp2 hhM
  have h1 : U p (1 / 2) * phiL1 p (1 / 2) = U p (1 / 2) * (alpha p * U1 p (1 / 2)) := by
    unfold phiL1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, rpow_half_sub_one p, U1_half p]
    change U p (1 / 2) * (-(1 - alpha p) * (MVal p / 2) / (1 / 2) ^ 2 -
        alpha p * p * (2 * hVal p)) =
      U p (1 / 2) * (alpha p * (-4 * MVal p - 2 * (p - 2) * hVal p))
    calc U p (1 / 2) * (-(1 - alpha p) * (MVal p / 2) / (1 / 2) ^ 2 -
            alpha p * p * (2 * hVal p))
        = -2 * ((1 - alpha p) * U p (1 / 2)) * MVal p -
            2 * p * hVal p * (alpha p * U p (1 / 2)) := by ring
      _ = -2 * (MVal p - hVal p) * MVal p - 2 * p * hVal p * (MVal p / 2) := by rw [ha2, ha1]
      _ = (MVal p / 2) * (-4 * MVal p - 2 * (p - 2) * hVal p) := by ring
      _ = (alpha p * U p (1 / 2)) * (-4 * MVal p - 2 * (p - 2) * hVal p) := by rw [ha1]
      _ = U p (1 / 2) * (alpha p * (-4 * MVal p - 2 * (p - 2) * hVal p)) := by ring
  exact mul_left_cancel₀ hUpos.ne' h1

private lemma hasDerivAt_U (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U p) (U1 p x) x := by
  have h1 := hasDerivAt_const_div (MVal p) hx.ne'
  have h2 := hasDerivAt_const x (MVal p / 2)
  have h3 := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')
  have h4 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
  refine (((h1.sub h2).sub h3).add h4).congr_deriv ?_
  unfold U1
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

private lemma hasDerivAt_U1 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U1 p) (U2 p x) x := by
  have h1 := hasDerivAt_const_div_pow (-MVal p) 2 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul (p - 1)
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
  refine ((h1.sub h2).add h3).congr_deriv ?_
  unfold U2
  rw [show p - 2 - 1 = p - 3 by ring, show p - 1 - 1 = p - 2 by ring]
  ring

private lemma hasDerivAt_phiL (p : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (phiL p) (phiL1 p t) t := by
  have h1 := hasDerivAt_const_div ((1 - alpha p) * (MVal p / 2)) ht0.ne'
  have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  have hrp := hsub.rpow_const (p := p) (Or.inl (sub_pos.mpr ht1).ne')
  have h2 := (hrp.sub (hasDerivAt_const t (MVal p / 2))).const_mul (alpha p)
  refine (h1.add h2).congr_deriv ?_
  dsimp [phiL1]
  ring

private lemma hasDerivAt_phi {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    {t : ℝ} (ht : t ∈ Set.Ioo (1 - yStar p) 1) :
    HasDerivAt (phi p) (phi1 p t) t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have ht0 : 0 < t := by linarith [ht.1]
  rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | heq | hgt
  · have h_eq : phi p =ᶠ[nhds t] phiL p := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 hlt) ?_
      intro r hr
      unfold phi
      rw [if_neg (by linarith [hr.1]), if_pos hr.2.le]
    have hd := (hasDerivAt_phiL p ht0 ht.2).congr_of_eventuallyEq h_eq
    unfold phi1; rw [if_pos hlt.le]; exact hd
  · subst heq
    have h1 : phi p =ᶠ[nhdsWithin (1 / 2 : ℝ) (Set.Iic (1 / 2))] phiL p := by
      have hmem : Set.Ioc (1 - yStar p) (1 / 2) ∈ nhdsWithin (1 / 2 : ℝ) (Set.Iic (1 / 2)) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin)
          (fun r hr => ⟨hr.1, hr.2⟩)
      refine Filter.eventually_of_mem hmem ?_
      intro r hr
      unfold phi; rw [if_neg (by linarith [hr.1]), if_pos hr.2]
    have h2 : phi p =ᶠ[nhdsWithin (1 / 2 : ℝ) (Set.Ici (1 / 2))] (fun r => alpha p * U p r) := by
      have hmem : Set.Ico (1 / 2 : ℝ) (yStar p) ∈ nhdsWithin (1 / 2 : ℝ) (Set.Ici (1 / 2)) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))) self_mem_nhdsWithin)
          (fun r hr => ⟨hr.2, hr.1⟩)
      refine Filter.eventually_of_mem hmem ?_
      intro r hr
      by_cases hr' : r = 1 / 2
      · rw [hr']; dsimp only; unfold phi
        rw [if_neg (by linarith), if_pos le_rfl, phiL_half hp2 hhM, alpha_mul_U_half hp2 hhM]
      · unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by have : 1 / 2 < r := lt_of_le_of_ne hr.1 (Ne.symm hr'); linarith),
          if_pos hr.2.le]
    have hfa_l : phi p (1 / 2) = phiL p (1 / 2) := by
      unfold phi; rw [if_neg (by linarith), if_pos le_rfl]
    have hfa_r : phi p (1 / 2) = alpha p * U p (1 / 2) := by
      rw [hfa_l, phiL_half hp2 hhM, alpha_mul_U_half hp2 hhM]
    have hdl := hasDerivAt_phiL p (t := 1 / 2) (by norm_num) (by norm_num)
    have hdr := (hasDerivAt_U p (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (alpha p)
    rw [← phiL1_half hp2 hhM] at hdr
    unfold phi1; rw [if_pos le_rfl]
    exact glue_hasDerivAt hdl hdr h1 h2 hfa_l hfa_r
  · rcases lt_trichotomy t (yStar p) with hty | hteq | hgt'
    · have h_eq : phi p =ᶠ[nhds t] (fun r => alpha p * U p r) := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hgt hty) ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_pos hr.2.le]
      have hd := ((hasDerivAt_U p ht0).const_mul (alpha p)).congr_of_eventuallyEq h_eq
      unfold phi1; rw [if_neg (by linarith), if_pos hty.le]; exact hd
    · subst hteq
      have h1 : phi p =ᶠ[nhdsWithin (yStar p) (Set.Iic (yStar p))] (fun r => alpha p * U p r) := by
        have hmem : Set.Ioc (1 / 2 : ℝ) (yStar p) ∈ nhdsWithin (yStar p) (Set.Iic (yStar p)) :=
          Filter.mem_of_superset
            (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin)
            (fun r hr => ⟨hr.1, hr.2⟩)
        refine Filter.eventually_of_mem hmem ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_pos hr.2]
      have h2 : phi p =ᶠ[nhdsWithin (yStar p) (Set.Ici (yStar p))] U p := by
        have hmem : Set.Ico (yStar p) 1 ∈ nhdsWithin (yStar p) (Set.Ici (yStar p)) :=
          Filter.mem_of_superset
            (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hy1)) self_mem_nhdsWithin)
            (fun r hr => ⟨hr.2, hr.1⟩)
        refine Filter.eventually_of_mem hmem ?_
        intro r hr
        by_cases hr' : r = yStar p
        · rw [hr']; unfold phi
          rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl, U_yStar hp2, mul_zero]
        · unfold phi
          rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]),
            if_neg (by have : yStar p < r := lt_of_le_of_ne hr.1 (Ne.symm hr'); linarith)]
      have hfa_l : phi p (yStar p) = alpha p * U p (yStar p) := by
        unfold phi; rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
      have hfa_r : phi p (yStar p) = U p (yStar p) := by
        rw [hfa_l, U_yStar hp2, mul_zero]
      have hdl := (hasDerivAt_U p ht0).const_mul (alpha p)
      have hdr := hasDerivAt_U p ht0
      rw [U1_yStar hp2, mul_zero] at hdl
      rw [U1_yStar hp2] at hdr
      unfold phi1; rw [if_neg (by linarith), if_pos le_rfl, U1_yStar hp2, mul_zero]
      exact glue_hasDerivAt hdl hdr h1 h2 hfa_l hfa_r
    · have h_eq : phi p =ᶠ[nhds t] U p := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hgt' ht.2) ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1])]
      have hd := (hasDerivAt_U p ht0).congr_of_eventuallyEq h_eq
      unfold phi1; rw [if_neg (by linarith), if_neg (by linarith)]; exact hd

private lemma continuousOn_phi {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    ContinuousOn (phi p) (Set.Icc (1 - yStar p) 1) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  intro t ht
  by_cases ht_l : t = 1 - yStar p
  · subst ht_l
    have h_eq : phi p =ᶠ[nhdsWithin (1 - yStar p) (Set.Icc (1 - yStar p) 1)] phiL p := by
      have hmem : Set.Ico (1 - yStar p) (1 / 2) ∈
          nhdsWithin (1 - yStar p) (Set.Icc (1 - yStar p) 1) := by
        have h1 : Set.Iio (1 / 2 : ℝ) ∈ nhds (1 - yStar p) := Iio_mem_nhds (by linarith)
        refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds h1) self_mem_nhdsWithin) ?_
        intro r hr; exact ⟨hr.2.1, hr.1⟩
      refine Filter.eventually_of_mem hmem ?_
      intro r hr
      by_cases hr' : r = 1 - yStar p
      · rw [hr']; unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring, phiL_one_sub_y hp2]
      · unfold phi
        rw [if_neg (by have : 1 - yStar p < r := lt_of_le_of_ne hr.1 (Ne.symm hr'); linarith),
          if_pos hr.2.le]
    exact ((hasDerivAt_phiL p (t := 1 - yStar p) (by linarith) (by linarith)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
      h_eq (by unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring, phiL_one_sub_y hp2])
  · by_cases ht_r : t = 1
    · subst ht_r
      have h_eq : phi p =ᶠ[nhdsWithin (1 : ℝ) (Set.Icc (1 - yStar p) 1)] U p := by
        have hmem : Set.Ioc (yStar p) 1 ∈ nhdsWithin (1 : ℝ) (Set.Icc (1 - yStar p) 1) := by
          have h1 : Set.Ioi (yStar p) ∈ nhds (1 : ℝ) := Ioi_mem_nhds hy1
          refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds h1) self_mem_nhdsWithin) ?_
          intro r hr; exact ⟨hr.1, hr.2.2⟩
        refine Filter.eventually_of_mem hmem ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1])]
      exact ((hasDerivAt_U p (by norm_num : (0 : ℝ) < 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
        h_eq (by unfold phi; rw [if_neg (by linarith), if_neg (by norm_num), if_neg (by linarith)])
    · exact (hasDerivAt_phi hp2 hhM
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht_l), lt_of_le_of_ne ht.2 ht_r⟩).continuousAt.continuousWithinAt

private lemma phi_nonneg {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ phi p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  unfold phi
  split_ifs with h1 h2 h3
  · have hpow : yStar p ^ p ≤ (1 - t) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hdiv := MVal_half_div_one_sub hp2
    have hpos : 0 < MVal p / 2 / (1 - yStar p) := div_pos (by linarith) (by linarith)
    linarith
  · have hanti : AntitoneOn (phiL p) (Set.Icc (1 - yStar p) (1 / 2)) := by
      refine antiOn_of_hasDerivAt_nonpos
        (fun r hr => (hasDerivAt_phiL p (by linarith [hr.1]) (by linarith [hr.2])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_phiL p (by linarith [hr.1]) (by linarith [hr.2]))
        (fun r hr => ?_)
      unfold phiL1
      have h1' : 0 ≤ (1 - alpha p) * (MVal p / 2) / r ^ 2 := by
        have : 0 < 1 - alpha p := by linarith
        have : 0 < r := by linarith [hr.1]
        positivity
      have h2' : 0 ≤ alpha p * p * (1 - r) ^ (p - 1) := by
        have : 0 < 1 - r := by linarith [hr.2]
        have : 0 < (1 - r) ^ (p - 1) := Real.rpow_pos_of_pos this _
        positivity
      have hneg : -(1 - alpha p) * (MVal p / 2) / r ^ 2 = -((1 - alpha p) * (MVal p / 2) / r ^ 2) := by ring
      linarith
    have hle := hanti ⟨by linarith, h2⟩ ⟨by linarith, le_rfl⟩ h2
    rw [phiL_half hp2 hhM] at hle
    linarith
  · have hU := U_nonneg hp2 ⟨by linarith, ht.2⟩
    nlinarith
  · exact U_nonneg hp2 ⟨by linarith, ht.2⟩

private lemma budget_eq {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * (t * phi p t + (1 - t) * phi p (1 - t)) = MVal p := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hU_id : ∀ x : ℝ, 0 < x → x * U p x + (1 - x) * (x ^ p - MVal p / 2) = MVal p / 2 := by
    intro x hx
    unfold U
    have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx
    calc x * (MVal p / x - MVal p / 2 - x ^ (p - 1) + x ^ p) + (1 - x) * (x ^ p - MVal p / 2)
        = MVal p - x * (MVal p / 2) - x * x ^ (p - 1) + x * x ^ p +
            (1 - x) * (x ^ p - MVal p / 2) := by field_simp [hx.ne']
      _ = MVal p / 2 := by rw [hmul]; ring
  have hright : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      2 * (x * phi p x + (1 - x) * phi p (1 - x)) = MVal p := by
    intro x hx
    by_cases hxh : x = 1 / 2
    · subst hxh
      have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h1]
      unfold phi
      rw [if_neg (by linarith), if_pos le_rfl, phiL_half hp2 hhM]
      ring
    · have hx_gt : 1 / 2 < x := lt_of_le_of_ne hx.1 (Ne.symm hxh)
      by_cases hxy : x ≤ yStar p
      · by_cases hxy_eq : x = yStar p
        · subst hxy_eq
          unfold phi
          rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl, if_pos le_rfl,
            show 1 - (1 - yStar p) = yStar p by ring, U_yStar hp2, mul_zero, mul_zero, zero_add]
          have h := MVal_half_div_one_sub hp2
          have h1y : 1 - yStar p ≠ 0 := by linarith
          calc 2 * ((1 - yStar p) * (yStar p ^ p - MVal p / 2))
              = 2 * ((1 - yStar p) * (MVal p / 2 / (1 - yStar p))) := by rw [← h]
            _ = MVal p := by field_simp [h1y]
        · have hx_lt : x < yStar p := lt_of_le_of_ne hxy hxy_eq
          have h1x_pos : 0 < 1 - x := by linarith
          unfold phi
          rw [if_neg (by linarith), if_neg (by linarith), if_pos hxy,
            if_neg (by linarith), if_pos (by linarith)]
          unfold phiL
          rw [show 1 - (1 - x) = x by ring]
          have hu := hU_id x (by linarith)
          calc 2 * (x * (alpha p * U p x) +
                  (1 - x) * ((1 - alpha p) * (MVal p / 2) / (1 - x) +
                    alpha p * (x ^ p - MVal p / 2)))
              = 2 * ((1 - alpha p) * (MVal p / 2) +
                  alpha p * (x * U p x + (1 - x) * (x ^ p - MVal p / 2))) := by
                  field_simp [h1x_pos.ne']; ring
            _ = 2 * ((1 - alpha p) * (MVal p / 2) + alpha p * (MVal p / 2)) := by rw [hu]
            _ = MVal p := by ring
      · push Not at hxy
        unfold phi
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_pos (by linarith), show 1 - (1 - x) = x by ring]
        have hu := hU_id x (by linarith)
        linarith
  by_cases ht' : 1 / 2 ≤ t
  · exact hright t ⟨ht', ht.2⟩
  · have h := hright (1 - t) ⟨by linarith, by linarith [ht.1]⟩
    rw [show 1 - (1 - t) = t by ring, add_comm] at h
    exact h


/-! ### 4. Master inequality `Q_φ(x) = p φ(x) - (x - y) φ'(x) ≥ 0` on `(1 - y, 1)` -/

private def QU (p x : ℝ) : ℝ := p * U p x - (x - yStar p) * U1 p x
private def QU1 (p x : ℝ) : ℝ := (p - 1) * U1 p x - (x - yStar p) * U2 p x

private def gU (p x : ℝ) : ℝ :=
  MVal p * (2 * yStar p - (p + 1) * x) * x ^ (-p) +
    (p - 1) * ((p * yStar p - 1) * x - (p - 2) * yStar p)

private def gU1 (p x : ℝ) : ℝ :=
  MVal p * ((p ^ 2 - 1) * x - 2 * p * yStar p) * x ^ (-p - 1) + (p - 1) * (p * yStar p - 1)

private def gU2 (p x : ℝ) : ℝ :=
  MVal p * p * (p + 1) * (2 * yStar p - (p - 1) * x) * x ^ (-p - 2)

private lemma hasDerivAt_QU (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (QU p) (QU1 p x) x := by
  have h1 := (hasDerivAt_U p hx).const_mul p
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x (yStar p))).mul (hasDerivAt_U1 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [QU1]; ring

private lemma hasDerivAt_gU (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gU p) (gU1 p x) x := by
  have hd_lin1 : HasDerivAt (fun r : ℝ => MVal p * (2 * yStar p - (p + 1) * r))
      (-(MVal p * (p + 1))) x := by
    have h1 := ((hasDerivAt_const x (2 * yStar p)).sub ((hasDerivAt_id x).const_mul (p + 1))).const_mul (MVal p)
    exact h1.congr_deriv (by ring)
  have hd_rp := Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx.ne')
  have hd_t1 := hd_lin1.mul hd_rp
  have hd_lin2 : HasDerivAt (fun r : ℝ => (p - 1) * ((p * yStar p - 1) * r - (p - 2) * yStar p))
      ((p - 1) * (p * yStar p - 1)) x := by
    have h1 := (((hasDerivAt_id x).const_mul (p * yStar p - 1)).sub
      (hasDerivAt_const x ((p - 2) * yStar p))).const_mul (p - 1)
    exact h1.congr_deriv (by ring)
  refine (hd_t1.add hd_lin2).congr_deriv ?_
  have hrp : x * x ^ (-p - 1) = x ^ (-p) := rpow_mul_self_sub_one hx
  dsimp [gU1]
  rw [← hrp]
  ring

private lemma hasDerivAt_gU1 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gU1 p) (gU2 p x) x := by
  have hd_lin1 : HasDerivAt (fun r : ℝ => MVal p * ((p ^ 2 - 1) * r - 2 * p * yStar p))
      (MVal p * (p ^ 2 - 1)) x := by
    have h1 := (((hasDerivAt_id x).const_mul (p ^ 2 - 1)).sub
      (hasDerivAt_const x (2 * p * yStar p))).const_mul (MVal p)
    exact h1.congr_deriv (by ring)
  have hd_rp := Real.hasDerivAt_rpow_const (p := -p - 1) (Or.inl hx.ne')
  have hd_t1 := hd_lin1.mul hd_rp
  have hd_c := hasDerivAt_const x ((p - 1) * (p * yStar p - 1))
  refine (hd_t1.add hd_c).congr_deriv ?_
  have hsub : -p - 1 - 1 = -p - 2 := by ring
  have hrp : x * x ^ (-p - 2) = x ^ (-p - 1) := by
    have := rpow_mul_self_sub_one (a := -p - 1) hx
    rwa [hsub] at this
  dsimp [gU2]
  rw [hsub, ← hrp]
  ring

private lemma QU1_mul_eq_gU (p : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 3 * QU1 p x = x ^ p * gU p x := by
  have hr0 : x ^ p * x ^ (-p) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have hr3 : x ^ 3 * x ^ (p - 3) = x ^ p := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx]; norm_num
  have hr2 : x ^ 3 * x ^ (p - 2) = x * x ^ p := by
    have h1 : x ^ 2 * x ^ (p - 2) = x ^ p := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; norm_num
    calc x ^ 3 * x ^ (p - 2) = x * (x ^ 2 * x ^ (p - 2)) := by ring
      _ = x * x ^ p := by rw [h1]
  have hr1 : x ^ 3 * x ^ (p - 1) = x ^ 2 * x ^ p := by
    have h1 : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx
    calc x ^ 3 * x ^ (p - 1) = x ^ 2 * (x * x ^ (p - 1)) := by ring
      _ = x ^ 2 * x ^ p := by rw [h1]
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx.ne'
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  unfold QU1 U1 U2 gU
  have hlhs : x ^ 3 * ((p - 1) * (-MVal p / x ^ 2 - (p - 1) * x ^ (p - 2) + p * x ^ (p - 1)) -
        (x - yStar p) * (2 * MVal p / x ^ 3 - (p - 1) * (p - 2) * x ^ (p - 3) +
          p * (p - 1) * x ^ (p - 2))) =
      MVal p * (2 * yStar p - (p + 1) * x) -
        (p - 1) ^ 2 * (x ^ 3 * x ^ (p - 2)) + p * (p - 1) * (x ^ 3 * x ^ (p - 1)) +
        (x - yStar p) * (p - 1) * (p - 2) * (x ^ 3 * x ^ (p - 3)) -
        (x - yStar p) * p * (p - 1) * (x ^ 3 * x ^ (p - 2)) := by
    field_simp [hx.ne', hx2, hx3]; ring
  rw [hlhs, hr3, hr2, hr1]
  calc MVal p * (2 * yStar p - (p + 1) * x) -
          (p - 1) ^ 2 * (x * x ^ p) + p * (p - 1) * (x ^ 2 * x ^ p) +
          (x - yStar p) * (p - 1) * (p - 2) * x ^ p -
          (x - yStar p) * p * (p - 1) * (x * x ^ p)
      = MVal p * (2 * yStar p - (p + 1) * x) * (x ^ p * x ^ (-p)) +
          x ^ p * ((p - 1) * ((p * yStar p - 1) * x - (p - 2) * yStar p)) := by rw [hr0]; ring
    _ = x ^ p * (MVal p * (2 * yStar p - (p + 1) * x) * x ^ (-p) +
          (p - 1) * ((p * yStar p - 1) * x - (p - 2) * yStar p)) := by ring

private lemma gU_yStar {p : ℝ} (hp2 : 2 < p) : gU p (yStar p) = 0 := by
  have hy0 : 0 < yStar p := by linarith [yStar_gt_7_10 hp2]
  have h := QU1_mul_eq_gU p hy0
  have hQU1 : QU1 p (yStar p) = 0 := by unfold QU1; rw [U1_yStar hp2]; ring
  rw [hQU1, mul_zero] at h
  have hyp : yStar p ^ p ≠ 0 := (Real.rpow_pos_of_pos hy0 p).ne'
  exact (mul_eq_zero.mp h.symm).resolve_left hyp

private lemma gU1_yStar_pos {p : ℝ} (hp2 : 2 < p) : 0 < gU1 p (yStar p) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y_pos : 0 < 2 - yStar p := by linarith
  have hyq := yStar_eq hp2
  have hrp : yStar p ^ p * yStar p ^ (-p) = 1 := by
    rw [← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero]
  have hrp1 : yStar p * yStar p ^ (-p - 1) = yStar p ^ (-p) := rpow_mul_self_sub_one hy_pos
  have hMyp : MVal p * yStar p ^ (-p) = 2 * (1 - yStar p) / (2 - yStar p) := by
    unfold MVal c2
    calc 2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p * yStar p ^ (-p)
        = 2 * ((1 - yStar p) / (2 - yStar p)) * (yStar p ^ p * yStar p ^ (-p)) := by ring
      _ = 2 * (1 - yStar p) / (2 - yStar p) := by rw [hrp]; ring
  have hid : (2 - yStar p) * gU1 p (yStar p) =
      (p - 2) * ((4 - 3 * yStar p) * p - yStar p) := by
    unfold gU1
    have h1 : MVal p * ((p ^ 2 - 1) * yStar p - 2 * p * yStar p) * yStar p ^ (-p - 1) =
        (MVal p * yStar p ^ (-p)) * (p ^ 2 - 2 * p - 1) := by
      rw [← hrp1]; ring
    rw [h1, hMyp]
    have h2 : (2 - yStar p) * (2 * (1 - yStar p) / (2 - yStar p) * (p ^ 2 - 2 * p - 1) +
          (p - 1) * (p * yStar p - 1)) =
        2 * (1 - yStar p) * (p ^ 2 - 2 * p - 1) + (2 - yStar p) * (p - 1) * (p * yStar p - 1) := by
      field_simp [h2y_pos.ne']
    rw [h2]
    nlinarith [hyq]
  have hfac : 0 < (4 - 3 * yStar p) * p - yStar p := by nlinarith
  have hrhs : 0 < (p - 2) * ((4 - 3 * yStar p) * p - yStar p) := by nlinarith
  nlinarith

private lemma gU_one_pos {p : ℝ} (hp2 : 2 < p) : 0 < gU p 1 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y_pos : 0 < 2 - yStar p := by linarith
  have hyq := yStar_eq hp2
  have hg1 : gU p 1 = (p - 1) * (2 * yStar p - 1) - MVal p * (p + 1 - 2 * yStar p) := by
    unfold gU; rw [Real.one_rpow]; ring
  have hyp_lt : yStar p ^ p < yStar p ^ 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hy_pos hy1 hp2
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hM_lt : (2 - yStar p) * MVal p < 2 * (1 - yStar p) * yStar p ^ 2 := by
    unfold MVal c2
    have heq : (2 - yStar p) * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) =
        2 * (1 - yStar p) * yStar p ^ p := by field_simp [h2y_pos.ne']
    rw [heq]
    nlinarith
  have hcoeff_pos : 0 < p + 1 - 2 * yStar p := by linarith
  have hbound : (2 - yStar p) * gU p 1 >
      (p - 2) * ((2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2) +
      ((2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2 * (3 - 2 * yStar p)) := by
    rw [hg1]
    have hmul : (2 - yStar p) * MVal p * (p + 1 - 2 * yStar p) <
        2 * (1 - yStar p) * yStar p ^ 2 * (p + 1 - 2 * yStar p) := by nlinarith
    linarith
  have hc1 : 0 < (2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2 := by
    have hid : (2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2 =
        2 * yStar p * (yStar p - 1) ^ 2 + (3 * yStar p - 2) := by ring
    rw [hid]
    have : 0 ≤ 2 * yStar p * (yStar p - 1) ^ 2 := by positivity
    linarith
  have hc2 : 0 < (2 - yStar p) * (2 * yStar p - 1) -
      2 * (1 - yStar p) * yStar p ^ 2 * (3 - 2 * yStar p) := by
    set z : ℝ := 1 - yStar p
    have hz0 : 0 < z := by dsimp [z]; linarith
    have hz1 : z < 1 := by dsimp [z]; linarith
    have hquad_z : 0 < 1 - 3 * z - 2 * z ^ 2 := by
      have h1 : 2 * z * (1 + z) < p * z * (1 + z) := by nlinarith
      have h2 : p * z * (1 + z) = 1 - z := by dsimp [z]; linarith [hyq]
      linarith
    have hid : (2 - yStar p) * (2 * yStar p - 1) -
        2 * (1 - yStar p) * yStar p ^ 2 * (3 - 2 * yStar p) =
        (1 - 3 * z - 2 * z ^ 2) + 2 * z ^ 3 * (3 - 2 * z) := by dsimp [z]; ring
    rw [hid]
    have : 0 < 2 * z ^ 3 * (3 - 2 * z) := by
      have : 0 < 3 - 2 * z := by linarith
      positivity
    linarith
  have htot : 0 < (2 - yStar p) * gU p 1 := by nlinarith
  nlinarith

private lemma QU_half_pos {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    0 < QU p (1 / 2) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hh_pos : 0 < hVal p := Real.rpow_pos_of_pos (by norm_num) p
  have hformula : QU p (1 / 2) =
      MVal p * (3 / 2 * p + 2 - 4 * yStar p) - hVal p * (2 + 2 * (p - 2) * yStar p) := by
    unfold QU; rw [U_half, U1_half]; ring
  rw [hformula]
  have hA_pos : 0 < 3 / 2 * p + 2 - 4 * yStar p := by linarith
  have hB_pos : 0 < 2 + 2 * (p - 2) * yStar p := by nlinarith
  by_cases hp1 : p ≤ 12 / 5
  · have hy34 : yStar p ≤ 3 / 4 := by
      by_contra hgt; push Not at hgt
      have hP := (lt_yStar_iff hp2 (by norm_num)).mp hgt
      unfold PQuad at hP; linarith
    have hAB : 2 + 2 * (p - 2) * yStar p ≤ 3 / 2 * p + 2 - 4 * yStar p := by nlinarith
    nlinarith
  · push Not at hp1
    by_cases hp3 : 3 ≤ p
    · have h43 : 3 * (2 + 2 * (p - 2) * yStar p) < 4 * (3 / 2 * p + 2 - 4 * yStar p) := by
        have h2y : 0 < 2 - yStar p := by linarith
        have hid : (2 - yStar p) * (4 * (3 / 2 * p + 2 - 4 * yStar p) -
              3 * (2 + 2 * (p - 2) * yStar p)) =
            3 + (2 * yStar p - 1) ^ 2 + 6 * (p * (1 - yStar p) * (2 - yStar p) - yStar p) := by ring
        rw [yStar_eq hp2, sub_self, mul_zero, add_zero] at hid
        nlinarith [sq_nonneg (2 * yStar p - 1)]
      have hM3 : (4 / 3 : ℝ) * hVal p < MVal p := by
        have h32 : (3 / 2 : ℝ) ^ (3 : ℝ) ≤ (3 / 2 : ℝ) ^ p :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hp3
        have h32' : (3 / 2 : ℝ) ^ (3 : ℝ) = 27 / 8 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        rw [h32'] at h32
        nlinarith [MVal_ge_c2_three_fourths hp2]
      nlinarith
    · push Not at hp3
      by_cases hp27 : p ≤ 27 / 10
      · have hy77 : yStar p < 77 / 100 := by
          rw [yStar_lt_iff hp2 (by norm_num)]
          unfold PQuad; linarith
        have hratio : 2 + 2 * (p - 2) * yStar p < (21 / 20 : ℝ) * (3 / 2 * p + 2 - 4 * yStar p) := by
          nlinarith
        have h32_125 : (21 / 8 : ℝ) < (3 / 2 : ℝ) ^ (12 / 5 : ℝ) := by
          by_contra hle; push Not at hle
          have h5 : ((3 / 2 : ℝ) ^ (12 / 5 : ℝ)) ^ (5 : ℕ) ≤ (21 / 8 : ℝ) ^ (5 : ℕ) :=
            pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 5
          have h5' : ((3 / 2 : ℝ) ^ (12 / 5 : ℝ)) ^ (5 : ℕ) = (3 / 2 : ℝ) ^ (12 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
              show (12 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h5'] at h5; norm_num at h5
        have h32_p : (21 / 8 : ℝ) < (3 / 2 : ℝ) ^ p :=
          h32_125.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1.le)
        have hM21 : (21 / 20 : ℝ) * hVal p < MVal p := by
          nlinarith [MVal_ge_c2_three_fourths hp2]
        nlinarith
      · push Not at hp27
        have hy45 : yStar p < 4 / 5 := by
          rw [yStar_lt_iff hp2 (by norm_num)]
          unfold PQuad; linarith
        have hratio : 2 + 2 * (p - 2) * yStar p < (29 / 25 : ℝ) * (3 / 2 * p + 2 - 4 * yStar p) := by
          nlinarith
        have h32_83 : (29 / 10 : ℝ) < (3 / 2 : ℝ) ^ (8 / 3 : ℝ) := by
          by_contra hle; push Not at hle
          have h3 : ((3 / 2 : ℝ) ^ (8 / 3 : ℝ)) ^ (3 : ℕ) ≤ (29 / 10 : ℝ) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 3
          have h3' : ((3 / 2 : ℝ) ^ (8 / 3 : ℝ)) ^ (3 : ℕ) = (3 / 2 : ℝ) ^ (8 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
              show (8 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h3'] at h3; norm_num at h3
        have h32_p : (29 / 10 : ℝ) < (3 / 2 : ℝ) ^ p :=
          h32_83.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have hM29 : (29 / 25 : ℝ) * hVal p < MVal p := by
          nlinarith [MVal_ge_c2_three_fourths hp2]
        nlinarith

private lemma gU1_strictMono_left {p a b : ℝ} (hp2 : 2 < p)
    (ha : 0 < a) (hb : b ≤ 2 * yStar p / (p - 1)) :
    StrictMonoOn (gU1 p) (Set.Icc a b) := by
  refine strictMonoOn_of_hasDerivAt_pos
    (fun r hr => (hasDerivAt_gU1 p (by linarith [hr.1])).continuousAt.continuousWithinAt)
    (fun r hr => hasDerivAt_gU1 p (by linarith [hr.1]))
    (fun r hr => ?_)
  have hr0 : 0 < r := by linarith [hr.1]
  have hM := MVal_pos hp2
  have hrp : 0 < r ^ (-p - 2) := Real.rpow_pos_of_pos hr0 _
  have hlin : 0 < 2 * yStar p - (p - 1) * r := by
    have hlt : r < 2 * yStar p / (p - 1) := lt_of_lt_of_le hr.2 hb
    have hp1 : 0 < p - 1 := by linarith
    rw [lt_div_iff₀ hp1] at hlt
    linarith
  unfold gU2
  positivity

private lemma gU1_strictAnti_right {p a b : ℝ} (hp2 : 2 < p)
    (ha : 2 * yStar p / (p - 1) ≤ a) :
    StrictAntiOn (gU1 p) (Set.Icc a b) := by
  have hc0 : 0 < 2 * yStar p / (p - 1) :=
    div_pos (by linarith [yStar_gt_7_10 hp2]) (by linarith)
  refine strictAntiOn_of_hasDerivAt_neg
    (fun r hr => (hasDerivAt_gU1 p (by linarith [hr.1])).continuousAt.continuousWithinAt)
    (fun r hr => hasDerivAt_gU1 p (by linarith [hr.1]))
    (fun r hr => ?_)
  have hr0 : 0 < r := by linarith [hr.1]
  have hM := MVal_pos hp2
  have hrp : 0 < r ^ (-p - 2) := Real.rpow_pos_of_pos hr0 _
  have hlin : 2 * yStar p - (p - 1) * r < 0 := by
    have hgt : 2 * yStar p / (p - 1) < r := lt_of_le_of_lt ha hr.1
    have hp1 : 0 < p - 1 := by linarith
    rw [div_lt_iff₀ hp1] at hgt
    linarith
  unfold gU2
  have hpos : 0 < MVal p * p * (p + 1) := by positivity
  have h1 : MVal p * p * (p + 1) * (2 * yStar p - (p - 1) * r) < 0 := by nlinarith
  nlinarith

private lemma gU1_pos_between {p a b t : ℝ} (hp2 : 2 < p) (ha : 0 < a)
    (ht : t ∈ Set.Ioo a b)
    (hend : (0 < gU1 p a ∧ 0 ≤ gU1 p b) ∨ (0 ≤ gU1 p a ∧ 0 < gU1 p b)) :
    0 < gU1 p t := by
  set c₀ : ℝ := 2 * yStar p / (p - 1)
  by_cases htc : t ≤ c₀
  · have hm := gU1_strictMono_left hp2 ha htc
    have hlt := hm ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · push Not at htc
    have hm := gU1_strictAnti_right hp2 (b := b) htc.le
    have hlt := hm ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith

private lemma QU_nonneg {p x : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : 0 ≤ QU p x := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hQU_y : QU p (yStar p) = 0 := by unfold QU; rw [U_yStar hp2]; ring
  by_cases hxy : yStar p ≤ x
  · -- Right side [y, 1]: show gU ≥ 0 on [y, 1], hence QU' ≥ 0, hence QU x ≥ QU y = 0
    have hg_nonneg : ∀ r ∈ Set.Icc (yStar p) 1, 0 ≤ gU p r := by
      have hg_cont : ContinuousOn (gU p) (Set.Icc (yStar p) 1) := fun r hr =>
        (hasDerivAt_gU p (by linarith [hr.1])).continuousAt.continuousWithinAt
      obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨yStar p, le_rfl, hy1.le⟩ hg_cont
      have hr₀_ge : 0 ≤ gU p r₀ := by
        by_cases hl : r₀ = yStar p
        · rw [hl, gU_yStar hp2]
        · by_cases hr : r₀ = 1
          · rw [hr]; exact (gU_one_pos hp2).le
          · exfalso
            have hoo : r₀ ∈ Set.Ioo (yStar p) 1 :=
              ⟨lt_of_le_of_ne hr₀_mem.1 (Ne.symm hl), lt_of_le_of_ne hr₀_mem.2 hr⟩
            have hloc : IsLocalMin (gU p) r₀ := hr₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
            have hg1_0 : gU1 p r₀ = 0 := hloc.hasDerivAt_eq_zero (hasDerivAt_gU p (by linarith [hoo.1]))
            have hmono : StrictMonoOn (gU p) (Set.Icc (yStar p) r₀) :=
              strictMonoOn_of_hasDerivAt_pos (hg_cont.mono (Set.Icc_subset_Icc le_rfl hr₀_mem.2))
                (fun r hr => hasDerivAt_gU p (by linarith [hr.1]))
                (fun r hr => gU1_pos_between hp2 (by linarith) hr
                  (Or.inl ⟨gU1_yStar_pos hp2, hg1_0.ge⟩))
            have hlt := hmono ⟨le_rfl, hoo.1.le⟩ ⟨hoo.1.le, le_rfl⟩ hoo.1
            have hle : gU p r₀ ≤ gU p (yStar p) := hr₀_min ⟨le_rfl, hy1.le⟩
            linarith
      intro r hr
      exact hr₀_ge.trans (hr₀_min hr)
    have hQU_mono : MonotoneOn (QU p) (Set.Icc (yStar p) 1) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun r hr => (hasDerivAt_QU p (by linarith [hr.1])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_QU p (by linarith [hr.1]))
        (fun r hr => ?_)
      have hr0 : 0 < r := by linarith [hr.1]
      have hmul := QU1_mul_eq_gU p hr0
      have hg := hg_nonneg r ⟨hr.1.le, hr.2.le⟩
      have hr3 : 0 < r ^ 3 := by positivity
      have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
      nlinarith
    have := hQU_mono ⟨le_rfl, hy1.le⟩ ⟨hxy, hx.2⟩ hxy
    linarith
  · -- Left side [1/2, y]: interior minimizer x₀ gives gU x₀ = 0 ⇒ gU ≤ 0 on [x₀, y] ⇒ QU y ≤ QU x₀
    push Not at hxy
    have hQU_cont : ContinuousOn (QU p) (Set.Icc (1 / 2) (yStar p)) := fun r hr =>
      (hasDerivAt_QU p (by linarith [hr.1])).continuousAt.continuousWithinAt
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨yStar p, by linarith, le_rfl⟩ hQU_cont
    have hx₀_ge : 0 ≤ QU p x₀ := by
      by_cases hl : x₀ = 1 / 2
      · rw [hl]; exact (QU_half_pos hp2 hhM).le
      · by_cases hr : x₀ = yStar p
        · rw [hr, hQU_y]
        · have hoo : x₀ ∈ Set.Ioo (1 / 2) (yStar p) :=
            ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hl), lt_of_le_of_ne hx₀_mem.2 hr⟩
          have hloc : IsLocalMin (QU p) x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
          have hQU1_0 : QU1 p x₀ = 0 := hloc.hasDerivAt_eq_zero (hasDerivAt_QU p (by linarith [hoo.1]))
          have hg_x₀ : gU p x₀ = 0 := by
            have h := QU1_mul_eq_gU p (x := x₀) (by linarith [hoo.1])
            rw [hQU1_0, mul_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (Real.rpow_pos_of_pos (by linarith [hoo.1]) p).ne'
          have hg_nonpos : ∀ r ∈ Set.Icc x₀ (yStar p), gU p r ≤ 0 := by
            have hg_cont : ContinuousOn (gU p) (Set.Icc x₀ (yStar p)) := fun r hr =>
              (hasDerivAt_gU p (by linarith [hr.1, hoo.1])).continuousAt.continuousWithinAt
            obtain ⟨z, hz_mem, hz_max⟩ :=
              isCompact_Icc.exists_isMaxOn ⟨x₀, le_rfl, hoo.2.le⟩ hg_cont
            have hz_le : gU p z ≤ 0 := by
              by_cases hzl : z = x₀
              · rw [hzl, hg_x₀]
              · by_cases hzr : z = yStar p
                · rw [hzr, gU_yStar hp2]
                · exfalso
                  have hzoo : z ∈ Set.Ioo x₀ (yStar p) :=
                    ⟨lt_of_le_of_ne hz_mem.1 (Ne.symm hzl), lt_of_le_of_ne hz_mem.2 hzr⟩
                  have hzloc : IsLocalMax (gU p) z := hz_max.isLocalMax (Icc_mem_nhds hzoo.1 hzoo.2)
                  have hg1_z : gU1 p z = 0 :=
                    hzloc.hasDerivAt_eq_zero (hasDerivAt_gU p (by linarith [hzoo.1, hoo.1]))
                  have hmono : StrictMonoOn (gU p) (Set.Icc z (yStar p)) :=
                    strictMonoOn_of_hasDerivAt_pos (hg_cont.mono (Set.Icc_subset_Icc hz_mem.1 le_rfl))
                      (fun r hr => hasDerivAt_gU p (by linarith [hr.1, hzoo.1, hoo.1]))
                      (fun r hr => gU1_pos_between hp2 (by linarith [hzoo.1, hoo.1]) hr
                        (Or.inr ⟨hg1_z.ge, gU1_yStar_pos hp2⟩))
                  have hlt := hmono ⟨le_rfl, hzoo.2.le⟩ ⟨hzoo.2.le, le_rfl⟩ hzoo.2
                  have hle : gU p (yStar p) ≤ gU p z := hz_max ⟨hoo.2.le, le_rfl⟩
                  linarith
            intro r hr
            exact (hz_max hr).trans hz_le
          have hanti : AntitoneOn (QU p) (Set.Icc x₀ (yStar p)) := by
            refine antiOn_of_hasDerivAt_nonpos
              (hQU_cont.mono (Set.Icc_subset_Icc hx₀_mem.1 le_rfl))
              (fun r hr => hasDerivAt_QU p (by linarith [hr.1, hoo.1]))
              (fun r hr => ?_)
            have hr0 : 0 < r := by linarith [hr.1, hoo.1]
            have hmul := QU1_mul_eq_gU p hr0
            have hg := hg_nonpos r ⟨hr.1.le, hr.2.le⟩
            have hr3 : 0 < r ^ 3 := by positivity
            have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
            nlinarith
          have hle := hanti ⟨le_rfl, hoo.2.le⟩ ⟨hoo.2.le, le_rfl⟩ hoo.2.le
          linarith
    exact hx₀_ge.trans (hx₀_min ⟨hx.1, hxy.le⟩)

/-! ### 4B. `Q_L(x) = p φL(x) - (x - y) φL'(x) ≥ 0` on `[1 - y, 1/2]` -/

private def QL (p x : ℝ) : ℝ := p * phiL p x - (x - yStar p) * phiL1 p x

private def QL1 (p x : ℝ) : ℝ :=
  (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * x) / x ^ 3 -
    alpha p * p * (p - 1) * (1 - yStar p) * (1 - x) ^ (p - 2)

private def psiL (p x : ℝ) : ℝ :=
  (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * x) -
    alpha p * p * (p - 1) * (1 - yStar p) * x ^ 3 * (1 - x) ^ (p - 2)

private lemma QL_eq (p : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    QL p x = (1 - alpha p) * (MVal p / 2) * ((p + 1) * x - yStar p) / x ^ 2 +
      alpha p * p * ((1 - yStar p) * (1 - x) ^ (p - 1) - MVal p / 2) := by
  have hrp : (1 - x) * (1 - x) ^ (p - 1) = (1 - x) ^ p :=
    rpow_mul_self_sub_one (sub_pos.mpr hx1)
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
  unfold QL phiL phiL1
  calc p * ((1 - alpha p) * (MVal p / 2) / x + alpha p * ((1 - x) ^ p - MVal p / 2)) -
          (x - yStar p) * (-(1 - alpha p) * (MVal p / 2) / x ^ 2 -
            alpha p * p * (1 - x) ^ (p - 1))
      = (1 - alpha p) * (MVal p / 2) * ((p + 1) * x - yStar p) / x ^ 2 +
          alpha p * p * ((1 - x) ^ p + (x - yStar p) * (1 - x) ^ (p - 1) - MVal p / 2) := by
            field_simp [hx0.ne', hx2]; ring
    _ = (1 - alpha p) * (MVal p / 2) * ((p + 1) * x - yStar p) / x ^ 2 +
          alpha p * p * ((1 - yStar p) * (1 - x) ^ (p - 1) - MVal p / 2) := by
            rw [← hrp]; ring

private lemma hasDerivAt_QL (p : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (QL p) (QL1 p x) x := by
  let f : ℝ → ℝ := fun r =>
    (1 - alpha p) * (MVal p / 2) * ((p + 1) / r - yStar p / r ^ 2) +
      alpha p * p * ((1 - yStar p) * (1 - r) ^ (p - 1) - MVal p / 2)
  have hfeq : QL p =ᶠ[nhds x] f := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) ?_
    intro r hr
    rw [QL_eq p hr.1 hr.2]
    dsimp [f]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
    field_simp [hr.1.ne', hr2]
  have hd1 := ((hasDerivAt_const_div (p + 1) hx0.ne').sub
    (hasDerivAt_const_div_pow (yStar p) 2 hx0.ne')).const_mul ((1 - alpha p) * (MVal p / 2))
  have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  have hd2 := (((hsub.rpow_const (p := p - 1) (Or.inl (sub_pos.mpr hx1).ne')).const_mul
    (1 - yStar p)).sub (hasDerivAt_const x (MVal p / 2))).const_mul (alpha p * p)
  have hfd : HasDerivAt f (QL1 p x) x := by
    refine (hd1.add hd2).congr_deriv ?_
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0.ne'
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    dsimp [QL1]
    rw [show p - 1 - 1 = p - 2 by ring]
    field_simp [hx0.ne', hx2, hx3]; ring
  exact hfd.congr_of_eventuallyEq hfeq

private lemma QL1_mul_eq_psiL (p : ℝ) {x : ℝ} (hx0 : 0 < x) :
    x ^ 3 * QL1 p x = psiL p x := by
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0.ne'
  unfold QL1 psiL
  field_simp [hx3]

private lemma QL_nonneg {p x : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (hx : x ∈ Set.Icc (1 - yStar p) (1 / 2)) : 0 ≤ QL p x := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  have hQL_cont : ContinuousOn (QL p) (Set.Icc (1 - yStar p) (1 / 2)) := fun r hr =>
    (hasDerivAt_QL p (by linarith [hr.1]) (by linarith [hr.2])).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1 / 2, by linarith, le_rfl⟩ hQL_cont
  have hx₀_ge : 0 ≤ QL p x₀ := by
    by_cases hr : x₀ = 1 / 2
    · rw [hr]
      have h1 : QL p (1 / 2) = alpha p * QU p (1 / 2) := by
        unfold QL QU
        rw [phiL_half hp2 hhM, ← alpha_mul_U_half hp2 hhM, phiL1_half hp2 hhM]
        ring
      rw [h1]
      have := QU_half_pos hp2 hhM
      nlinarith
    · by_cases hl : x₀ = 1 - yStar p
      · rw [hl, QL_eq p (by linarith) (by linarith)]
        have hyq := yStar_eq hp2
        have h1y_pos : 0 < 1 - yStar p := by linarith
        have h2y_pos : 0 < 2 - yStar p := by linarith
        have ht1_num : (2 - yStar p) * ((p + 1) * (1 - yStar p) - yStar p) =
            2 * (1 - yStar p) ^ 2 := by nlinarith [hyq]
        have ht1_pos : 0 < (p + 1) * (1 - yStar p) - yStar p := by nlinarith
        have hterm1 : 0 < (1 - alpha p) * (MVal p / 2) *
            ((p + 1) * (1 - yStar p) - yStar p) / (1 - yStar p) ^ 2 := by
          have : 0 < 1 - alpha p := by linarith
          positivity
        have ht2_pos : 0 < (1 - yStar p) * (1 - (1 - yStar p)) ^ (p - 1) - MVal p / 2 := by
          rw [show 1 - (1 - yStar p) = yStar p by ring]
          have hmul : yStar p * yStar p ^ (p - 1) = yStar p ^ p :=
            rpow_mul_self_sub_one (by linarith)
          have hM_eq : (2 - yStar p) * (MVal p / 2) = (1 - yStar p) * yStar p ^ p := by
            unfold MVal c2; field_simp [h2y_pos.ne']
          have hdiff : (2 - yStar p) * ((1 - yStar p) * yStar p ^ (p - 1) - MVal p / 2) =
              2 * (1 - yStar p) ^ 2 * yStar p ^ (p - 1) := by
            rw [mul_sub, hM_eq, ← hmul]; ring
          have hrhs : 0 < 2 * (1 - yStar p) ^ 2 * yStar p ^ (p - 1) := by
            have : 0 < yStar p ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
            positivity
          nlinarith
        have hterm2 : 0 < alpha p * p * ((1 - yStar p) * (1 - (1 - yStar p)) ^ (p - 1) - MVal p / 2) := by
          positivity
        linarith
      · exfalso
        have hoo : x₀ ∈ Set.Ioo (1 - yStar p) (1 / 2) :=
          ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hl), lt_of_le_of_ne hx₀_mem.2 hr⟩
        have hloc : IsLocalMin (QL p) x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
        have hQL1_0 : QL1 p x₀ = 0 :=
          hloc.hasDerivAt_eq_zero (hasDerivAt_QL p (by linarith [hoo.1]) (by linarith [hoo.2]))
        have hpsi_0 : psiL p x₀ = 0 := by
          rw [← QL1_mul_eq_psiL p (by linarith [hoo.1]), hQL1_0, mul_zero]
        have hpsi_neg_of_ge : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 2 * yStar p / (p + 1) ≤ t → psiL p t < 0 := by
          intro t ht hge
          unfold psiL
          have h1 : 2 * yStar p - (p + 1) * t ≤ 0 := by
            rw [div_le_iff₀ (by linarith : 0 < p + 1)] at hge; linarith
          have hterm1 : (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * t) ≤ 0 := by
            have hpos : 0 < (1 - alpha p) * (MVal p / 2) := by
              have : 0 < 1 - alpha p := by linarith
              positivity
            nlinarith
          have hterm2 : 0 < alpha p * p * (p - 1) * (1 - yStar p) * t ^ 3 * (1 - t) ^ (p - 2) := by
            have : 0 < 1 - t := by linarith [ht.2]
            have : 0 < (1 - t) ^ (p - 2) := Real.rpow_pos_of_pos this _
            have : 0 < t := ht.1
            have : 0 < 1 - yStar p := by linarith
            have : 0 < p - 1 := by linarith
            positivity
          linarith
        have hx₀_lt_c : x₀ < 2 * yStar p / (p + 1) := by
          by_contra hge; push Not at hge
          linarith [hpsi_neg_of_ge x₀ ⟨by linarith [hoo.1], by linarith [hoo.2]⟩ hge]
        have hpsi_santi : ∀ b ≤ min (1 / 2) (2 * yStar p / (p + 1)),
            StrictAntiOn (psiL p) (Set.Icc x₀ b) := by
          intro b hb
          have hd_psi : ∀ r ∈ Set.Ioo x₀ b, HasDerivAt (psiL p)
              (-(1 - alpha p) * (MVal p / 2) * (p + 1) -
                alpha p * p * (p - 1) * (1 - yStar p) * r ^ 2 * (1 - r) ^ (p - 3) * (3 - (p + 1) * r)) r := by
            intro r hr
            have hr0 : 0 < r := by linarith [hr.1, hoo.1]
            have hr1 : r < 1 := by linarith [hr.2, le_trans hb (min_le_left _ _)]
            have hd1 : HasDerivAt (fun t : ℝ => (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * t))
                (-(1 - alpha p) * (MVal p / 2) * (p + 1)) r := by
              have h := ((hasDerivAt_const r (2 * yStar p)).sub
                ((hasDerivAt_id r).const_mul (p + 1))).const_mul ((1 - alpha p) * (MVal p / 2))
              exact h.congr_deriv (by ring)
            have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) r :=
              ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
            have hd_prod := ((hasDerivAt_pow 3 r).const_mul
              (alpha p * p * (p - 1) * (1 - yStar p))).mul
              (hsub.rpow_const (p := p - 2) (Or.inl (sub_pos.mpr hr1).ne'))
            refine (hd1.sub hd_prod).congr_deriv ?_
            have hsub_e : p - 2 - 1 = p - 3 := by ring
            have hrp : (1 - r) * (1 - r) ^ (p - 3) = (1 - r) ^ (p - 2) := by
              have := rpow_mul_self_sub_one (a := p - 2) (sub_pos.mpr hr1)
              rwa [hsub_e] at this
            rw [hsub_e, ← hrp]; ring
          have hcont_psi : ContinuousOn (psiL p) (Set.Icc x₀ b) := by
            intro r hr
            have hr0 : 0 < r := by linarith [hr.1, hoo.1]
            have hr1 : r < 1 := by linarith [hr.2, le_trans hb (min_le_left _ _)]
            have hc1 : ContinuousAt (fun t : ℝ => (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * t)) r :=
              continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
            have hc2 : ContinuousAt (fun t : ℝ => alpha p * p * (p - 1) * (1 - yStar p) * t ^ 3 * (1 - t) ^ (p - 2)) r :=
              (continuousAt_const.mul (continuousAt_id.pow 3)).mul
                ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr hr1).ne'))
            exact (hc1.sub hc2).continuousWithinAt
          refine strictAntiOn_of_hasDerivAt_neg hcont_psi hd_psi (fun r hr => ?_)
          have hr0 : 0 < r := by linarith [hr.1, hoo.1]
          have hr1 : r < 1 := by linarith [hr.2, le_trans hb (min_le_left _ _)]
          have hrc : r < 2 * yStar p / (p + 1) := lt_of_lt_of_le hr.2 (le_trans hb (min_le_right _ _))
          have h3pos : 0 < 3 - (p + 1) * r := by
            rw [lt_div_iff₀ (by linarith : 0 < p + 1)] at hrc; linarith
          have ht1 : 0 < (1 - alpha p) * (MVal p / 2) * (p + 1) := by
            have : 0 < 1 - alpha p := by linarith
            positivity
          have ht2 : 0 < alpha p * p * (p - 1) * (1 - yStar p) * r ^ 2 *
              (1 - r) ^ (p - 3) * (3 - (p + 1) * r) := by
            have : 0 < 1 - yStar p := by linarith
            have : 0 < p - 1 := by linarith
            have : 0 < (1 - r) ^ (p - 3) := Real.rpow_pos_of_pos (sub_pos.mpr hr1) _
            positivity
          linarith
        have hQL1_neg : ∀ t ∈ Set.Ioo x₀ (1 / 2), QL1 p t < 0 := by
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1, hoo.1]
          have hpsi_t : psiL p t < 0 := by
            by_cases htc : t ≤ 2 * yStar p / (p + 1)
            · have hm := hpsi_santi t (le_min ht.2.le htc)
              have hlt := hm ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
              linarith
            · push Not at htc
              exact hpsi_neg_of_ge t ⟨ht0, by linarith [ht.2]⟩ htc.le
          have hmul := QL1_mul_eq_psiL p ht0
          have ht3 : 0 < t ^ 3 := by positivity
          nlinarith
        have hanti := strictAntiOn_of_hasDerivAt_neg
          (hQL_cont.mono (Set.Icc_subset_Icc hx₀_mem.1 le_rfl))
          (fun t ht => hasDerivAt_QL p (by linarith [ht.1, hoo.1]) (by linarith [ht.2]))
          hQL1_neg
        have hlt := hanti ⟨le_rfl, hoo.2.le⟩ ⟨hoo.2.le, le_rfl⟩ hoo.2
        have hle : QL p x₀ ≤ QL p (1 / 2) := hx₀_min ⟨by linarith, le_rfl⟩
        linarith
  exact hx₀_ge.trans (hx₀_min hx)

private lemma Q_phi_nonneg {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Ioo (1 - yStar p) 1) :
    0 ≤ p * phi p t - (t - yStar p) * phi1 p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  obtain ⟨ha0, _⟩ := alpha_bounds hp2 hhM
  unfold phi phi1
  rw [if_neg (by linarith [ht.1])]
  split_ifs with h1 h2
  · exact QL_nonneg hp2 hhM ⟨ht.1.le, h1⟩
  · have hQU := QU_nonneg hp2 hhM ⟨by linarith, ht.2.le⟩
    unfold QU at hQU
    have heq : p * (alpha p * U p t) - (t - yStar p) * (alpha p * U1 p t) =
        alpha p * (p * U p t - (t - yStar p) * U1 p t) := by ring
    rw [heq]; nlinarith
  · exact QU_nonneg hp2 hhM ⟨by linarith, ht.2.le⟩

/-! ### 5. Three elementary 1-variable boundary lemmas (`cond_y`, `E3`, `E4`) -/

private lemma cond_y {p s : ℝ} (hp2 : 2 < p) (hs : s ∈ Set.Icc (yStar p) 1) :
    (s + yStar p - 1) ^ p ≤ U p s + (yStar p ^ p - MVal p / 2) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  let cy : ℝ → ℝ := fun r => U p r + yStar p ^ p - MVal p / 2 - (r + yStar p - 1) ^ p
  let cy1 : ℝ → ℝ := fun r => U1 p r - p * (r + yStar p - 1) ^ (p - 1)
  have hderiv : ∀ r ∈ Set.Icc (yStar p) 1, HasDerivAt cy (cy1 r) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hsy : 0 < r + yStar p - 1 := by linarith [hr.1]
    have h1 := ((hasDerivAt_U p hr0).add (hasDerivAt_const r (yStar p ^ p))).sub
      (hasDerivAt_const r (MVal p / 2))
    have hsub : HasDerivAt (fun t : ℝ => t + yStar p - 1) 1 r :=
      (((hasDerivAt_id r).add (hasDerivAt_const r (yStar p))).sub
        (hasDerivAt_const r (1 : ℝ))).congr_deriv (by norm_num)
    have h2 := hsub.rpow_const (p := p) (Or.inl hsy.ne')
    refine (h1.sub h2).congr_deriv ?_
    dsimp [cy1]; ring
  have hanti : AntitoneOn cy (Set.Icc (yStar p) 1) := by
    refine antiOn_of_hasDerivAt_nonpos
      (fun r hr => (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr => hderiv r ⟨hr.1.le, hr.2.le⟩)
      (fun r hr => ?_)
    have hr0 : 0 < r := by linarith [hr.1]
    have hsy0 : 0 < r + yStar p - 1 := by linarith [hr.1]
    have hlt_end : r + yStar p - 1 < r := by linarith
    have hmvt_cont : ContinuousOn (fun u : ℝ => u ^ (p - 1)) (Set.Icc (r + yStar p - 1) r) :=
      fun u hu => (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (by linarith [hu.1]))).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (p - 1))
      (fun u => (p - 1) * u ^ (p - 1 - 1)) hlt_end hmvt_cont
      (fun u hu => Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (by linarith [hu.1])))
    rw [show r - (r + yStar p - 1) = 1 - yStar p by ring, show p - 1 - 1 = p - 2 by ring] at hslope
    have hξ_le : ξ ^ (p - 2) ≤ r ^ (p - 2) :=
      Real.rpow_le_rpow (by linarith [hξ.1]) hξ.2.le (by linarith)
    have h1y_pos : 0 < 1 - yStar p := by linarith
    have hdiff : r ^ (p - 1) - (r + yStar p - 1) ^ (p - 1) ≤ (p - 1) * (1 - yStar p) * r ^ (p - 2) := by
      have heq := div_mul_cancel₀ (r ^ (p - 1) - (r + yStar p - 1) ^ (p - 1)) h1y_pos.ne'
      rw [← hslope] at heq
      have hpos : 0 < (p - 1) * (1 - yStar p) := by nlinarith
      nlinarith
    have hpy_lt : p * (1 - yStar p) < 1 := by
      have hyq := yStar_eq hp2
      have h2y : 0 < 2 - yStar p := by linarith
      nlinarith
    have hrp2 : 0 < r ^ (p - 2) := Real.rpow_pos_of_pos hr0 _
    have hMdiv : 0 < MVal p / r ^ 2 := by positivity
    have hstep1 : p * (r ^ (p - 1) - (r + yStar p - 1) ^ (p - 1)) ≤
        p * ((p - 1) * (1 - yStar p) * r ^ (p - 2)) := by nlinarith
    have hstep2 : (p - 1) * r ^ (p - 2) * (p * (1 - yStar p) - 1) ≤ 0 := by
      have hpos : 0 < (p - 1) * r ^ (p - 2) := by nlinarith
      nlinarith
    have hnegM : -MVal p / r ^ 2 = -(MVal p / r ^ 2) := by ring
    have hcomb : -(p - 1) * r ^ (p - 2) + p * ((p - 1) * (1 - yStar p) * r ^ (p - 2)) =
        (p - 1) * r ^ (p - 2) * (p * (1 - yStar p) - 1) := by ring
    dsimp [cy1]; unfold U1
    linarith
  have hle := hanti hs ⟨hy1.le, le_rfl⟩ hs.2
  have hcy1 : cy 1 = 0 := by dsimp [cy]; rw [U_one]; ring
  rw [hcy1] at hle
  dsimp [cy] at hle
  linarith

private lemma E3_bound {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (1 - yStar p) (1 / 2)) :
    (1 - t) ^ p ≤ MVal p / 2 + phiL p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  let e3 : ℝ → ℝ := fun r => MVal p / 2 * (1 + 1 / r) - (1 - r) ^ p
  let e3' : ℝ → ℝ := fun r => -(MVal p / 2) / r ^ 2 + p * (1 - r) ^ (p - 1)
  have hfact : MVal p / 2 + phiL p t - (1 - t) ^ p = (1 - alpha p) * e3 t := by
    unfold phiL; dsimp [e3]; ring
  suffices he3_nn : 0 ≤ e3 t by
    have : 0 < 1 - alpha p := by linarith
    nlinarith
  have hd_e3 : ∀ r ∈ Set.Icc (1 - yStar p) (1 / 2), HasDerivAt e3 (e3' r) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hr1 : r < 1 := by linarith [hr.2]
    have h1 := ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_const_div 1 hr0.ne')).const_mul (MVal p / 2)
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
    have h2 := hsub.rpow_const (p := p) (Or.inl (sub_pos.mpr hr1).ne')
    refine (h1.sub h2).congr_deriv ?_
    dsimp [e3']; ring
  have he3_cont : ContinuousOn e3 (Set.Icc (1 - yStar p) (1 / 2)) :=
    fun r hr => (hd_e3 r hr).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1 / 2, by linarith, le_rfl⟩ he3_cont
  have ht₀_ge : 0 ≤ e3 t₀ := by
    by_cases hl : t₀ = 1 - yStar p
    · rw [hl]; dsimp [e3]
      rw [show 1 - (1 - yStar p) = yStar p by ring]
      have h := MVal_half_div_one_sub hp2
      have h1y : 1 - yStar p ≠ 0 := by linarith
      have heq : MVal p / 2 * (1 + 1 / (1 - yStar p)) - yStar p ^ p = 0 := by
        calc MVal p / 2 * (1 + 1 / (1 - yStar p)) - yStar p ^ p
            = MVal p / 2 + MVal p / 2 / (1 - yStar p) - yStar p ^ p := by field_simp [h1y]
          _ = 0 := by rw [h]; ring
      linarith
    · by_cases hr : t₀ = 1 / 2
      · rw [hr]; dsimp [e3]
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        change 0 ≤ MVal p / 2 * (1 + 1 / (1 / 2)) - hVal p
        linarith
      · exfalso
        have hoo : t₀ ∈ Set.Ioo (1 - yStar p) (1 / 2) :=
          ⟨lt_of_le_of_ne ht₀_mem.1 (Ne.symm hl), lt_of_le_of_ne ht₀_mem.2 hr⟩
        have hloc : IsLocalMin e3 t₀ := ht₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
        have he3'_0 : e3' t₀ = 0 := hloc.hasDerivAt_eq_zero (hd_e3 t₀ ht₀_mem)
        let w : ℝ → ℝ := fun r => r ^ 2 * (1 - r) ^ (p - 1)
        let w' : ℝ → ℝ := fun r => r * (1 - r) ^ (p - 2) * (2 - (p + 1) * r)
        have hd_w : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (w' r) r := by
          intro r hr
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
            ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
          have h2 := hsub.rpow_const (p := p - 1) (Or.inl (sub_pos.mpr hr.2).ne')
          refine ((hasDerivAt_pow 2 r).mul h2).congr_deriv ?_
          have hse : p - 1 - 1 = p - 2 := by ring
          have hrp : (1 - r) * (1 - r) ^ (p - 2) = (1 - r) ^ (p - 1) := by
            have := rpow_mul_self_sub_one (a := p - 1) (sub_pos.mpr hr.2)
            rwa [hse] at this
          dsimp [w']; rw [hse, ← hrp]; ring
        have hw_eq : ∀ r : ℝ, 0 < r → r ^ 2 * e3' r = p * w r - MVal p / 2 := by
          intro r hr0; dsimp [e3', w]
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
          field_simp [hr2]; ring
        have hw_t₀ : p * w t₀ = MVal p / 2 := by
          have := hw_eq t₀ (by linarith [hoo.1])
          rw [he3'_0, mul_zero] at this; linarith
        have hw_1y : p * w (1 - yStar p) = MVal p / 2 := by
          dsimp [w]
          rw [show 1 - (1 - yStar p) = yStar p by ring]
          have hyq := yStar_eq hp2
          have h2y : 2 - yStar p ≠ 0 := by linarith
          have hrp : yStar p * yStar p ^ (p - 1) = yStar p ^ p :=
            rpow_mul_self_sub_one (by linarith)
          unfold MVal c2
          have hstep : (2 - yStar p) * (p * ((1 - yStar p) ^ 2 * yStar p ^ (p - 1))) =
              (2 - yStar p) * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2) := by
            have hlhs : (2 - yStar p) * (p * ((1 - yStar p) ^ 2 * yStar p ^ (p - 1))) =
                (p * (1 - yStar p) * (2 - yStar p)) * (1 - yStar p) * yStar p ^ (p - 1) := by ring
            have hrhs : (2 - yStar p) * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2) =
                (1 - yStar p) * yStar p ^ p := by field_simp [h2y]
            rw [hlhs, hrhs, hyq, ← hrp]; ring
          exact mul_left_cancel₀ h2y hstep
        have ht₀_gt_peak : 2 / (p + 1) < t₀ := by
          by_contra hle; push Not at hle
          have hm : StrictMonoOn w (Set.Icc (1 - yStar p) t₀) := by
            refine strictMonoOn_of_hasDerivAt_pos
              (fun r hr => (hd_w r ⟨by linarith [hr.1], by linarith [hr.2, hoo.2]⟩).continuousAt.continuousWithinAt)
              (fun r hr => hd_w r ⟨by linarith [hr.1], by linarith [hr.2, hoo.2]⟩)
              (fun r hr => ?_)
            have hlin : 0 < 2 - (p + 1) * r := by
              have hlt : r < 2 / (p + 1) := lt_of_lt_of_le hr.2 hle
              rw [lt_div_iff₀ (by linarith : 0 < p + 1)] at hlt; linarith
            dsimp [w']
            have : 0 < r := by linarith [hr.1]
            have : 0 < (1 - r) ^ (p - 2) := Real.rpow_pos_of_pos (by linarith [hr.2, hoo.2]) _
            positivity
          have hlt := hm ⟨le_rfl, hoo.1.le⟩ ⟨hoo.1.le, le_rfl⟩ hoo.1
          nlinarith
        have hw_santi : StrictAntiOn w (Set.Icc t₀ (1 / 2)) := by
          refine strictAntiOn_of_hasDerivAt_neg
            (fun r hr => (hd_w r ⟨by linarith [hr.1, hoo.1], by linarith [hr.2]⟩).continuousAt.continuousWithinAt)
            (fun r hr => hd_w r ⟨by linarith [hr.1, hoo.1], by linarith [hr.2]⟩)
            (fun r hr => ?_)
          have hlin : 2 - (p + 1) * r < 0 := by
            have hgt : 2 / (p + 1) < r := lt_trans ht₀_gt_peak hr.1
            rw [div_lt_iff₀ (by linarith : 0 < p + 1)] at hgt; linarith
          dsimp [w']
          have hpos : 0 < r * (1 - r) ^ (p - 2) := by
            have : 0 < r := by linarith [hr.1, hoo.1]
            have : 0 < (1 - r) ^ (p - 2) := Real.rpow_pos_of_pos (by linarith [hr.2]) _
            positivity
          nlinarith
        have he3_santi : StrictAntiOn e3 (Set.Icc t₀ (1 / 2)) := by
          refine strictAntiOn_of_hasDerivAt_neg
            (he3_cont.mono (Set.Icc_subset_Icc ht₀_mem.1 le_rfl))
            (fun r hr => hd_e3 r ⟨by linarith [hr.1, hoo.1], hr.2.le⟩)
            (fun r hr => ?_)
          have hr0 : 0 < r := by linarith [hr.1, hoo.1]
          have hlt := hw_santi ⟨le_rfl, hoo.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
          have hmul := hw_eq r hr0
          have hr2 : 0 < r ^ 2 := by positivity
          nlinarith
        have hlt := he3_santi ⟨le_rfl, hoo.2.le⟩ ⟨hoo.2.le, le_rfl⟩ hoo.2
        have hle : e3 t₀ ≤ e3 (1 / 2) := ht₀_min ⟨by linarith, le_rfl⟩
        linarith
  exact ht₀_ge.trans (ht₀_min ht)

private lemma E4_bound {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) (yStar p)) :
    (1 - t) ^ p ≤ MVal p / 2 + alpha p * U p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  by_cases hp3 : p ≤ 3
  · have hU2_pos : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (yStar p), 0 < U2 p r := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hrp : r ^ (p - 2) = r * r ^ (p - 3) := by
        rw [← rpow_mul_self_sub_one hr0]; congr 2; ring
      have hfac : U2 p r = 2 * MVal p / r ^ 3 +
          (p - 1) * r ^ (p - 3) * (p * r - (p - 2)) := by
        unfold U2; rw [hrp]; ring
      rw [hfac]
      have ht1 : 0 < 2 * MVal p / r ^ 3 := by positivity
      have hlin : 0 < p * r - (p - 2) := by nlinarith [hr.1]
      have hrp3 : 0 < r ^ (p - 3) := Real.rpow_pos_of_pos hr0 _
      have hp1 : 0 < p - 1 := by linarith
      have ht2 : 0 < (p - 1) * r ^ (p - 3) * (p * r - (p - 2)) := by positivity
      linarith
    have hU1_mono : MonotoneOn (U1 p) (Set.Icc (1 / 2) (yStar p)) :=
      monoOn_of_hasDerivAt_nonneg
        (fun r hr => (hasDerivAt_U1 p (by linarith [hr.1])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_U1 p (by linarith [hr.1]))
        (fun r hr => (hU2_pos r hr).le)
    have hU_anti : AntitoneOn (U p) (Set.Icc (1 / 2) (yStar p)) := by
      refine antiOn_of_hasDerivAt_nonpos
        (fun r hr => (hasDerivAt_U p (by linarith [hr.1])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_U p (by linarith [hr.1]))
        (fun r hr => ?_)
      have := hU1_mono ⟨hr.1.le, hr.2.le⟩ ⟨by linarith, le_rfl⟩ hr.2.le
      linarith [U1_yStar hp2]
    have hU_le : U p t ≤ U p (1 / 2) := hU_anti ⟨le_rfl, by linarith⟩ ht ht.1
    have h1aU : (1 - alpha p) * U p t ≤ MVal p - hVal p := by
      have h1 : (1 - alpha p) * U p t ≤ (1 - alpha p) * U p (1 / 2) :=
        mul_le_mul_of_nonneg_left hU_le (by linarith)
      rwa [one_sub_alpha_mul_U_half hp2 hhM] at h1
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t < 1 := by linarith [ht.2]
    have hc3 := c3_le_h hp2.le hp3 ⟨by linarith, ht1.le⟩
    have hmul : t * t ^ (p - 1) = t ^ p := rpow_mul_self_sub_one ht0
    have hid : t * (MVal p / 2 + U p t - (1 - t) ^ p) = MVal p - c3 p t := by
      unfold U c3
      calc t * (MVal p / 2 + (MVal p / t - MVal p / 2 - t ^ (p - 1) + t ^ p) - (1 - t) ^ p)
          = MVal p - t * t ^ (p - 1) + t * t ^ p - t * (1 - t) ^ p := by field_simp [ht0.ne']; ring
        _ = MVal p - ((1 - t) * t ^ p + t * (1 - t) ^ p) := by rw [hmul]; ring
    have hte4 : t * (MVal p / 2 + alpha p * U p t - (1 - t) ^ p) =
        (MVal p - c3 p t) - t * ((1 - alpha p) * U p t) := by linarith
    have hnn : 0 ≤ t * (MVal p / 2 + alpha p * U p t - (1 - t) ^ p) := by nlinarith
    nlinarith
  · push Not at hp3
    have hy34 : 3 / 4 < yStar p := by
      rw [lt_yStar_iff hp2 (by norm_num)]
      unfold PQuad; linarith
    let e4 : ℝ → ℝ := fun r => MVal p / 2 + alpha p * U p r - (1 - r) ^ p
    let e4' : ℝ → ℝ := fun r => alpha p * U1 p r + p * (1 - r) ^ (p - 1)
    have hd_e4 : ∀ r ∈ Set.Icc (1 / 2 : ℝ) (yStar p), HasDerivAt e4 (e4' r) r := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hr1 : r < 1 := by linarith [hr.2]
      have h1 := (hasDerivAt_const r (MVal p / 2)).add ((hasDerivAt_U p hr0).const_mul (alpha p))
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
      have h2 := hsub.rpow_const (p := p) (Or.inl (sub_pos.mpr hr1).ne')
      refine (h1.sub h2).congr_deriv ?_
      dsimp [e4']; ring
    have he4_cont : ContinuousOn e4 (Set.Icc (1 / 2) (yStar p)) :=
      fun r hr => (hd_e4 r hr).continuousAt.continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨1 / 2, le_rfl, by linarith⟩ he4_cont
    have ht₀_ge : 0 ≤ e4 t₀ := by
      by_cases hl : t₀ = 1 / 2
      · rw [hl]; dsimp [e4]
        rw [alpha_mul_U_half hp2 hhM, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        change 0 ≤ MVal p / 2 + MVal p / 2 - hVal p
        linarith
      · by_cases hr : t₀ = yStar p
        · rw [hr]; dsimp [e4]; rw [U_yStar hp2, mul_zero, add_zero]
          exact sub_nonneg.mpr (rpow_one_sub_y_lt_M_half hp2).le
        · have hoo : t₀ ∈ Set.Ioo (1 / 2) (yStar p) :=
            ⟨lt_of_le_of_ne ht₀_mem.1 (Ne.symm hl), lt_of_le_of_ne ht₀_mem.2 hr⟩
          have hloc : IsLocalMin e4 t₀ := ht₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
          have he4'_0 : e4' t₀ = 0 := hloc.hasDerivAt_eq_zero (hd_e4 t₀ ht₀_mem)
          have haU1 : alpha p * U1 p t₀ = -p * (1 - t₀) ^ (p - 1) := by dsimp [e4'] at he4'_0; linarith
          have hQU := QU_nonneg hp2 hhM ⟨ht₀_mem.1, ht₀_mem.2.trans hy1.le⟩
          have hrp : (1 - t₀) * (1 - t₀) ^ (p - 1) = (1 - t₀) ^ p :=
            rpow_mul_self_sub_one (by linarith [hoo.2])
          have hident : p * e4 t₀ = alpha p * QU p t₀ +
              p * (MVal p / 2 - (1 - yStar p) * (1 - t₀) ^ (p - 1)) := by
            dsimp [e4]; unfold QU
            calc p * (MVal p / 2 + alpha p * U p t₀ - (1 - t₀) ^ p)
                = alpha p * (p * U p t₀ - (t₀ - yStar p) * U1 p t₀) +
                    (t₀ - yStar p) * (alpha p * U1 p t₀) + p * (MVal p / 2) - p * (1 - t₀) ^ p := by ring
              _ = alpha p * (p * U p t₀ - (t₀ - yStar p) * U1 p t₀) +
                    (t₀ - yStar p) * (-p * (1 - t₀) ^ (p - 1)) + p * (MVal p / 2) -
                    p * ((1 - t₀) * (1 - t₀) ^ (p - 1)) := by rw [haU1, hrp]
              _ = alpha p * (p * U p t₀ - (t₀ - yStar p) * U1 p t₀) +
                    p * (MVal p / 2 - (1 - yStar p) * (1 - t₀) ^ (p - 1)) := by ring
          have hpow_le : (1 - t₀) ^ (p - 1) ≤ 2 * hVal p := by
            unfold hVal; rw [← rpow_half_sub_one p]
            exact Real.rpow_le_rpow (by linarith [hoo.2]) (by linarith [hoo.1]) (by linarith)
          have h1y_lt : 1 - yStar p < 1 / 4 := by linarith
          have hpow_nn : 0 ≤ (1 - t₀) ^ (p - 1) := Real.rpow_nonneg (by linarith [hoo.2]) _
          have hrem : 0 < MVal p / 2 - (1 - yStar p) * (1 - t₀) ^ (p - 1) := by nlinarith
          nlinarith
    have := ht₀_ge.trans (ht₀_min ht)
    dsimp [e4] at this; linarith

/-! ### 6. Full majorization `|s - t|^p ≤ φ s + φ t` on `[0, 1]^2` -/

private lemma major_triangle {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    {t s : ℝ} (ht : 1 - yStar p ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    (s - t) ^ p ≤ phi p s + phi p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  let T : Set (ℝ × ℝ) := {q | 1 - yStar p ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}
  let H : ℝ × ℝ → ℝ := fun q => (q.2 - q.1) ^ p - phi p q.2 - phi p q.1
  have hT_sub : T ⊆ Set.Icc (1 - yStar p) 1 ×ˢ Set.Icc (1 - yStar p) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hab, hb⟩
    exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩
  have hT_closed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hT_compact : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hT_closed hT_sub
  have hT_ne : T.Nonempty := ⟨(1, 1), by linarith, le_rfl, le_rfl⟩
  have hphi_cont := continuousOn_phi hp2 hhM
  have hH_cont : ContinuousOn H T := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (q.2 - q.1) ^ p) T := fun q _ =>
      ((continuousAt_snd.sub continuousAt_fst).rpow_const (Or.inr (by linarith))).continuousWithinAt
    have h2 : ContinuousOn (fun q : ℝ × ℝ => phi p q.2) T :=
      hphi_cont.comp continuousOn_snd (fun q hq => (hT_sub hq).2)
    have h3 : ContinuousOn (fun q : ℝ × ℝ => phi p q.1) T :=
      hphi_cont.comp continuousOn_fst (fun q hq => (hT_sub hq).1)
    exact (h1.sub h2).sub h3
  obtain ⟨⟨t₀, s₀⟩, hq₀_mem, hq₀_max⟩ := hT_compact.exists_isMaxOn hT_ne hH_cont
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq₀_mem.1], hq₀_mem.2.1.trans hq₀_mem.2.2⟩
  have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq₀_mem.1, hq₀_mem.2.1], hq₀_mem.2.2⟩
  have hH_le : H (t₀, s₀) ≤ 0 := by
    by_cases heq : t₀ = s₀
    · dsimp [H]; rw [heq, sub_self, Real.zero_rpow (by linarith)]
      have := phi_nonneg hp2 hhM hs₀_Icc; linarith
    · by_cases ht_l : t₀ = 1 - yStar p
      · dsimp [H]; rw [ht_l]
        have hphi_1y : phi p (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
          unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring]
        rw [hphi_1y]
        by_cases hsy : yStar p ≤ s₀
        · have hphi_s : phi p s₀ = U p s₀ := by
            by_cases hsy_eq : s₀ = yStar p
            · rw [hsy_eq]; unfold phi
              rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl, U_yStar hp2, mul_zero]
            · unfold phi
              rw [if_neg (by linarith), if_neg (by linarith),
                if_neg (by have : yStar p < s₀ := lt_of_le_of_ne hsy (Ne.symm hsy_eq); linarith)]
          rw [hphi_s, show s₀ - (1 - yStar p) = s₀ + yStar p - 1 by ring]
          linarith [cond_y hp2 ⟨hsy, hs₀_Icc.2⟩]
        · push Not at hsy
          have hpow1 : (s₀ - (1 - yStar p)) ^ p ≤ (2 * yStar p - 1) ^ p :=
            Real.rpow_le_rpow (by linarith [hq₀_mem.2.1, ht_l]) (by linarith) (by linarith)
          have hcore := c1_core_le hp2.le (x := yStar p) ⟨by linarith, hy1.le⟩
          have h2y_pos : 0 < 2 - yStar p := by linarith
          have hdiv : (2 * yStar p - 1) ^ p ≤ yStar p ^ p - MVal p / 2 := by
            have hid : (2 - yStar p) * (yStar p ^ p - MVal p / 2) = yStar p ^ p := by
              unfold MVal c2; field_simp [h2y_pos.ne']; ring
            nlinarith
          have hphi_nn := phi_nonneg hp2 hhM hs₀_Icc
          linarith
      · by_cases hs_r : s₀ = 1
        · dsimp [H]; rw [hs_r]
          have hphi_1 : phi p 1 = MVal p / 2 := by
            unfold phi; rw [if_neg (by linarith), if_neg (by norm_num), if_neg (by linarith), U_one]
          rw [hphi_1]
          by_cases ht_half : t₀ ≤ 1 / 2
          · have hphi_t : phi p t₀ = phiL p t₀ := by
              unfold phi; rw [if_neg (by have : 1 - yStar p < t₀ := lt_of_le_of_ne hq₀_mem.1 (Ne.symm ht_l); linarith),
                if_pos ht_half]
            rw [hphi_t]
            linarith [E3_bound hp2 hhM ⟨hq₀_mem.1, ht_half⟩]
          · push Not at ht_half
            by_cases ht_y : t₀ ≤ yStar p
            · have hphi_t : phi p t₀ = alpha p * U p t₀ := by
                unfold phi; rw [if_neg (by linarith), if_neg (by linarith), if_pos ht_y]
              rw [hphi_t]
              linarith [E4_bound hp2 hhM ⟨ht_half.le, ht_y⟩]
            · push Not at ht_y
              have hpow : (1 - t₀) ^ p ≤ (1 - yStar p) ^ p :=
                Real.rpow_le_rpow (by linarith [ht₀_Icc.2]) (by linarith) (by linarith)
              have hlt := rpow_one_sub_y_lt_M_half hp2
              have hnn := phi_nonneg hp2 hhM ht₀_Icc
              linarith
        · have ht_gt : 1 - yStar p < t₀ := lt_of_le_of_ne hq₀_mem.1 (Ne.symm ht_l)
          have hts_lt : t₀ < s₀ := lt_of_le_of_ne hq₀_mem.2.1 heq
          have hs_lt : s₀ < 1 := lt_of_le_of_ne hq₀_mem.2.2 hs_r
          have hdiff_pos : 0 < s₀ - t₀ := by linarith
          let gt : ℝ → ℝ := fun r => H (r, s₀)
          have hgt_loc : IsLocalMax gt t₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds ht_gt hts_lt) ?_
            intro r hr
            exact hq₀_max ⟨hr.1.le, hr.2.le, hs₀_Icc.2⟩
          have hgt_deriv : HasDerivAt gt (-p * (s₀ - t₀) ^ (p - 1) - phi1 p t₀) t₀ := by
            have hsub : HasDerivAt (fun r : ℝ => s₀ - r) (-1) t₀ :=
              ((hasDerivAt_const t₀ s₀).sub (hasDerivAt_id t₀)).congr_deriv (by norm_num)
            have h1 := hsub.rpow_const (p := p) (Or.inl hdiff_pos.ne')
            have h2 := hasDerivAt_const t₀ (phi p s₀)
            have h3 := hasDerivAt_phi hp2 hhM ⟨ht_gt, hts_lt.trans hs_lt⟩
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hphi1_t₀ : phi1 p t₀ = -p * (s₀ - t₀) ^ (p - 1) := by
            linarith [hgt_loc.hasDerivAt_eq_zero hgt_deriv]
          let gs : ℝ → ℝ := fun r => H (t₀, r)
          have hgs_loc : IsLocalMax gs s₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds hts_lt hs_lt) ?_
            intro r hr
            exact hq₀_max ⟨hq₀_mem.1, hr.1.le, hr.2.le⟩
          have hgs_deriv : HasDerivAt gs (p * (s₀ - t₀) ^ (p - 1) - phi1 p s₀) s₀ := by
            have hsub : HasDerivAt (fun r : ℝ => r - t₀) 1 s₀ :=
              ((hasDerivAt_id s₀).sub (hasDerivAt_const s₀ t₀)).congr_deriv (by norm_num)
            have h1 := hsub.rpow_const (p := p) (Or.inl hdiff_pos.ne')
            have h2 := hasDerivAt_phi hp2 hhM ⟨ht_gt.trans hts_lt, hs_lt⟩
            have h3 := hasDerivAt_const s₀ (phi p t₀)
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hphi1_s₀ : phi1 p s₀ = p * (s₀ - t₀) ^ (p - 1) := by
            linarith [hgs_loc.hasDerivAt_eq_zero hgs_deriv]
          have hQt := Q_phi_nonneg hp2 hhM ⟨ht_gt, hts_lt.trans hs_lt⟩
          have hQs := Q_phi_nonneg hp2 hhM ⟨ht_gt.trans hts_lt, hs_lt⟩
          have hpow : (s₀ - t₀) * (s₀ - t₀) ^ (p - 1) = (s₀ - t₀) ^ p :=
            rpow_mul_self_sub_one hdiff_pos
          have hcomb : (p * phi p t₀ - (t₀ - yStar p) * phi1 p t₀) +
              (p * phi p s₀ - (s₀ - yStar p) * phi1 p s₀) = p * (-H (t₀, s₀)) := by
            dsimp [H]; rw [hphi1_t₀, hphi1_s₀]
            calc p * phi p t₀ - (t₀ - yStar p) * (-p * (s₀ - t₀) ^ (p - 1)) +
                    (p * phi p s₀ - (s₀ - yStar p) * (p * (s₀ - t₀) ^ (p - 1)))
                = p * (phi p t₀ + phi p s₀) - p * ((s₀ - t₀) * (s₀ - t₀) ^ (p - 1)) := by ring
              _ = p * (-((s₀ - t₀) ^ p - phi p s₀ - phi p t₀)) := by rw [hpow]; ring
          nlinarith
  have hle : H (t, s) ≤ H (t₀, s₀) := hq₀_max ⟨ht, hts, hs⟩
  dsimp [H] at hle
  linarith

private lemma major_le {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hts : t ≤ s) :
    (s - t) ^ p ≤ phi p s + phi p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  by_cases ht1y : 1 - yStar p ≤ t
  · exact major_triangle hp2 hhM ht1y hts hs.2
  · push Not at ht1y
    by_cases hs1y : s ≤ 1 - yStar p
    · have hpow : (s - t) ^ p ≤ (1 - yStar p) ^ p :=
        Real.rpow_le_rpow (by linarith) (by linarith [ht.1]) (by linarith)
      have hM_half := rpow_one_sub_y_lt_M_half hp2
      have hM_div : MVal p / 2 ≤ MVal p / 2 / (1 - yStar p) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 - yStar p)]
        nlinarith [MVal_pos hp2]
      have hpow_t : yStar p ^ p ≤ (1 - t) ^ p :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hphi_t : phi p t = (1 - t) ^ p - MVal p / 2 := by unfold phi; rw [if_pos ht1y.le]
      have hphi_s_nn := phi_nonneg hp2 hhM hs
      linarith [MVal_half_div_one_sub hp2]
    · push Not at hs1y
      let g : ℝ → ℝ := fun r => (1 - r) ^ p - (s - r) ^ p
      let g' : ℝ → ℝ := fun r => -p * (1 - r) ^ (p - 1) + p * (s - r) ^ (p - 1)
      have hcont : ContinuousOn g (Set.Icc 0 (1 - yStar p)) := fun r _ =>
        (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))).sub
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith)))).continuousWithinAt
      have hanti : AntitoneOn g (Set.Icc 0 (1 - yStar p)) := by
        refine antiOn_of_hasDerivAt_nonpos (f' := g') hcont (fun r hr => ?_) (fun r hr => ?_)
        · have hsub1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
            ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
          have hsub2 : HasDerivAt (fun u : ℝ => s - u) (-1) r :=
            ((hasDerivAt_const r s).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
          have h1 := hsub1.rpow_const (p := p) (Or.inl (by linarith [hr.2]))
          have h2 := hsub2.rpow_const (p := p) (Or.inl (by linarith [hr.2]))
          refine (h1.sub h2).congr_deriv ?_
          dsimp [g']; ring
        · have hrp : (s - r) ^ (p - 1) ≤ (1 - r) ^ (p - 1) :=
            Real.rpow_le_rpow (by linarith [hr.2]) (by linarith [hs.2]) (by linarith)
          dsimp [g']; nlinarith
      have hge := hanti ⟨ht.1, ht1y.le⟩ ⟨by linarith, le_rfl⟩ ht1y.le
      have htri := major_triangle hp2 hhM (t := 1 - yStar p) (s := s) le_rfl hs1y.le hs.2
      have hphi_1y : phi p (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
        unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring]
      have hphi_t : phi p t = (1 - t) ^ p - MVal p / 2 := by
        unfold phi; rw [if_pos ht1y.le]
      dsimp [g] at hge
      rw [show 1 - (1 - yStar p) = yStar p by ring] at hge
      rw [hphi_1y] at htri
      rw [hphi_t]
      linarith

private lemma solve_H2 : OMA.R_mo_385193_R1.H2 := by
  intro p hp0 hex
  have hp2 : 2 < p := by linarith
  have hhM : hVal p < MVal p := hVal_lt_MVal hp2 hex
  have hy_mem : yStar p ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨by linarith [yStar_gt_7_10 hp2], (yStar_lt_one hp2).le⟩
  refine ⟨yStar p, hy_mem, phi p, ?_, ?_⟩
  · intro s hs t ht
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact major_le hp2 hhM ht hs hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), add_comm]
      exact major_le hp2 hhM hs ht hst
  · intro t ht
    rw [budget_eq hp2 hhM ht]
    exact le_max_of_le_left (le_max_right _ _)

end

end MO385193H2

theorem h2_proof : OMA.R_mo_385193_R1.H2 := MO385193H2.solve_H2
end Wrap2

theorem OMA.solution : type_of% @OMA.S_mo_385193.main :=
  OMA.R_mo_385193_R1.main Wrap1.h1_proof Wrap2.h2_proof
