import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R2

/-!
# A restriction on the positions of fractional coefficients in binary products

In a normalized counterexample, let r be the first exponent with a fractional
coefficient. It is the same exponent in both factors; their coefficients sum
to one. The analogous assertion at the high end follows by reversing both
polynomials. If neither factor has an additional interior fractional exponent
in the window (r, 2r], the convolution at 2r forces the smaller terminal
fraction to be strictly smaller than the smaller initial fraction. Repeating
this argument in reverse gives a contradiction if the reverse windows are
also empty. In particular, two factors with at most two fractional coefficients
each are fair, even when their degrees and numbers of unit coefficients are
unbounded. One consequence is the case of two factors with four terms each.

The first fractional pair is also described in E. Hasanbegović, Structural
Results on the Unfair 0-1 Polynomial Conjecture, arXiv:2611.14596 (2026).
The three remaining hypotheses distinguish the numbers of fractional
coefficients after orienting the extra interior index toward the low end.
-/

open Polynomial Mathoverflow339137
open scoped Polynomial

namespace Collision

lemma mem_bad_iff {P : ℝ[X]} {i : ℕ} :
    i ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) ↔ P.coeff i ≠ 0 ∧ P.coeff i ≠ 1 := by
  simp [Polynomial.mem_support_iff]

lemma le_degree_of_mem_bad {P : ℝ[X]} {i : ℕ} (hi : i ∈ (P.support.filter (fun i => P.coeff i ≠ 1))) : i ≤ P.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (mem_bad_iff.mp hi).1

lemma bad_reverse (P : ℝ[X]) : (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)) = (P.support.filter (fun i => P.coeff i ≠ 1)).map (Polynomial.revAt P.natDegree) := by
  ext i
  rw [Finset.mem_map, mem_bad_iff, Polynomial.coeff_reverse]
  constructor
  · intro h
    exact ⟨_, mem_bad_iff.mpr h, Polynomial.revAt_invol⟩
  · rintro ⟨k, hk, rfl⟩
    simpa only [Polynomial.revAt_invol] using mem_bad_iff.mp hk

lemma bad_card_reverse (P : ℝ[X]) : (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).card = (P.support.filter (fun i => P.coeff i ≠ 1)).card := by
  rw [bad_reverse, Finset.card_map]

lemma bad_reverse_nonempty {P : ℝ[X]} (h : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) : (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).Nonempty := by
  rw [bad_reverse]
  exact Finset.map_nonempty.mpr h

lemma reverse_coeff_at_mirror {P : ℝ[X]} {k : ℕ} (hk : k ≤ P.natDegree) :
    P.reverse.coeff (P.natDegree - k) = P.coeff k := by
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _)]
  congr 1
  omega

lemma reverse_min_bad {P : ℝ[X]} (h : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) :
    (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).min' (bad_reverse_nonempty h) = P.natDegree - (P.support.filter (fun i => P.coeff i ≠ 1)).max' h := by
  let k := (P.support.filter (fun i => P.coeff i ≠ 1)).max' h
  have hk : k ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := Finset.max'_mem _ _
  have hkdeg := le_degree_of_mem_bad hk
  have hrev : P.natDegree - k ∈ (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)) := by
    rw [mem_bad_iff, reverse_coeff_at_mirror hkdeg]
    exact mem_bad_iff.mp hk
  apply le_antisymm (Finset.min'_le _ _ hrev)
  let t := (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).min' (bad_reverse_nonempty h)
  have ht : t ∈ (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)) := Finset.min'_mem _ _
  rw [bad_reverse, Finset.mem_map] at ht
  obtain ⟨i, hi, hit⟩ := ht
  rw [Polynomial.revAt_le (le_degree_of_mem_bad hi)] at hit
  change P.natDegree - k ≤ t
  have hik : i ≤ k := Finset.le_max' _ _ hi
  omega

lemma reverse_min_bad_coeff {P : ℝ[X]} (h : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) :
    P.reverse.coeff ((P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).min' (bad_reverse_nonempty h)) = P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).max' h) := by
  rw [reverse_min_bad]
  exact reverse_coeff_at_mirror (le_degree_of_mem_bad (Finset.max'_mem _ _))

lemma reverse_max_bad {P : ℝ[X]} (h : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) :
    (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).max' (bad_reverse_nonempty h) = P.natDegree - (P.support.filter (fun i => P.coeff i ≠ 1)).min' h := by
  let k := (P.support.filter (fun i => P.coeff i ≠ 1)).min' h
  have hk : k ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := Finset.min'_mem _ _
  have hkdeg := le_degree_of_mem_bad hk
  have hrev : P.natDegree - k ∈ (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)) := by
    rw [mem_bad_iff, reverse_coeff_at_mirror hkdeg]
    exact mem_bad_iff.mp hk
  apply le_antisymm _ (Finset.le_max' _ _ hrev)
  let t := (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).max' (bad_reverse_nonempty h)
  have ht : t ∈ (P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)) := Finset.max'_mem _ _
  rw [bad_reverse, Finset.mem_map] at ht
  obtain ⟨i, hi, hit⟩ := ht
  rw [Polynomial.revAt_le (le_degree_of_mem_bad hi)] at hit
  change t ≤ P.natDegree - k
  have hki : k ≤ i := Finset.min'_le _ _ hi
  omega

lemma reverse_max_bad_coeff {P : ℝ[X]} (h : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) :
    P.reverse.coeff ((P.reverse.support.filter (fun i => P.reverse.coeff i ≠ 1)).max' (bad_reverse_nonempty h)) = P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).min' h) := by
  rw [reverse_max_bad]
  exact reverse_coeff_at_mirror (le_degree_of_mem_bad (Finset.min'_mem _ _))

lemma reverse_normalized {P : ℝ[X]} (monic : P.Monic) (constant : P.coeff 0 = 1)
    (nonneg : ∀ i, 0 ≤ P.coeff i) :
    P.reverse.Monic ∧ P.reverse.coeff 0 = 1 ∧ P.reverse.natDegree = P.natDegree ∧
      ∀ i, 0 ≤ P.reverse.coeff i := by
  have trailing : P.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [constant]; norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change P.reverse.leadingCoeff = 1
    rw [Polynomial.reverse_leadingCoeff]
    change P.coeff P.natTrailingDegree = 1
    rwa [trailing]
  · rw [Polynomial.coeff_zero_reverse]
    exact monic.leadingCoeff
  · rw [Polynomial.reverse_natDegree, trailing, Nat.sub_zero]
  · intro i
    rw [Polynomial.coeff_reverse]
    exact nonneg _

lemma reverse_binary {P : ℝ[X]} (h : IsZeroOne P) : IsZeroOne P.reverse := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
  have hi' : P.coeff (Polynomial.revAt P.natDegree i) ≠ 0 := by
    simpa only [Polynomial.coeff_reverse] using Polynomial.mem_support_iff.mp hi
  rw [Polynomial.coeff_reverse]
  exact h (Polynomial.mem_coeffs_iff.mpr ⟨_, Polynomial.mem_support_iff.mpr hi', rfl⟩)

lemma reverse_product_binary {P Q : ℝ[X]} (h : IsZeroOne (P * Q)) :
    IsZeroOne (P.reverse * Q.reverse) := by
  rw [← Polynomial.reverse_mul_of_domain]
  exact reverse_binary h

end Collision

open Polynomial

namespace Collision

theorem digits_iff (P : ℝ[X]) : Mathoverflow339137.IsZeroOne P ↔
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
  constructor
  · intro h i
    by_cases hz : P.coeff i = 0
    · exact Or.inl hz
    · exact Or.inr (Finset.mem_singleton.mp (h (coeff_mem_coeffs hz)))
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp ha
    exact Finset.mem_singleton.mpr ((h i).resolve_left (mem_support_iff.mp hi))

theorem first_pair {P Q : ℝ[X]} (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (prod : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1)
    (ex : ∃ i, (P.coeff i ≠ 0 ∧ P.coeff i ≠ 1) ∨
      (Q.coeff i ≠ 0 ∧ Q.coeff i ≠ 1)) :
    ∃ r, (∀ i < r, (P.coeff i = 0 ∨ P.coeff i = 1) ∧
        (Q.coeff i = 0 ∨ Q.coeff i = 1)) ∧
      0 < P.coeff r ∧ 0 < Q.coeff r ∧ P.coeff r + Q.coeff r = 1 := by
  classical
  let r := Nat.find ex
  have bad := Nat.find_spec ex
  change (P.coeff r ≠ 0 ∧ P.coeff r ≠ 1) ∨ (Q.coeff r ≠ 0 ∧ Q.coeff r ≠ 1) at bad
  have below (i : ℕ) (hi : i < r) :
      (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1) := by
    have h := Nat.find_min ex hi
    tauto
  have hr : 0 < r := by
    by_contra! h
    have e : r = 0 := by omega
    simp [e, p0, q0] at bad
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let mid (i : ℕ) := P.coeff (i+1) * Q.coeff (r-(i+1))
  have integral (i : ℕ) (hi : i ∈ Finset.range k) : mid i = 0 ∨ mid i = 1 := by
    have ik := Finset.mem_range.mp hi
    rcases (below (i+1) (by omega)).1 with h | h <;>
      rcases (below (r-(i+1)) (by omega)).2 with h' | h' <;> simp [mid,h,h']
  have eqsum : (P*Q).coeff r = P.coeff r + Q.coeff r + ∑ i ∈ Finset.range k, mid i := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    conv_lhs => congr; · rw [hk, Finset.sum_range_succ']
    simp [mid, p0, q0, hk, add_comm, add_assoc]
  have midNat : ∃ v : ℕ, ∑ i ∈ Finset.range k, mid i = (v : ℝ) := by
    refine ⟨((Finset.range k).filter (fun i => mid i = 1)).card, ?_⟩
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i hi
    rcases integral i hi with h | h <;> simp [h]
  obtain ⟨v, hv⟩ := midNat
  rw [hv] at eqsum
  have pnon := pn r
  have qnon := qn r
  have psum : 0 < P.coeff r + Q.coeff r := by
    rcases bad with h | h <;> rcases h with ⟨h,_⟩ <;> rcases lt_or_eq_of_le pnon with hp | hp <;> rcases lt_or_eq_of_le qnon with hq | hq <;> first | linarith | tauto
  rcases prod r with hzero | hone
  · have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    linarith
  · have v0 : v = 0 := by
      by_contra h
      have hv1 : 1 ≤ v := by omega
      have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
      linarith
    simp [v0] at eqsum
    have one : P.coeff r + Q.coeff r = 1 := by linarith
    refine ⟨r, below, ?_, ?_, one⟩
    · rcases lt_or_eq_of_le pnon with h | h
      · exact h
      · have : Q.coeff r = 1 := by linarith
        tauto
    · rcases lt_or_eq_of_le qnon with h | h
      · exact h
      · have : P.coeff r = 1 := by linarith
        tauto

end Collision

open Finset Polynomial
open scoped Polynomial

namespace Collision

private theorem sparse_value {ι : Type*} [DecidableEq ι] {S : Finset ι} {f : ι → ℝ}
    {w : ℝ} (hw : ∀ x ∈ S, f x ≠ 0 → f x = w)
    (hu : ∀ x ∈ S, ∀ y ∈ S, f x ≠ 0 → f y ≠ 0 → x = y) :
    (∑ x ∈ S, f x) = 0 ∨ (∑ x ∈ S, f x) = w := by
  by_cases h : ∃ x ∈ S, f x ≠ 0
  · obtain ⟨x, hx, hpos⟩ := h
    right
    rw [sum_eq_single_of_mem x hx]
    · exact hw x hx hpos
    · intro y hy hne
      by_contra hnonzero
      exact hne (hu y hy x hx hnonzero hpos)
  · left
    exact sum_eq_zero (fun x hx => by by_contra hn; exact h ⟨x, hx, hn⟩)

theorem middle_window_drop {P Q : ℝ[X]} {r s t : ℕ} (hrs : r ≤ s) (hrt : r ≤ t)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hp01 : ∀ i, i ≤ r+r → i ≠ r → i ≠ s → P.coeff i = 0 ∨ P.coeff i = 1)
    (hq01 : ∀ i, i ≤ r+r → i ≠ r → i ≠ t → Q.coeff i = 0 ∨ Q.coeff i = 1)
    (hrP : 0 < P.coeff r) (hrQ : 0 < Q.coeff r)
    (hhead : P.coeff r + Q.coeff r = 1) (htail : P.coeff s + Q.coeff t = 1)
    (hbin : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) :
    min (P.coeff s) (Q.coeff t) < min (P.coeff r) (Q.coeff r) := by
  classical
  let D := antidiagonal (r+r)
  let E := D.erase (r,r)
  let f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2
  have hnn (x : ℕ × ℕ) : 0 ≤ f x := mul_nonneg (hp _) (hq _)
  have hmid : (r,r) ∈ D := mem_antidiagonal.mpr rfl
  have hprod : (∑ x ∈ D, f x) = (P*Q).coeff (r+r) := (coeff_mul _ _ _).symm
  have hrest : (∑ x ∈ E, f x) + P.coeff r * Q.coeff r = (P*Q).coeff (r+r) :=
    (sum_erase_add _ _ hmid).trans hprod
  have hpos := mul_pos hrP hrQ
  have hsum_nonneg : 0 ≤ ∑ x ∈ E, f x := sum_nonneg (fun x _ => hnn x)
  have hone : (P*Q).coeff (r+r) = 1 := by rcases hbin (r+r) with h | h <;> linarith
  have hsmall (x) (hx : x ∈ E) : f x < 1 := by
    have := single_le_sum (s := E) (f := f) (fun y _ => hnn y) hx
    linarith
  have hindex (x : ℕ × ℕ) (hx : x ∈ E) : x.1 + x.2 = r+r ∧ x.1 ≠ r := by
    obtain ⟨hne, hD⟩ := mem_erase.mp hx
    have he := mem_antidiagonal.mp hD
    refine ⟨he, ?_⟩
    intro heq
    exact hne (Prod.ext heq (by change x.2 = r; omega))
  let L := E.filter (fun x => x.1 < r)
  let U := E.filter (fun x => ¬ x.1 < r)
  have hsplit : (∑ x ∈ L, f x) + (∑ x ∈ U, f x) = ∑ x ∈ E, f x :=
    sum_filter_add_sum_filter_not _ _ _
  have hL (x : ℕ × ℕ) (hLx : x ∈ L) (hn : f x ≠ 0) :
      x.2 = t ∧ f x = Q.coeff t := by
    obtain ⟨hx, hl⟩ := mem_filter.mp hLx
    have he := (hindex x hx).1
    have hus := hsmall x hx
    rcases hp01 x.1 (by omega) (by omega) (by omega) with hz | ho
    · simp [f, hz] at hn
    · have ht : x.2 = t := by
        by_contra hne
        rcases hq01 x.2 (by omega) (by omega) hne with hz | ho'
        · simp [f, hz] at hn
        · simp [f, ho, ho'] at hus
      exact ⟨ht, by simp [f, ho, ht]⟩
  have hU (x : ℕ × ℕ) (hUx : x ∈ U) (hn : f x ≠ 0) :
      x.1 = s ∧ f x = P.coeff s := by
    obtain ⟨hx, hu⟩ := mem_filter.mp hUx
    obtain ⟨he, hne⟩ := hindex x hx
    have hus := hsmall x hx
    rcases hq01 x.2 (by omega) (by omega) (by omega) with hz | ho
    · simp [f, hz] at hn
    · have hs : x.1 = s := by
        by_contra hne'
        rcases hp01 x.1 (by omega) hne hne' with hz | ho'
        · simp [f, hz] at hn
        · simp [f, ho, ho'] at hus
      exact ⟨hs, by simp [f, ho, hs]⟩
  have low := sparse_value (S := L) (f := f) (w := Q.coeff t)
    (fun x hx hn => (hL x hx hn).2) (by
      intro x hx y hy hnx hny
      have ex := (hindex x (mem_filter.mp hx).1).1
      have ey := (hindex y (mem_filter.mp hy).1).1
      have hxy : x.2 = y.2 := (hL x hx hnx).1.trans (hL y hy hny).1.symm
      exact Prod.ext (by omega) hxy)
  have high := sparse_value (S := U) (f := f) (w := P.coeff s)
    (fun x hx hn => (hU x hx hn).2) (by
      intro x hx y hy hnx hny
      have ex := (hindex x (mem_filter.mp hx).1).1
      have ey := (hindex y (mem_filter.mp hy).1).1
      have hxy : x.1 = y.1 := (hU x hx hnx).1.trans (hU y hy hny).1.symm
      exact Prod.ext hxy (by omega))
  have hPlt : P.coeff r * Q.coeff r < P.coeff r := by
    exact mul_lt_of_lt_one_right hrP (by linarith)
  have hQlt : P.coeff r * Q.coeff r < Q.coeff r := by
    exact (mul_comm _ _).trans_lt (mul_lt_of_lt_one_right hrQ (by linarith))
  have htt : P.coeff r * Q.coeff r < min (P.coeff r) (Q.coeff r) := lt_min hPlt hQlt
  apply lt_of_le_of_lt _ htt
  rcases low with hl | hl <;> rcases high with hu | hu
  · have := hp r
    exfalso
    linarith
  · apply (min_le_right _ _).trans
    linarith
  · apply (min_le_left _ _).trans
    linarith
  · exfalso
    linarith

theorem middle_drop {P Q : ℝ[X]} {r s t : ℕ} (hrs : r ≤ s) (hrt : r ≤ t)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hp01 : ∀ i, i ≠ r → i ≠ s → P.coeff i = 0 ∨ P.coeff i = 1)
    (hq01 : ∀ i, i ≠ r → i ≠ t → Q.coeff i = 0 ∨ Q.coeff i = 1)
    (hrP : 0 < P.coeff r) (hrQ : 0 < Q.coeff r)
    (hhead : P.coeff r + Q.coeff r = 1) (htail : P.coeff s + Q.coeff t = 1)
    (hbin : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) :
    min (P.coeff s) (Q.coeff t) < min (P.coeff r) (Q.coeff r)  :=
  middle_window_drop hrs hrt hp hq (fun i _ => hp01 i) (fun i _ => hq01 i)
    hrP hrQ hhead htail hbin

end Collision

namespace Collision

open Polynomial Mathoverflow339137

private theorem min_bad_eq {P : ℝ[X]} {r : ℕ}
    (hr : r ∈ (P.support.filter (fun i => P.coeff i ≠ 1))) (h : ∀ i < r, P.coeff i = 0 ∨ P.coeff i = 1) :
    (P.support.filter (fun i => P.coeff i ≠ 1)).min' ⟨r,hr⟩ = r := by
  apply le_antisymm (Finset.min'_le _ _ hr)
  by_contra! lt
  have b := mem_bad_iff.mp (Finset.min'_mem (P.support.filter (fun i => P.coeff i ≠ 1)) ⟨r,hr⟩)
  have good := h _ lt
  tauto

private theorem first_min_pair {P Q : ℝ[X]} (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (binary : IsZeroOne (P*Q)) (pne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) (qne : (Q.support.filter (fun i => Q.coeff i ≠ 1)).Nonempty) :
    (P.support.filter (fun i => P.coeff i ≠ 1)).min' pne = (Q.support.filter (fun i => Q.coeff i ≠ 1)).min' qne ∧
    0 < P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).min' pne) ∧ 0 < Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).min' qne) ∧
    P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).min' pne) + Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).min' qne) = 1 := by
  obtain ⟨i, hi⟩ := pne
  obtain ⟨r, below, pr, qr, add⟩ := first_pair p0 q0 pn qn ((digits_iff _).mp binary)
    ⟨i, Or.inl (mem_bad_iff.mp hi)⟩
  have rp : r ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := mem_bad_iff.mpr ⟨ne_of_gt pr, by linarith⟩
  have rq : r ∈ (Q.support.filter (fun i => Q.coeff i ≠ 1)) := mem_bad_iff.mpr ⟨ne_of_gt qr, by linarith⟩
  rw [min_bad_eq rp (fun j hj => (below j hj).1), min_bad_eq rq (fun j hj => (below j hj).2)]
  exact ⟨rfl, pr, qr, add⟩

private theorem outside_extremes {P : ℝ[X]} (hne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty)
    (hc : (P.support.filter (fun i => P.coeff i ≠ 1)).card ≤ 2) (i : ℕ) (hlo : i ≠ (P.support.filter (fun i => P.coeff i ≠ 1)).min' hne)
    (hhi : i ≠ (P.support.filter (fun i => P.coeff i ≠ 1)).max' hne) : P.coeff i = 0 ∨ P.coeff i = 1 := by
  classical
  by_contra! h
  have hi := mem_bad_iff.mpr h
  let a := (P.support.filter (fun i => P.coeff i ≠ 1)).min' hne
  let b := (P.support.filter (fun i => P.coeff i ≠ 1)).max' hne
  have ha : a ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := Finset.min'_mem _ _
  have hb : b ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := Finset.max'_mem _ _
  have ai : a < i := lt_of_le_of_ne (Finset.min'_le _ _ hi) (Ne.symm hlo)
  have ib : i < b := lt_of_le_of_ne (Finset.le_max' _ _ hi) hhi
  have sub : ({a, i, b} : Finset ℕ) ⊆ (P.support.filter (fun i => P.coeff i ≠ 1)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  have three : ({a,i,b} : Finset ℕ).card = 3 := by
    simp [Finset.card_insert_of_notMem, ne_of_lt ai, ne_of_lt ib, ne_of_lt (ai.trans ib)]
  rw [three] at card
  exact (by decide : ¬ (3 ≤ 2)) (card.trans hc)

private theorem drop_extremes {P Q : ℝ[X]} (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i) (prod : IsZeroOne (P*Q))
    (pc : (P.support.filter (fun i => P.coeff i ≠ 1)).card ≤ 2) (qc : (Q.support.filter (fun i => Q.coeff i ≠ 1)).card ≤ 2)
    (pne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) (qne : (Q.support.filter (fun i => Q.coeff i ≠ 1)).Nonempty)
    (tailSum : P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).max' pne) + Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).max' qne) = 1) :
    min (P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).max' pne)) (Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).max' qne)) <
      min (P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).min' pne)) (Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).min' qne)) := by
  obtain ⟨eqMin, pl, ql, headSum⟩ := first_min_pair p0 q0 pn qn prod pne qne
  have qoutside := outside_extremes qne qc
  have qbounds := Finset.min'_le_max' (Q.support.filter (fun i => Q.coeff i ≠ 1)) qne
  rw [← eqMin] at ql headSum qoutside qbounds ⊢
  exact middle_drop (Finset.min'_le_max' _ _) qbounds pn qn (outside_extremes pne pc)
    qoutside pl ql headSum tailSum ((digits_iff _).mp prod)

theorem fair_of_two_bad_each {P Q : ℝ[X]} (pm : P.Monic) (qm : Q.Monic)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (pc : (P.support.filter (fun i => P.coeff i ≠ 1)).card ≤ 2) (qc : (Q.support.filter (fun i => Q.coeff i ≠ 1)).card ≤ 2) (prod : IsZeroOne (P*Q)) :
    IsZeroOne P ∧ IsZeroOne Q := by
  classical
  by_contra h
  rw [digits_iff, digits_iff] at h
  have ex : ∃ i, (P.coeff i ≠ 0 ∧ P.coeff i ≠ 1) ∨
      (Q.coeff i ≠ 0 ∧ Q.coeff i ≠ 1) := by
    by_contra! no
    apply h
    constructor <;> intro i <;> specialize no i <;> tauto
  obtain ⟨r, _, pr, qr, ha⟩ := first_pair p0 q0 pn qn ((digits_iff _).mp prod) ex
  have pne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty := ⟨r, mem_bad_iff.mpr ⟨ne_of_gt pr, by linarith⟩⟩
  have qne : (Q.support.filter (fun i => Q.coeff i ≠ 1)).Nonempty := ⟨r, mem_bad_iff.mpr ⟨ne_of_gt qr, by linarith⟩⟩
  obtain ⟨_, pr0, _, prn⟩ := reverse_normalized pm p0 pn
  obtain ⟨_, qr0, _, qrn⟩ := reverse_normalized qm q0 qn
  have rr := reverse_product_binary prod
  have pp := bad_reverse_nonempty pne
  have qq := bad_reverse_nonempty qne
  have tailSum := (first_min_pair pr0 qr0 prn qrn rr pp qq).2.2.2
  rw [reverse_min_bad_coeff pne, reverse_min_bad_coeff qne] at tailSum
  have headSum := (first_min_pair p0 q0 pn qn prod pne qne).2.2.2
  have down := drop_extremes p0 q0 pn qn prod pc qc pne qne tailSum
  have back := drop_extremes pr0 qr0 prn qrn rr (by simpa only [bad_card_reverse] using pc)
    (by simpa only [bad_card_reverse] using qc) pp qq
    (by rw [reverse_max_bad_coeff pne, reverse_max_bad_coeff qne]; exact headSum)
  rw [reverse_max_bad_coeff pne, reverse_max_bad_coeff qne,
    reverse_min_bad_coeff pne, reverse_min_bad_coeff qne] at back
  exact (lt_asymm down back)

end Collision

open Polynomial
open scoped Polynomial

namespace Collision

theorem normalized_bad_card_le_two {P : ℝ[X]} (p : P.Monic)
    (p0 : P.coeff 0 = 1) (h : P.support.card ≤ 4) : (P.support.filter (fun i => P.coeff i ≠ 1)).card ≤ 2 := by
  classical
  have h0 : 0 ∈ P.support := Polynomial.mem_support_iff.mpr (by simp [p0])
  have hm : P.natDegree ∈ P.support := Polynomial.mem_support_iff.mpr
    (by rw [p.coeff_natDegree]; norm_num)
  by_cases hd : P.natDegree = 0
  · have hempty : (P.support.filter (fun i => P.coeff i ≠ 1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hi0 := le_degree_of_mem_bad hi
      have he : i = 0 := by omega
      exact (mem_bad_iff.mp hi).2 (he ▸ p0)
    simp [hempty]
  · have incl : (P.support.filter (fun i => P.coeff i ≠ 1)) ⊆ (P.support.erase 0).erase P.natDegree := by
      intro i hi
      obtain ⟨hn0,hn1⟩ := mem_bad_iff.mp hi
      apply Finset.mem_erase.mpr
      refine ⟨fun him => hn1 (him ▸ p.coeff_natDegree), Finset.mem_erase.mpr
        ⟨fun hi0 => hn1 (hi0 ▸ p0), Polynomial.mem_support_iff.mpr hn0⟩⟩
    have le := Finset.card_le_card incl
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hd, hm⟩),
      Finset.card_erase_of_mem h0] at le
    omega

/-- Every normalized binary product of two polynomials with at most four terms is fair. -/
theorem fair_of_four_terms {P Q : ℝ[X]} (pm : P.Monic) (qm : Q.Monic)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (pc : P.support.card ≤ 4) (qc : Q.support.card ≤ 4)
    (prod : Mathoverflow339137.IsZeroOne (P * Q)) :
    Mathoverflow339137.IsZeroOne P ∧ Mathoverflow339137.IsZeroOne Q :=
  fair_of_two_bad_each pm qm p0 q0 pn qn (normalized_bad_card_le_two pm p0 pc)
    (normalized_bad_card_le_two qm q0 qc) prod

end Collision

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1

open Polynomial Mathoverflow339137 Collision
open scoped Polynomial

/-- Three nonbinary coefficients on the window side and at most two on the other side. -/
def H1 : Prop :=
  ∀ (P Q : ℝ[X]), P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne (P*Q) →
    let A := P.support.filter (fun n => P.coeff n ≠ 1)
    let B := Q.support.filter (fun n => Q.coeff n ≠ 1)
    ∀ r i s, r ∈ A → i ∈ A → s ∈ A → (∀ k ∈ A, r ≤ k ∧ k ≤ s) →
      r < i → i ≤ r+r → i < s → A.card = 3 → B.card ≤ 2 → False

/-- At least four nonbinary coefficients on the window side and at most two on the other side. -/
def H2 : Prop :=
  ∀ (P Q : ℝ[X]), P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne (P*Q) →
    let A := P.support.filter (fun n => P.coeff n ≠ 1)
    let B := Q.support.filter (fun n => Q.coeff n ≠ 1)
    ∀ r i s, r ∈ A → i ∈ A → s ∈ A → (∀ k ∈ A, r ≤ k ∧ k ≤ s) →
      r < i → i ≤ r+r → i < s → 4 ≤ A.card → B.card ≤ 2 → False

/-- Both factors have at least three nonbinary coefficients. -/
def H3 : Prop :=
  ∀ (P Q : ℝ[X]), P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne (P*Q) →
    let A := P.support.filter (fun n => P.coeff n ≠ 1)
    let B := Q.support.filter (fun n => Q.coeff n ≠ 1)
    ∀ r i s, r ∈ A → i ∈ A → s ∈ A → (∀ k ∈ A, r ≤ k ∧ k ≤ s) →
      r < i → i ≤ r+r → i < s → 3 ≤ A.card → 3 ≤ B.card → False

theorem reverse_support_card (P : ℝ[X]) : P.reverse.support.card = P.support.card := by
  rw [Polynomial.reverse, Polynomial.reflect_support]
  exact Finset.card_image_of_injective _ (Polynomial.revAt P.natDegree).injective

private theorem no_window_interior (one : H1) (two : H2) (three : H3)
    {P Q : ℝ[X]} (pm : P.Monic) (qm : Q.Monic) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (pc : 4 ≤ P.support.card) (qc : 4 ≤ Q.support.card) (binary : IsZeroOne (P*Q))
    (hne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) (i : ℕ)
    (win : i ≤ (P.support.filter (fun i => P.coeff i ≠ 1)).min' hne + (P.support.filter (fun i => P.coeff i ≠ 1)).min' hne)
    (nmin : i ≠ (P.support.filter (fun i => P.coeff i ≠ 1)).min' hne) (nmax : i ≠ (P.support.filter (fun i => P.coeff i ≠ 1)).max' hne) :
    P.coeff i = 0 ∨ P.coeff i = 1 := by
  classical
  by_contra! frac
  have hi : i ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := mem_bad_iff.mpr frac
  let r := (P.support.filter (fun i => P.coeff i ≠ 1)).min' hne
  let s := (P.support.filter (fun i => P.coeff i ≠ 1)).max' hne
  have hr : r ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := Finset.min'_mem _ _
  have hs : s ∈ (P.support.filter (fun i => P.coeff i ≠ 1)) := Finset.max'_mem _ _
  have extrema (k : ℕ) (hk : k ∈ (P.support.filter (fun i => P.coeff i ≠ 1))) : r ≤ k ∧ k ≤ s :=
    ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
  have lo : r < i := lt_of_le_of_ne (extrema i hi).1 (Ne.symm nmin)
  have up : i < s := lt_of_le_of_ne (extrema i hi).2 nmax
  have incl : ({r,i,s} : Finset ℕ) ⊆ (P.support.filter (fun i => P.coeff i ≠ 1)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  have lower := Finset.card_le_card incl
  have size : 3 ≤ (P.support.filter (fun i => P.coeff i ≠ 1)).card := by
    simpa [Finset.card_insert_of_notMem, ne_of_lt lo, ne_of_lt up, ne_of_lt (lo.trans up)] using lower
  by_cases small : (Q.support.filter (fun i => Q.coeff i ≠ 1)).card ≤ 2
  · by_cases exactly : (P.support.filter (fun i => P.coeff i ≠ 1)).card = 3
    · exact one P Q pm qm p0 q0 pn qn pc qc binary r i s hr hi hs extrema lo win up exactly small
    · exact two P Q pm qm p0 q0 pn qn pc qc binary r i s hr hi hs extrema lo win up
        (show 4 ≤ (P.support.filter (fun i => P.coeff i ≠ 1)).card by omega) small
  · exact three P Q pm qm p0 q0 pn qn pc qc binary r i s hr hi hs extrema lo win up size
      (show 3 ≤ (Q.support.filter (fun i => Q.coeff i ≠ 1)).card by omega)

private theorem descent_from_windows (one : H1) (two : H2) (three : H3)
    {P Q : ℝ[X]} (pm : P.Monic) (qm : Q.Monic) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (pc : 4 ≤ P.support.card) (qc : 4 ≤ Q.support.card) (binary : IsZeroOne (P*Q))
    (pne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty) (qne : (Q.support.filter (fun i => Q.coeff i ≠ 1)).Nonempty)
    (tail : P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).max' pne) + Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).max' qne) = 1) :
    min (P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).max' pne)) (Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).max' qne)) <
      min (P.coeff ((P.support.filter (fun i => P.coeff i ≠ 1)).min' pne)) (Q.coeff ((Q.support.filter (fun i => Q.coeff i ≠ 1)).min' qne)) := by
  obtain ⟨eqMin, posP, posQ, headSum⟩ := Collision.first_min_pair p0 q0 pn qn binary pne qne
  have left := no_window_interior one two three pm qm p0 q0 pn qn pc qc binary pne
  have right := no_window_interior one two three qm pm q0 p0 qn pn qc pc
    (show IsZeroOne (Q*P) by rwa [mul_comm]) qne
  have qbounds := Finset.min'_le_max' (Q.support.filter (fun i => Q.coeff i ≠ 1)) qne
  rw [← eqMin] at right posQ headSum qbounds ⊢
  exact middle_window_drop (Finset.min'_le_max' _ _) qbounds pn qn left right
    posP posQ headSum tail ((digits_iff _).mp binary)

/-- In a counterexample, swapping the factors and reversing both if necessary produces
an interior nonbinary exponent between the first nonbinary index and its double. -/
theorem main : H1 → H2 → H3 → OMA.R_Mathoverflow339137_mathoverflow_339137_R2.H2 := by
  classical
  intro one two three P Q pm qm p0 q0 pn qn pc qc binary
  by_contra failure
  rw [digits_iff, digits_iff] at failure
  have ex : ∃ i, (P.coeff i ≠ 0 ∧ P.coeff i ≠ 1) ∨
      (Q.coeff i ≠ 0 ∧ Q.coeff i ≠ 1) := by
    by_contra! no
    apply failure
    constructor <;> intro i <;> specialize no i <;> tauto
  obtain ⟨r, _, pr, qr, ha⟩ := first_pair p0 q0 pn qn ((digits_iff _).mp binary) ex
  have pne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty := ⟨r, mem_bad_iff.mpr ⟨ne_of_gt pr, by linarith⟩⟩
  have qne : (Q.support.filter (fun i => Q.coeff i ≠ 1)).Nonempty := ⟨r, mem_bad_iff.mpr ⟨ne_of_gt qr, by linarith⟩⟩
  obtain ⟨mpr, pr0, _, prn⟩ := reverse_normalized pm p0 pn
  obtain ⟨mqr, qr0, _, qrn⟩ := reverse_normalized qm q0 qn
  have rr := reverse_product_binary binary
  have pp := bad_reverse_nonempty pne
  have qq := bad_reverse_nonempty qne
  have tail := (Collision.first_min_pair pr0 qr0 prn qrn rr pp qq).2.2.2
  rw [reverse_min_bad_coeff pne, reverse_min_bad_coeff qne] at tail
  have headSum := (Collision.first_min_pair p0 q0 pn qn binary pne qne).2.2.2
  have down := descent_from_windows one two three pm qm p0 q0 pn qn pc qc binary pne qne tail
  have back := descent_from_windows one two three mpr mqr pr0 qr0 prn qrn
    (by simpa only [reverse_support_card] using pc) (by simpa only [reverse_support_card] using qc)
    rr pp qq (by rw [reverse_max_bad_coeff pne, reverse_max_bad_coeff qne]; exact headSum)
  rw [reverse_max_bad_coeff pne, reverse_max_bad_coeff qne,
    reverse_min_bad_coeff pne, reverse_min_bad_coeff qne] at back
  exact lt_asymm down back

end OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1
