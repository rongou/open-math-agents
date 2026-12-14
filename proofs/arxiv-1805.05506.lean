-- SPDX-License-Identifier: Apache-2.0
-- Upstream statement: @faddat, commit 00394c20acaf36ca8eac33c7e20d10a745a0422c.
-- Proof adapted from lefttosolve2/open-math-agents PR #181103 by @xor2k, Apache-2.0.

import OMAStatements.S_arxiv_1805_05506

/-!
The asymptotic directed-cut bound of Folz and Tyomkyn (arXiv:2610.21381,
Theorem 1.2). The proof combines a balanced partition of the large-degree vertices
with random orientations of small induced stars.
-/

namespace OMA.JudiciousCut
open Finset
open scoped BigOperators Classical ENNReal

noncomputable section

variable {V : Type*}

private def edges (D : V → V → Prop) (s t : Finset V) : Finset (V × V) :=
  (s ×ˢ t).filter fun e => D e.1 e.2

private def count (D : V → V → Prop) (s t : Finset V) : ℝ := (edges D s t).card

private lemma mem_edges {D : V → V → Prop} {s t : Finset V} {e : V × V} :
    e ∈ edges D s t ↔ e.1 ∈ s ∧ e.2 ∈ t ∧ D e.1 e.2 := by
  simp [edges, and_assoc]

private lemma count_eq_arcsBetween {n : ℕ} (D : Fin n → Fin n → Prop)
    (s t : Finset (Fin n)) :
    count D s t = (S_arxiv_1805_05506.arcsBetween D (s : Set (Fin n)) (t : Set (Fin n)) : ℝ) := by
  classical
  unfold count S_arxiv_1805_05506.arcsBetween
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_edges]

private lemma count_sum (D : V → V → Prop) (s t : Finset V) :
    count D s t = ∑ u ∈ s, ∑ v ∈ t, if D u v then (1 : ℝ) else 0 := by
  classical
  unfold count edges
  rw [← Finset.sum_product s t (fun e => if D e.1 e.2 then (1 : ℝ) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma count_out (D : V → V → Prop) (s t : Finset V) :
    count D s t = ∑ u ∈ s, count D {u} t := by
  classical
  simp only [count_sum, sum_singleton]

private lemma count_in (D : V → V → Prop) (s t : Finset V) :
    count D s t = ∑ v ∈ t, count D s {v} := by
  classical
  simp only [count_sum, sum_singleton]
  exact sum_comm

private lemma count_nonneg (D : V → V → Prop) (s t : Finset V) :
    0 ≤ count D s t := Nat.cast_nonneg _

private lemma count_le (D : V → V → Prop) (s t : Finset V) :
    count D s t ≤ (s.card : ℝ) * t.card := by
  classical
  unfold count edges
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product s t)

private lemma count_mono {D : V → V → Prop} {s t s' t' : Finset V}
    (hs : s ⊆ s') (ht : t ⊆ t') : count D s t ≤ count D s' t' := by
  unfold count
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  obtain ⟨hu, hv, he⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨hs hu, ht hv, he⟩

variable [DecidableEq V]

private lemma count_union_left (D : V → V → Prop) {s t : Finset V}
    (hst : Disjoint s t) (u : Finset V) :
    count D (s ∪ t) u = count D s u + count D t u := by
  rw [count_out D (s ∪ t) u, sum_union hst, ← count_out, ← count_out]

private lemma count_union_right (D : V → V → Prop) {s t : Finset V}
    (hst : Disjoint s t) (u : Finset V) :
    count D u (s ∪ t) = count D u s + count D u t := by
  rw [count_in D u (s ∪ t), sum_union hst, ← count_in, ← count_in]

private lemma out_ncard {n : ℕ} (D : Fin n → Fin n → Prop) (v : Fin n) :
    count D {v} univ = (Set.ncard {w : Fin n | D v w} : ℝ) := by
  classical
  rw [count_sum, sum_singleton, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, mul_one]
  rw [← Set.ncard_coe_finset]
  congr 2
  ext w
  simp

section
variable [Fintype V]

private def degree (D : V → V → Prop) (v : V) : ℝ :=
  count D {v} univ + count D univ {v}

omit [DecidableEq V] in
private lemma degree_nonneg (D : V → V → Prop) (v : V) : 0 ≤ degree D v := by
  exact add_nonneg (count_nonneg _ _ _) (count_nonneg _ _ _)

omit [DecidableEq V] in
private lemma degree_sum (D : V → V → Prop) :
    ∑ v : V, degree D v = 2 * count D univ univ := by
  rw [show (∑ v : V, degree D v) =
    (∑ v : V, count D {v} univ) + ∑ v : V, count D univ {v} from sum_add_distrib]
  rw [← count_out, ← count_in]
  ring

end

private def signed (a : V → ℝ) (s t : Finset V) : ℝ :=
  ∑ v ∈ s, if v ∈ t then a v else -a v

private lemma signed_union (a : V → ℝ) {s t : Finset V} (h : Disjoint s t) (u : Finset V) :
    signed a (s ∪ t) u = signed a s u + signed a t u := sum_union h

private lemma signed_congr {a : V → ℝ} {s t u : Finset V}
    (h : ∀ v ∈ s, v ∈ t ↔ v ∈ u) : signed a s t = signed a s u :=
  sum_congr rfl fun v hv => if_congr (h v hv) rfl rfl

private lemma choose_sign (r a : ℝ) :
    ∃ b : Bool, |r + (if b then a else -a)| = abs (|r| - |a|) := by
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 a with ha | ha
  · exact ⟨false, by simp [abs_of_nonneg hr, abs_of_nonneg ha, sub_eq_add_neg]⟩
  · exact ⟨true, by simp [abs_of_nonneg hr, abs_of_nonpos ha, sub_neg_eq_add]⟩
  · refine ⟨true, ?_⟩
    simp only [if_true, abs_of_nonpos hr, abs_of_nonneg ha]
    rw [show -r - a = -(r + a) by ring, abs_neg]
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, if_false, abs_of_nonpos hr, abs_of_nonpos ha]
    rw [show -r - -a = -(r + -a) by ring, abs_neg]

/-- A choice of sign at a new vertex extends the signing of the remaining vertices. -/
private lemma signed_insert_choice (a : V → ℝ) {v : V} {s t : Finset V}
    (hv : v ∉ s) (ht : t ⊆ s) (b : Bool) :
    ∃ u ⊆ insert v s, signed a (insert v s) u =
      (if b then a v else -a v) + signed a s t := by
  let u := if b then insert v t else t
  have hut : ∀ x ∈ s, x ∈ u ↔ x ∈ t := by
    intro x hx
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    cases b <;> simp [u, hne]
  have hvu : (if v ∈ u then a v else -a v) = (if b then a v else -a v) := by
    have hvnt : v ∉ t := fun h => hv (ht h)
    cases b <;> simp [u, hvnt]
  refine ⟨u, ?_, ?_⟩
  · cases b <;> simp [u]
    · exact ht.trans (subset_insert _ _)
    · exact insert_subset_insert _ ht
  · unfold signed
    rw [sum_insert hv, hvu]
    exact congrArg ((if b then a v else -a v) + ·) (signed_congr hut)

private lemma extend_signs (a : V → ℝ) (s : Finset V) (r : ℝ)
    (P : ℝ → Prop)
    (hstep : ∀ v ∈ s, ∀ u, 0 ≤ u → P u → P (abs (u - |a v|)))
    (hr : P |r|) :
    ∃ t ⊆ s, P |r + signed a s t| := by
  induction s using Finset.induction_on generalizing r with
  | empty => exact ⟨∅, Subset.rfl, by simpa [signed] using hr⟩
  | @insert v s hv ih =>
    obtain ⟨b, hb⟩ := choose_sign r (a v)
    let w := if b then a v else -a v
    obtain ⟨t, ht, htP⟩ := ih (r + w) (fun x hx => hstep x (mem_insert_of_mem hx))
      (hb ▸ hstep v (mem_insert_self _ _) _ (abs_nonneg _) hr)
    obtain ⟨u, hu, he⟩ := signed_insert_choice a hv ht b
    exact ⟨u, hu, by simpa only [he, add_assoc] using htP⟩

private lemma signed_bound (a : V → ℝ) (s : Finset V) (N : ℝ) (hN : 0 ≤ N)
    (ha : ∀ v ∈ s, |a v| ≤ N) : ∃ t ⊆ s, |signed a s t| ≤ N := by
  obtain ⟨t, ht, hb⟩ := extend_signs a s 0 (· ≤ N) (by
    intro v hv u hupos hu
    exact abs_le.mpr ⟨by linarith [ha v hv], by linarith [abs_nonneg (a v)]⟩) (by simpa using hN)
  exact ⟨t, ht, by simpa using hb⟩

private lemma signed_sdiff (a : V → ℝ) {s t : Finset V} (ht : t ⊆ s) :
    signed a s t = (∑ v ∈ t, a v) - ∑ v ∈ s \ t, a v := by
  have he : t ∪ (s \ t) = s := union_sdiff_of_subset ht
  calc
    signed a s t = signed a t t + signed a (s \ t) t := by
      conv_lhs => rw [← he]
      exact signed_union a disjoint_sdiff t
    _ = _ := by
      unfold signed
      rw [sub_eq_add_neg, ← sum_neg_distrib]
      congr 1 <;> (apply sum_congr rfl; intro v hv)
      · simp [hv]
      · simp [(mem_sdiff.mp hv).2]

private lemma select_min_signed (a : V → ℝ) (s : Finset V) :
    ∃ t ⊆ s, ∀ u ⊆ s, |signed a s t| ≤ |signed a s u| := by
  obtain ⟨t, ht, hm⟩ := Finset.exists_min_image s.powerset
    (fun u => |signed a s u|) ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  exact ⟨t, mem_powerset.mp ht, fun u hu => hm u (mem_powerset.mpr hu)⟩

private lemma join_signs (a : V → ℝ) {s t u w : Finset V} (h : Disjoint s t)
    (hu : u ⊆ s) (hw : w ⊆ t) :
    signed a (s ∪ t) (u ∪ w) = signed a s u + signed a t w := by
  rw [signed_union a h]
  congr 1
  · apply signed_congr
    intro v hv
    simp [show v ∉ w from fun h' => disjoint_left.mp h hv (hw h')]
  · apply signed_congr
    intro v hv
    simp [show v ∉ u from fun h' => disjoint_left.mp h (hu h') hv]

private lemma small_signs (a : V → ℝ) (s : Finset V) (θ r : ℝ)
    (ha : ∀ v ∈ s, |a v| < θ) :
    ∃ t ⊆ s, |r + signed a s t| < θ ∨
      |r + signed a s t| = |r| - ∑ v ∈ s, |a v| := by
  induction s using Finset.induction_on generalizing r with
  | empty => exact ⟨∅, Subset.rfl, Or.inr (by simp [signed])⟩
  | @insert v s hv ih =>
    obtain ⟨b, hb⟩ := choose_sign r (a v)
    let w := if b then a v else -a v
    have hw : |r + w| = abs (|r| - |a v|) := hb
    have ha' (x : V) (hx : x ∈ s) := ha x (mem_insert_of_mem hx)
    have hvs : |a v| < θ := ha v (mem_insert_self _ _)
    by_cases hr : |r| < θ
    · have hnew : |r + w| < θ := by
        rw [hw]
        exact abs_lt.mpr ⟨by linarith [abs_nonneg r], by linarith [abs_nonneg (a v)]⟩
      obtain ⟨t, ht, h⟩ := extend_signs a s (r+w) (· < θ) (by
        intro x hx u hu hu'
        exact abs_lt.mpr ⟨by linarith [ha' x hx], by linarith [abs_nonneg (a x)]⟩) hnew
      obtain ⟨u, hu, he⟩ := signed_insert_choice a hv ht b
      exact ⟨u, hu, Or.inl (by simpa only [he, add_assoc] using h)⟩
    · obtain ⟨t, ht, h⟩ := ih (r+w) ha'
      obtain ⟨u, hu, he⟩ := signed_insert_choice a hv ht b
      refine ⟨u, hu, ?_⟩
      rcases h with h | h
      · exact Or.inl (by simpa only [he, add_assoc] using h)
      · right
        rw [he, ← add_assoc, h, hw, abs_of_nonneg (by linarith), sum_insert hv]
        ring

/-- When the least imbalance exceeds half the maximum weight, the small weights
sum to at most the difference between the maximum weight and the least imbalance. -/
private lemma few_large_signs (a : V → ℝ) (s : Finset V) (y θ : ℝ)
    (hy : 0 ≤ y) (ht : y / 2 < θ) (ha : ∀ v ∈ s, |a v| ≤ y)
    (hmin : ∀ t ⊆ s, θ ≤ |signed a s t|) :
    let big := s.filter (fun v => θ ≤ |a v|)
    (big.card ≠ 0 ∧ big.card ≠ 2) ∧
      (∑ v ∈ s \ big, |a v|) ≤ y - θ := by
  dsimp only
  let big := s.filter fun v => θ ≤ |a v|
  let small := s \ big
  have hb : big ⊆ s := filter_subset _ _
  have hsmall : ∀ v ∈ small, |a v| < θ := by
    intro v hv
    exact lt_of_not_ge fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)
  have he : big ∪ small = s := union_sdiff_of_subset hb
  have hds : Disjoint big small := disjoint_sdiff
  have hforb (u : Finset V) (hu : u ⊆ big) :
      θ ≤ |signed a big u| - ∑ v ∈ small, |a v| := by
    obtain ⟨w, hw, hw'⟩ := small_signs a small θ (signed a big u) hsmall
    have hh : θ ≤ |signed a big u + signed a small w| := by
      rw [← join_signs a hds hu hw, he]
      exact hmin _ (union_subset (hu.trans hb) (hw.trans sdiff_subset))
    rcases hw' with h | h
    · linarith
    · rwa [h] at hh
  have hpos : 0 < θ := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    change big.card = 0 at h
    have hh := hforb ∅ (empty_subset _)
    rw [card_eq_zero.mp h] at hh
    simp only [signed, sum_empty, abs_zero] at hh
    linarith [sum_nonneg (s := small) (fun v _ => abs_nonneg (a v))]
  · intro h
    change big.card = 2 at h
    obtain ⟨x, z, hxz, hbig⟩ := card_eq_two.mp h
    have hx : x ∈ big := by simp [hbig]
    have hz : z ∈ big := by simp [hbig]
    have hx' := (mem_filter.mp hx).2
    have hz' := (mem_filter.mp hz).2
    obtain ⟨b, hb'⟩ := choose_sign (a x) (a z)
    let u : Finset V := if b then {x,z} else {x}
    have hu : u ⊆ big := by cases b <;> simp [u, hbig, hxz]
    have hsign : |signed a big u| = abs (|a x| - |a z|) := by
      rw [← hb', hbig]
      unfold signed
      rw [sum_insert (by simpa using hxz), sum_singleton]
      cases b <;> simp [u, Ne.symm hxz]
    have hh := hforb u hu
    rw [hsign] at hh
    have hab : abs (|a x| - |a z|) ≤ y - θ := abs_le.mpr
      ⟨by linarith [ha z (hb hz)], by linarith [ha x (hb hx)]⟩
    linarith [sum_nonneg (s := small) (fun v _ => abs_nonneg (a v))]
  · obtain ⟨u, hu, h⟩ := signed_bound a big y hy fun v hv => ha v (hb hv)
    linarith [hforb u hu]

private lemma opposite_signs (a : V → ℝ) (s : Finset V) (y θ : ℝ)
    (hy : 0 ≤ y) (ht : y / 2 < θ) (ha : ∀ v ∈ s, |a v| ≤ y)
    (hmin : ∀ t ⊆ s, θ ≤ |signed a s t|) {z : V} (hz : z ∈ s) (haz : θ ≤ a z) :
    ∃ t ⊆ s.erase z, θ ≤ signed a s (insert z t) ∧
      θ ≤ signed a s (insert z (s.erase z \ t)) := by
  obtain ⟨t, hts, hr⟩ := signed_bound a (s.erase z) y hy
    (fun v hv => ha v (mem_of_mem_erase hv))
  let r := signed a (s.erase z) t
  have h₁ : signed a s (insert z t) = a z + r := by
    nth_rw 1 [← insert_erase hz]
    unfold signed
    rw [sum_insert (notMem_erase _ _), if_pos (mem_insert_self _ _)]
    congr 1
    exact signed_congr (fun v hv => by simp [(mem_erase.mp hv).1])
  have h₂ : signed a s (insert z (s.erase z \ t)) = a z - r := by
    nth_rw 1 [← insert_erase hz]
    unfold signed
    rw [sum_insert (notMem_erase _ _), if_pos (mem_insert_self _ _)]
    rw [show (∑ v ∈ s.erase z, if v ∈ insert z (s.erase z \ t) then a v else -a v) =
      signed a (s.erase z) (s.erase z \ t) from
        signed_congr (fun v hv => by simp [(mem_erase.mp hv).1])]
    dsimp only [r]
    rw [signed_sdiff _ sdiff_subset, Finset.sdiff_sdiff_eq_self hts, signed_sdiff _ hts]
    ring
  have hsub {T : Finset V} (hT : T ⊆ s.erase z) : insert z T ⊆ s :=
    insert_subset hz (hT.trans (erase_subset _ _))
  have hr' := abs_le.mp hr
  have hlt : -θ < a z + r ∧ -θ < a z - r := by
    constructor <;> linarith
  have hnon (v : ℝ) (hv : -θ < v) (hv' : θ ≤ |v|) : θ ≤ v := by
    by_contra! h
    exact (not_lt_of_ge hv') (abs_lt.mpr ⟨hv, h⟩)
  refine ⟨t, hts, ?_, ?_⟩
  · rw [h₁]
    exact hnon _ hlt.1 (h₁ ▸ hmin _ (hsub hts))
  · rw [h₂]
    exact hnon _ hlt.2 (h₂ ▸ hmin _ (hsub sdiff_subset))

private def expect (a b : V → ℝ) (s t : Finset V) (g L p : ℝ) : ℝ :=
  p * (∑ v ∈ t, a v) + (1-p) * (∑ v ∈ s \ t, b v) + p*(1-p)*g + p^2*L

/-- Choose the placement of the high-degree vertices and the bias of the random
placement. A small signed imbalance permits the fair choice. Otherwise we average
over two placements that agree on one vertex with large positive imbalance. -/
private lemma choose_partition (a b : V → ℝ) (s : Finset V) (d y τ L g : ℝ)
    (hd : 2 ≤ d) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hy : y = 2*L+τ) (hg : 0 ≤ g)
    (hab : ∀ v ∈ s, (0 ≤ a v ∧ a v ≤ y) ∧ (0 ≤ b v ∧ b v ≤ y))
    (hdeg : d*y ≤ g + ∑ v ∈ s, b v)
    (hcomp : ∀ t ⊆ s, (d-(t.card : ℝ))*τ ≤ L + ∑ v ∈ s \ t, b v) :
    ∃ t ⊆ s, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧
      let m := (∑ v ∈ s, a v) + (∑ v ∈ s, b v) + g
      (d-1)/(2*(2*d-1))*m ≤ expect a b s t g L p ∧
      (d-1)/(2*(2*d-1))*m ≤ expect b a s t g L p := by
  let c := fun v => b v - a v
  let A := ∑ v ∈ s, a v
  let B := ∑ v ∈ s, b v
  let m := A+B+g
  let q := 2*d-1
  let k := (d-1)/(2*q)
  change ∃ t ⊆ s, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧
    k*m ≤ expect a b s t g L p ∧ k*m ≤ expect b a s t g L p
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : 2*d-1 ≠ 0 := ne_of_gt hq
  have hy₀ : 0 ≤ y := by linarith
  have ha₀ : ∀ v ∈ s, 0 ≤ a v := fun v hv => (hab v hv).1.1
  have hb₀ : ∀ v ∈ s, 0 ≤ b v := fun v hv => (hab v hv).2.1
  have hA : 0 ≤ A := sum_nonneg ha₀
  have hB : 0 ≤ B := sum_nonneg hb₀
  have hm : d*y ≤ m := by dsimp only [m]; linarith
  have hc : ∀ v ∈ s, |c v| ≤ y := by
    intro v hv
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := hab v hv
    exact abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hsplit (f : V → ℝ) {t : Finset V} (ht : t ⊆ s) :
      ∑ v ∈ t, f v = (∑ v ∈ s, f v) - ∑ v ∈ s \ t, f v := by
    linarith [sum_sdiff (f := f) ht]
  have hdiff (t : Finset V) (ht : t ⊆ s) (p : ℝ) :
      expect b a s t g L p - expect a b s t g L p =
        signed c s t / 2 + (1/2-p)*(A-B) := by
    unfold expect A B
    rw [signed_sdiff _ ht]
    simp only [c, sum_sub_distrib]
    rw [hsplit a ht, hsplit b ht]
    ring
  obtain ⟨t₀, ht₀, hmin⟩ := select_min_signed c s
  let θ := |signed c s t₀|
  have hθ : θ ≤ y := by
    obtain ⟨u, hu, hb⟩ := signed_bound c s y hy₀ hc
    exact (hmin u hu).trans hb
  by_cases hgood : θ ≤ m/q+L
  · have hsum : expect a b s t₀ g L (1/2) + expect b a s t₀ g L (1/2) =
        (m+L)/2 := by
      unfold expect m A B
      rw [hsplit a ht₀, hsplit b ht₀]
      ring
    have hdiff' := hdiff t₀ ht₀ (1/2)
    have hbound := abs_le.mp hgood
    have hk : 4*(k*m) = m-m/q := by
      calc
        4*(k*m) = (2*(d-1)*m)/q := by dsimp [k]; ring
        _ = m-m/q := by
          apply (div_eq_iff (ne_of_gt hq)).2
          rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hq)]
          dsimp [q]
          ring
    refine ⟨t₀, ht₀, 1/2, by norm_num, le_rfl, ?_, ?_⟩
    all_goals linarith
  have hbad : m/q+L < θ := lt_of_not_ge hgood
  have hθhalf : y/2 < θ := by
    have hh : y/2 ≤ m/q := (le_div_iff₀ hq).2 (by dsimp [q]; nlinarith)
    linarith
  have hθpos : 0 < θ := by linarith
  have hmθ : m+q*L < q*θ := by
    have := mul_lt_mul_of_pos_right hbad hq
    have hcancel : m/q*q = m := div_mul_cancel₀ _ (ne_of_gt hq)
    rw [add_mul, hcancel] at this
    linarith
  let P := s.filter (fun v => θ ≤ c v)
  let N := s.filter (fun v => c v ≤ -θ)
  let T := s \ (P ∪ N)
  have hP : P ⊆ s := filter_subset _ _
  have hN : N ⊆ s := filter_subset _ _
  have hPN : Disjoint P N := by
    apply disjoint_left.mpr
    intro v hv hw
    linarith [(mem_filter.mp hv).2, (mem_filter.mp hw).2]
  have hbig : s.filter (fun v => θ ≤ |c v|) = P ∪ N := by
    ext v
    simp only [P, N, mem_filter, mem_union, le_abs]
    have he : θ ≤ -c v ↔ c v ≤ -θ := by constructor <;> intro hh <;> linarith
    rw [he]
    tauto
  have hlarge := few_large_signs c s y θ hy₀ hθhalf hc hmin
  dsimp only at hlarge
  rw [hbig, card_union_of_disjoint hPN] at hlarge
  have hT : (∑ v ∈ T, |c v|) ≤ y-θ := hlarge.2
  have hNT : Disjoint N T := by
    exact disjoint_left.mpr fun v hv hw => (mem_sdiff.mp hw).2 (mem_union_right _ hv)
  have hNT' : N ∪ T = s \ P := by
    ext v
    simp only [T, mem_union, mem_sdiff, not_or]
    have hn : v ∈ N → v ∈ s := fun h => hN h
    have he : ¬ (v ∈ P ∧ v ∈ N) := fun h => disjoint_left.mp hPN h.1 h.2
    tauto
  have hexcess : (N.card : ℝ)*θ - (y-θ) ≤ A - ∑ v ∈ s \ P, b v := by
    have hrew : A - (∑ v ∈ s \ P, b v) =
        (∑ v ∈ P, a v) + (∑ v ∈ s \ P, -c v) := by
      rw [hsplit a hP]
      simp only [c, neg_sub, sum_sub_distrib]
      ring
    rw [hrew, ← hNT', sum_union hNT]
    have hneg : (N.card : ℝ)*θ ≤ ∑ v ∈ N, -c v := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => by linarith [(mem_filter.mp hv).2]
    have hsmall : -(∑ v ∈ T, |c v|) ≤ ∑ v ∈ T, -c v := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun v _ => neg_le_neg (le_abs_self _)
    linarith [sum_nonneg (s := P) (fun v hv => ha₀ v (hP hv))]
  have hkey : (2*d-2)*(y-θ)+(N.card : ℝ)*θ ≤
      ((P.card : ℝ)-1)*τ + m+q*L-q*θ := by
    have he := hcomp P hP
    dsimp only [q, m] at *
    nlinarith
  have hP3 : 3 ≤ P.card := by
    by_contra! h
    have hleft : 0 ≤ (2*d-2)*(y-θ) := mul_nonneg (by linarith) (by linarith)
    have hright : 0 ≤ (N.card : ℝ)*θ := mul_nonneg (Nat.cast_nonneg _) hθpos.le
    by_cases hsmall : P.card ≤ 1
    · have hsmall' : (P.card : ℝ) ≤ 1 := by exact_mod_cast hsmall
      have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmall') hτ
      linarith
    have htwo : P.card = 2 := by omega
    have hone : 1 ≤ N.card := by
      have hne := hlarge.1.2
      omega
    have htwo' : (P.card : ℝ) = 2 := by exact_mod_cast htwo
    have hone' : (1 : ℝ) ≤ N.card := by exact_mod_cast hone
    have hn := mul_le_mul_of_nonneg_right hone' hθpos.le
    have hyθ := mul_nonneg (show 0 ≤ 2*d-3 by linarith) (sub_nonneg.mpr hθ)
    rw [htwo'] at hkey
    nlinarith
  obtain ⟨Z, hZ, hZcard⟩ := exists_subset_card_eq hP3
  have hZne : Z.Nonempty := card_pos.mp (by omega)
  obtain ⟨z, hz, hzmin⟩ := exists_min_image Z b hZne
  have hzs := hP (hZ hz)
  have hzc : θ ≤ c z := (mem_filter.mp (hZ hz)).2
  have hzb : b z ≤ y := (hab z hzs).2.2
  have hza : 0 ≤ a z := ha₀ z hzs
  obtain ⟨u, hu, h₁, h₂⟩ := opposite_signs c s y θ hy₀ hθhalf hc hmin hzs hzc
  let w := s.erase z \ u
  let t₁ := insert z u
  let t₂ := insert z w
  have hw : w ⊆ s.erase z := sdiff_subset
  have hu' : z ∉ u := fun h => notMem_erase _ _ (hu h)
  have hw' : z ∉ w := fun h => notMem_erase _ _ (hw h)
  have ht₁ : t₁ ⊆ s := insert_subset hzs (hu.trans (erase_subset _ _))
  have ht₂ : t₂ ⊆ s := insert_subset hzs (hw.trans (erase_subset _ _))
  have hrem₁ : s \ t₁ = w := by ext v; simp [t₁, w, and_left_comm, and_assoc]
  have hrem₂ : s \ t₂ = u := by
    have he : s \ t₂ = s.erase z \ w := by ext v; simp [t₂, and_left_comm, and_assoc]
    rw [he, Finset.sdiff_sdiff_eq_self hu]
  have hsplit' (f : V → ℝ) :
      (∑ v ∈ u, f v) + ∑ v ∈ w, f v = (∑ v ∈ s, f v) - f z := by
    rw [add_comm, sum_sdiff (f := f) hu]
    linarith [sum_erase_add s f hzs]
  let p := (d-1)/q
  have hp₀ : 0 ≤ p := div_nonneg (by linarith) hq.le
  have hp₁ : p ≤ 1/2 := (div_le_iff₀ hq).2 (by dsimp [q]; linarith)
  have hp' : 1/2-p = 1/(2*q) := by
    dsimp [p, q]
    field_simp [hq']
    ring
  have hcompare (t : Finset V) (ht : t ⊆ s) (hsgn : θ ≤ signed c s t) :
      expect a b s t g L p ≤ expect b a s t g L p := by
    have hzero : 0 ≤ m+A-B := by dsimp only [m]; linarith
    have hle : -(m/q)/2 ≤ (A-B)/(2*q) := by
      rw [show -(m/q)/2 = -m/(2*q) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hdd := hdiff t ht p
    rw [hp', one_div_mul_eq_div] at hdd
    linarith
  have havg : (expect a b s t₁ g L p + expect a b s t₂ g L p)/2 =
      p/2*(A+a z)+(1-p)/2*(B-b z)+p*(1-p)*g+p^2*L := by
    unfold expect
    rw [hrem₁, hrem₂]
    simp only [t₁, t₂, sum_insert hu', sum_insert hw']
    linarith [congrArg (p * ·) (hsplit' a), congrArg ((1-p) * ·) (hsplit' b)]
  let μ := p/2*(A+a z)+(1-p)/2*(B-b z)+p*(1-p)*g+p^2*L
  have hBz : 3*b z + (∑ v ∈ s \ Z, b v) ≤ B := by
    have hh : 3*b z ≤ ∑ v ∈ Z, b v := by
      calc
        3*b z = ∑ _ ∈ Z, b z := by simp [hZcard, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hzmin
    linarith [sum_sdiff (f := b) (hZ.trans hP)]
  have hcompZ := hcomp Z (hZ.trans hP)
  rw [hZcard] at hcompZ
  norm_num at hcompZ
  have hiden : 2*q^2*(μ-k*m) =
      q*(d-1)*a z + (d-1)*(B+g-d*y) +
      d*(B-3*b z+L-(d-3)*τ) + 2*d*(d-2)*(y-b z)+(d+2)*L := by
    rw [hy]
    dsimp only [μ, p, k, m, q]
    field_simp [hq']
    ring
  have hμ : k*m ≤ μ := by
    have h1 : 0 ≤ q*(d-1)*a z := mul_nonneg (mul_nonneg hq.le (by linarith)) hza
    have h2 : 0 ≤ (d-1)*(B+g-d*y) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ d*(B-3*b z+L-(d-3)*τ) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ 2*d*(d-2)*(y-b z) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have h5 : 0 ≤ (d+2)*L := by positivity
    have h6 : 0 < 2*q^2 := by positivity
    have hh : 0 ≤ (2*q^2)*(μ-k*m) := by rw [hiden]; linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh h6)
  have hh : k*m ≤ expect a b s t₁ g L p ∨ k*m ≤ expect a b s t₂ g L p := by
    by_contra! h
    change (expect a b s t₁ g L p + expect a b s t₂ g L p)/2 = μ at havg
    linarith
  rcases hh with hh | hh
  · exact ⟨t₁, ht₁, p, hp₀, hp₁, hh, hh.trans (hcompare _ ht₁ h₁)⟩
  · exact ⟨t₂, ht₂, p, hp₀, hp₁, hh, hh.trans (hcompare _ ht₂ h₂)⟩

private def compTag (G : SimpleGraph V) (s : Finset V) (v : V) :
    Option (G.induce (s : Set V)).ConnectedComponent :=
  if hv : v ∈ s then some ((G.induce (s : Set V)).connectedComponentMk ⟨v, hv⟩) else none

private def compVerts (G : SimpleGraph V) (s : Finset V)
    (i : (G.induce (s : Set V)).ConnectedComponent) : Finset V :=
  s.filter (fun v => compTag G s v = some i)

private lemma mem_compVerts {G : SimpleGraph V} {s : Finset V}
    {i : (G.induce (s : Set V)).ConnectedComponent} {v : V} :
    v ∈ compVerts G s i ↔ compTag G s v = some i := by
  by_cases hv : v ∈ s <;> simp [compVerts, compTag, hv]

private lemma compVerts_subset (G : SimpleGraph V) (s : Finset V) (i : _) :
    compVerts G s i ⊆ s := filter_subset _ _

private lemma compVerts_adj {G : SimpleGraph V} {s : Finset V} {i : _} {v w : V}
    (hv : v ∈ compVerts G s i) (hw : w ∈ s) (h : G.Adj v w) : w ∈ compVerts G s i := by
  have hv' := compVerts_subset G s i hv
  have he := SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (show (G.induce (s : Set V)).Adj ⟨v, hv'⟩ ⟨w, hw⟩ from h))
  simp only [mem_compVerts, compTag, hv', hw, dif_pos, Option.some.injEq] at hv ⊢
  exact he.symm.trans hv

private lemma compVerts_disjoint (G : SimpleGraph V) (s : Finset V) {i j : _}
    (h : i ≠ j) : Disjoint (compVerts G s i) (compVerts G s j) :=
  disjoint_left.mpr fun _ hi hj =>
    h (Option.some.inj ((mem_compVerts.mp hi).symm.trans (mem_compVerts.mp hj)))

private lemma compVerts_cover (G : SimpleGraph V) {s : Finset V} {v : V} (hv : v ∈ s) :
    ∃ i, v ∈ compVerts G s i := by
  exact ⟨_, mem_compVerts.mpr (dif_pos hv)⟩

private lemma compVerts_connected (G : SimpleGraph V) (s : Finset V) (i : _) :
    (G.induce (compVerts G s i : Set V)).Connected := by
  let f : i.supp ≃ (compVerts G s i : Set V) :=
    { toFun := fun v => ⟨v.1.1, mem_compVerts.mpr (by simp [compTag]; exact v.2)⟩
      invFun := fun v =>
        let hv := compVerts_subset G s i v.2
        ⟨⟨v, hv⟩, by
          have h := mem_compVerts.mp v.2
          simpa [compTag, hv] using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let iso : i.toSimpleGraph ≃g G.induce (compVerts G s i : Set V) :=
    ⟨f, fun {_ _} => Iff.rfl⟩
  exact iso.connected_iff.mp i.connected_toSimpleGraph

private lemma compVerts_boundary (G : SimpleGraph V) {s : Finset V}
    (h : (G.induce (s : Set V)).Connected) {r : V} (hr : r ∈ s) (i : _) :
    ∃ v ∈ compVerts G (s.erase r) i, G.Adj r v := by
  obtain ⟨v, hv⟩ := i.nonempty_supp
  let v' : (s : Set V) := ⟨v.1, mem_of_mem_erase v.2⟩
  let P : Set (s : Set V) := {w | w.1 ∈ compVerts G (s.erase r) i}
  have hv' : v' ∈ P := mem_compVerts.mpr (by
    change compTag G (s.erase r) v.1 = some i
    rw [compTag, dif_pos (show v.1 ∈ s.erase r from v.2)]
    exact congrArg some hv)
  have hr' : (⟨r, hr⟩ : (s : Set V)) ∉ P := fun hn =>
    notMem_erase r s (compVerts_subset G _ i hn)
  obtain ⟨w⟩ := h.preconnected v' ⟨r, hr⟩
  obtain ⟨⟨⟨u, z⟩, huz⟩, _, hu, hz⟩ := w.exists_boundary_dart P hv' hr'
  have he : z.1 = r := by
    by_contra hne
    exact hz (compVerts_adj hu (mem_erase.mpr ⟨hne, z.2⟩) huz)
  exact ⟨u.1, hu, he ▸ (show G.Adj u.1 z.1 from huz).symm⟩

private structure StarMap (G : SimpleGraph V) (s : Finset V) (f : V → V) : Prop where
  mem : ∀ v ∈ s, f v ∈ s
  idempotent : ∀ v ∈ s, f (f v) = f v
  adj : ∀ v ∈ s, v = f v ∨ G.Adj v (f v)
  independent : ∀ u ∈ s, ∀ v ∈ s, f u = f v → u ≠ f u → v ≠ f v → ¬ G.Adj u v

/-- Recursively partition the components after deleting the root. The singleton
roots left by the recursion belong to distinct components and attach as leaves
of a star centred at the deleted root. -/
private lemma rooted_stars (G : SimpleGraph V) (s : Finset V)
    (hc : (G.induce (s : Set V)).Connected) (r : V) (hr : r ∈ s) :
    ∃ f : V → V, StarMap G s f ∧
      ∀ v ∈ s, f v = v → v ≠ r → ∃ w ∈ s, w ≠ v ∧ f w = v := by
  induction s using Finset.strongInduction generalizing r with
  | H s ih =>
    let t := s.erase r
    let H := G.induce (t : Set V)
    let C := compVerts G t
    have hts : t ⊂ s := erase_ssubset hr
    have hsmall (i : H.ConnectedComponent) : C i ⊂ s :=
      lt_of_le_of_lt (show C i ≤ t from compVerts_subset G t i) hts
    choose root hroot hrAdj using fun i : H.ConnectedComponent =>
      compVerts_boundary G hc hr i
    choose localf hlocal hnon using fun i : H.ConnectedComponent =>
      ih (C i) (hsmall i) (compVerts_connected G t i) (root i) (hroot i)
    let attached (i : H.ConnectedComponent) (v : V) :=
      v = root i ∧ localf i v = v ∧ ∀ w ∈ C i, localf i w = v → w = v
    let f (v : V) :=
      match compTag G t v with
      | none => v
      | some i => if attached i v then r else localf i v
    have hf {i : H.ConnectedComponent} {v : V} (hv : v ∈ C i) :
        f v = if attached i v then r else localf i v := by
      unfold f
      rw [mem_compVerts.mp hv]
    have hfr : f r = r := by simp [f, compTag, t]
    have hC {i : H.ConnectedComponent} {v : V} (hv : v ∈ C i) : v ∈ s :=
      mem_of_mem_erase (compVerts_subset G t i hv)
    have hCr {i : H.ConnectedComponent} {v : V} (hv : v ∈ C i) : v ≠ r :=
      ne_of_mem_erase (compVerts_subset G t i hv)
    have hnot {i : H.ConnectedComponent} {v : V} (hv : v ∈ C i) (ha : ¬ attached i v) :
        ¬ attached i (localf i v) := by
      intro hub
      have he := hub.2.2 v hv rfl
      exact ha (he ▸ hub)
    have hfall (v : V) (hv : v ∈ s) (hne : v ≠ r) : ∃ i, v ∈ C i :=
      compVerts_cover G (mem_erase.mpr ⟨hne, hv⟩)
    refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v hv
      by_cases h : v = r
      · subst v; rwa [hfr]
      obtain ⟨i, hi⟩ := hfall v hv h
      rw [hf hi]
      split
      · exact hr
      · exact hC ((hlocal i).mem v hi)
    · intro v hv
      by_cases h : v = r
      · subst v; exact congrArg f hfr
      obtain ⟨i, hi⟩ := hfall v hv h
      by_cases ha : attached i v
      · have he := (hf hi).trans (if_pos ha); rw [he, hfr]
      · rw [hf hi, if_neg ha, hf ((hlocal i).mem v hi), if_neg (hnot hi ha)]
        exact (hlocal i).idempotent v hi
    · intro v hv
      by_cases h : v = r
      · exact Or.inl (by simp [h, hfr])
      obtain ⟨i, hi⟩ := hfall v hv h
      rw [hf hi]
      split
      · exact Or.inr (by simpa [‹attached i v›.1] using (hrAdj i).symm)
      · exact (hlocal i).adj v hi
    · intro u hu v hv he huf hvf hadj
      have hur : u ≠ r := fun h => huf (h.symm ▸ hfr.symm)
      have hvr : v ≠ r := fun h => hvf (h.symm ▸ hfr.symm)
      obtain ⟨i, hi⟩ := hfall u hu hur
      have hj : v ∈ C i := compVerts_adj hi (mem_erase.mpr ⟨hvr, hv⟩) hadj
      simp only [hf hi, hf hj] at he huf hvf
      by_cases ha : attached i u <;> by_cases hb : attached i v
      · exact hadj.ne (ha.1.trans hb.1.symm)
      · exact hCr ((hlocal i).mem v hj) (by simpa [ha, hb] using he.symm)
      · exact hCr ((hlocal i).mem u hi) (by simpa [ha, hb] using he)
      · simp only [ha, hb, if_false] at he huf hvf
        exact (hlocal i).independent u hi v hj he huf hvf hadj
    · intro v hv hvf hvr
      obtain ⟨i, hi⟩ := hfall v hv hvr
      have ha : ¬ attached i v := fun h => hvr (hvf.symm.trans (by simp [hf hi, h]))
      have he : localf i v = v := by simpa [hf hi, ha] using hvf
      have hn : ∃ w ∈ C i, w ≠ v ∧ localf i w = v := by
        by_cases h : v = root i
        · by_contra! h'
          exact ha ⟨h, he, fun w hw hew => by
            by_contra hne
            exact h' w hw hne hew⟩
        · exact hnon i v hi he h
      obtain ⟨w, hw, hwv, hew⟩ := hn
      have hnw : ¬ attached i w := fun h => hwv (h.2.1.symm.trans hew)
      exact ⟨w, hC hw, hwv, by simpa [hf hw, hnw] using hew⟩

private def fiber (s : Finset V) (f : V → V) (v : V) : Finset V :=
  s.filter (fun w => f w = v)

private lemma mem_fiber {s : Finset V} {f : V → V} {v w : V} :
    w ∈ fiber s f v ↔ w ∈ s ∧ f w = v := mem_filter

private def inEdges (D : V → V → Prop) (s : Finset V) (f : V → V) : Finset (V × V) :=
  (edges D s s).filter (fun e => f e.1 = f e.2)

private lemma mem_inEdges {D : V → V → Prop} {s : Finset V} {f : V → V} {e : V × V} :
    e ∈ inEdges D s f ↔ (e.1 ∈ s ∧ e.2 ∈ s ∧ D e.1 e.2) ∧ f e.1 = f e.2 := by
  simp [inEdges, mem_edges]

private lemma fiber_size (s : Finset V) (f : V → V) (hf : ∀ v ∈ s, f v ∈ s) :
    ∑ v ∈ s, (fiber s f v).card = s.card :=
  (card_eq_sum_card_fiberwise hf).symm

private lemma inEdges_size (D : V → V → Prop) (s : Finset V) (f : V → V)
    (hf : ∀ v ∈ s, f v ∈ s) :
    ∑ v ∈ s, (edges D (fiber s f v) (fiber s f v)).card = (inEdges D s f).card := by
  have hm : (↑(inEdges D s f) : Set (V × V)).MapsTo (fun e => f e.1) s := by
    intro e he
    exact hf e.1 (mem_inEdges.mp he).1.1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro v hv
  apply congrArg Finset.card
  ext e
  simp only [mem_filter, mem_inEdges, mem_edges, mem_fiber]
  constructor <;> intro he
  · exact ⟨⟨⟨he.1.1, he.2.1.1, he.2.2⟩, he.1.2.trans he.2.1.2.symm⟩, he.1.2⟩
  · exact ⟨⟨he.1.1.1, he.2⟩, ⟨he.1.1.2.1, he.1.2.symm.trans he.2⟩, he.1.1.2.2⟩

private def underlying (D : V → V → Prop) (hD : ∀ v, ¬ D v v) : SimpleGraph V where
  Adj u v := D u v ∨ D v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (hD v) (hD v)⟩

private lemma star_edges_ge (D : V → V → Prop) (hD : ∀ v, ¬ D v v)
    {s : Finset V} {f : V → V} (hf : StarMap (underlying D hD) s f) (z : V) :
    (fiber s f z).card ≤ (edges D (fiber s f z) (fiber s f z)).card + 1 := by
  let C := fiber s f z
  by_cases hn : C.Nonempty
  · obtain ⟨v, hv⟩ := hn
    have hz : z ∈ C := by
      obtain ⟨hvs, hvz⟩ := mem_fiber.mp hv
      exact mem_fiber.mpr ⟨hvz ▸ hf.mem v hvs, hvz ▸ hf.idempotent v hvs⟩
    let link (u : V) := if D u z then (u,z) else (z,u)
    have hcard : (C.erase z).card ≤ (edges D C C).card := by
      apply card_le_card_of_injOn link
      · intro w hw
        change w ∈ C.erase z at hw
        obtain ⟨hne, hw⟩ := mem_erase.mp hw
        obtain ⟨hws, hwz⟩ := mem_fiber.mp hw
        have ha : D w z ∨ D z w := by
          have ha := (hf.adj w hws).resolve_left (hwz ▸ hne)
          exact hwz ▸ ha
        rcases ha with ha | ha <;> by_cases hh : D w z <;>
          simp_all only [link, if_pos, if_neg, mem_coe, mem_edges, and_self, not_false_eq_true]
      · intro u hu v hv he
        change u ∈ C.erase z at hu
        change v ∈ C.erase z at hv
        have hu' := (mem_erase.mp hu).1
        have hv' := (mem_erase.mp hv).1
        dsimp only [link] at he
        split at he <;> split at he <;> simp_all only [Prod.mk.injEq, and_true, true_and, eq_comm]
    have := card_erase_of_mem hz
    change C.card ≤ (edges D C C).card + 1
    omega
  · have he := not_nonempty_iff_eq_empty.mp hn
    simp [show fiber s f z = ∅ from he]

/-- A connected component contributes at least half its size in internal arcs
if it contains opposite arcs, and at least half its size minus one half otherwise.
When the root of a component with opposite arcs is a singleton and every
other block is a single arc, replacing one pair by the opposite arcs gains an arc. -/
private lemma connected_stars (D : V → V → Prop) (hD : ∀ v, ¬ D v v)
    (s : Finset V) (hc : ((underlying D hD).induce (s : Set V)).Connected) :
    ∃ f : V → V, StarMap (underlying D hD) s f ∧
      (s.card : ℝ) - (if ∃ u ∈ s, ∃ v ∈ s, D u v ∧ D v u then 0 else 1)
        ≤ 2 * (inEdges D s f).card := by
  let G := underlying D hD
  have hs : s.Nonempty := by
    obtain ⟨v⟩ := hc.nonempty
    exact ⟨v.1, v.2⟩
  let double := ∃ u ∈ s, ∃ v ∈ s, D u v ∧ D v u
  have hroot : ∃ r ∈ s, double → ∃ z ∈ s, D r z ∧ D z r := by
    by_cases h : double
    · obtain ⟨r, hr, z, hz, he⟩ := h
      exact ⟨r, hr, fun _ => ⟨z, hz, he⟩⟩
    · obtain ⟨r, hr⟩ := hs
      exact ⟨r, hr, fun hh => (h hh).elim⟩
  obtain ⟨r, hr, hroot⟩ := hroot
  obtain ⟨f, hf, hnon⟩ := rooted_stars G s hc r hr
  let C := fiber s f
  let E := fun v => edges D (C v) (C v)
  let k := fun v => (2 : ℝ)*(E v).card - (C v).card
  have hsum : ∑ v ∈ s, k v = 2 * (inEdges D s f).card - (s.card : ℝ) := by
    dsimp only [k, E, C]
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
      inEdges_size _ _ _ hf.mem, fiber_size _ _ hf.mem]
  have hstar (v : V) : (C v).card ≤ (E v).card + 1 := star_edges_ge D hD hf v
  have hfib (v : V) (h : (C v).Nonempty) : v ∈ C v := by
    obtain ⟨w, hw⟩ := h
    obtain ⟨hws, hwv⟩ := mem_fiber.mp hw
    exact mem_fiber.mpr ⟨hwv ▸ hf.mem w hws, hwv ▸ hf.idempotent w hws⟩
  have hsize (v : V) (hv : v ≠ r) : (C v).card ≠ 1 := by
    intro he
    have hvr := hfib v (card_pos.mp (by omega))
    obtain ⟨hvs, hvf⟩ := mem_fiber.mp hvr
    obtain ⟨w, hws, hwv, hwf⟩ := hnon v hvs hvf hv
    have hh := card_le_card (show {w,v} ⊆ C v from
      insert_subset (mem_fiber.mpr ⟨hws, hwf⟩) (singleton_subset_iff.mpr hvr))
    simp [hwv, he] at hh
  have hbound (v : V) : -1 ≤ k v := by
    have hh : ((C v).card : ℝ) ≤ (E v).card + 1 := by exact_mod_cast hstar v
    dsimp [k]
    linarith [Nat.cast_nonneg (α := ℝ) (E v).card]
  have hbound' (v : V) (hv : (C v).card ≠ 1) : 0 ≤ k v := by
    by_cases he : (C v).card = 0
    · simp [k, he]
    have hh : ((C v).card : ℝ) ≤ (E v).card + 1 := by exact_mod_cast hstar v
    have hh' : (2 : ℝ) ≤ (C v).card := by exact_mod_cast (show 2 ≤ (C v).card by omega)
    dsimp [k]
    linarith
  have hrest : 0 ≤ ∑ v ∈ s.erase r, k v :=
    sum_nonneg fun v hv => hbound' v (hsize v (ne_of_mem_erase hv))
  have hspl := sum_erase_add s k hr
  have hbase : -1 ≤ ∑ v ∈ s, k v := by linarith [hbound r]
  change ∃ _, _ ∧ (s.card : ℝ) - (if double then 0 else 1) ≤ _
  by_cases hdbl : double
  · simp only [if_pos hdbl, sub_zero]
    by_cases hgood : 0 ≤ ∑ v ∈ s, k v
    · exact ⟨f, hf, by linarith⟩
    have hr1 : (C r).card = 1 := by
      by_contra h
      linarith [hbound' r h]
    have hrfib := hfib r (card_pos.mp (by omega))
    have hCr : C r = {r} := eq_singleton_iff_unique_mem.mpr ⟨hrfib, fun w hw =>
      by
        by_contra! hne
        have hh := card_le_card (insert_subset hw (singleton_subset_iff.mpr hrfib))
        simp [hne, hr1] at hh⟩
    have hfr := (mem_fiber.mp hrfib).2
    obtain ⟨z, hz, hrz, hzr⟩ := hroot hdbl
    have hzr' : z ≠ r := fun h => hD r (h ▸ hrz)
    let j := f z
    have hj : j ∈ s := hf.mem z hz
    have hzj : z ∈ C j := mem_fiber.mpr ⟨hz, rfl⟩
    have hjr : j ≠ r := by
      intro h
      have hh : z ∈ C r := h ▸ hzj
      exact hzr' (by simpa [hCr] using hh)
    have hk : k j < 1 := by
      have hj' := mem_erase.mpr ⟨hjr, hj⟩
      have hkle : k j ≤ ∑ v ∈ s.erase r, k v :=
        single_le_sum (fun v hv => hbound' v (hsize v (ne_of_mem_erase hv))) hj'
      linarith [hbound r]
    have hj2 : (C j).card = 2 := by
      have hpos := card_pos.mpr ⟨z, hzj⟩
      have hone := hsize j hjr
      by_contra h
      have h3 : (3 : ℝ) ≤ (C j).card := by exact_mod_cast (show 3 ≤ (C j).card by omega)
      have hh : ((C j).card : ℝ) ≤ (E j).card + 1 := by exact_mod_cast hstar j
      dsimp [k] at hk
      linarith
    have hE : (E j).card ≤ 1 := by
      have h2 : ((C j).card : ℝ) = 2 := by exact_mod_cast hj2
      have h : ((E j).card : ℝ) < 2 := by dsimp [k] at hk; linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
    obtain ⟨u, w, huw, hpair⟩ := card_eq_two.mp hj2
    have hpair' : ∃ v, v ≠ z ∧ C j = {z,v} := by
      have hz' : z = u ∨ z = w := by simpa [hpair] using hzj
      rcases hz' with rfl | rfl
      · exact ⟨w, huw.symm, hpair⟩
      · exact ⟨u, huw, by rw [hpair, pair_comm]⟩
    obtain ⟨v, hvz, hpair⟩ := hpair'
    have hvj : v ∈ C j := by simp [hpair]
    have hvs := (mem_fiber.mp hvj).1
    have hvr : v ≠ r := fun h => hjr (by simpa [h, hfr] using (mem_fiber.mp hvj).2.symm)
    let f' (x : V) := if x = z then r else if x = v then v else f x
    have hjfiber {x : V} (hx : x ∈ s) : f x = j ↔ x = z ∨ x = v := by
      have hh : x ∈ C j ↔ x = z ∨ x = v := by simp [hpair]
      simpa only [C, mem_fiber, hx, true_and] using hh
    have hrfiber {x : V} (hx : x ∈ s) : f x = r ↔ x = r := by
      have hh : x ∈ C r ↔ x = r := by simp [hCr]
      simpa only [C, mem_fiber, hx, true_and] using hh
    have hold {x : V} (hx : x ∈ s) (hxz : x ≠ z) (hxv : x ≠ v) :
        f x ≠ z ∧ f x ≠ v := by
      have h := hf.idempotent x hx
      have hh : f x ≠ j := by simp [(hjfiber hx), hxz, hxv]
      constructor <;> intro he
      · exact hh (h.symm.trans (congrArg f he))
      · have hvj' := (mem_fiber.mp hvj).2
        exact hh (h.symm.trans ((congrArg f he).trans hvj'))
    have hchange {x : V} (hx : x ∈ s) : f' x = r ↔ x = z ∨ x = r := by
      by_cases hxz : x = z
      · simp [f', hxz]
      by_cases hxv : x = v
      · simp [f', hxv, hvr, hvz]
      · simp [f', hxz, hxv, hrfiber hx]
    have hvfiber {x : V} (hx : x ∈ s) : f' x = v ↔ x = v := by
      by_cases hxz : x = z
      · simp [f', hxz, hvr.symm, hvz.symm]
      by_cases hxv : x = v
      · simp [f', hxv, hvz]
      · simp [f', hxz, hxv, (hold hx hxz hxv).2]
    have hnew : StarMap G s f' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxz : x = z
        · simpa [f', hxz] using hr
        by_cases hxv : x = v
        · simpa [f', hxz, hxv, hvz] using hvs
        · simpa [f', hxz, hxv, hvz] using hf.mem x hx
      · intro x hx
        by_cases hxz : x = z
        · have hh := (hchange hx).2 (Or.inl hxz)
          rw [hh, (hchange hr).2 (Or.inr rfl)]
        by_cases hxv : x = v
        · have hh := (hvfiber hx).2 hxv
          rw [hh, (hvfiber hvs).2 rfl]
        have he : f' x = f x := by simp [f', hxz, hxv]
        rw [he]
        simpa [f', (hold hx hxz hxv).1, (hold hx hxz hxv).2] using hf.idempotent x hx
      · intro x hx
        by_cases hxz : x = z
        · exact Or.inr (by simpa [f', hxz, G, underlying] using Or.inl (b := D r z) hzr)
        by_cases hxv : x = v
        · exact Or.inl (hxv.trans ((hvfiber hx).2 hxv).symm)
        · simpa [f', hxz, hxv, hvz] using hf.adj x hx
      · intro x hx y hy he hxf hyf hadj
        by_cases hxz : x = z
        · have hy' := (hchange hy).1 (he.symm.trans ((hchange hx).2 (Or.inl hxz)))
          rcases hy' with hyz | hyr
          · exact hadj.ne (hxz.trans hyz.symm)
          · exact hyf (hyr.trans ((hchange hy).2 (Or.inr hyr)).symm)
        by_cases hyz : y = z
        · have hx' := (hchange hx).1 (he.trans ((hchange hy).2 (Or.inl hyz)))
          rcases hx' with h | h
          · exact hxz h
          · exact hxf (h.trans ((hchange hx).2 (Or.inr h)).symm)
        have hxv : x ≠ v := fun h => hxf (h.trans ((hvfiber hx).2 h).symm)
        have hyv : y ≠ v := fun h => hyf (h.trans ((hvfiber hy).2 h).symm)
        simp only [f', hxz, hxv, hyz, hyv, if_false] at he hxf hyf
        exact hf.independent x hx y hy he hxf hyf hadj
    have hEsub : E j ⊆ inEdges D s f := by
      intro e he
      rcases mem_edges.mp he with ⟨hx, hy, hd⟩
      exact mem_inEdges.mpr
        ⟨⟨(mem_fiber.mp hx).1, (mem_fiber.mp hy).1, hd⟩,
          (mem_fiber.mp hx).2.trans (mem_fiber.mp hy).2.symm⟩
    let extra : Finset (V × V) := {(r,z),(z,r)}
    have hextra : extra.card = 2 := by simp [extra, hzr', hzr'.symm]
    have hstay {e : V × V} (he : e ∈ inEdges D s f \ E j) :
        e.1 ≠ z ∧ e.1 ≠ v ∧ e.2 ≠ z ∧ e.2 ≠ v := by
      obtain ⟨he, hne⟩ := mem_sdiff.mp he
      obtain ⟨⟨hx, hy, hd⟩, hxy⟩ := mem_inEdges.mp he
      have hnot : f e.1 ≠ j := fun hh => hne (mem_edges.mpr
        ⟨mem_fiber.mpr ⟨hx, hh⟩, mem_fiber.mpr ⟨hy, hxy.symm.trans hh⟩, hd⟩)
      have hx' : ¬ (e.1 = z ∨ e.1 = v) := fun h => hnot ((hjfiber hx).2 h)
      have hy' : ¬ (e.2 = z ∨ e.2 = v) := fun h => hnot (hxy.trans ((hjfiber hy).2 h))
      tauto
    have hds : Disjoint (inEdges D s f \ E j) extra := by
      apply disjoint_left.mpr
      intro e he he'
      obtain ⟨hx, _, hy, _⟩ := hstay he
      simp only [extra, mem_insert, mem_singleton] at he'
      rcases he' with rfl | rfl
      · exact hy rfl
      · exact hx rfl
    have hsub : (inEdges D s f \ E j) ∪ extra ⊆ inEdges D s f' := by
      intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨hxz, hxv, hyz, hyv⟩ := hstay he
        obtain ⟨h, heq⟩ := mem_inEdges.mp (mem_sdiff.mp he).1
        exact mem_inEdges.mpr ⟨h, by simpa [f', hxz, hxv, hyz, hyv] using heq⟩
      · simp only [extra, mem_insert, mem_singleton] at he
        have hrr := (hchange hr).2 (Or.inr rfl)
        have hzz := (hchange hz).2 (Or.inl rfl)
        rcases he with rfl | rfl
        · exact mem_inEdges.mpr ⟨⟨hr, hz, hrz⟩, hrr.trans hzz.symm⟩
        · exact mem_inEdges.mpr ⟨⟨hz, hr, hzr⟩, hzz.trans hrr.symm⟩
    have hgain : (inEdges D s f).card + 1 ≤ (inEdges D s f').card := by
      have h := card_le_card hsub
      rw [card_union_of_disjoint hds, card_sdiff_of_subset hEsub, hextra] at h
      have hle := card_le_card hEsub
      omega
    refine ⟨f', hnew, ?_⟩
    have hga : ((inEdges D s f).card : ℝ) + 1 ≤ (inEdges D s f').card := by
      exact_mod_cast hgain
    linarith
  · exact ⟨f, hf, by simp only [if_neg hdbl]; linarith⟩

private lemma simple_arc_bound (D : V → V → Prop) (s : Finset V)
    (hD : ∀ v, ¬ D v v) (hs : ∀ u ∈ s, ∀ v ∈ s, D u v → ¬ D v u) :
    2 * count D s s ≤ (s.card : ℝ) * (s.card - 1) := by
  let E := edges D s s
  let F := E.image Prod.swap
  have hcard : F.card = E.card := card_image_of_injective _ Prod.swap_injective
  have hdis : Disjoint E F := by
    refine disjoint_left.mpr fun e he hf => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
    obtain ⟨hu, hv, hp⟩ := mem_edges.mp hp
    exact hs _ hu _ hv hp (mem_edges.mp he).2.2
  let g (u : V) := (s.erase u).image (Prod.mk u)
  have hg (u : V) : (g u).card = (s.erase u).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hsub : E ∪ F ⊆ s.biUnion g := by
    have h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (u,v) ∈ s.biUnion g := by
      intro u hu v hv hne
      exact mem_biUnion.mpr ⟨u, hu, mem_image.mpr ⟨v, mem_erase.mpr ⟨hne.symm, hv⟩, rfl⟩⟩
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨hu, hv, hd⟩ := mem_edges.mp he
      exact h _ hu _ hv (fun he => hD e.1 (he ▸ hd))
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hu, hv, hd⟩ := mem_edges.mp hp
      exact h _ hv _ hu (fun he => hD p.1 (he ▸ hd))
  have hl := (card_le_card hsub).trans (card_biUnion_le : (s.biUnion g).card ≤ _)
  rw [card_union_of_disjoint hdis, hcard] at hl
  have hge : ∑ u ∈ s, (g u).card = s.card * (s.card - 1) := by
    trans ∑ _ ∈ s, (s.card - 1)
    · apply sum_congr rfl
      intro u hu
      rw [hg, card_erase_of_mem hu]
    · simp
  rw [hge] at hl
  by_cases hem : s = ∅
  · simp [hem, count, edges]
  have hpos : 1 ≤ s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
  have hreal : ((E.card : ℝ) + E.card) ≤ (s.card : ℝ) * (s.card - 1) := by
    exact_mod_cast hl
  change _ ≤ _ at hreal
  change 2 * (E.card : ℝ) ≤ _
  linarith

/-- Take one vertex of minimum internal outdegree from each component without
opposite arcs. The sum of their internal outdegrees is bounded by the same
quantity that the stars guarantee as internal arcs. -/
private lemma stars_and_representatives (D : V → V → Prop) (hD : ∀ v, ¬ D v v)
    (Y : Finset V) :
    ∃ (f : V → V) (U : Finset V) (L : ℝ),
      StarMap (underlying D hD) Y f ∧ U ⊆ Y ∧ 0 ≤ L ∧
      (Y.card : ℝ) = 2*L + U.card ∧
      L ≤ (inEdges D Y f).card ∧
      (∑ u ∈ U, count D {u} Y) ≤ L := by
  classical
  let G := underlying D hD
  let I := (G.induce (Y : Set V)).ConnectedComponent
  have : Fintype I := Fintype.ofFinite _
  let C := compVerts G Y
  let J : Finset I := univ.filter (fun i =>
    ¬ ∃ u ∈ C i, ∃ v ∈ C i, D u v ∧ D v u)
  have hpart : (univ : Finset I).biUnion C = Y := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
      exact compVerts_subset G Y i hi
    · intro hv
      obtain ⟨i, hi⟩ := compVerts_cover G hv
      exact mem_biUnion.mpr ⟨i, mem_univ i, hi⟩
  have hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint C :=
    fun i _ j _ h => compVerts_disjoint G Y h
  have hcc (i : I) := compVerts_connected G Y i
  choose fi hfi hcount using fun i : I => connected_stars D hD (C i) (hcc i)
  let f (v : V) := match compTag G Y v with
    | none => v
    | some i => fi i v
  have hf {i : I} {v : V} (hv : v ∈ C i) : f v = fi i v := by
    unfold f
    rw [mem_compVerts.mp hv]
  have hmap : StarMap G Y f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi⟩ := compVerts_cover G hv
      rw [hf hi]
      exact compVerts_subset G Y i ((hfi i).mem v hi)
    · intro v hv
      obtain ⟨i, hi⟩ := compVerts_cover G hv
      rw [hf hi, hf ((hfi i).mem v hi), (hfi i).idempotent v hi]
    · intro v hv
      obtain ⟨i, hi⟩ := compVerts_cover G hv
      rw [hf hi]
      exact (hfi i).adj v hi
    · intro u hu v hv he huf hvf hadj
      obtain ⟨i, hi⟩ := compVerts_cover G hu
      have hj := compVerts_adj hi hv hadj
      simp only [hf hi, hf hj] at he huf hvf
      exact (hfi i).independent u hi v hj he huf hvf hadj
  have hne (i : I) : (C i).Nonempty := by
    obtain ⟨v⟩ := (hcc i).nonempty
    exact ⟨v.1, v.2⟩
  choose rep hrep hmin using fun i : I =>
    exists_min_image (C i) (fun u => count D {u} (C i)) (hne i)
  let U := J.image rep
  have hU : U ⊆ Y := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact compVerts_subset G Y i (hrep i)
  have hrepinj : Set.InjOn rep (↑J : Set I) := by
    intro i hi j hj he
    by_contra h
    exact disjoint_left.mp (compVerts_disjoint G Y h) (hrep i) (he ▸ hrep j)
  have hUcard : U.card = J.card := card_image_of_injOn hrepinj
  have hle : U.card ≤ Y.card := card_le_card hU
  let L : ℝ := ((Y.card : ℝ) - U.card)/2
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)) (by norm_num)
  have hLc : (Y.card : ℝ) = 2*L + U.card := by dsimp [L]; ring
  have hYsum : ∑ i : I, ((C i).card : ℝ) = Y.card := by
    rw [← Nat.cast_sum, ← card_biUnion hdis, hpart]
  have hJsum : ∑ i : I, (if i ∈ J then (1 : ℝ) else 0) = U.card := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, hUcard]
    have he : (univ.filter (· ∈ J) : Finset I) = J := by ext i; simp
    rw [he]
  have hrepsum (i : I) : count D {rep i} Y = count D {rep i} (C i) := by
    unfold count
    apply congrArg (fun E : Finset (V × V) => (E.card : ℝ))
    ext e
    simp only [mem_edges, mem_singleton]
    constructor
    · rintro ⟨he, hv, hd⟩
      exact ⟨he, compVerts_adj (hrep i) hv (Or.inl (he ▸ hd)), hd⟩
    · rintro ⟨he, hv, hd⟩
      exact ⟨he, compVerts_subset G Y i hv, hd⟩
  have hrepbound (i : I) (hi : i ∈ J) :
      2 * count D {rep i} Y ≤ ((C i).card : ℝ) - 1 := by
    rw [hrepsum]
    have hb (u : V) (hu : u ∈ C i) (v : V) (hv : v ∈ C i) (h : D u v) : ¬ D v u :=
      fun h' => (mem_filter.mp hi).2 ⟨u, hu, v, hv, h, h'⟩
    have hbound := simple_arc_bound D (C i) hD hb
    have hmin' : ((C i).card : ℝ)*count D {rep i} (C i) ≤ count D (C i) (C i) := by
      rw [count_out D (C i) (C i), ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (hmin i)
    have hcard : (0 : ℝ) < (C i).card := Nat.cast_pos.mpr (card_pos.mpr (hne i))
    apply le_of_mul_le_mul_left _ hcard
    nlinarith only [hmin', hbound]
  have hrepTotal : ∑ u ∈ U, count D {u} Y ≤ L := by
    rw [sum_image hrepinj]
    have hh : ∑ i : I, (if i ∈ J then 2 * count D {rep i} Y else 0) ≤
        ∑ i : I, (((C i).card : ℝ) - if i ∈ J then 1 else 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ J
      · simpa only [if_pos hi] using hrepbound i hi
      · simp [hi]
    rw [sum_ite, sum_const_zero, add_zero, ← mul_sum, sum_sub_distrib, hYsum, hJsum] at hh
    have he : (univ.filter (· ∈ J) : Finset I) = J := by ext i; simp
    rw [he] at hh
    linarith
  let E := fun i => inEdges D (C i) (fi i)
  have hEdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint E := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro e hi hj
    exact disjoint_left.mp (compVerts_disjoint G Y h)
      (mem_inEdges.mp hi).1.1 (mem_inEdges.mp hj).1.1
  have hEs : (univ : Finset I).biUnion E ⊆ inEdges D Y f := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    obtain ⟨⟨hu, hv, hd⟩, h⟩ := mem_inEdges.mp hi
    exact mem_inEdges.mpr
      ⟨⟨compVerts_subset G Y i hu, compVerts_subset G Y i hv, hd⟩, by rwa [hf hu, hf hv]⟩
  have hg : (∑ i : I, ((E i).card : ℝ)) ≤ (inEdges D Y f).card := by
    rw [← Nat.cast_sum, ← card_biUnion hEdis]
    exact Nat.cast_le.mpr (card_le_card hEs)
  have hcon : (∑ i : I, (((C i).card : ℝ) - (if i ∈ J then 1 else 0))) ≤
      ∑ i : I, 2 * ((E i).card : ℝ) := by
    apply sum_le_sum
    intro i _
    by_cases hi : ∃ u ∈ C i, ∃ v ∈ C i, D u v ∧ D v u
    · have hJ' : i ∉ J := fun hj => (mem_filter.mp hj).2 hi
      simpa only [if_neg hJ', if_pos hi, sub_zero, E] using hcount i
    · have hJ' : i ∈ J := mem_filter.mpr ⟨mem_univ i, hi⟩
      simpa only [if_pos hJ', if_neg hi, E] using hcount i
  rw [sum_sub_distrib, hYsum, hJsum, ← mul_sum] at hcon
  exact ⟨f, U, L, hmap, hU, hL, hLc, by linarith, hrepTotal⟩

open MeasureTheory ProbabilityTheory

variable [Fintype V]

private lemma finite_memLp {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (p : ℝ≥0∞) : MemLp f p μ := by
  apply MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ ω, ‖f ω‖)
  exact Filter.Eventually.of_forall (fun ω => single_le_sum (fun _ _ => norm_nonneg _) (mem_univ ω))

private lemma finite_integrable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    Integrable f μ := (finite_memLp μ f 1).integrable (by simp)

private def coinWeight (p : ℝ) (i : Fin 3) : ℝ := if i=0 then 1-2*p else p

private def coin (p : ℝ) : Measure (Fin 3) :=
  ∑ i : Fin 3, ENNReal.ofReal (coinWeight p i) • Measure.dirac i

private lemma coinWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (i : Fin 3) :
    0 ≤ coinWeight p i := by
  unfold coinWeight
  split <;> linarith

private lemma coin_prob {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    IsProbabilityMeasure (coin p) := by
  constructor
  unfold coin
  rw [Measure.finsetSum_apply univ _ Set.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => coinWeight_nonneg hp hp' i)]
  have hs : ∑ i : Fin 3, coinWeight p i = 1 := by
    simp [coinWeight, Fin.sum_univ_succ]
  simp [hs]

private lemma coin_integral {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (f : Fin 3 → ℝ) :
    ∫ i, f i ∂coin p = (1-2*p)*f 0 + p*f 1 + p*f 2 := by
  unfold coin
  rw [integral_finsetSum_measure (fun i _ =>
    (finite_integrable (Measure.dirac i) f).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (coinWeight_nonneg hp hp' _),
    smul_eq_mul]
  simp [coinWeight, Fin.sum_univ_succ, add_assoc]

private def draw (V : Type*) [Fintype V] (p : ℝ) : Measure (V → Fin 3) :=
  Measure.pi (fun _ : V => coin p)

omit [DecidableEq V] in
private lemma draw_integral {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (j : V) (f : Fin 3 → ℝ) :
    ∫ ω, f (ω j) ∂draw V p = (1-2*p)*f 0 + p*f 1 + p*f 2 := by
  have : IsProbabilityMeasure (coin p) := coin_prob hp hp'
  have hm := measurePreserving_eval (fun _ : V => coin p) j
  change MeasurePreserving (Function.eval j) (draw V p) (coin p) at hm
  rw [← coin_integral hp hp', ← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable).symm

omit [DecidableEq V] in
private lemma draw_indep {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    iIndepFun (fun (j : V) (ω : V → Fin 3) => ω j) (draw V p) := by
  have : IsProbabilityMeasure (coin p) := coin_prob hp hp'
  exact iIndepFun_pi (X := fun _ : V => id) (fun _ => measurable_id.aemeasurable)

private def Depends (S : Finset V) (f : (V → Fin 3) → ℝ) : Prop :=
  ∀ ω ξ : V → Fin 3, (∀ j ∈ S, ω j = ξ j) → f ω = f ξ

private lemma indep_of_disjoint {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    {s t : Finset V} (h : Disjoint s t) {f g : (V → Fin 3) → ℝ}
    (hf : Depends s f) (hg : Depends t g) :
    f ⟂ᵢ[draw V p] g := by
  let extend (s : Finset V) (ω : s → Fin 3) (v : V) :=
    if hv : v ∈ s then ω ⟨v,hv⟩ else 0
  have he (s : Finset V) (f : (V → Fin 3) → ℝ) (hf : Depends s f) :
      f = (f ∘ extend s) ∘ (fun ω => s.restrict ω) := by
    funext ω
    apply hf
    intro i hi
    simp [extend, hi]
  have hI := (draw_indep (V := V) hp hp').indepFun_finset s t h
    (fun i => measurable_pi_apply i)
  rw [he s f hf, he t g hg]
  exact hI.comp (measurable_of_finite _) (measurable_of_finite _)

/-- Only pairs of arcs sharing a random coordinate can contribute to the
variance. Each arc uses at most two coordinates. -/
private lemma variance_local {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    {E : Finset (V × V)} (deps : V × V → Finset V)
    (F : V × V → (V → Fin 3) → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hdeps : ∀ e ∈ E, (deps e).card ≤ 2 ∧ Depends (deps e) (F e))
    (hsize : ∀ v, ((E.filter (fun e => v ∈ deps e)).card : ℝ) ≤ K)
    (hF : ∀ e ∈ E, ∀ ω, 0 ≤ F e ω ∧ F e ω ≤ 1) :
    Var[fun ω => ∑ e ∈ E, F e ω; draw V p] ≤ 2*K*E.card := by
  let μ := draw V p
  have : IsProbabilityMeasure (coin p) := coin_prob hp hp'
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hmem (f : (V → Fin 3) → ℝ) := finite_memLp μ f 2
  have hmean (e : V × V) (he : e ∈ E) : 0 ≤ ∫ ω, F e ω ∂μ :=
    integral_nonneg (fun ω => (hF e he ω).1)
  have hc (e e' : V × V) (he : e ∈ E) (he' : e' ∈ E) :
      cov[F e, F e'; μ] ≤ ∑ j ∈ deps e, if j ∈ deps e' then (1 : ℝ) else 0 := by
    by_cases h : Disjoint (deps e) (deps e')
    · have hcov := (indep_of_disjoint hp hp' h (hdeps e he).2 (hdeps e' he').2).covariance_eq_zero
          (hmem _) (hmem _)
      rw [hcov]
      exact sum_nonneg fun _ _ => by split <;> norm_num
    · obtain ⟨j, hj, hj'⟩ : ∃ j ∈ deps e, j ∈ deps e' := by
        simpa [disjoint_left] using h
      have hh : (1 : ℝ) ≤ ∑ j ∈ deps e, if j ∈ deps e' then 1 else 0 := by
        simpa [hj'] using
          (single_le_sum (f := fun j => if j ∈ deps e' then (1 : ℝ) else 0)
            (fun _ _ => by split <;> norm_num) hj)
      refine le_trans ?_ hh
      rw [covariance_eq_sub (hmem _) (hmem _)]
      refine sub_le_iff_le_add.mpr (le_trans ?_ (le_add_of_nonneg_right
        (mul_nonneg (hmean e he) (hmean e' he'))))
      have hh' := integral_mono (finite_integrable μ (F e * F e')) (integrable_const (1 : ℝ))
        (fun ω => mul_le_one₀ (hF e he ω).2 (hF e' he' ω).1 (hF e' he' ω).2)
      simpa using hh'
  have hfSum : (fun ω => ∑ e ∈ E, F e ω) = ∑ e ∈ E, F e := by ext ω; simp
  rw [hfSum, variance_sum' (fun e _ => hmem (F e))]
  calc
    _ ≤ ∑ e ∈ E, ∑ e' ∈ E, ∑ j ∈ deps e, if j ∈ deps e' then (1 : ℝ) else 0 :=
      sum_le_sum fun e he => sum_le_sum fun e' he' => hc e e' he he'
    _ ≤ 2*K*E.card := by
      rw [mul_comm (2*K), ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro e he
      rw [sum_comm]
      calc
        _ ≤ ∑ _ ∈ deps e, K := by
          apply sum_le_sum
          intro j _
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
          exact hsize j
        _ ≤ 2*K := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hdeps e he).1) hK

private lemma choose_near_means {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F G : Ω → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hvar : Var[F; μ] + Var[G; μ] < a^2) :
    ∃ ω, (∫ x, F x ∂μ) - a ≤ F ω ∧ (∫ x, G x ∂μ) - a ≤ G ω := by
  by_contra! h
  let f := fun ω => (F ω - ∫ x, F x ∂μ)^2
  let g := fun ω => (G ω - ∫ x, G x ∂μ)^2
  have hge (ω : Ω) : a^2 ≤ f ω + g ω := by
    specialize h ω
    by_cases hf : F ω < (∫ x, F x ∂μ) - a
    · dsimp [f, g]
      have hle : a ≤ -(F ω - ∫ x, F x ∂μ) := by linarith
      have := pow_le_pow_left₀ ha hle 2
      nlinarith [sq_nonneg (G ω - ∫ x, G x ∂μ)]
    · have hg := h (le_of_not_gt hf)
      dsimp [f, g]
      have hle : a ≤ -(G ω - ∫ x, G x ∂μ) := by linarith
      have := pow_le_pow_left₀ ha hle 2
      nlinarith [sq_nonneg (F ω - ∫ x, F x ∂μ)]
  have h := integral_mono (integrable_const (a^2)) (finite_integrable μ (f+g)) hge
  have he : (∫ ω, f ω + g ω ∂μ) = Var[F; μ] + Var[G; μ] := by
    rw [integral_add (finite_integrable μ f) (finite_integrable μ g),
      variance_eq_integral (measurable_of_finite F).aemeasurable,
      variance_eq_integral (measurable_of_finite G).aemeasurable]
  change (∫ _ : Ω, a^2 ∂μ) ≤ (∫ ω, f ω + g ω ∂μ) at h
  simp [he, not_le.mpr hvar] at h

private def bit (center : Bool) (i : Fin 3) : ℝ :=
  if i = (if center then 1 else 2) then 1 else 0

private def label (Y T : Finset V) (f : V → V) (u : V) (ω : V → Fin 3) : ℝ :=
  if u ∈ Y then bit (decide (u = f u)) (ω (f u)) else if u ∈ T then 0 else 1

private def crossing (Y T : Finset V) (f : V → V) (u v : V) (ω : V → Fin 3) : ℝ :=
  (1-label Y T f u ω)*label Y T f v ω

omit [Fintype V] in
private lemma label_bit (Y T : Finset V) (f : V → V) (u : V) (ω : V → Fin 3) :
    label Y T f u ω = 0 ∨ label Y T f u ω = 1 := by
  unfold label bit
  split <;> split <;> simp <;> exact (em _).symm

omit [Fintype V] in
private lemma crossing_bounds (Y T : Finset V) (f : V → V) (u v : V) (ω : V → Fin 3) :
    0 ≤ crossing Y T f u v ω ∧ crossing Y T f u v ω ≤ 1 := by
  rcases label_bit Y T f u ω with h | h <;> rcases label_bit Y T f v ω with h' | h' <;>
    norm_num [crossing, h, h']

omit [Fintype V] in
private lemma deps_crossing (Y T : Finset V) (f : V → V) (u v : V) :
    Depends (({u,v} ∩ Y).image f) (crossing Y T f u v) := by
  intro ω ξ h
  have hw (w : V) (hw : w ∈ ({u,v} : Finset V)) :
      label Y T f w ω = label Y T f w ξ := by
    by_cases hY : w ∈ Y
    · simp [label, hY, h _ (mem_image_of_mem _ (mem_inter.mpr ⟨hw, hY⟩))]
    · simp [label, hY]
  rw [crossing, crossing, hw u (by simp), hw v (by simp)]

private lemma edge_mean {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (Y T : Finset V) (f : V → V) (u v : V)
    (hne : u ≠ v) (hY : u ∈ Y ∨ v ∈ Y)
    (hs : u ∈ Y → v ∈ Y → f u = f v → u = f u ∨ v = f v) :
    (∫ ω, crossing Y T f u v ω ∂draw V p) =
      (if u ∈ T ∧ u ∉ Y ∧ v ∈ Y then p else 0) +
      (if u ∈ Y ∧ v ∉ Y ∧ v ∉ T then 1-p else 0) +
      (if u ∈ Y ∧ v ∈ Y then p*(1-p) else 0) +
      (if u ∈ Y ∧ v ∈ Y ∧ f u = f v then p^2 else 0) := by
  let μ := draw V p
  have : IsProbabilityMeasure (coin p) := coin_prob hp hp'
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hb (j : V) (b : Bool) : (∫ ω, bit b (ω j) ∂μ) = p := by
    rw [draw_integral hp hp']
    cases b <;> simp [bit]
  have hc (j : V) (b : Bool) : (∫ ω, 1-bit b (ω j) ∂μ) = 1-p := by
    rw [integral_sub (integrable_const _) (finite_integrable μ _), hb]
    simp
  by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y
  · have he : (fun ω => crossing Y T f u v ω) =
        (fun ω => (1-bit (decide (u = f u)) (ω (f u))) *
          bit (decide (v = f v)) (ω (f v))) := by ext ω; simp [crossing, label, hu, hv]
    rw [he]
    simp only [hu, hv, not_true_eq_false, false_and, and_false, true_and, if_false, if_true,
      zero_add]
    by_cases hf : f u = f v
    · have hnot : ¬ (u = f u ∧ v = f v) := fun h =>
        hne (h.1.trans (hf.trans h.2.symm))
      rw [← hf]
      rw [draw_integral hp hp' (f u) (fun i => (1-bit (decide (u=f u)) i)*bit (decide (v=f u)) i)]
      rcases hs hu hv hf with h | h
      · have hh : v ≠ f v := fun hv => hnot ⟨h, hv⟩
        have hvr : v ≠ f u := hf ▸ hh
        rw [show decide (u = f u) = true from decide_eq_true h,
          show decide (v = f u) = false from decide_eq_false hvr]
        simp [bit, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
        ring
      · have hh : u ≠ f u := fun hu => hnot ⟨hu, h⟩
        have hvr : v = f u := h.trans hf.symm
        rw [show decide (u = f u) = false from decide_eq_false hh,
          show decide (v = f u) = true from decide_eq_true hvr]
        simp [bit, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
        ring
    · simp only [hf, if_false, add_zero]
      have hI := ((draw_indep (V := V) hp hp').indepFun hf).comp
        (measurable_of_finite (fun i => 1-bit (decide (u=f u)) i))
        (measurable_of_finite (bit (decide (v=f v))))
      have hprod := hI.integral_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable
      simp only [Pi.mul_apply, Function.comp_apply] at hprod
      rw [hprod]
      change (∫ ω, 1-bit (decide (u=f u)) (ω (f u)) ∂μ) *
        (∫ ω, bit (decide (v=f v)) (ω (f v)) ∂μ) = _
      rw [hc, hb]
      ring
  · by_cases ht : v ∈ T
    · simp [crossing, label, hu, hv, ht]
    · simpa [crossing, label, hu, hv, ht] using hc (f u) (decide (u=f u))
  · by_cases ht : u ∈ T
    · simpa [crossing, label, hu, hv, ht] using hb (f v) (decide (v=f v))
    · simp [crossing, label, hu, hv, ht]
  · exact (hY.elim hu hv).elim

omit [Fintype V] [DecidableEq V] in
private lemma weighted_sum {E : Finset (V × V)} {P : (V × V) → Prop} [DecidablePred P] (x : ℝ) :
    (∑ e ∈ E, if P e then x else 0) = (E.filter P).card * x := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]

private lemma mean_cut (D : V → V → Prop) (hD : ∀ v, ¬ D v v)
    (Y T : Finset V) (f : V → V) (hf : StarMap (underlying D hD) Y f)
    (hT : T ⊆ Yᶜ) (hX : ∀ u ∉ Y, ∀ v ∉ Y, ¬ D u v)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    (∫ ω, ∑ e ∈ edges D univ univ, crossing Y T f e.1 e.2 ω ∂draw V p) =
      expect (fun u => count D {u} Y) (fun u => count D Y {u})
        Yᶜ T (count D Y Y) (inEdges D Y f).card p := by
  let μ := draw V p
  have : IsProbabilityMeasure (coin p) := coin_prob hp hp'
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  change (∫ ω, ∑ e ∈ edges D univ univ, crossing Y T f e.1 e.2 ω ∂μ) = _
  rw [integral_finsetSum _ (fun _ _ => finite_integrable μ _)]
  let E := edges D univ univ
  have hgn (e : V × V) (he : e ∈ E) : e.1 ∈ Y ∨ e.2 ∈ Y := by
    by_contra! h
    exact hX _ h.1 _ h.2 (mem_edges.mp he).2.2
  have hh (e : V × V) (he : e ∈ E) := edge_mean hp hp' Y T f e.1 e.2
    (fun h => hD e.1 (h ▸ (mem_edges.mp he).2.2)) (hgn e he)
    (fun hu hv h => or_iff_not_imp_left.mpr fun hne => by
      by_contra hne'
      exact hf.independent _ hu _ hv h hne hne' (Or.inl (mem_edges.mp he).2.2))
  rw [sum_congr rfl hh]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp only [weighted_sum]
  have ht (u : V) (hu : u ∈ T) : u ∉ Y := mem_compl.mp (hT hu)
  have he₁ : E.filter (fun e => e.1 ∈ T ∧ e.1 ∉ Y ∧ e.2 ∈ Y) = edges D T Y := by
    ext e
    simp only [E, mem_filter, mem_edges, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2.1,h.2.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,ht _ h.1,h.2.1⟩⟩
  have he₂ : E.filter (fun e => e.1 ∈ Y ∧ e.2 ∉ Y ∧ e.2 ∉ T) = edges D Y (Yᶜ \ T) := by
    ext e
    simp only [E, mem_filter, mem_edges, mem_univ, true_and, mem_sdiff, mem_compl]
    tauto
  have he₃ : E.filter (fun e => e.1 ∈ Y ∧ e.2 ∈ Y) = edges D Y Y := by
    ext e
    simp only [E, mem_filter, mem_edges, mem_univ, true_and]
    tauto
  have he₄ : E.filter (fun e => e.1 ∈ Y ∧ e.2 ∈ Y ∧ f e.1 = f e.2) = inEdges D Y f := by
    ext e
    simp only [E, mem_filter, mem_edges, mem_univ, true_and, mem_inEdges]
    tauto
  rw [he₁, he₂, he₃, he₄]
  unfold expect
  rw [← count_out, ← count_in]
  unfold count
  ring

private lemma cut_of_labels (D : V → V → Prop) (Y T : Finset V) (f : V → V) (ω : V → Fin 3) :
    let S := univ.filter (fun v => label Y T f v ω = 0)
    count D S Sᶜ = ∑ e ∈ edges D univ univ, crossing Y T f e.1 e.2 ω := by
  dsimp only
  let S := univ.filter (fun v => label Y T f v ω = 0)
  have he (e : V × V) : crossing Y T f e.1 e.2 ω =
      if e.1 ∈ S ∧ e.2 ∉ S then 1 else 0 := by
    rcases label_bit Y T f e.1 ω with h | h <;> rcases label_bit Y T f e.2 ω with h' | h' <;>
      norm_num [crossing, S, h, h']
  simp_rw [he]
  rw [weighted_sum, mul_one]
  unfold count
  apply congrArg (fun E : Finset (V × V) => (E.card : ℝ))
  ext e
  simp only [S, mem_edges, mem_filter, mem_univ, true_and, mem_compl]
  tauto

private def reverse (D : V → V → Prop) : V → V → Prop := fun u v => D v u

omit [Fintype V] in
private lemma reverse_edges (D : V → V → Prop) (S T : Finset V) :
    edges (reverse D) S T = (edges D T S).image Prod.swap := by
  ext e
  constructor
  · intro he
    obtain ⟨hu, hv, hd⟩ := mem_edges.mp he
    exact mem_image.mpr ⟨e.swap, mem_edges.mpr ⟨hv,hu,hd⟩, Prod.swap_swap _⟩
  · rintro he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨hu, hv, hd⟩ := mem_edges.mp hp
    exact mem_edges.mpr ⟨hv,hu,hd⟩

omit [Fintype V] in
private lemma reverse_count (D : V → V → Prop) (S T : Finset V) :
    count (reverse D) S T = count D T S := by
  unfold count
  rw [reverse_edges, card_image_of_injective _ Prod.swap_injective]

omit [Fintype V] in
private lemma reverse_internal (D : V → V → Prop) (Y : Finset V) (f : V → V) :
    inEdges (reverse D) Y f = (inEdges D Y f).image Prod.swap := by
  ext e
  constructor
  · intro he
    obtain ⟨⟨hu, hv, hd⟩, h⟩ := mem_inEdges.mp he
    exact mem_image.mpr ⟨e.swap, mem_inEdges.mpr ⟨⟨hv,hu,hd⟩,h.symm⟩, Prod.swap_swap _⟩
  · rintro he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨⟨hu, hv, hd⟩, h⟩ := mem_inEdges.mp hp
    exact mem_inEdges.mpr ⟨⟨hv,hu,hd⟩,h.symm⟩

private lemma incident_bound (D : V → V → Prop) (s : Finset V) :
    (((edges D univ univ).filter (fun e => e.1 ∈ s ∨ e.2 ∈ s)).card : ℝ)
      ≤ ∑ v ∈ s, degree D v := by
  have he : (edges D univ univ).filter (fun e => e.1 ∈ s ∨ e.2 ∈ s) =
      edges D s univ ∪ edges D univ s := by
    ext e
    simp only [mem_filter, mem_edges, mem_univ, true_and, mem_union]
    tauto
  rw [he]
  have h : ((edges D s univ ∪ edges D univ s).card : ℝ) ≤
      count D s univ + count D univ s := by
    unfold count
    exact_mod_cast card_union_le (edges D s univ) (edges D univ s)
  unfold degree
  rwa [sum_add_distrib, ← count_out, ← count_in]

/-- Replace a star of large total degree by its singleton vertices. All of its
internal arcs are incident to its centre, so each replacement loses at most
the maximum degree of the vertices under consideration. -/
private lemma trim_stars (D : V → V → Prop) (hD : ∀ v, ¬ D v v) (Y : Finset V)
    (f : V → V) (hf : StarMap (underlying D hD) Y f)
    (Δ K : ℝ) (hΔ : 0 ≤ Δ) (hK : 0 < K) (hΔK : Δ ≤ K)
    (hdeg : ∀ v ∈ Y, degree D v ≤ Δ) :
    ∃ f' : V → V, StarMap (underlying D hD) Y f' ∧
      (∀ j, ∑ v ∈ fiber Y f' j, degree D v ≤ K) ∧
      ((inEdges D Y f).card : ℝ) - 2*count D univ univ * Δ/K ≤ (inEdges D Y f').card := by
  let C := fiber Y f
  let w (j : V) := ∑ v ∈ C j, degree D v
  let B := Y.filter (fun j => K < w j)
  let f' (v : V) := if f v ∈ B then v else f v
  have hw (j : V) : 0 ≤ w j := sum_nonneg fun v _ => degree_nonneg D v
  have hs : ∑ j ∈ Y, w j ≤ 2*count D univ univ := by
    dsimp only [w, C, fiber]
    rw [sum_fiberwise_of_maps_to hf.mem, ← degree_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun v _ _ => degree_nonneg D v)
  have hc : K*(B.card : ℝ) ≤ 2*count D univ univ := by
    calc
      K*(B.card : ℝ) = ∑ _ ∈ B, K := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ B, w j := sum_le_sum fun j hj => (mem_filter.mp hj).2.le
      _ ≤ ∑ j ∈ Y, w j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hw j)
      _ ≤ _ := hs
  have hnot (v : V) (hv : v ∈ Y) (h : f v ∉ B) : f' (f v) = f v := by
    simp only [f', hf.idempotent v hv, if_neg h]
  have hf' : StarMap (underlying D hD) Y f' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      unfold f'
      split
      · exact hv
      · exact hf.mem v hv
    · intro v hv
      by_cases h : f v ∈ B
      · rw [show f' v = v from if_pos h, show f' v = v from if_pos h]
      · rw [show f' v = f v from if_neg h, hnot v hv h]
    · intro v hv
      by_cases h : f v ∈ B
      · exact Or.inl (if_pos h).symm
      · rw [show f' v = f v from if_neg h]
        exact hf.adj v hv
    · intro u hu v hv he huf hvf
      have hub : f u ∉ B := fun h => huf (if_pos h).symm
      have hvb : f v ∉ B := fun h => hvf (if_pos h).symm
      simp only [f', if_neg hub, if_neg hvb] at he huf hvf
      exact hf.independent u hu v hv he huf hvf
  have hsmall (j : V) : ∑ v ∈ fiber Y f' j, degree D v ≤ K := by
    by_cases h : j ∈ B
    · have hsub : fiber Y f' j ⊆ {j} := by
        intro v hv
        obtain ⟨hvy, hvf⟩ := mem_fiber.mp hv
        by_cases hb : f v ∈ B
        · simpa [f', hb] using hvf
        · exact False.elim (hb (((if_neg hb : f' v = f v).symm.trans hvf).symm ▸ h))
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => degree_nonneg D v)).trans
        (by simpa using (hdeg j (mem_filter.mp h).1).trans hΔK)
    by_cases ht : j ∈ Y ∧ f j ∉ B
    · have hsub : fiber Y f' j ⊆ C j := by
        intro v hv
        obtain ⟨hvy, hvf⟩ := mem_fiber.mp hv
        by_cases hb : f v ∈ B
        · have hvj : v = j := (if_pos hb : f' v = v).symm.trans hvf
          exact False.elim (ht.2 (hvj ▸ hb))
        · exact mem_fiber.mpr ⟨hvy, (if_neg hb : f' v = f v).symm.trans hvf⟩
      have hwj : w j ≤ K := le_of_not_gt (fun hf => h (mem_filter.mpr ⟨ht.1,hf⟩))
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => degree_nonneg D v)).trans hwj
    · have hsub : fiber Y f' j ⊆ {j} := by
        intro v hv
        obtain ⟨hvy, hvf⟩ := mem_fiber.mp hv
        by_cases hb : f v ∈ B
        · simpa [f', hb] using hvf
        · have hvj := (if_neg hb : f' v = f v).symm.trans hvf
          have hfj : f j = j := by rw [← hvj, hf.idempotent v hvy]
          exact False.elim (ht ⟨hvj ▸ hf.mem v hvy, by simpa [hfj] using h⟩)
      by_cases hj : j ∈ Y
      · exact (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => degree_nonneg D v)).trans
          (by simpa using (hdeg j hj).trans hΔK)
      · have he : fiber Y f' j = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro v hv
          have hvj : v = j := by simpa using hsub hv
          exact hj (hvj ▸ (mem_fiber.mp hv).1)
        simp [he, hK.le]
  let E := inEdges D Y f
  let G (j : V) := edges D (C j) (C j)
  have hpart : E ⊆ inEdges D Y f' ∪ B.biUnion G := by
    intro e he
    obtain ⟨h, hfib⟩ := mem_inEdges.mp he
    by_cases hb : f e.1 ∈ B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f e.1, hb,
        mem_edges.mpr ⟨mem_fiber.mpr ⟨h.1,rfl⟩, mem_fiber.mpr ⟨h.2.1,hfib.symm⟩, h.2.2⟩⟩)
    · exact mem_union_left _ (mem_inEdges.mpr ⟨h, by simp only [f', hfib, if_neg (hfib ▸ hb)]⟩)
  have hcentral (j : V) (hj : j ∈ B) : ((G j).card : ℝ) ≤ Δ := by
    have H : G j ⊆ (edges D univ univ).filter (fun e => e.1 ∈ ({j} : Finset V) ∨ e.2 ∈ ({j} : Finset V)) := by
      intro e he
      obtain ⟨hu, hv, hd⟩ := mem_edges.mp he
      obtain ⟨hu', hfu⟩ := mem_fiber.mp hu
      obtain ⟨hv', hfv⟩ := mem_fiber.mp hv
      refine mem_filter.mpr ⟨mem_edges.mpr ⟨mem_univ _, mem_univ _, hd⟩, ?_⟩
      simp only [mem_singleton]
      by_contra! h
      exact hf.independent _ hu' _ hv' (hfu.trans hfv.symm)
        (hfu.symm ▸ h.1) (hfv.symm ▸ h.2) (Or.inl hd)
    exact (Nat.cast_le.mpr (card_le_card H)).trans
      ((incident_bound D {j}).trans (by simpa using hdeg j (mem_filter.mp hj).1))
  have hloss : ((B.biUnion G).card : ℝ) ≤ 2*count D univ univ * Δ/K := by
    calc
      _ ≤ ∑ j ∈ B, ((G j).card : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ ∈ B, Δ := sum_le_sum hcentral
      _ = (B.card : ℝ)*Δ := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply (le_div_iff₀ hK).2
        nlinarith only [mul_le_mul_of_nonneg_right hc hΔ]
  refine ⟨f', hf', hsmall, ?_⟩
  have h := (card_le_card hpart).trans (card_union_le _ _)
  have hh : (E.card : ℝ) ≤ (inEdges D Y f').card + (B.biUnion G).card := by exact_mod_cast h
  linarith

private lemma realize_cuts (D : V → V → Prop) (hD : ∀ v, ¬ D v v)
    (Y T : Finset V) (f : V → V)
    (hT : T ⊆ Yᶜ) (hX : ∀ u ∉ Y, ∀ v ∉ Y, ¬ D u v)
    (hf : StarMap (underlying D hD) Y f)
    (p K a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hsmall : ∀ j, ∑ v ∈ fiber Y f j, degree D v ≤ K)
    (hvar : 4*K*count D univ univ < a^2) :
    ∃ S : Finset V,
      let L := ((inEdges D Y f).card : ℝ)
      let o := fun u => count D {u} Y
      let i := fun u => count D Y {u}
      let g := count D Y Y
      expect o i Yᶜ T g L p - a ≤ count D S Sᶜ ∧
      expect i o Yᶜ T g L p - a ≤ count D Sᶜ S := by
  let μ := draw V p
  have : IsProbabilityMeasure (coin p) := coin_prob hp hp'
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let E := edges D univ univ
  let deps (e : V × V) := ({e.1,e.2} ∩ Y).image f
  let F (e : V × V) := crossing Y T f e.1 e.2
  let G (e : V × V) := crossing Y T f e.2 e.1
  let U (ω : V → Fin 3) := ∑ e ∈ E, F e ω
  let W (ω : V → Fin 3) := ∑ e ∈ E, G e ω
  have hsize (e : V × V) : (deps e).card ≤ 2 :=
    (card_image_le.trans (card_le_card inter_subset_left)).trans (card_insert_le _ _ |>.trans_eq (by simp))
  have hsame (e : V × V) :
      ({e.2,e.1} ∩ Y : Finset V).image f = deps e := by rw [pair_comm]
  have hdep (j : V) :
      ((E.filter (fun e => j ∈ deps e)).card : ℝ) ≤ K := by
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans ((incident_bound D (fiber Y f j)).trans (hsmall j))
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    obtain ⟨v,hv,hev⟩ := mem_image.mp hj
    obtain ⟨hv',hvy⟩ := mem_inter.mp hv
    simp only [mem_insert, mem_singleton] at hv'
    exact mem_filter.mpr ⟨he, hv'.elim (fun h => Or.inl (h ▸ mem_fiber.mpr ⟨hvy,hev⟩))
      (fun h => Or.inr (h ▸ mem_fiber.mpr ⟨hvy,hev⟩))⟩
  have hvU : Var[U; μ] ≤ 2*K*E.card :=
    variance_local hp hp' deps F K hK
      (fun e _ => ⟨hsize e, deps_crossing Y T f e.1 e.2⟩) hdep
      (fun e _ => crossing_bounds Y T f e.1 e.2)
  have hvW : Var[W; μ] ≤ 2*K*E.card :=
    variance_local hp hp' deps G K hK
      (fun e _ => ⟨hsize e, hsame e ▸ deps_crossing Y T f e.2 e.1⟩) hdep
      (fun e _ => crossing_bounds Y T f e.2 e.1)
  have hev : Var[U; μ] + Var[W; μ] < a^2 := by
    change 4*K*(E.card : ℝ) < a^2 at hvar
    linarith
  obtain ⟨ω, h₁, h₂⟩ := choose_near_means μ U W a ha hev
  let S := univ.filter (fun v => label Y T f v ω = 0)
  have hUS : count D S Sᶜ = U ω := cut_of_labels D Y T f ω
  have hrev (φ : V → Fin 3) :
      W φ = ∑ e ∈ edges (reverse D) univ univ, crossing Y T f e.1 e.2 φ := by
    rw [reverse_edges, sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    rfl
  have hWS : count D Sᶜ S = W ω := by
    rw [hrev, ← reverse_count]
    exact cut_of_labels (reverse D) Y T f ω
  have hrevu : underlying (reverse D) (fun v => hD v) = underlying D hD := by
    ext u v
    exact or_comm
  have hrevf : StarMap (underlying (reverse D) (fun v => hD v)) Y f := hrevu ▸ hf
  have hrevX : ∀ u ∉ Y, ∀ v ∉ Y, ¬ reverse D u v := fun u hu v hv => hX v hv u hu
  have hEU := mean_cut D hD Y T f hf hT hX hp hp'
  have hEW := mean_cut (reverse D) (fun v => hD v) Y T f hrevf hT hrevX hp hp'
  simp_rw [reverse_count] at hEW
  rw [reverse_internal, card_image_of_injective _ Prod.swap_injective] at hEW
  change _ - a ≤ U ω at h₁
  rw [show (∫ x, U x ∂μ) = _ from hEU, ← hUS] at h₁
  simp_rw [hrev] at h₂
  rw [hEW, ← hrev, ← hWS] at h₂
  exact ⟨S,h₁,h₂⟩


end
end OMA.JudiciousCut

open OMA.JudiciousCut
open scoped BigOperators Classical

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_05506.main := by
  intro d hd ε hε
  classical
  let η := min (ε/4) 1
  let δ := η^3/16
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hη₂ : η ≤ ε/4 := min_le_left _ _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((2/δ)^2/η)
  refine ⟨M, ?_⟩
  intro n D hloop hdeg hm
  let m := count D Finset.univ Finset.univ
  have hmOrig : m = (OMA.S_arxiv_1805_05506.arcsBetween D Set.univ Set.univ : ℝ) := by
    simpa [m] using count_eq_arcsBetween D Finset.univ Finset.univ
  have hmM : (M : ℝ) ≤ m := by rw [hmOrig]; exact_mod_cast hm
  have hthr := hM.trans_le hmM
  have hmpos : 0 < m := lt_of_le_of_lt (by positivity) hthr
  let X := Finset.univ.filter (fun v => δ*m < degree D v)
  let Y := Xᶜ
  let D' : Fin n → Fin n → Prop := fun u v => D u v ∧ ¬ (u ∈ X ∧ v ∈ X)
  let m' := count D' Finset.univ Finset.univ
  have hX (v : Fin n) : v ∈ X ↔ δ*m < degree D v := by simp [X]
  have hY (v : Fin n) : v ∈ Y ↔ degree D v ≤ δ*m := by simp [Y, hX, not_lt]
  have hcompl : Yᶜ = X := compl_compl X
  have hXY : Disjoint X Y := disjoint_compl_right
  have hXYu : X ∪ Y = Finset.univ := sup_compl_eq_top
  have hYXu : Y ∪ X = Finset.univ := by rw [Finset.union_comm, hXYu]
  have hXcard : (X.card : ℝ) ≤ 2/δ := by
    have hh : (X.card : ℝ)*(δ*m) ≤ 2*m := by
      calc
        _ = ∑ _ ∈ X, δ*m := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ X, degree D v := Finset.sum_le_sum (fun v hv => ((hX v).mp hv).le)
        _ ≤ _ := by
          rw [← degree_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
            (fun v _ _ => degree_nonneg D v)
    apply (le_div_iff₀ hδ).2
    exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hh) hmpos
  have hsmallloss : count D X X ≤ η*m := by
    have hB := (div_lt_iff₀ hη).1 hthr
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) X.card) hXcard 2
    have hh := count_le D X X
    nlinarith only [hB, hsq, hh]
  have hsubE : edges D X X ⊆ edges D Finset.univ Finset.univ := fun e he =>
    mem_edges.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (mem_edges.mp he).2.2⟩
  have hdiff : edges D' Finset.univ Finset.univ =
      edges D Finset.univ Finset.univ \ edges D X X := by
    ext e
    simp only [mem_edges, Finset.mem_sdiff, Finset.mem_univ, true_and, D']
    tauto
  have hm' : m' + count D X X = m := by
    dsimp [m', m, count]
    rw [hdiff]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubE
  have hm'le : m' ≤ m := by linarith [count_nonneg D X X]
  have hD' : ∀ v, ¬ D' v v := fun v h => hloop v h.1
  have hiX : ∀ u ∉ Y, ∀ v ∉ Y, ¬ D' u v := by
    intro u hu v hv hd
    exact hd.2 ⟨hcompl ▸ Finset.mem_compl.mpr hu, hcompl ▸ Finset.mem_compl.mpr hv⟩
  have hmono (S T : Finset (Fin n)) : count D' S T ≤ count D S T := by
    unfold count
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro e he
    obtain ⟨hu,hv,hd⟩ := mem_edges.mp he
    exact mem_edges.mpr ⟨hu,hv,hd.1⟩
  have hsmall (v : Fin n) (hv : v ∈ Y) : degree D' v ≤ δ*m := by
    exact (add_le_add (hmono {v} Finset.univ) (hmono Finset.univ {v})).trans ((hY v).mp hv)
  have hdegY (v : Fin n) (hv : v ∈ Y) : (d : ℝ) ≤ count D' {v} Finset.univ := by
    have he : edges D' {v} Finset.univ = edges D {v} Finset.univ := by
      ext e
      simp only [mem_edges, Finset.mem_singleton, Finset.mem_univ, true_and, D']
      have hn : v ∉ X := Finset.mem_compl.mp hv
      constructor
      · exact fun h => ⟨h.1,h.2.1⟩
      · rintro ⟨rfl, h⟩
        exact ⟨rfl,h,fun hh => hn hh.1⟩
    rw [show count D' {v} Finset.univ = count D {v} Finset.univ from
      congrArg (fun E : Finset (Fin n × Fin n) => (E.card : ℝ)) he, out_ncard]
    exact_mod_cast hdeg v
  obtain ⟨f,U,L,hf,hU,hL,hYL,hLs,hrep⟩ := stars_and_representatives D' hD' Y
  let a := fun v => count D' {v} Y
  let b := fun v => count D' Y {v}
  let g := count D' Y Y
  have ha (v : Fin n) : 0 ≤ a v ∧ a v ≤ Y.card := by
    exact ⟨count_nonneg _ _ _, by simpa [a] using count_le D' {v} Y⟩
  have hb (v : Fin n) : 0 ≤ b v ∧ b v ≤ Y.card := by
    exact ⟨count_nonneg _ _ _, by simpa [b] using count_le D' Y {v}⟩
  have hout (S : Finset (Fin n)) (hS : S ⊆ Y) :
      (d : ℝ)*S.card ≤ count D' S Finset.univ := by
    rw [count_out]
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := S) (fun v hv => hdegY v (hS hv)))
  have hdeg' : (d : ℝ)*Y.card ≤ g + ∑ v ∈ X, b v := by
    convert hout Y (Finset.Subset.rfl) using 1
    rw [← hYXu, count_union_right D' hXY.symm, count_in D' Y X]
  have hcomp (T : Finset (Fin n)) (hT : T ⊆ X) :
      ((d : ℝ)-T.card)*U.card ≤ L+∑ v ∈ X \ T, b v := by
    have he : T ∪ (X \ T) = X := Finset.union_sdiff_of_subset hT
    have hh := hout U hU
    rw [← hYXu, count_union_right D' hXY.symm U, ← he,
      count_union_right D' Finset.disjoint_sdiff U] at hh
    have hin : count D' U Y ≤ L := by rwa [count_out]
    have hUT := count_le D' U T
    have hUrest := count_mono (D := D') hU (Finset.Subset.rfl (s := X \ T))
    rw [count_in D' Y (X \ T)] at hUrest
    nlinarith only [hh, hin, hUT, hUrest]
  have hXempty : count D' X X = 0 := by
    unfold count
    have he : edges D' X X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨h1,h2,hd⟩ := mem_edges.mp he
      exact hd.2 ⟨h1,h2⟩
    simp [he]
  have hm'sum : m' = (∑ v ∈ X, a v) + (∑ v ∈ X, b v) + g := by
    change count D' Finset.univ Finset.univ = _
    rw [← hXYu, count_union_left D' hXY, count_union_right D' hXY,
      count_union_right D' hXY, hXempty, zero_add, count_out D' X Y, count_in D' Y X]
    dsimp only [a,b,g]
    ring
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨T,hT,p,hp,hp',h₁,h₂⟩ := choose_partition a b X d Y.card U.card L g
    hd' (Nat.cast_nonneg _) hL hYL (count_nonneg _ _ _) (fun v _ => ⟨ha v,hb v⟩) hdeg' hcomp
  rw [← hm'sum] at h₁ h₂
  let K := η^2*m/8
  let Δ := δ*m
  have hK : 0 < K := by dsimp [K]; positivity
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hΔK : Δ ≤ K := by
    have hl := mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hη₁)
    have h := mul_nonneg hl hmpos.le
    dsimp [Δ, δ, K]
    nlinarith [mul_nonneg (sq_nonneg η) hmpos.le]
  obtain ⟨f',hf',hW,hloss⟩ := trim_stars D' hD' Y f hf Δ K hΔ hK hΔK hsmall
  have hηloss : 2*m'*Δ/K ≤ η*m := by
    apply (div_le_iff₀ hK).2
    have hh := mul_le_mul_of_nonneg_right hm'le hΔ
    dsimp only [Δ, K, δ] at hh ⊢
    linarith only [hh]
  have hMstar : L-η*m ≤ (inEdges D' Y f').card := by linarith
  have hvariance : 4*K*m' < (η*m)^2 := by
    have hprod := mul_le_mul_of_nonneg_left hm'le hK.le
    have hs : 0 < (η*m)^2 := by positivity
    dsimp only [K] at hprod ⊢
    nlinarith only [hprod, hs]
  obtain ⟨S,hS₁,hS₂⟩ := realize_cuts D' hD' Y T f'
    (hcompl.symm ▸ hT) hiX hf' p K (η*m) hp hp' hK.le (by positivity) hW hvariance
  simp only [hcompl] at hS₁ hS₂
  let c : ℝ := ((d : ℝ)-1)/(2*(2*(d : ℝ)-1))
  have hden : 0 < 2*(2*(d : ℝ)-1) := by linarith
  have hc : 0 ≤ c := div_nonneg (by linarith) hden.le
  have hc' : c ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have hp2 : p^2 ≤ 1 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp')]
  have herror : p^2 * (L-(inEdges D' Y f').card) ≤ η*m := by
    have h := mul_le_mul_of_nonneg_left (show L-(inEdges D' Y f').card ≤ η*m by linarith)
      (sq_nonneg p)
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hp2 (show 0 ≤ η*m by positivity))
  have hdrop : c*m - η*m ≤ c*m' := by
    have h := mul_le_mul_of_nonneg_left hsmallloss hc
    have h' := mul_le_mul_of_nonneg_right hc' (show 0 ≤ η*m by positivity)
    dsimp only [m'] at hm' ⊢
    nlinarith only [h, h', congrArg (c * ·) hm']
  have hA₁ : (c-ε)*m ≤ count D S Sᶜ := by
    have hdifference : expect a b X T g L p - expect a b X T g (inEdges D' Y f').card p
        = p^2*(L-(inEdges D' Y f').card) := by unfold expect; ring
    change c*m' ≤ expect a b X T g L p at h₁
    change expect a b X T g (inEdges D' Y f').card p - η*m ≤ count D' S Sᶜ at hS₁
    have hE := mul_le_mul_of_nonneg_right hη₂ hmpos.le
    linarith only [hdifference, herror, h₁, hS₁, hmono S Sᶜ, hdrop, hE, hη, hmpos,
      mul_nonneg hη.le hmpos.le]
  have hA₂ : (c-ε)*m ≤ count D Sᶜ S := by
    have hdifference : expect b a X T g L p - expect b a X T g (inEdges D' Y f').card p
        = p^2*(L-(inEdges D' Y f').card) := by unfold expect; ring
    change c*m' ≤ expect b a X T g L p at h₂
    change expect b a X T g (inEdges D' Y f').card p - η*m ≤ count D' Sᶜ S at hS₂
    have hE := mul_le_mul_of_nonneg_right hη₂ hmpos.le
    linarith only [hdifference, herror, h₂, hS₂, hmono Sᶜ S, hdrop, hE, hη, hmpos,
      mul_nonneg hη.le hmpos.le]
  refine ⟨(S : Set (Fin n)), le_min ?_ ?_⟩
  · rw [← hmOrig, ← Finset.coe_compl, ← count_eq_arcsBetween]
    exact hA₁
  · rw [← hmOrig, ← Finset.coe_compl, ← count_eq_arcsBetween]
    exact hA₂
