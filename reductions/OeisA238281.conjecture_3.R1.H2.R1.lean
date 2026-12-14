import OMAReductions.R_OeisA238281_conjecture_3_R1

-- Reduction OeisA238281.conjecture_3.R1.H2.R1
-- Credit: @Eloitor

/-!
Sample the third block only at starts where the first two counts agree.
Write D for the absolute difference from the second count and s for the
integer square root of the nth prime. The reduction asks three questions.

* Are there at least 3s equal pairs?
* Is the sum of D over them at most s²?
* Can the high frequencies of the sampled distribution lose at most one hit?

The last test uses the complement of the normalized Fejér weight. Its
zero-frequency coefficient vanishes. The low-frequency part has a physical
interpretation as the overlap of two intervals of length s. We give the
argument for an arbitrary finite sample, allowing wraparound in that overlap.
Only the unsmoothed count needs to be free of aliasing.

For n > 2000 the sieve bound gives an unconditional result. Every run
of 2(48(⌊n/210⌋+1)+1)+1 positive block indices contains three blocks with
the same count, with no adjacency asserted. For every fixed c > 0,
three_in_fractional_run brings this down to ⌊n/c⌋+1 consecutive indices
for all sufficiently large n, uniformly in the starting index.

For scale, an exploratory sieve over 2001 ≤ n ≤ 10000 found at least
14 triples in every case. The largest sampled D was always below s and
2s was below the period m, so the exact overlap was s-D in this range.
These numerical checks are independent of the proofs below.
-/
namespace OMA.R_OeisA238281_conjecture_3_R1_H2_R1

open Finset
open scoped BigOperators

lemma block_bound (n k : ℕ) (hn : 2000 < n) (hk : 0 < k) :
    Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n) ≤ 48*(n/210+1) := by
  have hkn : 210 ≤ k*n := by
    have := Nat.mul_le_mul_right n hk
    omega
  have h := Nat.primeCounting_add_le (by decide : 210 ≠ 0) hkn n
  rw [show Nat.totient 210 = 48 by decide] at h
  rw [Nat.succ_mul]
  omega

lemma repeated_value (b : ℕ → ℕ) (s : Finset ℕ) (m : ℕ)
    (hb : ∀ i ∈ s, b i < m) (hs : 2*m < s.card) :
    ∃ t < m, 3 ≤ (s.filter fun i => b i = t).card := by
  by_contra! h
  have hf := Finset.card_eq_sum_card_fiberwise
    (f := b) (t := range m) (s := s) (fun i hi => mem_range.mpr (hb i hi))
  have hu : (∑ t ∈ range m, (s.filter fun i => b i = t).card) ≤ ∑ _t ∈ range m, 2 :=
    sum_le_sum fun t ht => Nat.le_of_lt_succ (h t (mem_range.mp ht))
  rw [← hf, sum_const, card_range, smul_eq_mul, mul_comm] at hu
  exact hs.not_ge hu

lemma three_in_short_run (n a : ℕ) (hn : 2000 < n) (ha : 0 < a) :
    let m := 48*(n/210+1)+1
    let b (i : ℕ) := Nat.primeCounting ((i+1)*n) - Nat.primeCounting (i*n)
    ∃ t < m, 3 ≤ ((Icc a (a+2*m)).filter fun i => b i = t).card := by
  intro m b
  apply repeated_value
  · intro i hi
    exact Nat.lt_succ_of_le (block_bound n i hn (ha.trans_le (mem_Icc.mp hi).1))
  · rw [Nat.card_Icc]
    omega

/-- The sieve density can be made arbitrarily small. For a divisor i of A
the term φ(A/i) dominates φ(A)/i in the divisor sum for A. -/
lemma phi_mul_le (i a : ℕ) : (i*a).totient ≤ i*a.totient := by
  induction i using Nat.recOnMul generalizing a with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ a
    · exact (Nat.totient_mul_of_prime_of_dvd hp h).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul i j hi hj =>
    rw [mul_assoc, mul_assoc]
    exact (hi (j*a)).trans (Nat.mul_le_mul_left i (hj a))

lemma factorial_density (q : ℕ) :
    (Nat.factorial q).totient * (harmonic q : ℝ) ≤ (Nat.factorial q : ℝ) := by
  let A := Nat.factorial q
  have ha : A ≠ 0 := (Nat.factorial_pos q).ne'
  have sub : Icc 1 q ⊆ A.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2, ha⟩
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
  calc
    _ ≤ ∑ i ∈ Icc 1 q, ((A/i).totient : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hi' : 0 < i := (mem_Icc.mp hi).1
      have h := phi_mul_le i (A/i)
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (sub hi)).1] at h
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < (i : ℝ)), mul_comm]
      exact_mod_cast h
    _ ≤ ∑ i ∈ A.divisors, ((A/i).totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := by rw [← Nat.cast_sum, Nat.sum_div_divisors A Nat.totient, Nat.sum_totient]

lemma small_sieve (r : ℕ) : ∃ A : ℕ, 0 < A ∧ r * A.totient ≤ A := by
  obtain ⟨q,hq⟩ := exists_nat_gt (Real.exp (r : ℝ))
  have hr : (r : ℝ) ≤ harmonic q := by
    refine le_trans ?_ (log_add_one_le_harmonic q)
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact hq.le.trans (by exact_mod_cast Nat.le_succ q)
  refine ⟨Nat.factorial q, Nat.factorial_pos _, ?_⟩
  have h := (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ)
    (Nat.factorial q).totient)).trans (factorial_density q)
  rw [mul_comm]
  exact_mod_cast h

/-- Uniform in the location of the run. Even if its length is only a
prescribed fraction of n, eventually it contains three equal counts. -/
lemma three_in_fractional_run (c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ, 0 < a →
      let b (i : ℕ) := Nat.primeCounting ((i+1)*n) - Nat.primeCounting (i*n)
      ∃ t : ℕ, 3 ≤ ((Icc a (a+n/c)).filter fun i => b i = t).card := by
  obtain ⟨A,hA,hφ⟩ := small_sieve (8*c)
  refine ⟨A + 4*c, ?_⟩
  intro n hn a ha b
  let m := A.totient * (n/A+1) + 1
  have hsize : 2*m ≤ n/c := by
    have hu := Nat.mul_le_mul_right (n/A+1) hφ
    rw [Nat.mul_add A, mul_one] at hu
    have hv := Nat.mul_div_le n A
    apply (Nat.le_div_iff_mul_le hc).mpr
    unfold m
    nlinarith
  obtain ⟨t, _, ht⟩ := repeated_value b (Icc a (a+n/c)) m (by
    intro i hi
    have hi' : 1 ≤ i := ha.trans_le (mem_Icc.mp hi).1
    have hi'' : A ≤ i*n := by
      have := Nat.mul_le_mul_right n hi'
      omega
    have hu := Nat.primeCounting_add_le hA.ne' hi'' n
    unfold b m
    rw [Nat.succ_mul]
    omega) (by rw [Nat.card_Icc]; omega)
  exact ⟨t, ht⟩

/-- Real part of additive character orthogonality. -/
lemma orthogonal {m : ℕ} [NeZero m] (x : ZMod m) :
    (∑ t : ZMod m, (ZMod.stdAddChar (t*x)).re) =
      if x = 0 then (m : ℝ) else 0 := by
  rw [← Complex.re_sum, AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar m)]
  split <;> simp [ZMod.card]

lemma expand_weight {m : ℕ} [NeZero m] (s d : ℕ) (t : ZMod m) :
    Complex.normSq (∑ i ∈ range s, ZMod.stdAddChar (t * (i : ZMod m))) *
        (ZMod.stdAddChar (t * (d : ZMod m))).re =
      ∑ i ∈ range s, ∑ j ∈ range s,
        (ZMod.stdAddChar (t * ((i : ZMod m) - (j : ZMod m) + (d : ZMod m)))).re := by
  rw [← Complex.re_ofReal_mul, ← Complex.mul_conj, map_sum, sum_mul]
  simp only [sum_mul, mul_sum, Complex.re_sum, ← AddChar.map_neg_eq_conj,
    sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul]

/-- Keep the contributions j = i + d. Any extra solutions modulo m
only increase the overlap. -/
lemma overlap_lower {m : ℕ} [NeZero m] (s d : ℕ) :
    (m : ℝ) * (s - (d : ℝ)) ≤
      ∑ t : ZMod m, Complex.normSq (∑ i ∈ range s, ZMod.stdAddChar (t * (i : ZMod m))) *
        (ZMod.stdAddChar (t * (d : ZMod m))).re := by
  simp_rw [expand_weight]
  rw [sum_comm]
  have hnonneg (i j : ℕ) :
      0 ≤ ∑ t : ZMod m, (ZMod.stdAddChar (t * ((i : ZMod m) - (j : ZMod m) + (d : ZMod m)))).re := by
    rw [orthogonal]
    split <;> positivity
  calc
    _ ≤ (m : ℝ) * ↑(s-d : ℕ) := by
      gcongr
      by_cases h : d ≤ s
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (by omega : s ≤ d), Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast (by omega : s ≤ d))
    _ = ∑ _i ∈ range (s-d), (m : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ range (s-d), ∑ t : ZMod m, ∑ j ∈ range s,
        (ZMod.stdAddChar (t * ((i : ZMod m) - (j : ZMod m) + (d : ZMod m)))).re := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      have hj : i+d ∈ range s := by simp only [mem_range] at *; omega
      refine le_trans ?_ (single_le_sum (fun j _ => hnonneg i j) hj)
      rw [orthogonal, if_pos (by push_cast; ring)]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      intro i _ _
      rw [sum_comm]
      exact sum_nonneg fun j _ => hnonneg i j

/-- The weighted nonconstant Fourier sum is bounded above by the number of
exact matches times m s², less the contribution forced by the first moment. -/
lemma spectral_bound {m : ℕ} [NeZero m] (s : ℕ) (S : Finset ℕ) (D : ℕ → ℕ)
    (hD : ∀ i ∈ S, D i < m) :
    (∑ t : ZMod m,
        ((s : ℝ)^2 - Complex.normSq (∑ u ∈ range s, ZMod.stdAddChar (t * (u : ZMod m)))) *
          ∑ i ∈ S, (ZMod.stdAddChar (t * (D i : ZMod m))).re)
      ≤ (m : ℝ) * (s^2 * ((S.filter fun i => D i = 0).card : ℝ) -
          (s * (S.card : ℝ) - ∑ i ∈ S, (D i : ℝ))) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ S, (m : ℝ) * ((s : ℝ)^2 * (if D i = 0 then 1 else 0) -
        (s - (D i : ℝ))) := by
      apply sum_le_sum
      intro i hi
      simp only [sub_mul, sum_sub_distrib, ← mul_sum]
      rw [orthogonal]
      have he : (D i : ZMod m) = 0 ↔ D i = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨fun h => Classical.byContradiction fun hn =>
          (hD i hi).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h), fun h => h.symm ▸ dvd_zero m⟩
      simp only [he]
      have ho := overlap_lower (m := m) s (D i)
      split <;> linarith
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_comm (S.card : ℝ)]

/-- Frequency of equal adjacent pairs, irrespective of the next block. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n →
  let p := Nat.nth Nat.Prime (n-1)
  let b (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
  3 * Nat.sqrt p ≤ ((Ico 1 p).filter fun k => b k = b (k+1)).card

/-- Total absolute change immediately after an equal pair. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n →
  let p := Nat.nth Nat.Prime (n-1)
  let b (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
  let S := (Ico 1 p).filter fun k => b k = b (k+1)
  (∑ k ∈ S, Nat.dist (b (k+1)) (b (k+2))) ≤ (Nat.sqrt p)^2

/-- A one-sided cancellation estimate. The multiplier vanishes at frequency
zero. We use one more than the sieve bound as the period. -/
def H3 : Prop := ∀ n : ℕ, 2000 < n →
  let p := Nat.nth Nat.Prime (n-1)
  let b (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
  let S := (Ico 1 p).filter fun k => b k = b (k+1)
  let D (k : ℕ) := Nat.dist (b (k+1)) (b (k+2))
  let s := Nat.sqrt p
  let m := 48*(n/210+1)+1
  (-((m : ℝ) * (s : ℝ)^2)) ≤
    ∑ t : ZMod m,
      ((s : ℝ)^2 - Complex.normSq (∑ u ∈ range s, ZMod.stdAddChar (t * (u : ZMod m)))) *
        ∑ k ∈ S, (ZMod.stdAddChar (t * (D k : ZMod m))).re

theorem main : H1 → H2 → H3 → OMA.R_OeisA238281_conjecture_3_R1.H2 := by
  intro hpairs hmoment hfourier n hn
  let p := Nat.nth Nat.Prime (n-1)
  let s := Nat.sqrt p
  let m := 48*(n/210+1)+1
  let b (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
  let S := (Ico 1 p).filter fun k => b k = b (k+1)
  let D (k : ℕ) := Nat.dist (b (k+1)) (b (k+2))
  have hs : 0 < s := Nat.sqrt_pos.mpr (Nat.prime_nth_prime _).pos
  have hm : 0 < m := Nat.succ_pos _
  have hD (k : ℕ) (_hk : k ∈ S) : D k < m := by
    have hl : b (k+1) < m := Nat.lt_succ_of_le (block_bound _ _ hn (by omega))
    have hr : b (k+2) < m := Nat.lt_succ_of_le (block_bound _ _ hn (by omega))
    unfold D
    rcases le_total (b (k+1)) (b (k+2)) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  have h₁ : 3 * s ≤ S.card := hpairs n hn
  have h₂ : (∑ k ∈ S, D k) ≤ s^2 := hmoment n hn
  have h₃ : -((m : ℝ) * (s : ℝ)^2) ≤ (m : ℝ) *
      ((s : ℝ)^2 * ((S.filter fun i => D i = 0).card : ℝ) -
        (s * (S.card : ℝ) - ∑ i ∈ S, (D i : ℝ))) :=
    (hfourier n hn).trans (spectral_bound (m := m) s S D hD)
  have he : (S.filter fun i => D i = 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at h₃
    have h₁' : (3 : ℝ) * s ≤ S.card := by exact_mod_cast h₁
    have h₂' : (∑ k ∈ S, (D k : ℝ)) ≤ (s : ℝ)^2 := by exact_mod_cast h₂
    have hs' : 0 < (s : ℝ) := by positivity
    have hm' : 0 < (m : ℝ) := by positivity
    rw [← mul_neg] at h₃
    have h₄ := le_of_mul_le_mul_left h₃ hm'
    linarith [mul_le_mul_of_nonneg_left h₁' hs'.le, sq_pos_of_pos hs']
  obtain ⟨k, hk⟩ := he
  obtain ⟨hkS, hd⟩ := mem_filter.mp hk
  obtain ⟨hkI, heq⟩ := mem_filter.mp hkS
  obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hkI
  exact ⟨k, hk₁, hk₂, heq, Nat.eq_of_dist_eq_zero hd⟩

end OMA.R_OeisA238281_conjecture_3_R1_H2_R1
