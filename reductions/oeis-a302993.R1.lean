import OMAStatements.S_oeis_a302993
import Mathlib

namespace OMA.R_oeis_a302993_R1

open Finset

private theorem prod_bound {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) (hsmall : ∑ i ∈ s, f i < 1) :
    (∏ i ∈ s, (1 + f i)) * (1 - ∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at hsmall
    rw [sum_insert ha, prod_insert ha]
    have hf : 0 ≤ f a := h a (mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi => h i (mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hs
    have hprod : 0 ≤ ∏ i ∈ s, (1 + f i) :=
      prod_nonneg fun i hi => by linarith [hs i hi]
    have hk : (1 + f a) * (1 - (f a + ∑ i ∈ s, f i)) ≤ 1 - ∑ i ∈ s, f i := by
      nlinarith [mul_nonneg hf hsum, sq_nonneg (f a)]
    calc
      _ = (∏ i ∈ s, (1 + f i)) * ((1 + f a) * (1 - (f a + ∑ i ∈ s, f i))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hk hprod).trans (ih hs (by linarith))

private theorem reciprocal_square_sum {L X : ℕ} (hL : 0 < L) :
    ∑ p ∈ Ioc L X, (1 : ℝ) / (p : ℝ)^2 ≤ 1 / (L : ℝ) := by
  by_cases hLX : L ≤ X
  · have ht : ∑ p ∈ Ioc L X, ((1 : ℝ) / ((p : ℝ)-1) - 1/(p : ℝ)) =
        1/(L : ℝ) - 1/(X : ℝ) := by
      induction X, hLX using Nat.le_induction with
      | base => simp
      | succ X hX ih =>
        have he : Ioc L (X+1) = insert (X+1) (Ioc L X) := by
          ext i
          simp only [mem_Ioc, mem_insert]
          omega
        rw [he, sum_insert (by simp), ih]
        push_cast
        ring_nf
    calc
      (∑ p ∈ Ioc L X, (1 : ℝ)/(p : ℝ)^2) ≤
          ∑ p ∈ Ioc L X, ((1 : ℝ) / ((p : ℝ)-1) - 1/(p : ℝ)) :=
        sum_le_sum fun p hp => by
        have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := (mem_Ioc.mp hp).1; omega)
        have hp0 : (0 : ℝ) < p := by linarith
        have hpm : (0 : ℝ) < (p : ℝ)-1 := by linarith
        field_simp
        nlinarith
      _ ≤ _ := by rw [ht]; exact sub_le_self _ (by positivity)
  · have he : Ioc L X = ∅ := by
      ext p
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    rw [he, sum_empty]
    positivity

private theorem count_tail {L X : ℕ} (hL : 0 < L) :
    ((#((range X).filter fun m => 0 < m ∧
      (1 / 200 : ℝ) < ∑ p ∈ Ioc L X, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0) : ℕ) : ℝ) ≤
      200 * (X : ℝ) / L := by
  classical
  let B := (range X).filter fun m => 0 < m ∧
      (1 / 200 : ℝ) < ∑ p ∈ Ioc L X, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0
  let S := (range X).filter (fun m => 0 < m)
  let F := fun m : ℕ => ∑ p ∈ Ioc L X, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0
  have hBS : B ⊆ S := fun m hm => mem_filter.mpr
    ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩
  have hseed : (B.card : ℝ) * (1/200) ≤ ∑ m ∈ S, F m := calc
    _ = ∑ _m ∈ B, (1/200 : ℝ) := by simp
    _ ≤ ∑ m ∈ B, F m := sum_le_sum fun m hm => (mem_filter.mp hm).2.2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hBS fun _ _ _ =>
      sum_nonneg fun _ _ => by split <;> positivity
  have hsum : ∑ m ∈ S, F m ≤ (X : ℝ) * (1 / (L : ℝ)) := by
    unfold F
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ Ioc L X, (X : ℝ) * (1 / (p : ℝ)^2) := sum_le_sum fun p hp => by
        have hp0 : 0 < p := lt_trans hL (mem_Ioc.mp hp).1
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
        rw [← sum_filter]
        have hcard : #((S.filter fun m => p ∣ m)) ≤ X/p := by
          rw [← Nat.card_multiples' X p]
          apply card_le_card
          intro m hm
          rcases mem_filter.mp hm with ⟨hm, hd⟩
          rcases mem_filter.mp hm with ⟨hm, hpos⟩
          exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hm; omega), hpos.ne', hd⟩
        calc
          _ = ((#(S.filter fun m => p ∣ m) : ℕ) : ℝ) * (1/(p : ℝ)) := by simp
          _ ≤ ((X/p : ℕ) : ℝ) * (1/(p : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ ((X : ℝ)/(p : ℝ)) * (1/(p : ℝ)) :=
            mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
          _ = _ := by ring
      _ = (X : ℝ) * ∑ p ∈ Ioc L X, 1 / (p : ℝ)^2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_square_sum hL) (by positivity)
  change (B.card : ℝ) ≤ _
  have hmul : 200 * ((X : ℝ) * (1 / (L : ℝ))) = 200 * (X : ℝ) / L := by ring
  rw [← hmul]
  linarith [hseed.trans hsum]


open OMA.S_oeis_a302993 Filter Topology

/-- The unitary divisor sum expanded over prime powers. -/
private theorem abundant_of_low {L m : ℕ} (hm : 0 < m)
    (h : (usigma m : ℝ) / m =
      ∏ p ∈ m.primeFactors, (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p))
    (hlow : (2 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (fun p => p ≤ L),
      (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p))
    (htail : ∃ p ∈ m.primeFactors, L < p) : 2*m < usigma m := by
  classical
  obtain ⟨p,hp,hpL⟩ := htail
  have hfac (q : ℕ) (hq : q ∈ m.primeFactors) :
      (1 : ℝ) < 1 + 1/(q : ℝ)^m.factorization q := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    have : 0 < (1 : ℝ)/(q : ℝ)^m.factorization q := by positivity
    linarith
  have htail' : (1 : ℝ) < ∏ q ∈ m.primeFactors.filter (fun q => ¬ q ≤ L),
      (1 + 1/(q : ℝ)^m.factorization q) := by
    let s := m.primeFactors.filter (fun q => ¬ q ≤ L)
    let f := fun q : ℕ => (1 : ℝ) + 1/(q : ℝ)^m.factorization q
    have hp' : p ∈ s := mem_filter.mpr ⟨hp, by omega⟩
    change 1 < ∏ q ∈ s, f q
    rw [← mul_prod_erase s f hp']
    have hle : 1 ≤ ∏ q ∈ s.erase p, f q :=
      one_le_prod fun q hq => (hfac q (mem_filter.mp (mem_of_mem_erase hq)).1).le
    exact (hfac p hp).trans_le (le_mul_of_one_le_right (zero_le_one.trans (hfac p hp).le) hle)
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ L)] at h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hh : (2:ℝ) < (usigma m : ℝ) / m := by
    rw [h]
    nlinarith [mul_pos (show 0 < (2:ℝ) by norm_num) (sub_pos.mpr htail')]
  exact_mod_cast ((lt_div_iff₀ hmR).mp hh)

private theorem tail_control {L m X : ℕ} (hm : 0 < m) (hmX : m < X)
    (h : (usigma m : ℝ) / m =
      ∏ p ∈ m.primeFactors, (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p))
    (hlow : (∏ p ∈ m.primeFactors.filter (fun p => p ≤ L),
      (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p)) ≤ (199/100 : ℝ))
    (htail : (∑ p ∈ Ioc L X, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0) ≤ 1/200) :
    usigma m ≤ 2*m := by
  classical
  let s := m.primeFactors.filter (fun p => ¬ p ≤ L)
  let f := fun p : ℕ => (1 : ℝ)/(p : ℝ)^m.factorization p
  have hS (p : ℕ) (hp : p ∈ s) : p ∈ m.primeFactors := (mem_filter.mp hp).1
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactors (hS p hp)
  have hsub : s ⊆ Ioc L X := by
    intro p hp
    exact mem_Ioc.mpr ⟨by have := (mem_filter.mp hp).2; omega,
      le_trans (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors (hS p hp))) hmX.le⟩
  have hsum : ∑ p ∈ s, f p ≤ 1/200 := by
    apply le_trans _ htail
    calc
      _ ≤ ∑ p ∈ s, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        rw [if_pos (Nat.dvd_of_mem_primeFactors (hS p hp))]
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_lt.le
        have he : 1 ≤ m.factorization p := by
          have hmem := hS p hp
          rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
          omega
        exact one_div_le_one_div_of_le (by linarith) (by
          simpa using pow_le_pow_right₀ hpR he)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split <;> positivity
  have hpos : ∀ i ∈ s, 0 ≤ f i := by intro i hi; unfold f; positivity
  have hpnonneg : 0 ≤ ∏ p ∈ s, (1+f p) :=
    prod_nonneg fun i hi => by linarith [hpos i hi]
  have hp := prod_bound s f hpos (hsum.trans_lt (by norm_num))
  have hu : ∏ p ∈ s, (1+f p) ≤ 200/199 := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hsum 1) hpnonneg
    norm_num at hmul ⊢
    linarith [hmul.trans hp]
  have hfull : (usigma m : ℝ) / m ≤ 2 := by
    rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ L)] at h
    rw [h]
    calc
      _ ≤ (199/100 : ℝ) * (∏ p ∈ s, (1+f p)) :=
        mul_le_mul_of_nonneg_right hlow hpnonneg
      _ ≤ (199/100 : ℝ) * (200/199) := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = _ := by norm_num
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hh := (div_le_iff₀ hmR).mp hfull
  exact_mod_cast hh

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (usigma m : ℝ) / m =
    ∏ p ∈ m.primeFactors, (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p)

/-- Existence of the natural density along decimal cutoffs. -/
def H2 : Prop :=
  ∃ d : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ)^n) atTop (𝓝 d)

/-- A lower count using only the primes through 400, with a nontrivial
tail factor. The positive tail makes the weak threshold 2 valid. -/
def H3 : Prop := by
  classical
  exact ∀ᶠ n : ℕ in atTop,
    (0.07 : ℝ) * (10 : ℝ)^n ≤
      #((range (10^n)).filter fun m => 0 < m ∧
        (2 : ℝ) ≤ (∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
          (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p)) ∧
        ∃ p ∈ m.primeFactors, 400 < p)

/-- An upper count for a finite-prime proxy, allowing the full tail estimate
to be applied separately. -/
def H4 : Prop := by
  classical
  exact ∀ᶠ n : ℕ in atTop,
    ((#((range (10^n)).filter fun m => 0 < m ∧
      (199/100 : ℝ) < (∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
        (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p))) : ℕ) : ℝ) ≤
      (0.072 : ℝ) * (10 : ℝ)^n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a302993.main := by
  classical
  intro hprod hlim hlo hhi
  obtain ⟨d, hd⟩ := hlim
  refine ⟨d, ?_, ?_, hd⟩
  · apply ge_of_tendsto hd
    filter_upwards [hlo] with n hn
    have hn' : (0 : ℝ) < 10^n := by positivity
    apply (le_div_iff₀ hn').mpr
    apply hn.trans
    exact_mod_cast (show _ ≤ (a n) from card_le_card (by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmem, hpos, hlow, hlarge⟩
      exact mem_filter.mpr ⟨hmem, abundant_of_low hpos (hprod m hpos) (by simpa only [Nat.cast_pow] using hlow) hlarge⟩))
  · suffices d ≤ 0.076 by linarith
    apply le_of_tendsto hd
    filter_upwards [hhi] with n hn
    let X : ℕ := 10^n
    let V := (range X).filter fun m => 0 < m ∧
      (199/100 : ℝ) < (∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
        (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p))
    let B := (range X).filter fun m => 0 < m ∧
      (1/200 : ℝ) < ∑ p ∈ Ioc 50000 X, if p ∣ m then (1 : ℝ) / (p : ℝ) else 0
    have hsub : (range X).filter (fun m => 2*m < usigma m) ⊆ V ∪ B := by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmem, hab⟩
      have hpos : 0 < m := by
        by_contra! hm
        have hz : m = 0 := by omega
        simpa [hz, usigma] using hab
      by_contra hnb
      have hp : ¬ m ∈ V ∧ ¬ m ∈ B := by simpa using hnb
      have hl (v : ℝ) (hv : ¬ ((199/100 : ℝ) < v)) : v ≤ (199/100 : ℝ) := le_of_not_gt hv
      have hv := fun h => hp.1 (mem_filter.mpr ⟨hmem,hpos,h⟩)
      have hb := fun h => hp.2 (mem_filter.mpr ⟨hmem,hpos,h⟩)
      exact (not_le_of_gt hab) (tail_control hpos (mem_range.mp hmem) (hprod m hpos)
        (hl _ hv) (le_of_not_gt hb))
    have hcard : (a n : ℝ) ≤ (V.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast ((card_le_card hsub).trans (card_union_le V B))
    have hB : (B.card : ℝ) ≤ (0.004 : ℝ) * (10 : ℝ)^n := by
      have h := count_tail (L := 50000) (X := X) (by decide)
      convert h using 1
      push_cast [X]
      ring
    have hn' : (0 : ℝ) < 10^n := by positivity
    apply (div_le_iff₀ hn').mpr
    change (V.card : ℝ) ≤ (0.072 : ℝ) * 10^n at hn
    linarith

end OMA.R_oeis_a302993_R1
