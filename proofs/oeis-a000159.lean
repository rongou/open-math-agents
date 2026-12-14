import OMAStatements.S_oeis_a000159

open Polynomial Finset

namespace A000159Proof

private def term (n j : ℕ) : ℤ :=
  (-1) ^ (n+j+3) * ((n-j).choose 3 : ℤ) *
    ((n+j).choose (2*j) + ((n+j-1).choose (2*j) : ℤ)) * (j.factorial : ℤ)

private def count (n : ℕ) : ℤ := ∑ j ∈ range (n+1), term n j

private lemma rook (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    (2 * (n : ℚ)) / (2 * (n : ℚ) - ((n-j : ℕ) : ℚ)) *
      ((2*n-(n-j)).choose (n-j) : ℚ) =
      ((n+j).choose (2*j) : ℚ) + ((n+j-1).choose (2*j) : ℚ) := by
  have hsub : 2*n-(n-j) = n+j := by omega
  have hsym : (n+j).choose (n-j) = (n+j).choose (2*j) := by
    have hh : n+j-(n-j) = 2*j := by omega
    rw [← hh, Nat.choose_symm (by omega : n-j ≤ n+j)]
  rw [hsub, hsym, Nat.cast_sub hj]
  have hpred : n+j-1+1 = n+j := by omega
  have hc := Nat.choose_mul_succ_eq (n+j-1) (2*j)
  rw [hpred, show n+j-2*j = n-j by omega] at hc
  have hq : ((n+j-1).choose (2*j) : ℚ) * ((n+j : ℕ) : ℚ)
      = ((n+j).choose (2*j) : ℚ) * ((n-j : ℕ) : ℚ) := by exact_mod_cast hc
  push_cast [Nat.cast_sub hj] at hq
  have hhq : (n : ℚ) + j ≠ 0 := by positivity
  rw [show 2 * (n : ℚ) - ((n : ℚ)-j) = (n : ℚ)+j by ring]
  field_simp
  nlinarith

private lemma count_cast (n : ℕ) (hn : 3 ≤ n) :
    OMA.S_oeis_a000159.a n = (count n : ℚ) := by
  unfold OMA.S_oeis_a000159.a OMA.S_oeis_a000159.U count
  rw [← Polynomial.lcoeff_apply, map_sum, Int.cast_sum]
  simp only [Polynomial.lcoeff_apply]
  let g : ℕ → ℚ := fun k => (C ((2 * (n : ℚ)) /
      (2 * (n : ℚ) - k) * ((2*n-k).choose k : ℚ) * ((n-k).factorial : ℚ)) *
        (X-1)^k).coeff 3
  change (∑ k ∈ range (n+1), g k) = _
  calc
    _ = (∑ j ∈ range (n+1), g (n+1-1-j)) := (sum_range_reflect g (n+1)).symm
    _ = _ := ?_
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Finset.mem_range] using hj
  simp only [g, Nat.add_sub_cancel, Polynomial.coeff_C_mul,
    term, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  rw [show (X - 1 : ℚ[X]) = X + C (-1) by simp [sub_eq_add_neg],
    Polynomial.coeff_X_add_C_pow, show n-(n-j) = j by omega]
  by_cases h3 : 3 ≤ n-j
  · have hs : n+j+3 = (n-(j+3)) + 2*(j+3) := by omega
    have hsign : (-1 : ℚ)^(n+j+3) = (-1 : ℚ)^(n-j-3) := by
      rw [hs, pow_add, pow_mul]
      norm_num [show n-(j+3)=n-j-3 by omega]
    rw [hsign]
    have hrook := rook n j (by omega) hj'
    rw [hrook]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-j < 3)]
    simp

private lemma second_choose (p m k : ℕ) [Fact p.Prime] (h : k < 2*p) :
    ((m+2*p).choose k : ZMod p) - 2 * ((m+p).choose k : ZMod p) + (m.choose k : ZMod p) = 0 := by
  have hpoly := congrArg (coeff · k) (show
      ((1 : (ZMod p)[X]) + X) ^ (m + 2 * p) + (1 + X) ^ m -
        2 * (1 + X) ^ (m + p) = (1 + X) ^ m * X ^ (2 * p) by
    simp only [pow_add, two_mul, add_pow_char, one_pow]
    ring)
  have hc : ((m + 2 * p).choose k : ZMod p) + m.choose k = 2 * (m + p).choose k := by
    simpa [coeff_one_add_X_pow, coeff_mul_X_pow', not_le.2 h, sub_eq_zero] using hpoly
  linear_combination hc

private lemma mod_two_choose (m k : ℕ) (h : k < 4) :
    ((m + 4).choose k : ZMod 2) = m.choose k := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add]
  simpa only [show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero] using second_choose 2 m k h

private def pair (p n j : ℕ) : ZMod p :=
  ((n+j).choose (2*j) : ZMod p) + ((n+j-1).choose (2*j) : ZMod p)

private def falling (p n j : ℕ) : ZMod p :=
  ((n : ZMod p)-j) * ((n : ZMod p)-j-1) * ((n : ZMod p)-j-2)

private lemma cast_count (p n : ℕ) (hp : p.Prime) :
    (count n : ZMod p) = ∑ j ∈ range p, (term n j : ZMod p) := by
  rw [count, Int.cast_sum]
  let L := max (n+1) p
  have ha : range (n+1) ⊆ range L := range_mono (le_max_left _ _)
  have hb : range p ⊆ range L := range_mono (le_max_right _ _)
  have h₁ := sum_subset (f := fun j => (term n j : ZMod p)) ha
    (fun j _ hj => by
      have hlt : n < j := by simpa [Finset.mem_range] using hj
      simp [term, Nat.sub_eq_zero_of_le hlt.le])
  have h₂ := sum_subset (f := fun j => (term n j : ZMod p)) hb
    (fun j _ hj => by
      have hge : p ≤ j := by simpa [Finset.mem_range] using hj
      have hz := (ZMod.natCast_eq_zero_iff j.factorial p).2
        (Nat.dvd_factorial hp.pos hge)
      simp [term, hz])
  exact h₁.trans h₂.symm

private lemma falling_eq (p n j : ℕ) (hj : j ≤ n) :
    (6 : ZMod p) * ((n-j).choose 3 : ZMod p) = falling p n j := by
  have h := congrArg (fun t : ℕ => (t : ZMod p))
    (Nat.descFactorial_eq_factorial_mul_choose (n-j) 3)
  change ((n-j).descFactorial 3 : ZMod p) = _ at h
  norm_num only [Nat.cast_mul, Nat.factorial_succ, Nat.factorial_zero,
    Nat.reduceMul, Nat.cast_ofNat] at h
  rw [← h]
  rw [falling, ← Nat.cast_sub hj]
  let m := n-j
  change (m.descFactorial 3 : ZMod p) = m * ((m : ZMod p)-1) * ((m : ZMod p)-2)
  by_cases hm : 2 ≤ m
  · rw [show m.descFactorial 3 = (m-2)*(m-1)*m by
      simp [Nat.descFactorial_succ, mul_assoc]]
    push_cast [Nat.cast_sub hm, Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  · interval_cases m <;> norm_num [Nat.descFactorial_succ]

private lemma pair_zero (p n j : ℕ) (h : n < j) : pair p n j = 0 := by
  simp (disch := omega) [pair, Nat.choose_eq_zero_of_lt]

private def S (p n : ℕ) : ZMod p :=
  ∑ j ∈ range p,
    (-1 : ZMod p)^(j+3) * (j.factorial : ZMod p) * falling p n j * pair p n j

private lemma six_count (p n : ℕ) (hp : p.Prime) :
    (6 : ZMod p) * (count n : ZMod p) = (-1 : ZMod p)^n * S p n := by
  rw [cast_count p n hp, S, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases hj' : j ≤ n
  · unfold term pair
    push_cast
    rw [show n+j+3=n+(j+3) by omega, pow_add]
    have he := falling_eq p n j hj'
    linear_combination
      ((-1 : ZMod p)^n * (-1 : ZMod p)^(j+3) * (j.factorial : ZMod p)
        * (((n+j).choose (2*j) : ZMod p) + ((n+j-1).choose (2*j) : ZMod p))) * he
  · rw [pair_zero p n j (by omega : n < j)]
    simp [term, Nat.sub_eq_zero_of_le (by omega : n ≤ j)]

private lemma second_sum (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :
    S p (n+2*p) - 2*S p (n+p) + S p n = 0 := by
  unfold S
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro j hm
  have hj : j < p := mem_range.mp hm
  have h1 : falling p (n+p) j = falling p n j := by simp [falling]
  have h2 : falling p (n+2*p) j = falling p n j := by simp [falling]
  rw [h1, h2]
  have hc := second_choose p (n+j) (2*j) (by omega)
  have hc' := second_choose p (n+j-1) (2*j) (by omega)
  unfold pair
  rw [show n+2*p+j=n+j+2*p by omega, show n+p+j=n+j+p by omega,
      show n+j+2*p-1=n+j-1+2*p by omega, show n+j+p-1=n+j-1+p by omega]
  linear_combination
    ((-1 : ZMod p)^(j+3) * (j.factorial : ZMod p) * falling p n j) * (hc+hc')

private lemma terms_mod_two (n j : ℕ) (hn : 3 ≤ n) (hj : j < 2) :
    (term (n+4) j : ZMod 2) = (term n j : ZMod 2) := by
  simp only [term, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  simp only [hneg, one_pow, one_mul]
  rw [show n+4-j=n-j+4 by omega, mod_two_choose _ 3 (by decide),
    show n+4+j=n+j+4 by omega, mod_two_choose _ (2*j) (by omega),
    show n+j+4-1=n+j-1+4 by omega, mod_two_choose _ (2*j) (by omega)]

private lemma main_mod (p n : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hn : 3 ≤ n) :
    (count n : ZMod p) + 2 * (count (n+p) : ZMod p) +
      (count (n+2*p) : ZMod p) = 0 := by
  by_cases hp2 : p = 2
  · subst p
    have he : (count (n+4) : ZMod 2) = (count n : ZMod 2) := by
      rw [cast_count 2 _ Nat.prime_two, cast_count 2 _ Nat.prime_two]
      apply sum_congr rfl
      intro j hj
      exact terms_mod_two n j hn (mem_range.mp hj)
    have hh : (2 : ZMod 2) = 0 := by decide
    simp only [show 2*2=4 by decide, he, hh, zero_mul, add_zero]
    rw [← two_mul, hh, zero_mul]
  · let : Fact p.Prime := ⟨hp⟩
    have h6 : (6 : ZMod p) ≠ 0 := by
      intro hz
      have hv : p ∣ (6 : ℕ) := (ZMod.natCast_eq_zero_iff 6 p).1 hz
      have hp23 : p ∣ 2 ∨ p ∣ 3 := (hp.dvd_mul).1 hv
      rcases hp23 with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
    have hx : (-1 : ZMod p)^p = -1 := (hp.odd_of_ne_two hp2).neg_one_pow
    have hs : (-1 : ZMod p)^(n+p) = -((-1 : ZMod p)^n) := by
      rw [pow_add, hx, mul_neg_one]
    have hs2 : (-1 : ZMod p)^(n+2*p) = (-1 : ZMod p)^n := by
      rw [pow_add, mul_comm 2 p, pow_mul, hx]
      ring
    have h0 := six_count p n hp
    have h1 := six_count p (n+p) hp
    have h2 := six_count p (n+2*p) hp
    rw [hs] at h1
    rw [hs2] at h2
    have hprod : (6 : ZMod p) * ((count n : ZMod p) + 2 * (count (n+p) : ZMod p) +
        (count (n+2*p) : ZMod p)) = 0 := by
      linear_combination h0 + 2*h1 + h2 + ((-1 : ZMod p)^n)*second_sum p n hn
    exact (mul_eq_zero.mp hprod).resolve_left h6

theorem congruence : type_of% @OMA.S_oeis_a000159.main := by
  intro p hp hp3 n hn
  let t := count n + 2*count (n+p) + count (n+2*p)
  have hz : (t : ZMod p) = 0 := by
    simpa [t] using main_mod p n hp hp3 hn
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).1 hz
  refine ⟨m, ?_⟩
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hm
  rw [count_cast n hn, count_cast (n+p) (by omega), count_cast (n+2*p) (by omega)]
  dsimp only [t] at hq
  push_cast at hq
  exact hq
end A000159Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a000159.main := by
  exact A000159Proof.congruence
