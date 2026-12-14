import OMAReductions.R_oeis_a384955_R1

-- Reduction oeis-a384955.R1.H2.R1 of step oeis-a384955.R1.H2
-- Credit: @italianconcerto

/-! Suppose `a m = 10^t * m` with `t` the exponent of 2 in `a m` and `m` an odd multiple of 5.
Legendre's formula for the multinomial coefficient reads, for a prime `p`,
`(p-1) * v_p(a m) + s_p(S) = ∑ s_p(d)` over the decimal digits `d` of `m`, where `S` is the digit
sum of `m` and `s_p` the base-`p` digit sum. Since `v_5(a m) > v_2(a m)`, the cases `p = 2` and
`p = 5` give `∑ (4 s_2(d) - s_5(d)) + s_5(S) + 4 ≤ 4 s_2(S)`. The weight `4 s_2(d) - s_5(d)` is
`0` for `d = 0, 4, 8` and at least `2` for every other digit, so all but `O(log S)` digits of `m`
are `0`, `4` or `8`. The case `9 ∤ S` is split off: there `a m = 10^t * m` has digit sum `S`, so
`9 ∤ a m`, and Legendre at `p = 3` bounds the number of nonzero digits by `s_3(S) + 2`, which
leaves finitely many digit multisets. -/
namespace OMA.R_oeis_a384955_R1_H2_R1

open OMA.S_oeis_a384955

private theorem prod_dvd (ds : List ℕ) : (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add d ds.sum)

private theorem prod_ne (ds : List ℕ) : (ds.map Nat.factorial).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [Nat.factorial_ne_zero, ih]

private theorem fact_eq (m : ℕ) :
    (Nat.digits 10 m).sum.factorial = a m * ((Nat.digits 10 m).map Nat.factorial).prod := by
  dsimp only [a]
  exact (Nat.div_mul_cancel (prod_dvd _)).symm

private theorem leg (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p - 1) * n.factorial.factorization p + (Nat.digits p n).sum = n := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

private theorem legList (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    (p - 1) * ((ds.map Nat.factorial).prod).factorization p
      + (ds.map fun d => (Nat.digits p d).sum).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (prod_ne ds), Finsupp.add_apply, Nat.mul_add]
    have := leg p hp d
    linarith

private theorem key (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p - 1) * (a m).factorization p + (Nat.digits p (Nat.digits 10 m).sum).sum
      = ((Nat.digits 10 m).map fun d => (Nat.digits p d).sum).sum := by
  have h1 := leg p hp (Nat.digits 10 m).sum
  have h2 := legList p hp (Nat.digits 10 m)
  have ha : a m ≠ 0 := by
    intro h
    have e := fact_eq m
    rw [h, zero_mul] at e
    exact Nat.factorial_ne_zero _ e
  rw [fact_eq, Nat.factorization_mul ha (prod_ne _), Finsupp.add_apply, Nat.mul_add] at h1
  linarith

private theorem weight (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    (ds.map fun d => 4 * (Nat.digits 2 d).sum - (Nat.digits 5 d).sum).sum
      + (ds.map fun d => (Nat.digits 5 d).sum).sum
      = 4 * (ds.map fun d => (Nat.digits 2 d).sum).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have c : ∀ d : Fin 10, (Nat.digits 5 d.val).sum ≤ 4 * (Nat.digits 2 d.val).sum := by
      decide +kernel
    have hd : (Nat.digits 5 d).sum ≤ 4 * (Nat.digits 2 d).sum := c ⟨d, h d (by simp)⟩
    have hi := ih fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The finite case: the digit sum of `m` is not a multiple of 9. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 5 ∣ m → ¬2 ∣ m → 25 ≤ (Nat.digits 10 m).sum →
    ¬9 ∣ (Nat.digits 10 m).sum → a m ≠ 10^((a m).factorization 2)*m

/-- The core: the digit sum of `m` is a multiple of 9 and the digits of `m` satisfy the weight
inequality forced by `v_5(a m) > v_2(a m)` (so almost all of them are 0, 4 or 8). -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 11685817 ∣ m → 5 ∣ m → ¬2 ∣ m → 25 ≤ (Nat.digits 10 m).sum →
    9 ∣ (Nat.digits 10 m).sum → 0 < (a m).factorization 2 →
    ((Nat.digits 10 m).map fun d => 4 * (Nat.digits 2 d).sum - (Nat.digits 5 d).sum).sum
      + (Nat.digits 5 (Nat.digits 10 m).sum).sum + 4 ≤ 4 * (Nat.digits 2 (Nat.digits 10 m).sum).sum →
    a m ≠ 10^((a m).factorization 2)*m

theorem main : H1 → H2 → OMA.R_oeis_a384955_R1.H2 := by
  intro h1 h2 m hm hM h5 hodd hS hv
  by_cases h9 : 9 ∣ (Nat.digits 10 m).sum
  · intro heq
    refine h2 m hm hM h5 hodd hS h9 hv ?_ heq
    have k2 := key 2 Nat.prime_two m
    have k5 := key 5 (by norm_num) m
    have hw := weight (Nat.digits 10 m) (fun d hd => Nat.digits_lt_base (by norm_num) hd)
    have v5 : (a m).factorization 2 + 1 ≤ (a m).factorization 5 := by
      have h10 : (10 : ℕ).factorization 5 = 1 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.prime_two.factorization, (by norm_num : Nat.Prime 5).factorization]
      have hpos := Nat.Prime.factorization_pos_of_dvd (by norm_num : Nat.Prime 5) hm.ne' h5
      generalize (a m).factorization 2 = t at heq
      rw [heq, Nat.factorization_mul (by positivity) hm.ne', Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, h10]
      simp only [smul_eq_mul, mul_one]
      clear hM h5 hodd h9 heq k2 k5 hw hS hv
      omega
    clear hM h5 hodd h9 heq hS hv hm
    omega
  · exact h1 m hm h5 hodd hS h9

end OMA.R_oeis_a384955_R1_H2_R1
