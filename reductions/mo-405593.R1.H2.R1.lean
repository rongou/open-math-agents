import OMAReductions.R_mo_405593_R1

/-! Two uniform filters for the modular Erdős-polynomial test. -/

namespace OMA.R_mo_405593_R1_H2_R1

open Finset Polynomial

private noncomputable def grid (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), X ^ (i * j)

theorem grid_mod_two (n : ℕ) :
    grid (ZMod 2) n = ∑ i ∈ range (n + 1), X ^ (i * i) := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    let m := n + 1
    change grid (ZMod 2) m = ∑ i ∈ range (m + 1), X ^ (i * i)
    have hprev : grid (ZMod 2) n = (∑ i ∈ range m, X ^ (i * i)) := ih
    unfold grid at hprev ⊢
    rw [sum_range_succ, sum_range_succ (f := fun i => (X : (ZMod 2)[X]) ^ (i * i))]
    simp_rw [sum_range_succ (n := m) (f := fun j => (X : (ZMod 2)[X]) ^ (_ * j))]
    rw [sum_add_distrib, hprev]
    have hlast : (∑ j ∈ range m, (X : (ZMod 2)[X]) ^ (m * j)) =
        ∑ j ∈ range m, (X : (ZMod 2)[X]) ^ (j * m) := by
      apply sum_congr rfl
      intro j _
      rw [Nat.mul_comm m j]
    rw [hlast]
    generalize (∑ j ∈ range m, (X : (ZMod 2)[X]) ^ (j * m)) = t
    have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero ((ZMod 2)[X]) 2
    have cancel : t + t = 0 := by rw [← two_mul, htwo, zero_mul]
    linear_combination cancel

private theorem count_lt_pow (n : ℕ) (hn : 6 ≤ n) : (n : ℤ) * (n + 2) < 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num
  | succ k hk =>
    rw [Nat.add_succ, pow_succ]
    push_cast at hk ⊢
    have hnonneg : 0 ≤ (k : ℤ) := by positivity
    nlinarith only [hk, hnonneg, sq_nonneg (k : ℤ)]

private theorem eval_grid_ne_zero {n : ℕ} (hn : 6 ≤ n) {a : ℤ} (ha : 1 < a) :
    (grid ℤ n).eval (-a) ≠ 0 := by
  let B : ℤ := a ^ (n * (n - 1))
  have hB : 0 < B := pow_pos (by omega) _
  have term (i j : ℕ) (hi : i * j ≤ n * (n - 1)) : |(-a) ^ (i * j)| ≤ B := by
    rw [abs_pow, abs_neg, abs_of_nonneg (by omega : 0 ≤ a)]
    exact pow_le_pow_right₀ (by omega) hi
  let R : ℤ :=
    (∑ i ∈ range n, ∑ j ∈ range (n + 1), (-a) ^ (i * j)) +
      ∑ j ∈ range n, (-a) ^ (n * j)
  have heval : (grid ℤ n).eval (-a) = R + (-a) ^ (n * n) := by
    simp only [grid, eval_finsetSum, eval_pow, eval_X]
    rw [sum_range_succ, sum_range_succ (f := fun j => (-a) ^ (n * j))]
    simp [R, add_assoc]
  have hrow (i : ℕ) (hi : i ∈ range n) :
      |∑ j ∈ range (n + 1), (-a) ^ (i * j)| ≤ (n + 1 : ℤ) * B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ range (n + 1), B := by
        apply sum_le_sum
        intro j hj
        exact term i j (by
          have hi' : i ≤ n - 1 := by have := mem_range.mp hi; omega
          have hj' : j ≤ n := by have := mem_range.mp hj; omega
          simpa [Nat.mul_comm] using Nat.mul_le_mul hi' hj')
      _ = (n + 1 : ℤ) * B := by simp
  have hlast : |∑ j ∈ range n, (-a) ^ (n * j)| ≤ (n : ℤ) * B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ range n, B := by
        apply sum_le_sum
        intro j hj
        exact term n j (Nat.mul_le_mul_left _ (by have := mem_range.mp hj; omega))
      _ = (n : ℤ) * B := by simp
  have hprefix : |∑ i ∈ range n, ∑ j ∈ range (n + 1), (-a) ^ (i * j)| ≤
      (n : ℤ) * ((n + 1 : ℤ) * B) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ range n, (n + 1 : ℤ) * B := sum_le_sum hrow
      _ = (n : ℤ) * ((n + 1 : ℤ) * B) := by simp
  have hR : |R| ≤ (n : ℤ) * (n + 2) * B := by
    dsimp [R]
    apply (abs_add_le _ _).trans
    convert add_le_add hprefix hlast using 1
    ring
  have hlead : |(-a) ^ (n * n)| = a ^ n * B := by
    rw [abs_pow, abs_neg, abs_of_nonneg (by omega : 0 ≤ a)]
    dsimp [B]
    rw [← pow_add, show n + n * (n - 1) = n * n by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hnn : n ≤ n * n := by simpa using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      omega]
  have hs : |R| < |(-a) ^ (n * n)| := by
    rw [hlead]
    have hpow : (2 : ℤ) ^ n ≤ a ^ n := pow_le_pow_left₀ (by norm_num) (by omega) _
    exact hR.trans_lt (mul_lt_mul_of_pos_right ((count_lt_pow n hn).trans_le hpow) hB)
  intro hz
  rw [heval, add_eq_zero_iff_eq_neg] at hz
  exact (ne_of_lt hs) (by rw [hz, abs_neg])

theorem prime_excludes_linear {n : ℕ} (hn : 6 ≤ n) {a : ℤ} (ha : 1 < a) :
    ∃ p : ℕ, p.Prime ∧ ∀ A : (ZMod p)[X], A.Monic → A.natDegree = 1 →
      A.coeff 0 = (a : ZMod p) → ¬ A ∣ grid (ZMod p) n := by
  let v : ℤ := (grid ℤ n).eval (-a)
  have hv : v ≠ 0 := eval_grid_ne_zero hn ha
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (v.natAbs + 1)
  have hcast : (v : ZMod p) ≠ 0 := by
    intro e
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp e
    have hd : p ∣ v.natAbs := Int.natCast_dvd.mp e
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hd
    omega
  refine ⟨p, hp, ?_⟩
  intro A hA hd hc hdiv
  rw [hA.eq_X_add_C hd, hc,
    show (X : (ZMod p)[X]) + C (a : ZMod p) = X - C (-(a : ZMod p)) by
      rw [C_neg, sub_neg_eq_add]] at hdiv
  have he := dvd_iff_isRoot.mp hdiv
  apply hcast
  change (((grid ℤ n).eval (-a) : ℤ) : ZMod p) = 0
  simp only [grid, eval_finsetSum, eval_pow, eval_X, Int.cast_sum, Int.cast_pow, Int.cast_neg]
  simpa [grid, Polynomial.IsRoot, eval_finsetSum] using he

theorem split_requires_large_n {n : ℕ} {a b : ℤ}
    (ha : 1 < a) (hb : 1 < b) (h : a * b = 2 * n + 1) (hc : IsCoprime a b) : 7 ≤ n := by
  have e : (a % 2 * (b % 2)) % 2 = 1 := by
    rw [← Int.mul_emod, h]
    omega
  have haodd : a % 2 = 1 := by
    by_contra he
    have hzero : a % 2 = 0 := by omega
    simp [hzero] at e
  have hbodd : b % 2 = 1 := by
    by_contra he
    have hzero : b % 2 = 0 := by omega
    simp [hzero] at e
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  by_cases ha5 : 5 ≤ a
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha5) (sub_nonneg.mpr hb3)]
  · have haeq : a = 3 := by omega
    have hb5 : 5 ≤ b := by
      by_contra! hsmall
      have hbeq : b = 3 := by omega
      norm_num [haeq, hbeq, Int.isCoprime_iff_gcd_eq_one] at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr ha3) (sub_nonneg.mpr hb5)]

/-- In the even case, an odd prime excludes every nonlinear even-degree candidate that
survives the square-exponent polynomial in characteristic two. -/
def H1 : Prop :=
  ∀ (n : ℕ), 7 ≤ n → Even n → ∀ (a b : ℤ),
    1 < a → 1 < b → a * b = 2 * n + 1 → IsCoprime a b →
    ∀ d : ℕ, 2 ≤ d → 2 * d ≤ n * n → Even d →
    (∃ A : (ZMod 2)[X], A.Monic ∧ A.natDegree = d ∧ A.coeff 0 = (a : ZMod 2) ∧
      A ∣ ∑ i ∈ range (n + 1), X ^ (i * i)) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ A : (ZMod p)[X], A.Monic → A.natDegree = d →
      A.coeff 0 = (a : ZMod p) → ¬ A ∣ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), X ^ (i * j)

/-- In the odd case, first remove all linear candidates and those excluded in characteristic two. -/
def H2 : Prop :=
  ∀ (n : ℕ), 7 ≤ n → Odd n → ∀ (a b : ℤ),
    1 < a → 1 < b → a * b = 2 * n + 1 → IsCoprime a b →
    ∀ d : ℕ, 2 ≤ d → 2 * d ≤ n * n →
    (∃ A : (ZMod 2)[X], A.Monic ∧ A.natDegree = d ∧ A.coeff 0 = (a : ZMod 2) ∧
      A ∣ ∑ i ∈ range (n + 1), X ^ (i * i)) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ A : (ZMod p)[X], A.Monic → A.natDegree = d →
      A.coeff 0 = (a : ZMod p) → ¬ A ∣ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), X ^ (i * j)

theorem main : H1 → H2 → OMA.R_mo_405593_R1.H2 := by
  intro he ho n _ a b ha hb hab hc d hd hbound hpar
  have hn := split_requires_large_n ha hb hab hc
  by_cases hl : d = 1
  · subst d
    simpa only [grid] using prime_excludes_linear (n := n) (by omega) ha
  by_cases htwo : ∃ A : (ZMod 2)[X], A.Monic ∧ A.natDegree = d ∧ A.coeff 0 = (a : ZMod 2) ∧
      A ∣ ∑ i ∈ range (n + 1), X ^ (i * i)
  · have hd' : 2 ≤ d := by omega
    have witness := match Nat.even_or_odd n with
      | .inl hen => he n hn hen a b ha hb hab hc d hd' hbound (hpar hen) htwo
      | .inr hon => ho n hn hon a b ha hb hab hc d hd' hbound htwo
    obtain ⟨p, hp, _, hw⟩ := witness
    exact ⟨p, hp, hw⟩
  · refine ⟨2, by decide, fun A hm hdeg hconst hdiv => htwo ⟨A, hm, hdeg, hconst, ?_⟩⟩
    rw [← grid_mod_two]
    exact hdiv

end OMA.R_mo_405593_R1_H2_R1
