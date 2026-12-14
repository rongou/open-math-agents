import OMAReductions.R_oeis_a002893_R2_H3_R1

namespace A002893BinarySuccessor

private theorem twicePower_ge_linear (a : Nat) : 3 * a + 1 ≤ 2 ^ (a + 1) := by
  induction a with
  | zero => decide
  | succ a ih =>
      rw [show a.succ + 1 = a + 1 + 1 by omega, Nat.pow_succ]
      by_cases ha : a = 0
      · subst a
        decide
      · omega

/-- In the coefficient estimate, `s` is the binary digit sum of `u - 1`. -/
theorem valuation_offset_bound (a u s : Nat) (hu : 1 ≤ u) (hs : s ≤ u - 1) :
    3 * a + 1 + s ≤ 2 ^ (a + 1) * u := by
  have hlinear := twicePower_ge_linear a
  have hpositive : 1 ≤ 2 ^ (a + 1) := by omega
  have hscaled : u - 1 ≤ 2 ^ (a + 1) * (u - 1) := by
    simpa using Nat.mul_le_mul_right (u - 1) hpositive
  have hdecomp : u - 1 + 1 = u := by omega
  have hprod : 2 ^ (a + 1) * (u - 1) + 2 ^ (a + 1) = 2 ^ (a + 1) * u := by
    calc
      2 ^ (a + 1) * (u - 1) + 2 ^ (a + 1) =
          2 ^ (a + 1) * (u - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ (a + 1) * u := by rw [hdecomp]
  omega

/-- The positive residue forced for a root exceeds the bound (2(t+1)^2). -/
theorem residue_excludes_small_root {t modulus d : Nat} (ht : 16 ≤ t)
    (hmod : 4 * modulus = t * t * t) (hd : 0 < d)
    (hbound : d ≤ 2 * (t + 1) * (t + 1)) (hdiv : modulus ∣ d + 2 * t - 2) :
    False := by
  have hSquare : 16 * t ≤ t * t := Nat.mul_le_mul_right t ht
  have hquad : 8 * t + 24 < t * t := by omega
  have hcubic := Nat.mul_lt_mul_of_pos_right hquad (by omega : 0 < t)
  rw [Nat.add_mul, Nat.mul_assoc 8 t t] at hcubic
  have hExpanded : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hbound' : d ≤ 2 * (t * t + 2 * t + 1) := by
    simpa only [Nat.mul_assoc, hExpanded] using hbound
  have hPositive : 0 < d + 2 * t - 2 := by omega
  have hDivLe := Nat.le_of_dvd hPositive hdiv
  omega


end A002893BinarySuccessor

namespace A002893BinarySuccessor

/-- Sum of the digits of a natural number in base two. -/
def binaryDigitSum (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + binaryDigitSum (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem binaryDigitSum_zero : binaryDigitSum 0 = 0 := by
  rw [binaryDigitSum]
  simp

theorem binaryDigitSum_even (q : Nat) : binaryDigitSum (2 * q) = binaryDigitSum q := by
  by_cases h : q = 0
  · subst q
    rfl
  · rw [binaryDigitSum, if_neg (by omega : 2 * q ≠ 0),
      show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega, Nat.zero_add]

theorem binaryDigitSum_odd (q : Nat) :
    binaryDigitSum (2 * q + 1) = binaryDigitSum q + 1 := by
  rw [binaryDigitSum, if_neg (by omega : 2 * q + 1 ≠ 0),
    show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega, Nat.add_comm]

theorem binaryDigitSum_bit (q r : Nat) (hr : r < 2) :
    binaryDigitSum (2 * q + r) = binaryDigitSum q + r := by
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl
  · simpa only [Nat.add_zero] using binaryDigitSum_even q
  · exact binaryDigitSum_odd q

theorem binaryDigitSum_two_pow (m : Nat) : binaryDigitSum (2 ^ m) = 1 := by
  induction m with
  | zero =>
      rw [Nat.pow_zero]
      have h := binaryDigitSum_odd 0
      simpa only [Nat.mul_zero, Nat.zero_add, binaryDigitSum_zero] using h
  | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_comm, binaryDigitSum_even, ih]

theorem binaryDigitSum_two_pow_add_one {m : Nat} (hm : 1 ≤ m) :
    binaryDigitSum (2 ^ m + 1) = 2 := by
  cases m with
  | zero => omega
  | succ m =>
      rw [Nat.pow_succ, Nat.mul_comm, binaryDigitSum_odd, binaryDigitSum_two_pow]

/-- Complement within exactly `m` binary digits. -/
theorem binaryDigitSum_complement (m x : Nat) (hx : x < 2 ^ m) :
    binaryDigitSum (2 ^ m - 1 - x) + binaryDigitSum x = m := by
  induction m generalizing x with
  | zero =>
      rw [Nat.pow_zero] at hx ⊢
      have hx0 : x = 0 := by omega
      subst x
      change binaryDigitSum 0 + binaryDigitSum 0 = 0
      simp [binaryDigitSum_zero]
  | succ m ih =>
      have hpow : 2 ^ m.succ = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hx ⊢
      let q := x / 2
      let r := x % 2
      have hform : x = 2 * q + r := by dsimp [q, r]; omega
      have hq : q < 2 ^ m := by dsimp [q]; omega
      have hr : r < 2 := by dsimp [r]; omega
      have hcomplement :
          2 * 2 ^ m - 1 - x = 2 * (2 ^ m - 1 - q) + (1 - r) := by omega
      have hlast : 1 - r < 2 := by omega
      have hxDigits : binaryDigitSum x = binaryDigitSum q + r := by
        calc
          binaryDigitSum x = binaryDigitSum (2 * q + r) := congrArg binaryDigitSum hform
          _ = binaryDigitSum q + r := binaryDigitSum_bit q r hr
      rw [hcomplement, binaryDigitSum_bit _ _ hlast, hxDigits]
      have h := ih q hq
      omega

theorem binaryDigitSum_two_pow_mul_sub_one (a u : Nat) (hu : 0 < u) :
    binaryDigitSum (2 ^ a * u - 1) = a + binaryDigitSum (u - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      have hpow : 2 ^ a.succ * u = 2 * (2 ^ a * u) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      have hpositive : 0 < 2 ^ a * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
      have hrewrite : 2 * (2 ^ a * u) - 1 = 2 * (2 ^ a * u - 1) + 1 := by omega
      rw [hpow, hrewrite, binaryDigitSum_odd, ih]
      omega

theorem binaryDigitSum_two_pow_mul (a u : Nat) :
    binaryDigitSum (2 ^ a * u) = binaryDigitSum u := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc, binaryDigitSum_even, ih]

theorem binaryDigitSum_odd_predecessor (u : Nat) (ho : u % 2 = 1) :
    binaryDigitSum u = binaryDigitSum (u - 1) + 1 := by
  let q := u / 2
  have hu : u = 2 * q + 1 := by dsimp [q]; omega
  have hp : u - 1 = 2 * q := by omega
  calc
    binaryDigitSum u = binaryDigitSum (2 * q + 1) := congrArg binaryDigitSum hu
    _ = binaryDigitSum q + 1 := binaryDigitSum_odd q
    _ = binaryDigitSum (u - 1) + 1 := by rw [hp, binaryDigitSum_even]

theorem binaryDigitSum_le_self (n : Nat) : binaryDigitSum n ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp [binaryDigitSum_zero]
  · rw [binaryDigitSum, if_neg hn]
    have h := binaryDigitSum_le_self (n / 2)
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem exists_two_pow_mul_odd (k : Nat) (hk : 0 < k) :
    ∃ a u : Nat, u % 2 = 1 ∧ k = 2 ^ a * u := by
  by_cases h : k % 2 = 1
  · exact ⟨0, k, h, by simp⟩
  · have hhalf : 0 < k / 2 := by omega
    obtain ⟨a, u, hu, heq⟩ := exists_two_pow_mul_odd (k / 2) hhalf
    refine ⟨a + 1, u, hu, ?_⟩
    calc
      k = 2 * (k / 2) := by omega
      _ = 2 * (2 ^ a * u) := by rw [heq]
      _ = 2 ^ (a + 1) * u := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
termination_by k
decreasing_by exact Nat.div_lt_self hk (by decide)


end A002893BinarySuccessor

namespace A002893BinarySuccessor

/-- Kummer's digit expression bounds every tail term after evaluation at an
integer of 2-adic valuation one. -/
theorem binary_tail_estimate (m j : Nat) (hm : 1 ≤ m) (hjlo : 2 ≤ j) (hjhi : j ≤ 2 ^ m + 1) :
    3 * m - 1 ≤
      j + 2 * (binaryDigitSum j + binaryDigitSum (2 ^ m + 1 - j) - 2) +
        binaryDigitSum (2 ^ m + 1 - j) := by
  let q := j / 2
  let r := j % 2
  have hq : 0 < q := by dsimp [q]; omega
  have hr : r < 2 := by dsimp [r]; omega
  have hform : j = 2 * q + r := by dsimp [q, r]; omega
  obtain ⟨a, u, huOdd, hqFactor⟩ := exists_two_pow_mul_odd q hq
  have hu : 0 < u := by omega
  let s := binaryDigitSum (u - 1)
  have huDigits : binaryDigitSum u = s + 1 := binaryDigitSum_odd_predecessor u huOdd
  have hqDigits : binaryDigitSum q = s + 1 := by
    rw [hqFactor, binaryDigitSum_two_pow_mul, huDigits]
  have hqPredDigits : binaryDigitSum (q - 1) = a + s := by
    rw [hqFactor, binaryDigitSum_two_pow_mul_sub_one a u hu]
  have hjDigits : binaryDigitSum j = s + 1 + r := by
    calc
      binaryDigitSum j = binaryDigitSum (2 * q + r) := congrArg binaryDigitSum hform
      _ = binaryDigitSum q + r := binaryDigitSum_bit q r hr
      _ = s + 1 + r := by rw [hqDigits]
  have hpred : j - 2 = 2 * (q - 1) + r := by omega
  have hpredDigits : binaryDigitSum (j - 2) = a + s + r := by
    rw [hpred, binaryDigitSum_bit _ _ hr, hqPredDigits]
  have hcompl : 2 ^ m - 1 - (j - 2) = 2 ^ m + 1 - j := by omega
  have hsum := binaryDigitSum_complement m (j - 2) (by omega)
  rw [hcompl, hpredDigits] at hsum
  have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
  have hjFactor : j = 2 ^ (a + 1) * u + r := by
    calc
      j = 2 * q + r := hform
      _ = 2 * (2 ^ a * u) + r := by rw [hqFactor]
      _ = 2 ^ (a + 1) * u + r := by rw [hpow, Nat.mul_assoc]
  have ha : a < m := by
    by_cases h : a < m
    · exact h
    · have hma : m ≤ a := by omega
      have hMono := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hma
      have hTwo : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hm
      have hProduct : 2 ^ (a + 1) ≤ 2 ^ (a + 1) * u := by
        simpa using Nat.mul_le_mul_left (2 ^ (a + 1)) (show 1 ≤ u by omega)
      omega
  have hbound := valuation_offset_bound a u s (by omega) (binaryDigitSum_le_self (u - 1))
  omega


end A002893BinarySuccessor

namespace A002893BinarySuccessor

local instance coefficientPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem binaryDigitSum_eq_sum_digits (n : Nat) : binaryDigitSum n = (Nat.digits 2 n).sum := by
  by_cases hn : n = 0
  · subst n
    simp [binaryDigitSum_zero]
  · rw [binaryDigitSum, if_neg hn,
      Nat.digits_def' (by decide : 1 < (2 : Nat)) (Nat.pos_of_ne_zero hn), List.sum_cons,
      binaryDigitSum_eq_sum_digits (n / 2)]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem central_choose_valuation (k : Nat) :
    padicValNat 2 ((2 * k).choose k) = binaryDigitSum k := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (n := k) (k := k)
  simpa only [Nat.reduceSub, Nat.one_mul, ← binaryDigitSum_eq_sum_digits,
    ← two_mul k, binaryDigitSum_even, Nat.add_sub_cancel] using h

def sunCoefficient (n k : Nat) : Nat := n.choose k ^ 2 * (2 * k).choose k

theorem sunCoefficient_pos {n k : Nat} (hk : k ≤ n) : 0 < sunCoefficient n k := by
  unfold sunCoefficient
  exact Nat.mul_pos (Nat.pow_pos (Nat.choose_pos hk)) (Nat.choose_pos (by omega))

private theorem sunCoefficient_valuation {n k : Nat} (hk : k ≤ n) :
    padicValNat 2 (sunCoefficient n k) = 2 * padicValNat 2 (n.choose k) + binaryDigitSum k := by
  rw [sunCoefficient, padicValNat.mul (pow_ne_zero _ (Nat.choose_ne_zero hk))
    (Nat.choose_ne_zero (by omega : k ≤ 2 * k)), padicValNat.pow, central_choose_valuation]

theorem leading_coefficient_valuation {m : Nat} (hm : 1 ≤ m) :
    padicValNat 2 (sunCoefficient (2 ^ m + 1) (2 ^ m + 1)) = 2 := by
  simp [sunCoefficient, central_choose_valuation, binaryDigitSum_two_pow_add_one hm]

theorem penultimate_coefficient_valuation {m : Nat} (hm : 1 ≤ m) :
    padicValNat 2 (sunCoefficient (2 ^ m + 1) (2 ^ m)) = 1 := by
  let k := 2 ^ m
  let n := k + 1
  have hkn : k ≤ n := Nat.le_succ k
  have hn : n - k = 1 := by dsimp [n]; omega
  have hkDigits : binaryDigitSum k = 1 := binaryDigitSum_two_pow m
  have hnDigits : binaryDigitSum n = 2 := binaryDigitSum_two_pow_add_one hm
  have hOne : binaryDigitSum 1 = 1 := by simpa using binaryDigitSum_two_pow 0
  have hChoose : padicValNat 2 (n.choose k) = 0 := by
    have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) hkn
    simpa only [Nat.reduceSub, Nat.one_mul, ← binaryDigitSum_eq_sum_digits, hn, hOne,
      hkDigits, hnDigits, Nat.reduceAdd] using h
  change padicValNat 2 (sunCoefficient n k) = 1
  simp [sunCoefficient_valuation hkn, hChoose, hkDigits]

theorem tail_coefficient_valuation {m j : Nat} (hm : 1 ≤ m) (hjlo : 2 ≤ j) (hjhi : j ≤ 2 ^ m + 1) :
    3 * m - 1 ≤ j + padicValNat 2 (sunCoefficient (2 ^ m + 1) (2 ^ m + 1 - j)) := by
  let n := 2 ^ m + 1
  let k := n - j
  have hk : k ≤ n := Nat.sub_le n j
  have hsub : n - k = j := by dsimp [n, k]; omega
  have hnDigits : binaryDigitSum n = 2 := binaryDigitSum_two_pow_add_one hm
  have hChoose : padicValNat 2 (n.choose k) = binaryDigitSum j + binaryDigitSum k - 2 := by
    have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) hk
    simpa only [Nat.reduceSub, Nat.one_mul, ← binaryDigitSum_eq_sum_digits, hsub, hnDigits,
      Nat.add_comm] using h
  change 3 * m - 1 ≤ j + padicValNat 2 (sunCoefficient n k)
  rw [sunCoefficient_valuation hk, hChoose, ← Nat.add_assoc]
  exact binary_tail_estimate m j hm hjlo hjhi

theorem tail_coefficient_dvd {m j d : Nat} (hm : 1 ≤ m) (hjlo : 2 ≤ j)
    (hjhi : j ≤ 2 ^ m + 1) (hd : 0 < d) (hdValuation : 1 ≤ padicValNat 2 d) :
    2 ^ (3 * m - 1) ∣ d ^ j * sunCoefficient (2 ^ m + 1) (2 ^ m + 1 - j) := by
  rw [padicValNat_dvd_iff_of_ne_one (by decide : (2 : Nat) ≠ 1)]
  right
  rw [padicValNat.mul (pow_ne_zero _ hd.ne')
    (sunCoefficient_pos (Nat.sub_le (2 ^ m + 1) j)).ne', padicValNat.pow]
  have hmult : j ≤ j * padicValNat 2 d := by
    simpa using Nat.mul_le_mul_left j hdValuation
  have hTail := tail_coefficient_valuation hm hjlo hjhi
  omega


end A002893BinarySuccessor

namespace A002893BinarySuccessor

open Polynomial

private theorem even_coefficients_below_degree {A : ℤ[X]} (hm : A.Monic) {n : ℕ}
    (hd : A.map (Int.castRingHom (ZMod 2)) ∣ X ^ n) {i : ℕ} (hi : i < A.natDegree) :
    (2 : ℤ) ∣ A.coeff i := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let cast := Int.castRingHom (ZMod 2)
  obtain ⟨k, _, hassoc⟩ :=
    (dvd_prime_pow (Polynomial.prime_X : Prime (X : (ZMod 2)[X])) n).mp hd
  have heq : A.map cast = X ^ k :=
    eq_of_monic_of_associated (hm.map cast) (monic_X_pow k) hassoc
  have hdegree : A.natDegree = k := by
    rw [← hm.natDegree_map cast, heq, natDegree_X_pow]
  have hzero : (A.coeff i : ZMod 2) = 0 := by
    have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff i) heq
    rw [coeff_map, coeff_X_pow, if_neg (by omega : i ≠ k)] at hcoeff
    exact hcoeff
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coeff i) 2).mp hzero

/-- In a proper monic factorization under these hypotheses one factor is linear. -/
theorem linear_factor_of_mod_two {P A B : ℤ[X]} {n : ℕ}
    (hfactor : A * B = P) (hA : A.Monic) (hB : B.Monic)
    (hApos : 0 < A.natDegree) (hBpos : 0 < B.natDegree)
    (hmod : P.map (Int.castRingHom (ZMod 2)) = X ^ n)
    (hlin : ¬ (4 : ℤ) ∣ P.coeff 1) :
    A.natDegree = 1 ∨ B.natDegree = 1 := by
  let cast := Int.castRingHom (ZMod 2)
  have hprod : A.map cast * B.map cast = X ^ n := by
    rw [← Polynomial.map_mul, hfactor]
    exact hmod
  have hAdvd : A.map cast ∣ X ^ n := ⟨B.map cast, hprod.symm⟩
  have hBdvd : B.map cast ∣ X ^ n := ⟨A.map cast, by rw [mul_comm]; exact hprod.symm⟩
  by_contra! h
  obtain ⟨a₀, ha₀⟩ := even_coefficients_below_degree hA hAdvd hApos
  obtain ⟨a₁, ha₁⟩ := even_coefficients_below_degree hA hAdvd (show 1 < A.natDegree by omega)
  obtain ⟨b₀, hb₀⟩ := even_coefficients_below_degree hB hBdvd hBpos
  obtain ⟨b₁, hb₁⟩ := even_coefficients_below_degree hB hBdvd (show 1 < B.natDegree by omega)
  apply hlin
  refine ⟨a₀ * b₁ + a₁ * b₀, ?_⟩
  rw [← hfactor, mul_coeff_one]
  simp [ha₀, ha₁, hb₀, hb₁] <;> ring

private theorem monic_linear_has_root {f : ℤ[X]} (hf : f.Monic) (hDegree : f.natDegree = 1) :
    f.eval (-f.coeff 0) = 0 := by
  have hLeading : f.coeff 1 = 1 := by rw [← hDegree, coeff_natDegree, hf.leadingCoeff]
  have hForm : f = X + C (f.coeff 0) := by
    simpa [hLeading] using eq_X_add_C_of_natDegree_le_one hDegree.le
  calc
    f.eval (-f.coeff 0) = (X + C (f.coeff 0)).eval (-f.coeff 0) :=
      congrArg (fun p : ℤ[X] => p.eval (-f.coeff 0)) hForm
    _ = 0 := by simp

theorem irreducible_of_mod_two_and_no_integer_root {P : ℤ[X]} {n : ℕ}
    (hMonic : P.Monic) (hNeOne : P ≠ 1)
    (hMod : P.map (Int.castRingHom (ZMod 2)) = X ^ n)
    (hLinearCoefficient : ¬ (4 : ℤ) ∣ P.coeff 1)
    (hNoRoots : ∀ t : ℤ, P.eval t ≠ 0) :
    Irreducible P := by
  refine (hMonic.irreducible_iff_natDegree).mpr ⟨hNeOne, ?_⟩
  intro A B hA hB hFactor
  by_cases hA0 : A.natDegree = 0
  · exact Or.inl hA0
  by_cases hB0 : B.natDegree = 0
  · exact Or.inr hB0
  have hLinear :=
    linear_factor_of_mod_two hFactor hA hB (Nat.pos_of_ne_zero hA0) (Nat.pos_of_ne_zero hB0)
      hMod hLinearCoefficient
  rcases hLinear with hA1 | hB1
  · exact (hNoRoots (-A.coeff 0) (by
      rw [← hFactor, eval_mul, monic_linear_has_root hA hA1, zero_mul])).elim
  · exact (hNoRoots (-B.coeff 0) (by
      rw [← hFactor, eval_mul, monic_linear_has_root hB hB1, mul_zero])).elim


end A002893BinarySuccessor

namespace A002893BinarySuccessor

theorem sunCoefficient_step (n k : Nat) :
    (k + 1) ^ 3 * sunCoefficient n (k + 1) =
      2 * (2 * k + 1) * (n - k) ^ 2 * sunCoefficient n k := by
  have hChoose : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
    simpa only [Nat.mul_comm] using Nat.choose_succ_right_eq n k
  have hCentral : (k + 1) * (2 * (k + 1)).choose (k + 1) =
      2 * (2 * k + 1) * (2 * k).choose k := Nat.succ_mul_centralBinom_succ k
  calc
    (k + 1) ^ 3 * sunCoefficient n (k + 1) =
        ((k + 1) * n.choose (k + 1)) ^ 2 *
          ((k + 1) * (2 * (k + 1)).choose (k + 1)) := by
      unfold sunCoefficient
      ring
    _ = ((n - k) * n.choose k) ^ 2 * (2 * (2 * k + 1) * (2 * k).choose k) := by
      rw [hChoose, hCentral]
    _ = 2 * (2 * k + 1) * (n - k) ^ 2 * sunCoefficient n k := by
      unfold sunCoefficient
      ring

theorem sunCoefficient_step_bound (n k : Nat) :
    sunCoefficient n (k + 1) ≤ 2 * n ^ 2 * sunCoefficient n k := by
  have hSquare : 2 * k + 1 ≤ (k + 1) ^ 2 := by
    calc
      2 * k + 1 ≤ k * k + (2 * k + 1) := Nat.le_add_left _ _
      _ = (k + 1) ^ 2 := by ring
  have hCube : 2 * k + 1 ≤ (k + 1) ^ 3 :=
    hSquare.trans (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 2 ≤ 3))
  have hN : (n - k) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le n k) 2
  have hLE : (k + 1) ^ 3 * sunCoefficient n (k + 1) ≤
      (k + 1) ^ 3 * (2 * n ^ 2 * sunCoefficient n k) := by
    rw [sunCoefficient_step]
    calc
      2 * (2 * k + 1) * (n - k) ^ 2 * sunCoefficient n k ≤
          2 * (k + 1) ^ 3 * n ^ 2 * sunCoefficient n k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hCube) hN)
      _ = (k + 1) ^ 3 * (2 * n ^ 2 * sunCoefficient n k) := by ring
  by_contra h
  have hStrict : 2 * n ^ 2 * sunCoefficient n k < sunCoefficient n (k + 1) := by omega
  exact (not_lt_of_ge hLE) (Nat.mul_lt_mul_of_pos_left hStrict (Nat.pow_pos (Nat.succ_pos k)))

theorem leading_coefficient_identity (k : Nat) :
    (k + 1) ^ 3 * sunCoefficient (k + 1) (k + 1) =
      2 * (2 * k + 1) * sunCoefficient (k + 1) k := by
  simpa [show k + 1 - k = 1 by omega] using sunCoefficient_step (k + 1) k


end A002893BinarySuccessor

namespace A002893BinarySuccessor

open Polynomial Finset

noncomputable def sunReciprocal (n : Nat) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (sunCoefficient n (n - k) : ℤ) * X ^ k

theorem sunReciprocal_coeff (n i : Nat) :
    (sunReciprocal n).coeff i = if i ≤ n then (sunCoefficient n (n - i) : ℤ) else 0 := by
  classical
  simp [sunReciprocal, finsetSum_coeff, coeff_X_pow, Finset.mem_range]

theorem sunReciprocal_natDegree (n : Nat) : (sunReciprocal n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · simp [sunReciprocal_coeff, hi.not_ge]
  · simp [sunReciprocal_coeff, sunCoefficient]

theorem sunReciprocal_monic (n : Nat) : (sunReciprocal n).Monic := by
  simp [Monic, leadingCoeff, sunReciprocal_natDegree, sunReciprocal_coeff, sunCoefficient]

theorem sunReciprocal_mod_two (n : Nat) :
    (sunReciprocal n).map (Int.castRingHom (ZMod 2)) = X ^ n := by
  ext i
  rw [coeff_map, sunReciprocal_coeff, coeff_X_pow]
  by_cases hi : i ≤ n
  · rw [if_pos hi]
    by_cases hie : i = n
    · subst i
      simp [sunCoefficient]
    · rw [if_neg hie]
      have hEven : 2 ∣ sunCoefficient n (n - i) := by
        unfold sunCoefficient
        exact dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega)) _
      have hEvenInt : (2 : ℤ) ∣ (sunCoefficient n (n - i) : ℤ) := by exact_mod_cast hEven
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hEvenInt
  · rw [if_neg hi, if_neg (by omega : i ≠ n), map_zero]

theorem sunReciprocal_linear_not_four_dvd {m : Nat} (hm : 1 ≤ m) :
    ¬ (4 : ℤ) ∣ (sunReciprocal (2 ^ m + 1)).coeff 1 := by
  rw [sunReciprocal_coeff, if_pos (Nat.le_add_left 1 (2 ^ m)), Nat.add_sub_cancel]
  intro h4
  have hNat : (2 : Nat) ^ 2 ∣ sunCoefficient (2 ^ m + 1) (2 ^ m) := by
    norm_num1
    exact_mod_cast h4
  rcases (padicValNat_dvd_iff_of_ne_one (by decide : (2 : Nat) ≠ 1) _ _).mp hNat with
    hzero | hValuation
  · exact (sunCoefficient_pos (Nat.le_succ (2 ^ m))).ne' hzero
  · rw [penultimate_coefficient_valuation hm] at hValuation
    omega

theorem sunReciprocal_irreducible_of_no_roots {m : Nat} (hm : 1 ≤ m)
    (hNoRoots : ∀ t : ℤ, (sunReciprocal (2 ^ m + 1)).eval t ≠ 0) :
    Irreducible (sunReciprocal (2 ^ m + 1)) := by
  refine irreducible_of_mod_two_and_no_integer_root (sunReciprocal_monic _) ?_
    (sunReciprocal_mod_two _) (sunReciprocal_linear_not_four_dvd hm) hNoRoots
  intro h
  have hDeg := congrArg natDegree h
  rw [sunReciprocal_natDegree, natDegree_one] at hDeg
  exact Nat.succ_ne_zero (2 ^ m) hDeg


end A002893BinarySuccessor

namespace A002893BinarySuccessor

private theorem odd_coprime_two {a : Int} (ha : Odd a) : IsCoprime a 2 := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨1, -k, ?_⟩
  rw [hk]
  ring

private theorem cancel_coprime_left {a b k modulus : Int} (hCoprime : IsCoprime k modulus)
    (h : k * a ≡ k * b [ZMOD modulus]) : a ≡ b [ZMOD modulus] := by
  apply Int.modEq_iff_dvd.mpr
  apply hCoprime.symm.dvd_of_dvd_mul_left
  simpa only [mul_sub] using Int.modEq_iff_dvd.mp h

/-- The valuation of the linear coefficient and the leading coefficient identity
force every possible root to have the indicated residue. -/
theorem root_residue_from_coefficients {m : Nat} (hm : 1 ≤ m) {d a b : Int}
    (hOdd : Odd b)
    (hLeading : (2 ^ m + 1) ^ 3 * a = 4 * (1 + 2 * 2 ^ m) * b)
    (hTail : a ≡ d * (2 * b) [ZMOD (2 : Int) ^ (3 * m - 1)]) :
    (2 : Int) ^ (3 * m - 2) ∣ d + 2 * 2 ^ m - 2 := by
  let t : Int := 2 ^ m
  let n : Int := t + 1
  let modulus : Int := 2 ^ (3 * m - 2)
  change n ^ 3 * a = 4 * (1 + 2 * t) * b at hLeading
  have hModulus : (2 : Int) ^ (3 * m - 1) = 2 * modulus := by
    change (2 : Int) ^ (3 * m - 1) = 2 * (2 : Int) ^ (3 * m - 2)
    rw [show 3 * m - 1 = 3 * m - 2 + 1 by omega, pow_succ, mul_comm]
  have hScaled :
      2 * (b * (2 * (1 + 2 * t))) ≡ 2 * (b * (n ^ 3 * d)) [ZMOD 2 * modulus] := by
    rw [← hModulus]
    calc
      2 * (b * (2 * (1 + 2 * t))) = 4 * (1 + 2 * t) * b := by ring
      _ = n ^ 3 * a := hLeading.symm
      _ ≡ n ^ 3 * (d * (2 * b)) [ZMOD (2 : Int) ^ (3 * m - 1)] :=
        hTail.mul_left (n ^ 3)
      _ = 2 * (b * (n ^ 3 * d)) := by ring
  have hHalf := hScaled.mul_left_cancel' (by decide : (2 : Int) ≠ 0)
  have hB : IsCoprime b modulus := (odd_coprime_two hOdd).pow_right
  have hNormalized : 2 * (1 + 2 * t) ≡ n ^ 3 * d [ZMOD modulus] :=
    cancel_coprime_left hB hHalf
  have hCube : modulus ∣ t ^ 3 := by
    change (2 : Int) ^ (3 * m - 2) ∣ ((2 : Int) ^ m) ^ 3
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hReference : n ^ 3 * (2 - 2 * t) ≡ 2 * (1 + 2 * t) [ZMOD modulus] := by
    rw [Int.modEq_iff_dvd]
    rw [show 2 * (1 + 2 * t) - n ^ 3 * (2 - 2 * t) = t ^ 3 * (4 + 2 * t) by
      dsimp [n]
      ring]
    exact dvd_mul_of_dvd_left hCube _
  have hEven : (2 : Int) ∣ t := by
    change (2 : Int) ^ 1 ∣ 2 ^ m
    exact pow_dvd_pow _ hm
  obtain ⟨u, hu⟩ := hEven
  have hNOdd : Odd n := ⟨u, by change t + 1 = 2 * u + 1; rw [hu]⟩
  have hN : IsCoprime (n ^ 3) modulus := (odd_coprime_two hNOdd).pow_left.pow_right
  have hFinal := Int.modEq_iff_dvd.mp (cancel_coprime_left hN (hReference.trans hNormalized))
  change modulus ∣ d + 2 * t - 2
  rw [show d + 2 * t - 2 = d - (2 - 2 * t) by ring]
  exact hFinal


end A002893BinarySuccessor

namespace A002893BinarySuccessor

def alternatingSum : List Int → Int
  | [] => 0
  | a :: rest => a - alternatingSum rest

/-- In each consecutive pair, the first term is at least the second.
An unpaired final term is nonnegative. -/
def orderedPairs : List Int → Prop
  | [] => True
  | [a] => 0 ≤ a
  | a :: b :: rest => b ≤ a ∧ orderedPairs rest

theorem alternatingSum_nonnegative : ∀ terms : List Int,
    orderedPairs terms → 0 ≤ alternatingSum terms
  | [], _ => by decide
  | [a], ha => by simpa [orderedPairs, alternatingSum] using ha
  | a :: b :: rest, h => by
      simp only [orderedPairs] at h
      have hrest := alternatingSum_nonnegative rest h.2
      simp only [alternatingSum]
      omega

theorem alternatingSum_positive_of_first_pair {a b : Int} {rest : List Int}
    (hab : b < a) (hrest : orderedPairs rest) :
    0 < alternatingSum (a :: b :: rest) := by
  have h := alternatingSum_nonnegative rest hrest
  simp only [alternatingSum]
  omega

theorem orderedPairs_map_range (f : Nat → Int) : ∀ (start count : Nat),
    (∀ k, k < start + count → 0 ≤ f k) →
    (∀ k, k + 1 < start + count → f (k + 1) ≤ f k) →
    orderedPairs (List.map f (List.range' start count))
  | _, 0, _, _ => by simp [orderedPairs]
  | start, 1, hNonnegative, _ => by
      change 0 ≤ f start
      exact hNonnegative start (by omega)
  | start, tail + 2, hNonnegative, hDecrease => by
      change orderedPairs
        (f start :: f (start + 1) :: List.map f (List.range' (start + 1 + 1) tail))
      refine ⟨hDecrease start (by omega), ?_⟩
      apply orderedPairs_map_range f (start + 1 + 1) tail
      · exact fun k hk => hNonnegative k (by omega)
      · exact fun k hk => hDecrease k (by omega)

theorem alternatingSum_map_range_pos {f : Nat → Int} (start tail : Nat)
    (hNonnegative : ∀ k, k < start + (tail + 2) → 0 ≤ f k)
    (hDecrease : ∀ k, k + 1 < start + (tail + 2) → f (k + 1) ≤ f k)
    (hFirst : f (start + 1) < f start) :
    0 < alternatingSum (List.map f (List.range' start (tail + 2))) := by
  change 0 < alternatingSum
    (f start :: f (start + 1) :: List.map f (List.range' (start + 1 + 1) tail))
  apply alternatingSum_positive_of_first_pair hFirst
  apply orderedPairs_map_range
  · exact fun k hk => hNonnegative k (by omega)
  · exact fun k hk => hDecrease k (by omega)


end A002893BinarySuccessor

namespace A002893BinarySuccessor

open Finset

theorem alternatingSum_map_range_sum (f : Nat → Int) (start count : Nat) :
    alternatingSum (List.map f (List.range' start count)) =
      ∑ k ∈ range count, (-1 : Int) ^ k * f (start + k) := by
  induction count generalizing start with
  | zero => simp [alternatingSum]
  | succ count ih =>
      rw [List.range'_succ, List.map_cons, alternatingSum, ih (start + 1), sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_zero]
      have hNeg :
          (∑ k ∈ range count, (-1 : Int) ^ (k + 1) * f (start + (k + 1))) =
            -(∑ k ∈ range count, (-1 : Int) ^ k * f (start + 1 + k)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro k _
        rw [show start + (k + 1) = start + 1 + k by omega, pow_succ]
        ring
      rw [hNeg]
      ring


end A002893BinarySuccessor

namespace A002893BinarySuccessor

open Finset Polynomial

theorem sunReciprocal_eval_reversed (n : Nat) (x : Int) :
    (sunReciprocal n).eval x =
      ∑ j ∈ range (n + 1), (sunCoefficient n (n - j) : Int) * x ^ j := by
  simp only [sunReciprocal, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem sunReciprocal_eval (n : Nat) (x : Int) :
    (sunReciprocal n).eval x =
      ∑ k ∈ range (n + 1), (sunCoefficient n k : Int) * x ^ (n - k) := by
  rw [sunReciprocal_eval_reversed]
  let term (j : Nat) := (sunCoefficient n (n - j) : Int) * x ^ j
  change (∑ j ∈ range (n + 1), term j) = _
  calc
    _ = ∑ k ∈ range (n + 1), term (n - k) := by
      simpa only [Nat.add_sub_cancel] using (sum_range_reflect term (n + 1)).symm
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      dsimp [term]
      rw [show n - (n - k) = k by omega]

theorem sunReciprocal_eval_ne_zero_of_nonnegative (n : Nat) {x : Int} (hx : 0 ≤ x) :
    (sunReciprocal n).eval x ≠ 0 := by
  apply ne_of_gt
  rw [sunReciprocal_eval]
  apply sum_pos'
  · intro k _
    exact mul_nonneg (by exact_mod_cast Nat.zero_le (sunCoefficient n k)) (pow_nonneg hx _)
  · refine ⟨n, mem_range.mpr (by omega), ?_⟩
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact_mod_cast sunCoefficient_pos (Nat.le_refl n)

theorem sunReciprocal_eval_neg_ne_zero_of_large {n d : Nat} (hn : 1 ≤ n)
    (hd : 2 * n ^ 2 < d) : (sunReciprocal n).eval (-(d : Int)) ≠ 0 := by
  let magnitude (k : Nat) : Int := (sunCoefficient n k : Int) * (d : Int) ^ (n - k)
  have hDpos : 0 < (d : Int) := by exact_mod_cast (show 0 < d by omega)
  have hStep : ∀ k, k < n → magnitude (k + 1) < magnitude k := by
    intro k hk
    have hCoefficientPositive : 0 < (sunCoefficient n k : Int) := by
      exact_mod_cast sunCoefficient_pos hk.le
    have hCoefficientBound :
        (sunCoefficient n (k + 1) : Int) ≤ 2 * (n : Int) ^ 2 * (sunCoefficient n k : Int) := by
      exact_mod_cast sunCoefficient_step_bound n k
    have hD : 2 * (n : Int) ^ 2 < (d : Int) := by exact_mod_cast hd
    have hLess := hCoefficientBound.trans_lt
      (mul_lt_mul_of_pos_right hD hCoefficientPositive)
    calc
      magnitude (k + 1) < ((d : Int) * (sunCoefficient n k : Int)) * (d : Int) ^ (n - (k + 1)) :=
        mul_lt_mul_of_pos_right hLess (pow_pos hDpos _)
      _ = magnitude k := by
        dsimp [magnitude]
        rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
        ring
  have hSigned : (-1 : Int) ^ n * (sunReciprocal n).eval (-(d : Int)) =
      ∑ k ∈ range (n + 1), (-1 : Int) ^ k * magnitude k := by
    rw [sunReciprocal_eval, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have hSign : (-1 : Int) ^ n * (-1 : Int) ^ (n - k) = (-1 : Int) ^ k := by
      rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]
      norm_num
    rw [show -(d : Int) = (-1 : Int) * (d : Int) by ring, mul_pow]
    calc
      _ = ((-1 : Int) ^ n * (-1 : Int) ^ (n - k)) * magnitude k := by
        dsimp [magnitude]
        ring
      _ = _ := by rw [hSign]
  have hPositive : 0 < (-1 : Int) ^ n * (sunReciprocal n).eval (-(d : Int)) := by
    rw [hSigned, show n + 1 = (n - 1) + 2 by omega]
    have hAlt : alternatingSum (List.map magnitude (List.range' 0 (n - 1 + 2))) =
        ∑ k ∈ range (n - 1 + 2), (-1 : Int) ^ k * magnitude k := by
      simpa only [Nat.zero_add] using alternatingSum_map_range_sum magnitude 0 (n - 1 + 2)
    rw [← hAlt]
    apply alternatingSum_map_range_pos
    · intro k _
      exact mul_nonneg (by exact_mod_cast Nat.zero_le (sunCoefficient n k))
        (pow_nonneg hDpos.le _)
    · exact fun k hk => (hStep k (by omega)).le
    · simpa only [Nat.zero_add] using hStep 0 hn
  intro hRoot
  rw [hRoot, mul_zero] at hPositive
  exact (lt_irrefl 0) hPositive

private theorem no_root_3 (d : Fin 19) :
    (∑ k ∈ range 4, (sunCoefficient 3 k : Int) * (-(d.val : Int)) ^ (3 - k)) ≠ 0 := by
  decide +revert

private theorem no_root_5 (d : Fin 51) :
    (∑ k ∈ range 6, (sunCoefficient 5 k : Int) * (-(d.val : Int)) ^ (5 - k)) ≠ 0 := by
  decide +revert

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem no_root_9 (d : Fin 163) :
    (∑ k ∈ range 10, (sunCoefficient 9 k : Int) * (-(d.val : Int)) ^ (9 - k)) ≠ 0 := by
  decide +revert

theorem sunReciprocal_no_small_binary_successor_root {m d : Nat} (hmlo : 1 ≤ m) (hmhi : m ≤ 3)
    (hd : d ≤ 2 * (2 ^ m + 1) ^ 2) : (sunReciprocal (2 ^ m + 1)).eval (-(d : Int)) ≠ 0 := by
  rw [sunReciprocal_eval]
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl
  · exact no_root_3 ⟨d, by norm_num1 at hd; omega⟩
  · exact no_root_5 ⟨d, by norm_num1 at hd; omega⟩
  · exact no_root_9 ⟨d, by norm_num1 at hd; omega⟩


end A002893BinarySuccessor

namespace A002893BinarySuccessor

open Finset Polynomial

local instance rootPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem root_valuation {n d : Nat} (hn : 0 < n) (hd : 0 < d)
    (hRoot : (sunReciprocal n).eval (-(d : Int)) = 0) : 1 ≤ padicValNat 2 d := by
  let cast := Int.castRingHom (ZMod 2)
  have hEval : ((sunReciprocal n).map cast).eval (cast (-(d : Int))) = 0 := by
    rw [eval_map_apply, hRoot, map_zero]
  rw [sunReciprocal_mod_two, eval_pow, eval_X] at hEval
  have hZero : cast (-(d : Int)) = 0 := (pow_eq_zero_iff hn.ne').mp hEval
  have hCast : ((d : Int) : ZMod 2) = 0 := by
    simpa [cast] using hZero
  have hEvenInt := (ZMod.intCast_zmod_eq_zero_iff_dvd (d : Int) 2).mp hCast
  have hEven : (2 : Nat) ^ 1 ∣ d := by
    norm_num1
    exact_mod_cast hEvenInt
  rcases (padicValNat_dvd_iff_of_ne_one (by decide : (2 : Nat) ≠ 1) 1 d).mp hEven with
    hZeroD | hValuation
  · exact (hd.ne' hZeroD).elim
  · exact hValuation

private theorem root_two_term_congruence {m d : Nat} (hm : 1 ≤ m) (hd : 0 < d)
    (hRoot : (sunReciprocal (2 ^ m + 1)).eval (-(d : Int)) = 0) :
    (sunCoefficient (2 ^ m + 1) (2 ^ m + 1) : Int) ≡
      (d : Int) * (sunCoefficient (2 ^ m + 1) (2 ^ m) : Int) [ZMOD (2 : Int) ^ (3 * m - 1)] := by
  let t : Nat := 2 ^ m
  let n : Nat := t + 1
  let modulus : Int := 2 ^ (3 * m - 1)
  let term (j : Nat) := (sunCoefficient n (n - j) : Int) * (-(d : Int)) ^ j
  have hVal := root_valuation (n := n) (Nat.succ_pos t) hd hRoot
  have hEval : (∑ j ∈ range ((t + 1) + 1), term j) = 0 := by
    simpa only [sunReciprocal_eval_reversed] using hRoot
  rw [sum_range_succ', sum_range_succ'] at hEval
  have h0 : term 0 = (sunCoefficient n n : Int) := by simp [term]
  have h1 : term 1 = -((d : Int) * (sunCoefficient n t : Int)) := by
    simp only [term, n, Nat.add_sub_cancel, pow_one]
    ring
  rw [Nat.zero_add, h0, h1] at hEval
  have hDvd : modulus ∣ ∑ k ∈ range t, term (k + 1 + 1) := by
    apply Finset.dvd_sum
    intro k hk
    rw [mem_range] at hk
    let j := k + 1 + 1
    have hNat : 2 ^ (3 * m - 1) ∣ d ^ j * sunCoefficient n (n - j) :=
      tail_coefficient_dvd hm (by dsimp [j]; omega) (by dsimp [j, n]; omega) hd hVal
    have hInt : modulus ∣ (d : Int) ^ j * (sunCoefficient n (n - j) : Int) := by
      dsimp [modulus]
      exact_mod_cast hNat
    change modulus ∣ term j
    rw [show term j = ((d : Int) ^ j * (sunCoefficient n (n - j) : Int)) * (-1 : Int) ^ j by
      dsimp [term]
      rw [show -(d : Int) = (-1 : Int) * (d : Int) by ring, mul_pow]
      ring]
    exact dvd_mul_of_dvd_left hInt _
  apply Int.modEq_iff_dvd.mpr
  change modulus ∣ (d : Int) * (sunCoefficient n t : Int) - (sunCoefficient n n : Int)
  rw [show (d : Int) * (sunCoefficient n t : Int) - (sunCoefficient n n : Int) =
    ∑ k ∈ range t, term (k + 1 + 1) by omega]
  exact hDvd

private theorem sunReciprocal_root_residue {m d : Nat} (hm : 1 ≤ m) (hd : 0 < d)
    (hRoot : (sunReciprocal (2 ^ m + 1)).eval (-(d : Int)) = 0) :
    2 ^ (3 * m - 2) ∣ d + 2 * 2 ^ m - 2 := by
  let t : Nat := 2 ^ m
  let n : Nat := t + 1
  let c := sunCoefficient n t
  have hValuation : padicValNat 2 c = 1 := penultimate_coefficient_valuation hm
  have hEven : (2 : Nat) ∣ c := by
    have h := (padicValNat_dvd_iff_of_ne_one (by decide : (2 : Nat) ≠ 1) 1 c).mpr
      (Or.inr (by rw [hValuation]))
    simpa using h
  obtain ⟨b, hb⟩ := hEven
  have hBCast : (c : Int) = 2 * (b : Int) := by exact_mod_cast hb
  have hOdd : Odd (b : Int) := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    rintro ⟨k, hk⟩
    have h4 : (4 : Int) ∣ (c : Int) := ⟨k, by rw [hBCast, hk]; ring⟩
    apply sunReciprocal_linear_not_four_dvd hm
    rw [sunReciprocal_coeff, if_pos (Nat.le_add_left 1 (2 ^ m)), Nat.add_sub_cancel]
    exact h4
  have hLead := leading_coefficient_identity t
  have hLeadInt : (n : Int) ^ 3 * (sunCoefficient n n : Int) =
      2 * (2 * (t : Int) + 1) * (c : Int) := by
    exact_mod_cast hLead
  have hLeadSimple : (2 ^ m + 1 : Int) ^ 3 * (sunCoefficient n n : Int) =
      4 * (1 + 2 * 2 ^ m) * (b : Int) := by
    have hCastN : (n : Int) = 2 ^ m + 1 := by simp [n, t]
    have hCastT : (t : Int) = 2 ^ m := by simp [t]
    rw [hCastN, hCastT, hBCast] at hLeadInt
    calc
      _ = 2 * (2 * 2 ^ m + 1) * (2 * (b : Int)) := hLeadInt
      _ = _ := by ring
  have hTail :
      (sunCoefficient n n : Int) ≡ (d : Int) * (2 * (b : Int)) [ZMOD (2 : Int) ^ (3 * m - 1)] := by
    rw [← hBCast]
    exact root_two_term_congruence hm hd hRoot
  have hResidue := root_residue_from_coefficients hm hOdd hLeadSimple hTail
  have hSub : 2 ≤ d + 2 * 2 ^ m := by
    have hT : 0 < (2 : Nat) ^ m := Nat.pow_pos (by decide)
    omega
  have hInt : ((2 : Nat) ^ (3 * m - 2) : Int) ∣ ((d + 2 * 2 ^ m - 2 : Nat) : Int) := by
    rw [Nat.cast_sub hSub]
    push_cast
    exact hResidue
  exact_mod_cast hInt

theorem sunReciprocal_binary_successor_no_integer_root {m : Nat} (hm : 1 ≤ m) (x : Int) :
    (sunReciprocal (2 ^ m + 1)).eval x ≠ 0 := by
  by_cases hx : 0 ≤ x
  · exact sunReciprocal_eval_ne_zero_of_nonnegative _ hx
  let d := x.natAbs
  have hX : x = -(d : Int) := Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hx)
  have hD : 0 < d := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (by omega))
  rw [hX]
  by_cases hLarge : 2 * (2 ^ m + 1) ^ 2 < d
  · exact sunReciprocal_eval_neg_ne_zero_of_large (Nat.le_add_left 1 (2 ^ m)) hLarge
  have hBound : d ≤ 2 * (2 ^ m + 1) ^ 2 := by omega
  by_cases hSmall : m ≤ 3
  · exact sunReciprocal_no_small_binary_successor_root hm hSmall hBound
  intro hRoot
  have hResidue := sunReciprocal_root_residue hm hD hRoot
  have hPower : 16 ≤ (2 : Nat) ^ m := by
    change (2 : Nat) ^ 4 ≤ 2 ^ m
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmod : 4 * 2 ^ (3 * m - 2) = (2 : Nat) ^ m * 2 ^ m * 2 ^ m := by
    calc
      _ = (2 : Nat) ^ (2 + (3 * m - 2)) := (pow_add 2 2 (3 * m - 2)).symm
      _ = (2 : Nat) ^ (m + m + m) := by rw [show 2 + (3 * m - 2) = m + m + m by omega]
      _ = _ := by simp only [pow_add]
  exact residue_excludes_small_root hPower hmod hD (by simpa only [pow_two, Nat.mul_assoc] using hBound)
    hResidue


end A002893BinarySuccessor

namespace A002893BinarySuccessor

open Finset Polynomial

theorem irreducible_registered_binary_successor (m : Nat) (hm : 1 ≤ m) :
    Irreducible (OMA.S_oeis_a002893.g (2 ^ m + 1)) := by
  let n : Nat := 2 ^ m + 1
  have hZ : Irreducible (sunReciprocal n) :=
    sunReciprocal_irreducible_of_no_roots hm
      (sunReciprocal_binary_successor_no_integer_root hm)
  have hQ : Irreducible ((sunReciprocal n).map (Int.castRingHom Rat)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (sunReciprocal_monic n).isPrimitive).mp hZ
  change Irreducible (∑ k ∈ range (n + 1), C (sunCoefficient n k : Rat) * X ^ k)
  apply OMA.R_oeis_a002893_R2.PrimePower.irreducible_of_reciprocal n (sunCoefficient n)
  · simp [sunCoefficient]
  · exact (sunCoefficient_pos (Nat.le_refl n)).ne'
  · have hReindex :
        (∑ k ∈ range (n + 1), C (sunCoefficient n k : Rat) * X ^ (n - k)) =
          ∑ k ∈ range (n + 1), C (sunCoefficient n (n - k) : Rat) * X ^ k := by
      rw [← sum_range_reflect (fun k => C (sunCoefficient n k : Rat) * X ^ (n - k)) (n + 1)]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      congr 2
      omega
    rw [hReindex]
    simpa [sunReciprocal, Polynomial.map_sum] using hQ


end A002893BinarySuccessor

theorem OMA.solution : OMA.R_oeis_a002893_R2_H3_R1.H1 := by
  exact A002893BinarySuccessor.irreducible_registered_binary_successor
