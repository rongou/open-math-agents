import OMAReductions.R_Superperfect_twoFivePerfect_R1_H2_R2

/-!
# A large power-of-two case of Ljunggren's square theorem

A scaled truncation of the central binomial series is integral. Its
square and the next square bound the geometric sum strictly.
-/

namespace SuperperfectSquare

open Finset Polynomial

private def b (i : ℕ) : ℚ := (i.centralBinom : ℚ) / 4 ^ i

private theorem b_zero : b 0 = 1 := by norm_num [b]

private theorem b_nonneg (i : ℕ) : 0 ≤ b i := by unfold b; positivity

private theorem b_step (i : ℕ) :
    ((i : ℚ) + 1) * b (i + 1) = ((i : ℚ) + 1 / 2) * b i := by
  have hi : ((i : ℚ) + 1) * ((i + 1).centralBinom : ℚ) =
      2 * (2 * (i : ℚ) + 1) * (i.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  unfold b
  calc
    _ = (((i : ℚ) + 1) * ((i + 1).centralBinom : ℚ)) / 4 ^ (i + 1) := by ring
    _ = _ := by
      rw [hi, pow_succ]
      field_simp
      ring

/-- The normalized central binomial coefficients convolve to the
constant sequence one. Weighting the convolution by its first index
reduces each successor sum to the preceding antidiagonal. -/
private theorem b_convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, b p.1 * b p.2 = 1 := by
  induction n with
  | zero => simp [b_zero]
  | succ n ih =>
    let f (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) * (b p.1 * b p.2)
    have hswap :
        (∑ p ∈ antidiagonal (n + 1), (p.2 : ℚ) * (b p.1 * b p.2)) =
          ∑ p ∈ antidiagonal (n + 1), f p := by
      rw [← Finset.Nat.sum_antidiagonal_swap (f := f)]
      apply sum_congr rfl
      intro p _
      dsimp [f]
      ring
    have hshift :
        (∑ p ∈ antidiagonal (n + 1), f p) =
          ∑ p ∈ antidiagonal n, ((p.1 : ℚ) + 1/2) * (b p.1 * b p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [f, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
      apply sum_congr rfl
      intro p _
      rw [← mul_assoc, b_step, mul_assoc]
    apply mul_left_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity)
    calc
      ((n : ℚ) + 1) * (∑ p ∈ antidiagonal (n + 1), b p.1 * b p.2) =
          ∑ p ∈ antidiagonal (n + 1), ((p.1 : ℚ) + (p.2 : ℚ)) * (b p.1 * b p.2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        have hh : (p.1 : ℚ) + (p.2 : ℚ) = (n : ℚ) + 1 := by
          exact_mod_cast (mem_antidiagonal.mp hp)
        rw [hh]
      _ = 2 * (∑ p ∈ antidiagonal (n + 1), f p) := by
        simp only [add_mul, sum_add_distrib, hswap, f, two_mul]
      _ = ((n : ℚ) + 1) * (∑ p ∈ antidiagonal n, b p.1 * b p.2) := by
        rw [hshift]
        let w (p : ℕ × ℕ) : ℚ := ((p.1 : ℚ) + 1/2) * (b p.1 * b p.2)
        have hsym :
            (∑ p ∈ antidiagonal n, w p) =
              ∑ p ∈ antidiagonal n, ((p.2 : ℚ) + 1/2) * (b p.1 * b p.2) := by
          calc
            _ = ∑ p ∈ antidiagonal n, w p.swap :=
              (Finset.Nat.sum_antidiagonal_swap (f := w)).symm
            _ = _ := by
              apply sum_congr rfl
              intro p _
              change ((p.2 : ℚ) + 1/2) * (b p.2 * b p.1) = _
              ring
        change 2 * (∑ p ∈ antidiagonal n, w p) = _
        calc
          _ = (∑ p ∈ antidiagonal n, w p) +
              (∑ p ∈ antidiagonal n, ((p.2 : ℚ) + 1/2) * (b p.1 * b p.2)) := by
            rw [← hsym, two_mul]
          _ = _ := by
            rw [← sum_add_distrib, mul_sum]
            apply sum_congr rfl
            intro p hp
            have hsum : (p.1 : ℚ) + (p.2 : ℚ) = n := by
              exact_mod_cast (mem_antidiagonal.mp hp)
            rw [← hsum]
            dsimp [w]
            ring
      _ = ((n : ℚ) + 1) * 1 := by rw [ih]


private noncomputable def truncation (m : ℕ) : ℚ[X] :=
  ∑ i ∈ range m, monomial i (b i)

private theorem truncation_coeff (m i : ℕ) :
    (truncation m).coeff i = if i < m then b i else 0 := by
  simp [truncation, finsetSum_coeff, coeff_monomial]

private theorem truncation_degree {m : ℕ} (hm : 0 < m) :
    (truncation m).natDegree < m := by
  unfold truncation
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (show m - 1 < m by omega)
  intro i hi
  have hi' := mem_range.mp hi
  exact (natDegree_monomial_le _).trans (by omega)

private theorem truncation_coeff_nonneg (m i : ℕ) : 0 ≤ (truncation m).coeff i := by
  rw [truncation_coeff]
  split_ifs <;> first | apply b_nonneg | exact le_rfl

private theorem truncation_coeff_le (m i : ℕ) : (truncation m).coeff i ≤ b i := by
  rw [truncation_coeff]
  split_ifs <;> first | exact le_rfl | apply b_nonneg

private theorem truncation_square_coeff_bds (m k : ℕ) :
    0 ≤ (truncation m * truncation m).coeff k ∧ (truncation m * truncation m).coeff k ≤ 1 := by
  rw [coeff_mul]
  constructor
  · exact sum_nonneg fun p _ => mul_nonneg (truncation_coeff_nonneg m p.1)
      (truncation_coeff_nonneg m p.2)
  · rw [← b_convolution k]
    exact sum_le_sum fun p _ => mul_le_mul (truncation_coeff_le m p.1)
      (truncation_coeff_le m p.2) (truncation_coeff_nonneg m p.2) (b_nonneg p.1)

private theorem truncation_square_low {m k : ℕ} (hk : k < m) :
    (truncation m * truncation m).coeff k = 1 := by
  rw [coeff_mul, ← b_convolution k]
  apply sum_congr rfl
  intro p hp
  have hsum := mem_antidiagonal.mp hp
  simp [truncation_coeff, show p.1 < m by omega, show p.2 < m by omega]

private theorem scale_eval {P : ℚ[X]} {e n : ℕ} {x : ℚ}
    (hx : x ≠ 0) (hdeg : P.natDegree < n) (hn : n ≤ e + 1) :
    x ^ e * P.eval x⁻¹ = ∑ i ∈ range n, P.coeff i * x ^ (e - i) := by
  rw [eval_eq_sum_range' hdeg, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hsplit : x ^ e = x ^ (e - i) * x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit, inv_pow]
  field_simp

private theorem integral_term {g m i : ℕ} (hg : 2 * m ≤ g) (hi : i < m) :
    b i * (2 : ℚ) ^ (g * (m - i)) = ((i.centralBinom * 2 ^ (g * (m - i) - 2 * i) : ℕ) : ℚ) := by
  have hle : 2 * i ≤ g * (m - i) := calc
    2 * i ≤ g := by omega
    _ ≤ g * (m - i) := by
      simpa using (Nat.mul_le_mul_left g (show 1 ≤ m - i by omega))
  push_cast
  unfold b
  have h4 : (4 : ℚ) ^ i = (2 : ℚ) ^ (2 * i) := by rw [pow_mul]; norm_num
  have he : (2 : ℚ) ^ (g * (m - i)) =
      (2 : ℚ) ^ (g * (m - i) - 2 * i) * (2 : ℚ) ^ (2 * i) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [h4]
  nth_rw 1 [he]
  field_simp

private theorem geometric_lt_two_mul {x : ℚ} (hx : 2 ≤ x) (m : ℕ) :
    ∑ i ∈ range (m + 1), x ^ i < 2 * x ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ x ^ m by positivity)
    linarith

private theorem geom_not_square {g m : ℕ} (hm : 0 < m) (hg : 2 * m + 1 ≤ g) (y : ℕ) :
    (∑ i ∈ range (2 * m + 1), ((2 : ℕ) ^ g) ^ i) ≠ y ^ 2 := by
  let x : ℚ := 2 ^ g
  have hx : 2 ≤ x := by
    dsimp [x]
    have hg' : 1 ≤ g := by omega
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hg'
  have hxpos : 0 < x := by linarith
  let P := truncation m
  let A : ℚ := x ^ m * P.eval x⁻¹
  let a : ℕ := ∑ i ∈ range m, i.centralBinom * 2 ^ (g * (m - i) - 2 * i)
  let S : ℚ := ∑ i ∈ range (2 * m + 1), x ^ i
  have hP : P.natDegree < m := truncation_degree hm
  have hPP : (P * P).natDegree < 2 * m :=
    lt_of_le_of_lt natDegree_mul_le (by omega)
  have hA : A = ∑ i ∈ range m, b i * x ^ (m - i) := by
    dsimp only [A]
    rw [scale_eval hxpos.ne' hP (by omega)]
    apply sum_congr rfl
    intro i hi
    simp [P, truncation_coeff, mem_range.mp hi]
  have ha : A = a := by
    rw [hA]
    dsimp only [a]
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    dsimp [x]
    rw [← pow_mul]
    exact integral_term (by omega) (mem_range.mp hi)
  have hAx : x ^ m ≤ A := by
    rw [hA]
    simpa [b_zero] using (single_le_sum
      (f := fun i => b i * x ^ (m - i))
      (fun i _ => mul_nonneg (b_nonneg i) (by positivity)) (mem_range.mpr hm))
  have hA2 : A ^ 2 = ∑ i ∈ range (2 * m + 1), (P * P).coeff i * x ^ (2 * m - i) := by
    have hdeg : (P * P).natDegree < 2 * m + 1 := by omega
    dsimp only [A]
    rw [← scale_eval hxpos.ne' hdeg le_rfl, eval_mul, mul_pow, ← pow_mul, Nat.mul_comm m 2,
      pow_two (P.eval x⁻¹)]
  let D : ℚ := ∑ i ∈ range (2 * m + 1), (1 - (P * P).coeff i) * x ^ (2 * m - i)
  have hD : D = S - A ^ 2 := by
    dsimp only [D, S]
    rw [hA2, ← sum_range_reflect (fun i => x ^ i) (2 * m + 1), ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show 2 * m + 1 - 1 - i = 2 * m - i by omega]
    ring
  have hcoeff (i : ℕ) : (P * P).coeff i ≤ 1 ∧ 0 ≤ (P * P).coeff i :=
    (truncation_square_coeff_bds m i).symm
  have hDpos : 0 < D := by
    dsimp only [D]
    rw [sum_range_succ, coeff_eq_zero_of_natDegree_lt hPP, Nat.sub_self]
    simp only [sub_zero, pow_zero, mul_one]
    have h0 : 0 ≤ ∑ i ∈ range (2 * m), (1 - (P * P).coeff i) * x ^ (2 * m - i) :=
      sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hcoeff i).1) (pow_nonneg hxpos.le _)
    linarith
  have hDupper : D ≤ ∑ i ∈ range (m + 1), x ^ i := by
    dsimp only [D]
    rw [show 2 * m + 1 = m + (m + 1) by omega, sum_range_add]
    have hzero : (∑ i ∈ range m, (1 - (P * P).coeff i) * x ^ (2 * m - i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [show (P * P).coeff i = 1 from truncation_square_low (mem_range.mp hi)]
      simp
    rw [hzero, zero_add, ← sum_range_reflect (fun i => x ^ i) (m + 1)]
    apply sum_le_sum
    intro i hi
    have he : 2 * m - (m + i) = m + 1 - 1 - i := by omega
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (by linarith [(hcoeff (m + i)).2])
  have hlow : A ^ 2 < S := by linarith
  have hu : S < (A + 1) ^ 2 := by
    have hhead := geometric_lt_two_mul hx m
    nlinarith only [hD, hDupper, hhead, hAx]
  intro h
  have hcast : S = (y : ℚ) ^ 2 := by
    dsimp [S, x]
    exact_mod_cast h
  rw [ha, hcast] at hlow hu
  have hlo : a ^ 2 < y ^ 2 := by exact_mod_cast hlow
  have hhi : y ^ 2 < (a + 1) ^ 2 := by exact_mod_cast hu
  have h₁ : a < y := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlo
  have h₂ : y < a + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hhi
  omega

end SuperperfectSquare

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R1_H2_R2.H1 := by
  intro g r y hg hp hr hrg
  obtain ⟨m, hm⟩ := hr
  have hpos : 0 < m := by have := hp.two_le; omega
  have hgle : r ≤ g := Nat.le_of_dvd (by obtain ⟨_, h⟩ := hg; omega) hrg
  rw [hm]
  exact SuperperfectSquare.geom_not_square hpos (by omega) y
