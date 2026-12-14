import OMAStatements.S_oeis_a006351

namespace Kurkov
open PowerSeries OMA.S_oeis_a006351
abbrev PS := PowerSeries ℚ


noncomputable def transport (g : PS) : ℕ → PS
  | 0 => 1
  | n + 1 => (g * transport g n).derivativeFun

/-- The chain rule transports the iterated derivatives to one row operator. -/
theorem jets_eq (A g : PS) (hA : A.constantCoeff = 0)
    (hODE : A.derivativeFun = g.subst A) (n : ℕ) :
    derivativeFun^[n + 1] A = (g * transport g n).subst A := by
  have hsub := HasSubst.of_constantCoeff_zero' hA
  induction n with
  | zero => simpa [transport] using hODE
  | succ n ih =>
    calc
      _ = ((derivativeFun^[n + 1]) A).derivativeFun :=
        Function.iterate_succ_apply' derivativeFun (n + 1) A
      _ = _ := by
        rw [ih, transport]
        change derivative ℚ ((g * transport g n).subst A) =
          (g * derivative ℚ (g * transport g n)).subst A
        rw [derivative_subst hsub, subst_mul hsub]
        change (derivative ℚ (g * transport g n)).subst A * A.derivativeFun =
          g.subst A * (derivative ℚ (g * transport g n)).subst A
        rw [hODE, mul_comm]





noncomputable def rowsC (n : ℕ) : PS :=
  PowerSeries.mk fun k => (A379460 n k : ℚ)

noncomputable def differences (n : ℕ) : PS :=
  (1 - X) * rowsC n

theorem differences_step (n : ℕ) :
    differences (n + 1) = ((1 + X) * rowsC n).derivativeFun := by
  ext k
  change _ = coeff k (derivative ℚ ((1 + X) * rowsC n))
  rw [coeff_derivative]
  cases k with
  | zero =>
    simp [differences, rowsC, add_mul, sub_mul, coeff_succ_X_mul, A379460, add_comm]
  | succ k =>
    simp only [differences, rowsC, add_mul, sub_mul, map_sub, map_add, one_mul,
      coeff_succ_X_mul, coeff_mk]
    push_cast [A379460] <;> ring

noncomputable def kernel : PS := (1 + X) * rowsC 0

theorem differences_zero : differences 0 = 1 := by
  ext k
  cases k with
  | zero => simp [differences, rowsC, sub_mul, A379460]
  | succ k =>
    simp [differences, rowsC, sub_mul, coeff_succ_X_mul, coeff_one, A379460]

theorem kernel_mul_one_sub_X : kernel * (1 - X) = 1 + X := by
  calc
    kernel * (1 - X) = (1 + X) * differences 0 := by
      unfold kernel differences
      ring
    _ = 1 + X := by rw [differences_zero, mul_one]

theorem kernel_mul_differences (n : ℕ) :
    kernel * differences n = (1 + X) * rowsC n := by
  unfold differences
  rw [← mul_assoc, kernel_mul_one_sub_X]

noncomputable def rowsB (n : ℕ) : PS :=
  PowerSeries.mk fun k => A379459 n k / (k.factorial : ℚ)

theorem kernel_expanded : kernel = 1 + C 2 * X * rowsC 0 := by
  ext k
  cases k with
  | zero =>
    simp [kernel, add_mul, mul_assoc, rowsC, A379460]
  | succ k =>
    simp [kernel, add_mul, mul_assoc, rowsC, A379460, coeff_succ_X_mul,
      coeff_C_mul, coeff_one, one_add_one_eq_two]

theorem kernel_rowsB_coeff (n k : ℕ) :
    coeff (k + 1) (kernel * rowsB n) =
      coeff (k + 1) (rowsB n) + 2 * ∑ j ∈ Finset.range (k + 1), coeff j (rowsB n) := by
  have h :
      kernel * rowsB n = rowsB n + C 2 * (X * (rowsB n * rowsC 0)) := by
    rw [kernel_expanded]
    ring
  rw [h, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (rowsB n) * coeff j (rowsC 0))]
  simp [rowsC, A379460]

theorem rowsB_step (n : ℕ) :
    rowsB (n + 1) = (kernel * rowsB n).derivativeFun := by
  ext k
  change _ = coeff k (derivative ℚ (kernel * rowsB n))
  rw [coeff_derivative, kernel_rowsB_coeff]
  simp only [rowsB, coeff_mk, A379459]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  <;> ring









noncomputable def egf : PS :=
  PowerSeries.mk fun k => (a k : ℚ) / (k.factorial : ℚ)

theorem egf_zero : egf.constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [egf, a]

theorem coeff_egf_derivative (n : ℕ) :
    coeff n (derivative ℚ egf) =
      (a (n + 1) : ℚ) / (n.factorial : ℚ) := by
  rw [coeff_derivative]
  simp only [egf, coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem choose_scaled (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℚ) / (m.factorial : ℚ) =
      1 / ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) := by
  have h : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
      (m.factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk)
  field_simp
  simpa [mul_assoc] using h

theorem egf_differential_equation :
    derivative ℚ egf = 1 + egf + egf * derivative ℚ egf := by
  ext n
  cases n with
  | zero =>
    rw [coeff_egf_derivative]
    simp [egf, a, coeff_mul]
  | succ m =>
    rw [map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
      coeff_egf_derivative, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i egf * coeff j (derivative ℚ egf))]
    rw [Finset.sum_range_succ']
    simp only [egf, coeff_mk, a.eq_1, Nat.cast_zero, zero_div, zero_mul, add_zero]
    change (a (m + 2) : ℚ) / ((m + 1).factorial : ℚ) =
      (a (m + 1) : ℚ) / ((m + 1).factorial : ℚ) + _
    rw [a.eq_3, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (((m + 1).choose (i + 1) * a (i + 1) * a (m + 1 - i) : ℕ) : ℚ) /
        ((m + 1).factorial : ℚ))]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i + 1 ≤ m + 1 := by simpa using Finset.mem_range.mp hi
    have hidx : m + 1 - (i + 1) + 1 = m + 1 - i := by omega
    have hd := coeff_egf_derivative (m + 1 - (i + 1))
    unfold egf at hd
    rw [hd]
    simp only [Nat.cast_mul, hidx]
    calc
      _ = (a (i + 1) : ℚ) * (a (m + 1 - i) : ℚ) *
          ((m + 1).choose (i + 1) / ((m + 1).factorial : ℚ)) := by ring
      _ = _ := by
        rw [choose_scaled _ _ hle]
        ring


theorem egf_ode : egf.derivativeFun = kernel.subst egf := by
  have hsub := HasSubst.of_constantCoeff_zero' egf_zero
  have h : 1 - egf ≠ 0 := by
    intro hz
    have hc := congrArg (fun f : PS => f.constantCoeff) hz
    simp [egf_zero] at hc
  apply mul_right_cancel₀ h
  have hs := congrArg (PowerSeries.subst egf) kernel_mul_one_sub_X
  have hs' : (kernel.subst egf) * (1 - egf) = 1 + egf := by
    simpa only [subst_mul hsub, subst_add hsub, subst_sub hsub, subst_X hsub,
      ← coe_substAlgHom hsub, map_one] using hs
  rw [hs']
  change derivative ℚ egf * (1 - egf) = 1 + egf
  linear_combination egf_differential_equation

theorem subst_constant (f : PS) :
    constantCoeff (f.subst egf) = f.constantCoeff := by
  have hsub := HasSubst.of_constantCoeff_zero' egf_zero
  have h := constantCoeff_subst_eq_zero egf_zero (f - C f.constantCoeff) (by simp)
  change constantCoeff ((f - C f.constantCoeff).subst egf) = 0 at h
  rw [subst_sub hsub, map_sub, subst_C] at h
  change constantCoeff (f.subst egf) -
    constantCoeff (C f.constantCoeff) = 0 at h
  simpa using sub_eq_zero.mp h

theorem differences_transport (n : ℕ) : differences n = transport kernel n := by
  induction n with
  | zero => exact differences_zero
  | succ n ih => rw [differences_step, transport, ← ih, kernel_mul_differences]

theorem rowsB_zero : rowsB 0 = transport kernel 1 := by
  ext k
  change _ = coeff k (derivative ℚ (kernel * 1))
  rw [mul_one]
  rw [coeff_derivative, kernel_expanded]
  simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul,
    coeff_mul_X_pow, mul_assoc, coeff_C_mul, rowsC, coeff_mk, A379460, mul_one,
    rowsB, A379459, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem rowsB_transport (n : ℕ) : rowsB n = transport kernel (n + 1) := by
  induction n with
  | zero => exact rowsB_zero
  | succ n ih =>
    rw [rowsB_step, transport, ih]

theorem row_value (n : ℕ) :
    (transport kernel n).constantCoeff = (a (n + 1) : ℚ) := by
  have h := congrArg (fun f : PS => f.constantCoeff)
    (jets_eq egf kernel egf_zero egf_ode n)
  have hc : kernel.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [kernel, add_mul, rowsC, A379460]
  rw [subst_constant, map_mul, hc, one_mul] at h
  have hd := constantCoeff_iterate_derivative egf (n + 1)
  change ((derivativeFun (R := ℚ))^[n + 1] egf).constantCoeff =
    ((n + 1).factorial : ℚ) * coeff (n + 1) egf at hd
  rw [hd] at h
  rw [← h]
  simp only [egf, coeff_mk]
  field_simp

theorem solution_body (n : ℕ) (hn : 1 < n) :
    A379459 (n - 2) 0 = (a n : ℚ) ∧ A379460 (n - 1) 0 = a n := by
  have hB := congrArg (fun f : PS => f.constantCoeff)
    (rowsB_transport (n - 2))
  have hC := congrArg (fun f : PS => f.constantCoeff)
    (differences_transport (n - 1))
  rw [row_value, show n - 2 + 1 + 1 = n by omega] at hB
  rw [row_value, show n - 1 + 1 = n by omega] at hC
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply] at hB
    simpa [rowsB] using hB
  · have hh : (A379460 (n - 1) 0 : ℚ) = (a n : ℚ) := by
      rw [← coeff_zero_eq_constantCoeff_apply] at hC
      simpa [differences, rowsC, sub_mul] using hC
    exact_mod_cast hh


end Kurkov

theorem OMA.solution : type_of% @OMA.S_oeis_a006351.main := Kurkov.solution_body




