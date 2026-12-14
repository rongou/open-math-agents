import OMAStatements.S_mo_403704
import Mathlib

namespace OMA.S_mo_403704.Sol

open OMA.S_mo_403704
open Polynomial

noncomputable def toPoly : List Rat → Polynomial ℚ
  | [] => 0
  | a :: p => C a + X * toPoly p

lemma eval_eq_toPoly (p : List Rat) (x : Rat) : eval p x = (toPoly p).eval x := by
  induction p with
  | nil => simp [eval, toPoly]
  | cons a p ih => simp [eval, toPoly, ih]

lemma polyEq_iff (p q : List Rat) : polyEq p q ↔ toPoly p = toPoly q := by
  constructor
  · intro h
    apply Polynomial.funext
    intro x
    simpa [eval_eq_toPoly] using h x
  · intro h x
    simp [eval_eq_toPoly, h]

lemma toPoly_polyAdd (p q : List Rat) : toPoly (polyAdd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => simp [polyAdd, toPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, toPoly]
    | cons b q =>
      simp only [polyAdd, toPoly, ih, map_add]
      ring

lemma toPoly_polySmul (c : Rat) (p : List Rat) : toPoly (polySmul c p) = C c * toPoly p := by
  induction p with
  | nil => simp [polySmul, toPoly]
  | cons a p ih =>
    simp only [polySmul, toPoly, ih, map_mul]
    ring

lemma toPoly_polyMul (p q : List Rat) : toPoly (polyMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [polyMul, toPoly]
  | cons a p ih =>
    simp only [polyMul, toPoly, toPoly_polyAdd, toPoly_polySmul, ih, map_zero, zero_add]
    ring

lemma toPoly_polyShift (s : Rat) (p : List Rat) :
    toPoly (polyShift s p) = (toPoly p).comp (X + C s) := by
  induction p with
  | nil => simp [polyShift, toPoly]
  | cons a p ih =>
    simp only [polyShift, toPoly, toPoly_polyAdd, toPoly_polyMul, ih,
      add_comp, C_comp, X_comp, mul_comp, mul_zero, add_zero, map_one, mul_one]
    ring

lemma toPoly_centralDiff (p : List Rat) :
    toPoly (centralDiff p) = (toPoly p).comp (X + C (1 / 2)) - (toPoly p).comp (X - C (1 / 2)) := by
  simp only [centralDiff, toPoly_polyAdd, toPoly_polySmul, toPoly_polyShift]
  have h : C (-1 : ℚ) = -1 := by norm_num
  have h2 : C (-1 / 2 : ℚ) = -C (1 / 2) := by rw [← map_neg]; norm_num
  rw [h, h2]
  ring

lemma toPoly_monomial (n : Nat) : toPoly (monomial n) = X ^ n := by
  induction n with
  | zero => simp [monomial, toPoly]
  | succ n ih =>
    simp only [monomial, toPoly, ih, map_zero, zero_add, pow_succ']

lemma toPoly_derivAux (k : Nat) (p : List Rat) :
    toPoly (derivAux k p) = (k : ℚ) • toPoly p + X * Polynomial.derivative (toPoly p) := by
  induction p generalizing k with
  | nil => simp [derivAux, toPoly]
  | cons a p ih =>
    simp only [derivAux, toPoly, ih]
    simp only [smul_eq_C_mul, derivative_C, derivative_mul, derivative_X,
      map_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

lemma toPoly_deriv (p : List Rat) : toPoly (deriv p) = Polynomial.derivative (toPoly p) := by
  cases p with
  | nil => simp [deriv, toPoly]
  | cons a p =>
    simp only [deriv, toPoly_derivAux, toPoly, derivative_add, derivative_C, derivative_mul,
      derivative_X, zero_add, one_mul, Nat.cast_one, one_smul]

lemma derivAux_antiDerivAux (k : Nat) (p : List Rat) :
    derivAux (k + 1) (antiDerivAux k p) = p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    simp only [antiDerivAux, derivAux, ih]
    congr 1
    have hk : ((k + 1 : Nat) : Rat) ≠ 0 := by positivity
    field_simp

lemma deriv_antiDeriv (p : List Rat) : deriv (antiDeriv p) = p := by
  simpa [antiDeriv, deriv] using derivAux_antiDerivAux 0 p

lemma toPoly_antiDeriv_deriv (p : List Rat) :
    Polynomial.derivative (toPoly (antiDeriv p)) = toPoly p := by
  rw [← toPoly_deriv, deriv_antiDeriv]

lemma eval_toPoly_antiDeriv_zero (p : List Rat) : (toPoly (antiDeriv p)).eval 0 = 0 := by
  simp [antiDeriv, toPoly]

lemma eq_of_derivative_eq_of_eval_zero {P Q : Polynomial ℚ}
    (h1 : Polynomial.derivative P = Polynomial.derivative Q)
    (h2 : P.eval 0 = Q.eval 0) : P = Q := by
  have hd : Polynomial.derivative (P - Q) = 0 := by
    rw [derivative_sub, h1, sub_self]
  have hc := eq_C_of_derivative_eq_zero hd
  have h0 : (P - Q).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, eval_sub, h2, sub_self]
  rw [h0, map_zero] at hc
  exact sub_eq_zero.mp hc

lemma eq_zero_of_forall_nat_eval {P : Polynomial ℚ} (h : ∀ n : ℕ, P.eval (n : ℚ) = 0) : P = 0 := by
  by_contra hP
  let S : Finset ℚ := (Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℚ)
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hP]
    exact h n
  have hcard : P.natDegree + 1 ≤ P.natDegree := by
    calc P.natDegree + 1
        = (Finset.range (P.natDegree + 1)).card := (Finset.card_range _).symm
      _ = S.card := (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

lemma eq_C_of_centralDiff_eq_zero {P : Polynomial ℚ}
    (h : P.comp (X + C (1 / 2)) - P.comp (X - C (1 / 2)) = 0) :
    P = C (P.eval 0) := by
  have hshift : ∀ x : ℚ, P.eval (x + 1) = P.eval x := by
    intro x
    have := congr_arg (fun R : Polynomial ℚ => R.eval (x + 1 / 2)) h
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_zero] at this
    have h1 : x + 1 / 2 + 1 / 2 = x + 1 := by ring
    have h2 : x + 1 / 2 - 1 / 2 = x := by ring
    rw [h1, h2] at this
    exact sub_eq_zero.mp this
  have hnat : ∀ n : ℕ, (P - C (P.eval 0)).eval (n : ℚ) = 0 := by
    intro n
    simp only [eval_sub, eval_C]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, hshift (n : ℚ)]
      exact ih
  exact sub_eq_zero.mp (eq_zero_of_forall_nat_eval hnat)

lemma toPoly_bernoulliPoly_succ (n : Nat) :
    toPoly (bernoulliPoly (n + 1)) =
      C (-eval (antiDeriv (polySmul ((n + 1 : Nat) : Rat) (antiDeriv (bernoulliPoly n)))) 1) +
        C ((n + 1 : Nat) : Rat) * toPoly (antiDeriv (bernoulliPoly n)) := by
  simp only [bernoulliPoly, toPoly_polyAdd, toPoly_polySmul, toPoly]
  ring

lemma derivative_toPoly_bernoulliPoly_succ (n : Nat) :
    Polynomial.derivative (toPoly (bernoulliPoly (n + 1))) =
      C ((n + 1 : Nat) : Rat) * toPoly (bernoulliPoly n) := by
  rw [toPoly_bernoulliPoly_succ]
  simp only [derivative_add, derivative_C, derivative_mul, zero_add, zero_mul,
    toPoly_antiDeriv_deriv]

lemma eval_antiDeriv_bernoulliPoly_succ_one (n : Nat) :
    (toPoly (antiDeriv (bernoulliPoly (n + 1)))).eval 1 = 0 := by
  have h : toPoly (antiDeriv (bernoulliPoly (n + 1))) =
      -(C (eval (antiDeriv (polySmul ((n + 1 : Nat) : Rat) (antiDeriv (bernoulliPoly n)))) 1) * X) +
        toPoly (antiDeriv (polySmul ((n + 1 : Nat) : Rat) (antiDeriv (bernoulliPoly n)))) := by
    apply eq_of_derivative_eq_of_eval_zero
    · rw [toPoly_antiDeriv_deriv, toPoly_bernoulliPoly_succ, derivative_add, derivative_neg,
        derivative_C_mul_X, toPoly_antiDeriv_deriv, toPoly_polySmul, map_neg]
    · simp [eval_toPoly_antiDeriv_zero]
  rw [h]
  simp [eval_eq_toPoly]

lemma eval_bernoulliPoly_succ_diff_zero (n : Nat) :
    (toPoly (bernoulliPoly (n + 2))).eval 1 - (toPoly (bernoulliPoly (n + 2))).eval 0 = 0 := by
  rw [toPoly_bernoulliPoly_succ (n + 1)]
  simp only [eval_add, eval_C, eval_mul, eval_antiDeriv_bernoulliPoly_succ_one,
    eval_toPoly_antiDeriv_zero, mul_zero, add_zero, sub_self]

lemma toPoly_bernoulliPoly_diff (n : Nat) :
    (toPoly (bernoulliPoly (n + 1))).comp (X + 1) - toPoly (bernoulliPoly (n + 1)) =
      C ((n + 1 : Nat) : Rat) * X ^ n := by
  induction n with
  | zero =>
    have hb1 : bernoulliPoly 1 = [-1 / 2, 1] := by decide +kernel
    rw [hb1]
    simp only [toPoly, add_comp, C_comp, X_comp, mul_comp, pow_zero, mul_one, mul_zero, add_zero]
    norm_num
  | succ n ih =>
    apply eq_of_derivative_eq_of_eval_zero
    · have hL : Polynomial.derivative ((toPoly (bernoulliPoly (n + 1 + 1))).comp (X + 1) -
          toPoly (bernoulliPoly (n + 1 + 1))) =
          C ((n + 1 + 1 : Nat) : Rat) *
            ((toPoly (bernoulliPoly (n + 1))).comp (X + 1) - toPoly (bernoulliPoly (n + 1))) := by
        rw [derivative_sub, derivative_comp, derivative_toPoly_bernoulliPoly_succ, mul_comp, C_comp,
          derivative_add, derivative_X, derivative_one, add_zero, one_mul, mul_sub]
      rw [hL, ih, derivative_C_mul_X_pow]
      simp only [Nat.add_sub_cancel]
      rw [← mul_assoc, ← map_mul]
    · simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, zero_add,
        eval_bernoulliPoly_succ_diff_zero, eval_mul, eval_C, eval_pow]
      simp

lemma toPoly_antiDeriv_monomial (n : Nat) :
    toPoly (antiDeriv (monomial n)) = C (1 / ((n + 1 : Nat) : ℚ)) * X ^ (n + 1) := by
  apply eq_of_derivative_eq_of_eval_zero
  · rw [toPoly_antiDeriv_deriv, toPoly_monomial, derivative_C_mul_X_pow, Nat.add_sub_cancel]
    have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn, map_one, one_mul]
  · simp [eval_toPoly_antiDeriv_zero]

lemma toPoly_antiDeriv_antiDeriv_monomial (n : Nat) :
    toPoly (antiDeriv (antiDeriv (monomial n))) =
      C (1 / (((n + 1 : Nat) : ℚ) * ((n + 2 : Nat) : ℚ))) * X ^ (n + 2) := by
  apply eq_of_derivative_eq_of_eval_zero
  · rw [toPoly_antiDeriv_deriv, toPoly_antiDeriv_monomial, derivative_C_mul_X_pow]
    congr 2
    have h1 : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have h2 : ((n + 2 : Nat) : ℚ) ≠ 0 := by positivity
    field_simp
  · simp [eval_toPoly_antiDeriv_zero]

lemma toPoly_centralDiffInvAux_monomial (k n : Nat) :
    toPoly (centralDiffInvAux k (monomial n)) =
      C (1 / ((k + n + 1 : Nat) : ℚ)) *
        (toPoly (bernoulliPoly (k + n + 1))).comp (X + C (1 / 2)) := by
  induction n generalizing k with
  | zero =>
    simp only [monomial, centralDiffInvAux, toPoly_polyAdd, toPoly_polySmul,
      toPoly_polyShift, toPoly, add_zero]
    all_goals norm_num
  | succ n ih =>
    simp only [monomial, centralDiffInvAux, toPoly_polyAdd, toPoly_polySmul, ih]
    have h0 : (0 : Rat) / ((k + 1 : Nat) : Rat) = 0 := zero_div _
    rw [h0, map_zero, zero_mul, zero_add]
    have hk : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [hk]

lemma toPoly_deriv_centralDiffInv_monomial (n : Nat) :
    toPoly (deriv (centralDiffInv (monomial n))) =
      (toPoly (bernoulliPoly n)).comp (X + C (1 / 2)) := by
  rw [toPoly_deriv, centralDiffInv, toPoly_centralDiffInvAux_monomial 0 n, Nat.zero_add,
    derivative_C_mul, derivative_comp, derivative_toPoly_bernoulliPoly_succ, derivative_add,
    derivative_X, derivative_C, add_zero, one_mul, mul_comp, C_comp, ← mul_assoc, ← map_mul]
  have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, map_one, one_mul]

lemma toPoly_centralDiff_centralDiffInvAux (k : Nat) (P : List Rat) :
    toPoly (centralDiff (centralDiffInvAux k P)) = X ^ k * toPoly P := by
  induction P generalizing k with
  | nil =>
    simp [centralDiffInvAux, toPoly_centralDiff, toPoly]
  | cons a p ih =>
    simp only [centralDiffInvAux]
    rw [toPoly_centralDiff, toPoly_polyAdd, add_comp, add_comp]
    have ih' := ih (k + 1)
    rw [toPoly_centralDiff] at ih'
    have hterm : (toPoly (polySmul (a / ((k + 1 : Nat) : Rat))
        (polyShift (1 / 2) (bernoulliPoly (k + 1))))).comp (X + C (1 / 2)) -
        (toPoly (polySmul (a / ((k + 1 : Nat) : Rat))
        (polyShift (1 / 2) (bernoulliPoly (k + 1))))).comp (X - C (1 / 2)) = C a * X ^ k := by
      simp only [toPoly_polySmul, toPoly_polyShift, mul_comp, C_comp]
      have hcomp1 : ((toPoly (bernoulliPoly (k + 1))).comp (X + C (1 / 2))).comp (X + C (1 / 2)) =
          (toPoly (bernoulliPoly (k + 1))).comp (X + 1) := by
        rw [comp_assoc]
        congr 1
        simp only [add_comp, X_comp, C_comp]
        have hhalf : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = 1 := by rw [← map_add]; norm_num
        rw [add_assoc, hhalf]
      have hcomp2 : ((toPoly (bernoulliPoly (k + 1))).comp (X + C (1 / 2))).comp (X - C (1 / 2)) =
          toPoly (bernoulliPoly (k + 1)) := by
        rw [comp_assoc]
        have hsub : (X + C (1 / 2 : ℚ)).comp (X - C (1 / 2 : ℚ)) = X := by
          simp only [add_comp, X_comp, C_comp]
          ring
        rw [hsub, comp_X]
      rw [hcomp1, hcomp2, ← mul_sub, toPoly_bernoulliPoly_diff k]
      have hk : ((k + 1 : Nat) : ℚ) ≠ 0 := by positivity
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hk]
    rw [toPoly]
    linear_combination hterm + ih'

lemma toPoly_phi (c : Rat) (f : List Rat) :
    toPoly (phi c f) = C c + ((toPoly (antiDeriv (antiDeriv f))).comp (X + C (1 / 2)) -
      (toPoly (antiDeriv (antiDeriv f))).comp (X - C (1 / 2))) := by
  simp only [phi, toPoly_polyAdd, toPoly, toPoly_centralDiff, mul_zero, add_zero]

lemma toPoly_phi_psi (P : List Rat) : toPoly (phi (psi P).1 (psi P).2) = toPoly P := by
  set Q := toPoly (centralDiffInv P) with hQ
  set R := toPoly (antiDeriv (antiDeriv (psi P).2)) with hRdef
  have hQ2 : toPoly (psi P).2 = Polynomial.derivative (Polynomial.derivative Q) := by
    simp [psi, toPoly_deriv, Q]
  have hR1 : Polynomial.derivative R = Polynomial.derivative Q - C ((Polynomial.derivative Q).eval 0) := by
    apply eq_of_derivative_eq_of_eval_zero
    · rw [hRdef, toPoly_antiDeriv_deriv, toPoly_antiDeriv_deriv, hQ2]
      simp
    · rw [hRdef, toPoly_antiDeriv_deriv]
      simp [eval_toPoly_antiDeriv_zero]
  have hR0 : R = Q - C (Q.eval 0) - C ((Polynomial.derivative Q).eval 0) * X := by
    apply eq_of_derivative_eq_of_eval_zero
    · rw [hR1]
      simp
    · rw [hRdef]
      simp [eval_toPoly_antiDeriv_zero]
  have h1 : (psi P).1 = (Polynomial.derivative Q).eval 0 := by
    simp [psi, eval_eq_toPoly, toPoly_deriv, Q]
  rw [toPoly_phi, ← hRdef, hR0, h1]
  simp only [sub_comp, C_comp, mul_comp, X_comp]
  have hCD : Q.comp (X + C (1 / 2)) - Q.comp (X - C (1 / 2)) = toPoly P := by
    have := toPoly_centralDiff_centralDiffInvAux 0 P
    rw [toPoly_centralDiff, pow_zero, one_mul] at this
    exact this
  have h12 : (C (1 / 2 : ℚ)) + C (1 / 2) = 1 := by rw [← map_add]; norm_num
  linear_combination hCD - C ((Polynomial.derivative Q).eval 0) * h12

lemma psi_phi (c : Rat) (f : List Rat) : extEq (psi (phi c f)) (c, f) := by
  set c' := (psi (phi c f)).1 with hc'
  set f' := (psi (phi c f)).2 with hf'
  have hphi : toPoly (phi c' f') = toPoly (phi c f) := toPoly_phi_psi (phi c f)
  set D := toPoly (antiDeriv (antiDeriv f')) - toPoly (antiDeriv (antiDeriv f)) with hD
  have hmain : C (c' - c) + (D.comp (X + C (1 / 2)) - D.comp (X - C (1 / 2))) = 0 := by
    rw [toPoly_phi, toPoly_phi] at hphi
    rw [hD, sub_comp, sub_comp, map_sub]
    linear_combination hphi
  have hdiff : (Polynomial.derivative D).comp (X + C (1 / 2)) -
      (Polynomial.derivative D).comp (X - C (1 / 2)) = 0 := by
    have hd := congr_arg Polynomial.derivative hmain
    simpa only [derivative_add, derivative_C, zero_add, derivative_sub, derivative_comp,
      derivative_X, sub_zero, add_zero, one_mul, derivative_zero] using hd
  have hderivC := eq_C_of_centralDiff_eq_zero hdiff
  have hd0 : (Polynomial.derivative D).eval 0 = 0 := by
    rw [hD, derivative_sub, toPoly_antiDeriv_deriv, toPoly_antiDeriv_deriv, eval_sub,
      eval_toPoly_antiDeriv_zero, eval_toPoly_antiDeriv_zero, sub_self]
  have hd_zero : Polynomial.derivative D = 0 := by
    rw [hderivC, hd0, map_zero]
  have hf : toPoly f' = toPoly f := by
    have hd2 := congr_arg Polynomial.derivative hd_zero
    rw [hD, derivative_sub, derivative_sub, toPoly_antiDeriv_deriv, toPoly_antiDeriv_deriv,
      toPoly_antiDeriv_deriv, toPoly_antiDeriv_deriv, derivative_zero] at hd2
    exact sub_eq_zero.mp hd2
  have hD0 : D = 0 := by
    apply eq_of_derivative_eq_of_eval_zero
    · rw [hd_zero, derivative_zero]
    · rw [hD, eval_sub, eval_toPoly_antiDeriv_zero, eval_toPoly_antiDeriv_zero, sub_self, eval_zero]
  have hc : c' = c := by
    simp only [hD0, zero_comp, sub_self, add_zero, C_eq_zero] at hmain
    exact sub_eq_zero.mp hmain
  exact ⟨hc, (polyEq_iff f' f).mpr hf⟩

lemma toPoly_centralDiffInvAux_congr {k : Nat} {P Q : List Rat} (h : toPoly P = toPoly Q) :
    toPoly (centralDiffInvAux k P) = toPoly (centralDiffInvAux k Q) := by
  induction P generalizing k Q with
  | nil =>
    induction Q generalizing k with
    | nil => rfl
    | cons b q ihq =>
      simp only [toPoly] at h
      have hb : b = 0 := by
        have := congr_arg (fun R : Polynomial ℚ => R.eval 0) h
        simpa using this.symm
      have hq : toPoly [] = toPoly q := by
        rw [hb, map_zero, zero_add] at h
        have hx : X * toPoly q = X * 0 := by rw [← h, mul_zero]
        exact (mul_left_cancel₀ X_ne_zero hx).symm
      simp only [centralDiffInvAux, toPoly_polyAdd, toPoly_polySmul, hb, zero_div, map_zero,
        zero_mul, zero_add]
      exact ihq hq
  | cons a p ihp =>
    cases Q with
    | nil =>
      simp only [toPoly] at h
      have ha : a = 0 := by
        have := congr_arg (fun R : Polynomial ℚ => R.eval 0) h
        simpa using this
      have hp : toPoly p = toPoly [] := by
        rw [ha, map_zero, zero_add] at h
        have hx : X * toPoly p = X * 0 := by rw [h, mul_zero]
        exact mul_left_cancel₀ X_ne_zero hx
      simp only [centralDiffInvAux, toPoly_polyAdd, toPoly_polySmul, ha, zero_div, map_zero,
        zero_mul, zero_add]
      exact ihp hp
    | cons b q =>
      simp only [toPoly] at h
      have hab : a = b := by
        have := congr_arg (fun R : Polynomial ℚ => R.eval 0) h
        simpa using this
      have hpq : toPoly p = toPoly q := by
        rw [hab] at h
        exact mul_left_cancel₀ X_ne_zero (add_left_cancel h)
      simp only [centralDiffInvAux, toPoly_polyAdd, toPoly_polySmul, hab, ihp hpq]

lemma psi_congr {P Q : List Rat} (h : toPoly P = toPoly Q) : extEq (psi P) (psi Q) := by
  have hinv : toPoly (centralDiffInv P) = toPoly (centralDiffInv Q) :=
    toPoly_centralDiffInvAux_congr h
  refine ⟨?_, (polyEq_iff _ _).mpr ?_⟩
  · simp only [psi, eval_eq_toPoly, toPoly_deriv, hinv]
  · simp only [psi, toPoly_deriv, hinv]

lemma toPoly_phi_one_nil : toPoly (phi 1 []) = 1 := by
  have h : phi 1 [] = [1, 0, 0] := by decide +kernel
  rw [h]
  simp [toPoly]

end OMA.S_mo_403704.Sol

theorem OMA.solution : type_of% @OMA.S_mo_403704.main := by
  open OMA.S_mo_403704 OMA.S_mo_403704.Sol Polynomial in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    constructor
    · simp only [eval_eq_toPoly, toPoly_deriv, derivative_toPoly_bernoulliPoly_succ, eval_mul, eval_C]
    · have h := congr_arg (fun R : Polynomial ℚ => R.eval x) (toPoly_bernoulliPoly_diff n)
      simpa only [eval_eq_toPoly, eval_sub, eval_comp, eval_add, eval_X, eval_one,
        eval_mul, eval_C, eval_pow] using h
  · refine ⟨?_, ?_, ?_⟩
    · intro n t
      rw [eval_eq_toPoly, toPoly_phi, toPoly_antiDeriv_antiDeriv_monomial]
      simp only [eval_add, eval_sub, eval_comp, eval_mul, eval_C, eval_pow, eval_X, map_zero,
        zero_add]
      ring
    · intro n
      have hev := congr_arg (fun R : Polynomial ℚ => R.eval 0) (toPoly_deriv_centralDiffInv_monomial n)
      simpa only [psi, eval_eq_toPoly, eval_comp, eval_add, eval_X, eval_C, zero_add] using hev
    · intro n x
      have hd : toPoly (psi (monomial (n + 1))).2 =
          C ((n + 1 : Nat) : ℚ) * (toPoly (bernoulliPoly n)).comp (X + C (1 / 2)) := by
        show toPoly (deriv (deriv (centralDiffInv (monomial (n + 1))))) = _
        rw [toPoly_deriv, toPoly_deriv_centralDiffInv_monomial, derivative_comp,
          derivative_toPoly_bernoulliPoly_succ, derivative_add, derivative_X, derivative_C,
          add_zero, one_mul, mul_comp, C_comp]
      rw [eval_eq_toPoly, hd]
      simp [eval_eq_toPoly]
  · refine ⟨?_, ?_, ?_⟩
    · intro P
      refine (polyEq_iff _ _).mpr ?_
      have := toPoly_centralDiff_centralDiffInvAux 0 P
      rw [pow_zero, one_mul] at this
      exact this
    · intro P
      exact (polyEq_iff _ _).mpr (toPoly_phi_psi P)
    · exact psi_phi
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v
      apply psi_congr
      simp only [toPoly_polyMul, mul_comm]
    · intro u v w
      apply psi_congr
      have huv : toPoly (phi (umbralMul u v).1 (umbralMul u v).2) =
          toPoly (phi u.1 u.2) * toPoly (phi v.1 v.2) := by
        rw [umbralMul, toPoly_phi_psi, toPoly_polyMul]
      have hvw : toPoly (phi (umbralMul v w).1 (umbralMul v w).2) =
          toPoly (phi v.1 v.2) * toPoly (phi w.1 w.2) := by
        rw [umbralMul, toPoly_phi_psi, toPoly_polyMul]
      rw [toPoly_polyMul, toPoly_polyMul, huv, hvw, mul_assoc]
    · intro u
      have h1 : extEq (umbralMul (1, []) u) (psi (phi u.1 u.2)) := by
        apply psi_congr
        rw [toPoly_polyMul, toPoly_phi_one_nil, one_mul]
      have h2 := psi_phi u.1 u.2
      exact ⟨h1.1.trans h2.1, fun x => (h1.2 x).trans (h2.2 x)⟩
    · intro u v
      exact (polyEq_iff _ _).mpr (by rw [umbralMul, toPoly_phi_psi])
  · constructor
    · have h : umbralMul (0, [0, 1]) (0, [0, 1]) =
          (1 / 180, [0, -1 / 6, 0, 1, 0, 0, 0, 0, 0]) := by decide +kernel
      rw [h]
      refine ⟨rfl, fun x => ?_⟩
      simp only [OMA.S_mo_403704.eval]
      ring
    · have h : umbralMul (0, [-4, 1, -3, 2]) (0, [1, -3, 2]) =
          (127 / 420, [-113 / 120, -63 / 10, 1007 / 60, -41 / 3, 10, -17 / 2, 7 / 3,
            0, 0, 0, 0, 0]) := by decide +kernel
      rw [h]
      refine ⟨rfl, fun x => ?_⟩
      simp only [OMA.S_mo_403704.eval]
      ring
