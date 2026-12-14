import OMAStatements.S_mo_508239

/-
Crux. For every k E F : ℕ, u : Fin E → ℤ, and v : Fin F → ℤ, let R(k,u,v)
be the coefficient of X^k in (∏ i : Fin F, (1 + v i * X)) times
(∏ j : Fin E, ∑ r ≥ 0, (-u j)^r * X^r). For every n e f : ℕ,
a : Fin (e + 1) → ℤ, and b : Fin (f + 1) → ℤ,
R(n + 1, a, b) =
  R(n + 1, fun j : Fin e => a j.succ, fun i : Fin f => b i.succ) +
    (b 0 - a 0) * R(n, a, fun i : Fin f => b i.succ).
-/

import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open OMA.S_mo_508239 PowerSeries

private noncomputable def linear (x : ℤ) : PowerSeries ℤ := 1 + C x * X

private noncomputable def geometric (x : ℤ) : PowerSeries ℤ := mk (fun k => (-x) ^ k)

private noncomputable def numerator {f : ℕ} (b : Fin f → ℤ) : PowerSeries ℤ :=
  ∏ i, linear (b i)

private noncomputable def inverseProduct {e : ℕ} (a : Fin e → ℤ) : PowerSeries ℤ :=
  ∏ j, geometric (a j)

private noncomputable def ratioCoeff {e f : ℕ} (n : ℕ)
    (a : Fin e → ℤ) (b : Fin f → ℤ) : ℤ :=
  coeff n (numerator b * inverseProduct a)

private theorem linear_mul_geometric (x : ℤ) : linear x * geometric x = 1 := by
  unfold linear
  rw [add_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [geometric, coeff_one]
  | succ n =>
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, geometric, coeff_mk,
      coeff_one, Nat.succ_ne_zero, if_false, pow_succ]
    ring

private theorem linear_mul_geometric_shift (x y : ℤ) :
    linear y * geometric x = 1 + C (y - x) * X * geometric x := by
  have h : linear y = linear x + C (y - x) * X := by
    unfold linear
    rw [map_sub]
    ring
  rw [h, add_mul, linear_mul_geometric]

private theorem ratioCoeff_succ {e f : ℕ} (n : ℕ)
    (a : Fin (e + 1) → ℤ) (b : Fin (f + 1) → ℤ) :
    ratioCoeff (n + 1) a b =
      ratioCoeff (n + 1) (fun j => a j.succ) (fun i => b i.succ) +
        (b 0 - a 0) * ratioCoeff n a (fun i => b i.succ) := by
  have h :
      numerator b * inverseProduct a =
        numerator (fun i => b i.succ) * inverseProduct (fun j => a j.succ) +
          C (b 0 - a 0) * (X * (numerator (fun i => b i.succ) * inverseProduct a)) := by
    simp only [numerator, inverseProduct, Fin.prod_univ_succ]
    calc
      _ = (linear (b 0) * geometric (a 0)) *
           ((∏ i : Fin f, linear (b i.succ)) * (∏ j : Fin e, geometric (a j.succ))) := by
        ring
      _ = _ := by rw [linear_mul_geometric_shift]; ring
  simpa only [ratioCoeff, map_add, coeff_C_mul, coeff_succ_X_mul] using
    congrArg (coeff (n + 1)) h

private theorem numerator_eq {f : ℕ} (b : Fin f → ℤ) :
    numerator b = (chernPoly b : PowerSeries ℤ) := by
  induction f with
  | zero => simp [numerator, chernPoly]
  | succ f ih =>
    calc
      numerator b = linear (b 0) * numerator (fun i => b i.succ) :=
        Fin.prod_univ_succ _
      _ = (chernPoly b : PowerSeries ℤ) := by
        rw [ih]
        simp only [chernPoly, Fin.prod_univ_succ, Polynomial.coe_mul, Polynomial.coe_add,
          Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, linear]

private theorem ratioCoeff_zero {e f : ℕ} (a : Fin e → ℤ) (b : Fin f → ℤ) :
    ratioCoeff 0 a b = 1 := by
  have hg (x : ℤ) : constantCoeff (geometric x) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [geometric]
  rw [ratioCoeff, coeff_zero_eq_constantCoeff_apply]
  simp [numerator, inverseProduct, linear, hg]

private theorem ratioCoeff_empty {f : ℕ} (n : ℕ) (a : Fin 0 → ℤ) (b : Fin f → ℤ)
    (h : f < n) : ratioCoeff n a b = 0 := by
  simp only [ratioCoeff, inverseProduct, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    numerator_eq, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  calc
    _ ≤ ∑ i : Fin f, (1 + Polynomial.C (b i) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin f, 1 := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    _ = f := by simp
    _ < n := h

private theorem ratioCoeff_shift_balanced {e f : ℕ} (n : ℕ) (a : Fin e → ℤ)
    (b : Fin f → ℤ) (c : ℤ) (h : n + e = f + 1) :
    ratioCoeff n (fun j => a j + c) (fun i => b i + c) = ratioCoeff n a b := by
  induction f generalizing n e with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp only [ratioCoeff_zero]
    · have he : e = 0 := by omega
      subst e
      simp only [ratioCoeff_empty n _ _ (Nat.pos_of_ne_zero hn)]
  | succ f ih =>
    cases n with
    | zero => simp only [ratioCoeff_zero]
    | succ n =>
      cases e with
      | zero => simp only [ratioCoeff_empty (n + 1) _ _ (by omega : f + 1 < n + 1)]
      | succ e =>
        rw [ratioCoeff_succ, ratioCoeff_succ]
        rw [ih (n + 1) (fun j => a j.succ) (fun i => b i.succ) (by omega),
          ih n a (fun i => b i.succ) (by omega)]
        ring

private theorem ratioCoeff_sign_balanced {e f : ℕ} (n : ℕ) (a : Fin e → ℤ)
    (b : Fin f → ℤ) (h : n + e = f + 1) (hab : ∀ i j, a j < b i) :
    0 ≤ ratioCoeff n a b ∧ (0 < e → 0 < ratioCoeff n a b) := by
  induction f generalizing n e with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp [ratioCoeff_zero]
    · have he : e = 0 := by omega
      subst e
      simp [ratioCoeff_empty n _ _ (Nat.pos_of_ne_zero hn)]
  | succ f ih =>
    cases n with
    | zero => simp [ratioCoeff_zero]
    | succ n =>
      cases e with
      | zero => simp [ratioCoeff_empty (n + 1) _ _ (by omega : f + 1 < n + 1)]
      | succ e =>
        rw [ratioCoeff_succ]
        have h₁ := (ih (n + 1) (fun j => a j.succ) (fun i => b i.succ)
          (by omega) (fun i j => hab i.succ j.succ)).1
        have h₂ := (ih n a (fun i => b i.succ)
          (by omega) (fun i j => hab i.succ j)).2 (Nat.succ_pos e)
        have hp := mul_pos (sub_pos.mpr (hab 0 0)) h₂
        exact ⟨add_nonneg h₁ hp.le, fun _ => add_pos_of_nonneg_of_pos h₁ hp⟩

private theorem coeff_truncated_geometric (x : ℤ) (N k : ℕ) (hk : k ≤ N) :
    coeff k (↑(∑ r ∈ Finset.range (N + 1),
      Polynomial.C ((-x) ^ r) * Polynomial.X ^ r : Polynomial ℤ) : PowerSeries ℤ) =
        coeff k (geometric x) := by
  have h :
      (∑ r ∈ Finset.range (N + 1), Polynomial.C ((-x) ^ r) * Polynomial.X ^ r) =
        trunc (N + 1) (geometric x) := by
    have hr : Finset.Ico 0 (N + 1) = Finset.range (N + 1) := by ext r; simp
    simp only [trunc_apply, hr, geometric, coeff_mk,
      Polynomial.C_mul_X_pow_eq_monomial]
  rw [h, Polynomial.coeff_coe, coeff_trunc, if_pos (Nat.lt_succ_of_le hk)]

private theorem coeff_segreSeries {e : ℕ} (a : Fin e → ℤ) (N k : ℕ) (hk : k ≤ N) :
    coeff k (segreSeries a N : PowerSeries ℤ) = coeff k (inverseProduct a) := by
  induction e generalizing k with
  | zero => simp [segreSeries, inverseProduct]
  | succ e ih =>
    simp only [segreSeries, inverseProduct, Fin.prod_univ_succ, Polynomial.coe_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rw [coeff_truncated_geometric _ _ _ (by omega)]
    exact congrArg (coeff p.1 (geometric (a 0)) * ·) (ih (fun j => a j.succ) p.2 (by omega))

private theorem segreClass_eq_coeff {e : ℕ} (a : Fin e → ℤ) (m : ℕ) :
    segreClass a m = coeff m (inverseProduct a) := by
  simpa only [Polynomial.coeff_coe, segreClass] using coeff_segreSeries a m m le_rfl

private theorem ratioCoeff_eq_sum {e f : ℕ} (n : ℕ) (a : Fin e → ℤ) (b : Fin f → ℤ) :
    ratioCoeff n a b =
      ∑ p ∈ Finset.range (n + 1), (chernPoly b).coeff p * segreClass a (n - p) := by
  rw [ratioCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => coeff p (numerator b) * coeff q (inverseProduct a))]
  simp only [numerator_eq, Polynomial.coeff_coe, segreClass_eq_coeff]

private theorem porteous_eq_ratioCoeff {e : ℕ} (n : ℕ) (a : Fin e → ℤ)
    (b : Fin (n + e - 1) → ℤ) : porteousCorank1 n a b = ratioCoeff n a b :=
  (ratioCoeff_eq_sum n a b).symm

private theorem chern_segre_convolution (e : ℕ) (a : Fin e → ℤ) (m : ℕ) :
    ∑ p ∈ Finset.range (m + 1), (chernPoly a).coeff p * segreClass a (m - p) =
      if m = 0 then 1 else 0 := by
  rw [← ratioCoeff_eq_sum, ratioCoeff, numerator, inverseProduct, ← Finset.prod_mul_distrib]
  simp [linear_mul_geometric, coeff_one]

private theorem incidence_eq (n e : ℕ) (he : 1 ≤ e) (a : Fin e → ℤ)
    (b : Fin (n + e - 1) → ℤ) : kernelIncidenceDeg n a b = porteousCorank1 n a b := by
  unfold kernelIncidenceDeg porteousCorank1
  calc
    _ = ∑ p ∈ Finset.range (n + 1), (chernPoly b).coeff p *
          (if n + e - 1 - p < e - 1 then 0 else segreClass a (n + e - 1 - p - (e - 1))) := by
      apply Eq.symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro p hp hpn
      simp only [Finset.mem_range] at hp hpn
      by_cases he' : e = 1
      · omega
      · rw [if_pos (by omega), mul_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_range] at hp
      rw [if_neg (by omega), show n + e - 1 - p - (e - 1) = n - p by omega]

private theorem porteous_example :
    porteousCorank1 2 (fun _ : Fin 2 => 0) (fun _ : Fin 3 => 1) = 3 := by
  rw [porteous_eq_ratioCoeff]
  simp only [ratioCoeff_succ, ratioCoeff_zero,
    ratioCoeff_empty 2 _ _ (by decide : 1 < 2), ratioCoeff_empty 1 _ _ (by decide : 0 < 1)]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_508239.main := by
  refine ⟨chern_segre_convolution, incidence_eq, ?_, ?_, porteous_example, ?_⟩
  · intro n e _ he a b c
    rw [porteous_eq_ratioCoeff, porteous_eq_ratioCoeff]
    exact ratioCoeff_shift_balanced n a b c (by omega)
  · intro n e _ he a b hab
    rw [porteous_eq_ratioCoeff]
    exact (ratioCoeff_sign_balanced n a b (by omega) hab).2 (by omega)
  · intro K _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p
      change (p.1 * p.2.1 = 0 * 0 ∧ p.1 * p.2.2 = 0 * p.2.2 ∧
        0 * p.2.2 = p.2.1 * p.2.2) ↔ _
      simp only [mul_zero, zero_mul, mul_eq_zero, eq_comm (a := (0 : K))]
      tauto
    · intro p
      change (p.1 * 0 = p.2.2 * p.2.1 ∧ p.1 * p.2.2 = p.2.2 * 0 ∧
        p.2.1 * p.2.2 = 0 * 0) ↔ _
      simp only [mul_zero, mul_eq_zero, eq_comm (a := (0 : K))]
      tauto
    · intro v
      constructor
      · intro h
        have hv := h 0
        change (0 : K) * v.1 + 1 * v.2 = 0 at hv
        simpa using hv
      · intro hv i
        fin_cases i <;> simp [excessMat32, hv]
    · intro x y hxy v
      constructor
      · intro h
        have hx := h 0
        have hy := h 1
        change x * v.1 + 0 * v.2 = 0 at hx
        change y * v.1 + 0 * v.2 = 0 at hy
        simp only [zero_mul, add_zero, mul_eq_zero] at hx hy
        rcases hxy with hx' | hy'
        · exact hx.resolve_left hx'
        · exact hy.resolve_left hy'
      · intro hv i
        fin_cases i <;> simp [excessMat32, hv]
