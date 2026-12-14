import OMAStatements.S_oeis_a190918

namespace OMA
namespace A190918

open OMA.S_oeis_a190918
open Polynomial
open scoped BigOperators

-- =========================================================================
-- Part 1: Algebraic Laplace functional Phi : ℚ[X] → ℚ with Phi(X^m) = m!
-- =========================================================================

noncomputable def Phi (p : ℚ[X]) : ℚ :=
  p.sum fun m c => c * (m.factorial : ℚ)

lemma v5 : Phi 0 = 0 := by simp [Phi]

lemma w0 (p q : ℚ[X]) : Phi (p + q) = Phi p + Phi q := by
  dsimp [Phi]
  exact Polynomial.sum_add_index p q (fun m c => c * (m.factorial : ℚ))
    (fun m => by ring) (fun m c1 c2 => by ring)

lemma v9 (p q : ℚ[X]) : Phi (p - q) = Phi p - Phi q := by
  have h := w0 (p - q) q
  rw [sub_add_cancel] at h
  linarith

lemma v1 (a : ℚ) (p : ℚ[X]) : Phi (C a * p) = a * Phi p := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [mul_add, w0, ih1, ih2, w0]; ring
  | monomial m b =>
    rw [C_mul_monomial]
    simp [Phi, Polynomial.sum_monomial_index]
    ring

lemma u1 (m : ℕ) (c : ℚ) : Phi (monomial m c) = c * (m.factorial : ℚ) := by
  simp [Phi, Polynomial.sum_monomial_index]

lemma w6 {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    Phi (∑ i ∈ s, f i) = ∑ i ∈ s, Phi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v5]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, w0, ih, Finset.sum_insert ha]

lemma t8 (p : ℚ[X]) (h0 : p.coeff 0 = 0) : Phi (derivative p - p) = 0 := by
  have hgen : ∀ q : ℚ[X], Phi (derivative q) = Phi q - q.coeff 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 =>
      rw [map_add, w0, ih1, ih2, w0, coeff_add]; ring
    | monomial m c =>
      cases m with
      | zero =>
        rw [monomial_zero_left, derivative_C, v5, ← monomial_zero_left, u1, coeff_monomial]
        simp
      | succ m =>
        rw [derivative_monomial, u1, u1, coeff_monomial]
        simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.factorial_succ]
        push_cast; ring
  rw [v9, hgen p, h0]; ring

-- =========================================================================
-- Part 2: Laguerre polynomials L n and their exact algebraic recurrences
-- =========================================================================

noncomputable def L (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.Icc 1 n,
    monomial k (((-1 : ℚ) ^ (n - k) * ((n - 1).choose (k - 1) : ℚ)) / (k.factorial : ℚ))

lemma w5 (n m : ℕ) :
    (L n).coeff m =
      if 1 ≤ m ∧ m ≤ n then
        ((-1 : ℚ) ^ (n - m) * ((n - 1).choose (m - 1) : ℚ)) / (m.factorial : ℚ)
      else 0 := by
  simp only [L, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Icc]

lemma t9 (n : ℕ) : (L n).coeff 0 = 0 := by
  rw [w5]; simp

lemma u0 (n m : ℕ) (hn : 1 ≤ n) :
    (L n).coeff (m + 1) =
      (-1 : ℚ) ^ (n - (m + 1)) * ((n - 1).choose m : ℚ) / ((m + 1).factorial : ℚ) := by
  rw [w5]
  by_cases hle : m + 1 ≤ n
  · simp [hle]
  · have hgt : n - 1 < m := by omega
    simp only [hle, and_false, ↓reduceIte, Nat.choose_eq_zero_of_lt hgt,
      Nat.cast_zero, mul_zero, zero_div]

lemma s6 (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos k).ne'

lemma s9 (k : ℕ) : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
  rw [Nat.factorial_succ]; push_cast; ring

-- Key identity 1: derivative (L (n + 1)) + derivative (L n) = L n  for n >= 1
lemma u6 (n : ℕ) (hn : 1 ≤ n) :
    derivative (L (n + 1)) + derivative (L n) = L n := by
  ext m
  rw [coeff_add, coeff_derivative, coeff_derivative, u0 (n + 1) m (by omega),
    u0 n m hn, s9 m]
  have hfm := s6 m
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  cases m with
  | zero =>
    simp only [t9, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.factorial_zero, Nat.cast_zero, zero_add, Nat.add_sub_cancel, div_one]
    have hp : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 1)) := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [pow_succ]; ring
    rw [hp]; ring
  | succ m =>
    rw [u0 n m hn]
    by_cases hle : m + 2 ≤ n
    · have hp1 : (-1 : ℚ) ^ (n + 1 - (m + 2)) = (-1 : ℚ) ^ (n - (m + 1)) := by congr 1; omega
      have hp2 : (-1 : ℚ) ^ (n - (m + 2)) = -((-1 : ℚ) ^ (n - (m + 1))) := by
        have : (-1 : ℚ) ^ (n - (m + 1)) = -((-1 : ℚ) ^ (n - (m + 2))) := by
          rw [show n - (m + 1) = (n - (m + 2)) + 1 by omega, pow_succ]; ring
        linarith
      have hpas : n.choose (m + 1) = (n - 1).choose m + (n - 1).choose (m + 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [Nat.choose_succ_succ]
      rw [show n + 1 - 1 = n by omega, hp1, hp2, hpas]
      push_cast; field_simp; ring
    · by_cases heq : m + 1 = n
      · subst heq
        have hgt1 : m < m + 1 := Nat.lt_succ_self m
        simp only [show m + 1 + 1 - (m + 2) = 0 by omega, pow_zero, one_mul,
          show m + 1 + 1 - 1 = m + 1 by omega, Nat.choose_self, Nat.cast_one,
          show m + 1 - (m + 1) = 0 by omega, show m + 1 - 1 = m by omega,
          Nat.choose_eq_zero_of_lt hgt1, Nat.cast_zero, mul_zero, zero_div]
        push_cast; field_simp; ring
      · have hgt1 : n < m + 1 := by omega
        have hgt2 : n - 1 < m + 1 := by omega
        have hgt3 : n - 1 < m := by omega
        rw [show n + 1 - 1 = n by omega, Nat.choose_eq_zero_of_lt hgt1,
          Nat.choose_eq_zero_of_lt hgt2, Nat.choose_eq_zero_of_lt hgt3]
        simp

lemma t2 : ∀ (a b : ℕ), b ≤ a → (a + 1) * a.choose b = (a + 1 - b) * (a + 1).choose b := by
  intro a
  induction a with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0; rfl
  | succ a ih =>
    intro b hb
    cases b with
    | zero => simp
    | succ b =>
      rw [Nat.choose_succ_succ (a + 1) b]
      by_cases hba : b + 1 ≤ a
      · have h1 := ih b (by omega)
        have h2 := ih (b + 1) hba
        have h3 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) := Nat.choose_succ_succ a b
        have hsub1 : a + 1 - b = (a + 1 - (b + 1)) + 1 := by omega
        have hsub2 : a + 1 + 1 - (b + 1) = a + 1 - b := by omega
        rw [hsub2, h3]
        zify [show b ≤ a + 1 by omega, show b + 1 ≤ a + 1 by omega] at h1 h2 ⊢
        nlinarith
      · have hbeq : b = a := by omega
        subst hbeq
        simp [Nat.choose_self]

-- Key identity 2: X * derivative (L n) = n * L n + (n - 1) * L (n - 1)  for n >= 2
lemma w4 (n : ℕ) (hn : 2 ≤ n) :
    X * derivative (L n) = C (n : ℚ) * L n + C ((n : ℚ) - 1) * L (n - 1) := by
  ext m
  rw [coeff_add, coeff_C_mul, coeff_C_mul]
  cases m with
  | zero => simp [t9]
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, u0 n m (by omega), u0 (n - 1) m (by omega)]
    have hfm := s6 m
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [s9 m]
    by_cases hle : m + 1 ≤ n - 1
    · have hp : (-1 : ℚ) ^ (n - 1 - (m + 1)) = -((-1 : ℚ) ^ (n - (m + 1))) := by
        have : (-1 : ℚ) ^ (n - (m + 1)) = -((-1 : ℚ) ^ (n - 1 - (m + 1))) := by
          rw [show n - (m + 1) = (n - 1 - (m + 1)) + 1 by omega, pow_succ]; ring
        linarith
      have habs : (n - 1) * (n - 2).choose m = (n - 1 - m) * (n - 1).choose m := by
        have := t2 (n - 2) m (by omega)
        simpa [show n - 2 + 1 = n - 1 by omega] using this
      have habs_q : ((n : ℚ) - 1) * ((n - 1 - 1).choose m : ℚ) = ((n : ℚ) - 1 - m) * ((n - 1).choose m : ℚ) := by
        have hq : ((n - 1 : ℕ) : ℚ) * ((n - 2).choose m : ℚ) = ((n - 1 - m : ℕ) : ℚ) * ((n - 1).choose m : ℚ) := by
          exact_mod_cast habs
        rw [show n - 1 - 1 = n - 2 by omega]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hq
        push_cast at hq; exact hq
      rw [hp]
      field_simp
      linear_combination habs_q
    · by_cases heq : m + 1 = n
      · subst heq
        simp only [show m + 1 - (m + 1) = 0 by omega, pow_zero, one_mul, show m + 1 - 1 = m by omega,
          Nat.choose_self, Nat.cast_one]
        have hgt : m - 1 < m := by omega
        rw [Nat.choose_eq_zero_of_lt hgt]
        push_cast; field_simp; ring
      · have hgt1 : n - 1 < m := by omega
        have hgt2 : n - 1 - 1 < m := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
        simp

-- Key identity 3: (n + 1) * L (n + 1) = (X - 2n) * L n - (n - 1) * L (n - 1)  for n >= 2
lemma x0 (n : ℕ) (hn : 2 ≤ n) :
    C ((n : ℚ) + 1) * L (n + 1) =
      (X - C (2 * (n : ℚ))) * L n - C ((n : ℚ) - 1) * L (n - 1) := by
  have h1 := w4 (n + 1) (by omega)
  have h2 := w4 n hn
  have h3 := congrArg (X * ·) (u6 n (by omega))
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h1
  have h4 : X * (derivative (L (n + 1)) + derivative (L n)) = X * L n := h3
  have hc : C (2 * (n : ℚ)) = C (n : ℚ) + C (n : ℚ) := by rw [← map_add]; congr 1; ring
  rw [mul_add, h1, h2] at h4
  rw [hc]
  linear_combination h4

-- Key identity 4: X * derivative (L (n - 1)) = (X - (n - 1)) * L (n - 1) - n * L n  for n >= 3
lemma u4 (n : ℕ) (hn : 3 ≤ n) :
    X * derivative (L (n - 1)) =
      (X - C ((n : ℚ) - 1)) * L (n - 1) - C (n : ℚ) * L n := by
  have h1 := w4 n (by omega)
  have h2 := congrArg (X * ·) (u6 (n - 1) (by omega))
  rw [show n - 1 + 1 = n by omega, mul_add, h1] at h2
  have hc : C ((n : ℚ) - 1) = C (n : ℚ) - C 1 := by rw [← map_sub]
  linear_combination h2

-- =========================================================================
-- Part 3: Creative telescoping certificate Q(X) -> Mathar's recurrence
-- =========================================================================

noncomputable def P0 (n : ℕ) : ℚ[X] :=
  C ((84 : ℚ) * (n : ℚ) ^ 3 + (-322 : ℚ) * (n : ℚ) ^ 4 + (764 : ℚ) * (n : ℚ) ^ 5 + (-324 : ℚ) * (n : ℚ) ^ 6 + (-932 : ℚ) * (n : ℚ) ^ 7 + (1030 : ℚ) * (n : ℚ) ^ 8 + (-300 : ℚ) * (n : ℚ) ^ 9) +
  C ((-92448 : ℚ) + (374352 : ℚ) * (n : ℚ) + (-409496 : ℚ) * (n : ℚ) ^ 2 + (-382236 : ℚ) * (n : ℚ) ^ 3 + (1400172 : ℚ) * (n : ℚ) ^ 4 + (-1514928 : ℚ) * (n : ℚ) ^ 5 + (834840 : ℚ) * (n : ℚ) ^ 6 + (-238596 : ℚ) * (n : ℚ) ^ 7 + (28340 : ℚ) * (n : ℚ) ^ 8) * X +
  C ((-317520 : ℚ) + (988392 : ℚ) * (n : ℚ) + (-464752 : ℚ) * (n : ℚ) ^ 2 + (-1841904 : ℚ) * (n : ℚ) ^ 3 + (3302884 : ℚ) * (n : ℚ) ^ 4 + (-2366996 : ℚ) * (n : ℚ) ^ 5 + (809436 : ℚ) * (n : ℚ) ^ 6 + (-109540 : ℚ) * (n : ℚ) ^ 7) * X ^ 2 +
  C ((-427680 : ℚ) + (949032 : ℚ) * (n : ℚ) + (218268 : ℚ) * (n : ℚ) ^ 2 + (-2304988 : ℚ) * (n : ℚ) ^ 3 + (2473372 : ℚ) * (n : ℚ) ^ 4 + (-1084364 : ℚ) * (n : ℚ) ^ 5 + (176360 : ℚ) * (n : ℚ) ^ 6) * X ^ 3 +
  C ((-301482 : ℚ) + (412047 : ℚ) * (n : ℚ) + (496629 : ℚ) * (n : ℚ) ^ 2 + (-1202589 : ℚ) * (n : ℚ) ^ 3 + (750645 : ℚ) * (n : ℚ) ^ 4 + (-155250 : ℚ) * (n : ℚ) ^ 5) * X ^ 4 +
  C ((-119952 : ℚ) + (67296 : ℚ) * (n : ℚ) + (248512 : ℚ) * (n : ℚ) ^ 2 + (-279936 : ℚ) * (n : ℚ) ^ 3 + (80240 : ℚ) * (n : ℚ) ^ 4) * X ^ 5 +
  C ((-27000 : ℚ) + (-5328 : ℚ) * (n : ℚ) + (51576 : ℚ) * (n : ℚ) ^ 2 + (-24240 : ℚ) * (n : ℚ) ^ 3) * X ^ 6 +
  C ((-3240 : ℚ) + (-3024 : ℚ) * (n : ℚ) + (3960 : ℚ) * (n : ℚ) ^ 2) * X ^ 7 +
  C ((-162 : ℚ) + (-270 : ℚ) * (n : ℚ)) * X ^ 8

noncomputable def P1 (n : ℕ) : ℚ[X] :=
  C ((336 : ℚ) * (n : ℚ) ^ 3 + (-1288 : ℚ) * (n : ℚ) ^ 4 + (3056 : ℚ) * (n : ℚ) ^ 5 + (-1296 : ℚ) * (n : ℚ) ^ 6 + (-3728 : ℚ) * (n : ℚ) ^ 7 + (4120 : ℚ) * (n : ℚ) ^ 8 + (-1200 : ℚ) * (n : ℚ) ^ 9) +
  C ((243216 : ℚ) * (n : ℚ) + (-736464 : ℚ) * (n : ℚ) ^ 2 + (314188 : ℚ) * (n : ℚ) ^ 3 + (1374300 : ℚ) * (n : ℚ) ^ 4 + (-2368120 : ℚ) * (n : ℚ) ^ 5 + (1652360 : ℚ) * (n : ℚ) ^ 6 + (-553380 : ℚ) * (n : ℚ) ^ 7 + (73900 : ℚ) * (n : ℚ) ^ 8) * X +
  C ((639360 : ℚ) * (n : ℚ) + (-1356840 : ℚ) * (n : ℚ) ^ 2 + (-414828 : ℚ) * (n : ℚ) ^ 3 + (3331728 : ℚ) * (n : ℚ) ^ 4 + (-3412488 : ℚ) * (n : ℚ) ^ 5 + (1438488 : ℚ) * (n : ℚ) ^ 6 + (-225420 : ℚ) * (n : ℚ) ^ 7) * X ^ 2 +
  C ((649368 : ℚ) * (n : ℚ) + (-821532 : ℚ) * (n : ℚ) ^ 2 + (-1111672 : ℚ) * (n : ℚ) ^ 3 + (2447800 : ℚ) * (n : ℚ) ^ 4 + (-1449824 : ℚ) * (n : ℚ) ^ 5 + (285860 : ℚ) * (n : ℚ) ^ 6) * X ^ 3 +
  C ((326016 : ℚ) * (n : ℚ) + (-152832 : ℚ) * (n : ℚ) ^ 2 + (-669712 : ℚ) * (n : ℚ) ^ 3 + (703008 : ℚ) * (n : ℚ) ^ 4 + (-191120 : ℚ) * (n : ℚ) ^ 5) * X ^ 4 +
  C ((85968 : ℚ) * (n : ℚ) + (22392 : ℚ) * (n : ℚ) ^ 2 + (-159072 : ℚ) * (n : ℚ) ^ 3 + (70680 : ℚ) * (n : ℚ) ^ 4) * X ^ 5 +
  C ((11664 : ℚ) * (n : ℚ) + (11232 : ℚ) * (n : ℚ) ^ 2 + (-13680 : ℚ) * (n : ℚ) ^ 3) * X ^ 6 +
  C ((648 : ℚ) * (n : ℚ) + (1080 : ℚ) * (n : ℚ) ^ 2) * X ^ 7

noncomputable def P2 (n : ℕ) : ℚ[X] :=
  C ((504 : ℚ) * (n : ℚ) ^ 3 + (-1932 : ℚ) * (n : ℚ) ^ 4 + (4584 : ℚ) * (n : ℚ) ^ 5 + (-1944 : ℚ) * (n : ℚ) ^ 6 + (-5592 : ℚ) * (n : ℚ) ^ 7 + (6180 : ℚ) * (n : ℚ) ^ 8 + (-1800 : ℚ) * (n : ℚ) ^ 9) +
  C ((-232416 : ℚ) * (n : ℚ) ^ 2 + (469224 : ℚ) * (n : ℚ) ^ 3 + (178260 : ℚ) * (n : ℚ) ^ 4 + (-1156200 : ℚ) * (n : ℚ) ^ 5 + (1131744 : ℚ) * (n : ℚ) ^ 6 + (-460992 : ℚ) * (n : ℚ) ^ 7 + (70380 : ℚ) * (n : ℚ) ^ 8) * X +
  C ((-448956 : ℚ) * (n : ℚ) ^ 2 + (515034 : ℚ) * (n : ℚ) ^ 3 + (795486 : ℚ) * (n : ℚ) ^ 4 + (-1575318 : ℚ) * (n : ℚ) ^ 5 + (877614 : ℚ) * (n : ℚ) ^ 6 + (-163860 : ℚ) * (n : ℚ) ^ 7) * X ^ 2 +
  C ((-312768 : ℚ) * (n : ℚ) ^ 2 + (110448 : ℚ) * (n : ℚ) ^ 3 + (632544 : ℚ) * (n : ℚ) ^ 4 + (-607824 : ℚ) * (n : ℚ) ^ 5 + (154560 : ℚ) * (n : ℚ) ^ 6) * X ^ 3 +
  C ((-99792 : ℚ) * (n : ℚ) ^ 2 + (-33912 : ℚ) * (n : ℚ) ^ 3 + (176832 : ℚ) * (n : ℚ) ^ 4 + (-73080 : ℚ) * (n : ℚ) ^ 5) * X ^ 4 +
  C ((-15552 : ℚ) * (n : ℚ) ^ 2 + (-15552 : ℚ) * (n : ℚ) ^ 3 + (17280 : ℚ) * (n : ℚ) ^ 4) * X ^ 5 +
  C ((-972 : ℚ) * (n : ℚ) ^ 2 + (-1620 : ℚ) * (n : ℚ) ^ 3) * X ^ 6

noncomputable def P3 (n : ℕ) : ℚ[X] :=
  C ((336 : ℚ) * (n : ℚ) ^ 3 + (-1288 : ℚ) * (n : ℚ) ^ 4 + (3056 : ℚ) * (n : ℚ) ^ 5 + (-1296 : ℚ) * (n : ℚ) ^ 6 + (-3728 : ℚ) * (n : ℚ) ^ 7 + (4120 : ℚ) * (n : ℚ) ^ 8 + (-1200 : ℚ) * (n : ℚ) ^ 9) +
  C ((98712 : ℚ) * (n : ℚ) ^ 3 + (-100476 : ℚ) * (n : ℚ) ^ 4 + (-177960 : ℚ) * (n : ℚ) ^ 5 + (315192 : ℚ) * (n : ℚ) ^ 6 + (-164688 : ℚ) * (n : ℚ) ^ 7 + (29220 : ℚ) * (n : ℚ) ^ 8) * X +
  C ((122112 : ℚ) * (n : ℚ) ^ 3 + (-24672 : ℚ) * (n : ℚ) ^ 4 + (-239632 : ℚ) * (n : ℚ) ^ 5 + (205632 : ℚ) * (n : ℚ) ^ 6 + (-48080 : ℚ) * (n : ℚ) ^ 7) * X ^ 2 +
  C ((49680 : ℚ) * (n : ℚ) ^ 3 + (21960 : ℚ) * (n : ℚ) ^ 4 + (-82752 : ℚ) * (n : ℚ) ^ 5 + (31080 : ℚ) * (n : ℚ) ^ 6) * X ^ 3 +
  C ((9072 : ℚ) * (n : ℚ) ^ 3 + (9504 : ℚ) * (n : ℚ) ^ 4 + (-9360 : ℚ) * (n : ℚ) ^ 5) * X ^ 4 +
  C ((648 : ℚ) * (n : ℚ) ^ 3 + (1080 : ℚ) * (n : ℚ) ^ 4) * X ^ 5

noncomputable def P4 (n : ℕ) : ℚ[X] :=
  C ((84 : ℚ) * (n : ℚ) ^ 3 + (-322 : ℚ) * (n : ℚ) ^ 4 + (764 : ℚ) * (n : ℚ) ^ 5 + (-324 : ℚ) * (n : ℚ) ^ 6 + (-932 : ℚ) * (n : ℚ) ^ 7 + (1030 : ℚ) * (n : ℚ) ^ 8 + (-300 : ℚ) * (n : ℚ) ^ 9) +
  C ((-15408 : ℚ) * (n : ℚ) ^ 4 + (-240 : ℚ) * (n : ℚ) ^ 5 + (28288 : ℚ) * (n : ℚ) ^ 6 + (-20880 : ℚ) * (n : ℚ) ^ 7 + (4400 : ℚ) * (n : ℚ) ^ 8) * X +
  C ((-8856 : ℚ) * (n : ℚ) ^ 4 + (-5112 : ℚ) * (n : ℚ) ^ 5 + (13416 : ℚ) * (n : ℚ) ^ 6 + (-4440 : ℚ) * (n : ℚ) ^ 7) * X ^ 2 +
  C ((-1944 : ℚ) * (n : ℚ) ^ 4 + (-2160 : ℚ) * (n : ℚ) ^ 5 + (1800 : ℚ) * (n : ℚ) ^ 6) * X ^ 3 +
  C ((-162 : ℚ) * (n : ℚ) ^ 4 + (-270 : ℚ) * (n : ℚ) ^ 5) * X ^ 4

noncomputable def x1 (n : ℕ) : ℚ[X] :=
  P0 n * L (n - 1) ^ 4 +
  P1 n * L n * L (n - 1) ^ 3 +
  P2 n * L n ^ 2 * L (n - 1) ^ 2 +
  P3 n * L n ^ 3 * L (n - 1) +
  P4 n * L n ^ 4

lemma s4 (n : ℕ) : (x1 n).coeff 0 = 0 := by
  have h0 : (L n).eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, t9]
  have h1 : (L (n - 1)).eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, t9]
  rw [coeff_zero_eq_eval_zero]
  dsimp [x1]
  simp only [eval_add, eval_mul, eval_pow, h0, h1]
  ring

lemma r1 (n : ℕ) (hn : 4 ≤ n) :
    X * (C (((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3)) * (
      C ((n : ℚ) ^ 3 * ((n : ℚ) - 1) * (2 * n + 1) * (5 * n - 7)) * L n ^ 4 -
      C (2 * ((n : ℚ) - 1) * (415 * (n : ℚ) ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36)) * L (n - 1) ^ 4 +
      C ((1630 * (n : ℚ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510) * ((n : ℚ) - 2) ^ 2) * L (n - 2) ^ 4 -
      C (162 * (3 + 5 * (n : ℚ)) * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ^ 3) * L (n - 3) ^ 4)) =
    X * (derivative (x1 n) - x1 n) := by
  -- Express L(n-2), L(n-3), X*L'(n), X*L'(n-1) in terms of u = L n and v = L (n-1)
  have hdu : X * derivative (L n) = C (n : ℚ) * L n + C ((n : ℚ) - 1) * L (n - 1) :=
    w4 n (by omega)
  have hdv : X * derivative (L (n - 1)) = (X - C ((n : ℚ) - 1)) * L (n - 1) - C (n : ℚ) * L n :=
    u4 n (by omega)
  have hr2 : C ((n : ℚ) - 2) * L (n - 2) = (X - C (2 * (n : ℚ) - 2)) * L (n - 1) - C (n : ℚ) * L n := by
    have h := x0 (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega,
      Nat.cast_sub (by omega), Nat.cast_one] at h
    have h1 : C ((n : ℚ) - 1 + 1) = C (n : ℚ) := by congr 1; ring
    have h2 : C (2 * ((n : ℚ) - 1)) = C (2 * (n : ℚ) - 2) := by congr 1; ring
    have h3 : C ((n : ℚ) - 1 - 1) = C ((n : ℚ) - 2) := by congr 1; ring
    rw [h1, h2, h3] at h
    linear_combination h
  have hr3 : C ((n : ℚ) - 3) * L (n - 3) = (X - C (2 * (n : ℚ) - 4)) * L (n - 2) - C ((n : ℚ) - 1) * L (n - 1) := by
    have h := x0 (n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 - 1 = n - 3 by omega,
      Nat.cast_sub (by omega), Nat.cast_ofNat] at h
    have h1 : C ((n : ℚ) - 2 + 1) = C ((n : ℚ) - 1) := by congr 1; ring
    have h2 : C (2 * ((n : ℚ) - 2)) = C (2 * (n : ℚ) - 4) := by congr 1; ring
    have h3 : C ((n : ℚ) - 2 - 1) = C ((n : ℚ) - 3) := by congr 1; ring
    rw [h1, h2, h3] at h
    linear_combination h
  -- Clear denominators by multiplying both sides by (n - 2)^4 * (n - 3)^4? Wait:
  -- In LHS, L(n-2)^4 has factor C((n-2)^2 * (n-2)^2) = C((n-2)^4) ALREADY!
  -- And L(n-3)^4 has factor C((n-2)^2 * (n-3) * (n-2)^2 * (n-3)^3) = C((n-2)^4 * (n-3)^4) ALREADY!!
  have hL2_4 : C (((n : ℚ) - 2) ^ 4) * L (n - 2) ^ 4 = ((X - C (2 * (n : ℚ) - 2)) * L (n - 1) - C (n : ℚ) * L n) ^ 4 := by
    rw [← hr2, mul_pow, map_pow]
  have hL3_4 : C (((n : ℚ) - 2) ^ 4 * ((n : ℚ) - 3) ^ 4) * L (n - 3) ^ 4 =
      ((X - C (2 * (n : ℚ) - 4)) * ((X - C (2 * (n : ℚ) - 2)) * L (n - 1) - C (n : ℚ) * L n) -
        C (((n : ℚ) - 1) * ((n : ℚ) - 2)) * L (n - 1)) ^ 4 := by
    have h3' : C (((n : ℚ) - 2) * ((n : ℚ) - 3)) * L (n - 3) =
        (X - C (2 * (n : ℚ) - 4)) * ((X - C (2 * (n : ℚ) - 2)) * L (n - 1) - C (n : ℚ) * L n) -
        C (((n : ℚ) - 1) * ((n : ℚ) - 2)) * L (n - 1) := by
      rw [← hr2, map_mul, map_mul]
      linear_combination C ((n : ℚ) - 2) * hr3
    rw [← h3', mul_pow, ← map_pow, mul_pow]
  -- Expand derivative (x1 n) explicitly!
  have hdQ : X * derivative (x1 n) =
      X * derivative (P0 n) * L (n - 1) ^ 4 + 4 * P0 n * L (n - 1) ^ 3 * (X * derivative (L (n - 1))) +
      X * derivative (P1 n) * L n * L (n - 1) ^ 3 + P1 n * (X * derivative (L n)) * L (n - 1) ^ 3 +
        3 * P1 n * L n * L (n - 1) ^ 2 * (X * derivative (L (n - 1))) +
      X * derivative (P2 n) * L n ^ 2 * L (n - 1) ^ 2 + 2 * P2 n * L n * (X * derivative (L n)) * L (n - 1) ^ 2 +
        2 * P2 n * L n ^ 2 * L (n - 1) * (X * derivative (L (n - 1))) +
      X * derivative (P3 n) * L n ^ 3 * L (n - 1) + 3 * P3 n * L n ^ 2 * (X * derivative (L n)) * L (n - 1) +
        P3 n * L n ^ 3 * (X * derivative (L (n - 1))) +
      X * derivative (P4 n) * L n ^ 4 + 4 * P4 n * L n ^ 3 * (X * derivative (L n)) := by
    dsimp [x1]
    simp only [derivative_add, derivative_mul, derivative_pow, C_eq_natCast]
    push_cast; ring
  rw [mul_sub X (derivative (x1 n)) (x1 n), hdQ, hdu, hdv]
  -- Rewrite L(n-2)^4 and L(n-3)^4 on LHS using hL2_4 and hL3_4
  have hLHS :
      X * (C (((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3)) * (
        C ((n : ℚ) ^ 3 * ((n : ℚ) - 1) * (2 * n + 1) * (5 * n - 7)) * L n ^ 4 -
        C (2 * ((n : ℚ) - 1) * (415 * (n : ℚ) ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36)) * L (n - 1) ^ 4 +
        C ((1630 * (n : ℚ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510) * ((n : ℚ) - 2) ^ 2) * L (n - 2) ^ 4 -
        C (162 * (3 + 5 * (n : ℚ)) * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ^ 3) * L (n - 3) ^ 4)) =
      X * (C (((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) * ((n : ℚ) ^ 3 * ((n : ℚ) - 1) * (2 * n + 1) * (5 * n - 7))) * L n ^ 4 -
        C (((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) * (2 * ((n : ℚ) - 1) * (415 * (n : ℚ) ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36))) * L (n - 1) ^ 4 +
        C (((n : ℚ) - 3) * (1630 * (n : ℚ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510)) * (C (((n : ℚ) - 2) ^ 4) * L (n - 2) ^ 4) -
        C (162 * (3 + 5 * (n : ℚ))) * (C (((n : ℚ) - 2) ^ 4 * ((n : ℚ) - 3) ^ 4) * L (n - 3) ^ 4)) := by
    simp only [map_mul, map_pow]; ring
  rw [hLHS, hL2_4, hL3_4]
  dsimp only [x1, P0, P1, P2, P3, P4]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
    zero_mul, mul_one, zero_add]
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat, map_one, map_natCast]
  ring

lemma q8 (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℚ) ^ 3 * ((n : ℚ) - 1) * (2 * n + 1) * (5 * n - 7)) * Phi (L n ^ 4) -
    (2 * ((n : ℚ) - 1) * (415 * (n : ℚ) ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36)) * Phi (L (n - 1) ^ 4) +
    ((1630 * (n : ℚ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510) * ((n : ℚ) - 2) ^ 2) * Phi (L (n - 2) ^ 4) -
    (162 * (3 + 5 * (n : ℚ)) * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ^ 3) * Phi (L (n - 3) ^ 4) = 0 := by
  have hX := r1 n hn
  have hcancel :
      C (((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3)) * (
        C ((n : ℚ) ^ 3 * ((n : ℚ) - 1) * (2 * n + 1) * (5 * n - 7)) * L n ^ 4 -
        C (2 * ((n : ℚ) - 1) * (415 * (n : ℚ) ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36)) * L (n - 1) ^ 4 +
        C ((1630 * (n : ℚ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510) * ((n : ℚ) - 2) ^ 2) * L (n - 2) ^ 4 -
        C (162 * (3 + 5 * (n : ℚ)) * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ^ 3) * L (n - 3) ^ 4) =
      derivative (x1 n) - x1 n :=
    mul_left_cancel₀ Polynomial.X_ne_zero hX
  have hPhi := congrArg Phi hcancel
  rw [t8 (x1 n) (s4 n), v1] at hPhi
  have hne : ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ≠ 0 := by
    have h4 : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  have hz := (mul_eq_zero.mp hPhi).resolve_left hne
  simpa only [w0, v9, v1] using hz

-- =========================================================================
-- Part 4: Combinatorial identity 24 * a n = Phi (L n ^ 4) for n >= 1
-- =========================================================================

def v8 (n : ℕ) : Finset (Fin (4 * n) → Fin 4) :=
  Finset.univ.filter (fun w => ∀ j : Fin 4, (Finset.univ.filter fun i => w i = j).card = n)

def v0 (n : ℕ) : Finset (Fin (4 * n) → Fin 4) :=
  (v8 n).filter (fun w => ∀ i j : Fin (4 * n), (j : ℕ) = (i : ℕ) + 1 → w i ≠ w j)

def u7 (n : ℕ) : Finset (Fin (4 * n) → Fin 4) :=
  (v0 n).filter
    (fun w => ∀ i : Fin (4 * n), ∀ j : Fin 4, j < w i → ∃ i' : Fin (4 * n), i' < i ∧ w i' = j)

lemma q9 (n : ℕ) : a n = (u7 n).card := rfl

lemma s0 {n : ℕ} (π : Equiv.Perm (Fin 4)) {w : Fin (4 * n) → Fin 4}
    (hw : w ∈ v8 n) : (fun i => π (w i)) ∈ v8 n := by
  simp only [v8, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  intro j
  have hfe : (Finset.univ.filter fun i => π (w i) = j) =
      (Finset.univ.filter fun i => w i = π.symm j) := by
    ext i; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [hfe, hw (π.symm j)]

lemma r5 {n : ℕ} (π : Equiv.Perm (Fin 4)) {w : Fin (4 * n) → Fin 4}
    (hw : w ∈ v0 n) : (fun i => π (w i)) ∈ v0 n := by
  simp only [v0, Finset.mem_filter] at hw ⊢
  refine ⟨s0 π hw.1, ?_⟩
  intro i j hij h
  exact hw.2 i j hij (π.injective h)

noncomputable def v7 {n : ℕ} (hn : 1 ≤ n) (w : Fin (4 * n) → Fin 4)
    (hw : w ∈ v8 n) (j : Fin 4) : Fin (4 * n) :=
  (Finset.univ.filter fun i => w i = j).min' (by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hcard := (Finset.mem_filter.mp hw).2 j
    rw [h, Finset.card_empty] at hcard
    omega)

lemma t5 {n : ℕ} (hn : 1 ≤ n) (w : Fin (4 * n) → Fin 4)
    (hw : w ∈ v8 n) (j : Fin 4) : w (v7 hn w hw j) = j := by
  dsimp [v7]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i => w i = j) _)).2

lemma u5 {n : ℕ} (hn : 1 ≤ n) (w : Fin (4 * n) → Fin 4)
    (hw : w ∈ v8 n) {i : Fin (4 * n)} {j : Fin 4} (h : w i = j) :
    v7 hn w hw j ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

lemma u3 {n : ℕ} (hn : 1 ≤ n) (w : Fin (4 * n) → Fin 4)
    (hw : w ∈ v8 n) : Function.Injective (v7 hn w hw) := by
  intro j1 j2 h
  have h1 := t5 hn w hw j1
  have h2 := t5 hn w hw j2
  rw [h] at h1
  exact h1.symm.trans h2

lemma t4 {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin 4)) (w : Fin (4 * n) → Fin 4)
    (hw : w ∈ v8 n) (j : Fin 4) :
    v7 hn (fun i => π (w i)) (s0 π hw) (π j) = v7 hn w hw j := by
  apply le_antisymm
  · exact u5 hn _ _ (by simp [t5 hn w hw j])
  · exact u5 hn _ _ (π.injective (t5 hn (fun i => π (w i)) (s0 π hw) (π j)))

lemma r4 {n : ℕ} (hn : 1 ≤ n) (w : Fin (4 * n) → Fin 4)
    (hw : w ∈ u7 n) :
    StrictMono (v7 hn w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1) := by
  have hbal := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hord := (Finset.mem_filter.mp hw).2
  intro j1 j2 hlt
  have hspec := t5 hn w hbal j2
  obtain ⟨i', hi'lt, hi'eq⟩ := hord (v7 hn w hbal j2) j1 (by rwa [hspec])
  exact lt_of_le_of_lt (u5 hn w hbal hi'eq) hi'lt

lemma q0 {k : ℕ} (σ : Equiv.Perm (Fin k)) (hσ : StrictMono σ) :
    σ = Equiv.refl (Fin k) := by
  have hle : ∀ (f : Fin k → Fin k), StrictMono f → ∀ i : Fin k, i.val ≤ (f i).val := by
    cases k with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ k' =>
      intro f hf i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hlt : (f i.castSucc).val < (f i.succ).val := hf (Fin.castSucc_lt_succ (i := i))
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega
  have hsymm : StrictMono σ.symm := by
    intro a b hab
    by_contra h
    have hba : σ.symm b ≤ σ.symm a := le_of_not_gt h
    have := hσ.monotone hba
    simp only [Equiv.apply_symm_apply] at this
    exact not_le_of_gt hab this
  ext i
  have h1 := hle σ hσ i
  have h2 := hle σ.symm hsymm (σ i)
  simp only [Equiv.symm_apply_apply] at h2
  dsimp; omega

lemma s3 (n : ℕ) (hn : 1 ≤ n) : (v0 n).card = 24 * a n := by
  rw [q9]
  have hcard : Fintype.card {w // w ∈ v0 n} =
      Fintype.card (Equiv.Perm (Fin 4) × {w // w ∈ u7 n}) := by
    refine Fintype.card_congr ?_
    refine Equiv.symm (Equiv.ofBijective
      (fun p : Equiv.Perm (Fin 4) × {w // w ∈ u7 n} =>
        ⟨fun i => p.1 (p.2.1 i), r5 p.1 (Finset.mem_filter.mp p.2.2).1⟩) ?_)
    constructor
    · -- Injective
      intro ⟨π1, ⟨w1, hw1⟩⟩ ⟨π2, ⟨w2, hw2⟩⟩ heq
      have hfun : ∀ i, π1 (w1 i) = π2 (w2 i) := fun i => congrFun (congrArg Subtype.val heq) i
      let σ : Equiv.Perm (Fin 4) := π1.trans π2.symm
      have hσw : ∀ i, σ (w1 i) = w2 i := fun i => by
        dsimp [σ]; rw [hfun i, Equiv.symm_apply_apply]
      have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).1
      have hb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).1
      have hsm1 := r4 hn w1 hw1
      have hsm2 := r4 hn w2 hw2
      have hσ_sm : StrictMono σ := by
        intro j1 j2 hlt
        have hfp : ∀ j, v7 hn w2 hb2 (σ j) = v7 hn w1 hb1 j := fun j => by
          have h1 := t4 hn σ w1 hb1 j
          have hweq : (fun i => σ (w1 i)) = w2 := funext hσw
          subst hweq; exact h1
        have hlt1 : v7 hn w1 hb1 j1 < v7 hn w1 hb1 j2 := hsm1 hlt
        rw [← hfp j1, ← hfp j2] at hlt1
        by_contra h
        exact not_le_of_gt hlt1 (hsm2.monotone (le_of_not_gt h))
      have hσ_id := q0 σ hσ_sm
      have hπ : π1 = π2 := by
        apply Equiv.ext; intro j
        have := Equiv.congr_fun hσ_id j
        dsimp [σ] at this
        exact (Equiv.symm_apply_eq π2).mp this
      subst hπ
      have hw : w1 = w2 := funext fun i => π1.injective (hfun i)
      subst hw; rfl
    · -- Surjective
      intro ⟨w, hw⟩
      have hbal := (Finset.mem_filter.mp hw).1
      let f : Fin 4 → Fin (4 * n) := v7 hn w hbal
      have hfinj : Function.Injective f := u3 hn w hbal
      let rank : Fin 4 → Fin 4 := fun j =>
        ⟨(Finset.univ.filter fun k : Fin 4 => f k < f j).card, by
          have hss : (Finset.univ.filter fun k : Fin 4 => f k < f j) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun h => ?_⟩
            have hj : j ∈ Finset.univ.filter fun k : Fin 4 => f k < f j := by rw [h]; exact Finset.mem_univ j
            exact lt_irrefl _ (Finset.mem_filter.mp hj).2
          simpa using Finset.card_lt_card hss⟩
      have hrank_lt : ∀ j1 j2 : Fin 4, f j1 < f j2 → rank j1 < rank j2 := by
        intro j1 j2 hlt
        change (rank j1).val < (rank j2).val
        dsimp only [rank]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact lt_trans hk hlt
        · have hj1 : j1 ∈ Finset.univ.filter fun k : Fin 4 => f k < f j2 := by simp [hlt]
          rw [← h] at hj1
          exact lt_irrefl _ (Finset.mem_filter.mp hj1).2
      have hrank_inj : Function.Injective rank := by
        intro j1 j2 heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (hfinj h)) with hlt | hgt
        · exact ne_of_lt (hrank_lt j1 j2 hlt) heq
        · exact ne_of_gt (hrank_lt j2 j1 hgt) heq
      let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)
      let w' : Fin (4 * n) → Fin 4 := fun i => τ (w i)
      have hw'_good : w' ∈ v0 n := r5 τ hw
      have hw'_ord : w' ∈ u7 n := by
        refine Finset.mem_filter.mpr ⟨hw'_good, ?_⟩
        intro i j hj
        let k := τ.symm j
        have htk : τ k = j := Equiv.apply_symm_apply τ j
        have hlt_r : rank k < rank (w i) := by
          change τ k < τ (w i); rwa [htk]
        have hfk_lt : f k < f (w i) := by
          by_contra h
          rcases eq_or_lt_of_le (le_of_not_gt h) with heq | hgt
          · rw [hfinj heq] at hlt_r; exact lt_irrefl _ hlt_r
          · exact lt_asymm hlt_r (hrank_lt (w i) k hgt)
        have hle_i : f (w i) ≤ i := u5 hn w hbal rfl
        refine ⟨f k, lt_of_lt_of_le hfk_lt hle_i, ?_⟩
        dsimp [w', f]
        rw [t5 hn w hbal k, htk]
      refine ⟨(τ.symm, ⟨w', hw'_ord⟩), ?_⟩
      apply Subtype.ext; funext i; exact Equiv.symm_apply_apply τ (w i)
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hcard
  norm_num at hcard
  exact hcard

-- Inclusion-exclusion helper
lemma r2 {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ S ∈ A.powerset, (-1 : ℚ) ^ S.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x s hx _ =>
    rw [if_neg (Finset.insert_ne_empty x s), Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hterm : ∀ S ∈ s.powerset, (-1 : ℚ) ^ (insert x S).card = -((-1 : ℚ) ^ S.card) := by
          intro S hS
          have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hxS, pow_succ]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel]
      · intro S1 hS1 S2 hS2 h
        have hx1 : x ∉ S1 := fun h => hx (Finset.mem_powerset.mp hS1 h)
        have hx2 : x ∉ S2 := fun h => hx (Finset.mem_powerset.mp hS2 h)
        have := congrArg (fun T => T.erase x) h
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x S))

def w7 (n : ℕ) (w : Fin (4 * n) → Fin 4) : Finset (Fin (4 * n - 1)) :=
  Finset.univ.filter fun i => w ⟨i.val, by omega⟩ = w ⟨i.val + 1, by omega⟩

lemma q3 {n : ℕ} (w : Fin (4 * n) → Fin 4) :
    w ∈ v0 n ↔ w ∈ v8 n ∧ w7 n w = ∅ := by
  simp only [v0, Finset.mem_filter, w7, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hw, hgood⟩
    exact ⟨hw, fun i => hgood ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ rfl⟩
  · rintro ⟨hw, hbad⟩
    refine ⟨hw, fun i j hij => ?_⟩
    have hjlt : i.val < 4 * n - 1 := by omega
    have hne := @hbad ⟨i.val, hjlt⟩
    have hi : (⟨i.val, by omega⟩ : Fin (4 * n)) = i := Fin.ext rfl
    have hj : (⟨i.val + 1, by omega⟩ : Fin (4 * n)) = j := Fin.ext hij.symm
    rwa [hi, hj] at hne

-- Pure list run-length bijection: u8 and v3
def u8 {α : Type*} : List (α × ℕ) → List α × List Bool
  | [] => ([], [])
  | (_, 0) :: rest => u8 rest
  | (a, 1) :: [] => ([a], [])
  | (a, 1) :: b :: rest =>
      let p := u8 (b :: rest)
      (a :: p.1, false :: p.2)
  | (a, m + 2) :: rest =>
      let p := u8 ((a, m + 1) :: rest)
      (a :: p.1, true :: p.2)

def v3 {α : Type*} : List α → List Bool → List (α × ℕ)
  | [], _ => []
  | [a], _ => [(a, 1)]
  | a :: b :: rest, true :: bs =>
      match v3 (b :: rest) bs with
      | (c, m) :: t => (c, m + 1) :: t
      | [] => [(a, 1)]
  | a :: b :: rest, false :: bs => (a, 1) :: v3 (b :: rest) bs
  | a :: _ :: _, [] => [(a, 1)]

def u9 {α : Type*} : List α → List Bool → Prop
  | [], [] => True
  | [_], [] => True
  | a :: b :: rest, true :: bs => a = b ∧ u9 (b :: rest) bs
  | a :: b :: rest, false :: bs => u9 (b :: rest) bs
  | _, _ => False

lemma r6 {α : Type*} (a : α) : u8 [(a, 1)] = ([a], []) := by
  rw [u8]

lemma r3 {α : Type*} (a : α) (b : α × ℕ) (t : List (α × ℕ)) :
    u8 ((a, 1) :: b :: t) = (a :: (u8 (b :: t)).1, false :: (u8 (b :: t)).2) := by
  rw [u8]

lemma r7 {α : Type*} (a : α) (m : ℕ) (rest : List (α × ℕ)) :
    u8 ((a, m + 2) :: rest) =
      (a :: (u8 ((a, m + 1) :: rest)).1, true :: (u8 ((a, m + 1) :: rest)).2) := by
  rw [u8]

lemma r9 {α : Type*} (a : α) (m : ℕ) (rest : List (α × ℕ)) :
    ∃ ws bs, u8 ((a, m + 1) :: rest) = (a :: ws, bs) := by
  cases m with
  | zero =>
    cases rest with
    | nil => exact ⟨[], [], r6 a⟩
    | cons b t => exact ⟨(u8 (b :: t)).1, false :: (u8 (b :: t)).2, r3 a b t⟩
  | succ m =>
    exact ⟨(u8 ((a, m + 1) :: rest)).1, true :: (u8 ((a, m + 1) :: rest)).2, r7 a m rest⟩

lemma s7 {α : Type*} [DecidableEq α] :
    ∀ (L : List (α × ℕ)), L ≠ [] → (∀ p ∈ L, 1 ≤ p.2) →
      (u8 L).1.length = (L.map Prod.snd).sum ∧
      (u8 L).2.length + 1 = (u8 L).1.length ∧
      (u8 L).2.count true + L.length = (u8 L).1.length ∧
      (∀ x : α, (u8 L).1.count x = ((L.filter fun p => p.1 == x).map Prod.snd).sum) ∧
      u9 (u8 L).1 (u8 L).2 ∧
      v3 (u8 L).1 (u8 L).2 = L := by
  intro L
  induction hN : (L.map Prod.snd).sum generalizing L with
  | zero =>
    intro hne hpos
    cases L with
    | nil => exact absurd rfl hne
    | cons p t =>
      have hp := hpos p (by simp)
      simp at hN; omega
  | succ N ih =>
    intro hne hpos
    cases L with
    | nil => exact absurd rfl hne
    | cons p t =>
      rcases p with ⟨a, m⟩
      have hm : 1 ≤ m := hpos (a, m) (by simp)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      cases m' with
      | zero =>
        cases t with
        | nil =>
          have hN0 : N = 0 := by simp at hN; omega
          subst hN0
          rw [show (0 : ℕ) + 1 = 1 from rfl, r6]
          refine ⟨rfl, rfl, rfl, ?_, trivial, rfl⟩
          intro x
          by_cases hax : a = x
          · subst hax; simp
          · simp [hax, beq_false_of_ne hax]
        | cons b t' =>
          have htpos : ∀ q ∈ b :: t', 1 ≤ q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
          have hsum : ((b :: t').map Prod.snd).sum = N := by
            simp only [List.map_cons, List.sum_cons] at hN ⊢; omega
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (b :: t') hsum (List.cons_ne_nil _ _) htpos
          rcases b with ⟨b0, bm⟩
          have hbm : 1 ≤ bm := htpos (b0, bm) (by simp)
          obtain ⟨bm', rfl⟩ : ∃ bm', bm = bm' + 1 := ⟨bm - 1, by omega⟩
          obtain ⟨ws, bs, hexp⟩ := r9 b0 bm' t'
          rw [hexp] at h1 h2 h3 h4 h5 h6
          have hexp2 : u8 ((a, 0 + 1) :: (b0, bm' + 1) :: t') = (a :: b0 :: ws, false :: bs) := by
            rw [show (0 : ℕ) + 1 = 1 from rfl, r3, hexp]
          rw [hexp2]
          simp only [List.length_cons, List.map_cons, List.sum_cons, List.count_cons,
            u9, v3] at h1 h2 h3 h4 h5 h6 ⊢
          refine ⟨by omega, by omega, by simp; omega, ?_, h5, by rw [h6]⟩
          intro x
          have hx := h4 x
          by_cases hax : a = x
          · subst hax
            rw [List.filter_cons]
            simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ← hx]; omega
          · rw [List.filter_cons]
            simp only [beq_false_of_ne hax, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact hx
      | succ m'' =>
        have hpos' : ∀ q ∈ (a, m'' + 1) :: t, 1 ≤ q.2 := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · omega
          · exact hpos q (List.mem_cons_of_mem _ hqt)
        have hsum : (((a, m'' + 1) :: t).map Prod.snd).sum = N := by
          simp only [List.map_cons, List.sum_cons] at hN ⊢; omega
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih ((a, m'' + 1) :: t) hsum (List.cons_ne_nil _ _) hpos'
        obtain ⟨ws, bs, hexp⟩ := r9 a m'' t
        rw [hexp] at h1 h2 h3 h4 h5 h6
        have hexp2 : u8 ((a, m'' + 1 + 1) :: t) = (a :: a :: ws, true :: bs) := by
          rw [r7, hexp]
        rw [hexp2]
        simp only [List.length_cons, List.count_cons,
          u9, v3] at h1 h2 h3 h4 h5 h6 ⊢
        refine ⟨by omega, by omega, by simp; omega, ?_, ⟨trivial, h5⟩, by rw [h6]⟩
        intro x
        have hx := h4 x
        by_cases hax : a = x
        · subst hax; simp at hx ⊢; omega
        · simp [beq_false_of_ne hax] at hx ⊢; exact hx

lemma t0 {α : Type*} :
    ∀ (ws : List α) (bs : List Bool), ws ≠ [] → u9 ws bs →
      v3 ws bs ≠ [] ∧
      (∀ p ∈ v3 ws bs, 1 ≤ p.2) ∧
      u8 (v3 ws bs) = (ws, bs) := by
  intro ws
  induction ws with
  | nil => intro bs hne _; exact absurd rfl hne
  | cons a rest ih =>
    intro bs _ hvg
    cases rest with
    | nil =>
      cases bs with
      | nil => exact ⟨List.cons_ne_nil _ _, by simp [v3], r6 a⟩
      | cons _ _ => exact False.elim hvg
    | cons b t =>
      cases bs with
      | nil => exact False.elim hvg
      | cons g bs' =>
        cases g with
        | false =>
          dsimp [u9] at hvg
          obtain ⟨hne', hpos', hexp'⟩ := ih bs' (List.cons_ne_nil _ _) hvg
          cases hsr : v3 (b :: t) bs' with
          | nil => exact absurd hsr hne'
          | cons hd tl =>
            rw [hsr] at hexp' hpos'
            refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · intro p hp
              simp only [v3, hsr] at hp
              rcases List.mem_cons.mp hp with rfl | hpt
              · omega
              · exact hpos' p hpt
            · simp only [v3, hsr]
              rw [r3, hexp']
        | true =>
          rcases hvg with ⟨rfl, hvg'⟩
          obtain ⟨hne', hpos', hexp'⟩ := ih bs' (List.cons_ne_nil _ _) hvg'
          cases hsr : v3 (a :: t) bs' with
          | nil => exact absurd hsr hne'
          | cons hd tl =>
            rw [hsr] at hexp' hpos'
            rcases hd with ⟨c, m⟩
            have hm : 1 ≤ m := hpos' (c, m) (by simp)
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have hc : c = a := by
              obtain ⟨ws0, bs0, hhd⟩ := r9 c m' tl
              rw [hhd] at hexp'
              exact (List.cons.inj (Prod.mk.inj hexp').1).1
            subst hc
            have hsr2 : v3 (c :: c :: t) (true :: bs') = (c, m' + 2) :: tl := by
              simp only [v3, hsr]
            rw [hsr2]
            refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hpt
              · omega
              · exact hpos' p (List.mem_cons_of_mem _ hpt)
            · rw [r7, hexp']

-- Merge/unmerge runs into (color skeleton, per-color length lists)
def v2 : List (Fin 4) → (Fin 4 → List ℕ) → List (Fin 4 × ℕ)
  | [], _ => []
  | j :: js, f =>
      match f j with
      | m :: ms => (j, m) :: v2 js (Function.update f j ms)
      | [] => []

lemma s1 (L : List (Fin 4 × ℕ)) :
    v2 (L.map Prod.fst) (fun j => (L.filter fun p => p.1 == j).map Prod.snd) = L := by
  induction L with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨j, m⟩
    have hfilt : (((j, m) :: t).filter fun q => q.1 == j).map Prod.snd =
        m :: ((t.filter fun q => q.1 == j).map Prod.snd) := by simp
    have hupd : Function.update (fun x => (((j, m) :: t).filter fun q => q.1 == x).map Prod.snd)
        j ((t.filter fun q => q.1 == j).map Prod.snd) =
        fun x => (t.filter fun q => q.1 == x).map Prod.snd := by
      funext x
      by_cases hxj : x = j
      · subst hxj; simp
      · simp [Function.update_of_ne hxj, beq_false_of_ne (Ne.symm hxj)]
    simp only [List.map_cons, v2, hfilt, hupd, ih]

lemma s2 :
    ∀ (js : List (Fin 4)) (f : Fin 4 → List ℕ), (∀ j : Fin 4, (f j).length = js.count j) →
      (v2 js f).map Prod.fst = js ∧
      (∀ j : Fin 4, ((v2 js f).filter fun p => p.1 == j).map Prod.snd = f j) := by
  intro js
  induction js with
  | nil =>
    intro f hf
    refine ⟨rfl, fun j => ?_⟩
    have h0 := hf j
    simp at h0
    exact h0.symm
  | cons c0 js ih =>
    intro f hf
    have hfa : (f c0).length = js.count c0 + 1 := by
      have := hf c0; simp at this; omega
    cases hfj : f c0 with
    | nil => rw [hfj] at hfa; simp at hfa
    | cons m ms =>
      have hf' : ∀ j : Fin 4, (Function.update f c0 ms j).length = js.count j := by
        intro j
        by_cases hja : j = c0
        · subst hja; simp only [Function.update_self]; rw [hfj] at hfa; simp at hfa; omega
        · simp only [Function.update_of_ne hja]
          have := hf j
          simp [List.count_cons, beq_false_of_ne (Ne.symm hja)] at this
          exact this
      obtain ⟨h1, h2⟩ := ih (Function.update f c0 ms) hf'
      simp only [v2, hfj, List.map_cons, h1, true_and]
      intro j
      by_cases hja : j = c0
      · subst hja
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons]
        rw [h2 j, Function.update_self, hfj]
      · simp only [List.filter_cons, beq_false_of_ne (Ne.symm hja), Bool.false_eq_true, ↓reduceIte]
        rw [h2 j, Function.update_of_ne hja]

-- =========================================================================
-- Counting skeletons and positive compositions
-- =========================================================================

def v6 (K : ℕ) (k : Fin 4 → ℕ) : Finset (Fin K → Fin 4) :=
  Finset.univ.filter fun c => ∀ j : Fin 4, (Finset.univ.filter fun t => c t = j).card = k j

lemma t6 : ∀ (K : ℕ) (k : Fin 4 → ℕ), (∑ j : Fin 4, k j) = K →
    (∏ j : Fin 4, (k j).factorial) * (v6 K k).card = K.factorial := by
  intro K
  induction K with
  | zero =>
    intro k hk
    have hk0 : ∀ j : Fin 4, k j = 0 := by
      intro j
      have hle : k j ≤ ∑ i : Fin 4, k i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hcard : (v6 0 k).card = 1 := by
      have : v6 0 k = Finset.univ := by
        ext c; simp [v6, hk0]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    simp [hk0, hcard]
  | succ K ih =>
    intro k hk
    have hpart : (v6 (K + 1) k).card =
        ∑ j : Fin 4, ((v6 (K + 1) k).filter fun c => c 0 = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext c; simp
      · intro j1 _ j2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
    have hfiber : ∀ j : Fin 4,
        (∏ i : Fin 4, (k i).factorial) * ((v6 (K + 1) k).filter fun c => c 0 = j).card =
        k j * K.factorial := by
      intro j
      by_cases hkj : k j = 0
      · have hempty : ((v6 (K + 1) k).filter fun c => c 0 = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c hc h0
          have hcj := (Finset.mem_filter.mp hc).2 j
          have hpos : 0 < (Finset.univ.filter fun t : Fin (K + 1) => c t = j).card :=
            Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩⟩
          omega
        rw [hempty, Finset.card_empty, hkj]; ring
      · let k' : Fin 4 → ℕ := Function.update k j (k j - 1)
        have hsum' : (∑ i : Fin 4, k' i) = K := by
          have h1 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)
          have h2 := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ j)
          have heq : ∑ i ∈ Finset.univ.erase j, k' i = ∑ i ∈ Finset.univ.erase j, k i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          have hkj' : k' j = k j - 1 := Function.update_self j _ k
          omega
        have hbij : ((v6 (K + 1) k).filter fun c => c 0 = j).card = (v6 K k').card := by
          refine Finset.card_bij (fun c _ => fun t : Fin K => c t.succ) ?_ ?_ ?_
          · intro c hc
            simp only [Finset.mem_filter, v6, Finset.mem_univ, true_and] at hc ⊢
            rcases hc with ⟨hc_bal, hc0⟩
            intro i
            have hsplit : (Finset.univ.filter fun t : Fin (K + 1) => c t = i).card =
                (if c 0 = i then 1 else 0) + (Finset.univ.filter fun t : Fin K => c t.succ = i).card := by
              rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
            rw [hc_bal i, hc0] at hsplit
            by_cases hij : i = j
            · subst hij; simp only [k', Function.update_self]; simp at hsplit; omega
            · simp only [k', Function.update_of_ne hij]
              simp [Ne.symm hij] at hsplit; omega
          · intro c1 hc1 c2 hc2 heq
            have h01 := (Finset.mem_filter.mp hc1).2
            have h02 := (Finset.mem_filter.mp hc2).2
            funext t
            cases t using Fin.cases with
            | zero => exact h01.trans h02.symm
            | succ t' => exact congrFun heq t'
          · intro c' hc'
            refine ⟨Fin.cons j c', ?_, by funext t; simp⟩
            simp only [Finset.mem_filter, v6, Finset.mem_univ, true_and] at hc' ⊢
            refine ⟨fun i => ?_, rfl⟩
            rw [Finset.card_filter, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [← Finset.card_filter, hc' i]
            by_cases hij : i = j
            · subst hij; simp only [k', Function.update_self, ↓reduceIte]; omega
            · simp only [k', Function.update_of_ne hij, Ne.symm hij, ↓reduceIte, zero_add]
        have hprod : (∏ i : Fin 4, (k i).factorial) = k j * (∏ i : Fin 4, (k' i).factorial) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => (k i).factorial) (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ (fun i => (k' i).factorial) (Finset.mem_univ j)]
          have heq : ∏ i ∈ Finset.univ.erase j, (k i).factorial =
              ∏ i ∈ Finset.univ.erase j, (k' i).factorial := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [show k' i = k i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
          rw [heq, show k' j = k j - 1 from Function.update_self j _ k]
          have hfac : (k j).factorial = k j * (k j - 1).factorial := by
            conv_lhs => rw [show k j = (k j - 1) + 1 by omega]
            rw [Nat.factorial_succ]; congr 1; omega
          rw [hfac, mul_assoc]
        rw [hbij, hprod, mul_assoc, ih k' hsum']
    rw [hpart, Finset.mul_sum]
    have hsum_f : ∑ j : Fin 4, (∏ i : Fin 4, (k i).factorial) * ((v6 (K + 1) k).filter fun c => c 0 = j).card =
        ∑ j : Fin 4, k j * K.factorial := Finset.sum_congr rfl (fun j _ => hfiber j)
    rw [hsum_f, ← Finset.sum_mul, hk, Nat.factorial_succ]

def w3 (k n : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  Finset.univ.filter fun f => (∀ t : Fin k, 1 ≤ (f t).val) ∧ (∑ t : Fin k, (f t).val) = n

lemma u2 : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
    (w3 k n).card = (n - 1).choose (k - 1) := by
  intro n
  induction n with
  | zero => intro _ h0; omega
  | succ n ih =>
    intro k _ hk
    cases n with
    | zero =>
      -- n + 1 = 1
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          have h1 : w3 1 1 = {fun _ => ⟨1, by omega⟩} := by
            ext f
            simp only [w3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.sum_univ_one]
            constructor
            · rintro ⟨_, hsum⟩; funext t; fin_cases t; exact Fin.ext hsum
            · rintro rfl; exact ⟨fun _ => le_rfl, rfl⟩
          rw [h1, Finset.card_singleton]; rfl
        | succ k'' =>
          have h0 : w3 (k'' + 2) 1 = ∅ := by
            dsimp [w3]
            rw [Finset.filter_eq_empty_iff]
            intro f _ ⟨hpos, hsum⟩
            have hge : k'' + 2 ≤ ∑ t : Fin (k'' + 2), (f t).val := by
              calc k'' + 2 = ∑ _t : Fin (k'' + 2), 1 := by simp
                _ ≤ ∑ t : Fin (k'' + 2), (f t).val := Finset.sum_le_sum fun t _ => hpos t
            omega
          rw [h0, Finset.card_empty]
          simp [Nat.choose_eq_zero_of_lt (show 0 < k'' + 1 by omega)]
    | succ n' =>
      -- n + 1 = n' + 2 >= 2
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          have h1 : w3 1 (n' + 2) = {fun _ => ⟨n' + 2, by omega⟩} := by
            ext f
            simp only [w3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.sum_univ_one]
            constructor
            · rintro ⟨_, hsum⟩; funext t; fin_cases t; exact Fin.ext hsum
            · rintro rfl; exact ⟨fun _ => by omega, rfl⟩
          rw [h1, Finset.card_singleton]; simp
        | succ k'' =>
          -- Split w3 (k'' + 2) (n' + 2) by (f 0).val = 1 vs (f 0).val >= 2
          let A := (w3 (k'' + 2) (n' + 2)).filter fun f => (f 0).val = 1
          let B := (w3 (k'' + 2) (n' + 2)).filter fun f => 2 ≤ (f 0).val
          have hpart : (w3 (k'' + 2) (n' + 2)).card = A.card + B.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext f
              simp only [A, B, Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hf
                have hpos := (Finset.mem_filter.mp hf).2.1 0
                by_cases h1 : (f 0).val = 1
                · left; exact ⟨hf, h1⟩
                · right; exact ⟨hf, by omega⟩
              · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
            · rw [Finset.disjoint_left]
              intro f hf1 hf2
              have h1 := (Finset.mem_filter.mp hf1).2
              have h2 := (Finset.mem_filter.mp hf2).2
              omega
          have hA : A.card = (w3 (k'' + 1) (n' + 1)).card := by
            refine Finset.card_bij
              (fun f hf => fun t : Fin (k'' + 1) =>
                ⟨(f t.succ).val, by
                  have hbal := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                  have h0 := (Finset.mem_filter.mp hf).2
                  have hsum := hbal.2
                  rw [Fin.sum_univ_succ] at hsum
                  have hle : (f t.succ).val ≤ ∑ s : Fin (k'' + 1), (f s.succ).val :=
                    Finset.single_le_sum (f := fun s : Fin (k'' + 1) => (f s.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                  omega⟩) ?_ ?_ ?_
            · intro f hf
              simp only [A, w3, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              rcases hf with ⟨⟨hpos, hsum⟩, h0⟩
              rw [Fin.sum_univ_succ, h0] at hsum
              exact ⟨fun t => hpos t.succ, by omega⟩
            · intro f1 hf1 f2 hf2 heq
              have h01 := (Finset.mem_filter.mp hf1).2
              have h02 := (Finset.mem_filter.mp hf2).2
              funext t
              cases t using Fin.cases with
              | zero => exact Fin.ext (h01.trans h02.symm)
              | succ t' =>
                have hv := congrArg Fin.val (congrFun heq t')
                exact Fin.ext hv
            · intro g hg
              simp only [w3, Finset.mem_filter, Finset.mem_univ, true_and] at hg
              refine ⟨Fin.cons ⟨1, by omega⟩ (fun t => ⟨(g t).val, by omega⟩), ?_, ?_⟩
              · simp only [A, w3, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨⟨?_, ?_⟩, rfl⟩
                · intro t; cases t using Fin.cases with
                  | zero => exact le_rfl
                  | succ t' => exact hg.1 t'
                · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
              · funext t; apply Fin.ext; rfl
          have hB : B.card = (w3 (k'' + 2) (n' + 1)).card := by
            refine Finset.card_bij
              (fun f hf => Fin.cons
                ⟨(f 0).val - 1, by
                  have hbal := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                  have hsum := hbal.2
                  rw [Fin.sum_univ_succ] at hsum
                  have hge : 1 ≤ ∑ s : Fin (k'' + 1), (f s.succ).val := by
                    calc 1 ≤ (f (0 : Fin (k'' + 1)).succ).val := hbal.1 _
                      _ ≤ ∑ s : Fin (k'' + 1), (f s.succ).val :=
                        Finset.single_le_sum (f := fun s : Fin (k'' + 1) => (f s.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k'' + 1)))
                  omega⟩
                (fun t : Fin (k'' + 1) =>
                  ⟨(f t.succ).val, by
                    have hbal := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                    have h0 := (Finset.mem_filter.mp hf).2
                    have hsum := hbal.2
                    rw [Fin.sum_univ_succ] at hsum
                    have hle : (f t.succ).val ≤ ∑ s : Fin (k'' + 1), (f s.succ).val :=
                      Finset.single_le_sum (f := fun s : Fin (k'' + 1) => (f s.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                    omega⟩)) ?_ ?_ ?_
            · intro f hf
              simp only [B, w3, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              rcases hf with ⟨⟨hpos, hsum⟩, h0⟩
              refine ⟨?_, ?_⟩
              · intro t; cases t using Fin.cases with
                | zero => simp; omega
                | succ t' => simp; exact hpos t'.succ
              · rw [Fin.sum_univ_succ] at hsum ⊢
                simp only [Fin.cons_zero, Fin.cons_succ]; omega
            · intro f1 hf1 f2 hf2 heq
              have h01 := (Finset.mem_filter.mp hf1).2
              have h02 := (Finset.mem_filter.mp hf2).2
              funext t
              cases t using Fin.cases with
              | zero =>
                have hv := congrArg Fin.val (congrFun heq 0)
                simp at hv; exact Fin.ext (by omega)
              | succ t' =>
                have hv := congrArg Fin.val (congrFun heq t'.succ)
                simp at hv; exact Fin.ext hv
            · intro g hg
              simp only [w3, Finset.mem_filter, Finset.mem_univ, true_and] at hg
              refine ⟨Fin.cons ⟨(g 0).val + 1, by omega⟩ (fun t => ⟨(g t.succ).val, by omega⟩), ?_, ?_⟩
              · simp only [B, w3, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro t; cases t using Fin.cases with
                  | zero => simp
                  | succ t' => simp; exact hg.1 t'.succ
                · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
                  have := hg.2; rw [Fin.sum_univ_succ] at this; omega
                · have := hg.1 0; simp; omega
              · funext t
                cases t using Fin.cases with
                | zero => apply Fin.ext; simp
                | succ t' => apply Fin.ext; simp
          rw [hpart, hA, hB, ih (k'' + 1) (by omega) (by omega), ih (k'' + 2) (by omega) (by omega)]
          simp only [show n' + 2 - 1 = n' + 1 by omega, show n' + 1 - 1 = n' by omega,
            show k'' + 2 - 1 = k'' + 1 by omega, show k'' + 1 - 1 = k'' by omega]
          rw [Nat.choose_succ_succ]

-- =========================================================================
-- Connecting (w, S) pairs to (v6, w3) and Phi (L n ^ 4)
-- =========================================================================

lemma s8 {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (w : Fin m → α) (x : α),
      (List.ofFn w).count x = (Finset.univ.filter fun i => w i = x).card := by
  intro m
  induction m with
  | zero => intro w x; simp
  | succ m ih =>
    intro w x
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, ih]
    by_cases h : w 0 = x
    · simp [h]; omega
    · simp [h, beq_false_of_ne h]

lemma t7 : ∀ {m : ℕ} (f : Fin m → ℕ),
    (List.ofFn f).sum = ∑ i : Fin m, f i := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

lemma q6 {α : Type*} :
    ∀ (ws : List α) (bs : List Bool) (hlen : bs.length + 1 = ws.length),
      (u9 ws bs ↔
        ∀ (i : ℕ) (hi : i < bs.length), bs[i] = true → ws[i]'(by omega) = ws[i + 1]'(by omega)) := by
  intro ws
  induction ws with
  | nil => intro bs h; simp at h
  | cons a rest ih =>
    intro bs hlen
    cases rest with
    | nil =>
      cases bs with
      | nil => simp [u9]
      | cons _ _ => simp at hlen
    | cons b t =>
      cases bs with
      | nil => simp at hlen
      | cons g bs' =>
        have hlen' : bs'.length + 1 = (b :: t).length := by simp at hlen ⊢; omega
        have ih' := ih bs' hlen'
        cases g with
        | false =>
          dsimp [u9]
          rw [ih']
          constructor
          · intro h i hi hbi
            cases i with
            | zero => simp at hbi
            | succ i' => exact h i' (by simp at hi; omega) hbi
          · intro h i hi hbi
            exact h (i + 1) (by simp; omega) hbi
        | true =>
          dsimp [u9]
          rw [ih']
          constructor
          · rintro ⟨hab, h⟩ i hi hbi
            cases i with
            | zero => exact hab
            | succ i' => exact h i' (by simp at hi; omega) hbi
          · intro h
            refine ⟨h 0 (by simp) rfl, fun i hi hbi => h (i + 1) (by simp; omega) hbi⟩

lemma r0 {n : ℕ} (hn : 1 ≤ n) (w : Fin (4 * n) → Fin 4)
    (S : Finset (Fin (4 * n - 1))) :
    S ⊆ w7 n w ↔ u9 (List.ofFn w) (List.ofFn fun i : Fin (4 * n - 1) => decide (i ∈ S)) := by
  rw [q6 _ _ (by simp; omega)]
  constructor
  · intro hsub i hi hbi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, decide_eq_true_eq] at hbi ⊢
    have hmem := hsub hbi
    exact (Finset.mem_filter.mp hmem).2
  · intro h i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    have h1 := h i.val (by simp) (by simp [hi])
    simpa [List.getElem_ofFn] using h1

lemma q4 (L : List (Fin 4 × ℕ)) :
    L.length = ∑ j : Fin 4, (L.filter fun p => p.1 == j).length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨a, m⟩
    rw [List.length_cons, ih, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases a <;> simp <;> ring

lemma q7 (L : List (Fin 4 × ℕ)) :
    (L.map Prod.snd).sum = ∑ j : Fin 4, ((L.filter fun p => p.1 == j).map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨a, m⟩
    rw [List.map_cons, List.sum_cons, ih, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases a <;> simp <;> ring

def Box (n : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc 1 n

def w9 (n : ℕ) : Finset (Σ _ : Fin (4 * n) → Fin 4, Finset (Fin (4 * n - 1))) :=
  (v8 n).sigma fun w => (w7 n w).powerset

def w8 (n : ℕ) (w : Fin (4 * n) → Fin 4) (S : Finset (Fin (4 * n - 1))) : List (Fin 4 × ℕ) :=
  v3 (List.ofFn w) (List.ofFn fun i : Fin (4 * n - 1) => decide (i ∈ S))

def v4 (n : ℕ) (p : Σ _ : Fin (4 * n) → Fin 4, Finset (Fin (4 * n - 1))) : Fin 4 → ℕ :=
  fun j => ((w8 n p.1 p.2).filter fun q => q.1 == j).length

lemma q5 {n : ℕ} (hn : 1 ≤ n)
    {p : Σ _ : Fin (4 * n) → Fin 4, Finset (Fin (4 * n - 1))} (hp : p ∈ w9 n) :
    v4 n p ∈ Box n ∧
    p.2.card + (∑ j : Fin 4, v4 n p j) = 4 * n ∧
    (w8 n p.1 p.2) ≠ [] ∧
    (∀ q ∈ w8 n p.1 p.2, 1 ≤ q.2) ∧
    u8 (w8 n p.1 p.2) = (List.ofFn p.1, List.ofFn fun i : Fin (4 * n - 1) => decide (i ∈ p.2)) := by
  rcases p with ⟨w, S⟩
  simp only [w9, Finset.mem_sigma, Finset.mem_powerset] at hp
  rcases hp with ⟨hw, hS⟩
  have hvg : u9 (List.ofFn w) (List.ofFn fun i : Fin (4 * n - 1) => decide (i ∈ S)) :=
    (r0 hn w S).mp hS
  have hne_ws : List.ofFn w ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨hne_L, hpos_L, hexp_L⟩ := t0 _ _ hne_ws hvg
  have hexp_L' : u8 (w8 n w S) = (List.ofFn w, List.ofFn fun i : Fin (4 * n - 1) => decide (i ∈ S)) := hexp_L
  obtain ⟨hlen1, _, hcnt_true, hcnt_x, _, _⟩ := s7 (w8 n w S) hne_L hpos_L
  rw [hexp_L'] at hlen1 hcnt_true hcnt_x
  dsimp only at hlen1 hcnt_true hcnt_x
  have hS_card : (List.ofFn fun i : Fin (4 * n - 1) => decide (i ∈ S)).count true = S.card := by
    rw [s8]
    congr 1; ext i; simp
  have hL_len : (w8 n w S).length = ∑ j : Fin 4, v4 n ⟨w, S⟩ j :=
    q4 (w8 n w S)
  have hbox : v4 n ⟨w, S⟩ ∈ Box n := by
    simp only [Box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have hsum_j : (((w8 n w S).filter fun q => q.1 == j).map Prod.snd).sum = n := by
      have hx := hcnt_x j
      rw [s8] at hx
      have hbal := (Finset.mem_filter.mp hw).2 j
      omega
    have hle_sum : ∀ L : List (Fin 4 × ℕ), (∀ q ∈ L, 1 ≤ q.2) → L.length ≤ (L.map Prod.snd).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons q t ih =>
        have hq := hL q (by simp)
        have iht := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
        simp; omega
    have hpos_f : ∀ q ∈ (w8 n w S).filter fun q => q.1 == j, 1 ≤ q.2 := fun q hq =>
      hpos_L q (List.mem_filter.mp hq).1
    have hle := hle_sum _ hpos_f
    have hge1 : 1 ≤ v4 n ⟨w, S⟩ j := by
      by_contra h0
      have heq0 : ((w8 n w S).filter fun q => q.1 == j).length = 0 := by dsimp [v4] at h0; omega
      rw [List.length_eq_zero_iff] at heq0
      rw [heq0] at hsum_j; simp at hsum_j; omega
    exact ⟨hge1, by dsimp [v4]; omega⟩
  refine ⟨hbox, ?_, hne_L, hpos_L, hexp_L⟩
  rw [hS_card, hL_len, List.length_ofFn] at hcnt_true
  exact hcnt_true

lemma s5 {n : ℕ} (hn : 1 ≤ n) (k : Fin 4 → ℕ) (hk : k ∈ Box n) :
    ((w9 n).filter fun p => v4 n p = k).card =
      (v6 (∑ j : Fin 4, k j) k).card * ∏ j : Fin 4, (w3 (k j) n).card := by
  have hkle : ∀ j : Fin 4, 1 ≤ k j ∧ k j ≤ n := fun j =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk j)
  -- Express RHS as card of Sigma/Prod type
  have hRHS : (v6 (∑ j : Fin 4, k j) k).card * ∏ j : Fin 4, (w3 (k j) n).card =
      Fintype.card ({c // c ∈ v6 (∑ j : Fin 4, k j) k} × ∀ j : Fin 4, {f // f ∈ w3 (k j) n}) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi]
    simp [Fintype.card_coe]
  rw [hRHS, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  -- Forward map: p -> (skel, lens)
  let toFun : {p // p ∈ (w9 n).filter fun p => v4 n p = k} →
      {c // c ∈ v6 (∑ j : Fin 4, k j) k} × ∀ j : Fin 4, {f // f ∈ w3 (k j) n} := fun ⟨p, hp⟩ =>
    let hpP := (Finset.mem_filter.mp hp).1
    let hpk : v4 n p = k := (Finset.mem_filter.mp hp).2
    let L := w8 n p.1 p.2
    have hprops := q5 hn hpP
    have hLlen : L.length = ∑ j : Fin 4, k j := by
      have := q4 L
      simpa [L, v4, ← hpk] using this
    let c : Fin (∑ j : Fin 4, k j) → Fin 4 := fun t => (L[t.val]'(by omega)).1
    have hc_mem : c ∈ v6 (∑ j : Fin 4, k j) k := by
      simp only [v6, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      have hof : List.ofFn c = L.map Prod.fst := by
        apply List.ext_getElem (by simp [hLlen])
        intro i hi1 hi2
        simp [c]
      rw [← s8, hof]
      have hcnt_map : (L.map Prod.fst).count j = (L.filter fun q => q.1 == j).length := by
        clear hof
        induction L with
        | nil => simp
        | cons q t ih =>
          rcases q with ⟨a, m⟩
          by_cases haj : a = j
          · subst haj; simp [ih]
          · simp [haj, beq_false_of_ne haj, ih]
      rw [hcnt_map]
      exact congrFun hpk j
    let f : ∀ j : Fin 4, {g // g ∈ w3 (k j) n} := fun j =>
      let Lj := (L.filter fun q => q.1 == j).map Prod.snd
      have hLj_len : Lj.length = k j := by
        simpa [Lj, L, v4] using congrFun hpk j
      have hLj_sum : Lj.sum = n := by
        obtain ⟨_, _, _, hcnt_x, _, _⟩ := s7 L hprops.2.2.1 hprops.2.2.2.1
        rw [hprops.2.2.2.2] at hcnt_x
        dsimp only at hcnt_x
        have hx := hcnt_x j
        rw [s8] at hx
        have hbal := (Finset.mem_filter.mp (Finset.mem_sigma.mp hpP).1).2 j
        dsimp [Lj]; omega
      have hLj_pos : ∀ m ∈ Lj, 1 ≤ m := by
        intro m hm
        rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
        exact hprops.2.2.2.1 q (List.mem_filter.mp hq).1
      let g : Fin (k j) → Fin (n + 1) := fun t =>
        ⟨Lj[t.val]'(by omega), by
          have hmem : Lj[t.val]'(by omega) ∈ Lj := List.getElem_mem _
          have hle : Lj[t.val]'(by omega) ≤ Lj.sum := List.le_sum_of_mem hmem
          omega⟩
      have hg_mem : g ∈ w3 (k j) n := by
        simp only [w3, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun t => hLj_pos _ (List.getElem_mem _), ?_⟩
        have hof : List.ofFn (fun t => (g t).val) = Lj := by
          apply List.ext_getElem (by simp [hLj_len])
          intro i _ _; simp [g]
        rw [← t7, hof, hLj_sum]
      ⟨g, hg_mem⟩
    (⟨c, hc_mem⟩, f)
  -- Inverse map: (c, f) -> p
  let invFun : ({c // c ∈ v6 (∑ j : Fin 4, k j) k} × ∀ j : Fin 4, {f // f ∈ w3 (k j) n}) →
      {p // p ∈ (w9 n).filter fun p => v4 n p = k} := fun ⟨⟨c, hc⟩, f⟩ =>
    let js : List (Fin 4) := List.ofFn c
    let fl : Fin 4 → List ℕ := fun j => List.ofFn fun t => ((f j).1 t).val
    have hfl_len : ∀ j : Fin 4, (fl j).length = js.count j := fun j => by
      dsimp [fl, js]
      rw [List.length_ofFn, s8]
      exact ((Finset.mem_filter.mp hc).2 j).symm
    let L : List (Fin 4 × ℕ) := v2 js fl
    have hunm := s2 js fl hfl_len
    have hL_pos : ∀ q ∈ L, 1 ≤ q.2 := by
      intro q hq
      have hmem : q.2 ∈ ((L.filter fun r => r.1 == q.1).map Prod.snd) :=
        List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, beq_self_eq_true _⟩, rfl⟩
      rw [hunm.2 q.1] at hmem
      rcases List.mem_ofFn.mp hmem with ⟨t, ht⟩
      rw [← ht]
      exact (Finset.mem_filter.mp (f q.1).2).2.1 t
    have hL_sum_j : ∀ j : Fin 4, ((L.filter fun r => r.1 == j).map Prod.snd).sum = n := by
      intro j
      rw [hunm.2 j]
      dsimp [fl]
      rw [t7]
      exact (Finset.mem_filter.mp (f j).2).2.2
    have hL_sum : (L.map Prod.snd).sum = 4 * n := by
      rw [q7]
      simp [hL_sum_j]
    have hL_ne : L ≠ [] := by
      intro h0; rw [h0] at hL_sum; simp at hL_sum; omega
    have hexp := s7 L hL_ne hL_pos
    have hws_len : (u8 L).1.length = 4 * n := by rw [hexp.1, hL_sum]
    have hbs_len : (u8 L).2.length = 4 * n - 1 := by have := hexp.2.1; omega
    let w : Fin (4 * n) → Fin 4 := fun i => (u8 L).1[i.val]'(by omega)
    let S : Finset (Fin (4 * n - 1)) := Finset.univ.filter fun i => (u8 L).2[i.val]'(by omega) = true
    have hof_w : List.ofFn w = (u8 L).1 := by
      apply List.ext_getElem (by simp [hws_len])
      intro i _ _; simp [w]
    have hof_S : (List.ofFn fun i : Fin (4 * n - 1) => decide (i ∈ S)) = (u8 L).2 := by
      apply List.ext_getElem (by simp [hbs_len])
      intro i _ _; simp [S]
    have hw_bal : w ∈ v8 n := by
      simp only [v8, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      rw [← s8, hof_w, hexp.2.2.2.1 j, hL_sum_j j]
    have hS_sub : S ⊆ w7 n w := by
      rw [r0 hn w S, hof_w, hof_S]
      exact hexp.2.2.2.2.1
    have hto : w8 n w S = L := by
      dsimp [w8]
      rw [hof_w, hof_S]
      exact hexp.2.2.2.2.2
    have hrc : v4 n ⟨w, S⟩ = k := by
      funext j
      dsimp [v4]
      rw [hto]
      have hlen := congrArg List.length (hunm.2 j)
      simpa [fl] using hlen
    ⟨⟨w, S⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hw_bal, Finset.mem_powerset.mpr hS_sub⟩, hrc⟩⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · -- left_inv
    intro ⟨⟨w, S⟩, hp⟩
    apply Subtype.ext
    have hpP := (Finset.mem_filter.mp hp).1
    have hpk : v4 n ⟨w, S⟩ = k := (Finset.mem_filter.mp hp).2
    have hprops := q5 hn hpP
    set L := w8 n w S
    have hLlen : L.length = ∑ j : Fin 4, k j := by
      have := q4 L
      simpa [L, v4, ← hpk] using this
    have hjs : List.ofFn (fun t : Fin (∑ j : Fin 4, k j) => (L[t.val]'(by have := t.isLt; omega)).1) = L.map Prod.fst := by
      apply List.ext_getElem (by simp [hLlen])
      intro i _ _; simp
    have hfl : (fun j : Fin 4 => List.ofFn (fun t : Fin (k j) =>
        (((L.filter fun q => q.1 == j).map Prod.snd)[t.val]'(by
          have := congrFun hpk j; dsimp [v4] at this; have := t.isLt; simp [L, this]; omega)))) =
        (fun j : Fin 4 => (L.filter fun q => q.1 == j).map Prod.snd) := by
      funext j
      apply List.ext_getElem (by have := congrFun hpk j; dsimp [v4] at this; simp [L, this])
      intro i _ _; simp
    have hmerge : v2 (List.ofFn (toFun ⟨⟨w, S⟩, hp⟩).1.1)
        (fun j => List.ofFn fun t => (((toFun ⟨⟨w, S⟩, hp⟩).2 j).1 t).val) = L := by
      change v2 (List.ofFn (fun t : Fin (∑ j : Fin 4, k j) => (L[t.val]'(by have := t.isLt; omega)).1))
        (fun j => List.ofFn (fun t : Fin (k j) =>
          (((L.filter fun q => q.1 == j).map Prod.snd)[t.val]'(by
            have := congrFun hpk j; dsimp [v4] at this; have := t.isLt; simp [L, this]; omega)))) = L
      rw [hjs, hfl, s1]
    have hw_eq : (invFun (toFun ⟨⟨w, S⟩, hp⟩)).1.1 = w := by
      funext i
      dsimp [invFun]
      simp only [hmerge, hprops.2.2.2.2, List.getElem_ofFn, Fin.eta]
    have hS_eq : (invFun (toFun ⟨⟨w, S⟩, hp⟩)).1.2 = S := by
      ext i
      dsimp [invFun]
      simp only [hmerge, hprops.2.2.2.2, Finset.mem_filter, Finset.mem_univ, true_and,
        List.getElem_ofFn, Fin.eta, decide_eq_true_eq]
    exact Sigma.ext hw_eq (heq_of_eq hS_eq)
  · -- right_inv
    intro ⟨⟨c, hc⟩, f⟩
    have hfl_len : ∀ j : Fin 4, (List.ofFn fun t => ((f j).1 t).val).length = (List.ofFn c).count j := fun j => by
      rw [List.length_ofFn, s8]
      exact ((Finset.mem_filter.mp hc).2 j).symm
    set L := v2 (List.ofFn c) (fun j => List.ofFn fun t => ((f j).1 t).val)
    have hunm := s2 (List.ofFn c) (fun j => List.ofFn fun t => ((f j).1 t).val) hfl_len
    have hL_pos : ∀ q ∈ L, 1 ≤ q.2 := by
      intro q hq
      have hmem : q.2 ∈ ((L.filter fun r => r.1 == q.1).map Prod.snd) :=
        List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, beq_self_eq_true _⟩, rfl⟩
      rw [hunm.2 q.1] at hmem
      rcases List.mem_ofFn.mp hmem with ⟨t, ht⟩
      rw [← ht]
      exact (Finset.mem_filter.mp (f q.1).2).2.1 t
    have hL_sum_j : ∀ j : Fin 4, ((L.filter fun r => r.1 == j).map Prod.snd).sum = n := by
      intro j
      rw [hunm.2 j, t7]
      exact (Finset.mem_filter.mp (f j).2).2.2
    have hL_sum : (L.map Prod.snd).sum = 4 * n := by
      rw [q7]; simp [hL_sum_j]
    have hL_ne : L ≠ [] := by intro h0; rw [h0] at hL_sum; simp at hL_sum; omega
    have hexp := s7 L hL_ne hL_pos
    have hws_len : (u8 L).1.length = 4 * n := by rw [hexp.1, hL_sum]
    have hbs_len : (u8 L).2.length = 4 * n - 1 := by have := hexp.2.1; omega
    have hto : w8 n (invFun (⟨c, hc⟩, f)).1.1 (invFun (⟨c, hc⟩, f)).1.2 = L := by
      dsimp [w8, invFun]
      have h1 : List.ofFn (fun i : Fin (4 * n) => (u8 L).1[i.val]'(by omega)) = (u8 L).1 := by
        apply List.ext_getElem (by simp [hws_len]); intro i _ _; simp
      have h2 : List.ofFn (fun i : Fin (4 * n - 1) =>
          decide (i ∈ Finset.univ.filter fun j : Fin (4 * n - 1) => (u8 L).2[j.val]'(by omega) = true)) =
          (u8 L).2 := by
        apply List.ext_getElem (by simp [hbs_len]); intro i _ _; simp
      rw [h1, h2, hexp.2.2.2.2.2]
    apply Prod.ext
    · apply Subtype.ext; funext t
      dsimp [toFun]
      have h1 : (L.map Prod.fst)[t.val]'(by rw [hunm.1]; simp) = c t := by
        rw [List.getElem_of_eq hunm.1]; simp
      simpa [hto] using h1
    · funext j; apply Subtype.ext; funext t; apply Fin.ext
      dsimp [toFun]
      have h2 : (((L.filter fun r => r.1 == j).map Prod.snd)[t.val]'(by rw [hunm.2 j]; simp)) = ((f j).1 t).val := by
        rw [List.getElem_of_eq (hunm.2 j)]; simp
      simpa [hto] using h2

lemma r8 (k : Fin 4 → ℕ) (c : Fin 4 → ℚ) :
    (∏ j : Fin 4, monomial (k j) (c j)) = monomial (∑ j : Fin 4, k j) (∏ j : Fin 4, c j) := by
  rw [Fin.prod_univ_four, Fin.sum_univ_four, Fin.prod_univ_four]
  simp only [monomial_mul_monomial]

lemma t1 (n : ℕ) :
    Phi (L n ^ 4) =
      ∑ k ∈ Box n,
        ((∑ j : Fin 4, k j).factorial : ℚ) *
          ∏ j : Fin 4, ((-1 : ℚ) ^ (n - k j) * ((n - 1).choose (k j - 1) : ℚ) / ((k j).factorial : ℚ)) := by
  have hpow : L n ^ 4 = ∏ _j : Fin 4, L n := by simp
  rw [hpow]
  dsimp only [L]
  rw [Finset.prod_univ_sum]
  change Phi (∑ k ∈ Box n, _) = _
  have hterm : ∀ k ∈ Box n,
      (∏ j : Fin 4, monomial (k j) (((-1 : ℚ) ^ (n - k j) * ((n - 1).choose (k j - 1) : ℚ)) / ((k j).factorial : ℚ))) =
      monomial (∑ j : Fin 4, k j)
        (∏ j : Fin 4, (((-1 : ℚ) ^ (n - k j) * ((n - 1).choose (k j - 1) : ℚ)) / ((k j).factorial : ℚ))) :=
    fun k _ => r8 k _
  rw [Finset.sum_congr rfl hterm, w6]
  apply Finset.sum_congr rfl
  intro k _
  rw [u1, mul_comm]

lemma t3 (n : ℕ) (hn : 1 ≤ n) :
    24 * (a n : ℚ) = Phi (L n ^ 4) := by
  have hgood : 24 * (a n : ℚ) = ((v0 n).card : ℚ) := by
    exact_mod_cast (s3 n hn).symm
  rw [hgood]
  -- Inclusion-exclusion
  have hie : ((v0 n).card : ℚ) =
      ∑ p ∈ w9 n, (-1 : ℚ) ^ p.2.card := by
    rw [w9, Finset.sum_sigma]
    have h1 : ∀ w ∈ v8 n,
        ∑ S ∈ (w7 n w).powerset, (-1 : ℚ) ^ S.card = if w ∈ v0 n then 1 else 0 := by
      intro w hw
      simp only [r2, q3, hw, true_and]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_boole]
    congr 2
    ext w
    simp only [Finset.mem_filter, v0]
    tauto
  rw [hie]
  -- Group w9 n by v4 n p ∈ Box n
  have hfiber_sum : ∑ p ∈ w9 n, (-1 : ℚ) ^ p.2.card =
      ∑ k ∈ Box n, ∑ p ∈ (w9 n).filter (fun p => v4 n p = k), (-1 : ℚ) ^ p.2.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := v4 n) (t := Box n)]
    intro p hp
    exact (q5 hn hp).1
  rw [hfiber_sum, t1]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : ∀ j : Fin 4, 1 ≤ k j ∧ k j ≤ n := fun j =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk j)
  have hsign : ∀ p ∈ (w9 n).filter (fun p => v4 n p = k),
      (-1 : ℚ) ^ p.2.card = ∏ j : Fin 4, (-1 : ℚ) ^ (n - k j) := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hpk := (Finset.mem_filter.mp hp).2
    have hcard := (q5 hn hpP).2.1
    rw [hpk] at hcard
    have hsum_sub : p.2.card = ∑ j : Fin 4, (n - k j) := by
      rw [Fin.sum_univ_four] at hcard ⊢
      have h0 := (hkle 0).2; have h1 := (hkle 1).2; have h2 := (hkle 2).2; have h3 := (hkle 3).2
      omega
    rw [hsum_sub, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hsign, Finset.sum_const, nsmul_eq_mul, s5 hn k hk]
  push_cast
  have hskel : (∏ j : Fin 4, ((k j).factorial : ℚ)) * ((v6 (∑ j : Fin 4, k j) k).card : ℚ) =
      ((∑ j : Fin 4, k j).factorial : ℚ) := by
    exact_mod_cast t6 (∑ j : Fin 4, k j) k rfl
  have hcomp : ∀ j : Fin 4, ((w3 (k j) n).card : ℚ) = ((n - 1).choose (k j - 1) : ℚ) := by
    intro j; exact_mod_cast u2 n (k j) hn (hkle j).1
  have hne : (∏ j : Fin 4, ((k j).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => s6 (k j)
  have hskel_div : ((v6 (∑ j : Fin 4, k j) k).card : ℚ) =
      ((∑ j : Fin 4, k j).factorial : ℚ) / (∏ j : Fin 4, ((k j).factorial : ℚ)) := by
    rw [eq_div_iff hne, mul_comm]; exact hskel
  simp only [hcomp, hskel_div, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  field_simp

theorem main_proof : ∀ n : ℕ, 4 ≤ n →
    (n : ℤ) ^ 3 * (n - 1) * (2 * n + 1) * (5 * n - 7) * a n
      - 2 * ((n : ℤ) - 1) * (415 * n ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36)
        * a (n - 1)
      + (1630 * (n : ℤ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510) * ((n : ℤ) - 2) ^ 2
        * a (n - 2)
      - 162 * (3 + 5 * (n : ℤ)) * ((n : ℤ) - 2) ^ 2 * ((n : ℤ) - 3) ^ 3 * a (n - 3) = 0 := by
  intro n hn
  have hrec := q8 n hn
  rw [← t3 n (by omega),
      ← t3 (n - 1) (by omega),
      ← t3 (n - 2) (by omega),
      ← t3 (n - 3) (by omega)] at hrec
  have hq :
      ((n : ℚ) ^ 3 * ((n : ℚ) - 1) * (2 * n + 1) * (5 * n - 7) * (a n : ℚ)
        - 2 * ((n : ℚ) - 1) * (415 * (n : ℚ) ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36)
          * (a (n - 1) : ℚ)
        + (1630 * (n : ℚ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510) * ((n : ℚ) - 2) ^ 2
          * (a (n - 2) : ℚ)
        - 162 * (3 + 5 * (n : ℚ)) * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ^ 3 * (a (n - 3) : ℚ)) = 0 := by
    linarith
  exact_mod_cast hq

end A190918
end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a190918.main :=
  OMA.A190918.main_proof
