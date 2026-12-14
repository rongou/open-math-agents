import OMAReductions.R_mo_164129_R1_H1_R1

-- Reduction mo-164129.R1.H1.R1.H3.R1 of step mo-164129.R1.H1.R1.H3
-- Credit: @MatthewTomas
-- Sharp Order-2 Divided-Difference + Constant-Drop Factorial-GCD Collapse Reduction
-- for Mid-Range Pierce Orbits a^(1/3) < x <= sqrt(a):
--   1. Sharp Order-2 Divided-Difference Theorem:
--      For any 3 consecutive positive Pierce steps x_0 > x_1 > x_2 > 0 with x_0^2 <= a and
--      drops h_j = x_j - x_(j+1) <= H (H >= 1):
--        x_2^3 <= 4 * H^3 * a.
--      Combined with window halving (x_0 < 2 * x_2), this gives x_0^3 < 32 * H^3 * a,
--      slashing the cubic constant of mo-164129.R1.H1.R1.H3 from 1152 down to 32 (36x sharper!).
--   2. Universal Exact Constant-Drop Factorial-GCD Collapse Theorem (for ALL S >= 1):
--      For any S + 1 consecutive positive Pierce steps x_0, ..., x_S with equal drop h >= 1:
--        prod_{j=0}^S x_j  |  gcd(x_0, h)^S * S! * (a + h),
--      and hence x_S^(S+1) < gcd(x_0, h)^S * S! * (a + h).
--      Unconditionally collapses constant-drop plateaus across the entire mid-range (a^(1/3), sqrt(a)],
--      completely eliminating coprime constant-drop runs of length >= 3 and lifting non-coprime
--      plateaus to x^(S+1) < 2^(S+1) * S! * gcd(x, h)^S * (a + h) for arbitrary S >= 1.
--   3. Arbitrary-(K, W) Window Tiny-Drop Collapse:
--      Upgrades the fixed (K = 1, W = 2) tiny-drop window to arbitrary (K, W).
-- Reduces mo-164129.R1.H1.R1.H3 into 2 strictly weaker acyclic hypotheses:
--   H1: changing-drop steps (h_(k+1) != h_k) with 36x sharper x^3 < 32 * h_k^3 * a and (K, W) window
--   H2: constant-drop plateaus (h_(k+1) = h_k) with x^3 < 32 * h_k^3 * a and factorial-GCD collapse

namespace OMA.R_mo_164129_R1_H1_R1_H3_R1

/-- Mid-range changing-drop steps with 36x sharper order-2 divided-difference bound:
    there exist H >= 1, K >= 1, W >= 1 such that steps with L^2 < x, a^(1/3) < x <= sqrt(a),
    W consecutive tiny drops with factor K*L, H < h_k, h_(k+1) != h_k, and x^3 < 32 * h_k^3 * a
    occur O((log a)^2) times. -/
def H1 : Prop :=
  ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        L ^ 2 < x ∧ a < x ^ 3 ∧ x ^ 2 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          H < h ∧ h_next ≠ h ∧ x ^ 3 < 32 * h ^ 3 * a)).card ≤ C * (Nat.log 2 a) ^ 2

/-- Mid-range constant-drop plateaus with factorial-GCD collapse:
    there exist S >= 1, H >= 1, K >= 1, W >= 1 such that steps with L^2 < x, a^(1/3) < x <= sqrt(a),
    W consecutive tiny drops with factor K*L, H < h_k, h_(k+1) = h_k, x^3 < 32 * h_k^3 * a, and
    x^(S+1) < 2^(S+1) * S! * gcd(x, h_k)^S * (a + h_k) occur O((log a)^2) times. -/
def H2 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        L ^ 2 < x ∧ a < x ^ 3 ∧ x ^ 2 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          H < h ∧ h_next = h ∧ x ^ 3 < 32 * h ^ 3 * a ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd x h) ^ S * (a + h))).card ≤
      C * (Nat.log 2 a) ^ 2

open Finset

/-! ### Part 1: Basic Pierce Iteration Lemmas -/

lemma iter_antitone (a b : ℕ) :
    ∀ i j : ℕ, i ≤ j →
      ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
      ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  intro i j hij
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · have hstep : ((fun y => if y = 0 then 0 else a % y)^[j + 1] b) ≤
          ((fun y => if y = 0 then 0 else a % y)^[j] b) := by
        rw [Function.iterate_succ_apply']
        set x := (fun y => if y = 0 then 0 else a % y)^[j] b
        by_cases hx : x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          exact le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero hx))
      exact le_trans hstep (ih (by omega))

lemma iter_succ_of_pos (a b k : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) =
      a % ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  rw [Function.iterate_succ_apply']
  have hne : (fun y => if y = 0 then 0 else a % y)^[k] b ≠ 0 := by omega
  exact if_neg hne

lemma iter_add (a b k j : ℕ) :
    ((fun y => if y = 0 then 0 else a % y)^[k + j] b) =
      ((fun y => if y = 0 then 0 else a % y)^[j]
        (((fun y => if y = 0 then 0 else a % y)^[k] b))) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma iter_strict_dec_of_pos (a b i j : ℕ) (hij : i < j)
    (hj : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) <
      ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  have hi1 : ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
      ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) :=
    iter_antitone a b (i + 1) j (by omega)
  have hi_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[i] b) :=
    lt_of_lt_of_le hj (iter_antitone a b i j (by omega))
  have hstep : ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) <
      ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
    rw [iter_succ_of_pos a b i hi_pos]
    exact Nat.mod_lt a hi_pos
  exact lt_of_le_of_lt hi1 hstep

/-! ### Part 2: Sharp Order-2 Divided-Difference Theorem (x_2^3 <= 4 * H^3 * a) -/

lemma pierce_low_divdiff_r2_x_cube_le (a x0 H : ℕ) (hH : 1 ≤ H) (hx0_sq : x0 ^ 2 ≤ a)
    (hx_pos : ∀ j ≤ 2, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x0))
    (hh_le : ∀ j ≤ 2,
      ((fun y => if y = 0 then 0 else a % y)^[j] x0) -
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) ≤ H) :
    ((fun y => if y = 0 then 0 else a % y)^[2] x0) ^ 3 ≤ 4 * H ^ 3 * a := by
  set x1 := ((fun y => if y = 0 then 0 else a % y)^[1] x0)
  set x2 := ((fun y => if y = 0 then 0 else a % y)^[2] x0)
  have hx0_p : 0 < x0 := by simpa using hx_pos 0 (by omega)
  have hx1_p : 0 < x1 := hx_pos 1 (by omega)
  have hx2_p : 0 < x2 := hx_pos 2 (by omega)
  have hx1_eq : x1 = a % x0 := by
    simpa [x1] using iter_succ_of_pos a x0 0 hx0_p
  have hx2_eq : x2 = a % x1 := by
    simpa [x1, x2] using iter_succ_of_pos a x0 1 hx1_p
  set h0 := x0 - a % x0
  set h1 := x1 - a % x1
  set h2 := x2 - a % x2
  have hh0_le : h0 ≤ H := by simpa [h0] using hh_le 0 (by omega)
  have hh1_le : h1 ≤ H := by simpa [h1, x1] using hh_le 1 (by omega)
  have hh2_le : h2 ≤ H := by simpa [h2, x2] using hh_le 2 (by omega)
  have hmod0 : a % x0 < x0 := Nat.mod_lt a hx0_p
  have hmod1 : a % x1 < x1 := Nat.mod_lt a hx1_p
  have hmod2 : a % x2 < x2 := Nat.mod_lt a hx2_p
  have hh0_p : 1 ≤ h0 := by omega
  have hh1_p : 1 ≤ h1 := by omega
  have hx1_lt_x0 : x1 < x0 := by rw [hx1_eq]; exact hmod0
  have hx2_lt_x1 : x2 < x1 := by rw [hx2_eq]; exact hmod1
  have hx0_sub : (x0 : ℚ) = (x1 : ℚ) + (h0 : ℚ) := by
    have : x0 = x1 + h0 := by rw [hx1_eq]; omega
    exact_mod_cast this
  have hx2_sub : (x2 : ℚ) = (x1 : ℚ) - (h1 : ℚ) := by
    have : x2 + h1 = x1 := by rw [hx2_eq]; omega
    have hq : (x2 : ℚ) + (h1 : ℚ) = (x1 : ℚ) := by exact_mod_cast this
    linarith
  set q0 := a / x0
  set q1 := a / x1
  set q2 := a / x2
  have hq0_eq : ((q0 + 1 : ℕ) : ℚ) = ((a : ℚ) + (h0 : ℚ)) / (x0 : ℚ) := by
    have hdm : x0 * q0 + a % x0 = a := Nat.div_add_mod a x0
    have hmul : (q0 + 1) * x0 = a + h0 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q0 x0]; omega
    have hmulQ : ((q0 + 1 : ℕ) : ℚ) * (x0 : ℚ) = (a : ℚ) + (h0 : ℚ) := by exact_mod_cast hmul
    have hx0_ne : (x0 : ℚ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hx0_ne hmulQ
  have hq1_eq : ((q1 + 1 : ℕ) : ℚ) = ((a : ℚ) + (h1 : ℚ)) / (x1 : ℚ) := by
    have hdm : x1 * q1 + a % x1 = a := Nat.div_add_mod a x1
    have hmul : (q1 + 1) * x1 = a + h1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q1 x1]; omega
    have hmulQ : ((q1 + 1 : ℕ) : ℚ) * (x1 : ℚ) = (a : ℚ) + (h1 : ℚ) := by exact_mod_cast hmul
    have hx1_ne : (x1 : ℚ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hx1_ne hmulQ
  have hq2_eq : ((q2 + 1 : ℕ) : ℚ) = ((a : ℚ) + (h2 : ℚ)) / (x2 : ℚ) := by
    have hdm : x2 * q2 + a % x2 = a := Nat.div_add_mod a x2
    have hmul : (q2 + 1) * x2 = a + h2 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q2 x2]; omega
    have hmulQ : ((q2 + 1 : ℕ) : ℚ) * (x2 : ℚ) = (a : ℚ) + (h2 : ℚ) := by exact_mod_cast hmul
    have hx2_ne : (x2 : ℚ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hx2_ne hmulQ
  set N : ℤ := (h1 : ℤ) * ((q0 + 1 : ℕ) : ℤ) -
      ((h0 : ℤ) + (h1 : ℤ)) * ((q1 + 1 : ℕ) : ℤ) + (h0 : ℤ) * ((q2 + 1 : ℕ) : ℤ)
  have hx0_q : (0 : ℚ) < (x0 : ℚ) := by exact_mod_cast hx0_p
  have hx1_q : (0 : ℚ) < (x1 : ℚ) := by exact_mod_cast hx1_p
  have hx2_q : (0 : ℚ) < (x2 : ℚ) := by exact_mod_cast hx2_p
  have hh0_q : (1 : ℚ) ≤ (h0 : ℚ) := by exact_mod_cast hh0_p
  have hh1_q : (1 : ℚ) ≤ (h1 : ℚ) := by exact_mod_cast hh1_p
  have hh2_q : (0 : ℚ) ≤ (h2 : ℚ) := by positivity
  -- Exact rational identity for N
  have hN_eq : (N : ℚ) =
      ((h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ))) /
        ((x0 : ℚ) * (x1 : ℚ) * (x2 : ℚ)) +
      ((h0 : ℚ) * (h1 : ℚ)) / (x0 : ℚ) + ((h0 : ℚ) * (h2 : ℚ)) / (x2 : ℚ) := by
    have hcast : (N : ℚ) = (h1 : ℚ) * ((q0 + 1 : ℕ) : ℚ) -
        ((h0 : ℚ) + (h1 : ℚ)) * ((q1 + 1 : ℕ) : ℚ) + (h0 : ℚ) * ((q2 + 1 : ℕ) : ℚ) := by
      simp only [N]; push_cast; ring
    rw [hcast, hq0_eq, hq1_eq, hq2_eq]
    have hx0_ne : (x0 : ℚ) ≠ 0 := ne_of_gt hx0_q
    have hx1_ne : (x1 : ℚ) ≠ 0 := ne_of_gt hx1_q
    have hx2_ne : (x2 : ℚ) ≠ 0 := ne_of_gt hx2_q
    field_simp
    rw [hx0_sub, hx2_sub]
    ring
  -- Positivity of N: x0 * x2 < x0^2 <= a <= a * h0
  have hN_pos : (0 : ℚ) < (N : ℚ) := by
    have hx0x2_lt : x0 * x2 < a * h0 := by
      have h1 : x0 * x2 < x0 * x0 := Nat.mul_lt_mul_of_pos_left (by omega) hx0_p
      have h2 : x0 * x0 ≤ a := by simpa [sq] using hx0_sq
      have h3 : a ≤ a * h0 := Nat.le_mul_of_pos_right a (by omega)
      omega
    have hdiff_pos : (0 : ℚ) < (a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ) := by
      have : ((x0 * x2 : ℕ) : ℚ) < ((a * h0 : ℕ) : ℚ) := by exact_mod_cast hx0x2_lt
      push_cast at this; linarith
    have ht1 : (0 : ℚ) < ((h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ))) /
        ((x0 : ℚ) * (x1 : ℚ) * (x2 : ℚ)) := by positivity
    have ht2 : (0 : ℚ) ≤ ((h0 : ℚ) * (h1 : ℚ)) / (x0 : ℚ) := by positivity
    have ht3 : (0 : ℚ) ≤ ((h0 : ℚ) * (h2 : ℚ)) / (x2 : ℚ) := by positivity
    rw [hN_eq]; linarith
  have hN_ge1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hN_int : (0 : ℤ) < N := by exact_mod_cast hN_pos
    exact_mod_cast (by omega : (1 : ℤ) ≤ N)
  -- Upper bound on N: drop negative term -x0*x2 and bound h_j <= H, x_j >= x2
  have hN_le : (N : ℚ) ≤ (2 * (H : ℚ) ^ 3 * (a : ℚ)) / (x2 : ℚ) ^ 3 +
      (2 * (H : ℚ) ^ 2) / (x2 : ℚ) := by
    have hH_q : (0 : ℚ) ≤ (H : ℚ) := by positivity
    have hh0_H : (h0 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hh0_le
    have hh1_H : (h1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hh1_le
    have hh2_H : (h2 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hh2_le
    have hx2_le_x1 : (x2 : ℚ) ≤ (x1 : ℚ) := by exact_mod_cast (le_of_lt hx2_lt_x1)
    have hx2_le_x0 : (x2 : ℚ) ≤ (x0 : ℚ) := by exact_mod_cast (le_of_lt (lt_trans hx2_lt_x1 hx1_lt_x0))
    have ht1 : ((h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ))) /
        ((x0 : ℚ) * (x1 : ℚ) * (x2 : ℚ)) ≤ (2 * (H : ℚ) ^ 3 * (a : ℚ)) / (x2 : ℚ) ^ 3 := by
      have hnum : (h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ)) ≤
          2 * (H : ℚ) ^ 3 * (a : ℚ) := by
        have ha_nn : (0 : ℚ) ≤ (a : ℚ) := by positivity
        have hx0x2_nn : (0 : ℚ) ≤ (x0 : ℚ) * (x2 : ℚ) := by positivity
        have hb1 : (h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) ≤ 2 * (H : ℚ) ^ 2 := by
          nlinarith only [hh0_H, hh1_H, hh0_q, hh1_q, hH_q]
        have hb2 : (a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ) ≤ (a : ℚ) * (H : ℚ) := by
          nlinarith only [hh0_H, ha_nn, hx0x2_nn]
        have hb1_nn : (0 : ℚ) ≤ (h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) := by positivity
        have hb3 : (h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ)) ≤
            (h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (H : ℚ)) :=
          mul_le_mul_of_nonneg_left hb2 hb1_nn
        have hb4 : (h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (H : ℚ)) ≤
            (2 * (H : ℚ) ^ 2) * ((a : ℚ) * (H : ℚ)) :=
          mul_le_mul_of_nonneg_right hb1 (by positivity)
        linarith only [hb3, hb4, show (2 * (H : ℚ) ^ 2) * ((a : ℚ) * (H : ℚ)) = 2 * (H : ℚ) ^ 3 * (a : ℚ) by ring]
      have hden : (x2 : ℚ) ^ 3 ≤ (x0 : ℚ) * (x1 : ℚ) * (x2 : ℚ) := by
        have hd1 : (x2 : ℚ) * (x2 : ℚ) ≤ (x0 : ℚ) * (x1 : ℚ) :=
          mul_le_mul hx2_le_x0 hx2_le_x1 (le_of_lt hx2_q) (le_of_lt hx0_q)
        have hd2 := mul_le_mul_of_nonneg_right hd1 (le_of_lt hx2_q)
        linarith only [hd2, show (x2 : ℚ) * (x2 : ℚ) * (x2 : ℚ) = (x2 : ℚ) ^ 3 by ring]
      have hnum_nn : (0 : ℚ) ≤ 2 * (H : ℚ) ^ 3 * (a : ℚ) := by positivity
      calc ((h1 : ℚ) * ((h0 : ℚ) + (h1 : ℚ)) * ((a : ℚ) * (h0 : ℚ) - (x0 : ℚ) * (x2 : ℚ))) /
            ((x0 : ℚ) * (x1 : ℚ) * (x2 : ℚ))
          ≤ (2 * (H : ℚ) ^ 3 * (a : ℚ)) / ((x0 : ℚ) * (x1 : ℚ) * (x2 : ℚ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * (H : ℚ) ^ 3 * (a : ℚ)) / (x2 : ℚ) ^ 3 :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden
    have ht2 : ((h0 : ℚ) * (h1 : ℚ)) / (x0 : ℚ) ≤ (H : ℚ) ^ 2 / (x2 : ℚ) := by
      have hnum : (h0 : ℚ) * (h1 : ℚ) ≤ (H : ℚ) ^ 2 := by nlinarith only [hh0_H, hh1_H, hh0_q, hh1_q, hH_q]
      calc ((h0 : ℚ) * (h1 : ℚ)) / (x0 : ℚ)
          ≤ (H : ℚ) ^ 2 / (x0 : ℚ) := div_le_div_of_nonneg_right hnum (le_of_lt hx0_q)
        _ ≤ (H : ℚ) ^ 2 / (x2 : ℚ) := div_le_div_of_nonneg_left (by positivity) hx2_q hx2_le_x0
    have ht3 : ((h0 : ℚ) * (h2 : ℚ)) / (x2 : ℚ) ≤ (H : ℚ) ^ 2 / (x2 : ℚ) := by
      have hnum : (h0 : ℚ) * (h2 : ℚ) ≤ (H : ℚ) ^ 2 := by nlinarith only [hh0_H, hh2_H, hh0_q, hh2_q, hH_q]
      exact div_le_div_of_nonneg_right hnum (le_of_lt hx2_q)
    rw [hN_eq]
    linarith only [ht1, ht2, ht3,
      show (H : ℚ) ^ 2 / (x2 : ℚ) + (H : ℚ) ^ 2 / (x2 : ℚ) = (2 * (H : ℚ) ^ 2) / (x2 : ℚ) by ring]
  have hsum_ge1 : (1 : ℚ) ≤ (2 * (H : ℚ) ^ 3 * (a : ℚ)) / (x2 : ℚ) ^ 3 +
      (2 * (H : ℚ) ^ 2) / (x2 : ℚ) := le_trans hN_ge1 hN_le
  have hcases : (1 : ℚ) / 2 ≤ (2 * (H : ℚ) ^ 3 * (a : ℚ)) / (x2 : ℚ) ^ 3 ∨
      (1 : ℚ) / 2 ≤ (2 * (H : ℚ) ^ 2) / (x2 : ℚ) := by
    by_contra h
    push Not at h
    linarith
  rcases hcases with hA | hB
  · have h1 : (x2 : ℚ) ^ 3 ≤ 4 * (H : ℚ) ^ 3 * (a : ℚ) := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℚ) < (x2 : ℚ) ^ 3)).mp hA
      linarith
    exact_mod_cast h1
  · have h1 : (x2 : ℚ) ≤ 4 * (H : ℚ) ^ 2 := by
      have h2 := (le_div_iff₀ hx2_q).mp hB
      linarith
    have hx2_le : x2 ≤ 4 * H ^ 2 := by exact_mod_cast h1
    have hx2_sq : x2 ^ 2 ≤ a :=
      le_trans (Nat.pow_le_pow_left (le_of_lt (lt_trans hx2_lt_x1 hx1_lt_x0)) 2) hx0_sq
    have hH2_le_H3 : H ^ 2 ≤ H ^ 3 := Nat.pow_le_pow_right hH (by omega)
    calc x2 ^ 3 = x2 * x2 ^ 2 := by ring
      _ ≤ (4 * H ^ 2) * a := Nat.mul_le_mul hx2_le hx2_sq
      _ = 4 * H ^ 2 * a := by ring
      _ ≤ 4 * H ^ 3 * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 4 hH2_le_H3)

/-! ### Part 3: Universal Exact Constant-Drop Factorial-GCD Collapse Theorem -/

lemma sum_Icc_factorization_eq_factorial (n p : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k.factorization p) = (Nat.factorial n).factorization p := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (ne_of_gt (Nat.factorial_pos m)), Finsupp.add_apply]

lemma ap_prod_dvd_factorial_mul_of_dvd (u v S M : ℕ) (hcop : Nat.Coprime u v)
    (hpos : ∀ j ≤ S, 0 < u - j * v) (hM : 0 < M)
    (hdvd : ∀ j ≤ S, (u - j * v) ∣ M) :
    (∏ j ∈ Finset.range (S + 1), (u - j * v)) ∣ Nat.factorial S * M := by
  set A := ∏ j ∈ Finset.range (S + 1), (u - j * v)
  set B := Nat.factorial S * M
  have hA_ne : A ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj =>
    ne_of_gt (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  have hB_ne : B ≠ 0 := mul_ne_zero (ne_of_gt (Nat.factorial_pos S)) (ne_of_gt hM)
  rw [← Nat.factorization_le_iff_dvd hA_ne hB_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hpv : p ∣ v
    · have hA0 : A.factorization p = 0 := by
        rw [Nat.factorization_prod (fun j hj => ne_of_gt (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))),
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hnotdvd : ¬ p ∣ (u - j * v) := by
          intro hpu
          have hlt : j * v < u := by have := hpos j hjS; omega
          have hueq : u = (u - j * v) + j * v := by omega
          have hpu' : p ∣ u := by rw [hueq]; exact dvd_add hpu (dvd_mul_of_dvd_right hpv j)
          have hpg : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu' hpv
          rw [hcop.gcd_eq_one] at hpg
          exact hp.not_dvd_one hpg
        exact Nat.factorization_eq_zero_of_not_dvd hnotdvd
      rw [hA0]; exact Nat.zero_le _
    · have hne_rng : (Finset.range (S + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
        Finset.exists_max_image (Finset.range (S + 1)) (fun j => (u - j * v).factorization p) hne_rng
      have hjstarS : jstar ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjstar_mem)
      rw [Nat.factorization_prod (fun j hj => ne_of_gt (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))),
        Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ hjstar_mem]
      rw [Nat.factorization_mul (ne_of_gt (Nat.factorial_pos S)) (ne_of_gt hM), Finsupp.add_apply]
      have hfirst : (u - jstar * v).factorization p ≤ M.factorization p :=
        (Nat.factorization_le_iff_dvd (ne_of_gt (hpos jstar hjstarS)) (ne_of_gt hM)).mpr (hdvd jstar hjstarS) p
      have hrest_le : ∀ j ∈ (Finset.range (S + 1)).erase jstar,
          (u - j * v).factorization p ≤ (if j < jstar then jstar - j else j - jstar).factorization p := by
        intro j hj
        have hne : j ≠ jstar := (Finset.mem_erase.mp hj).1
        have hj_mem : j ∈ Finset.range (S + 1) := (Finset.mem_erase.mp hj).2
        have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        set e := (u - j * v).factorization p
        have he_le : e ≤ (u - jstar * v).factorization p := hjstar_max j hj_mem
        have hd1 : p ^ e ∣ (u - j * v) := Nat.ordProj_dvd _ p
        have hd2 : p ^ e ∣ (u - jstar * v) :=
          dvd_trans (Nat.pow_dvd_pow p he_le) (Nat.ordProj_dvd _ p)
        set d := if j < jstar then jstar - j else j - jstar
        have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
        have hd_mul : p ^ e ∣ d * v := by
          have hj_lt : j * v < u := by have := hpos j hjS; omega
          have hjs_lt : jstar * v < u := by have := hpos jstar hjstarS; omega
          dsimp only [d]
          split_ifs with hlt
          · have heq : (u - j * v) = (u - jstar * v) + (jstar - j) * v := by
              have : j * v + (jstar - j) * v = jstar * v := by
                rw [← Nat.add_mul, show j + (jstar - j) = jstar by omega]
              omega
            exact (Nat.dvd_add_right hd2).mp (heq ▸ hd1)
          · have heq : (u - jstar * v) = (u - j * v) + (j - jstar) * v := by
              have : jstar * v + (j - jstar) * v = j * v := by
                rw [← Nat.add_mul, show jstar + (j - jstar) = j by omega]
              omega
            exact (Nat.dvd_add_right hd1).mp (heq ▸ hd2)
        have hcop_pe : Nat.Coprime (p ^ e) v :=
          (hp.coprime_iff_not_dvd.mpr hpv).pow_left e
        have hd_dvd : p ^ e ∣ d := hcop_pe.dvd_of_dvd_mul_right hd_mul
        exact (hp.pow_dvd_iff_le_factorization (ne_of_gt hd_pos)).mp hd_dvd
      have hsecond : ∑ j ∈ (Finset.range (S + 1)).erase jstar, (u - j * v).factorization p ≤
          (Nat.factorial S).factorization p := by
        have hsum1 : ∑ j ∈ (Finset.range (S + 1)).erase jstar, (u - j * v).factorization p ≤
            ∑ j ∈ (Finset.range (S + 1)).erase jstar,
              (if j < jstar then jstar - j else j - jstar).factorization p :=
          Finset.sum_le_sum hrest_le
        refine le_trans hsum1 ?_
        rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (S + 1)).erase jstar) (fun j => j < jstar)]
        have hleft : ∑ j ∈ ((Finset.range (S + 1)).erase jstar).filter (fun j => j < jstar),
            (if j < jstar then jstar - j else j - jstar).factorization p =
            (Nat.factorial jstar).factorization p := by
          rw [← sum_Icc_factorization_eq_factorial jstar p]
          refine Finset.sum_bij (fun j _ => jstar - j) ?_ ?_ ?_ ?_
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            omega
          · intro k hk
            have hk' := Finset.mem_Icc.mp hk
            refine ⟨jstar - k, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
            omega
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            simp [hlt]
        have hright : ∑ j ∈ ((Finset.range (S + 1)).erase jstar).filter (fun j => ¬ j < jstar),
            (if j < jstar then jstar - j else j - jstar).factorization p =
            (Nat.factorial (S - jstar)).factorization p := by
          rw [← sum_Icc_factorization_eq_factorial (S - jstar) p]
          refine Finset.sum_bij (fun j _ => j - jstar) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hj
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hj₁ hj₂
            omega
          · intro k hk
            have hk' := Finset.mem_Icc.mp hk
            refine ⟨jstar + k, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
            omega
          · intro j hj
            have hnot := (Finset.mem_filter.mp hj).2
            simp [hnot]
        rw [hleft, hright]
        have hdvd_fac : Nat.factorial jstar * Nat.factorial (S - jstar) ∣ Nat.factorial S :=
          ⟨Nat.choose S jstar, by
            rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hjstarS]⟩
        have hle_fac := (Nat.factorization_le_iff_dvd
          (mul_ne_zero (ne_of_gt (Nat.factorial_pos jstar)) (ne_of_gt (Nat.factorial_pos (S - jstar))))
          (ne_of_gt (Nat.factorial_pos S))).mpr hdvd_fac p
        rw [Nat.factorization_mul (ne_of_gt (Nat.factorial_pos jstar))
          (ne_of_gt (Nat.factorial_pos (S - jstar))), Finsupp.add_apply] at hle_fac
        exact hle_fac
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime A hp]; exact Nat.zero_le _

lemma pierce_const_drop_x_pow_lt (a x0 h S : ℕ) (hS : 1 ≤ S) (hh : 1 ≤ h)
    (hx_pos : ∀ j, j ≤ S → 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x0))
    (hconst : ∀ j, j ≤ S →
      ((fun y => if y = 0 then 0 else a % y)^[j] x0) -
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) = h) :
    ((fun y => if y = 0 then 0 else a % y)^[S] x0) ^ (S + 1) <
      (Nat.gcd x0 h) ^ S * Nat.factorial S * (a + h) := by
  have hx_eq : ∀ j ≤ S, ((fun y => if y = 0 then 0 else a % y)^[j] x0) = x0 - j * h := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_pos := hx_pos j (by omega)
      have hprev := ih (by omega)
      have hsucc := iter_succ_of_pos a x0 j hj_pos
      have hdrop := hconst j (by omega)
      have hmod_lt := Nat.mod_lt a hj_pos
      rw [hsucc]
      have hsub1 : a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) =
          ((fun y => if y = 0 then 0 else a % y)^[j] x0) - h := by omega
      rw [hsub1, hprev, Nat.succ_mul]
      omega
  have hx_dvd : ∀ j ≤ S, (x0 - j * h) ∣ (a + h) := by
    intro j hj
    have hj_pos := hx_pos j hj
    have hxj := hx_eq j hj
    have hdrop := hconst j hj
    have hdm : ((fun y => if y = 0 then 0 else a % y)^[j] x0) *
        (a / ((fun y => if y = 0 then 0 else a % y)^[j] x0)) +
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) = a :=
      Nat.div_add_mod a _
    have hmod_le : a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) ≤
        ((fun y => if y = 0 then 0 else a % y)^[j] x0) := le_of_lt (Nat.mod_lt a hj_pos)
    refine ⟨a / ((fun y => if y = 0 then 0 else a % y)^[j] x0) + 1, ?_⟩
    rw [← hxj, Nat.mul_add, Nat.mul_one]
    omega
  set g := Nat.gcd x0 h
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x0 hh
  set u := x0 / g
  set v := h / g
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hgu : g * u = x0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left x0 h)
  have hgv : g * v = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right x0 h)
  have hg_dvd_ah : g ∣ (a + h) := dvd_trans (Nat.gcd_dvd_left x0 h) (by simpa using hx_dvd 0 (Nat.zero_le S))
  set M := (a + h) / g
  have hgM : g * M = a + h := Nat.mul_div_cancel' hg_dvd_ah
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_ah) hg_pos
  have hxj_fac : ∀ j ≤ S, x0 - j * h = g * (u - j * v) := by
    intro j _
    rw [Nat.mul_sub_left_distrib, hgu, ← Nat.mul_assoc, Nat.mul_comm g j, Nat.mul_assoc, hgv]
  have hu_pos : ∀ j ≤ S, 0 < u - j * v := by
    intro j hj
    have h1 := hx_pos j hj
    rw [hx_eq j hj, hxj_fac j hj] at h1
    exact Nat.pos_of_mul_pos_left h1
  have hu_dvd : ∀ j ≤ S, (u - j * v) ∣ M := by
    intro j hj
    have h1 := hx_dvd j hj
    rw [hxj_fac j hj, ← hgM] at h1
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
  have hdvd_prod := ap_prod_dvd_factorial_mul_of_dvd u v S M hcop hu_pos hM_pos hu_dvd
  have hle_prod : (∏ j ∈ Finset.range (S + 1), (u - j * v)) ≤ Nat.factorial S * M :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos S) hM_pos) hdvd_prod
  have hprod_mul : ∏ j ∈ Finset.range (S + 1), (x0 - j * h) =
      g ^ (S + 1) * ∏ j ∈ Finset.range (S + 1), (u - j * v) := by
    calc ∏ j ∈ Finset.range (S + 1), (x0 - j * h)
        = ∏ j ∈ Finset.range (S + 1), (g * (u - j * v)) :=
          Finset.prod_congr rfl (fun j hj => hxj_fac j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = (∏ _j ∈ Finset.range (S + 1), g) * ∏ j ∈ Finset.range (S + 1), (u - j * v) :=
          Finset.prod_mul_distrib
      _ = g ^ (S + 1) * ∏ j ∈ Finset.range (S + 1), (u - j * v) := by
          rw [Finset.prod_const, Finset.card_range]
  have hprod_le : ∏ j ∈ Finset.range (S + 1), (x0 - j * h) ≤ g ^ S * Nat.factorial S * (a + h) := by
    calc ∏ j ∈ Finset.range (S + 1), (x0 - j * h)
        = g ^ (S + 1) * ∏ j ∈ Finset.range (S + 1), (u - j * v) := hprod_mul
      _ ≤ g ^ (S + 1) * (Nat.factorial S * M) := Nat.mul_le_mul_left _ hle_prod
      _ = g ^ S * Nat.factorial S * (g * M) := by rw [pow_succ]; ring
      _ = g ^ S * Nat.factorial S * (a + h) := by rw [hgM]
  have hxS_lt_prod : (x0 - S * h) ^ (S + 1) < ∏ j ∈ Finset.range (S + 1), (x0 - j * h) := by
    have h0_mem : 0 ∈ Finset.range (S + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ h0_mem, pow_succ']
    have hlt0 : x0 - S * h < x0 - 0 * h := by
      have hposS := hx_pos S (le_refl S)
      rw [hx_eq S (le_refl S)] at hposS
      have : 1 ≤ S * h := Nat.mul_pos hS hh
      omega
    have hrest_ge : (x0 - S * h) ^ S ≤ ∏ j ∈ (Finset.range (S + 1)).erase 0, (x0 - j * h) := by
      have hcard : ((Finset.range (S + 1)).erase 0).card = S := by
        rw [Finset.card_erase_of_mem h0_mem, Finset.card_range]; omega
      calc (x0 - S * h) ^ S
          = ∏ _j ∈ (Finset.range (S + 1)).erase 0, (x0 - S * h) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ (Finset.range (S + 1)).erase 0, (x0 - j * h) :=
            Finset.prod_le_prod' (fun j hj => by
              have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
              exact Nat.sub_le_sub_left (Nat.mul_le_mul_right h hjS) x0)
    have hrest_pos : 0 < ∏ j ∈ (Finset.range (S + 1)).erase 0, (x0 - j * h) :=
      Finset.prod_pos (fun j hj => by
        have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
        rw [← hx_eq j hjS]; exact hx_pos j hjS)
    have hpow_pos : 0 < (x0 - S * h) ^ S := by
      have := hx_pos S (le_refl S); rw [hx_eq S (le_refl S)] at this; positivity
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest_ge) (Nat.mul_lt_mul_of_pos_right hlt0 hrest_pos)
  rw [hx_eq S (le_refl S)]
  exact lt_of_lt_of_le hxS_lt_prod hprod_le

/-! ### Part 4: Arbitrary-(K, W) Window Tiny-Drop Collapse & Halving -/

lemma card_large_drop_K_le (a b K : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) (hK : 1 ≤ K) :
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
          (((fun y => if y = 0 then 0 else a % y)^[k] b) -
            a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (K * L))).card ≤
      2 * K * L ^ 2 := by
  dsimp only
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  let S := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
        (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (K * L))
  change S.card ≤ 2 * K * L ^ 2
  by_cases hS0 : S.card = 0
  · omega
  · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hS_ne
    have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
    have hxm_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[m] b) :=
      (Finset.mem_filter.mp hm_mem).2.1
    set S' := S.erase m
    have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one hm_mem
    have hS'_sub : S' ⊆ Finset.range m := by
      intro k hk
      rw [Finset.mem_erase] at hk
      have hle : k ≤ m := Finset.le_max' S k hk.2
      rw [Finset.mem_range]; omega
    have hKL_ge2 : 2 ≤ K * L := by
      have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2
      omega
    have hprod_le : ∀ n, n ≤ m →
        (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) ≤
          (b : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) ^ ((S' ∩ Finset.range n).card) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hxn_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
          lt_of_lt_of_le hxm_pos (iter_antitone a b n m (by omega))
        have hsucc_eq : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) =
            a % ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
          iter_succ_of_pos a b n hxn_pos
        have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K * L)
        have hfac_nn : (0 : ℝ) ≤ 1 - 1 / ((K * L : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K * L)
          rw [sub_nonneg, div_le_one hKL_pos]; exact this
        by_cases hnS : n ∈ S'
        · have hinter : S' ∩ Finset.range (n + 1) = insert n (S' ∩ Finset.range n) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, hxn⟩
              by_cases hxe : x = n
              · exact Or.inl hxe
              · exact Or.inr ⟨hxS, by omega⟩
            · rintro (rfl | ⟨hxS, hxn⟩)
              · exact ⟨hnS, by omega⟩
              · exact ⟨hxS, by omega⟩
          have hnotmem : n ∉ S' ∩ Finset.range n := by simp
          rw [hinter, Finset.card_insert_of_notMem hnotmem, pow_succ]
          have hdrop := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hnS)).2.2
          have hmod_le : a % ((fun y => if y = 0 then 0 else a % y)^[n] b) ≤
              ((fun y => if y = 0 then 0 else a % y)^[n] b) := le_of_lt (Nat.mod_lt a hxn_pos)
          have hdropR : (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) ≤
              ((((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) -
                ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ)) *
                ((K * L : ℕ) : ℝ) := by
            have hsub : ((((fun y => if y = 0 then 0 else a % y)^[n] b) -
                a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) =
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) -
                  ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) :=
              Nat.cast_sub hmod_le
            rw [← hsub]; exact_mod_cast hdrop
          have hstepR : (((fun y => if y = 0 then 0 else a % y)^[n + 1] b) : ℝ) ≤
              (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                (1 - 1 / ((K * L : ℕ) : ℝ)) := by
            rw [hsucc_eq]
            have h1 : ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) *
                ((K * L : ℕ) : ℝ) ≤
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                  (((K * L : ℕ) : ℝ) - 1) := by linarith only [hdropR]
            have hKL_ne : ((K * L : ℕ) : ℝ) ≠ 0 := ne_of_gt hKL_pos
            have h2 : (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                (1 - 1 / ((K * L : ℕ) : ℝ)) =
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                  (((K * L : ℕ) : ℝ) - 1) / ((K * L : ℕ) : ℝ) := by field_simp
            rw [h2, le_div_iff₀ hKL_pos]; exact h1
          calc (((fun y => if y = 0 then 0 else a % y)^[n + 1] b) : ℝ)
              ≤ (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                  (1 - 1 / ((K * L : ℕ) : ℝ)) := hstepR
            _ ≤ ((b : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) ^ (S' ∩ Finset.range n).card) *
                  (1 - 1 / ((K * L : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hprev hfac_nn
            _ = (b : ℝ) * ((1 - 1 / ((K * L : ℕ) : ℝ)) ^ (S' ∩ Finset.range n).card *
                  (1 - 1 / ((K * L : ℕ) : ℝ))) := by ring
        · have hinter : S' ∩ Finset.range (n + 1) = S' ∩ Finset.range n := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range]
            constructor
            · rintro ⟨hxS, hxn⟩
              have : x ≠ n := fun h => hnS (h ▸ hxS)
              exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxn⟩; exact ⟨hxS, by omega⟩
          rw [hinter]
          have hstepN : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) ≤
              ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
            iter_antitone a b n (n + 1) (by omega)
          exact le_trans (by exact_mod_cast hstepN) hprev
    have hm_bound := hprod_le m (le_refl m)
    rw [Finset.inter_eq_left.mpr hS'_sub] at hm_bound
    have hxm_ge1 : (1 : ℝ) ≤ (((fun y => if y = 0 then 0 else a % y)^[m] b) : ℝ) := by
      exact_mod_cast hxm_pos
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K * L)
    have h1_le_exp : 1 - 1 / ((K * L : ℕ) : ℝ) ≤ Real.exp (-(1 / ((K * L : ℕ) : ℝ))) := by
      have h := Real.add_one_le_exp (-(1 / ((K * L : ℕ) : ℝ))); linarith only [h]
    have hfac_nn : (0 : ℝ) ≤ 1 - 1 / ((K * L : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K * L)
      rw [sub_nonneg, div_le_one hKL_pos]; exact this
    have hpow_exp : (1 - 1 / ((K * L : ℕ) : ℝ)) ^ S'.card ≤
        Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by
      calc (1 - 1 / ((K * L : ℕ) : ℝ)) ^ S'.card
          ≤ (Real.exp (-(1 / ((K * L : ℕ) : ℝ)))) ^ S'.card :=
            pow_le_pow_left₀ hfac_nn h1_le_exp S'.card
        _ = Real.exp ((S'.card : ℝ) * (-(1 / ((K * L : ℕ) : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by congr 1; ring
    have hb_lt_a : (b : ℝ) < (a : ℝ) := by exact_mod_cast hba
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have h1_lt : (1 : ℝ) < (a : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (b : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) :=
        le_trans hxm_ge1 (le_trans hm_bound (mul_le_mul_of_nonneg_left hpow_exp (le_of_lt hb_pos)))
      have h2 : (b : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) <
          (a : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_right hb_lt_a (Real.exp_pos _)
      linarith only [h1, h2]
    have hlog_lt : (S'.card : ℝ) / ((K * L : ℕ) : ℝ) < Real.log (a : ℝ) := by
      have h3 : Real.exp ((S'.card : ℝ) / ((K * L : ℕ) : ℝ)) < (a : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right h1_lt (Real.exp_pos ((S'.card : ℝ) / ((K * L : ℕ) : ℝ)))
        rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
        have hzero : -(S'.card : ℝ) / ((K * L : ℕ) : ℝ) + (S'.card : ℝ) / ((K * L : ℕ) : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one] at hmul; exact hmul
      have h4 := Real.log_lt_log (Real.exp_pos _) h3
      rw [Real.log_exp] at h4; exact h4
    have ha_lt_pow : (a : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hloga_lt : Real.log (a : ℝ) < ((L + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) ha_lt_pow
    have hlog2_lt : Real.log (2 : ℝ) < (7 : ℝ) / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hloga_lt2 : Real.log (a : ℝ) < ((L : ℝ) + 1) * ((7 : ℝ) / 10) := by
      have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hlog2_lt hL1_pos
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hmul hloga_lt; linarith only [hloga_lt, hmul]
    have hS'_lt : (S'.card : ℝ) < ((K * L : ℕ) : ℝ) * (((L : ℝ) + 1) * ((7 : ℝ) / 10)) := by
      have h2 := (div_lt_iff₀ hKL_pos).mp (lt_trans hlog_lt hloga_lt2)
      linarith only [h2]
    have hfinalR : (S.card : ℝ) ≤ (2 * K * L ^ 2 : ℕ) := by
      have hS_eq : (S.card : ℝ) = (S'.card : ℝ) + 1 := by exact_mod_cast hS'_card.symm
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      push_cast at hS'_lt ⊢
      nlinarith
    exact_mod_cast hfinalR

lemma iter_pos_add_le_b (a b n : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[n] b) + n ≤ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
      lt_of_lt_of_le hpos (iter_antitone a b n (n + 1) (by omega))
    have hlt := iter_strict_dec_of_pos a b n (n + 1) (by omega) hpos
    have := ih hp
    omega

lemma card_bad_drop_W_le (a b K W : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) (hK : 1 ≤ K) :
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
          a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))).card ≤ 2 * W * K * L ^ 2 := by
  dsimp only
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL1 : 1 ≤ K * L := by
    have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2; omega
  let Sbad := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
        a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
  let Slarge := (Finset.range b).filter (fun e =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[e] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[e] b) ≤
        (((fun y => if y = 0 then 0 else a % y)^[e] b) -
          a % ((fun y => if y = 0 then 0 else a % y)^[e] b)) * (K * L))
  change Sbad.card ≤ 2 * W * K * L ^ 2
  have hsub : Sbad ⊆ (Finset.range W).biUnion (fun j => Slarge.image (fun e => e - j)) := by
    intro k hk
    simp only [Sbad, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxk_pos, hnot⟩
    push Not at hnot
    obtain ⟨j0, hj0W, hj0_fail⟩ := hnot
    have hex_good : ∃ j < W, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ≤
          (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
            a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) := by
      by_cases hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j0] b)
      · exact ⟨j0, hj0W, hpos, hj0_fail⟩
      · have hex_last : ∀ n, ((fun y => if y = 0 then 0 else a % y)^[k + n] b) = 0 →
            ∃ j < n, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
              ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) = 0 := by
          intro n
          induction n with
          | zero => intro h0; simp at h0; omega
          | succ n ihn =>
            intro h0
            by_cases hprev : ((fun y => if y = 0 then 0 else a % y)^[k + n] b) = 0
            · obtain ⟨j, hjn, hp, hz⟩ := ihn hprev; exact ⟨j, by omega, hp, hz⟩
            · exact ⟨n, by omega, by omega, h0⟩
        obtain ⟨j, hjj0, hjp, hjz⟩ := hex_last j0 (by omega)
        have hmod0 : a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by
          rw [← iter_succ_of_pos a b (k + j) hjp]; exact hjz
        refine ⟨j, by omega, hjp, ?_⟩
        rw [hmod0, Nat.sub_zero]
        exact Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨j, hjW, hjp, hjfail⟩ := hex_good
    have hkj_lt_b : k + j < b := by have := iter_pos_add_le_b a b (k + j) hjp; omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hjW, Finset.mem_image.mpr ⟨k + j, ?_, by omega⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj_lt_b, hjp, hjfail⟩
  calc Sbad.card
      ≤ ((Finset.range W).biUnion (fun j => Slarge.image (fun e => e - j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range W, (Slarge.image (fun e => e - j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range W, Slarge.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = W * Slarge.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ W * (2 * K * L ^ 2) := Nat.mul_le_mul_left W (card_large_drop_K_le a b K ha hb1 hba hK)
    _ = 2 * W * K * L ^ 2 := by ring

lemma pierce_window_x_lt_two (a b k N M : ℕ)
    (hMN : 2 * N ≤ M) (hM2 : 2 ≤ M)
    (hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (hwin : ∀ j < N, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
      a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M <
      ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) :
    ∀ j ≤ N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) <
        2 * ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
  have hind : ∀ j ≤ N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
      (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M ≤
        j * ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      (1 ≤ j → (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M <
        j * ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by
    intro j
    induction j with
    | zero => intro _; simp [hxk_pos]
    | succ j ih =>
      intro hjN
      obtain ⟨hj_pos, hj_le, _⟩ := ih (by omega)
      have hstep := hwin j (by omega)
      have hmod_pos : 0 < a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        by_contra h0
        have heq0 : a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
        rw [heq0, Nat.sub_zero] at hstep
        have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) * 1 ≤
            ((fun y => if y = 0 then 0 else a % y)^[k + j] b) * M :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hsucc : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) =
          a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        rw [show k + (j + 1) = (k + j) + 1 by omega]
        exact iter_succ_of_pos a b (k + j) hj_pos
      have hanti1 := iter_antitone a b k (k + j) (by omega)
      have hanti2 := iter_antitone a b (k + j) (k + (j + 1)) (by omega)
      have hlt_k : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M <
          ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        rw [hsucc]; exact lt_of_lt_of_le hstep hanti1
      have hsum_eq : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M =
          (((fun y => if y = 0 then 0 else a % y)^[k] b) -
            ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M +
          (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
            ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M := by
        rw [← Nat.add_mul]; congr 1; omega
      have hstrict : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M <
          (j + 1) * ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        rw [hsum_eq, Nat.succ_mul]; omega
      exact ⟨by rw [hsucc]; exact hmod_pos, le_of_lt hstrict, fun _ => hstrict⟩
  intro j hjN
  obtain ⟨hjp, _, hj_lt⟩ := hind j hjN
  refine ⟨hjp, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp; omega
  · have hlt := hj_lt (by omega)
    have hle1 : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (2 * N) ≤
        (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M :=
      Nat.mul_le_mul_left _ hMN
    have hle2 : j * ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
        N * ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
      Nat.mul_le_mul_right _ hjN
    have hltN : (2 * (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b))) * N <
        ((fun y => if y = 0 then 0 else a % y)^[k] b) * N := by
      have h1 : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (2 * N) <
          N * ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt hle2)
      nlinarith
    have h2sub : 2 * (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) <
        ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
      Nat.lt_of_mul_lt_mul_right hltN
    have hanti := iter_antitone a b k (k + j) (by omega)
    omega

/-! ### Part 5: Crossing Bounds, Acyclic Exit-Charging, and Assembly -/

lemma card_cross_pow_le_one (a b p T : ℕ) :
    ((Finset.range b).filter (fun k =>
      T < ((fun y => if y = 0 then 0 else a % y)^[k] b) ^ p ∧
        ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ^ p ≤ T)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle : ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
        ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) :=
      iter_antitone a b (i + 1) j (by omega)
    have hpow := Nat.pow_le_pow_left hle p
    omega
  · have hle : ((fun y => if y = 0 then 0 else a % y)^[i] b) ≤
        ((fun y => if y = 0 then 0 else a % y)^[j + 1] b) :=
      iter_antitone a b (j + 1) i (by omega)
    have hpow := Nat.pow_le_pow_left hle p
    omega

lemma card_cross_val_le_one (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      V < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ≤ V)).card ≤ 1 := by
  have h := card_cross_pow_le_one a b 1 V
  simpa only [pow_one] using h

lemma exists_first_not_mem (S : Finset ℕ) (k N : ℕ) (hk : k ∈ S)
    (hnot : ∃ j ≤ N, k + j ∉ S) :
    ∃ j ≤ N, 1 ≤ j ∧ k + j ∉ S ∧ ∀ i < j, k + i ∈ S := by
  induction N with
  | zero =>
    obtain ⟨j, hj0, hjn⟩ := hnot
    have : j = 0 := by omega
    subst this; simp at hjn; exact (hjn hk).elim
  | succ N ih =>
    by_cases hprev : ∃ j ≤ N, k + j ∉ S
    · obtain ⟨j, hjN, hj1, hjn, hall⟩ := ih hprev
      exact ⟨j, by omega, hj1, hjn, hall⟩
    · push Not at hprev
      obtain ⟨j, hjS, hjn⟩ := hnot
      have hj_eq : j = N + 1 := by
        by_contra hne; exact hjn (hprev j (by omega))
      subst hj_eq
      exact ⟨N + 1, le_refl _, by omega, hjn, fun i hi => hprev i (by omega)⟩

lemma exists_cross_pow_in_window (a b k t p T : ℕ)
    (hhi : T < ((fun y => if y = 0 then 0 else a % y)^[k] b) ^ p)
    (hlo : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ^ p ≤ T) :
    ∃ i < t, T < ((fun y => if y = 0 then 0 else a % y)^[k + i] b) ^ p ∧
      ((fun y => if y = 0 then 0 else a % y)^[k + i + 1] b) ^ p ≤ T := by
  induction t with
  | zero => simp at hlo; omega
  | succ t ih =>
    by_cases hmid : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ^ p ≤ T
    · obtain ⟨i, hit, h1, h2⟩ := ih hmid
      exact ⟨i, by omega, h1, h2⟩
    · refine ⟨t, by omega, by omega, ?_⟩
      simpa [Nat.add_assoc] using hlo

lemma elim_plat_mid (a b S H K W W0 : ℕ)
    (ha : 4 ≤ a) (hS : 1 ≤ S) (hH : 1 ≤ H)
    (hK_big : S + 4 ≤ K) (hW_big : W0 + S + 4 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    let GoodH1 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
        (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a)
    let BadPlatPass := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) = iter k - a % iter k ∧
        (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
        2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
          (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
    BadPlatPass.card ≤ S * GoodH1.card + 2 * S := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL_ge : 2 * S ≤ K * L := by
    have : (S + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_big hL2
    omega
  have hKL2 : 2 ≤ K * L := by omega
  let GoodH1 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a)
  let BadPlatPass := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
      2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
        (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
  let CrossL := (Finset.range b).filter (fun c => L ^ 2 < iter c ∧ iter (c + 1) ≤ L ^ 2)
  let Cross3 := (Finset.range b).filter (fun c => a < (iter c) ^ 3 ∧ (iter (c + 1)) ^ 3 ≤ a)
  change BadPlatPass.card ≤ S * GoodH1.card + 2 * S
  have hsub : BadPlatPass ⊆
      ((Finset.range S).biUnion (fun j => GoodH1.image (fun m => m - j))) ∪
      ((Finset.range S).biUnion (fun i => CrossL.image (fun c => c - i))) ∪
      ((Finset.range S).biUnion (fun i => Cross3.image (fun c => c - i))) := by
    intro k hk
    simp only [BadPlatPass, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hx2, hwin, hHlt, hceq, h32, hfail_gcd⟩
    set h := iter k - a % iter k
    have hh1 : 1 ≤ h := by omega
    have hxk_pos : 0 < iter k := by omega
    have hwinS := pierce_window_x_lt_two a b k S (K * L) hKL_ge hKL2 hxk_pos
      (fun j hj => hwin j (by omega))
    have hex_neq : ∃ t ≤ S, iter (k + t) - a % iter (k + t) ≠ h := by
      by_contra hall
      push Not at hall
      have hpos' : ∀ j ≤ S, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
        intro j hj; rw [← iter_add a b k j]; exact (hwinS j hj).1
      have hconst' : ∀ j ≤ S,
          ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) -
            a % ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) = h := by
        intro j hj; rw [← iter_add a b k j]; exact hall j hj
      have hbound := pierce_const_drop_x_pow_lt a (iter k) h S hS hh1 hpos' hconst'
      rw [← iter_add a b k S] at hbound
      have hhalf : iter k < 2 * iter (k + S) := (hwinS S (le_refl S)).2
      have hpow_lt : (iter k) ^ (S + 1) < (2 * iter (k + S)) ^ (S + 1) :=
        Nat.pow_lt_pow_left hhalf (by omega)
      rw [Nat.mul_pow] at hpow_lt
      have hmul_lt : 2 ^ (S + 1) * (iter (k + S)) ^ (S + 1) <
          2 ^ (S + 1) * ((Nat.gcd (iter k) h) ^ S * Nat.factorial S * (a + h)) :=
        Nat.mul_lt_mul_of_pos_left hbound (by positivity)
      have hfinal_lt : (iter k) ^ (S + 1) <
          2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) h) ^ S * (a + h) := by
        have hrew : 2 ^ (S + 1) * ((Nat.gcd (iter k) h) ^ S * Nat.factorial S * (a + h)) =
            2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) h) ^ S * (a + h) := by ring
        rw [← hrew]; exact lt_trans hpow_lt hmul_lt
      omega
    let Ssame := (Finset.range (k + S + 1)).filter (fun n => iter n - a % iter n = h)
    have hk_in : k ∈ Ssame := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    have hnot_in : ∃ t ≤ S, k + t ∉ Ssame := by
      obtain ⟨t, htS, htne⟩ := hex_neq
      exact ⟨t, htS, fun hm => htne (Finset.mem_filter.mp hm).2⟩
    obtain ⟨t, htS, ht1, ht_not, hall_in⟩ := exists_first_not_mem Ssame k S hk_in hnot_in
    have ht2 : 2 ≤ t := by
      by_contra hlt2
      have ht_eq1 : t = 1 := by omega
      subst ht_eq1
      apply ht_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have h1 : iter (k + 1) = a % iter k := iter_succ_of_pos a b k hxk_pos
      rw [h1]; exact hceq
    set j := t - 1
    have hjS : j < S := by omega
    set m := k + j
    have hm_pos : 0 < iter m := (hwinS j (by omega)).1
    have hm_lt_b : m < b := by have hle : iter m + m ≤ b := iter_pos_add_le_b a b m hm_pos; omega
    have hm_drop : iter m - a % iter m = h := (Finset.mem_filter.mp (hall_in j (by omega))).2
    have hm_next_ne : a % iter m - a % (a % iter m) ≠ iter m - a % iter m := by
      have hsucc : iter (m + 1) = a % iter m := iter_succ_of_pos a b m hm_pos
      have hm1_eq : m + 1 = k + t := by omega
      rw [hm_drop, ← hsucc, hm1_eq]
      intro heq
      exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
    by_cases hmL : iter m ≤ L ^ 2
    · obtain ⟨i, hij, h1, h2⟩ :=
        exists_cross_pow_in_window a b k j 1 (L ^ 2) (by simpa using hxL) (by simpa using hmL)
      simp only [pow_one] at h1 h2
      have hki_pos : 0 < iter (k + i) := (hwinS i (by omega)).1
      have hki_lt_b : k + i < b := by
        have hle : iter (k + i) + (k + i) ≤ b := iter_pos_add_le_b a b (k + i) hki_pos; omega
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + i, ?_, by omega⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki_lt_b, h1, h2⟩
    · push Not at hmL
      by_cases hm3 : (iter m) ^ 3 ≤ a
      · obtain ⟨i, hij, h1, h2⟩ := exists_cross_pow_in_window a b k j 3 a hx3 hm3
        have hki_pos : 0 < iter (k + i) := (hwinS i (by omega)).1
        have hki_lt_b : k + i < b := by
          have hle : iter (k + i) + (k + i) ≤ b := iter_pos_add_le_b a b (k + i) hki_pos; omega
        refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + i, ?_, by omega⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki_lt_b, h1, h2⟩
      · push Not at hm3
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr hjS, Finset.mem_image.mpr ⟨m, ?_, by omega⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hm3, ?_, ?_, ?_, hm_next_ne, ?_⟩
        · exact le_trans (Nat.pow_le_pow_left (iter_antitone a b k m (by omega)) 2) hx2
        · intro i hiW0
          have heq : m + i = k + (j + i) := by omega
          rw [heq]; exact hwin (j + i) (by omega)
        · rw [hm_drop]; exact hHlt
        · rw [hm_drop]
          exact lt_of_le_of_lt (Nat.pow_le_pow_left (iter_antitone a b k m (by omega)) 3) h32
  have h1 : ((Finset.range S).biUnion (fun j => GoodH1.image (fun m => m - j))).card ≤ S * GoodH1.card := by
    calc ((Finset.range S).biUnion (fun j => GoodH1.image (fun m => m - j))).card
        ≤ ∑ j ∈ Finset.range S, (GoodH1.image (fun m => m - j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range S, GoodH1.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = S * GoodH1.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ((Finset.range S).biUnion (fun i => CrossL.image (fun c => c - i))).card ≤ S := by
    calc ((Finset.range S).biUnion (fun i => CrossL.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range S, (CrossL.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range S, CrossL.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range S, 1 := Finset.sum_le_sum (fun _ _ => card_cross_val_le_one a b (L ^ 2))
      _ = S := by simp
  have h3 : ((Finset.range S).biUnion (fun i => Cross3.image (fun c => c - i))).card ≤ S := by
    calc ((Finset.range S).biUnion (fun i => Cross3.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range S, (Cross3.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range S, Cross3.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range S, 1 := Finset.sum_le_sum (fun _ _ => card_cross_pow_le_one a b 3 a)
      _ = S := by simp
  have htot := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)) h3))
  linarith

lemma elim_r2_divdiff (a b S H K W W0 : ℕ)
    (ha : 4 ≤ a) (hH : 1 ≤ H)
    (hK_big : S + 4 ≤ K) (hW_big : W0 + S + 4 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    let T2 := 32 * H ^ 3 * a
    let GoodH1 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
        (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a)
    let GoodH2 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) = iter k - a % iter k ∧
        (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
        (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
          (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k)))
    let BadPlatPass := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) = iter k - a % iter k ∧
        (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
        2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
          (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
    let BadWin := (Finset.range b).filter (fun k =>
      0 < iter k ∧ ¬ (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)))
    let BadR2 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ T2 < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        32 * (iter k - a % iter k) ^ 3 * a ≤ (iter k) ^ 3)
    BadR2.card ≤ 2 * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2) := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  set T2 := 32 * H ^ 3 * a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL_ge : 2 * 2 ≤ K * L := by
    have : (S + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_big hL2
    omega
  have hKL2 : 2 ≤ K * L := by omega
  have ha_le_T2 : a ≤ T2 := by
    have h1 : 1 ≤ 32 * H ^ 3 := by
      have : 1 ≤ H ^ 3 := Nat.one_le_pow 3 H hH; omega
    calc a = 1 * a := (one_mul a).symm
      _ ≤ 32 * H ^ 3 * a := Nat.mul_le_mul_right a h1
  let GoodH1 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a)
  let GoodH2 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
      (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
        (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k)))
  let BadPlatPass := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
      2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
        (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
  let BadWin := (Finset.range b).filter (fun k =>
    0 < iter k ∧ ¬ (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)))
  let BadR2 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ T2 < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      32 * (iter k - a % iter k) ^ 3 * a ≤ (iter k) ^ 3)
  let CrossL := (Finset.range b).filter (fun c => L ^ 2 < iter c ∧ iter (c + 1) ≤ L ^ 2)
  let CrossT := (Finset.range b).filter (fun c => T2 < (iter c) ^ 3 ∧ (iter (c + 1)) ^ 3 ≤ T2)
  let ExitSet := GoodH1 ∪ GoodH2 ∪ BadPlatPass ∪ BadWin
  change BadR2.card ≤ 2 * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2)
  have hsub : BadR2 ⊆
      ((Finset.Icc 1 2).biUnion (fun j => ExitSet.image (fun m => m - j))) ∪
      ((Finset.range 2).biUnion (fun i => CrossL.image (fun c => c - i))) ∪
      ((Finset.range 2).biUnion (fun i => CrossT.image (fun c => c - i))) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    rcases hk'.2 with ⟨hxL, hxT2, hx2, hwin, hfail⟩
    have hxk_pos : 0 < iter k := by omega
    have hwin2 := pierce_window_x_lt_two a b k 2 (K * L) hKL_ge hKL2 hxk_pos
      (fun j hj => hwin j (by omega))
    -- No 3 consecutive steps can all lie in BadR2!
    have hex_not : ∃ j ≤ 2, k + j ∉ BadR2 := by
      by_contra hall
      push Not at hall
      have hne_rng : (Finset.range 3).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
        Finset.exists_max_image (Finset.range 3) (fun j => iter (k + j) - a % iter (k + j)) hne_rng
      have hjstar_le : jstar ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjstar_mem)
      set Hmax := iter (k + jstar) - a % iter (k + jstar)
      have hHmax_pos : 1 ≤ Hmax := by
        have hpos_js : 0 < iter (k + jstar) := (hwin2 jstar hjstar_le).1
        have hmod_lt : a % iter (k + jstar) < iter (k + jstar) := Nat.mod_lt a hpos_js
        omega
      have hpos' : ∀ j ≤ 2, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
        intro j hj; rw [← iter_add a b k j]; exact (hwin2 j hj).1
      have hhle' : ∀ j ≤ 2,
          ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) -
            a % ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) ≤ Hmax := by
        intro j hj; rw [← iter_add a b k j]
        exact hjstar_max j (Finset.mem_range.mpr (by omega))
      have hdivdiff_raw := pierce_low_divdiff_r2_x_cube_le a (iter k) Hmax hHmax_pos hx2 hpos' hhle'
      have hdivdiff : (iter (k + 2)) ^ 3 ≤ 4 * Hmax ^ 3 * a := by
        have hiter_eq : ((fun y => if y = 0 then 0 else a % y)^[2] (iter k)) = iter (k + 2) :=
          (iter_add a b k 2).symm
        rw [hiter_eq] at hdivdiff_raw
        exact hdivdiff_raw
      have hhalf : iter k < 2 * iter (k + 2) := (hwin2 2 (le_refl 2)).2
      have hpow_lt : (iter k) ^ 3 < (2 * iter (k + 2)) ^ 3 :=
        Nat.pow_lt_pow_left hhalf (by omega)
      have hmul_le : (2 * iter (k + 2)) ^ 3 ≤ 32 * Hmax ^ 3 * a := by
        have h1 : (2 * iter (k + 2)) ^ 3 = 8 * (iter (k + 2)) ^ 3 := by ring
        have h2 : 8 * (4 * Hmax ^ 3 * a) = 32 * Hmax ^ 3 * a := by ring
        have h3 := Nat.mul_le_mul_left 8 hdivdiff
        omega
      have hjs_fail : 32 * Hmax ^ 3 * a ≤ (iter (k + jstar)) ^ 3 :=
        (Finset.mem_filter.mp (hall jstar hjstar_le)).2.2.2.2.2
      have hjs_le_k : (iter (k + jstar)) ^ 3 ≤ (iter k) ^ 3 :=
        Nat.pow_le_pow_left (iter_antitone a b k (k + jstar) (by omega)) 3
      omega
    obtain ⟨j, hj2, hj1, hm_not, hall_in⟩ := exists_first_not_mem BadR2 k 2 hk hex_not
    set m := k + j
    have hm_pos : 0 < iter m := (hwin2 j hj2).1
    have hm_lt_b : m < b := by have hle : iter m + m ≤ b := iter_pos_add_le_b a b m hm_pos; omega
    have hprev_in : k + (j - 1) ∈ BadR2 := hall_in (j - 1) (by omega)
    have hprev_eq : (k + (j - 1)) + 1 = m := by omega
    have hprev' := Finset.mem_filter.mp hprev_in
    have hm2 : (iter m) ^ 2 ≤ a :=
      le_trans (Nat.pow_le_pow_left (iter_antitone a b k m (by omega)) 2) hx2
    by_cases hmL : iter m ≤ L ^ 2
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + (j - 1), ?_, by omega⟩⟩
      exact Finset.mem_filter.mpr ⟨hprev'.1, hprev'.2.1, hprev_eq ▸ hmL⟩
    · push Not at hmL
      by_cases hmT2 : (iter m) ^ 3 ≤ T2
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨j - 1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + (j - 1), ?_, by omega⟩⟩
        exact Finset.mem_filter.mpr ⟨hprev'.1, hprev'.2.2.1, hprev_eq ▸ hmT2⟩
      · push Not at hmT2
        by_cases hmWin : ∀ i < W, (iter (m + i) - a % iter (m + i)) * (K * L) < iter (m + i)
        · have hm_lt_32 : (iter m) ^ 3 < 32 * (iter m - a % iter m) ^ 3 * a := by
            by_contra hge
            push Not at hge
            exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hmT2, hm2, hmWin, hge⟩)
          have hm_Hlt : H < iter m - a % iter m := by
            by_contra hle
            push Not at hle
            have hpow_le : (iter m - a % iter m) ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hle 3
            have hT_ge : 32 * (iter m - a % iter m) ^ 3 * a ≤ T2 :=
              Nat.mul_le_mul_right a (Nat.mul_le_mul_left 32 hpow_le)
            omega
          have hm3 : a < (iter m) ^ 3 := lt_of_le_of_lt ha_le_T2 hmT2
          have hmWin0 : ∀ i < W0, (iter (m + i) - a % iter (m + i)) * (K * L) < iter (m + i) :=
            fun i hi => hmWin i (by omega)
          have hm_exit : m ∈ ExitSet := by
            by_cases hneq : a % iter m - a % (a % iter m) ≠ iter m - a % iter m
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hm3, hm2, hmWin0, hm_Hlt, hneq, hm_lt_32⟩)))
            · push Not at hneq
              by_cases hgcd : (iter m) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
                  (Nat.gcd (iter m) (iter m - a % iter m)) ^ S * (a + (iter m - a % iter m))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hm3, hm2, hmWin0, hm_Hlt, hneq, hm_lt_32, hgcd⟩)))
              · push Not at hgcd
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hm3, hm2, hmWin, hm_Hlt, hneq, hm_lt_32, hgcd⟩))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, Finset.mem_image.mpr ⟨m, hm_exit, by omega⟩⟩
        · have hm_exit : m ∈ ExitSet :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hm_pos, hmWin⟩)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, Finset.mem_image.mpr ⟨m, hm_exit, by omega⟩⟩
  have h1 : ((Finset.Icc 1 2).biUnion (fun j => ExitSet.image (fun m => m - j))).card ≤ 2 * ExitSet.card := by
    calc ((Finset.Icc 1 2).biUnion (fun j => ExitSet.image (fun m => m - j))).card
        ≤ ∑ j ∈ Finset.Icc 1 2, (ExitSet.image (fun m => m - j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc 1 2, ExitSet.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = (Finset.Icc 1 2).card * ExitSet.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * ExitSet.card := by rw [Nat.card_Icc]
  have hExit : ExitSet.card ≤ GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card := by
    dsimp only [ExitSet]
    have ha1 := Finset.card_union_le (GoodH1 ∪ GoodH2 ∪ BadPlatPass) BadWin
    have ha2 := Finset.card_union_le (GoodH1 ∪ GoodH2) BadPlatPass
    have ha3 := Finset.card_union_le GoodH1 GoodH2
    omega
  have h2 : ((Finset.range 2).biUnion (fun i => CrossL.image (fun c => c - i))).card ≤ 2 := by
    calc ((Finset.range 2).biUnion (fun i => CrossL.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range 2, (CrossL.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range 2, CrossL.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range 2, 1 := Finset.sum_le_sum (fun _ _ => card_cross_val_le_one a b (L ^ 2))
      _ = 2 := by simp
  have h3 : ((Finset.range 2).biUnion (fun i => CrossT.image (fun c => c - i))).card ≤ 2 := by
    calc ((Finset.range 2).biUnion (fun i => CrossT.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range 2, (CrossT.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range 2, CrossT.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range 2, 1 := Finset.sum_le_sum (fun _ _ => card_cross_pow_le_one a b 3 T2)
      _ = 2 := by simp
  have htot := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)) h3))
  have h1' : 2 * ExitSet.card ≤ 2 * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card) :=
    Nat.mul_le_mul_left 2 hExit
  linarith

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H1_R1.H3 := by
  rintro ⟨H1_val, hH1, K1, hK1, W1, hW1, C1, hC1⟩
  rintro ⟨S, hS1, H2_val, hH2, K2, hK2, W2, hW2, C2, hC2⟩
  set H := max H1_val H2_val
  have hH_ge1 : 1 ≤ H := le_trans hH1 (le_max_left _ _)
  set W0 := max W1 W2
  set K := max (max K1 K2) (S + 4)
  have hK_ge1 : 1 ≤ K := le_trans hK1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hK_big : S + 4 ≤ K := le_max_right _ _
  set W := W0 + S + 4
  set C_plat := S * C1 + 2 * S
  set C_win := 2 * W * K
  set C_r2 := 2 * (C1 + C2 + C_plat + C_win + 2)
  refine ⟨H, hH_ge1, C1 + C2 + C_plat + C_win + C_r2, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq_ge1 : 1 ≤ L ^ 2 := by nlinarith
  let Target := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (iter k - a % iter k) * L < iter k ∧
      (a % iter k - a % (a % iter k)) * L < a % iter k ∧
      H < iter k - a % iter k ∧ (iter k) ^ 3 < 1152 * (iter k - a % iter k) ^ 3 * a)
  let GoodH1 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a)
  let GoodH2 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
      (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
        (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k)))
  let BadPlatPass := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a ∧
      2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
        (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
  let BadWin := (Finset.range b).filter (fun k =>
    0 < iter k ∧ ¬ (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)))
  let BadR2 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ 32 * H ^ 3 * a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      32 * (iter k - a % iter k) ^ 3 * a ≤ (iter k) ^ 3)
  change Target.card ≤ (C1 + C2 + C_plat + C_win + C_r2) * L ^ 2
  have hGoodH1_le : GoodH1.card ≤ C1 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
    intro k hk
    simp only [GoodH1, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hx2, hwin, hHlt, hne, h32⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hx2, ?_, ?_, hne, h32⟩
    · intro j hjW1
      have h1 := hwin j (lt_of_lt_of_le hjW1 (le_max_left W1 W2))
      have hK1_le : K1 * L ≤ K * L :=
        Nat.mul_le_mul_right L (le_trans (le_max_left K1 K2) (le_max_left _ _))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hK1_le) h1
    · exact lt_of_le_of_lt (le_max_left H1_val H2_val) hHlt
  have hGoodH2_le : GoodH2.card ≤ C2 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
    intro k hk
    simp only [GoodH2, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hx2, hwin, hHlt, heq, h32, hgcd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hx2, ?_, ?_, heq, h32, hgcd⟩
    · intro j hjW2
      have h1 := hwin j (lt_of_lt_of_le hjW2 (le_max_right W1 W2))
      have hK2_le : K2 * L ≤ K * L :=
        Nat.mul_le_mul_right L (le_trans (le_max_right K1 K2) (le_max_left _ _))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hK2_le) h1
    · exact lt_of_le_of_lt (le_max_right H1_val H2_val) hHlt
  have hBadWin_le : BadWin.card ≤ C_win * L ^ 2 := by
    have h := card_bad_drop_W_le a b K W ha hb1 hba hK_ge1
    simpa [BadWin, C_win, iter, L, Nat.mul_assoc] using h
  have hBadPlat_le : BadPlatPass.card ≤ C_plat * L ^ 2 := by
    have h1 := elim_plat_mid a b S H K W W0 ha hS1 hH_ge1 hK_big (le_refl W)
    have h2 : S * GoodH1.card ≤ S * (C1 * L ^ 2) := Nat.mul_le_mul_left S hGoodH1_le
    have h3 : 2 * S ≤ 2 * S * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    calc BadPlatPass.card
        ≤ S * GoodH1.card + 2 * S := h1
      _ ≤ S * (C1 * L ^ 2) + 2 * S * L ^ 2 := Nat.add_le_add h2 h3
      _ = C_plat * L ^ 2 := by dsimp only [C_plat]; ring
  have hBadR2_le : BadR2.card ≤ C_r2 * L ^ 2 := by
    have h1 := elim_r2_divdiff a b S H K W W0 ha hH_ge1 hK_big (le_refl W)
    have h2_le : 2 ≤ 2 * L ^ 2 := Nat.le_mul_of_pos_right 2 (by omega)
    have hsum : GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2 ≤
        (C1 + C2 + C_plat + C_win + 2) * L ^ 2 := by
      have : (C1 + C2 + C_plat + C_win + 2) * L ^ 2 =
          C1 * L ^ 2 + C2 * L ^ 2 + C_plat * L ^ 2 + C_win * L ^ 2 + 2 * L ^ 2 := by ring
      omega
    calc BadR2.card
        ≤ 2 * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2) := h1
      _ ≤ 2 * ((C1 + C2 + C_plat + C_win + 2) * L ^ 2) := Nat.mul_le_mul_left 2 hsum
      _ = C_r2 * L ^ 2 := by dsimp only [C_r2]; ring
  have hcover : Target ⊆ GoodH1 ∪ GoodH2 ∪ BadPlatPass ∪ BadWin ∪ BadR2 := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hx2, _, _, hHlt, _⟩
    have hxk_pos : 0 < iter k := by omega
    by_cases hwin : ∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)
    · have hwin0 : ∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j) :=
        fun j hj => hwin j (by omega)
      by_cases h32 : (iter k) ^ 3 < 32 * (iter k - a % iter k) ^ 3 * a
      · by_cases hneq : a % iter k - a % (a % iter k) ≠ iter k - a % iter k
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hx2, hwin0, hHlt, hneq, h32⟩))))
        · push Not at hneq
          by_cases hgcd : (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
              (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hx2, hwin0, hHlt, hneq, h32, hgcd⟩))))
          · push Not at hgcd
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hx2, hwin, hHlt, hneq, h32, hgcd⟩)))
      · push Not at h32
        have hT2_lt : 32 * H ^ 3 * a < (iter k) ^ 3 := by
          have hpow_lt : H ^ 3 < (iter k - a % iter k) ^ 3 := Nat.pow_lt_pow_left hHlt (by omega)
          have hmul_lt : 32 * H ^ 3 * a < 32 * (iter k - a % iter k) ^ 3 * a :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)) (by omega)
          exact lt_of_lt_of_le hmul_lt h32
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hT2_lt, hx2, hwin, h32⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hwin⟩))
  have htot1 := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (GoodH1 ∪ GoodH2 ∪ BadPlatPass ∪ BadWin) BadR2
  have hu2 := Finset.card_union_le (GoodH1 ∪ GoodH2 ∪ BadPlatPass) BadWin
  have hu3 := Finset.card_union_le (GoodH1 ∪ GoodH2) BadPlatPass
  have hu4 := Finset.card_union_le GoodH1 GoodH2
  have hrew : (C1 + C2 + C_plat + C_win + C_r2) * L ^ 2 =
      C1 * L ^ 2 + C2 * L ^ 2 + C_plat * L ^ 2 + C_win * L ^ 2 + C_r2 * L ^ 2 := by ring
  omega

end OMA.R_mo_164129_R1_H1_R1_H3_R1
