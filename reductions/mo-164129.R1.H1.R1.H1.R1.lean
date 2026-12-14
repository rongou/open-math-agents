import OMAReductions.R_mo_164129_R1_H1_R1

-- Reduction mo-164129.R1.H1.R1.H1.R1 of step mo-164129.R1.H1.R1.H1
-- Credit: @MatthewTomas
-- Reduced-State Monotonicity + Fixed-Drop Arithmetic Decomposition + Constant-Drop Factorial-GCD
-- Collapse Reduction for Bottom-Band Bounded-Drop Pierce Orbits (L^2 < x <= a^(1/m), h_k <= H):
--   1. Strict Monotonicity of the Reduced State u_k = x_k / gcd(a, x_k):
--      Since gcd(a, x_k) | a and gcd(a, x_k) | x_k imply gcd(a, x_k) | (a % x_k) = x_(k+1),
--      we have gcd(a, x_k) | gcd(a, x_(k+1)), hence u_(k+1) < u_k strictly across the ENTIRE
--      positive Pierce orbit (even across jumps of gcd(a, x_k)!). This unconditionally eliminates
--      all steps with x_k / gcd(a, x_k) <= L^2 (card <= L^2), upgrading L^2 < x_k to L^2 < x_k / gcd(a, x_k).
--   2. Exact Divisor & Bounded-GCD Characterization:
--      Every step with drop h = x_k - a % x_k >= 1 satisfies x_k | (a + h) and
--      gcd(a, x_k) = gcd(x_k, h) <= h; every constant-drop pair (h_(k+1) = h_k = h) satisfies
--      the exact coprime-reduced product divisibility x_k * (x_k - h) | gcd(a, x_k) * (a + h).
--   3. Arbitrary-(K, W) Window Tiny-Drop Collapse:
--      Upgrades the fixed (K = 1, W = 2) tiny-drop window to arbitrary (K, W).
--   4. Exact Fixed-Drop Decomposition & Constant-Drop Factorial-GCD Collapse:
--      Eliminates the range h_k <= H into exact fixed-drop slices h_k = h (for all h >= 1) and
--      collapses constant-drop plateaus to x^(S+1) < 2^(S+1) * S! * gcd(a, x)^S * (a + h)
--      (which also gives an unconditional O_S(a^(1/(S+1))) cardinality bound on H2 via u_k!).
-- Reduces mo-164129.R1.H1.R1.H1 acyclically into 2 strictly weaker hypotheses:
--   H1: fixed-drop changing steps (h_k = h, h_(k+1) != h, x | a + h, gcd(a, x) <= h, L^2 < x / gcd(a, x))
--   H2: fixed-drop constant-drop plateaus (h_k = h_(k+1) = h, x*(x-h) | gcd(a,x)*(a+h), factorial-GCD collapse)

namespace OMA.R_mo_164129_R1_H1_R1_H1_R1

/-- Fixed-drop bottom-band changing steps: for every fixed drop h >= 1, there exist m >= 2,
    K >= 1, W >= 1, C such that steps with L^2 < x / gcd(a, x), x^m <= a, W consecutive
    (K*L)-tiny drops, x - a % x = h, a % x - a % (a % x) != h, x | (a + h), and gcd(a, x) <= h
    occur O((log a)^2) times. -/
def H1 : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ m : ℕ, 2 ≤ m ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        L ^ 2 < x / Nat.gcd a x ∧ x ^ m ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          x - a % x = h ∧ a % x - a % (a % x) ≠ h ∧
          x ∣ (a + h) ∧ Nat.gcd a x ≤ h)).card ≤ C * (Nat.log 2 a) ^ 2

/-- Fixed-drop bottom-band constant-drop plateaus with factorial-GCD collapse: for every fixed
    drop h >= 1, there exist m >= 2, S >= 1, K >= 1, W >= 1, C such that steps with
    L^2 < x / gcd(a, x), x^m <= a, W consecutive (K*L)-tiny drops, x - a % x = h,
    a % x - a % (a % x) = h, x * (x - h) | gcd(a, x) * (a + h), and
    x^(S+1) < 2^(S+1) * S! * gcd(a, x)^S * (a + h) occur O((log a)^2) times. -/
def H2 : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ m : ℕ, 2 ≤ m ∧ ∃ S : ℕ, 1 ≤ S ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        L ^ 2 < x / Nat.gcd a x ∧ x ^ m ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          x - a % x = h ∧ a % x - a % (a % x) = h ∧
          x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a x) ^ S * (a + h))).card ≤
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

/-! ### Part 2: Exact Divisor, Bounded-GCD & Reduced-State Strict Monotonicity Theorems -/

lemma pierce_dvd_add_drop (a x : ℕ) (hx : 0 < x) :
    x ∣ (a + (x - a % x)) := by
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  have hmod : a % x < x := Nat.mod_lt a hx
  refine ⟨a / x + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma pierce_gcd_eq_drop (a x : ℕ) (hx : 0 < x) :
    Nat.gcd a x = Nat.gcd x (x - a % x) := by
  have hmod : a % x < x := Nat.mod_lt a hx
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_right a x) ?_
    have hga : Nat.gcd a x ∣ x * (a / x) + a % x := by
      rw [hdm]; exact Nat.gcd_dvd_left a x
    have hgx : Nat.gcd a x ∣ x := Nat.gcd_dvd_right a x
    have hgmod : Nat.gcd a x ∣ a % x := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgx _)).mp hga
    exact Nat.dvd_sub hgx hgmod
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left x (x - a % x))
    have hgx : Nat.gcd x (x - a % x) ∣ x := Nat.gcd_dvd_left x (x - a % x)
    have hgh : Nat.gcd x (x - a % x) ∣ (x - a % x) := Nat.gcd_dvd_right x (x - a % x)
    have hmod_eq : x = (x - a % x) + a % x := by omega
    have hgmod : Nat.gcd x (x - a % x) ∣ a % x := (Nat.dvd_add_right hgh).mp (hmod_eq ▸ hgx)
    have hd : Nat.gcd x (x - a % x) ∣ x * (a / x) + a % x :=
      dvd_add (dvd_mul_of_dvd_left hgx _) hgmod
    rwa [hdm] at hd

lemma pierce_gcd_le_drop (a x : ℕ) (hx : 0 < x) :
    Nat.gcd a x ≤ x - a % x := by
  rw [pierce_gcd_eq_drop a x hx]
  have hmod : a % x < x := Nat.mod_lt a hx
  exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right x (x - a % x))

lemma pierce_equal_drop_prod_dvd (a x : ℕ) (hx : 0 < x) (hx1 : 0 < a % x)
    (heq : a % x - a % (a % x) = x - a % x) :
    x * (x - (x - a % x)) ∣ Nat.gcd a x * (a + (x - a % x)) := by
  set h := x - a % x
  have hmod : a % x < x := Nat.mod_lt a hx
  have hh_pos : 0 < h := by omega
  have hx1_eq : x - h = a % x := by omega
  have hd0 : x ∣ (a + h) := pierce_dvd_add_drop a x hx
  have hd1 : (x - h) ∣ (a + h) := by
    rw [hx1_eq, ← heq]
    exact pierce_dvd_add_drop a (a % x) hx1
  set g := Nat.gcd a x
  have hg_eq : g = Nat.gcd x h := pierce_gcd_eq_drop a x hx
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hx
  set u := x / g
  set v := h / g
  have hgu : g * u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x)
  have hgv : g * v = h := Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_right x h)
  have hcop : Nat.Coprime u v := by
    have : g = Nat.gcd x h := hg_eq
    have hgp : 0 < Nat.gcd x h := this ▸ hg_pos
    simpa only [u, v, this] using Nat.coprime_div_gcd_div_gcd hgp
  have hg_dvd_ah : g ∣ (a + h) := dvd_trans (Nat.gcd_dvd_right a x) hd0
  set M := (a + h) / g
  have hgM : g * M = a + h := Nat.mul_div_cancel' hg_dvd_ah
  have hvu_lt : v < u := by
    have : g * v < g * u := by rw [hgv, hgu]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop_sub : Nat.Coprime u (u - v) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have hd_u : Nat.gcd u (u - v) ∣ u := Nat.gcd_dvd_left u (u - v)
    have hd_sub : Nat.gcd u (u - v) ∣ (u - v) := Nat.gcd_dvd_right u (u - v)
    have hsum : u = (u - v) + v := by omega
    have hd_v : Nat.gcd u (u - v) ∣ v := (Nat.dvd_add_right hd_sub).mp (hsum ▸ hd_u)
    have hd_uv : Nat.gcd u (u - v) ∣ Nat.gcd u v := Nat.dvd_gcd hd_u hd_v
    rwa [hcop.gcd_eq_one] at hd_uv
  have hu_dvd_M : u ∣ M := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rw [hgu, hgM]; exact hd0)
  have huv_dvd_M : (u - v) ∣ M := by
    have hfac : g * (u - v) = x - h := by rw [Nat.mul_sub_left_distrib, hgu, hgv]
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rw [hfac, hgM]; exact hd1)
  have hprod_dvd : u * (u - v) ∣ M := hcop_sub.mul_dvd_of_dvd_of_dvd hu_dvd_M huv_dvd_M
  have hmul_dvd : g ^ 2 * (u * (u - v)) ∣ g ^ 2 * M := Nat.mul_dvd_mul_left (g ^ 2) hprod_dvd
  have hlhs : g ^ 2 * (u * (u - v)) = x * (x - h) := by
    have hfac : g * (u - v) = x - h := by rw [Nat.mul_sub_left_distrib, hgu, hgv]
    calc g ^ 2 * (u * (u - v)) = (g * u) * (g * (u - v)) := by ring
      _ = x * (x - h) := by rw [hgu, hfac]
  have hrhs : g ^ 2 * M = g * (a + h) := by
    calc g ^ 2 * M = g * (g * M) := by ring
      _ = g * (a + h) := by rw [hgM]
  rwa [hlhs, hrhs] at hmul_dvd

lemma pierce_gcd_dvd_next (a b k : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∣
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) := by
  rw [iter_succ_of_pos a b k hpos]
  set x := ((fun y => if y = 0 then 0 else a % y)^[k] b)
  refine Nat.dvd_gcd (Nat.gcd_dvd_left a x) ?_
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  have hga : Nat.gcd a x ∣ x * (a / x) + a % x := by
    rw [hdm]; exact Nat.gcd_dvd_left a x
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a x) _)).mp hga

lemma pierce_reduced_step_lt (a b k : ℕ)
    (hpos1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + 1] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
    ((fun y => if y = 0 then 0 else a % y)^[k] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  have hpos0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    lt_of_lt_of_le hpos1 (iter_antitone a b k (k + 1) (by omega))
  have hlt_x : ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
      ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    iter_strict_dec_of_pos a b k (k + 1) (by omega) hpos1
  set x0 := ((fun y => if y = 0 then 0 else a % y)^[k] b)
  set x1 := ((fun y => if y = 0 then 0 else a % y)^[k + 1] b)
  set g0 := Nat.gcd a x0
  set g1 := Nat.gcd a x1
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_right a hpos0
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right a hpos1
  have hg_le : g0 ≤ g1 := Nat.le_of_dvd hg1_pos (pierce_gcd_dvd_next a b k hpos0)
  have hmul0 : g0 * (x0 / g0) = x0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x0)
  have hmul1 : g1 * (x1 / g1) = x1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x1)
  have hstep : g0 * (x1 / g1) < g0 * (x0 / g0) := by
    calc g0 * (x1 / g1) ≤ g1 * (x1 / g1) := Nat.mul_le_mul_right _ hg_le
      _ = x1 := hmul1
      _ < x0 := hlt_x
      _ = g0 * (x0 / g0) := hmul0.symm
  exact Nat.lt_of_mul_lt_mul_left hstep

lemma pierce_reduced_strict_anti (a b : ℕ) :
    ∀ i j : ℕ, i < j →
      0 < ((fun y => if y = 0 then 0 else a % y)^[j] b) →
      ((fun y => if y = 0 then 0 else a % y)^[j] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[j] b) <
      ((fun y => if y = 0 then 0 else a % y)^[i] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := pierce_reduced_step_lt a b j hj
    by_cases h : i = j
    · subst h; exact hstep
    · have hj_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b) :=
        lt_of_lt_of_le hj (iter_antitone a b j (j + 1) (by omega))
      exact lt_trans hstep (ih (by omega) hj_pos)

lemma pierce_reduced_antitone (a b i j : ℕ) (hij : i ≤ j) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
    ((fun y => if y = 0 then 0 else a % y)^[i] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  by_cases h0 : ((fun y => if y = 0 then 0 else a % y)^[j] b) = 0
  · rw [h0, Nat.zero_div]; exact Nat.zero_le _
  · by_cases heq : i = j
    · subst heq; exact le_rfl
    · exact le_of_lt (pierce_reduced_strict_anti a b i j (by omega) (by omega))

lemma card_reduced_le_bound (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k] b) /
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ V)).card ≤ V := by
  let S := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ V)
  change S.card ≤ V
  have hinj : S.card ≤ (Finset.Icc 1 V).card := by
    refine Finset.card_le_card_of_injOn
      (fun k => ((fun y => if y = 0 then 0 else a % y)^[k] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b)) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hk
      rcases hk with ⟨_, hx_pos, hu_le⟩
      have hg_pos : 0 < Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.gcd_pos_of_pos_right a hx_pos
      have hg_le : Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
          ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.le_of_dvd hx_pos (Nat.gcd_dvd_right a _)
      have hu_ge1 : 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) /
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.div_pos hg_le hg_pos
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hu_ge1, hu_le⟩)
    · intro i hi j hj heq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hi hj
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have := pierce_reduced_strict_anti a b i j hij hj.2.1; omega
      · have := pierce_reduced_strict_anti a b j i hji hi.2.1; omega
  rw [Nat.card_Icc] at hinj
  omega

lemma card_cross_reduced_le_one (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      V < ((fun y => if y = 0 then 0 else a % y)^[k] b) /
            Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) /
            Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ≤ V)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle := pierce_reduced_antitone a b (i + 1) j (by omega); omega
  · have hle := pierce_reduced_antitone a b (j + 1) i (by omega); omega

lemma exists_cross_reduced_in_window (a b k t V : ℕ)
    (hhi : V < ((fun y => if y = 0 then 0 else a % y)^[k] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (hlo : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ≤ V) :
    ∃ i < t, V < ((fun y => if y = 0 then 0 else a % y)^[k + i] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + i] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k + i + 1] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + i + 1] b) ≤ V := by
  induction t with
  | zero => simp at hlo; omega
  | succ t ih =>
    by_cases hmid : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ≤ V
    · obtain ⟨i, hit, h1, h2⟩ := ih hmid
      exact ⟨i, by omega, h1, h2⟩
    · refine ⟨t, by omega, by omega, ?_⟩
      simpa [Nat.add_assoc] using hlo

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
    rw [← hxj, ← hdrop]
    exact pierce_dvd_add_drop a _ hj_pos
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
      nlinarith only [hS'_lt, hS_eq, hK_ge1, hL_ge2]
    exact_mod_cast hfinalR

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
      nlinarith only [h1]
    have h2sub : 2 * (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) <
        ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
      Nat.lt_of_mul_lt_mul_right hltN
    have hanti := iter_antitone a b k (k + j) (by omega)
    omega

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

/-! ### Part 5: Fixed-Drop Acyclic Exit-Charging and Main Reduction Theorem -/

lemma elim_plat_fixed_h (a b h m S K W W1 : ℕ)
    (ha : 4 ≤ a) (hh1 : 1 ≤ h) (hS : 1 ≤ S)
    (hK_big : S + 4 ≤ K) (hW_big : W1 + S + 4 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    let GoodH1 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
        (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        iter k - a % iter k = h ∧ a % iter k - a % (a % iter k) ≠ h ∧
        iter k ∣ (a + h) ∧ Nat.gcd a (iter k) ≤ h)
    let BadPlat := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        iter k - a % iter k = h ∧ a % iter k - a % (a % iter k) = h ∧
        2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a (iter k)) ^ S * (a + h) ≤ (iter k) ^ (S + 1))
    BadPlat.card ≤ S * GoodH1.card + S := by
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
    L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
      (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      iter k - a % iter k = h ∧ a % iter k - a % (a % iter k) ≠ h ∧
      iter k ∣ (a + h) ∧ Nat.gcd a (iter k) ≤ h)
  let BadPlat := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      iter k - a % iter k = h ∧ a % iter k - a % (a % iter k) = h ∧
      2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a (iter k)) ^ S * (a + h) ≤ (iter k) ^ (S + 1))
  let CrossU := (Finset.range b).filter (fun c =>
    L ^ 2 < iter c / Nat.gcd a (iter c) ∧ iter (c + 1) / Nat.gcd a (iter (c + 1)) ≤ L ^ 2)
  change BadPlat.card ≤ S * GoodH1.card + S
  have hsub : BadPlat ⊆
      ((Finset.range S).biUnion (fun j => GoodH1.image (fun m' => m' - j))) ∪
      ((Finset.range S).biUnion (fun i => CrossU.image (fun c => c - i))) := by
    intro k hk
    simp only [BadPlat, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, huL, hxm, hwin, hdropk, hceq, hfail_gcd⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at huL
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
      have hgcd_eq : Nat.gcd (iter k) h = Nat.gcd a (iter k) := by
        rw [← hdropk]; exact (pierce_gcd_eq_drop a (iter k) hxk_pos).symm
      rw [hgcd_eq] at hbound
      have hhalf : iter k < 2 * iter (k + S) := (hwinS S (le_refl S)).2
      have hpow_lt : (iter k) ^ (S + 1) < (2 * iter (k + S)) ^ (S + 1) :=
        Nat.pow_lt_pow_left hhalf (by omega)
      rw [Nat.mul_pow] at hpow_lt
      have hmul_lt : 2 ^ (S + 1) * (iter (k + S)) ^ (S + 1) <
          2 ^ (S + 1) * ((Nat.gcd a (iter k)) ^ S * Nat.factorial S * (a + h)) :=
        Nat.mul_lt_mul_of_pos_left hbound (by positivity)
      have hfinal_lt : (iter k) ^ (S + 1) <
          2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a (iter k)) ^ S * (a + h) := by
        have hrew : 2 ^ (S + 1) * ((Nat.gcd a (iter k)) ^ S * Nat.factorial S * (a + h)) =
            2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a (iter k)) ^ S * (a + h) := by ring
        rw [← hrew]; exact lt_trans hpow_lt hmul_lt
      omega
    let Ssame := (Finset.range (k + S + 1)).filter (fun n => iter n - a % iter n = h)
    have hk_in : k ∈ Ssame := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdropk⟩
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
    set m' := k + j
    have hm_pos : 0 < iter m' := (hwinS j (by omega)).1
    have hm_lt_b : m' < b := by have hle : iter m' + m' ≤ b := iter_pos_add_le_b a b m' hm_pos; omega
    have hm_drop : iter m' - a % iter m' = h := (Finset.mem_filter.mp (hall_in j (by omega))).2
    have hm_next_ne : a % iter m' - a % (a % iter m') ≠ h := by
      have hsucc : iter (m' + 1) = a % iter m' := iter_succ_of_pos a b m' hm_pos
      have hm1_eq : m' + 1 = k + t := by omega
      rw [← hsucc, hm1_eq]
      intro heq
      exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
    by_cases hmu : iter m' / Nat.gcd a (iter m') ≤ L ^ 2
    · obtain ⟨i, hij, h1, h2⟩ := exists_cross_reduced_in_window a b k j (L ^ 2) huL hmu
      have hki_pos : 0 < iter (k + i) := (hwinS i (by omega)).1
      have hki_lt_b : k + i < b := by
        have hle : iter (k + i) + (k + i) ≤ b := iter_pos_add_le_b a b (k + i) hki_pos; omega
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + i, ?_, by omega⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki_lt_b, h1, h2⟩
    · push Not at hmu
      refine Finset.mem_union_left _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr hjS, Finset.mem_image.mpr ⟨m', ?_, by omega⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmu, ?_, ?_, hm_drop, hm_next_ne, ?_, ?_⟩
      · exact le_trans (Nat.pow_le_pow_left (iter_antitone a b k m' (by omega)) m) hxm
      · intro i hiW1
        rw [show m' + i = k + (j + i) by omega]
        exact hwin (j + i) (by omega)
      · rw [← hm_drop]; exact pierce_dvd_add_drop a (iter m') hm_pos
      · rw [← hm_drop]; exact pierce_gcd_le_drop a (iter m') hm_pos
  have h1 : ((Finset.range S).biUnion (fun j => GoodH1.image (fun m' => m' - j))).card ≤ S * GoodH1.card := by
    calc ((Finset.range S).biUnion (fun j => GoodH1.image (fun m' => m' - j))).card
        ≤ ∑ j ∈ Finset.range S, (GoodH1.image (fun m' => m' - j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range S, GoodH1.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = S * GoodH1.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ((Finset.range S).biUnion (fun i => CrossU.image (fun c => c - i))).card ≤ S := by
    calc ((Finset.range S).biUnion (fun i => CrossU.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range S, (CrossU.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range S, CrossU.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range S, 1 := Finset.sum_le_sum (fun _ _ => card_cross_reduced_le_one a b (L ^ 2))
      _ = S := by simp
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2))

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H1_R1.H1 := by
  intro hH1 hH2 H _hH
  -- Inductively aggregate fixed-drop witnesses for h = 1, ..., n!
  have hind : ∀ n : ℕ, ∃ m : ℕ, 2 ≤ m ∧ ∃ S_max : ℕ, 1 ≤ S_max ∧
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ W0 : ℕ, 1 ≤ W0 ∧ ∃ C_tot : ℕ,
      ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
        ∀ K W : ℕ, max K0 (S_max + 4) ≤ K → W0 + S_max + 4 ≤ W →
          ((Finset.range b).filter (fun k =>
            let iter := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
            let x := iter k
            let L := Nat.log 2 a
            L ^ 2 < x / Nat.gcd a x ∧ x ^ m ≤ a ∧
              (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
              1 ≤ x - a % x ∧ x - a % x ≤ n)).card ≤ C_tot * (Nat.log 2 a) ^ 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨2, le_refl 2, 1, le_refl 1, 1, le_refl 1, 1, le_refl 1, 0, ?_⟩
      intro a b _ _ _ K W _ _
      have hempty : ((Finset.range b).filter (fun k =>
          let iter := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
          let x := iter k
          let L := Nat.log 2 a
          L ^ 2 < x / Nat.gcd a x ∧ x ^ 2 ≤ a ∧
            (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
            1 ≤ x - a % x ∧ x - a % x ≤ 0)) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
      rw [hempty]; simp
    | succ n ih =>
      obtain ⟨m_p, hm_p, S_p, hS_p, K_p, hK_p, W_p, hW_p, C_p, hC_p⟩ := ih
      obtain ⟨m1, hm1, K1, hK1, W1, hW1, C1, hC1⟩ := hH1 (n + 1) (by omega)
      obtain ⟨m2, hm2, S2, hS2, K2, hK2, W2, hW2, C2, hC2⟩ := hH2 (n + 1) (by omega)
      set m := max m_p (max m1 m2)
      set S_max := max S_p S2
      set K0 := max K_p (max K1 K2)
      set W0 := max W_p (max W1 W2)
      refine ⟨m, le_trans hm_p (le_max_left _ _), S_max, le_trans hS_p (le_max_left _ _),
        K0, le_trans hK_p (le_max_left _ _), W0, le_trans hW_p (le_max_left _ _),
        C_p + (S2 + 1) * C1 + C2 + S2, ?_⟩
      intro a b ha hb1 hba K W hK_ge hW_ge
      set iter : ℕ → ℕ := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
      set L := Nat.log 2 a
      have hL2 : 2 ≤ L := by
        have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
        rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
      have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
      have hK_ge_p : max K_p (S_p + 4) ≤ K := by
        have h1 : K_p ≤ K0 := le_max_left _ _
        have h2 : S_p ≤ S_max := le_max_left _ _
        omega
      have hW_ge_p : W_p + S_p + 4 ≤ W := by
        have h1 : W_p ≤ W0 := le_max_left _ _
        have h2 : S_p ≤ S_max := le_max_left _ _
        omega
      have hK_ge1 : K1 ≤ K := by
        have : K1 ≤ K0 := le_trans (le_max_left K1 K2) (le_max_right _ _)
        omega
      have hK_ge2 : K2 ≤ K := by
        have : K2 ≤ K0 := le_trans (le_max_right K1 K2) (le_max_right _ _)
        omega
      have hK_S2 : S2 + 4 ≤ K := by
        have : S2 ≤ S_max := le_max_right _ _
        omega
      have hW_S2 : W1 + S2 + 4 ≤ W := by
        have h1 : W1 ≤ W0 := le_trans (le_max_left W1 W2) (le_max_right _ _)
        have h2 : S2 ≤ S_max := le_max_right _ _
        omega
      have hW2_le : W2 ≤ W := by
        have h1 : W2 ≤ W0 := le_trans (le_max_right W1 W2) (le_max_right _ _)
        omega
      let Cur := (Finset.range b).filter (fun k =>
        L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          1 ≤ iter k - a % iter k ∧ iter k - a % iter k ≤ n + 1)
      let Prev := (Finset.range b).filter (fun k =>
        L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m_p ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          1 ≤ iter k - a % iter k ∧ iter k - a % iter k ≤ n)
      let GoodH1 := (Finset.range b).filter (fun k =>
        L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
          (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          iter k - a % iter k = n + 1 ∧ a % iter k - a % (a % iter k) ≠ n + 1 ∧
          iter k ∣ (a + (n + 1)) ∧ Nat.gcd a (iter k) ≤ n + 1)
      let GoodH2 := (Finset.range b).filter (fun k =>
        L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
          (∀ j < W2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          iter k - a % iter k = n + 1 ∧ a % iter k - a % (a % iter k) = n + 1 ∧
          iter k * (iter k - (n + 1)) ∣ Nat.gcd a (iter k) * (a + (n + 1)) ∧
          (iter k) ^ (S2 + 1) < 2 ^ (S2 + 1) * Nat.factorial S2 * (Nat.gcd a (iter k)) ^ S2 * (a + (n + 1)))
      let BadPlat := (Finset.range b).filter (fun k =>
        L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          iter k - a % iter k = n + 1 ∧ a % iter k - a % (a % iter k) = n + 1 ∧
          2 ^ (S2 + 1) * Nat.factorial S2 * (Nat.gcd a (iter k)) ^ S2 * (a + (n + 1)) ≤ (iter k) ^ (S2 + 1))
      change Cur.card ≤ (C_p + (S2 + 1) * C1 + C2 + S2) * L ^ 2
      have hPrev_le : Prev.card ≤ C_p * L ^ 2 := hC_p a b ha hb1 hba K W hK_ge_p hW_ge_p
      have hGoodH1_le : GoodH1.card ≤ C1 * L ^ 2 := by
        refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
        intro k hk
        simp only [GoodH1, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hkb, huL, hxm, hwin, hdrop, hne, hdvd, hgcd_le⟩
        have hxk_pos : 0 < iter k := by
          by_contra h0
          have hz : iter k = 0 := by omega
          simp [hz] at huL
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, ?_, ?_, hdrop, hne, hdvd, hgcd_le⟩
        · exact le_trans (Nat.pow_le_pow_right hxk_pos (le_trans (le_max_left m1 m2) (le_max_right _ _))) hxm
        · intro j hjW1
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge1)) (hwin j hjW1)
      have hGoodH2_le : GoodH2.card ≤ C2 * L ^ 2 := by
        refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
        intro k hk
        simp only [GoodH2, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hkb, huL, hxm, hwin, hdrop, heq, hprod_dvd, hfgcd⟩
        have hxk_pos : 0 < iter k := by
          by_contra h0
          have hz : iter k = 0 := by omega
          simp [hz] at huL
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, ?_, ?_, hdrop, heq, hprod_dvd, hfgcd⟩
        · exact le_trans (Nat.pow_le_pow_right hxk_pos (le_trans (le_max_right m1 m2) (le_max_right _ _))) hxm
        · intro j hjW2
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge2)) (hwin j hjW2)
      have hBadPlat_le : BadPlat.card ≤ S2 * C1 * L ^ 2 + S2 * L ^ 2 := by
        have h1 := elim_plat_fixed_h a b (n + 1) m S2 K W W1 ha (by omega) hS2 hK_S2 hW_S2
        have h2 : S2 * GoodH1.card ≤ S2 * (C1 * L ^ 2) := Nat.mul_le_mul_left S2 hGoodH1_le
        have h3 : S2 ≤ S2 * L ^ 2 := Nat.le_mul_of_pos_right S2 hLsq1
        have hrew : S2 * (C1 * L ^ 2) = S2 * C1 * L ^ 2 := by ring
        calc BadPlat.card
            ≤ S2 * GoodH1.card + S2 := h1
          _ ≤ S2 * (C1 * L ^ 2) + S2 * L ^ 2 := Nat.add_le_add h2 h3
          _ = S2 * C1 * L ^ 2 + S2 * L ^ 2 := by rw [hrew]
      have hcover : Cur ⊆ Prev ∪ GoodH1 ∪ GoodH2 ∪ BadPlat := by
        intro k hk
        simp only [Cur, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hkb, huL, hxm, hwin, hdrop1, hdrop_le⟩
        have hxk_pos : 0 < iter k := by
          by_contra h0
          have hz : iter k = 0 := by omega
          simp [hz] at huL
        by_cases hle_n : iter k - a % iter k ≤ n
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, ?_, hwin, hdrop1, hle_n⟩)))
          exact le_trans (Nat.pow_le_pow_right hxk_pos (le_max_left m_p (max m1 m2))) hxm
        · have hdrop_eq : iter k - a % iter k = n + 1 := by omega
          by_cases hceq : a % iter k - a % (a % iter k) = n + 1
          · by_cases hfgcd : (iter k) ^ (S2 + 1) <
                2 ^ (S2 + 1) * Nat.factorial S2 * (Nat.gcd a (iter k)) ^ S2 * (a + (n + 1))
            · have hx1_pos : 0 < a % iter k := by
                have hs := hwin 0 (by omega); simp only [Nat.add_zero] at hs
                by_contra h0
                have hz : a % iter k = 0 := by omega
                rw [hz, Nat.sub_zero] at hs
                have hKL1 : 1 ≤ K * L := by have : 1 * 2 ≤ K * L := Nat.mul_le_mul (by omega) hL2; omega
                have : iter k * 1 ≤ iter k * (K * L) := Nat.mul_le_mul_left _ hKL1
                omega
              have hprod_dvd : iter k * (iter k - (n + 1)) ∣ Nat.gcd a (iter k) * (a + (n + 1)) := by
                have hp := pierce_equal_drop_prod_dvd a (iter k) hxk_pos hx1_pos (by rw [hdrop_eq, hceq])
                rwa [hdrop_eq] at hp
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, hxm,
                  fun j hj => hwin j (by omega), hdrop_eq, hceq, hprod_dvd, hfgcd⟩))
            · push Not at hfgcd
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, hxm, hwin, hdrop_eq, hceq, hfgcd⟩)
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, hxm,
                fun j hj => hwin j (by omega), hdrop_eq, hceq, ?_, ?_⟩)))
            · rw [← hdrop_eq]; exact pierce_dvd_add_drop a (iter k) hxk_pos
            · rw [← hdrop_eq]; exact pierce_gcd_le_drop a (iter k) hxk_pos
      have htot := Finset.card_le_card hcover
      have hu1 := Finset.card_union_le (Prev ∪ GoodH1 ∪ GoodH2) BadPlat
      have hu2 := Finset.card_union_le (Prev ∪ GoodH1) GoodH2
      have hu3 := Finset.card_union_le Prev GoodH1
      have hrew : (C_p + (S2 + 1) * C1 + C2 + S2) * L ^ 2 =
          C_p * L ^ 2 + C1 * L ^ 2 + C2 * L ^ 2 + (S2 * C1 * L ^ 2 + S2 * L ^ 2) := by ring
      omega
  obtain ⟨m, hm2, S_max, hS_max, K0, hK0, W0, hW0, C_tot, hC_tot⟩ := hind H
  set K := max K0 (S_max + 4)
  have hK1 : 1 ≤ K := le_trans hK0 (le_max_left _ _)
  set W := W0 + S_max + 4
  refine ⟨m, hm2, C_tot + 2 * W * K + 1, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
  set L := Nat.log 2 a
  let Target := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ m ≤ a ∧ (iter k - a % iter k) * L < iter k ∧
      (a % iter k - a % (a % iter k)) * L < a % iter k ∧ iter k - a % iter k ≤ H)
  let Main := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ m ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      1 ≤ iter k - a % iter k ∧ iter k - a % iter k ≤ H)
  let BadWin := (Finset.range b).filter (fun k =>
    0 < iter k ∧ ¬ (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)))
  let BadLowU := (Finset.range b).filter (fun k =>
    0 < iter k ∧ iter k / Nat.gcd a (iter k) ≤ L ^ 2)
  change Target.card ≤ (C_tot + 2 * W * K + 1) * L ^ 2
  have hMain_le : Main.card ≤ C_tot * L ^ 2 := hC_tot a b ha hb1 hba K W (le_refl K) (le_refl W)
  have hBadWin_le : BadWin.card ≤ 2 * W * K * L ^ 2 := by
    have h := card_bad_drop_W_le a b K W ha hb1 hba hK1
    simpa [BadWin, iter, L, Nat.mul_assoc] using h
  have hBadLowU_le : BadLowU.card ≤ L ^ 2 := card_reduced_le_bound a b (L ^ 2)
  have hcover : Target ⊆ Main ∪ BadWin ∪ BadLowU := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hxm, _, _, hHle⟩
    have hxk_pos : 0 < iter k := by omega
    have hmod_lt : a % iter k < iter k := Nat.mod_lt a hxk_pos
    have hdrop1 : 1 ≤ iter k - a % iter k := by omega
    by_cases hu : iter k / Nat.gcd a (iter k) ≤ L ^ 2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hu⟩)
    · push Not at hu
      by_cases hwin : ∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hu, hxm, hwin, hdrop1, hHle⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hwin⟩))
  have htot := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (Main ∪ BadWin) BadLowU
  have hu2 := Finset.card_union_le Main BadWin
  have hrew : (C_tot + 2 * W * K + 1) * L ^ 2 =
      C_tot * L ^ 2 + 2 * W * K * L ^ 2 + L ^ 2 := by ring
  omega

end OMA.R_mo_164129_R1_H1_R1_H1_R1
