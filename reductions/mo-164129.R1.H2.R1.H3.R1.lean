import OMAReductions.R_mo_164129_R1_H2_R1

-- Reduction mo-164129.R1.H2.R1.H3.R1 of step mo-164129.R1.H2.R1.H3
-- Credit: @MatthewTomas
-- GCD-Reduced Constant-Jump Exponential Collapse Reduction:
--   1. Brand-new GCD-Reduced Constant-Jump Exponential Collapse Theorem (ALL r >= 1):
--      Whenever 3*r + 2 consecutive Pierce quotient jumps equal d >= 1 with g = gcd(q_0, d):
--        - Because g | q_j = q_0 + j*d for all j, every drop h_k = q_k * x_k - q_(k-1) * x_(k-1)
--          (for k >= 1) is divisible by g.
--        - Rearranging the exact alternating-difference recurrence into
--            Delta^(m+1) h_(k+1) = (m + 2) * d * Delta^m h_(k+1) - (q_0 + k * d) * (Delta^m h_k - Delta^m h_(k+1))
--          proves by induction on m that g^(m + 1) | Delta^m h_k for all k >= m + 1!
--        - Combining g^(r + 1) | Delta^r h_(r + 1) with strict positivity Delta^r h_(r + 1) > 0
--          and the upper bound q_0^r * Delta^r h_(r + 1) <= (r + 1)! * d^r * h_0 gives:
--            q_0^(r + 2) < (r + 1)! * (d / gcd(q_0, d))^(r + 1) * a.
--      When d | q_0, d / gcd(q_0, d) = 1, completely annihilating the d^(r + 1) factor and
--      eliminating all such constant-jump runs above q_0 >= ((r + 1)! * a)^(1 / (r + 2)).
--   2. Acyclic Plateau-Endpoint Exit-Charging:
--      Every constant-jump step in Target failing the GCD-reduced bound exits its plateau within
--      3*S2 steps to a unique isolated plateau endpoint (d_m = d_(m+1) != d_(m+2)) or crosses
--      sqrt(a) (at most 3*S2 steps total). Taking target order S = S1 + 1 absorbs the window
--      quotient ratio q_m < 4 * q_k cleanly with zero extra constant factors in H1.
-- Reduces mo-164129.R1.H2.R1.H3 into 2 strictly weaker acyclic hypotheses:
--   H1: isolated plateau-endpoint steps (d_(k+1) = d_k and d_(k+2) != d_k)
--   H2: interior constant-jump plateaus (d_(k+1) = d_k and d_(k+2) = d_k) satisfying the
--       strictly stronger GCD-reduced bound (a / x)^(S + 2) < (S + 1)! * (d / gcd(a / x, d))^(S + 1) * a

namespace OMA.R_mo_164129_R1_H2_R1_H3_R1

/-- Isolated constant-jump plateau endpoints: there exist S >= 1, D >= 1, K >= 1, W >= 1 such that
    plateau-exit steps (d_(k+1) = d_k > D and d_(k+2) != d_k) with sqrt(a) < x < a / (K * L^2),
    W consecutive tiny drops, and (a / x)^(S + 2) < (S + 1)! * d_k^(S + 1) * a occur O((log a)^2) times. -/
def H1 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        let d_next2 := a / (a % (a % (a % x))) - a / (a % (a % x))
        a < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          D < d ∧ d_next = d ∧ d_next2 ≠ d ∧
          (a / x) ^ (S + 2) < Nat.factorial (S + 1) * d ^ (S + 1) * a)).card ≤
      C * (Nat.log 2 a) ^ 2

/-- Interior constant-jump plateaus with GCD-reduced exponential collapse: there exist
    S >= 1, D >= 1, K >= 1, W >= 1 such that interior plateau steps (d_(k+1) = d_k > D and
    d_(k+2) = d_k) with sqrt(a) < x < a / (K * L^2), W consecutive tiny drops, and the strictly
    stronger GCD-reduced bound (a / x)^(S + 2) < (S + 1)! * (d_k / gcd(a / x, d_k))^(S + 1) * a
    occur O((log a)^2) times. -/
def H2 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        let d_next2 := a / (a % (a % (a % x))) - a / (a % (a % x))
        a < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          D < d ∧ d_next = d ∧ d_next2 = d ∧
          (a / x) ^ (S + 2) <
            Nat.factorial (S + 1) * (d / Nat.gcd (a / x) d) ^ (S + 1) * a)).card ≤
      C * (Nat.log 2 a) ^ 2

open Finset

/-! ### Part 1: Basic Pierce Iteration and Window Lemmas -/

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

/-! ### Part 2: Quotient-Jump Ratio and Order-Shift Lemmas -/

lemma pierce_d_mul_M_lt_four_q (a x0 M : ℕ) (hx0 : 0 < x0) (hx1 : 0 < a % x0)
    (hM2 : 2 ≤ M) (htiny : (x0 - a % x0) * M < x0)
    (hd2 : 2 ≤ a / (a % x0) - a / x0) :
    (a / (a % x0) - a / x0) * M < 4 * (a / x0) := by
  set x1 := a % x0
  set q0 := a / x0
  set q1 := a / x1
  set h0 := x0 - x1
  set d := q1 - q0
  have hx1_lt : x1 < x0 := Nat.mod_lt a hx0
  have hq0_lt : q0 < q1 := OMA.R_mo_164129_R1_H2_R1.pierce_q_strict_inc a x0 hx0 hx1
  have h0_eq : q0 * x0 + x1 = a := by
    have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this; exact this
  have h1_le : q1 * x1 ≤ a := by
    have := Nat.div_mul_le_self a x1; exact this
  have hd_mul : d * x1 ≤ q0 * h0 + x1 := by
    have hsub : q0 * x0 = q0 * x1 + q0 * h0 := by
      rw [← Nat.mul_add, show x1 + h0 = x0 by omega]
    have hq1_eq : q1 * x1 = q0 * x1 + d * x1 := by
      rw [← Nat.add_mul, show q0 + d = q1 by omega]
    omega
  have hd1_mul : (d - 1) * x1 ≤ q0 * h0 := by
    have : d * x1 = (d - 1) * x1 + x1 := by
      rw [← Nat.succ_mul, show (d - 1).succ = d by omega]
    omega
  have hx0_lt_2x1 : x0 < 2 * x1 := by
    have h2 : h0 * 2 ≤ h0 * M := Nat.mul_le_mul_left h0 hM2
    have h3 : h0 * M < x0 := htiny
    have h4 : h0 + x1 = x0 := by omega
    linarith only [h2, h3, h4]
  have hq0_pos : 0 < q0 := by
    by_contra h0q
    have hq00 : q0 = 0 := Nat.eq_zero_of_not_pos h0q
    rw [hq00, Nat.zero_mul] at hd1_mul
    have : 1 * 1 ≤ (d - 1) * x1 := Nat.mul_le_mul (by omega) hx1
    omega
  have hstep : (d - 1) * M * x1 < (2 * q0) * x1 := by
    calc (d - 1) * M * x1
        = ((d - 1) * x1) * M := by ring
      _ ≤ (q0 * h0) * M := Nat.mul_le_mul_right M hd1_mul
      _ = q0 * (h0 * M) := by ring
      _ < q0 * x0 := Nat.mul_lt_mul_of_pos_left htiny hq0_pos
      _ < q0 * (2 * x1) := Nat.mul_lt_mul_of_pos_left hx0_lt_2x1 hq0_pos
      _ = (2 * q0) * x1 := by ring
  have hd1_lt : (d - 1) * M < 2 * q0 := Nat.lt_of_mul_lt_mul_right hstep
  have hd_le : d ≤ 2 * (d - 1) := by omega
  calc d * M
      ≤ (2 * (d - 1)) * M := Nat.mul_le_mul_right M hd_le
    _ = 2 * ((d - 1) * M) := by ring
    _ < 2 * (2 * q0) := Nat.mul_lt_mul_of_pos_left hd1_lt (by omega)
    _ = 4 * q0 := by ring

lemma pierce_window_q_lt_four_q0 (a x0 xm : ℕ) (hx0 : 0 < x0) (_hxm : 0 < xm)
    (hhalf : x0 < 2 * xm) (hq0 : 1 ≤ a / x0) :
    a / xm < 4 * (a / x0) := by
  have h1 : (a / xm) * xm ≤ a := Nat.div_mul_le_self a xm
  have h2 : a < (a / x0 + 1) * x0 := by
    have hdm := Nat.div_add_mod a x0
    have hmod := Nat.mod_lt a hx0
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / x0) x0]
    omega
  have h3 : (a / x0 + 1) * x0 < (a / x0 + 1) * (2 * xm) :=
    Nat.mul_lt_mul_of_pos_left hhalf (by omega)
  have h4 : (a / xm) * xm < (2 * (a / x0 + 1)) * xm := by
    have hrew : (a / x0 + 1) * (2 * xm) = (2 * (a / x0 + 1)) * xm := by ring
    omega
  have h5 : a / xm < 2 * (a / x0 + 1) := Nat.lt_of_mul_lt_mul_right h4
  omega

lemma pierce_step_d_bound_shift (a xk xm dk S1 M : ℕ)
    (hxk : 0 < xk) (hxm : 0 < xm) (hhalf : xk < 2 * xm)
    (hqk : 1 ≤ a / xk) (hdk_M : dk * M < 4 * (a / xk))
    (hM_big : 4 * (4 ^ (S1 + 2) * (S1 + 2)) ≤ M)
    (hbound : (a / xk) ^ (S1 + 3) < Nat.factorial (S1 + 2) * dk ^ (S1 + 2) * a) :
    (a / xm) ^ (S1 + 2) < Nat.factorial (S1 + 1) * dk ^ (S1 + 1) * a := by
  have hq_lt : a / xm < 4 * (a / xk) := pierce_window_q_lt_four_q0 a xk xm hxk hxm hhalf hqk
  have hpow_lt : (a / xm) ^ (S1 + 2) < (4 * (a / xk)) ^ (S1 + 2) :=
    Nat.pow_lt_pow_left hq_lt (by omega)
  rw [Nat.mul_pow] at hpow_lt
  have hcoef_lt : 4 ^ (S1 + 2) * (S1 + 2) * dk < a / xk := by
    have h1 : 4 * (4 ^ (S1 + 2) * (S1 + 2) * dk) ≤ dk * M := by
      have hmul := Nat.mul_le_mul_left dk hM_big
      linarith only [hmul]
    omega
  have hfac : Nat.factorial (S1 + 2) = (S1 + 2) * Nat.factorial (S1 + 1) :=
    Nat.factorial_succ (S1 + 1)
  have hstep1 : (a / xk) * (a / xm) ^ (S1 + 2) <
      (a / xk) * (Nat.factorial (S1 + 1) * dk ^ (S1 + 1) * a) := by
    calc (a / xk) * (a / xm) ^ (S1 + 2)
        < (a / xk) * (4 ^ (S1 + 2) * (a / xk) ^ (S1 + 2)) :=
          Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
      _ = 4 ^ (S1 + 2) * (a / xk) ^ (S1 + 3) := by rw [pow_succ]; ring
      _ < 4 ^ (S1 + 2) * (Nat.factorial (S1 + 2) * dk ^ (S1 + 2) * a) :=
          Nat.mul_lt_mul_of_pos_left hbound (by positivity)
      _ = (4 ^ (S1 + 2) * (S1 + 2) * dk) * (Nat.factorial (S1 + 1) * dk ^ (S1 + 1) * a) := by
          rw [hfac, pow_succ]; ring
      _ ≤ (a / xk) * (Nat.factorial (S1 + 1) * dk ^ (S1 + 1) * a) :=
          Nat.mul_le_mul_right _ (le_of_lt hcoef_lt)
  exact Nat.lt_of_mul_lt_mul_left hstep1

/-! ### Part 3: GCD-Reduced Constant-Jump Exponential Collapse Theorem -/

lemma pierce_const_jump_gcd_q_pow_lt (a x0 d r : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hq0 : 0 < a / x0)
    (hx_pos : ∀ k, k ≤ 3 * r + 2 → 0 < (fun y => if y = 0 then 0 else a % y)^[k] x0)
    (hd_eq : ∀ k, k < 3 * r + 2 →
      a / (fun y => if y = 0 then 0 else a % y)^[k + 1] x0 -
        a / (fun y => if y = 0 then 0 else a % y)^[k] x0 = d) :
    (a / x0) ^ (r + 2) <
      Nat.factorial (r + 1) * (d / Nat.gcd (a / x0) d) ^ (r + 1) * a := by
  set M := 3 * r + 1
  set x : ℕ → ℕ := fun k => (fun y => if y = 0 then 0 else a % y)^[k] x0
  have hx_step : ∀ k, k ≤ M + 1 → x (k + 1) = a % x k := by
    intro k hk
    have hne : x k ≠ 0 := Nat.ne_of_gt (hx_pos k (by omega))
    dsimp only [x]
    rw [Function.iterate_succ_apply']
    exact if_neg hne
  have hq_eq : ∀ k, k ≤ M + 1 → a / x k = a / x0 + k * d := by
    intro k
    induction k with
    | zero => intro _; simp [x]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hdk : a / x (k + 1) - a / x k = d := hd_eq k (by omega)
      have hxk_pos : 0 < x k := hx_pos k (by omega)
      have hxk1_pos : 0 < x (k + 1) := hx_pos (k + 1) (by omega)
      have hq_inc : a / x k < a / x (k + 1) := by
        rw [hx_step k (by omega)] at hxk1_pos ⊢
        exact OMA.R_mo_164129_R1_H2_R1.pierce_q_strict_inc a (x k) hxk_pos hxk1_pos
      have : a / x (k + 1) = a / x k + d := by omega
      rw [this, hprev]; ring
  set h : ℕ → ℤ := fun k => (x k : ℤ) - (x (k + 1) : ℤ)
  have hh_pos : ∀ k, k ≤ M + 1 → 0 < h k := by
    intro k hk
    have hxk : 0 < x k := hx_pos k (by omega)
    have hlt : x (k + 1) < x k := by rw [hx_step k hk]; exact Nat.mod_lt a hxk
    dsimp only [h]; omega
  have hbase : ∀ k, k < M →
      (((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ)) * (h k - h (k + 1)) =
        (2 * (d : ℤ) - 1) * h (k + 1) + h (k + 2) := by
    intro k hk
    have hxk : 0 < x k := hx_pos k (by omega)
    have hxk1 : 0 < x (k + 1) := hx_pos (k + 1) (by omega)
    have hxk2 : 0 < x (k + 2) := hx_pos (k + 2) (by omega)
    have hs0 : x (k + 1) = a % x k := hx_step k (by omega)
    have hs1 : x (k + 2) = a % x (k + 1) := hx_step (k + 1) (by omega)
    have hs2 : x (k + 3) = a % x (k + 2) := hx_step (k + 2) (by omega)
    have hd0' : a / (a % x k) - a / x k = d := by rw [← hs0]; exact hd_eq k (by omega)
    have hd1' : a / (a % (a % x k)) - a / (a % x k) = d := by
      rw [← hs0, ← hs1]; exact hd_eq (k + 1) (by omega)
    have hbe := OMA.R_mo_164129_R1_H2_R1.pierce_const_jump_base_eq a (x k) d hxk
      (by rw [← hs0]; exact hxk1) (by rw [← hs0, ← hs1]; exact hxk2) hd0' hd1'
    dsimp only at hbe
    rw [← hs0, ← hs1, ← hs2] at hbe
    have hqk := hq_eq k (by omega)
    have hqkZ : ((a / x k : ℕ) : ℤ) = ((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ) := by exact_mod_cast hqk
    rw [hqkZ] at hbe
    exact hbe
  set g := Nat.gcd (a / x0) d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (a / x0) hd
  have hg_dvd_q0 : (g : ℤ) ∣ ((a / x0 : ℕ) : ℤ) := by exact_mod_cast Nat.gcd_dvd_left (a / x0) d
  have hg_dvd_d : (g : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.gcd_dvd_right (a / x0) d
  -- Base divisibility: g | h k for ALL 1 <= k <= M + 1
  have hh_gcd_dvd : ∀ k, 1 ≤ k → k ≤ M + 1 → (g : ℤ) ∣ h k := by
    intro k hk1 hkM
    have hprev_dm : ((a / x (k - 1) : ℕ) : ℤ) * (x (k - 1) : ℤ) + (x k : ℤ) = (a : ℤ) := by
      have hstep : x k = a % x (k - 1) := by
        have := hx_step (k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
      have hdm : a / x (k - 1) * x (k - 1) + a % x (k - 1) = a := by
        have := Nat.div_add_mod a (x (k - 1)); rw [Nat.mul_comm] at this; exact this
      rw [← hstep] at hdm
      exact_mod_cast hdm
    have hcur_dm : ((a / x k : ℕ) : ℤ) * (x k : ℤ) + (x (k + 1) : ℤ) = (a : ℤ) := by
      have hstep : x (k + 1) = a % x k := hx_step k hkM
      have hdm : a / x k * x k + a % x k = a := by
        have := Nat.div_add_mod a (x k); rw [Nat.mul_comm] at this; exact this
      rw [← hstep] at hdm
      exact_mod_cast hdm
    have hhk_eq : h k = ((a / x k : ℕ) : ℤ) * (x k : ℤ) -
        ((a / x (k - 1) : ℕ) : ℤ) * (x (k - 1) : ℤ) := by
      dsimp only [h]; linarith only [hprev_dm, hcur_dm]
    have hq_dvd : ∀ j ≤ M + 1, (g : ℤ) ∣ ((a / x j : ℕ) : ℤ) := by
      intro j hj
      have hqjZ : ((a / x j : ℕ) : ℤ) = ((a / x0 : ℕ) : ℤ) + (j : ℤ) * (d : ℤ) := by
        exact_mod_cast hq_eq j hj
      rw [hqjZ]
      exact dvd_add hg_dvd_q0 (dvd_mul_of_dvd_right hg_dvd_d (j : ℤ))
    rw [hhk_eq]
    exact dvd_sub (dvd_mul_of_dvd_left (hq_dvd k hkM) _)
      (dvd_mul_of_dvd_left (hq_dvd (k - 1) (by omega)) _)
  have hq0Z : (0 : ℤ) < ((a / x0 : ℕ) : ℤ) := by exact_mod_cast hq0
  have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  let altDiff : (ℕ → ℤ) → ℕ → ℕ → ℤ := fun f m => (fun p k => p k - p (k + 1))^[m] f
  have halt0 : ∀ f k, altDiff f 0 k = f k := fun _ _ => rfl
  have halts : ∀ f m k, altDiff f (m + 1) k = altDiff f m k - altDiff f m (k + 1) := by
    intro f m k; dsimp only [altDiff]; rw [Function.iterate_succ_apply']
  have altDiff_rec_const : ∀ m k, m + k < M →
      (((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ)) * (altDiff h m k - altDiff h m (k + 1)) =
        (((m : ℤ) + 2) * (d : ℤ) - 1) * altDiff h m (k + 1) + altDiff h m (k + 2) := by
    intro m
    induction m with
    | zero => intro k hk; simpa [halt0] using hbase k (by omega)
    | succ m ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hmcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [hcast] at h2
      simp only [halts, hmcast]
      linarith only [h1, h2]
  have altDiff_pos_const : ∀ m k, 2 * m + k ≤ M + 1 → 0 < altDiff h m k := by
    intro m
    induction m with
    | zero => intro k hk; simpa [halt0] using hh_pos k (by omega)
    | succ m ih =>
      intro k hk
      have hrec := altDiff_rec_const m k (by omega)
      have h1 : 0 < altDiff h m (k + 1) := ih (k + 1) (by omega)
      have h2 : 0 < altDiff h m (k + 2) := ih (k + 2) (by omega)
      have hq_pos : 0 < ((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ) := by nlinarith only [hq0Z, hdZ]
      have hcoef_pos : 0 < ((m : ℤ) + 2) * (d : ℤ) - 1 := by nlinarith only [hdZ]
      have hrhs : 0 < (((m : ℤ) + 2) * (d : ℤ) - 1) * altDiff h m (k + 1) + altDiff h m (k + 2) :=
        add_pos (mul_pos hcoef_pos h1) h2
      have hdiff_pos : 0 < altDiff h m k - altDiff h m (k + 1) :=
        pos_of_mul_pos_right (by linarith only [hrec, hrhs]) (le_of_lt hq_pos)
      rw [halts]; exact hdiff_pos
  have altDiff_mono_const : ∀ m k, 2 * m + k + 2 ≤ M + 1 → altDiff h m (k + 1) < altDiff h m k := by
    intro m k hk
    have hpos := altDiff_pos_const (m + 1) k (by omega)
    simp only [halts] at hpos
    linarith only [hpos]
  have altDiff_upper_const : ∀ m k, 2 * m + k ≤ M →
      ((a / x0 : ℕ) : ℤ) ^ m * altDiff h m k ≤
        ((Nat.factorial (m + 1) : ℕ) : ℤ) * (d : ℤ) ^ m * h 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      simp only [zero_add, pow_zero, one_mul, Nat.factorial_one, Nat.cast_one, halt0]
      induction k with
      | zero => exact le_refl (h 0)
      | succ k ihk =>
        have hlt := altDiff_mono_const 0 k (by omega)
        simp only [halt0] at hlt
        have hle := ihk (by omega)
        linarith only [hlt, hle]
    | succ m ih =>
      intro k hk
      have hrec := altDiff_rec_const m k (by omega)
      have hpos_next := altDiff_pos_const (m + 1) k (by omega)
      have hq_ge : ((a / x0 : ℕ) : ℤ) ≤ ((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ) := by
        nlinarith only [hdZ]
      have h1 : ((a / x0 : ℕ) : ℤ) * altDiff h (m + 1) k ≤
          (((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ)) * altDiff h (m + 1) k :=
        mul_le_mul_of_nonneg_right hq_ge (le_of_lt hpos_next)
      have hmono1 : altDiff h m (k + 2) < altDiff h m (k + 1) :=
        altDiff_mono_const m (k + 1) (by omega)
      have hstep : ((a / x0 : ℕ) : ℤ) * altDiff h (m + 1) k ≤
          ((m : ℤ) + 2) * (d : ℤ) * altDiff h m (k + 1) := by
        simp only [halts] at h1 hrec ⊢
        linarith only [h1, hrec, hmono1]
      have hih := ih (k + 1) (by omega)
      have hqr_nn : 0 ≤ ((a / x0 : ℕ) : ℤ) ^ m := pow_nonneg (le_of_lt hq0Z) m
      have hmul1 : ((a / x0 : ℕ) : ℤ) ^ m * (((a / x0 : ℕ) : ℤ) * altDiff h (m + 1) k) ≤
          ((a / x0 : ℕ) : ℤ) ^ m * (((m : ℤ) + 2) * (d : ℤ) * altDiff h m (k + 1)) :=
        mul_le_mul_of_nonneg_left hstep hqr_nn
      have hcoef_nn : 0 ≤ ((m : ℤ) + 2) * (d : ℤ) := by nlinarith only [hdZ]
      have hmul2 : ((m : ℤ) + 2) * (d : ℤ) * (((a / x0 : ℕ) : ℤ) ^ m * altDiff h m (k + 1)) ≤
          ((m : ℤ) + 2) * (d : ℤ) * (((Nat.factorial (m + 1) : ℕ) : ℤ) * (d : ℤ) ^ m * h 0) :=
        mul_le_mul_of_nonneg_left hih hcoef_nn
      have hfac : ((Nat.factorial (m + 2) : ℕ) : ℤ) =
          ((m : ℤ) + 2) * ((Nat.factorial (m + 1) : ℕ) : ℤ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hlhs : ((a / x0 : ℕ) : ℤ) ^ (m + 1) * altDiff h (m + 1) k =
          ((a / x0 : ℕ) : ℤ) ^ m * (((a / x0 : ℕ) : ℤ) * altDiff h (m + 1) k) := by ring
      have hmid : ((a / x0 : ℕ) : ℤ) ^ m * (((m : ℤ) + 2) * (d : ℤ) * altDiff h m (k + 1)) =
          ((m : ℤ) + 2) * (d : ℤ) * (((a / x0 : ℕ) : ℤ) ^ m * altDiff h m (k + 1)) := by ring
      have hrhs : ((m : ℤ) + 2) * (d : ℤ) * (((Nat.factorial (m + 1) : ℕ) : ℤ) * (d : ℤ) ^ m * h 0) =
          ((Nat.factorial (m + 2) : ℕ) : ℤ) * (d : ℤ) ^ (m + 1) * h 0 := by
        rw [hfac]; ring
      linarith only [hlhs, hmul1, hmid, hmul2, hrhs]
  -- Core new theorem: g^(m + 1) | altDiff h m k for all k >= m + 1 with 2*m + k <= M + 1!
  have altDiff_dvd_const : ∀ m k, m + 1 ≤ k → 2 * m + k ≤ M + 1 →
      (g : ℤ) ^ (m + 1) ∣ altDiff h m k := by
    intro m
    induction m with
    | zero =>
      intro k hk1 hkM
      simpa [halt0, pow_one] using hh_gcd_dvd k hk1 (by omega)
    | succ m ih =>
      intro k hk1 hkM
      set k' := k - 1
      have hk_eq : k = k' + 1 := by omega
      rw [hk_eq]
      have hrec := altDiff_rec_const m k' (by omega)
      have hrearr : altDiff h (m + 1) (k' + 1) =
          (((m : ℤ) + 2) * (d : ℤ)) * altDiff h m (k' + 1) -
            (((a / x0 : ℕ) : ℤ) + (k' : ℤ) * (d : ℤ)) * (altDiff h m k' - altDiff h m (k' + 1)) := by
        rw [halts]
        linarith only [hrec]
      have hdvd1 : (g : ℤ) ^ (m + 1) ∣ altDiff h m k' := ih k' (by omega) (by omega)
      have hdvd2 : (g : ℤ) ^ (m + 1) ∣ altDiff h m (k' + 1) := ih (k' + 1) (by omega) (by omega)
      have hdvd_t1 : (g : ℤ) ^ (m + 2) ∣ (((m : ℤ) + 2) * (d : ℤ)) * altDiff h m (k' + 1) := by
        have hdg : (g : ℤ) ∣ ((m : ℤ) + 2) * (d : ℤ) := dvd_mul_of_dvd_right hg_dvd_d _
        have hpow : (g : ℤ) ^ (m + 2) = (g : ℤ) * (g : ℤ) ^ (m + 1) := by rw [pow_succ']
        rw [hpow]
        exact mul_dvd_mul hdg hdvd2
      have hdvd_t2 : (g : ℤ) ^ (m + 2) ∣
          (((a / x0 : ℕ) : ℤ) + (k' : ℤ) * (d : ℤ)) * (altDiff h m k' - altDiff h m (k' + 1)) := by
        have hqg : (g : ℤ) ∣ ((a / x0 : ℕ) : ℤ) + (k' : ℤ) * (d : ℤ) :=
          dvd_add hg_dvd_q0 (dvd_mul_of_dvd_right hg_dvd_d _)
        have hpow : (g : ℤ) ^ (m + 2) = (g : ℤ) * (g : ℤ) ^ (m + 1) := by rw [pow_succ']
        rw [hpow]
        exact mul_dvd_mul hqg (dvd_sub hdvd1 hdvd2)
      rw [hrearr]
      exact dvd_sub hdvd_t1 hdvd_t2
  -- Evaluate at m = r, k = r + 1!
  have hpos_r : 0 < altDiff h r (r + 1) := altDiff_pos_const r (r + 1) (by omega)
  have hdvd_r : (g : ℤ) ^ (r + 1) ∣ altDiff h r (r + 1) := altDiff_dvd_const r (r + 1) (le_refl _) (by omega)
  have hge_g : (g : ℤ) ^ (r + 1) ≤ altDiff h r (r + 1) := Int.le_of_dvd hpos_r hdvd_r
  have hup_r := altDiff_upper_const r (r + 1) (by omega)
  have hx0_eq : x 0 = x0 := rfl
  have hx1_eq : x 1 = a % x0 := hx_step 0 (by omega)
  have hh0_eq : h 0 = ((x0 - a % x0 : ℕ) : ℤ) := by
    have hlt : a % x0 < x0 := Nat.mod_lt a (hx_pos 0 (by omega))
    dsimp only [h]; rw [hx0_eq, hx1_eq]; omega
  have hpow_le : (a / x0) ^ r * g ^ (r + 1) ≤ Nat.factorial (r + 1) * d ^ r * (x0 - a % x0) := by
    have h1 : ((a / x0 : ℕ) : ℤ) ^ r * (g : ℤ) ^ (r + 1) ≤
        ((a / x0 : ℕ) : ℤ) ^ r * altDiff h r (r + 1) :=
      mul_le_mul_of_nonneg_left hge_g (pow_nonneg (le_of_lt hq0Z) r)
    have h2 : ((a / x0 : ℕ) : ℤ) ^ r * (g : ℤ) ^ (r + 1) ≤
        ((Nat.factorial (r + 1) : ℕ) : ℤ) * (d : ℤ) ^ r * ((x0 - a % x0 : ℕ) : ℤ) := by
      rw [← hh0_eq]; exact le_trans h1 hup_r
    exact_mod_cast h2
  have hh0_lt := OMA.R_mo_164129_R1_H2_R1.pierce_h0_bound a x0 (hx_pos 0 (by omega))
    (by rw [← hx1_eq]; exact hx_pos 1 (by omega))
  have hd0_val : a / (a % x0) - a / x0 = d := by rw [← hx1_eq]; exact hd_eq 0 (by omega)
  rw [hd0_val] at hh0_lt
  have hmul_lt : (a / x0) ^ (r + 2) * g ^ (r + 1) < Nat.factorial (r + 1) * d ^ (r + 1) * a := by
    have hfac_pos : 0 < Nat.factorial (r + 1) * d ^ r := by positivity
    calc (a / x0) ^ (r + 2) * g ^ (r + 1)
        = ((a / x0) ^ r * g ^ (r + 1)) * (a / x0) ^ 2 := by ring
      _ ≤ (Nat.factorial (r + 1) * d ^ r * (x0 - a % x0)) * (a / x0) ^ 2 :=
          Nat.mul_le_mul_right _ hpow_le
      _ = (Nat.factorial (r + 1) * d ^ r) * ((a / x0) ^ 2 * (x0 - a % x0)) := by ring
      _ < (Nat.factorial (r + 1) * d ^ r) * (d * a) := Nat.mul_lt_mul_of_pos_left hh0_lt hfac_pos
      _ = Nat.factorial (r + 1) * d ^ (r + 1) * a := by ring
  have hd_fac : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right (a / x0) d)).symm
  have hcancel : (a / x0) ^ (r + 2) * g ^ (r + 1) <
      (Nat.factorial (r + 1) * (d / g) ^ (r + 1) * a) * g ^ (r + 1) := by
    have hrhs_eq : Nat.factorial (r + 1) * d ^ (r + 1) * a =
        (Nat.factorial (r + 1) * (d / g) ^ (r + 1) * a) * g ^ (r + 1) := by
      conv_lhs => rw [hd_fac]
      rw [Nat.mul_pow]
      ring
    rwa [hrhs_eq] at hmul_lt
  exact Nat.lt_of_mul_lt_mul_right hcancel

/-! ### Part 4: Acyclic Exit-Charging and Main Reduction Theorem -/

lemma elim_bad_plat_gcd (a b S1 S2 D K W W1 : ℕ)
    (ha : 4 ≤ a) (hS2 : 1 ≤ S2) (hD : 1 ≤ D)
    (hK_shift : 2 * (4 ^ (S1 + 2) * (S1 + 2)) ≤ K)
    (hK_win : 3 * S2 + 4 ≤ K)
    (hW_big : W1 + 3 * S2 + 4 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    let dj := fun n => a / (a % iter n) - a / iter n
    let dnext := fun n => a / (a % (a % iter n)) - a / (a % iter n)
    let dnext2 := fun n => a / (a % (a % (a % iter n))) - a / (a % (a % iter n))
    let GoodH1 := (Finset.range b).filter (fun k =>
      a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
        (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        D < dj k ∧ dnext k = dj k ∧ dnext2 k ≠ dj k ∧
        (a / iter k) ^ (S1 + 2) < Nat.factorial (S1 + 1) * (dj k) ^ (S1 + 1) * a)
    let BadPlat := (Finset.range b).filter (fun k =>
      a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        D < dj k ∧ dnext k = dj k ∧ dnext2 k = dj k ∧
        (a / iter k) ^ (S1 + 3) < Nat.factorial (S1 + 2) * (dj k) ^ (S1 + 2) * a ∧
        Nat.factorial (S2 + 1) * (dj k / Nat.gcd (a / iter k) (dj k)) ^ (S2 + 1) * a ≤
          (a / iter k) ^ (S2 + 2))
    BadPlat.card ≤ (3 * S2) * GoodH1.card + 3 * S2 := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  have hKL_win : 2 * (3 * S2 + 3) ≤ K * L := by
    have : (3 * S2 + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_win hL2
    omega
  have hKL_shift : 4 * (4 ^ (S1 + 2) * (S1 + 2)) ≤ K * L := by
    have : (2 * (4 ^ (S1 + 2) * (S1 + 2))) * 2 ≤ K * L := Nat.mul_le_mul hK_shift hL2
    linarith only [this]
  have hKL2 : 2 ≤ K * L := by omega
  let dj : ℕ → ℕ := fun n => a / (a % iter n) - a / iter n
  let dnext : ℕ → ℕ := fun n => a / (a % (a % iter n)) - a / (a % iter n)
  let dnext2 : ℕ → ℕ := fun n => a / (a % (a % (a % iter n))) - a / (a % (a % iter n))
  let GoodH1 := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < dj k ∧ dnext k = dj k ∧ dnext2 k ≠ dj k ∧
      (a / iter k) ^ (S1 + 2) < Nat.factorial (S1 + 1) * (dj k) ^ (S1 + 1) * a)
  let BadPlat := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < dj k ∧ dnext k = dj k ∧ dnext2 k = dj k ∧
      (a / iter k) ^ (S1 + 3) < Nat.factorial (S1 + 2) * (dj k) ^ (S1 + 2) * a ∧
      Nat.factorial (S2 + 1) * (dj k / Nat.gcd (a / iter k) (dj k)) ^ (S2 + 1) * a ≤
        (a / iter k) ^ (S2 + 2))
  let CrossSq := (Finset.range b).filter (fun c => a < (iter c) ^ 2 ∧ (iter (c + 1)) ^ 2 ≤ a)
  change BadPlat.card ≤ (3 * S2) * GoodH1.card + 3 * S2
  have hsub : BadPlat ⊆
      ((Finset.Icc 1 (3 * S2)).biUnion (fun j => GoodH1.image (fun m => m - j))) ∪
      ((Finset.range (3 * S2)).biUnion (fun i => CrossSq.image (fun c => c - i))) := by
    intro k hk
    simp only [BadPlat, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxsq, htopK, hwin, hDlt, hdnext_eq, hdnext2_eq, hord, hfail_gcd⟩
    set d := dj k
    have hd2 : 2 ≤ d := by omega
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at hxsq
    have hqk1 : 1 ≤ a / iter k := by
      have h1 : iter k * 1 ≤ iter k * (K * L ^ 2) :=
        Nat.mul_le_mul_left _ (by nlinarith only [hK_win, hLsq1])
      exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by omega)
    have hwinN := pierce_window_x_lt_two a b k (3 * S2 + 3) (K * L) hKL_win hKL2 hxk_pos
      (fun j hj => hwin j (by omega))
    -- Not all t <= 3 * S2 + 1 can satisfy dj (k + t) = d
    have hex_neq : ∃ t ≤ 3 * S2 + 1, dj (k + t) ≠ d := by
      by_contra hall
      push Not at hall
      have hpos' : ∀ i ≤ 3 * S2 + 2, 0 < ((fun y => if y = 0 then 0 else a % y)^[i] (iter k)) := by
        intro i hi; rw [← iter_add a b k i]; exact (hwinN i (by omega)).1
      have hdeq' : ∀ i < 3 * S2 + 2,
          a / ((fun y => if y = 0 then 0 else a % y)^[i + 1] (iter k)) -
            a / ((fun y => if y = 0 then 0 else a % y)^[i] (iter k)) = d := by
        intro i hi
        rw [← iter_add a b k (i + 1), ← iter_add a b k i]
        change a / iter (k + (i + 1)) - a / iter (k + i) = d
        have hstep : iter (k + (i + 1)) = a % iter (k + i) := by
          rw [show k + (i + 1) = (k + i) + 1 by omega]
          exact iter_succ_of_pos a b (k + i) (hwinN i (by omega)).1
        rw [hstep]
        exact hall i (by omega)
      have hbound := pierce_const_jump_gcd_q_pow_lt a (iter k) d S2 hS2 (by omega)
        (by omega) hpos' hdeq'
      omega
    -- Take the first t <= 3 * S2 + 1 with dj (k + t) != d
    let Ssame := (Finset.range (k + 3 * S2 + 2)).filter (fun n => dj n = d)
    have hk_in : k ∈ Ssame := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    have hnot_in : ∃ t ≤ 3 * S2 + 1, k + t ∉ Ssame := by
      obtain ⟨t, htN, htne⟩ := hex_neq
      exact ⟨t, htN, fun hm => htne (Finset.mem_filter.mp hm).2⟩
    obtain ⟨t, htN, ht1, ht_not, hall_in⟩ := exists_first_not_mem Ssame k (3 * S2 + 1) hk_in hnot_in
    have hstep0 : iter (k + 1) = a % iter k := iter_succ_of_pos a b k hxk_pos
    have hstep1 : iter (k + 2) = a % (a % iter k) := by
      have hs : iter ((k + 1) + 1) = a % iter (k + 1) :=
        iter_succ_of_pos a b (k + 1) (hwinN 1 (by omega)).1
      rw [show k + 2 = (k + 1) + 1 by omega, hs, hstep0]
    have ht3 : 3 ≤ t := by
      by_contra hlt3
      have hcases : t = 1 ∨ t = 2 := by omega
      rcases hcases with rfl | rfl
      · apply ht_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [dj]; rw [hstep0]; exact hdnext_eq
      · apply ht_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [dj]; rw [hstep1]; exact hdnext2_eq
    set j := t - 2
    have hj1 : 1 ≤ j := by omega
    have hj_le : j ≤ 3 * S2 := by omega
    set m := k + j
    have hm_pos : 0 < iter m := (hwinN j (by omega)).1
    have hm1_pos : 0 < iter (m + 1) := by
      rw [show m + 1 = k + (j + 1) by omega]; exact (hwinN (j + 1) (by omega)).1
    have hm2_pos : 0 < iter (m + 2) := by
      rw [show m + 2 = k + (j + 2) by omega]; exact (hwinN (j + 2) (by omega)).1
    have hm_lt_b : m < b := by have hle : iter m + m ≤ b := iter_pos_add_le_b a b m hm_pos; omega
    have hm_dj : dj m = d := (Finset.mem_filter.mp (hall_in j (by omega))).2
    have hm_dnext : dnext m = d := by
      have hs : iter (m + 1) = a % iter m := iter_succ_of_pos a b m hm_pos
      have h1 := (Finset.mem_filter.mp (hall_in (j + 1) (by omega))).2
      rw [show k + (j + 1) = m + 1 by omega] at h1
      dsimp only [dnext]; rw [← hs]; exact h1
    have hm_dnext2_ne : dnext2 m ≠ d := by
      have hs1 : iter (m + 1) = a % iter m := iter_succ_of_pos a b m hm_pos
      have hs2 : iter (m + 2) = a % (a % iter m) := by
        have hs : iter ((m + 1) + 1) = a % iter (m + 1) := iter_succ_of_pos a b (m + 1) hm1_pos
        rw [show m + 2 = (m + 1) + 1 by omega, hs, hs1]
      dsimp only [dnext2]
      rw [← hs2, show m + 2 = k + t by omega]
      intro heq
      exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
    by_cases hmsq : (iter m) ^ 2 ≤ a
    · obtain ⟨i, hij, h1, h2⟩ := exists_cross_pow_in_window a b k j 2 a hxsq hmsq
      have hki_pos : 0 < iter (k + i) := (hwinN i (by omega)).1
      have hki_lt_b : k + i < b := by
        have hle : iter (k + i) + (k + i) ≤ b := iter_pos_add_le_b a b (k + i) hki_pos; omega
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + i, ?_, by omega⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki_lt_b, h1, h2⟩
    · push Not at hmsq
      -- Prove the shifted order-(S1 + 2) bound at m using pierce_step_d_bound_shift!
      have hx1_pos : 0 < a % iter k := by rw [← hstep0]; exact (hwinN 1 (by omega)).1
      have hd_M_lt : d * (K * L) < 4 * (a / iter k) :=
        pierce_d_mul_M_lt_four_q a (iter k) (K * L) hxk_pos hx1_pos hKL2
          (by simpa using hwin 0 (by omega)) hd2
      have hm_ord : (a / iter m) ^ (S1 + 2) < Nat.factorial (S1 + 1) * d ^ (S1 + 1) * a :=
        pierce_step_d_bound_shift a (iter k) (iter m) d S1 (K * L) hxk_pos hm_pos
          (hwinN j (by omega)).2 hqk1 hd_M_lt hKL_shift hord
      refine Finset.mem_union_left _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_le⟩, Finset.mem_image.mpr ⟨m, ?_, by omega⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmsq, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (iter_antitone a b k m (by omega))) htopK
      · intro i hiW1
        rw [show m + i = k + (j + i) by omega]
        exact hwin (j + i) (by omega)
      · rw [hm_dj]; exact hDlt
      · rw [hm_dj, hm_dnext]
      · rw [hm_dj]; exact hm_dnext2_ne
      · rw [hm_dj]; exact hm_ord
  have h1 : ((Finset.Icc 1 (3 * S2)).biUnion (fun j => GoodH1.image (fun m => m - j))).card ≤
      (3 * S2) * GoodH1.card := by
    calc ((Finset.Icc 1 (3 * S2)).biUnion (fun j => GoodH1.image (fun m => m - j))).card
        ≤ ∑ j ∈ Finset.Icc 1 (3 * S2), (GoodH1.image (fun m => m - j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc 1 (3 * S2), GoodH1.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = (Finset.Icc 1 (3 * S2)).card * GoodH1.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = (3 * S2) * GoodH1.card := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have h2 : ((Finset.range (3 * S2)).biUnion (fun i => CrossSq.image (fun c => c - i))).card ≤ 3 * S2 := by
    calc ((Finset.range (3 * S2)).biUnion (fun i => CrossSq.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range (3 * S2), (CrossSq.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (3 * S2), CrossSq.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range (3 * S2), 1 := Finset.sum_le_sum (fun _ _ => card_cross_pow_le_one a b 2 a)
      _ = 3 * S2 := by simp
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2))

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H2_R1.H3 := by
  rintro ⟨S1, hS1, D1, hD1, K1, hK1, W1, hW1, C1, hC1⟩
  rintro ⟨S2, hS2, D2, hD2, K2, hK2, W2, hW2, C2, hC2⟩
  set S := S1 + 1
  have hS_ge1 : 1 ≤ S := by omega
  set D := max D1 D2
  have hD_ge1 : 1 ≤ D := le_trans hD1 (le_max_left _ _)
  set K_req := max (2 * (4 ^ (S1 + 2) * (S1 + 2))) (3 * S2 + 4)
  set K := max (max K1 K2) K_req
  have hK_ge1 : 1 ≤ K := le_trans hK1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hK_shift : 2 * (4 ^ (S1 + 2) * (S1 + 2)) ≤ K :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_win : 3 * S2 + 4 ≤ K :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  set W := max W1 W2 + 3 * S2 + 4
  have hW_ge1 : 1 ≤ W := by omega
  refine ⟨S, hS_ge1, D, hD_ge1, K, hK_ge1, W, hW_ge1, (3 * S2 + 1) * C1 + C2 + 3 * S2, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  have hKL_shift : 4 * (4 ^ (S1 + 2) * (S1 + 2)) ≤ K * L := by
    have : (2 * (4 ^ (S1 + 2) * (S1 + 2))) * 2 ≤ K * L := Nat.mul_le_mul hK_shift hL2
    linarith only [this]
  have hKL2 : 2 ≤ K * L := by
    have : (3 * S2 + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_win hL2
    omega
  let dj : ℕ → ℕ := fun n => a / (a % iter n) - a / iter n
  let dnext : ℕ → ℕ := fun n => a / (a % (a % iter n)) - a / (a % iter n)
  let dnext2 : ℕ → ℕ := fun n => a / (a % (a % (a % iter n))) - a / (a % (a % iter n))
  let Target := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < dj k ∧ dnext k = dj k ∧
      (a / iter k) ^ (S + 2) < Nat.factorial (S + 1) * (dj k) ^ (S + 1) * a)
  let GoodH1 := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < dj k ∧ dnext k = dj k ∧ dnext2 k ≠ dj k ∧
      (a / iter k) ^ (S1 + 2) < Nat.factorial (S1 + 1) * (dj k) ^ (S1 + 1) * a)
  let GoodH2 := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      (∀ j < W2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < dj k ∧ dnext k = dj k ∧ dnext2 k = dj k ∧
      (a / iter k) ^ (S2 + 2) <
        Nat.factorial (S2 + 1) * (dj k / Nat.gcd (a / iter k) (dj k)) ^ (S2 + 1) * a)
  let BadPlat := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < dj k ∧ dnext k = dj k ∧ dnext2 k = dj k ∧
      (a / iter k) ^ (S1 + 3) < Nat.factorial (S1 + 2) * (dj k) ^ (S1 + 2) * a ∧
      Nat.factorial (S2 + 1) * (dj k / Nat.gcd (a / iter k) (dj k)) ^ (S2 + 1) * a ≤
        (a / iter k) ^ (S2 + 2))
  change Target.card ≤ ((3 * S2 + 1) * C1 + C2 + 3 * S2) * L ^ 2
  have hGoodH1_le : GoodH1.card ≤ C1 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
    intro k hk
    simp only [GoodH1, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxsq, htopK, hwin, hDlt, hd1, hd2, hord⟩
    have hK1_le : K1 ≤ K := le_trans (le_max_left K1 K2) (le_max_left _ _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxsq, ?_, ?_, ?_, hd1, hd2, hord⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK1_le)) htopK
    · intro j hjW1
      have h1 := hwin j hjW1
      have hK1L : K1 * L ≤ K * L := Nat.mul_le_mul_right L hK1_le
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hK1L) h1
    · exact lt_of_le_of_lt (le_max_left D1 D2) hDlt
  have hGoodH2_le : GoodH2.card ≤ C2 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
    intro k hk
    simp only [GoodH2, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxsq, htopK, hwin, hDlt, hd1, hd2, hgcd⟩
    have hK2_le : K2 ≤ K := le_trans (le_max_right K1 K2) (le_max_left _ _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxsq, ?_, ?_, ?_, hd1, hd2, hgcd⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK2_le)) htopK
    · intro j hjW2
      have h1 := hwin j hjW2
      have hK2L : K2 * L ≤ K * L := Nat.mul_le_mul_right L hK2_le
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hK2L) h1
    · exact lt_of_le_of_lt (le_max_right D1 D2) hDlt
  have hBadPlat_le : BadPlat.card ≤ (3 * S2) * C1 * L ^ 2 + 3 * S2 * L ^ 2 := by
    have h1 := elim_bad_plat_gcd a b S1 S2 D K W W1 ha hS2 hD_ge1 hK_shift hK_win
      (by omega : W1 + 3 * S2 + 4 ≤ W)
    have h2 : (3 * S2) * GoodH1.card ≤ (3 * S2) * (C1 * L ^ 2) :=
      Nat.mul_le_mul_left (3 * S2) hGoodH1_le
    have h3 : 3 * S2 ≤ 3 * S2 * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    have hrew : (3 * S2) * (C1 * L ^ 2) = (3 * S2) * C1 * L ^ 2 := by ring
    calc BadPlat.card
        ≤ (3 * S2) * GoodH1.card + 3 * S2 := h1
      _ ≤ (3 * S2) * (C1 * L ^ 2) + 3 * S2 * L ^ 2 := Nat.add_le_add h2 h3
      _ = (3 * S2) * C1 * L ^ 2 + 3 * S2 * L ^ 2 := by rw [hrew]
  have hcover : Target ⊆ GoodH1 ∪ GoodH2 ∪ BadPlat := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxsq, htopK, hwin, hDlt, hd1, hord⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at hxsq
    have hqk1 : 1 ≤ a / iter k := by
      have h1 : iter k * 1 ≤ iter k * (K * L ^ 2) :=
        Nat.mul_le_mul_left _ (by nlinarith only [hK_win, hLsq1])
      exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by omega)
    have hord' : (a / iter k) ^ (S1 + 3) < Nat.factorial (S1 + 2) * (dj k) ^ (S1 + 2) * a := by
      simpa [S, Nat.add_assoc] using hord
    by_cases hd2 : dnext2 k = dj k
    · by_cases hgcd : (a / iter k) ^ (S2 + 2) <
          Nat.factorial (S2 + 1) * (dj k / Nat.gcd (a / iter k) (dj k)) ^ (S2 + 1) * a
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxsq, htopK,
            fun j hj => hwin j (by omega), hDlt, hd1, hd2, hgcd⟩))
      · push Not at hgcd
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxsq, htopK, hwin, hDlt, hd1, hd2, hord', hgcd⟩)
    · -- Isolated endpoint: k ∈ GoodH1 directly via pierce_step_d_bound_shift (with xm = xk)!
      have hx1_pos : 0 < a % iter k := by
        have hstep := hwin 0 (by omega)
        simp only [Nat.add_zero] at hstep
        by_contra h0
        have heq0 : a % iter k = 0 := by omega
        rw [heq0, Nat.sub_zero] at hstep
        have : iter k * 1 ≤ iter k * (K * L) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hd_ge2 : 2 ≤ dj k := by omega
      have hd_M_lt : dj k * (K * L) < 4 * (a / iter k) :=
        pierce_d_mul_M_lt_four_q a (iter k) (K * L) hxk_pos hx1_pos hKL2
          (by simpa using hwin 0 (by omega)) hd_ge2
      have hk_ord1 : (a / iter k) ^ (S1 + 2) < Nat.factorial (S1 + 1) * (dj k) ^ (S1 + 1) * a :=
        pierce_step_d_bound_shift a (iter k) (iter k) (dj k) S1 (K * L) hxk_pos hxk_pos
          (by omega) hqk1 hd_M_lt hKL_shift hord'
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxsq, htopK,
          fun j hj => hwin j (by omega), hDlt, hd1, hd2, hk_ord1⟩))
  have htot1 := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (GoodH1 ∪ GoodH2) BadPlat
  have hu2 := Finset.card_union_le GoodH1 GoodH2
  have hrew : ((3 * S2 + 1) * C1 + C2 + 3 * S2) * L ^ 2 =
      C1 * L ^ 2 + C2 * L ^ 2 + (3 * S2) * C1 * L ^ 2 + 3 * S2 * L ^ 2 := by ring
  omega

end OMA.R_mo_164129_R1_H2_R1_H3_R1
