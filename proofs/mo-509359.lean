import OMAStatements.S_mo_509359
import Mathlib

open MeasureTheory

namespace OMA.Aux509359

noncomputable section

def pos : List Bool → ℝ
  | [] => 0
  | b :: u => (if b then 2/3 else 0) + pos u / 3

def val : List Bool → ℝ
  | [] => 0
  | b :: u => (if b then 1/2 else 0) + val u / 2

def K (x : ℝ) : ℝ := sSup (val '' {u | pos u ≤ x})

def R (t : ℝ) : ℝ := min 1 (2 * Real.sqrt t)

def rho (y : ℝ) : ℝ := R (9 * y - 2) / 4 + R (9 * y - 8) / 4

def S : ℕ → ℝ → ℝ
  | 0 => rho
  | k + 1 => fun x => S k (9 * x) + S k (9 * x - 6)

def A (x : ℝ) : ℝ := ∑' k, (1 / 4 : ℝ) ^ k * S k x

def B (y : ℝ) : ℝ := A (3 * y) / 2

/-- density of R -/
def r (t : ℝ) : ℝ := if 0 < t ∧ t ≤ 1 / 4 then t ^ (-(1 / 2 : ℝ)) else 0

def drho (y : ℝ) : ℝ := 9 / 4 * r (9 * y - 2) + 9 / 4 * r (9 * y - 8)

def dS : ℕ → ℝ → ℝ
  | 0 => drho
  | k + 1 => fun x => 9 * dS k (9 * x) + 9 * dS k (9 * x - 6)

def a (x : ℝ) : ℝ := ∑' k, (1 / 4 : ℝ) ^ k * dS k x

/-- even/odd digit parts -/
def ev : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b :: _ :: u => b :: false :: ev u

def od : List Bool → List Bool
  | [] => []
  | [_] => [false]
  | _ :: c :: u => false :: c :: od u


theorem pos_nil : pos [] = 0 := rfl
theorem pos_cons (b : Bool) (u : List Bool) : pos (b :: u) = (if b then 2/3 else 0) + pos u / 3 := rfl
theorem val_cons (b : Bool) (u : List Bool) : val (b :: u) = (if b then 1/2 else 0) + val u / 2 := rfl

theorem pos_nonneg (v : List Bool) : 0 ≤ pos v := by
  induction v with
  | nil => simp [pos]
  | cons b u ih => rw [pos_cons]; split_ifs <;> positivity

theorem pos_le_one (v : List Bool) : pos v ≤ 1 := by
  induction v with
  | nil => simp [pos]
  | cons b u ih => rw [pos_cons]; split_ifs <;> linarith

theorem val_nonneg (v : List Bool) : 0 ≤ val v := by
  induction v with
  | nil => simp [val]
  | cons b u ih => rw [val_cons]; split_ifs <;> positivity

theorem val_le_one (v : List Bool) : val v ≤ 1 := by
  induction v with
  | nil => simp [val]
  | cons b u ih => rw [val_cons]; split_ifs <;> linarith

theorem K_bdd (x : ℝ) : BddAbove (val '' {u | pos u ≤ x}) := by
  refine ⟨1, ?_⟩; rintro _ ⟨u, _, rfl⟩; exact val_le_one u

theorem le_K {u : List Bool} {x : ℝ} (h : pos u ≤ x) : val u ≤ K x :=
  le_csSup (K_bdd x) ⟨u, h, rfl⟩

theorem K_le {x c : ℝ} (hx : 0 ≤ x) (h : ∀ u, pos u ≤ x → val u ≤ c) : K x ≤ c :=
  csSup_le ⟨val [], [], by simpa [pos] using hx, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

theorem K_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ K x := by
  have := le_K (u := []) (x := x) (by simpa [pos] using hx); simpa [val] using this

theorem K_three {x : ℝ} (hx : 0 ≤ x) : K (3 * x) ≤ 2 * K x := by
  apply K_le (by linarith)
  intro u hu
  have := le_K (u := false :: u) (x := x) (by rw [pos_cons]; simp; linarith)
  rw [val_cons] at this; simp at this; linarith

theorem K_shift {t : ℝ} (ht : 0 ≤ t) : 1 + K (3 * t) ≤ 2 * K (2 / 3 + t) := by
  have h : K (3 * t) ≤ 2 * K (2 / 3 + t) - 1 := by
    apply K_le (by linarith)
    intro u hu
    have := le_K (u := true :: u) (x := 2 / 3 + t) (by rw [pos_cons]; simp; linarith)
    rw [val_cons] at this; simp at this; linarith
  linarith

theorem pos_rep (m : ℕ) : pos (List.replicate m true) = 1 - (1 / 3 : ℝ) ^ m := by
  induction m with
  | zero => simp [pos]
  | succ m ih => rw [List.replicate_succ, pos_cons, ih]; simp; ring

theorem val_rep (m : ℕ) : val (List.replicate m true) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp [val]
  | succ m ih => rw [List.replicate_succ, val_cons, ih]; simp; ring

theorem K_third {x : ℝ} (hx : 1 / 3 ≤ x) : 1 / 2 ≤ K x := by
  by_contra hc
  push Not at hc
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / 2 - K x by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have := le_K (u := false :: List.replicate m true) (x := x)
    (by rw [pos_cons, pos_rep]; simp only [Bool.false_eq_true, if_false, zero_add]
        have : (0:ℝ) ≤ (1/3)^m := by positivity
        linarith)
  rw [val_cons, val_rep] at this; simp only [Bool.false_eq_true, if_false, zero_add] at this
  have h2 : (0:ℝ) ≤ (1/2)^m := by positivity
  linarith

theorem K_sub (v : List Bool) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → pos v ≤ x + y →
    val v ≤ K x + K y := by
  induction v with
  | nil => intro x y hx hy _; simp [val]; linarith [K_nonneg hx, K_nonneg hy]
  | cons b u ih =>
    intro x y hx hy h
    rw [pos_cons] at h; rw [val_cons]
    cases b with
    | false =>
      simp at h ⊢
      have := ih (3 * x) (3 * y) (by linarith) (by linarith) (by linarith)
      linarith [K_three hx, K_three hy]
    | true =>
      simp at h ⊢
      have hu := pos_nonneg u
      by_cases hx2 : 2 / 3 ≤ x
      · have := ih (3 * (x - 2 / 3)) (3 * y) (by linarith) (by linarith) (by linarith)
        have h1 := K_shift (t := x - 2 / 3) (by linarith)
        rw [show 2 / 3 + (x - 2 / 3) = x by ring] at h1
        linarith [K_three hy]
      by_cases hy2 : 2 / 3 ≤ y
      · have := ih (3 * x) (3 * (y - 2 / 3)) (by linarith) (by linarith) (by linarith)
        have h1 := K_shift (t := y - 2 / 3) (by linarith)
        rw [show 2 / 3 + (y - 2 / 3) = y by ring] at h1
        linarith [K_three hx]
      push Not at hx2 hy2
      rcases le_total y x with hyx | hxy
      · have h1 := K_third (x := x) (by linarith)
        have h2 := le_K (u := u) (x := 3 * y) (by linarith)
        linarith [K_three hy]
      · have h1 := K_third (x := y) (by linarith)
        have h2 := le_K (u := u) (x := 3 * x) (by linarith)
        linarith [K_three hx]

theorem R_nonneg (t : ℝ) : 0 ≤ R t := by unfold R; positivity
theorem R_le_one (t : ℝ) : R t ≤ 1 := min_le_left _ _
theorem R_mono : Monotone R := fun s t h => by
  unfold R; exact min_le_min_left _ (by gcongr)
theorem R_of_nonpos {t : ℝ} (h : t ≤ 0) : R t = 0 := by
  unfold R; rw [Real.sqrt_eq_zero'.mpr h]; simp
theorem R_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : R t = 1 := by
  unfold R; apply min_eq_left
  have : (1 / 2 : ℝ) ≤ Real.sqrt t := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h
  linarith

theorem rho_nonneg (y : ℝ) : 0 ≤ rho y := by unfold rho; linarith [R_nonneg (9*y-2), R_nonneg (9*y-8)]
theorem rho_le (y : ℝ) : rho y ≤ 1 / 2 := by unfold rho; linarith [R_le_one (9*y-2), R_le_one (9*y-8)]
theorem rho_mono : Monotone rho := fun s t h => by
  unfold rho; linarith [R_mono (show 9*s-2 ≤ 9*t-2 by linarith), R_mono (show 9*s-8 ≤ 9*t-8 by linarith)]
theorem rho_of_nonpos {y : ℝ} (h : y ≤ 0) : rho y = 0 := by
  unfold rho; rw [R_of_nonpos (by linarith), R_of_nonpos (by linarith)]; norm_num
theorem rho_of_one_le {y : ℝ} (h : 1 ≤ y) : rho y = 1 / 2 := by
  unfold rho; rw [R_of_ge (by linarith), R_of_ge (by linarith)]; norm_num

theorem S_nonneg (k : ℕ) : ∀ x, 0 ≤ S k x := by
  induction k with
  | zero => exact rho_nonneg
  | succ k ih => intro x; simp only [S]; linarith [ih (9*x), ih (9*x-6)]
theorem S_le (k : ℕ) : ∀ x, S k x ≤ 2 ^ k / 2 := by
  induction k with
  | zero => intro x; simpa [S] using rho_le x
  | succ k ih => intro x; simp only [S]; rw [pow_succ]; linarith [ih (9*x), ih (9*x-6)]
theorem S_mono (k : ℕ) : Monotone (S k) := by
  induction k with
  | zero => exact rho_mono
  | succ k ih => intro s t h; simp only [S]
                 linarith [ih (show 9*s ≤ 9*t by linarith), ih (show 9*s-6 ≤ 9*t-6 by linarith)]
theorem S_of_nonpos (k : ℕ) : ∀ x, x ≤ 0 → S k x = 0 := by
  induction k with
  | zero => intro x h; exact rho_of_nonpos h
  | succ k ih => intro x h; simp only [S]; rw [ih _ (by linarith), ih _ (by linarith)]; simp
theorem S_of_one_le (k : ℕ) : ∀ x, 1 ≤ x → S k x = 2 ^ k / 2 := by
  induction k with
  | zero => intro x h; simpa [S] using rho_of_one_le h
  | succ k ih => intro x h; simp only [S]; rw [ih _ (by linarith), ih _ (by linarith)]; ring

theorem A_summable (x : ℝ) : Summable (fun k => (1 / 4 : ℝ) ^ k * S k x) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (S_nonneg k x))
    (f := fun k : ℕ => (1 / 2 : ℝ) ^ k / 2)
  · intro k
    calc (1 / 4 : ℝ) ^ k * S k x ≤ (1 / 4) ^ k * (2 ^ k / 2) :=
          mul_le_mul_of_nonneg_left (S_le k x) (by positivity)
      _ = (1 / 2) ^ k / 2 := by
          rw [show (1/4:ℝ)^k * (2^k/2) = ((1/4)*2)^k/2 by rw [mul_pow]; ring]; norm_num
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const 2

theorem A_nonneg (x : ℝ) : 0 ≤ A x :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (S_nonneg k x)

theorem A_of_nonpos {x : ℝ} (hx : x ≤ 0) : A x = 0 := by
  unfold A; simp [S_of_nonpos _ x hx]

theorem A_of_one_le {x : ℝ} (hx : 1 ≤ x) : A x = 1 := by
  unfold A
  have : ∀ k : ℕ, (1 / 4 : ℝ) ^ k * S k x = (1 / 2) ^ k / 2 := by
    intro k; rw [S_of_one_le k x hx]
    rw [show (1/4:ℝ)^k * (2^k/2) = ((1/4)*2)^k/2 by rw [mul_pow]; ring]; norm_num
  simp_rw [this]
  rw [tsum_div_const, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

theorem A_mono : Monotone A := fun s t h =>
  Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (S_mono k h) (by positivity))
    (A_summable s) (A_summable t)

theorem A_le_one (x : ℝ) : A x ≤ 1 := by
  rcases le_total x 1 with h | h
  · calc A x ≤ A 1 := A_mono h
      _ = 1 := A_of_one_le le_rfl
  · rw [A_of_one_le h]

theorem A_func (x : ℝ) : A x = rho x + A (9 * x) / 4 + A (9 * x - 6) / 4 := by
  unfold A
  rw [(A_summable x).tsum_eq_zero_add]
  have e : ∀ k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * S (k + 1) x =
      ((1 / 4) ^ k * S k (9 * x)) / 4 + ((1 / 4) ^ k * S k (9 * x - 6)) / 4 := by
    intro k; simp only [S]; ring
  simp_rw [e]
  rw [Summable.tsum_add ((A_summable _).div_const 4) ((A_summable _).div_const 4),
    tsum_div_const, tsum_div_const]
  simp [S]; ring

theorem val_le_R (v : List Bool) : val v ≤ R (pos v) := by
  unfold R
  refine le_min (val_le_one v) ?_
  induction v with
  | nil => simp [val, pos]
  | cons b u ih =>
    rw [val_cons, pos_cons]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false, zero_add]
      have h3 : Real.sqrt (pos u) ≤ 2 * Real.sqrt (pos u / 3) := by
        rw [Real.sqrt_div (pos_nonneg u)]
        have hs : 0 ≤ Real.sqrt (pos u) := Real.sqrt_nonneg _
        have h3 : Real.sqrt 3 ≤ 2 := by
          rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h3p : 0 < Real.sqrt 3 := by positivity
        rw [mul_div_assoc', le_div_iff₀ h3p]; nlinarith
      linarith
    | true =>
      simp
      have hu := val_le_one u
      have h1 : (1/2:ℝ) ≤ Real.sqrt (2 / 3 + pos u / 3) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [pos_nonneg u])
      linarith


theorem step (b c : Bool) (u : List Bool) (x : ℝ) (hih : ∀ y, pos u ≤ y → val u ≤ A y)
    (h : pos (b :: c :: u) ≤ x) : val (b :: c :: u) ≤ A x := by
  rw [A_func x]
  rw [pos_cons, pos_cons] at h
  rw [val_cons, val_cons]
  have hr := rho_nonneg x
  have h0 := A_nonneg (9 * x); have h1 := A_nonneg (9 * x - 6)
  have hp := pos_nonneg u
  have hRu := val_le_R u
  cases b <;> cases c <;> simp only [Bool.false_eq_true, if_false, if_true, zero_add] at h ⊢
  · have := hih (9 * x) (by linarith); linarith
  · have e1 : A (9 * x) = 1 := A_of_one_le (by linarith)
    have e2 : R (pos u) ≤ R (9 * x - 2) := R_mono (by linarith)
    have e3 := R_nonneg (9 * x - 8)
    unfold rho; linarith
  · have e1 : A (9 * x) = 1 := A_of_one_le (by linarith)
    have e2 : R (9 * x - 2) = 1 := R_of_ge (by linarith)
    have e3 := R_nonneg (9 * x - 8)
    have := hih (9 * x - 6) (by linarith)
    unfold rho; linarith
  · have e1 : A (9 * x) = 1 := A_of_one_le (by linarith)
    have e1' : A (9 * x - 6) = 1 := A_of_one_le (by linarith)
    have e2 : R (9 * x - 2) = 1 := R_of_ge (by linarith)
    have e3 : R (pos u) ≤ R (9 * x - 8) := R_mono (by linarith)
    unfold rho; linarith

theorem val_le_A_aux (n : ℕ) : ∀ v : List Bool, v.length ≤ n → ∀ x, pos v ≤ x → val v ≤ A x := by
  induction n with
  | zero =>
    intro v hv x _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hv)]; simp [val]; exact A_nonneg x
  | succ n ih =>
    intro v hv x h
    match v, hv with
    | [], _ => simp [val]; exact A_nonneg x
    | [b], _ =>
      have := step b false [] x (fun y hy => by simp [val]; exact A_nonneg y)
        (by simpa [pos] using h)
      simpa [val] using this
    | b :: c :: u, hv =>
      exact step b c u x (fun y hy => ih u (by simp at hv; omega) y hy) h

theorem val_le_A (v : List Bool) (x : ℝ) (h : pos v ≤ x) : val v ≤ A x :=
  val_le_A_aux v.length v le_rfl x h

theorem val_le_B (v : List Bool) (y : ℝ) (h : pos v ≤ y) (hy : y ≤ 1 / 3) : val v ≤ B y := by
  unfold B
  match v with
  | [] => simp [val]; exact div_nonneg (A_nonneg _) (by norm_num)
  | false :: w =>
    rw [pos_cons] at h; rw [val_cons]; simp only [Bool.false_eq_true, if_false, zero_add] at h ⊢
    have := val_le_A w (3 * y) (by linarith); linarith
  | true :: w =>
    rw [pos_cons] at h; simp at h; linarith [pos_nonneg w]

theorem A_bf (b : Bool) (w : List Bool) :
    A (pos (b :: false :: w)) = (if b then 1 / 2 else 0) + A (pos w) / 4 := by
  have hp := pos_nonneg w; have hp1 := pos_le_one w
  rw [pos_cons, pos_cons, A_func]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, zero_add]
  · have e1 : 9 * (pos w / 3 / 3) = pos w := by ring
    rw [e1, A_of_nonpos (x := pos w - 6) (by linarith)]
    unfold rho; rw [R_of_nonpos (by linarith), R_of_nonpos (by linarith)]; ring
  · have e1 : 9 * (2 / 3 + pos w / 3 / 3) - 6 = pos w := by ring
    rw [e1, A_of_one_le (x := 9 * (2 / 3 + pos w / 3 / 3)) (by linarith)]
    unfold rho; rw [R_of_ge (by linarith), R_of_nonpos (by linarith)]; ring

theorem pos_ev_od : ∀ v : List Bool, pos v = pos (ev v) + pos (od v)
  | [] => by simp [ev, od, pos]
  | [b] => by simp [ev, od, pos]
  | b :: c :: u => by
    have := pos_ev_od u
    simp only [ev, od, pos_cons, Bool.false_eq_true, if_false, zero_add]; rw [this]; ring

theorem val_ev_od : ∀ v : List Bool, val v = val (ev v) + val (od v)
  | [] => by simp [ev, od, val]
  | [b] => by simp [ev, od, val]
  | b :: c :: u => by
    have := val_ev_od u
    simp only [ev, od, val_cons, Bool.false_eq_true, if_false, zero_add]; rw [this]; ring

theorem A_single (b : Bool) : A (pos [b]) = val [b] := by
  have := A_bf b []
  have e : pos (b :: false :: []) = pos [b] := by simp [pos]
  rw [e] at this; rw [this]; simp [pos, val, A_of_nonpos]

theorem A_ev : ∀ v : List Bool, A (pos (ev v)) = val (ev v)
  | [] => by simp [ev, pos, val, A_of_nonpos]
  | [b] => by simp only [ev]; exact A_single b
  | b :: c :: u => by
    have := A_ev u
    simp only [ev]; rw [A_bf, this, val_cons, val_cons]; simp; ring

theorem A_cod (c : Bool) : ∀ u : List Bool, A (pos (c :: od u)) = val (c :: od u)
  | [] => by simp only [od]; exact A_single c
  | [d] => by
    simp only [od]; rw [A_bf]; simp [pos, val, A_of_nonpos]
  | d :: e :: u => by
    have := A_cod e u
    simp only [od]; rw [A_bf, this, val_cons c, val_cons false]; simp; ring

theorem B_od : ∀ v : List Bool, B (pos (od v)) = val (od v)
  | [] => by simp [od, pos, val, B, A_of_nonpos]
  | [b] => by simp [od, pos, val, B, A_of_nonpos]
  | b :: c :: u => by
    simp only [od]; unfold B
    rw [pos_cons, val_cons]; simp only [Bool.false_eq_true, if_false, zero_add]
    rw [show 3 * (pos (c :: od u) / 3) = pos (c :: od u) by ring, A_cod]

theorem subadd (v : List Bool) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : pos v ≤ x + y)
    (hxy : x + y ≤ 1 / 3) : val v ≤ A x + B y := by
  have h1 := K_sub v x y hx hy h
  have h2 : K x ≤ A x := K_le hx (fun u hu => val_le_A u x hu)
  have h3 : K y ≤ B y := K_le hy (fun u hu => val_le_B u y hu (by linarith))
  linarith

def wd : ℕ → ℕ → List Bool
  | 0, _ => []
  | N + 1, j => decide (j % 2 = 1) :: wd N (j / 2)

theorem wd_length (N j : ℕ) : (wd N j).length = N := by
  induction N generalizing j with
  | zero => rfl
  | succ N ih => simp [wd, ih]

theorem wd_inj (N : ℕ) : ∀ j k : ℕ, j < 2 ^ N → k < 2 ^ N → wd N j = wd N k → j = k := by
  induction N with
  | zero => intro j k hj hk _; simp at hj hk; omega
  | succ N ih =>
    intro j k hj hk h
    simp only [wd, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := ih (j / 2) (k / 2) (by rw [pow_succ] at hj; omega) (by rw [pow_succ] at hk; omega) h2
    have h4 : j % 2 = k % 2 := by
      by_cases hj1 : j % 2 = 1 <;> by_cases hk1 : k % 2 = 1 <;> simp_all
    omega

theorem pos_add_le (v : List Bool) : pos v + (1/3 : ℝ) ^ v.length ≤ 1 := by
  induction v with
  | nil => simp [pos]
  | cons b u ih =>
    simp only [pos, List.length_cons, pow_succ]
    split_ifs <;> nlinarith [pos_nonneg u]

theorem pos_append_true (u : List Bool) :
    pos (u ++ [true]) = pos u + 2 * (1/3 : ℝ) ^ (u.length + 1) := by
  induction u with
  | nil => simp [pos]; norm_num
  | cons b u ih =>
    simp only [List.cons_append, pos, ih, List.length_cons, pow_succ]
    ring

theorem val_append_true (u : List Bool) :
    val (u ++ [true]) = val u + (1/2 : ℝ) ^ (u.length + 1) := by
  induction u with
  | nil => simp [val]
  | cons b u ih =>
    simp only [List.cons_append, val, ih, List.length_cons, pow_succ]
    ring

theorem sep (v : List Bool) : ∀ w : List Bool, w.length = v.length → v ≠ w →
    pos v + (1/3 : ℝ) ^ v.length ≤ pos w ∨ pos w + (1/3 : ℝ) ^ v.length ≤ pos v := by
  induction v with
  | nil => intro w hw hne; simp at hw; exact absurd hw.symm hne
  | cons b u ih =>
    intro w hw hne
    cases w with
    | nil => simp at hw
    | cons c u' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
      have hu := pos_add_le u
      have hu' := pos_add_le u'
      rw [hw] at hu'
      simp only [pos, List.length_cons, pow_succ]
      by_cases hbc : b = c
      · subst hbc
        have hne' : u ≠ u' := fun h => hne (by rw [h])
        rcases ih u' hw hne' with h | h
        · left; split_ifs <;> linarith
        · right; split_ifs <;> linarith
      · have hp1 := pos_nonneg u
        have hp2 := pos_nonneg u'
        have ht : (0 : ℝ) < (1/3) ^ u.length := by positivity
        cases b <;> cases c <;> simp at hbc
        · left; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · right; simp only [Bool.false_eq_true, ↓reduceIte]; linarith

theorem notAC_of_words (f : ℝ → ℝ)
    (h : ∀ u : List Bool, val (false :: u ++ [true]) - val (false :: u) ≤
      f (1 - pos (false :: u) / 2) - f (1 - pos (false :: u ++ [true]) / 2)) :
    ¬ AbsolutelyContinuousOnInterval f 0 1 := by
  intro hAC
  rw [absolutelyContinuousOnInterval_iff] at hAC
  obtain ⟨δ, hδ, H⟩ := hAC (1/8) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2/3 : ℝ) < 1)
  set lo : ℕ → ℝ := fun j => 1 - pos (false :: wd N j ++ [true]) / 2 with hlo
  set hi : ℕ → ℝ := fun j => 1 - pos (false :: wd N j) / 2 with hhi
  have hlo' : ∀ j, lo j = 1 - pos (wd N j) / 6 - (1/3 : ℝ) ^ (N + 2) := by
    intro j
    simp only [hlo, List.cons_append, pos, pos_append_true, wd_length]
    simp; ring
  have hhi' : ∀ j, hi j = 1 - pos (wd N j) / 6 := by
    intro j; simp only [hhi, pos]; simp; ring
  have hpow : (0 : ℝ) < (1/3) ^ (N + 2) := by positivity
  have hle : ∀ j, lo j ≤ hi j := fun j => by rw [hlo', hhi']; linarith
  have hmem : ∀ j, lo j ∈ Set.uIcc (0:ℝ) 1 ∧ hi j ∈ Set.uIcc (0:ℝ) 1 := by
    intro j
    have h1 := pos_add_le (wd N j)
    have h2 := pos_nonneg (wd N j)
    rw [wd_length] at h1
    have h3 : (0:ℝ) ≤ (1/3) ^ N := by positivity
    have h4 : (1/3 : ℝ) ^ (N + 2) ≤ (1/3) ^ N / 6 := by
      rw [pow_add]; nlinarith
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc, Set.mem_Icc, hlo', hhi']
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set E : ℕ × (ℕ → ℝ × ℝ) := (2 ^ N, fun j => (lo j, hi j)) with hE
  have hdisj : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
    refine ⟨fun i _ => hmem i, ?_⟩
    intro i hi' j hj' hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi' hj'
    show Disjoint (Set.uIoc (lo i) (hi i)) (Set.uIoc (lo j) (hi j))
    rw [Set.uIoc_of_le (hle i), Set.uIoc_of_le (hle j)]
    have hw : wd N i ≠ wd N j := fun h => hij (wd_inj N i j hi' hj' h)
    have hs := sep (wd N i) (wd N j) (by rw [wd_length, wd_length]) hw
    rw [wd_length] at hs
    have h4 : (1/3 : ℝ) ^ (N + 2) ≤ (1/3) ^ N / 6 := by
      have h3 : (0:ℝ) ≤ (1/3) ^ N := by positivity
      rw [pow_add]; nlinarith
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Ioc] at hx hx'
    rw [hlo', hhi'] at hx hx'
    rcases hs with hs | hs <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have hlen : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ := by
    simp only [hE]
    have : ∀ i ∈ Finset.range (2 ^ N), dist (lo i) (hi i) = (1/3 : ℝ) ^ (N + 2) := by
      intro i _
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hle i]), hlo', hhi']; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (((2 ^ N : ℕ)) : ℝ) * (1/3 : ℝ) ^ (N + 2) = (2/3 : ℝ) ^ N / 9 := by
      push_cast
      have e : (2/3 : ℝ) ^ N = 2 ^ N * (1/3) ^ N := by rw [← mul_pow]; norm_num
      rw [e, pow_add]; ring
    rw [this]
    have : (0:ℝ) ≤ (2/3) ^ N := by positivity
    linarith
  have hsum := H E hdisj hlen
  have hge : ∀ i ∈ Finset.range E.1, (1/2 : ℝ) ^ (N + 2) ≤ dist (f (E.2 i).1) (f (E.2 i).2) := by
    intro i _
    simp only [hE]
    have hv := h (wd N i)
    have hval : val (false :: wd N i ++ [true]) - val (false :: wd N i) = (1/2 : ℝ) ^ (N + 2) := by
      simp only [List.cons_append, val, val_append_true, wd_length]; simp; ring
    rw [hval] at hv
    rw [Real.dist_eq]
    have : f (hi i) - f (lo i) ≤ |f (lo i) - f (hi i)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    simp only [hlo, hhi] at this ⊢
    linarith
  have hlow := Finset.sum_le_sum hge
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hE] at hlow
  have : (((2 ^ N : ℕ)) : ℝ) * (1/2 : ℝ) ^ (N + 2) = 1/4 := by
    push_cast
    have e : (2:ℝ) ^ N * (1/2) ^ N = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add, ← mul_assoc, e]; norm_num
  simp only [hE] at hsum
  push_cast at hlow this
  linarith


theorem r_nonneg (t : ℝ) : 0 ≤ r t := by
  unfold r; split_ifs with h
  · exact Real.rpow_nonneg h.1.le _
  · exact le_refl _

theorem r_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : r t = 0 := by
  unfold r; rw [if_neg]; intro h; linarith [h.1]

theorem r_eq : r = Set.indicator (Set.Ioc 0 (1 / 4)) (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) := by
  funext t; simp only [r, Set.indicator, Set.mem_Ioc]

theorem r_integrable : Integrable r := by
  rw [r_eq]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
  have := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
    (a := 0) (b := 1 / 4)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 this

theorem F1_R_of_nonpos {z : ℝ} (hz : z ≤ 0) : R z = 0 := by
  unfold R; rw [Real.sqrt_eq_zero'.2 hz]; simp

theorem F1_R_of_ge {z : ℝ} (hz : 1 / 4 ≤ z) : R z = 1 := by
  unfold R
  apply min_eq_left
  have : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := Real.sqrt_le_sqrt hz
  linarith

theorem int_r_small {z : ℝ} (hz : 0 ≤ z) (hz4 : z ≤ 1 / 4) :
    ∫ t in (0 : ℝ)..z, r t = R z := by
  have : ∫ t in (0 : ℝ)..z, r t = ∫ t in (0 : ℝ)..z, t ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hz] at ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; simp [r]
    · simp only [r]; rw [if_pos ⟨h0, ht.2.trans hz4⟩]
  rw [this, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
  unfold R
  have hs : Real.sqrt z = z ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow z
  have h2 : 2 * Real.sqrt z ≤ 1 := by
    have : Real.sqrt z ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hz4
    have e : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  rw [min_eq_right h2, hs]
  norm_num
  ring

theorem int_r (z : ℝ) : ∫ t in (0 : ℝ)..z, r t = R z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [F1_R_of_nonpos hz, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro t ht; rw [Set.uIcc_of_ge hz] at ht; exact r_zero_of_nonpos ht.2
  rcases le_or_gt z (1 / 4) with hz4 | hz4
  · exact int_r_small hz.le hz4
  have hi : ∀ p q : ℝ, IntervalIntegrable r volume p q := fun p q => r_integrable.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) z),
    int_r_small (by norm_num) le_rfl, F1_R_of_ge le_rfl, F1_R_of_ge hz4.le]
  have : ∫ t in (1 / 4 : ℝ)..z, r t = ∫ t in (1 / 4 : ℝ)..z, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hz4.le] at ht
    unfold r; rw [if_neg]; intro h; linarith [h.2, ht.1]
  rw [this]; simp

theorem int_r_sub (p q : ℝ) : ∫ t in p..q, r t = R q - R p := by
  rw [← intervalIntegral.integral_interval_sub_left (r_integrable.intervalIntegrable)
    (r_integrable.intervalIntegrable), int_r, int_r]

theorem F1_R_nonneg (z : ℝ) : 0 ≤ R z := by
  unfold R; exact le_min (by norm_num) (by positivity)

theorem F1_R_le_one (z : ℝ) : R z ≤ 1 := min_le_left _ _

theorem F1_rho_nonneg (y : ℝ) : 0 ≤ rho y := by
  unfold rho; have := F1_R_nonneg (9 * y - 2); have := F1_R_nonneg (9 * y - 8); positivity

theorem F1_rho_le (y : ℝ) : rho y ≤ 1 / 2 := by
  unfold rho; have := F1_R_le_one (9 * y - 2); have := F1_R_le_one (9 * y - 8); linarith

theorem F1_rho_of_nonpos {y : ℝ} (hy : y ≤ 0) : rho y = 0 := by
  unfold rho; rw [F1_R_of_nonpos (by linarith), F1_R_of_nonpos (by linarith)]; norm_num

theorem rho_of_ge {y : ℝ} (hy : 1 ≤ y) : rho y = 1 / 2 := by
  unfold rho; rw [F1_R_of_ge (by linarith), F1_R_of_ge (by linarith)]; norm_num

theorem F1_S_of_nonpos (k : ℕ) : ∀ {y : ℝ}, y ≤ 0 → S k y = 0 := by
  induction k with
  | zero => intro y hy; exact F1_rho_of_nonpos hy
  | succ k ih => intro y hy; simp only [S]; rw [ih (by linarith), ih (by linarith)]; norm_num

theorem S_of_ge (k : ℕ) : ∀ {y : ℝ}, 1 ≤ y → S k y = 2 ^ k / 2 := by
  induction k with
  | zero => intro y hy; simp only [S]; rw [rho_of_ge hy]; norm_num
  | succ k ih => intro y hy; simp only [S]; rw [ih (by linarith), ih (by linarith)]; ring

theorem F1_S_nonneg (k : ℕ) : ∀ y : ℝ, 0 ≤ S k y := by
  induction k with
  | zero => intro y; exact F1_rho_nonneg y
  | succ k ih => intro y; simp only [S]; have := ih (9 * y); have := ih (9 * y - 6); linarith

theorem F1_S_le (k : ℕ) : ∀ y : ℝ, S k y ≤ 2 ^ k / 2 := by
  induction k with
  | zero => intro y; simpa [S] using F1_rho_le y
  | succ k ih =>
    intro y; simp only [S]; have := ih (9 * y); have := ih (9 * y - 6); rw [pow_succ]; linarith

theorem r_measurable : Measurable r := by
  rw [r_eq]; exact (measurable_id.pow_const _).indicator measurableSet_Ioc

theorem dS_measurable (k : ℕ) : Measurable (dS k) := by
  induction k with
  | zero =>
    simp only [dS]
    exact ((r_measurable.comp ((measurable_id.const_mul 9).sub_const 2)).const_mul _).add
      ((r_measurable.comp ((measurable_id.const_mul 9).sub_const 8)).const_mul _)
  | succ k ih =>
    simp only [dS]
    exact ((ih.comp (measurable_id.const_mul 9)).const_mul _).add
      ((ih.comp ((measurable_id.const_mul 9).sub_const 6)).const_mul _)

theorem dS_nonneg (k : ℕ) : ∀ y : ℝ, 0 ≤ dS k y := by
  induction k with
  | zero =>
    intro y; simp only [dS, drho]
    have := r_nonneg (9 * y - 2); have := r_nonneg (9 * y - 8); positivity
  | succ k ih =>
    intro y; simp only [dS]; have := ih (9 * y); have := ih (9 * y - 6); positivity

theorem dS_of_nonpos (k : ℕ) : ∀ {y : ℝ}, y ≤ 0 → dS k y = 0 := by
  induction k with
  | zero =>
    intro y hy; simp only [dS, drho]
    rw [r_zero_of_nonpos (by linarith), r_zero_of_nonpos (by linarith)]; norm_num
  | succ k ih => intro y hy; simp only [dS]; rw [ih (by linarith), ih (by linarith)]; norm_num

theorem r_zero_of_gt {t : ℝ} (ht : 1 / 4 < t) : r t = 0 := by
  unfold r; rw [if_neg]; intro h; linarith [h.2]

theorem dS_of_ge (k : ℕ) : ∀ {y : ℝ}, 1 ≤ y → dS k y = 0 := by
  induction k with
  | zero =>
    intro y hy; simp only [dS, drho]
    rw [r_zero_of_gt (by linarith), r_zero_of_gt (by linarith)]; norm_num
  | succ k ih => intro y hy; simp only [dS]; rw [ih (by linarith), ih (by linarith)]; norm_num

theorem comp9 {f : ℝ → ℝ} (hf : Integrable f) (c : ℝ) :
    Integrable (fun x => f (9 * x - c)) := by
  have h := (hf.comp_mul_left' (show (9 : ℝ) ≠ 0 by norm_num)).comp_sub_right (c / 9)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only; congr 1; field_simp

theorem dS_integrable (k : ℕ) : Integrable (dS k) := by
  induction k with
  | zero =>
    simp only [dS]
    exact ((comp9 r_integrable 2).const_mul _).add ((comp9 r_integrable 8).const_mul _)
  | succ k ih =>
    simp only [dS]
    have h0 : Integrable (fun x => dS k (9 * x)) := by
      refine (comp9 ih 0).congr (Filter.Eventually.of_forall fun x => ?_); simp
    exact (h0.const_mul _).add ((comp9 ih 6).const_mul _)

theorem int_comp9 {f : ℝ → ℝ} (F : ℝ → ℝ) (hf : Integrable f)
    (hF : ∀ z, ∫ t in (0 : ℝ)..z, f t = F z) (c x : ℝ) :
    ∫ t in (0 : ℝ)..x, f (9 * t - c) = (F (9 * x - c) - F (-c)) / 9 := by
  rw [intervalIntegral.integral_comp_mul_sub (fun t => f t) (by norm_num : (9 : ℝ) ≠ 0),
    ← intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable,
    hF, hF]
  simp only [mul_zero, zero_sub, smul_eq_mul]; ring

theorem int_dS (k : ℕ) : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, dS k t = S k x := by
  induction k with
  | zero =>
    intro x
    simp only [dS, drho, S, rho]
    have i1 := ((comp9 r_integrable 2).const_mul (9 / 4 : ℝ)).intervalIntegrable (a := 0) (b := x)
    have i2 := ((comp9 r_integrable 8).const_mul (9 / 4 : ℝ)).intervalIntegrable (a := 0) (b := x)
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_comp9 R r_integrable int_r,
      int_comp9 R r_integrable int_r, F1_R_of_nonpos (show (-2:ℝ) ≤ 0 by norm_num),
      F1_R_of_nonpos (show (-8:ℝ) ≤ 0 by norm_num)]
    ring
  | succ k ih =>
    intro x
    simp only [dS, S]
    have h0 : Integrable (fun x => dS k (9 * x)) := by
      refine (comp9 (dS_integrable k) 0).congr (Filter.Eventually.of_forall fun x => ?_); simp
    have i1 := (h0.const_mul (9 : ℝ)).intervalIntegrable (a := 0) (b := x)
    have i2 := ((comp9 (dS_integrable k) 6).const_mul (9 : ℝ)).intervalIntegrable (a := 0) (b := x)
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_comp9 (S k) (dS_integrable k) ih]
    have e : ∫ t in (0 : ℝ)..x, dS k (9 * t) = ∫ t in (0 : ℝ)..x, dS k (9 * t - 0) := by simp
    rw [e, int_comp9 (S k) (dS_integrable k) ih, F1_S_of_nonpos k (show (-0:ℝ) ≤ 0 by norm_num),
      F1_S_of_nonpos k (show (-6:ℝ) ≤ 0 by norm_num)]
    simp only [sub_zero]; ring

theorem dS_supp (k : ℕ) {y : ℝ} (h : dS k y ≠ 0) : 0 < y ∧ y < 1 := by
  by_contra hc
  rcases not_and_or.1 hc with h1 | h1
  · exact h (dS_of_nonpos k (not_lt.1 h1))
  · exact h (dS_of_ge k (not_lt.1 h1))

theorem dS0_supp {y : ℝ} (h : dS 0 y ≠ 0) : (2 / 9 < y ∧ y ≤ 1 / 3) ∨ (8 / 9 < y ∧ y ≤ 1) := by
  simp only [dS, drho] at h
  by_cases h1 : r (9 * y - 2) = 0
  · have h2 : r (9 * y - 8) ≠ 0 := by intro h2; rw [h1, h2] at h; simp at h
    unfold r at h2; split_ifs at h2 with hc
    · right; constructor <;> linarith [hc.1, hc.2]
    · exact absurd rfl h2
  · unfold r at h1; split_ifs at h1 with hc
    · left; constructor <;> linarith [hc.1, hc.2]
    · exact absurd rfl h1

theorem dSs_supp (k : ℕ) {y : ℝ} (h : dS (k + 1) y ≠ 0) :
    (0 < y ∧ y < 1 / 9) ∨ (2 / 3 < y ∧ y < 7 / 9) := by
  simp only [dS] at h
  by_cases h1 : dS k (9 * y) = 0
  · have h2 : dS k (9 * y - 6) ≠ 0 := by intro h2; rw [h1, h2] at h; simp at h
    have := dS_supp k h2; right; constructor <;> linarith [this.1, this.2]
  · have := dS_supp k h1; left; constructor <;> linarith [this.1, this.2]

theorem dS_succ_left (k : ℕ) {y : ℝ} (hy : y < 1 / 9) : dS (k + 1) y = 9 * dS k (9 * y) := by
  simp only [dS]; rw [dS_of_nonpos k (show 9 * y - 6 ≤ 0 by linarith)]; ring

theorem dS_succ_right (k : ℕ) {y : ℝ} (hy : 2 / 3 < y) : dS (k + 1) y = 9 * dS k (9 * y - 6) := by
  simp only [dS]; rw [dS_of_ge k (show 1 ≤ 9 * y by linarith)]; ring

theorem dS_unique (j : ℕ) : ∀ (k : ℕ) (y : ℝ), dS j y ≠ 0 → dS k y ≠ 0 → j = k := by
  induction j with
  | zero =>
    intro k y hj hk
    cases k with
    | zero => rfl
    | succ k =>
      exfalso
      rcases dS0_supp hj with h | h <;> rcases dSs_supp k hk with h' | h' <;>
        linarith [h.1, h.2, h'.1, h'.2]
  | succ j ih =>
    intro k y hj hk
    cases k with
    | zero =>
      exfalso
      rcases dS0_supp hk with h | h <;> rcases dSs_supp j hj with h' | h' <;>
        linarith [h.1, h.2, h'.1, h'.2]
    | succ k =>
      congr 1
      rcases dSs_supp j hj with h | h
      · rw [dS_succ_left j h.2] at hj; rw [dS_succ_left k h.2] at hk
        exact ih k (9 * y) (fun e => hj (by rw [e]; ring)) (fun e => hk (by rw [e]; ring))
      · rw [dS_succ_right j h.1] at hj; rw [dS_succ_right k h.1] at hk
        exact ih k (9 * y - 6) (fun e => hj (by rw [e]; ring)) (fun e => hk (by rw [e]; ring))

theorem term_summable (y : ℝ) : Summable (fun k => (1 / 4 : ℝ) ^ k * dS k y) := by
  by_cases hex : ∃ k0, dS k0 y ≠ 0
  · obtain ⟨k0, hk0⟩ := hex
    apply summable_of_ne_finset_zero (s := {k0})
    intro k hk
    have : dS k y = 0 := by
      by_contra hne
      exact hk (Finset.mem_singleton.2 (dS_unique k k0 y hne hk0))
    rw [this, mul_zero]
  · simp only [not_exists, not_not] at hex
    simp [hex]

theorem a_nonneg (x : ℝ) : 0 ≤ a x :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (dS_nonneg k x)

theorem a_measurable : Measurable a := by
  apply measurable_of_tendsto_metrizable (f := fun n x => ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k * dS k x)
  · intro n
    exact Finset.measurable_sum _ fun k _ => (dS_measurable k).const_mul _
  · exact tendsto_pi_nhds.2 fun y => (term_summable y).hasSum.tendsto_sum_nat

theorem int_dS_total (k : ℕ) : ∫ t, dS k t = 2 ^ k / 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 1)]
  · rw [← intervalIntegral.integral_of_le zero_le_one, int_dS, S_of_ge k le_rfl]
  · intro t ht
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h
    · exact dS_of_nonpos k h
    · exact dS_of_ge k h.le

theorem geo_summable : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k * (2 ^ k / 2)) := by
  have : (fun k : ℕ => (1 / 4 : ℝ) ^ k * (2 ^ k / 2)) = fun k => (1 / 2) * (1 / 2 : ℝ) ^ k := by
    funext k; rw [show (1 / 2 : ℝ) ^ k = (1 / 4) ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem a_integrable : Integrable a := by
  refine ⟨a_measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have e1 : ∀ y, ‖a y‖ₑ = ∑' k, ENNReal.ofReal ((1 / 4 : ℝ) ^ k * dS k y) := by
    intro y
    rw [Real.enorm_of_nonneg (a_nonneg y), a, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (by positivity) (dS_nonneg k y)) (term_summable y)]
  simp_rw [e1]
  rw [lintegral_tsum (fun k => (((dS_measurable k).const_mul _).ennreal_ofReal).aemeasurable)]
  have e2 : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal ((1 / 4 : ℝ) ^ k * dS k y) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ k * (2 ^ k / 2)) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal ((dS_integrable k).const_mul _)
      (Filter.Eventually.of_forall fun y => mul_nonneg (by positivity) (dS_nonneg k y)),
      integral_const_mul, int_dS_total]
  simp_rw [e2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) geo_summable]
  exact ENNReal.ofReal_lt_top

theorem integral_a (x : ℝ) : ∫ t in (0 : ℝ)..x, a t = A x := by
  rcases le_or_gt x 0 with hx | hx
  · have hA : A x = 0 := by
      unfold A; simp [F1_S_of_nonpos _ hx]
    rw [hA, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro t ht
    rw [Set.uIcc_of_ge hx] at ht
    simp only [a]; simp [dS_of_nonpos _ ht.2]
  rw [intervalIntegral.integral_of_le hx.le]
  unfold a A
  rw [← integral_tsum_of_summable_integral_norm]
  · congr 1; funext k
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le, int_dS]
  · intro k; exact ((dS_integrable k).const_mul _).integrableOn
  · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun y => norm_nonneg _) (fun k => ?_)
      geo_summable
    have : ∫ y in Set.Ioc 0 x, ‖(1 / 4 : ℝ) ^ k * dS k y‖ =
        ∫ y in Set.Ioc 0 x, (1 / 4 : ℝ) ^ k * dS k y := by
      congr 1; funext y; rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (dS_nonneg k y))]
    rw [this, integral_const_mul, ← intervalIntegral.integral_of_le hx.le, int_dS]
    exact mul_le_mul_of_nonneg_left (F1_S_le k x) (by positivity)



theorem pos_false (u : List Bool) : pos (false :: u) = pos u / 3 := by simp [pos]

def g (x : ℝ) : ℝ := 2 * a (2 * x) + 3 * a (6 - 6 * x)

def G (x : ℝ) : ℝ := A (2 * x) + (1 - A (6 - 6 * x)) / 2

theorem g_integrable : Integrable g := by
  have h1 : Integrable (fun x => a (2 * x)) := a_integrable.comp_mul_left' (by norm_num)
  have h2 : Integrable (fun x => a (6 - 6 * x)) := by
    have := (a_integrable.comp_mul_left' (show (-6:ℝ) ≠ 0 by norm_num))
    have h3 := this.comp_sub_right 1
    refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring_nf
  exact (h1.const_mul 2).add (h2.const_mul 3)

theorem g_nonneg (x : ℝ) : 0 ≤ g x := by
  unfold g; have := a_nonneg (2 * x); have := a_nonneg (6 - 6 * x); positivity

theorem integral_g (x y : ℝ) : ∫ t in x..y, g t = G y - G x := by
  have hI : ∀ z : ℝ, ∫ t in (0:ℝ)..z, g t = G z := by
    intro z
    have i1 : IntervalIntegrable (fun t => 2 * a (2 * t)) volume 0 z :=
      ((a_integrable.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)).const_mul 2).intervalIntegrable
    have i2 : IntervalIntegrable (fun t => 3 * a (6 - 6 * t)) volume 0 z := by
      have := g_integrable.intervalIntegrable (a := 0) (b := z)
      have h1 := i1
      have : IntervalIntegrable (fun t => g t - 2 * a (2 * t)) volume 0 z := this.sub h1
      refine this.congr ?_
      intro t _; simp [g]
    have ai : ∀ p q : ℝ, IntervalIntegrable a volume p q :=
      fun p q => a_integrable.intervalIntegrable
    have e2 : ∫ t in (6 - 6 * z)..6, a t = A 6 - A (6 - 6 * z) := by
      rw [← intervalIntegral.integral_interval_sub_left (ai 0 6) (ai 0 (6 - 6 * z)), integral_a,
        integral_a]
    unfold g
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun t => a t)
        (by norm_num : (2:ℝ) ≠ 0), intervalIntegral.integral_comp_sub_mul (fun t => a t)
        (by norm_num : (6:ℝ) ≠ 0)]
    simp only [mul_zero, sub_zero, smul_eq_mul]
    rw [integral_a, e2, A_of_one_le (x := 6) (by norm_num)]
    unfold G; ring
  have hgi : ∀ p q : ℝ, IntervalIntegrable g volume p q := fun p q => g_integrable.intervalIntegrable
  rw [← intervalIntegral.integral_interval_sub_left (hgi 0 y) (hgi 0 x), hI, hI]

theorem window (s x : ℝ) (hs : s ≤ 1 / 6) (hx0 : 0 ≤ x) (hxs : x ≤ s) :
    ∫ t in x..(x + (1 - s)), g t = 3 / 2 - A (2 * x) - B (2 * (s - x)) := by
  rw [integral_g]
  unfold G B
  rw [A_of_one_le (x := 2 * (x + (1 - s))) (by linarith), A_of_one_le (x := 6 - 6 * x) (by linarith)]
  have : 6 - 6 * (x + (1 - s)) = 3 * (2 * (s - x)) := by ring
  rw [this]; ring

theorem conc_lo (u : List Bool) :
    3 / 2 - val (false :: u) ≤ OMA.S_mo_509359.concentration g (1 - pos (false :: u) / 2) := by
  set v := false :: u with hv
  have hp : pos v ≤ 1 / 3 := by rw [hv, pos_false]; linarith [pos_le_one u]
  set s := pos v / 2 with hs
  have hev := pos_nonneg (ev v); have hod := pos_nonneg (od v)
  have hsplit := pos_ev_od v
  have hw := window s (pos (ev v) / 2) (by linarith) (by linarith) (by linarith)
  unfold OMA.S_mo_509359.concentration
  apply le_csSup
  · refine ⟨3 / 2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ≤ s := by have := hx.2; linarith
    rw [show x + (1 - pos v / 2) = x + (1 - s) from rfl, window s x (by linarith) hx.1 hx']
    have := A_nonneg (2 * x); have := A_nonneg (3 * (2 * (s - x))); unfold B; linarith
  · refine ⟨pos (ev v) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [show pos (ev v) / 2 + (1 - pos v / 2) = pos (ev v) / 2 + (1 - s) from rfl, hw]
    have e1 : 2 * (pos (ev v) / 2) = pos (ev v) := by ring
    have e2 : 2 * (s - pos (ev v) / 2) = pos (od v) := by rw [hs]; linarith
    rw [e1, e2, A_ev, B_od, val_ev_od v]; ring

theorem conc_hi (w : List Bool) (hw : pos w ≤ 1 / 3) :
    OMA.S_mo_509359.concentration g (1 - pos w / 2) ≤ 3 / 2 - val w := by
  unfold OMA.S_mo_509359.concentration
  apply csSup_le
  · exact ⟨_, 0, ⟨le_refl _, by linarith [pos_nonneg w]⟩, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    set s := pos w / 2 with hs
    have hx' : x ≤ s := by have := hx.2; linarith
    rw [show x + (1 - pos w / 2) = x + (1 - s) from rfl, window s x (by linarith) hx.1 hx']
    have := subadd w (2 * x) (2 * (s - x)) (by linarith [hx.1]) (by linarith) (by linarith)
      (by linarith)
    linarith

theorem disproof : ¬ (∀ g : ℝ → ℝ, IntegrableOn g (Set.Icc 0 1) volume →
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 1), 0 ≤ g t) →
      AbsolutelyContinuousOnInterval (OMA.S_mo_509359.concentration g) 0 1) := by
  intro H
  apply notAC_of_words (OMA.S_mo_509359.concentration g) _
    (H g g_integrable.integrableOn (Filter.Eventually.of_forall g_nonneg))
  intro u
  have h1 := conc_lo u
  have hw : pos (false :: u ++ [true]) ≤ 1 / 3 := by
    rw [List.cons_append, pos_false]; linarith [pos_le_one (u ++ [true])]
  have h2 := conc_hi _ hw
  linarith

end

end OMA.Aux509359

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509359.main) := OMA.Aux509359.disproof
