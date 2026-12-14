import OMAStatements.S_mo_121355
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Range

open Filter OMA.S_mo_121355
open scoped Topology
noncomputable section
namespace Hurwitz121355

/- Positive series for the successive tails of Lambert's fraction. -/

def term (x : ℝ) : ℕ → ℕ → ℝ
  | 0, k => x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
  | n+1, k => x * term x n k / (2 * ((k : ℝ) + n) + 1)

def row (x : ℝ) (n : ℕ) : ℝ := ∑' k, term x n k

lemma term_pos {x : ℝ} (hx : 0 < x) (n k : ℕ) : 0 < term x n k := by
  induction n with
  | zero =>
    rw [term]
    exact div_pos (pow_pos hx _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  | succ n ih =>
    rw [term]
    positivity

lemma term_summable {x : ℝ} (hx : 0 < x) (n : ℕ) : Summable (term x n) := by
  induction n with
  | zero => exact (Real.hasSum_cosh x).summable
  | succ n ih =>
    refine Summable.of_nonneg_of_le (fun k => (term_pos hx _ k).le) ?_ (ih.mul_left x)
    intro k
    rw [term]
    exact div_le_self (mul_pos hx (term_pos hx n k)).le (by simp; positivity)

lemma row_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < row x n :=
  (term_summable hx n).tsum_pos (fun k => (term_pos hx n k).le) 0 (term_pos hx n 0)

lemma row_zero (x : ℝ) : row x 0 = Real.cosh x :=
  (Real.hasSum_cosh x).tsum_eq

lemma row_one (x : ℝ) : row x 1 = Real.sinh x := by
  apply HasSum.tsum_eq
  apply (Real.hasSum_sinh x).congr_fun
  intro k
  simp only [term, Nat.cast_zero, add_zero, pow_succ, Nat.factorial_succ]
  push_cast
  have hf : 0 < (Nat.factorial (2*k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

lemma term_shift (x : ℝ) (n k : ℕ) :
    (2 * ((k : ℝ) + 1)) * term x n (k+1) = x * term x (n+1) k := by
  induction n with
  | zero =>
    rw [term, term, term, show 2 * (k+1) = 2*k+1+1 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hf : 0 < (Nat.factorial (2*k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp
    ring
  | succ n ih =>
    rw [term, term]
    push_cast
    rw [show (k : ℝ) + 1 + n = k + ((n : ℝ) + 1) by ring]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm, ih]

lemma term_diff {x : ℝ} (hx : 0 < x) (n k : ℕ) :
    term x n k - (2 * (n : ℝ) + 1) / x * term x (n+1) k =
      2 * (k : ℝ) * term x (n+1) k / x := by
  rw [term]
  field_simp
  ring

lemma row_rec {x : ℝ} (hx : 0 < x) (n : ℕ) :
    row x n = (2 * (n : ℝ) + 1) / x * row x (n+1) + row x (n+2) := by
  have hd := (term_summable hx n).sub
    ((term_summable hx (n+1)).mul_left ((2 * (n : ℝ) + 1) / x))
  have h := hd.tsum_eq_zero_add
  rw [(term_summable hx n).tsum_sub
    ((term_summable hx (n+1)).mul_left ((2 * (n : ℝ) + 1) / x)), tsum_mul_left] at h
  rw [term_diff hx n 0, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add] at h
  apply sub_eq_iff_eq_add'.mp
  unfold row
  rw [h]
  apply tsum_congr
  intro k
  rw [term_diff hx, Nat.cast_succ, term_shift, mul_div_cancel_left₀ _ hx.ne']

/- A list acts on pairs representing numerator and denominator.
   In particular, a zero digit simply swaps coordinates. -/

def act : List ℕ → ℝ × ℝ → ℝ × ℝ
  | [], z => z
  | d :: w, z => ((act w z).2, (act w z).1 + d * (act w z).2)

lemma act_append (w v : List ℕ) (z : ℝ × ℝ) :
    act (w ++ v) z = act w (act v z) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [List.cons_append, act, ih]

lemma act_start (w : List ℕ) :
    act w (0, 1) = (((continuant w).1 : ℝ), ((continuant w).2 : ℝ)) := by
  induction w with
  | nil => simp [act, continuant]
  | cons d w ih =>
    rw [act, ih]
    simp [continuant, add_comm]

lemma act_linear (w : List ℕ) (u v : ℝ) :
    act w (u, v) =
      ((act w (1, 0)).1 * u + (act w (0, 1)).1 * v,
       (act w (1, 0)).2 * u + (act w (0, 1)).2 * v) := by
  induction w with
  | nil => simp [act]
  | cons d w ih =>
    simp only [act]
    rw [ih]
    apply Prod.ext <;> dsimp
    ring

lemma act_reverse (w : List ℕ) (u v : ℝ) :
    act w.reverse (u, v) =
      ((act w (1, 0)).1 * u + (act w (1, 0)).2 * v,
       (act w (0, 1)).1 * u + (act w (0, 1)).2 * v) := by
  induction w generalizing u v with
  | nil => simp [act]
  | cons d w ih =>
    rw [List.reverse_cons, act_append]
    simp only [act]
    rw [ih]
    apply Prod.ext <;> dsimp <;> ring

lemma act_det (w : List ℕ) :
    (act w (1, 0)).1 * (act w (0, 1)).2 - (act w (0, 1)).1 * (act w (1, 0)).2 =
      (-1 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [act]
  | cons d w ih =>
    rw [List.length_cons, pow_succ, ← ih]
    simp only [act]
    ring

lemma act_nonneg (w : List ℕ) :
    0 ≤ (act w (0, 1)).1 ∧ 0 ≤ (act w (0, 1)).2 ∧
      0 < (act w (0, 1)).1 + (act w (0, 1)).2 := by
  induction w with
  | nil => simp [act]
  | cons d w ih =>
    simp only [act]
    obtain ⟨hx, hy, h⟩ := ih
    have hd : 0 ≤ (d : ℝ) * (act w (0, 1)).2 := by positivity
    exact ⟨hy, add_nonneg hx hd, by linarith only [h, hd]⟩

lemma act_ones (w : List ℕ) :
    1 ≤ (act w (1, 1)).1 ∧ 1 ≤ (act w (1, 1)).2 := by
  induction w with
  | nil => simp [act]
  | cons d w ih =>
    simp only [act]
    exact ⟨ih.2, le_add_of_le_of_nonneg ih.1
      (mul_nonneg (Nat.cast_nonneg d) (zero_le_one.trans ih.2))⟩

lemma act_split {w : List ℕ} (hne : w ≠ []) (hw : ∀ d ∈ w, 0 < d) (u v : ℝ) :
    act (splitLast w) (u, v) = act w (-u, u+v) := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w d _ =>
    have hd : 1 ≤ d := hw d (by simp)
    have he : splitLast (w ++ [d]) = w ++ [d-1, 1] := by
      simp [splitLast]
    rw [he, act_append, act_append]
    congr 1
    simp only [act, Nat.cast_sub hd, Nat.cast_one]
    apply Prod.ext <;> dsimp <;> ring

def liftPair (p q a b : ℝ) : ℝ × ℝ := (a + p*b, q*b)

lemma transport {w : List ℕ} (hne : w ≠ []) (hw : ∀ d ∈ w, 0 < d)
    {p q c r : ℝ} (ha : act w (0, 1) = (p, q)) (hb : act w (1, 0) = (c, r))
    (hd : p*r - q*c = 1) {m : ℕ} (hm : 0 < m) (a b : ℝ) :
    act (splitLast w ++ [m-1]) (liftPair r q a b) =
      liftPair p q b (a + q*m*b) := by
  rw [act_append]
  simp only [liftPair, act, Nat.cast_sub hm, Nat.cast_one]
  rw [act_split hne hw, act_linear, ha, hb]
  apply Prod.ext <;> dsimp
  · calc
      _ = (p*r - q*c)*b + p*(a+q*m*b) := by ring
      _ = _ := by rw [hd, one_mul]
  · ring

def chunk (w : List ℕ) (m n : ℕ) : List ℕ :=
  (splitLast w ++ [m-1]) ++ (splitLast w.reverse ++ [n-1])

lemma chunk_step {p q : ℕ} {w : List ℕ} (ho : Odd w.length)
    (hw : ∀ d ∈ w, 0 < d) (hc : continuant w = (p, q))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a b : ℝ) :
    act (chunk w m n) (liftPair p q a b) =
      liftPair p q (a + (q:ℝ)*n*b) (b + (q:ℝ)*m*(a + (q:ℝ)*n*b)) := by
  have hne : w ≠ [] := by
    intro he
    subst w
    simp at ho
  have ha : act w (0, 1) = ((p : ℝ), (q : ℝ)) := by rw [act_start, hc]
  obtain ⟨c, r, hb⟩ : ∃ c r : ℝ, act w (1, 0) = (c, r) :=
    ⟨_, _, (Prod.eta (act w (1, 0))).symm⟩
  have hd : (p : ℝ)*r - q*c = 1 := by
    have h := act_det w
    rw [ha, hb, ho.neg_one_pow] at h
    dsimp at h
    linarith only [h]
  have har : act w.reverse (0, 1) = (r, (q : ℝ)) := by
    rw [act_reverse, ha, hb]
    simp
  have hbr : act w.reverse (1, 0) = (c, (p : ℝ)) := by
    rw [act_reverse, ha, hb]
    simp
  have hnr : w.reverse ≠ [] := by simpa
  have hwr : ∀ d ∈ w.reverse, 0 < d := by simpa
  have hdr : r*p - (q : ℝ)*c = 1 := by rw [mul_comm r, hd]
  rw [chunk, act_append, transport hnr hwr har hbr hdr hn, transport hne hw ha hb hd hm]

/- Uniform control on all continuations of a fixed prefix. -/

def ratio (z : ℝ × ℝ) : ℝ := z.1 / z.2

def admissible (z : ℝ × ℝ) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ 0 < z.1 + z.2

lemma linear_pos {r q u v : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v) :
    0 < r*u + q*v := by
  rcases hu.eq_or_lt with h | h
  · have hv' : 0 < v := by linarith only [huv, h]
    positivity
  · positivity

lemma fraction_bound {c p r q u v a b : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hd : |c*q - p*r| = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    |(c*u + p*v)/(r*u + q*v) - (c*a + p*b)/(r*a + q*b)| ≤ 1 / (r*q) := by
  have h₁ := linear_pos hr hq hu hv huv
  have h₂ := linear_pos hr hq ha hb hab
  rw [div_sub_div _ _ h₁.ne' h₂.ne',
    show (c*u+p*v)*(r*a+q*b)-(r*u+q*v)*(c*a+p*b) = (c*q-p*r)*(u*b-v*a) by ring,
    abs_div, abs_mul, hd, one_mul, abs_of_pos (mul_pos h₁ h₂),
    div_le_div_iff₀ (mul_pos h₁ h₂) (mul_pos hr hq), one_mul]
  have h : |u*b - v*a| ≤ u*b + v*a := by
    simpa only [abs_of_nonneg (mul_nonneg hu hb), abs_of_nonneg (mul_nonneg hv ha)]
      using abs_sub (u*b) (v*a)
  refine (mul_le_mul_of_nonneg_right h (mul_pos hr hq).le).trans ?_
  linarith only [show 0 ≤ r*r*u*a by positivity, show 0 ≤ q*q*v*b by positivity]

lemma prefix_bound (w : List ℕ) (z z' : ℝ × ℝ) (hz : admissible z) (hz' : admissible z')
    (hr : 0 < (act w (1, 0)).2) (hq : 0 < (act w (0, 1)).2) :
    |ratio (act w z) - ratio (act w z')| ≤
      1 / ((act w (1, 0)).2 * (act w (0, 1)).2) := by
  rcases z with ⟨u, v⟩
  rcases z' with ⟨a, b⟩
  rw [act_linear w u v, act_linear w a b]
  have hd := congrArg abs (act_det w)
  rw [abs_pow, abs_neg, abs_one, one_pow] at hd
  exact fraction_bound hr hq hd hz.1 hz.2.1 hz.2.2 hz'.1 hz'.2.1 hz'.2.2

lemma ending_bound (w : List ℕ) (d : ℕ) :
    1 ≤ (act (w ++ [1, d]) (1, 0)).2 ∧
    (d : ℝ) ≤ (act (w ++ [1, d]) (0, 1)).2 := by
  have h := (act_ones w).2
  constructor
  · simpa [act_append, act] using h
  · rw [act_append]
    simp only [act, mul_one, zero_add, Nat.cast_one, one_mul]
    rw [act_linear w (d : ℝ) (1+d)]
    rw [act_linear] at h
    dsimp at h ⊢
    linarith only [(act_nonneg w).2.1, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)]

def blocksUpTo (B : ℕ → List ℕ) (k : ℕ) : List ℕ := (List.range k).flatMap B

lemma blocks_succ (B : ℕ → List ℕ) (k : ℕ) :
    blocksUpTo B (k+1) = blocksUpTo B k ++ B k := by
  simp only [blocksUpTo, List.range_succ, List.flatMap_append, List.flatMap_singleton]

lemma take_blocks {B : ℕ → List ℕ} {k n : ℕ} (h : k ≤ n)
    (hl : (blocksUpTo B k).length ≤ n) :
    ∃ rest, (blocksUpTo B n).take n = blocksUpTo B k ++ rest := by
  have he : List.range n = List.range k ++ (List.range (n-k)).map (fun i => k+i) := by
    rw [← List.range_add, Nat.add_sub_of_le h]
  unfold blocksUpTo at *
  rw [he, List.flatMap_append, List.take_append, List.take_of_length_le hl]
  exact ⟨_, rfl⟩

lemma act_blocks {B : ℕ → List ℕ} {z : ℕ → ℝ × ℝ}
    (hz : ∀ j, act (B j) (z (j+1)) = z j) (k : ℕ) :
    act (blocksUpTo B k) (z k) = z 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks_succ, act_append, hz, ih]

lemma convergent_ratio (b : ℕ) (B : ℕ → List ℕ) (n : ℕ) :
    convergent b B n = (b : ℝ) + ratio (act ((blocksUpTo B n).take n) (0, 1)) := by
  rw [act_start]
  rfl

lemma tendsto_blocks (b : ℕ) (B : ℕ → List ℕ) (z : ℕ → ℝ × ℝ)
    (hvalid : ∀ j, admissible (z j))
    (hstep : ∀ j, act (B j) (z (j+1)) = z j)
    (hend : ∀ j, ∃ w d, j ≤ d ∧ B j = w ++ [1, d]) :
    Tendsto (convergent b B) atTop (𝓝 ((b : ℝ) + ratio (z 0))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  obtain ⟨w, d, hd, he⟩ := hend j
  let W := blocksUpTo B (j+1)
  have hW : W = (blocksUpTo B j ++ w) ++ [1, d] := by
    rw [show W = _ from blocks_succ B j, he, List.append_assoc]
  have hb := ending_bound (blocksUpTo B j ++ w) d
  rw [← hW] at hb
  have hq : 1 / ε < (act W (0, 1)).2 :=
    (hj.trans_le (Nat.cast_le.mpr hd)).trans_le hb.2
  have hq' : 0 < (act W (0, 1)).2 := (one_div_pos.mpr hε).trans hq
  have hr : 0 < (act W (1, 0)).2 := zero_lt_one.trans_le hb.1
  have small : 1 / ((act W (1, 0)).2 * (act W (0, 1)).2) < ε := by
    apply (one_div_lt (mul_pos hr hq') hε).mpr
    exact hq.trans_le (le_mul_of_one_le_left hq'.le hb.1)
  refine ⟨max (j+1) W.length, fun n hn => ?_⟩
  obtain ⟨rest, hrest⟩ := take_blocks (le_trans (le_max_left _ _) hn)
    (le_trans (le_max_right _ _) hn) (B := B) (k := j+1)
  have h := prefix_bound W (act rest (0, 1)) (z (j+1)) (act_nonneg rest)
    (hvalid (j+1)) hr hq'
  rw [Real.dist_eq, convergent_ratio, add_sub_add_left_eq_sub,
    hrest, act_append, ← act_blocks hstep (j+1)]
  exact h.trans_lt small

/- The two multipliers scale alternate rows differently. -/

lemma sqrt_factors (q : ℕ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    let x : ℝ := 1 / (q * Real.sqrt ((s : ℝ) * t))
    let u : ℝ := Real.sqrt ((t : ℝ) / s)
    (q : ℝ) * s * u = 1 / x ∧ (q : ℝ) * t = u * (1 / x) := by
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hr := Real.sqrt_pos.mpr hs'
  dsimp only
  rw [Real.sqrt_div ht'.le, Real.sqrt_mul hs'.le, one_div_one_div]
  constructor
  · field_simp
    rw [Real.sq_sqrt hs'.le]
  · field_simp
    rw [Real.sq_sqrt ht'.le]

lemma scaled_row {q m : ℕ} {x u v : ℝ} (hx : 0 < x)
    (h : (q : ℝ)*m*v = u*(1/x)) (k : ℕ) :
    u * row x (k+2) + (q : ℝ) * (↑(m*(2*k+1)) : ℝ) * (v * row x (k+1)) =
      u * row x k := by
  push_cast
  calc
    _ = u * row x (k+2) + ((q : ℝ)*m*v) * (2*(k:ℝ)+1) * row x (k+1) := by ring
    _ = _ := by rw [h, row_rec hx k]; ring

def tailPair (p q : ℕ) (u x : ℝ) (k : ℕ) : ℝ × ℝ :=
  liftPair p q (u * row x (k+1)) (row x k)

lemma tail_valid (p : ℕ) {q : ℕ} (hq : 0 < q) {u x : ℝ} (hu : 0 < u) (hx : 0 < x)
    (k : ℕ) : admissible (tailPair p q u x k) := by
  have h₁ := row_pos hx (k+1)
  have h₂ := row_pos hx k
  unfold admissible tailPair liftPair
  exact ⟨by dsimp; positivity, by dsimp; positivity, by dsimp; positivity⟩

lemma chunk_rows {p q s t : ℕ} {w : List ℕ} (ho : Odd w.length)
    (hw : ∀ d ∈ w, 0 < d) (hc : continuant w = (p, q)) (hs : 0 < s) (ht : 0 < t)
    {u x : ℝ} (hx : 0 < x) (h₁ : (q : ℝ)*s*u = 1/x) (h₂ : (q : ℝ)*t = u*(1/x))
    (k : ℕ) :
    act (chunk w (s*(2*k+1)) (t*(2*(k+1)+1))) (tailPair p q u x (k+2)) =
      tailPair p q u x k := by
  have he := scaled_row (q := q) (m := s) (u := 1) (v := u) hx
    (by rw [one_mul, h₁]) k
  have hf := scaled_row (q := q) (m := t) (u := u) (v := 1) hx
    (by rw [mul_one, h₂]) (k+1)
  simp only [one_mul] at he hf
  unfold tailPair
  rw [chunk_step ho hw hc (by positivity) (by positivity), hf, he]

def family (w : List ℕ) (s t l j : ℕ) : List ℕ :=
  splitLast w ++ [s * (4*j + (2*l+1)) - 1] ++
    splitLast w.reverse ++ [t * (4*j + (2*l+3)) - 1]

lemma family_chunk (w : List ℕ) (s t l j : ℕ) :
    family w s t l j = chunk w (s*(2*(2*j+l)+1)) (t*(2*(2*j+l+1)+1)) := by
  unfold family chunk
  rw [List.append_assoc, show 4*j + (2*l+1) = 2*(2*j+l)+1 by omega,
    show 4*j + (2*l+3) = 2*(2*j+l+1)+1 by omega]

lemma family_end (w : List ℕ) (s : ℕ) {t : ℕ} (ht : 0 < t) (l j : ℕ) :
    ∃ v d, j ≤ d ∧ family w s t l j = v ++ [1, d] := by
  refine ⟨splitLast w ++ [s * (4*j + (2*l+1)) - 1] ++
    w.reverse.dropLast ++ [w.reverse.getLastD 1 - 1], t * (4*j + (2*l+3)) - 1, ?_, ?_⟩
  · have h := Nat.le_mul_of_pos_left (4*j + (2*l+3)) ht
    omega
  · simp [family, splitLast, List.append_assoc]

lemma family_limit {p q s t : ℕ} {w : List ℕ} (ho : Odd w.length)
    (hw : ∀ d ∈ w, 0 < d) (hc : continuant w = (p, q))
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) {u x : ℝ} (hu : 0 < u) (hx : 0 < x)
    (h₁ : (q : ℝ)*s*u = 1/x) (h₂ : (q : ℝ)*t = u*(1/x)) (l b : ℕ) :
    Tendsto (convergent b (family w s t l)) atTop
      (𝓝 ((b : ℝ) + ratio (tailPair p q u x l))) := by
  let z := fun j : ℕ => tailPair p q u x (2*j+l)
  have hstep : ∀ j, act (family w s t l j) (z (j+1)) = z j := by
    intro j
    dsimp only [z]
    rw [family_chunk, show 2*(j+1)+l = 2*j+l+2 by omega]
    exact chunk_rows ho hw hc hs ht hx h₁ h₂ (2*j+l)
  have h := tendsto_blocks b (family w s t l) z
    (fun j => tail_valid p hq hu hx (2*j+l)) hstep (family_end w s ht l)
  simpa only [z, Nat.mul_zero, Nat.zero_add] using h

lemma first_value (p : ℕ) {q : ℕ} (hq : 0 < q) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    ((0 : ℕ) : ℝ) + ratio (tailPair p q u x 0) =
      (p : ℝ) / q + u / q * Real.tanh x := by
  have h := row_pos hx 0
  rw [Real.tanh_eq_sinh_div_cosh, ← row_one, ← row_zero]
  simp only [Nat.cast_zero, zero_add, ratio, tailPair, liftPair]
  field_simp
  ring

lemma second_value (p : ℕ) {q t : ℕ} (hq : 0 < q) {u x : ℝ} (hx : 0 < x)
    (h₂ : (q : ℝ)*t = u*(1/x)) :
    (t : ℝ) + ratio (tailPair p q u x 1) =
      (p : ℝ) / q + u / q / Real.tanh x := by
  have h := row_pos hx 0
  have h' := row_pos hx 1
  have he : u * row x 0 = (q : ℝ)*t * row x 1 + u * row x 2 := by
    rw [row_rec hx 0, h₂, Nat.cast_zero]
    ring
  rw [Real.tanh_eq_sinh_div_cosh, ← row_one, ← row_zero]
  simp only [ratio, tailPair, liftPair]
  field_simp
  linarith only [he]

end Hurwitz121355

open Hurwitz121355

theorem OMA.solution : type_of% @OMA.S_mo_121355.main := by
  intro p q s t w hp hpq _ hs ht ho hw hc
  let x : ℝ := 1 / (q * Real.sqrt ((s : ℝ) * t))
  let u : ℝ := Real.sqrt ((t : ℝ) / s)
  have hq := hp.trans hpq
  have hx : 0 < x := by unfold x; positivity
  have hu : 0 < u := by unfold u; positivity
  have h : (q : ℝ)*s*u = 1/x ∧ (q : ℝ)*t = u*(1/x) := sqrt_factors q hs ht
  have h₀ := family_limit ho hw hc hq hs ht hu hx h.1 h.2 0 0
  have h₁ := family_limit ho hw hc hq hs ht hu hx h.1 h.2 1 t
  rw [first_value p hq u hx] at h₀
  rw [second_value p hq hx h.2] at h₁
  exact ⟨h₀, h₁⟩

end
