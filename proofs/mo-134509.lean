import OMAStatements.S_mo_134509
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-
Crux: ∀ n d : Nat, 2 * n ≤ d →
  2 * OMA.S_mo_134509.dimNonCoplanar n d = 3 * n * (n + 1).
At degree d ≥ 2 * n, at most one of the three pair sums is less than n.
Each such condition counts the same triangle of ordered pairs.
-/

namespace OMA.S_mo_134509
open Finset
open scoped BigOperators

private theorem sumRange_eq (m : ℕ) (f : ℕ → ℕ) :
    sumRange m f = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange, sum_range_succ, ih]

private def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range m)).filter fun ab => ab.1 + ab.2 < m

private theorem mem_triangle {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ triangle m ↔ ab.1 + ab.2 < m := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

private theorem sum_triangle (m : ℕ) (f : ℕ × ℕ → ℕ) :
    ∑ ab ∈ triangle m, f ab = ∑ a ∈ range m, ∑ b ∈ range (m - a), f (a,b) := by
  rw [triangle, sum_filter, sum_product]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter]
  congr 1
  ext b
  simp only [mem_filter, mem_range]
  omega

private theorem sum_dim (d : ℕ) (f : ℕ × ℕ → ℕ) :
    sumRange (d+1) (fun a => sumRange (d-a+1) (fun b => f (a,b))) =
      ∑ ab ∈ triangle (d+1), f ab := by
  rw [sum_triangle, sumRange_eq]
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha
  rw [sumRange_eq, show d-a+1 = d+1-a by omega]

private theorem sum_ones {A : Type} (s : Finset A) : ∑ _ ∈ s, (1 : ℕ) = s.card := by
  simp [sum_const]

private theorem card_triangle_succ (m : ℕ) :
    (triangle (m+1)).card = (triangle m).card + (m+1) := by
  rw [← sum_ones (triangle (m+1)), ← sum_ones (triangle m), sum_triangle, sum_triangle]
  simp only [sum_ones, card_range]
  rw [sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero]

private theorem card_triangle_twice (m : ℕ) :
    (2 : ℤ) * (triangle m).card = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp [triangle]
  | succ m ih =>
    rw [card_triangle_succ]
    push_cast
    nlinarith only [ih]

private theorem count_short (d n : ℕ) :
    ∑ ab ∈ triangle (d+1), (if ab.1 + ab.2 < n then 1 else 0 : ℕ) =
      (triangle (min (d+1) n)).card := by
  rw [← sum_filter, sum_ones]
  congr 1
  ext ab
  simp only [mem_filter, mem_triangle, lt_min_iff]

private theorem count_short_ac (d n : ℕ) :
    ∑ ab ∈ triangle (d+1), (if ab.1 + (d-ab.1-ab.2) < n then 1 else 0 : ℕ) =
      (triangle (min (d+1) n)).card := by
  rw [← count_short]
  refine sum_bij' (fun ab _ => (ab.1, d-ab.1-ab.2))
      (fun ab _ => (ab.1, d-ab.1-ab.2)) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro ab h
    rw [mem_triangle] at h
    first
    | rw [mem_triangle]
      dsimp
      omega
    | apply Prod.ext
      · rfl
      · dsimp
        omega
    | skip

private theorem count_short_bc (d n : ℕ) :
    ∑ ab ∈ triangle (d+1), (if ab.2 + (d-ab.1-ab.2) < n then 1 else 0 : ℕ) =
      (triangle (min (d+1) n)).card := by
  rw [← count_short]
  refine sum_bij' (fun ab _ => (d-ab.1-ab.2, ab.2))
      (fun ab _ => (d-ab.1-ab.2, ab.2)) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro ab h
    rw [mem_triangle] at h
    first
    | rw [mem_triangle]
      dsimp
      omega
    | apply Prod.ext
      · dsimp
        omega
      · rfl
    | dsimp
      rw [Nat.add_comm]

private theorem single_dim (n d : ℕ) :
    dimSingleLine n d = (triangle (min (d+1) n)).card := by
  unfold dimSingleLine
  rw [sum_dim d (fun ab => if ab.1 + ab.2 < n then 1 else 0), count_short]

private theorem non_dim (n d : ℕ) :
    dimNonCoplanar n d =
      if d < 2*n then (triangle (d+1)).card else 3*(triangle n).card := by
  unfold dimNonCoplanar
  rw [sum_dim d (fun ab => if nonCoplanarDec n ab.1 ab.2 (d-ab.1-ab.2) then 0 else 1)]
  split_ifs with hd
  · rw [← sum_ones]
    apply sum_congr rfl
    intro ab hab
    have h := mem_triangle.mp hab
    have : ab.1 + ab.2 + (d-ab.1-ab.2) = d := by omega
    simp [nonCoplanarDec, this, show ¬ 2*n ≤ d by omega]
  · have he (ab : ℕ × ℕ) (hab : ab ∈ triangle (d+1)) :
        (if nonCoplanarDec n ab.1 ab.2 (d-ab.1-ab.2) then 0 else 1 : ℕ) =
          (if ab.1 + ab.2 < n then 1 else 0) +
          (if ab.1 + (d-ab.1-ab.2) < n then 1 else 0) +
          (if ab.2 + (d-ab.1-ab.2) < n then 1 else 0) := by
      have h := mem_triangle.mp hab
      have ht : ab.1 + ab.2 + (d-ab.1-ab.2) = d := by omega
      simp only [nonCoplanarDec, decide_eq_true_eq, ht]
      split_ifs <;> omega
    rw [sum_congr rfl he, sum_add_distrib, sum_add_distrib, count_short, count_short_ac,
      count_short_bc, min_eq_right (show n ≤ d+1 by omega)]
    omega

private theorem sum_card_triangle (m : ℕ) :
    (6 : ℤ) * (sumRange m (fun d => (triangle (d+1)).card) : ℕ) =
      (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange]
    push_cast
    have h := card_triangle_twice (m+1)
    push_cast at h
    nlinarith only [ih, h]

private theorem sumRange_congr {m : ℕ} {f g : ℕ → ℕ} (h : ∀ d < m, f d = g d) :
    sumRange m f = sumRange m g := by
  simp only [sumRange_eq]
  exact sum_congr rfl fun d hd => h d (mem_range.mp hd)

private theorem sum_piecewise (m D : ℕ) (hm : m ≤ D+1) (f : ℕ → ℕ) (c : ℕ) :
    sumRange (D+1) (fun d => if d < m then f d else c) =
      sumRange m f + (D+1-m)*c := by
  have hh (k : ℕ) :
      sumRange (m+k) (fun d => if d < m then f d else c) = sumRange m f + k*c := by
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.zero_mul]
      exact sumRange_congr fun d hd => if_pos hd
    | succ k ih =>
      rw [Nat.add_succ, sumRange, ih, if_neg (by omega), Nat.succ_mul, Nat.add_assoc]
  have h := hh (D+1-m)
  rwa [show m+(D+1-m) = D+1 by omega] at h

private theorem hilb_single (n D : ℕ) (hD : n ≤ D) :
    (6 : ℤ) * (hilbSingleLine n D : ℤ) =
      3 * (n : ℤ) * ((n : ℤ) + 1) * (D : ℤ) +
        ((-2) * (n : ℤ)^3 + 3*(n : ℤ)^2 + 5*(n : ℤ)) := by
  unfold hilbSingleLine
  rw [sumRange_congr (g := fun d => if d < n then (triangle (d+1)).card else (triangle n).card)
      (fun d _ => by
        rw [single_dim]
        split_ifs with h
        · rw [min_eq_left (by omega)]
        · rw [min_eq_right (by omega)]),
    sum_piecewise n D (by omega)]
  push_cast [Nat.cast_sub (show n ≤ D+1 by omega)]
  have h := card_triangle_twice n
  have hs := sum_card_triangle n
  linear_combination hs + 3*((D : ℤ)+1-n)*h

private theorem hilb_non (n D : ℕ) (hD : 2*n ≤ D) :
    (6 : ℤ) * (hilbNonCoplanar n D : ℤ) =
      9 * (n : ℤ) * ((n : ℤ) + 1) * (D : ℤ) +
        ((-10) * (n : ℤ)^3 + 3*(n : ℤ)^2 + 13*(n : ℤ)) := by
  unfold hilbNonCoplanar
  rw [sumRange_congr (fun d _ => non_dim n d), sum_piecewise (2*n) D (by omega)]
  push_cast [Nat.cast_sub (show 2*n ≤ D+1 by omega)]
  have h := card_triangle_twice n
  have hs := sum_card_triangle (2*n)
  push_cast at hs
  linear_combination hs + 9*((D : ℤ)+1-2*n)*h

private theorem exponent_test (n a b c : ℕ) :
    inNonCoplanarPow n a b c ↔ nonCoplanarDec n a b c = true := by
  simp only [inNonCoplanarPow, nonCoplanarDec, decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,k,he,ha,hb,hc⟩
    omega
  · intro h
    let i := n-c
    let j := n-b
    let k := n-a
    have hk : i+j+k ≤ n := by
      dsimp [i,j,k]
      omega
    exact ⟨i, j, n-i-j, by omega, by dsimp [i,j]; omega, by dsimp [j]; omega,
      by dsimp [i]; omega⟩

private theorem sum_initial (m : ℕ) :
    sumRange m (fun d => d+1) = (triangle m).card := by
  induction m with
  | zero => simp [sumRange, triangle]
  | succ m ih => rw [sumRange, ih, card_triangle_succ]

private def copPrefix (m D : ℕ) : ℕ :=
  sumRange (D+1) (fun d => min (d+1) m)

private theorem cop_prefix (m D : ℕ) (hm : m ≤ D+1) :
    (2 : ℤ) * (copPrefix m D : ℤ) =
      2*(m : ℤ)*((D : ℤ)+1)+(m : ℤ)-(m : ℤ)^2 := by
  unfold copPrefix
  rw [sumRange_congr (g := fun d => if d < m then d+1 else m)
      (fun d _ => by
        split_ifs with h
        · rw [min_eq_left (by omega)]
        · rw [min_eq_right (by omega)]),
    sum_piecewise m D hm, sum_initial]
  push_cast [Nat.cast_sub hm]
  linear_combination card_triangle_twice m

private theorem dim_cop_zero (n : ℕ) :
    dimCoplanar (n+1) 0 = min 1 (3*(n+1)) := by
  unfold dimCoplanar
  rw [sumRange_eq, sum_range_succ']
  simp

private theorem dim_cop_succ (n d : ℕ) :
    dimCoplanar (n+1) (d+1) =
      dimCoplanar n d + min (d+2) (3*(n+1)) := by
  unfold dimCoplanar
  simp only [sumRange_eq]
  rw [sum_range_succ']
  simp only [Nat.zero_le, if_true, Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp only [show k+1 ≤ d+1 ↔ k ≤ d by omega,
      show d+1-(k+1) = d-k by omega, show n+1-(k+1) = n-k by omega]

-- Removing the k = 0 term shifts both n and the degree by one.
private theorem hilb_cop_succ (n D : ℕ) :
    hilbCoplanar (n+1) (D+1) = hilbCoplanar n D + copPrefix (3*(n+1)) (D+1) := by
  unfold hilbCoplanar copPrefix
  simp only [sumRange_eq]
  rw [sum_range_succ' (f := dimCoplanar (n+1)),
    sum_range_succ' (f := fun d => min (d+1) (3*(n+1))), dim_cop_zero]
  rw [← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  exact dim_cop_succ n d

private theorem hilb_cop (n D : ℕ) (hD : 3*n ≤ D) :
    (6 : ℤ) * (hilbCoplanar n D : ℤ) =
      9 * (n : ℤ) * ((n : ℤ) + 1) * (D : ℤ) +
        ((-12) * (n : ℤ)^3 + 12*(n : ℤ)) := by
  induction n generalizing D with
  | zero => simp [hilbCoplanar, dimCoplanar, sumRange, sumRange_eq]
  | succ n ih =>
    cases D with
    | zero => omega
    | succ D =>
      rw [hilb_cop_succ]
      push_cast
      have h := ih D (by omega)
      have hp := cop_prefix (3*(n+1)) (D+1) (by omega)
      push_cast at hp
      linear_combination h + 3*hp

private theorem hilb_diff (n D : ℕ) (hD : 3*n ≤ D) :
    (6 : ℤ) * ((hilbNonCoplanar n D : ℤ) - (hilbCoplanar n D : ℤ)) =
      2 * (n : ℤ)^3 + 3 * (n : ℤ)^2 + (n : ℤ) := by
  linear_combination hilb_non n D (by omega) - hilb_cop n D hD

private theorem hilb_ne (n D : ℕ) (hn : 1 ≤ n) (hD : 3*n ≤ D) :
    hilbNonCoplanar n D ≠ hilbCoplanar n D := by
  intro h
  have he := hilb_diff n D hD
  rw [h, sub_self, mul_zero] at he
  have hpos : (0 : ℤ) < (n : ℤ) := by omega
  have : (0 : ℤ) < 2 * (n : ℤ)^3 + 3 * (n : ℤ)^2 + (n : ℤ) := by positivity
  omega

private abbrev asRing {K : Type} (F : BaseField K) : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add F.neg_add_cancel
    F.mul_assoc F.mul_comm F.one_mul F.left_distrib

section
variable {K : Type} (F : BaseField K)

private theorem fadd (x y : K) : letI := asRing F; F.add x y = x + y := rfl
private theorem fmul (x y : K) : letI := asRing F; F.mul x y = x * y := rfl
private theorem fzero : letI := asRing F; F.zero = (0 : K) := rfl
private theorem fone : letI := asRing F; F.one = (1 : K) := rfl

private theorem fmul_eq_zero {a b : K} (h : F.mul a b = F.zero) (ha : a ≠ F.zero) :
    b = F.zero := by
  letI := asRing F
  have hi : a * F.inv a = 1 := F.mul_inv_cancel a ha
  have hz : a * b = 0 := h
  change b = 0
  calc
    b = (a * F.inv a) * b := by rw [hi, one_mul]
    _ = (a * b) * F.inv a := by ring
    _ = 0 := by rw [hz, zero_mul]

private def jet (a b : K) : Poly1 K
  | 0 => a
  | 1 => b
  | _ + 2 => F.zero

private theorem jet_fs (a b : K) : FinSupp F (jet F a b) := by
  refine ⟨2, ?_⟩
  rintro (_ | _ | n) hn
  · omega
  · omega
  · rfl

private theorem zero_fs : FinSupp F (polyZero F) := ⟨0, fun _ _ => rfl⟩

private theorem add_fs {p q : Poly1 K} (hp : FinSupp F p) (hq : FinSupp F q) :
    FinSupp F (polyAdd F p q) := by
  obtain ⟨Np, hp⟩ := hp
  obtain ⟨Nq, hq⟩ := hq
  exact ⟨Np+Nq, fun n hn => by
    rw [polyAdd, hp n (by omega), hq n (by omega), F.zero_add]⟩

private theorem cauchy_zero (p q : Poly1 K) (n k : ℕ)
    (h : ∀ j ≤ k, F.mul (p j) (q (n-j)) = F.zero) :
    cauchySumAux F p q n k = F.zero := by
  induction k with
  | zero => exact h 0 (by omega)
  | succ k ih => rw [cauchySumAux, ih (fun j hj => h j (by omega)), F.zero_add, h _ (by omega)]

private theorem mul_fs {p q : Poly1 K} (hp : FinSupp F p) (hq : FinSupp F q) :
    FinSupp F (polyMul F p q) := by
  letI := asRing F
  obtain ⟨Np, hp⟩ := hp
  obtain ⟨Nq, hq⟩ := hq
  refine ⟨Np+Nq, fun n hn => cauchy_zero F p q n n ?_⟩
  intro j hj
  by_cases h : Np ≤ j
  · rw [hp j h]
    exact zero_mul _
  · rw [hq _ (by omega)]
    exact mul_zero _

private theorem polyMul_zero_left (p : Poly1 K) : polyMul F (polyZero F) p = polyZero F := by
  letI := asRing F
  funext n
  exact cauchy_zero F (polyZero F) p n n (fun j _ => zero_mul _)

private theorem polyMul_coeff_zero (p q : Poly1 K) :
    polyMul F p q 0 = F.mul (p 0) (q 0) := rfl

private theorem polyMul_coeff_one (p q : Poly1 K) :
    polyMul F p q 1 = F.add (F.mul (p 0) (q 1)) (F.mul (p 1) (q 0)) := rfl

private theorem polyMul_jet_zero (p : Poly1 K) (a b : K) :
    polyMul F p (jet F a b) 0 = F.mul (p 0) a := rfl

private theorem polyMul_jet_succ (p : Poly1 K) (a b : K) (n : ℕ) :
    polyMul F p (jet F a b) (n+1) = F.add (F.mul (p n) b) (F.mul (p (n+1)) a) := by
  letI := asRing F
  cases n with
  | zero => rfl
  | succ n =>
    have h := cauchy_zero F p (jet F a b) (n+2) n (by
      intro j hj
      have he : n+2-j = (n-j)+2 := by omega
      rw [he]
      exact mul_zero (p j))
    change F.add (F.add (cauchySumAux F p (jet F a b) (n+2) n)
        (F.mul (p (n+1)) (jet F a b (n+2-(n+1)))))
        (F.mul (p (n+2)) (jet F a b (n+2-(n+2)))) = _
    rw [h, F.zero_add, show n+2-(n+1) = 1 by omega, Nat.sub_self]
    rfl

private theorem polyMul_jet_one (p : Poly1 K) : polyMul F p (jet F F.one F.zero) = p := by
  letI := asRing F
  funext n
  cases n with
  | zero =>
    rw [polyMul_jet_zero]
    exact mul_one _
  | succ n =>
    rw [polyMul_jet_succ]
    simp only [fadd, fmul, fzero, fone, mul_zero, mul_one, zero_add]

private theorem const_eq_jet {p : Poly1 K} (hp : isConstPoly F p) :
    p = jet F (p 0) F.zero := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [hp _ (by omega)]
    cases n <;> rfl

private theorem jet_const (a : K) : isConstPoly F (jet F a F.zero) := by
  rintro (_ | _ | n) hn
  · omega
  · rfl
  · rfl

private theorem scale_one (p : Poly1 K) : polyScale F F.one p = p := by
  funext n
  exact F.one_mul _

private theorem triple_ext {p q : TriplePoly K} (h1 : p.p1 = q.p1)
    (h2 : p.p2 = q.p2) (h3 : p.p3 = q.p3) : p = q := by
  cases p
  cases q
  congr

private theorem bundle_add (α : K) (p q : TriplePoly K)
    (hp : inLineBundle F α p) (hq : inLineBundle F α q) :
    inLineBundle F α (tripleAdd F p q) := by
  letI := asRing F
  obtain ⟨hp1, hp2, hp3, hp12, hp23, hpL⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq12, hq23, hqL⟩ := hq
  refine ⟨add_fs F hp1 hq1, add_fs F hp2 hq2, add_fs F hp3 hq3, ?_, ?_, ?_⟩
  · simp only [tripleAdd, polyAdd, hp12, hq12]
  · simp only [tripleAdd, polyAdd, hp23, hq23]
  · simp only [tripleAdd, polyAdd, fadd, fmul] at *
    linear_combination hpL + hqL

private theorem bundle_mul (α : K) (f p : TriplePoly K)
    (hf : inCoordRing F f) (hp : inLineBundle F α p) :
    inLineBundle F α (tripleMul F f p) := by
  letI := asRing F
  obtain ⟨hf1, hf2, hf3, hf12, hf23, hfL⟩ := hf
  obtain ⟨hp1, hp2, hp3, hp12, hp23, hpL⟩ := hp
  refine ⟨mul_fs F hf1 hp1, mul_fs F hf2 hp2, mul_fs F hf3 hp3, ?_, ?_, ?_⟩
  · simp only [tripleMul, polyMul_coeff_zero, hf12, hp12]
  · simp only [tripleMul, polyMul_coeff_zero, hf23, hp23]
  · simp only [tripleMul, polyMul_coeff_one, polyMul_coeff_zero, hf12, hf23, hp12, hp23,
      fadd, fmul] at *
    linear_combination f.p3 0 * hpL + p.p3 0 * hfL

private theorem res_add (i : Fin 3) (p q : TriplePoly K) :
    resBranch i (tripleAdd F p q) = polyAdd F (resBranch i p) (resBranch i q) := by
  fin_cases i <;> rfl

private theorem res_mul (i : Fin 3) (p q : TriplePoly K) :
    resBranch i (tripleMul F p q) = polyMul F (resBranch i p) (resBranch i q) := by
  fin_cases i <;> rfl

private theorem bundle_value (α : K) (i : Fin 3) (p : TriplePoly K) (hp : inLineBundle F α p) :
    (resBranch i p) 0 = p.p1 0 := by
  obtain ⟨_, _, _, h12, h23, _⟩ := hp
  fin_cases i
  · rfl
  · exact h12.symm
  · exact (h12.trans h23).symm

private theorem bundle_lift (α : K) (i : Fin 3) (q : Poly1 K) (hq : FinSupp F q) :
    ∃ p : TriplePoly K, inLineBundle F α p ∧ resBranch i p = q := by
  letI := asRing F
  fin_cases i
  · refine ⟨⟨q, jet F (q 0) F.zero, jet F (q 0) (F.add (q 1) (F.neg (F.mul α (q 0))))⟩,
      ⟨hq, jet_fs F _ _, jet_fs F _ _, rfl, rfl, ?_⟩, rfl⟩
    change q 1 + -(α * q 0) + α * q 0 = q 1 + 0
    ring
  · refine ⟨⟨jet F (q 0) F.zero, q, jet F (q 0) (F.add (q 1) (F.neg (F.mul α (q 0))))⟩,
      ⟨jet_fs F _ _, hq, jet_fs F _ _, rfl, rfl, ?_⟩, rfl⟩
    change q 1 + -(α * q 0) + α * q 0 = 0 + q 1
    ring
  · refine ⟨⟨jet F (q 0) (F.add (q 1) (F.mul α (q 0))), jet F (q 0) F.zero, q⟩,
      ⟨jet_fs F _ _, jet_fs F _ _, hq, rfl, rfl, ?_⟩, rfl⟩
    change q 1 + α * q 0 = (q 1 + α * q 0) + 0
    rw [add_zero]

private theorem bundle_lift_value (α c : K) :
    ∃ p : TriplePoly K, inLineBundle F α p ∧ p.p1 0 = c := by
  obtain ⟨p, hp, he⟩ := bundle_lift F α 0 (jet F c F.zero) (jet_fs F _ _)
  exact ⟨p, hp, congrFun he 0⟩

private def sectionA (α : K) : TriplePoly K :=
  ⟨jet F F.one α, jet F F.one F.zero, jet F F.one F.zero⟩

private def sectionB (α : K) : TriplePoly K :=
  ⟨jet F F.one F.zero, jet F F.one F.zero, jet F F.one (F.neg α)⟩

private theorem sectionA_mem (α : K) : inLineBundle F α (sectionA F α) := by
  letI := asRing F
  refine ⟨jet_fs F _ _, jet_fs F _ _, jet_fs F _ _, rfl, rfl, ?_⟩
  change 0 + α * 1 = α + 0
  simp

private theorem sectionB_mem (α : K) : inLineBundle F α (sectionB F α) := by
  letI := asRing F
  refine ⟨jet_fs F _ _, jet_fs F _ _, jet_fs F _ _, rfl, rfl, ?_⟩
  change -α + α * 1 = (0 : K) + 0
  simp

private def shifted (α : K) (p : Poly1 K) : Poly1 K
  | 0 => F.zero
  | n+1 => F.mul α (p n)

private theorem shifted_fs (α : K) {p : Poly1 K} (hp : FinSupp F p) :
    FinSupp F (shifted F α p) := by
  letI := asRing F
  obtain ⟨N, hN⟩ := hp
  refine ⟨N+1, ?_⟩
  rintro (_ | n) hn
  · omega
  · rw [shifted, hN n (by omega)]
    exact mul_zero _

private theorem shifted_zero (α : K) : shifted F α (polyZero F) = polyZero F := by
  letI := asRing F
  funext n
  cases n with
  | zero => rfl
  | succ n => exact mul_zero _

private def correction (α : K) (p : TriplePoly K) : TriplePoly K :=
  ⟨polyZero F, polyZero F, shifted F α p.p3⟩

private theorem coord_of_value_zero {α : K} {p : TriplePoly K}
    (hp : inLineBundle F α p) (h : p.p1 0 = F.zero) : inCoordRing F p := by
  letI := asRing F
  obtain ⟨hp1, hp2, hp3, h12, h23, hL⟩ := hp
  refine ⟨hp1, hp2, hp3, h12, h23, ?_⟩
  have h3 : p.p3 0 = F.zero := (h12.trans h23).symm.trans h
  simp only [h3, fadd, fmul, fzero, mul_zero, add_zero] at hL
  exact hL

private theorem correction_coord {α : K} {p : TriplePoly K} (hp : inLineBundle F α p)
    (h : p.p1 0 = F.zero) : inCoordRing F (correction F α p) := by
  letI := asRing F
  refine ⟨zero_fs F, zero_fs F, shifted_fs F α hp.2.2.1, rfl, rfl, ?_⟩
  have h3 := (bundle_value F α 2 p hp).trans h
  change α * p.p3 0 = (0 : K) + 0
  rw [show p.p3 0 = 0 from h3, mul_zero, zero_add]

private theorem correction_branch {α : K} {i : Fin 3} {p : TriplePoly K}
    (h : resBranch i p = polyZero F) : resBranch i (correction F α p) = polyZero F := by
  fin_cases i
  · rfl
  · rfl
  · change p.p3 = polyZero F at h
    change shifted F α p.p3 = polyZero F
    rw [h, shifted_zero]

-- The shift on the third branch cancels the linear term in sectionB.
private theorem decompose (α : K) (p : TriplePoly K) :
    p = tripleAdd F (tripleMul F p (sectionB F α))
      (tripleMul F (correction F α p) (sectionA F α)) := by
  letI := asRing F
  apply triple_ext
  · change p.p1 = polyAdd F (polyMul F p.p1 (jet F F.one F.zero))
      (polyMul F (polyZero F) (jet F F.one α))
    rw [polyMul_jet_one, polyMul_zero_left]
    funext n
    exact (add_zero _).symm
  · change p.p2 = polyAdd F (polyMul F p.p2 (jet F F.one F.zero))
      (polyMul F (polyZero F) (jet F F.one F.zero))
    rw [polyMul_jet_one, polyMul_zero_left]
    funext n
    exact (add_zero _).symm
  · change p.p3 = polyAdd F (polyMul F p.p3 (jet F F.one (F.neg α)))
      (polyMul F (shifted F α p.p3) (jet F F.one F.zero))
    rw [polyMul_jet_one]
    funext n
    cases n with
    | zero =>
      rw [polyAdd, polyMul_jet_zero]
      change p.p3 0 = p.p3 0 * 1 + 0
      simp
    | succ n =>
      rw [polyAdd, polyMul_jet_succ]
      change p.p3 (n+1) = (p.p3 n * -α + p.p3 (n+1) * 1) + α * p.p3 n
      ring

private theorem branch_kernel (α : K) (i : Fin 3) (p : TriplePoly K) (hp : inLineBundle F α p) :
    resBranch i p = polyZero F ↔
      ∃ f1 f2 q1 q2 : TriplePoly K,
        inBranchIdeal F i f1 ∧ inBranchIdeal F i f2 ∧
        inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
        p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2) := by
  constructor
  · intro h
    have h0 : p.p1 0 = F.zero := (bundle_value F α i p hp).symm.trans (congrFun h 0)
    exact ⟨p, correction F α p, sectionB F α, sectionA F α,
      ⟨coord_of_value_zero F hp h0, h⟩, ⟨correction_coord F hp h0, correction_branch F h⟩,
      sectionB_mem F α, sectionA_mem F α, decompose F α p⟩
  · rintro ⟨f1, f2, q1, q2, hf1, hf2, _, _, rfl⟩
    rw [res_add, res_mul, res_mul, hf1.2, hf2.2, polyMul_zero_left, polyMul_zero_left]
    funext n
    exact F.zero_add F.zero

private theorem point_kernel (α : K) (p : TriplePoly K) (hp : inLineBundle F α p) :
    p.p1 0 = F.zero ↔
      ∃ f1 f2 q1 q2 : TriplePoly K,
        inPointIdeal F f1 ∧ inPointIdeal F f2 ∧ inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
        p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2) := by
  letI := asRing F
  constructor
  · intro h
    exact ⟨p, correction F α p, sectionB F α, sectionA F α,
      ⟨coord_of_value_zero F hp h, h⟩, ⟨correction_coord F hp h, rfl⟩,
      sectionB_mem F α, sectionA_mem F α, decompose F α p⟩
  · rintro ⟨f1, f2, q1, q2, hf1, hf2, _, _, rfl⟩
    simp only [tripleAdd, tripleMul, polyAdd, polyMul_coeff_zero, hf1.2, hf2.2,
      fadd, fmul, fzero, zero_mul, zero_add]

private theorem iso_eq (α β : K) : Nonempty (BundleIso F α β) ↔ α = β := by
  letI := asRing F
  constructor
  · rintro ⟨iso⟩
    obtain ⟨_, _, _, h12, h23, hL⟩ := iso.maps_to (sectionA F α) (sectionA_mem F α)
    change iso.u1 * 1 = iso.u2 * 1 at h12
    change iso.u2 * 1 = iso.u3 * 1 at h23
    simp only [mul_one] at h12 h23
    change iso.u3 * 0 + β * (iso.u3 * 1) = iso.u1 * α + iso.u2 * 0 at hL
    simp only [mul_zero, mul_one, zero_add, add_zero, h12, h23] at hL
    have hz : iso.u3 * (α - β) = 0 := by linear_combination -hL
    exact sub_eq_zero.mp (fmul_eq_zero F hz iso.hu3)
  · rintro rfl
    have h1 := Ne.symm F.zero_ne_one
    have hi := F.mul_inv_cancel F.one h1
    rw [F.one_mul] at hi
    exact ⟨⟨F.one, F.one, F.one, h1, h1, h1,
      fun p hp => by simpa only [scale_one] using hp,
      fun q hq => by simpa only [hi, scale_one] using hq⟩⟩

private theorem global_exists : ∃ p : TriplePoly K, isGlobalSection F F.zero p ∧ p.p1 0 ≠ F.zero := by
  exact ⟨sectionA F F.zero, ⟨sectionA_mem F _, jet_const F _, jet_const F _, jet_const F _⟩,
    Ne.symm F.zero_ne_one⟩

private theorem global_zero (α : K) (hα : α ≠ F.zero) (p : TriplePoly K)
    (hp : isGlobalSection F α p) : p.p1 = polyZero F ∧ p.p2 = polyZero F ∧ p.p3 = polyZero F := by
  letI := asRing F
  obtain ⟨⟨_, _, _, h12, h23, hL⟩, h1, h2, h3⟩ := hp
  simp only [h1 1 (by omega), h2 1 (by omega), h3 1 (by omega), fadd, fzero, zero_add] at hL
  have hz := fmul_eq_zero F hL hα
  have jet_zero : jet F F.zero F.zero = polyZero F := by
    funext n
    rcases n with (_ | _ | n) <;> rfl
  rw [const_eq_jet F h1, const_eq_jet F h2, const_eq_jet F h3, h12, h23, hz, jet_zero]
  exact ⟨rfl, rfl, rfl⟩

private theorem line_incidence (i j : Fin 3) (h : i ≠ j) (x y z : K) :
    (lineA F i x y z ∧ lineA F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero) ∧
    (lineB F i x y z ∧ lineB F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero) := by
  fin_cases i <;> fin_cases j <;> simp [lineA, lineB] at * <;> grind

end

end OMA.S_mo_134509

open OMA.S_mo_134509

theorem OMA.solution : type_of% @OMA.S_mo_134509.main := by
  refine ⟨?_, exponent_test, hilb_single, hilb_non, hilb_cop, hilb_diff, hilb_ne⟩
  intro K F
  exact ⟨bundle_add F, bundle_mul F,
    fun α i => ⟨bundle_lift F α i, branch_kernel F α i⟩,
    fun α => ⟨bundle_lift_value F α, bundle_value F α, point_kernel F α⟩,
    iso_eq F, global_exists F, global_zero F, line_incidence F⟩
