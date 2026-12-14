import OMAStatements.S_mo_384359
import Mathlib

open OMA.S_mo_384359
open Finset
open scoped BigOperators

namespace OMA.P_mo_384359

def S (n : ℕ) : Finset ℤ := (intRange n).toFinset

lemma memS (n : ℕ) (x : ℤ) : x ∈ S n ↔ -(n : ℤ) ≤ x ∧ x ≤ n := by
  simp only [S, List.mem_toFinset, intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(x + n).toNat, by omega, by omega⟩

lemma nodupR (n : ℕ) : (intRange n).Nodup := by
  apply List.Nodup.map
  · intro a b h
    change (a : ℤ) - n = (b : ℤ) - n at h
    omega
  · exact List.nodup_range

def C (d : ℤ) (w : ℤ → ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ (S n).filter (fun x => d * (x*x) = n), w x

lemma C_list (d : ℤ) (w : ℤ → ℤ) (n : ℕ) :
    C d w n = (((intRange n).filter (fun x => decide (d * (x*x) = n))).map w).sum := by
  unfold C
  rw [← List.sum_toFinset _ ((nodupR n).filter _)]
  congr 1
  ext x
  simp [S]

def one (_ : ℤ) : ℤ := 1
def evenW (x : ℤ) : ℤ := if x % 2 = 0 then 1 else 0
def oddW (x : ℤ) : ℤ := if x % 2 = 0 then 0 else 1
def signW (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

lemma countC (d : ℤ) (n : ℕ) :
    C d one n = (((intRange n).filter (fun x => decide (d * (x*x) = n))).length : ℤ) := by
  rw [C_list]
  generalize (intRange n).filter (fun x => decide (d * (x*x) = n)) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [one, ih, add_comm]

lemma bounded (n : ℕ) (x : ℤ) (h : x*x ≤ n) : x ∈ S n := by
  rw [memS]
  constructor <;> by_contra! hh
  · nlinarith [mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x-1 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x-1 by omega)]

lemma wide (d : ℤ) (hd : 1 ≤ d) (w : ℤ → ℤ) (n N : ℕ) (hn : n ≤ N) :
    C d w n = ∑ x ∈ S N, if d*(x*x) = n then w x else 0 := by
  unfold C
  rw [← sum_filter]
  apply sum_subset
  · intro x hx
    simp only [mem_filter, memS] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · intro x hx h
    simp only [mem_filter] at hx h
    have hb : x*x ≤ n := by nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (mul_self_nonneg x)]
    exact False.elim (h ⟨bounded n x hb, hx.2⟩)

def conv (f g : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ k ∈ range (N+1), f k * g (N-k)

lemma conv_comm (f g : ℕ → ℤ) (N : ℕ) : conv f g N = conv g f N := by
  unfold conv
  rw [← sum_range_reflect (fun k => g k * f (N-k)) (N+1)]
  apply sum_congr rfl
  intro k hk
  have : k ≤ N := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [show N-(N-k)=k by omega, mul_comm]

lemma conv_C (d : ℤ) (hd : 1 ≤ d) (w v : ℤ → ℤ) (N : ℕ) :
    conv (C d w) (C d v) N =
      ∑ p ∈ (S N ×ˢ S N).filter (fun p => d*(p.1*p.1+p.2*p.2) = N), w p.1 * v p.2 := by
  unfold conv
  calc
    _ = ∑ k ∈ range (N+1), ∑ x ∈ S N, ∑ y ∈ S N,
      if d*(x*x) = k ∧ d*(y*y) = (N-k : ℕ) then w x * v y else 0 := by
        apply sum_congr rfl
        intro k hk
        have hk1 := mem_range.mp hk
        rw [wide d hd w k N (by omega : k ≤ N), wide d hd v (N-k) N (Nat.sub_le ..), sum_mul]
        apply sum_congr rfl
        intro x hx
        rw [mul_sum]
        apply sum_congr rfl
        intro y hy
        split_ifs <;> simp_all
    _ = ∑ x ∈ S N, ∑ y ∈ S N, ∑ k ∈ range (N+1),
      if d*(x*x) = k ∧ d*(y*y) = (N-k : ℕ) then w x * v y else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
    _ = _ := by
      rw [sum_filter, sum_product]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      by_cases h : d*(x*x+y*y) = N
      · have hx0 : 0 ≤ d*(x*x) := mul_nonneg (by omega) (mul_self_nonneg x)
        have hy0 : 0 ≤ d*(y*y) := mul_nonneg (by omega) (mul_self_nonneg y)
        have hh : d*(x*x)+d*(y*y) = N := by linarith
        rw [if_pos h, sum_eq_single (d*(x*x)).toNat]
        · rw [if_pos]
          constructor <;> omega
        · intro k hk hne
          rw [if_neg]
          omega
        · intro hn
          exfalso
          apply hn
          exact mem_range.mpr (by omega)
      · rw [if_neg h]
        apply sum_eq_zero
        intro k hk
        rw [if_neg]
        intro hh
        have := mem_range.mp hk
        apply h
        push_cast at hh
        have : ((N-k : ℕ) : ℤ) = (N:ℤ)-k := by omega
        rw [this] at hh
        linarith [hh.1, hh.2]

lemma splitC (n : ℕ) :
    C 1 one n = C 1 evenW n + C 1 oddW n ∧
    C 1 signW n = C 1 evenW n - C 1 oddW n := by
  unfold C
  rw [← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro x hx <;>
    simp [one, evenW, oddW, signW] <;> split_ifs <;> decide

lemma evenC (n : ℕ) : C 4 one n = C 1 evenW n := by
  unfold C
  let T := ((S n).filter (fun x : ℤ => 1 * (x*x) = n)).filter (fun x => x % 2 = 0)
  have hT : (∑ x ∈ T, one x) = ∑ x ∈ (S n).filter (fun x : ℤ => 1 * (x*x) = n), evenW x := by
    simp [T, sum_filter, one, evenW]
  rw [← hT]
  apply sum_nbij' (fun x => 2*x) (fun x => x/2)
  · intro x hx
    simp only [T, mem_filter, memS] at hx ⊢
    refine ⟨⟨?_, by nlinarith [hx.2]⟩, by omega⟩
    rw [← memS]
    apply bounded
    nlinarith [hx.2]
  · intro x hx
    simp only [T, mem_filter, memS] at hx ⊢
    have hx0 : 2*(x/2) = x := by omega
    have hh : 4*(x/2*(x/2)) = n := by nlinarith [hx.1.2, congrArg (fun z : ℤ => z*z) hx0]
    refine ⟨?_, hh⟩
    exact (memS _ _).mp (bounded n _ (by nlinarith [mul_self_nonneg (x/2)]))
  · intro x hx
    omega
  · intro x hx
    simp only [T, mem_filter] at hx
    omega
  · intros
    rfl

def Q (d : ℤ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (S N ×ˢ S N).filter (fun p => d*(p.1*p.1+p.2*p.2) = N)

lemma memQ (d : ℤ) (hd : 1 ≤ d) (N : ℕ) (p : ℤ × ℤ) :
    p ∈ Q d N ↔ d*(p.1*p.1+p.2*p.2) = N := by
  simp only [Q, mem_filter, mem_product]
  refine ⟨fun h => h.2, fun h => ⟨⟨bounded N _ ?_, bounded N _ ?_⟩, h⟩⟩
  all_goals
    nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2,
      mul_nonneg (show 0 ≤ d-1 by omega) (add_nonneg (mul_self_nonneg p.1) (mul_self_nonneg p.2))]

def wt (t : ℤ) (x : ℤ) : ℤ := if x % 2 = 0 then 1 else t

lemma pairId (N : ℕ) (t : ℤ) (ht : t*t=1) :
    conv (C 2 (wt t)) (C 2 (wt t)) N =
      conv (C 1 evenW) (C 1 evenW) N + t * conv (C 1 oddW) (C 1 oddW) N := by
  simp only [conv_C _ (by decide : (1:ℤ) ≤ 2), conv_C _ (by decide : (1:ℤ) ≤ 1)]
  change (∑ p ∈ Q 2 N, _) = (∑ p ∈ Q 1 N, _) + t * ∑ p ∈ Q 1 N, _
  rw [mul_sum, ← sum_add_distrib]
  let T := (Q 1 N).filter (fun p => p.1 % 2 = p.2 % 2)
  have hT : (∑ p ∈ T, wt t p.1) = ∑ p ∈ Q 1 N, (evenW p.1 * evenW p.2 + t * (oddW p.1 * oddW p.2)) := by
    simp only [T, sum_filter]
    apply sum_congr rfl
    intro p hp
    unfold wt evenW oddW
    split_ifs <;> simp_all <;> omega
  rw [← hT]
  apply sum_nbij' (fun p => (p.1+p.2,p.1-p.2)) (fun p => ((p.1+p.2)/2,(p.1-p.2)/2))
  · intro p hp
    simp only [T, mem_filter, memQ _ (by decide : (1:ℤ) ≤ 1), memQ _ (by decide : (1:ℤ) ≤ 2)] at *
    exact ⟨by nlinarith, by omega⟩
  · intro p hp
    simp only [T, mem_filter, memQ _ (by decide : (1:ℤ) ≤ 1), memQ _ (by decide : (1:ℤ) ≤ 2)] at *
    have h1 : 2*((p.1+p.2)/2) = p.1+p.2 := by omega
    have h2 : 2*((p.1-p.2)/2) = p.1-p.2 := by omega
    nlinarith [congrArg (fun x : ℤ => x*x) h1, congrArg (fun x : ℤ => x*x) h2]
  · intro p hp
    ext <;> dsimp <;> omega
  · intro p hp
    simp only [T, mem_filter] at hp
    ext <;> dsimp <;> omega
  · intro p hp
    dsimp
    unfold wt
    split_ifs <;> simp_all <;> omega

lemma coeffs (k : ℕ) :
    thetaHalfCoeff k = C 1 evenW k + C 1 oddW k ∧
    thetaHalfShiftCoeff k = C 1 evenW k - C 1 oddW k ∧
    thetaDoubleCoeff k = C 1 evenW k ∧
    thetaCoeff k = C 2 (wt 1) k ∧
    thetaShiftCoeff k = C 2 (wt (-1)) k := by
  have h := splitC k
  have ht : wt 1 = one := by funext x; simp [wt, one]
  have hs : wt (-1) = signW := rfl
  rw [ht, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.1, countC]; simp [thetaHalfCoeff]
  · rw [← h.2, C_list]; simp only [thetaHalfShiftCoeff, one_mul]; rfl
  · rw [← evenC, countC]; rfl
  · rw [countC]; rfl
  · rw [C_list]; rfl

lemma halfD (k : ℕ) : (thetaHalfCoeff k - thetaHalfShiftCoeff k) / 2 = C 1 oddW k := by
  rw [(coeffs k).1, (coeffs k).2.1]
  omega

lemma geq (a b : GaussInt) (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

lemma gaussSum (N : ℕ) (f : ℕ → GaussInt) :
    (sumGaussInt N f).re = ∑ k ∈ range (N+1), (f k).re ∧
    (sumGaussInt N f).im = ∑ k ∈ range (N+1), (f k).im := by
  induction N with
  | zero => simp [sumGaussInt]
  | succ n ih => simp [sumGaussInt, GaussInt.add, sum_range_succ, ih.1, ih.2]

lemma cauchy (f g : ℕ → GaussInt) (N : ℕ) :
    (cauchyMul f g N).re = conv (fun k => (f k).re) (fun k => (g k).re) N -
      conv (fun k => (f k).im) (fun k => (g k).im) N ∧
    (cauchyMul f g N).im = conv (fun k => (f k).re) (fun k => (g k).im) N +
      conv (fun k => (f k).im) (fun k => (g k).re) N := by
  unfold cauchyMul conv
  rw [(gaussSum _ _).1, (gaussSum _ _).2]
  simp [GaussInt.mul, sum_sub_distrib, sum_add_distrib]

lemma expand (f g : ℕ → ℤ) (N : ℕ) :
    conv (fun k => f k + g k) (fun k => f k - g k) N = conv f f N - conv g g N := by
  unfold conv
  simp only [add_mul, mul_sub, sum_sub_distrib, sum_add_distrib]
  have h := conv_comm f g N
  unfold conv at h
  linarith

end OMA.P_mo_384359

open OMA.P_mo_384359

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_384359.main := by
  have hr : ∀ k, (GPlus k).re = C 1 evenW k := fun k => (coeffs k).2.2.1
  have hr' : ∀ k, (GMinus k).re = C 1 evenW k := hr
  have hi : ∀ k, (GPlus k).im = C 1 oddW k := halfD
  have hi' : ∀ k, (GMinus k).im = -(C 1 oddW k) := fun k => congrArg Neg.neg (halfD k)
  have H := fun k => coeffs k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [halfD, (H k).1, (H k).2.1]
    ring
  · intro N
    cases h : cauchyMul GPlus GMinus N with
    | mk r i =>
      cases j : cauchyMul thetaSeries thetaSeries N with
      | mk r' i' =>
        have h1 := cauchy GPlus GMinus N
        have h2 := cauchy thetaSeries thetaSeries N
        simp [h, hr, hr', hi, hi', conv, mul_neg, sum_neg_distrib] at h1
        simp [j, thetaSeries, GaussInt.ofInt, (H _).2.2.2.1, conv] at h2
        have hp := pairId N 1 (by decide)
        have hc := conv_comm (C 1 evenW) (C 1 oddW) N
        simp [conv] at hp hc
        congr <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro N
    apply geq <;> simp [GaussInt.add, GaussInt.smul, (cauchy _ _ _).1, (cauchy _ _ _).2,
      hr, hr', hi, hi', thetaShiftSeries, GaussInt.ofInt, (H _).2.2.2.2, conv, sum_neg_distrib]
    all_goals
      have hp := pairId N (-1) (by decide)
      simp [conv] at hp
      linarith
  · intro N
    apply geq <;> simp [thetaHalfSeries, thetaHalfShiftSeries, thetaShiftSeries, GaussInt.ofInt,
      (cauchy _ _ _).1, (cauchy _ _ _).2, (H _).1, (H _).2.1, (H _).2.2.2.2,
      expand, pairId _ (-1) (by decide), conv]
    have h1 := expand (C 1 evenW) (C 1 oddW) N
    have h2 := pairId N (-1) (by decide)
    simp [conv] at h1 h2
    linarith
  · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h' := congrFun h 1 <;> revert h' <;> decide
