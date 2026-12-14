import OMAStatements.S_mo_163340
import Mathlib

open OMA.S_mo_163340
open Finset

namespace OMA.P_mo_163340

theorem sum_eq (m : Nat) (f : Nat → Int) :
    sumRange m f = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange, sum_range_succ, ih]

theorem step_hom {M : UrnMatrix} {d s : Nat} {P : BivarPoly}
    (hM : isBalanced M s) (hP : isHomog d P) : isHomog (d+s) (urnStep M P) := by
  obtain ⟨hx, hy⟩ := hM
  intro a b h
  unfold urnStep
  split_ifs with h₁ h₂
  all_goals
    first | rw [hP (a+1-M.αp1) (b-M.β) (by omega)] | skip
    first | rw [hP (a-M.γ) (b+1-M.δp1) (by omega)] | skip
    simp

def branch (q r p t : Nat) (P : BivarPoly) (a b : Nat) : Int :=
  if p ≤ a+q ∧ t ≤ b+r then
    (if q = 1 then (a+q-p : Nat) else (b+r-t : Nat)) * P (a+q-p) (b+r-t)
  else 0

theorem transfer (q r p t d s : Nat) (hqr : q+r=1) (hpt : p+t=s+1)
    (P : BivarPoly) (hP : isHomog d P) (w : Int → Int) :
    (∑ a ∈ range (d+s+1), w a * branch q r p t P a (d+s-a)) =
    ∑ i ∈ range (d+1), w ((i : Int)+p-q) *
      (if q = 1 then (i : Int) else ((d-i : Nat) : Int)) * P i (d-i) := by
  classical
  let A := fun a : Nat => p ≤ a+q ∧ t ≤ d+s-a+r ∧ q ≤ a+q-p ∧ r ≤ d+s-a+r-t
  let I := fun i : Nat => q ≤ i ∧ r ≤ d-i
  let f := fun a : Nat => w a * (if q = 1 then ((a+q-p : Nat) : Int)
    else ((d+s-a+r-t : Nat) : Int)) * P (a+q-p) (d+s-a+r-t)
  let g := fun i : Nat => w ((i : Int)+p-q) *
    (if q = 1 then (i : Int) else ((d-i : Nat) : Int)) * P i (d-i)
  calc
    _ = ∑ a ∈ (range (d+s+1)).filter A, f a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a ha
      simp only [mem_range] at ha
      by_cases h : p ≤ a+q ∧ t ≤ d+s-a+r
      · rw [branch, if_pos h]
        by_cases ha' : A a
        · rw [if_pos ha']
          simp only [f, mul_assoc]
          split <;> simp_all only [if_pos, if_neg]
        · rw [if_neg ha']
          have hz : a+q-p = 0 ∧ q = 1 ∨ d+s-a+r-t = 0 ∧ q = 0 := by
            simp only [A] at ha'
            omega
          rcases hz with ⟨hz, hq⟩ | ⟨hz, hq⟩
          · simp only [if_pos hq, hz, Nat.cast_zero, zero_mul, mul_zero]
          · simp only [if_neg (show q ≠ 1 by omega), hz, Nat.cast_zero, zero_mul, mul_zero]
      · have ha' : ¬ A a := by simp only [A]; tauto
        rw [branch, if_neg h, if_neg ha', mul_zero]
    _ = ∑ i ∈ (range (d+1)).filter I, g i := by
      refine sum_nbij' (fun a => a+q-p) (fun i => i+p-q) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_range, A, I] at *
        omega
      · intro i hi
        simp only [mem_filter, mem_range, A, I] at *
        omega
      · intro a ha
        simp only [mem_filter, mem_range, A] at ha
        omega
      · intro i hi
        simp only [mem_filter, mem_range, I] at hi
        omega
      · intro a ha
        simp only [mem_filter, mem_range, A] at ha
        have hi : d-(a+q-p) = d+s-a+r-t := by omega
        have hw : ((a+q-p : Nat) : Int)+p-q = a := by omega
        simp [f, g, hi, hw]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases h : I i
      · rw [if_pos h]
      · rw [if_neg h]
        have hz : i = 0 ∧ q = 1 ∨ d-i = 0 ∧ q = 0 := by
          simp only [I] at h
          omega
        rcases hz with ⟨hz, hq⟩ | ⟨hz, hq⟩ <;> simp [g, hz, hq]

theorem weighted_step {M : UrnMatrix} {s d : Nat} (P : BivarPoly)
    (hM : isBalanced M s) (hP : isHomog d P) (w : Int → Int) :
    (∑ a ∈ range (d+s+1), w a * urnStep M P a (d+s-a)) =
    ∑ i ∈ range (d+1), (w ((i : Int)+M.αp1-1)*i +
      w ((i : Int)+M.γ)*((d-i : Nat) : Int)) * P i (d-i) := by
  obtain ⟨hx, hy⟩ := hM
  change (∑ a ∈ range (d+s+1), w a *
    (branch 1 0 M.αp1 M.β P a (d+s-a) + branch 0 1 M.γ M.δp1 P a (d+s-a))) = _
  simp only [mul_add, sum_add_distrib]
  rw [transfer 1 0 _ _ _ _ (by decide) hx P hP, transfer 0 1 _ _ _ _ (by decide) hy P hP,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [if_pos rfl, Nat.cast_one, Nat.cast_zero, sub_zero, zero_ne_one, if_false, if_true]
  ring

theorem mass_step {M : UrnMatrix} {s d : Nat} (P : BivarPoly)
    (hM : isBalanced M s) (hP : isHomog d P) :
    totalMass (d+s) (urnStep M P) = (d : Int) * totalMass d P := by
  simp only [totalMass, sum_eq, mul_sum]
  convert weighted_step P hM hP (fun _ => 1) using 1
  · simp
  · apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    have e : (i : Int) + ((d-i : Nat) : Int) = d := by omega
    simp [e]

theorem moment_step {M : UrnMatrix} {s d : Nat} (P : BivarPoly)
    (hM : isBalanced M s) (hP : isHomog d P) :
    redMoment (d+s) (urnStep M P) =
      ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
        (M.γ : Int) * (d : Int) * totalMass d P := by
  simp only [redMoment, totalMass, sum_eq, mul_sum, ← sum_add_distrib]
  rw [show (∑ a ∈ range (d+s+1), (a : Int) * urnStep M P a (d+s-a)) = _ from
    weighted_step P hM hP id]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  have e : ((d-i : Nat) : Int) = (d : Int)-i := by omega
  simp only [id, e]
  ring

theorem initial (a b : Nat) (w : Int → Int) :
    (∑ i ∈ range (a+b+1), w i * initUrn a b i (a+b-i)) = w a := by
  rw [sum_eq_single a]
  · simp [initUrn]
  · intro i _ hi
    simp [initUrn, hi]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

theorem histories (M : UrnMatrix) (s a b n : Nat) (h : isBalanced M s) :
    isHomog (a+b+n*s) (urnHist M a b n) ∧
    totalMass (a+b+n*s) (urnHist M a b n) = risingStep (a+b) s n := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, add_zero, urnHist, risingStep]
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp only [initUrn, if_neg (show ¬ (i=a ∧ j=b) by omega)]
    · simpa [totalMass, sum_eq] using initial a b (fun _ => 1)
  | succ n ih =>
    rw [Nat.succ_mul, ← add_assoc, urnHist, risingStep, mass_step _ h ih.1, ih.2]
    exact ⟨step_hom h ih.1, rfl⟩

theorem below (a b n i j : Nat) (h : i<a ∨ j<b) :
    urnHist polyaUrn a b n i j = 0 := by
  induction n generalizing i j with
  | zero => simp [urnHist, initUrn, show ¬ (i=a ∧ j=b) by omega]
  | succ n ih =>
    have fold : ({αp1 := 2, β := 0, γ := 0, δp1 := 2} : UrnMatrix) = polyaUrn := rfl
    simp only [urnHist, urnStep, polyaUrn, Nat.sub_zero]
    simp only [fold, ih (i+1-2) j (by omega), ih i (j+1-2) (by omega), mul_zero, ite_self, add_zero]

theorem binom_cast (n k : Nat) : binom n k = (n.choose k : Int) := by
  induction n generalizing k <;> cases k <;>
    simp [binom, Nat.choose_succ_succ, *]

theorem polya (a b n k : Nat) (hk : k≤n) :
    urnHist polyaUrn a b n (a+k) (b+(n-k)) =
      binom n k * risingStep a 1 k * risingStep b 1 (n-k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    simp [urnHist, initUrn, binom, risingStep]
  | succ n ih =>
    have fold : ({αp1 := 2, β := 0, γ := 0, δp1 := 2} : UrnMatrix) = polyaUrn := rfl
    cases k with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero, urnHist, urnStep, polyaUrn, risingStep,
        binom, Nat.mul_one, Nat.zero_le, and_true, true_and]
      simp only [fold]
      have hb : b+(n+1)+1-2=b+n := by omega
      rw [if_pos (by omega : 2 ≤ b+(n+1)+1), hb]
      have hz : (if 2 ≤ a+1 then
          ((a+1-2 : Nat) : Int) * urnHist polyaUrn a b n (a+1-2) (b+(n+1)) else 0) = 0 := by
        split_ifs with h
        · rw [below _ _ _ _ _ (by omega), mul_zero]
        · rfl
      rw [hz, zero_add]
      simpa [binom, risingStep] using congrArg (fun x : Int => (↑(b+n) : Int)*x) (ih 0 (by omega))
    | succ k =>
      have hk' : k≤n := by omega
      simp only [urnHist, urnStep, polyaUrn, Nat.sub_zero, Nat.zero_le, and_true, true_and]
      simp only [fold]
      rw [if_pos (by omega : 2 ≤ a+(k+1)+1)]
      have ha : a+(k+1)+1-2=a+k := by omega
      rw [ha, show n+1-(k+1)=n-k by omega, ih k hk']
      by_cases h : k=n
      · subst k
        simp only [Nat.sub_self, Nat.add_zero, risingStep, Nat.mul_one, binom_cast,
          Nat.choose_self, Nat.cast_one, one_mul, mul_one]
        have hz : (if 2 ≤ b+1 then
            ((b+1-2 : Nat) : Int) * urnHist polyaUrn a b n (a+(n+1)) (b+1-2) else 0) = 0 := by
          split_ifs with h
          · rw [below _ _ _ _ _ (by omega), mul_zero]
          · rfl
        rw [hz, add_zero]
      · have hkn : k+1≤n := by omega
        have hb : b+(n-k)+1-2=b+(n-(k+1)) := by omega
        rw [if_pos (by omega : 2 ≤ b+(n-k)+1), hb, ih (k+1) hkn]
        have he : n-k=(n-(k+1))+1 := by omega
        simp only [he, binom, risingStep, Nat.mul_one]
        ring

theorem fact (n : Nat) : risingStep 1 1 n = (n.factorial : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [risingStep, ih, Nat.factorial_succ, Nat.cast_mul, Nat.mul_one, Nat.add_comm]

theorem ehrenfest (a b n : Nat) :
    let d := a+b
    let P := urnHist ehrenfestUrn a b n
    totalMass d P = (d : Int)^n ∧
      2 * redMoment d P - (d : Int)*totalMass d P =
        ((d : Int)-2)^n * (2*(a : Int)-(d : Int)) := by
  dsimp only
  have hbal : isBalanced ehrenfestUrn 0 := ⟨rfl, rfl⟩
  induction n with
  | zero =>
    have hm : totalMass (a+b) (initUrn a b) = 1 := by
      simpa [totalMass, sum_eq] using initial a b (fun _ => 1)
    have hr : redMoment (a+b) (initUrn a b) = a := by
      simpa [redMoment, sum_eq] using initial a b id
    simp [urnHist, hm, hr]
  | succ n ih =>
    have hh : isHomog (a+b) (urnHist ehrenfestUrn a b n) := by
      simpa using (histories _ _ a b n hbal).1
    have hm := mass_step _ hbal hh
    have hr := moment_step _ hbal hh
    simp only [Nat.add_zero] at hm hr
    simp only [show (ehrenfestUrn.αp1 : Int) = 0 from rfl,
      show (ehrenfestUrn.γ : Int) = 1 from rfl, one_mul] at hr
    simp only [urnHist, hm, hr, pow_succ]
    constructor
    · rw [ih.1, mul_comm]
    · linear_combination (((a+b : Nat) : Int)-2) * ih.2

end OMA.P_mo_163340

open OMA.P_mo_163340

theorem OMA.solution : type_of% @OMA.S_mo_163340.main := by
  refine ⟨histories, fun M s d P h hp => moment_step P h hp, polya, ?_, ehrenfest, ?_⟩
  · intro n k hk
    rw [polya _ _ _ _ hk, binom_cast, fact, fact, fact]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  · decide +kernel
