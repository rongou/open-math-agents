import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
One of the exact valuation-15 cofactor classifications below 10^21.
The compressed search data are untrusted and every chunk is checked by
the kernel against the independently proved search calculus.

Research by Maurizio Parton with Codex. The preceding valuation-16
proof and #179416 supply the certificate calculus. The coordinate
and divisor-sum helpers come from #15985, and the structural and
repeated-prime inputs from #97491 and #149992. The valuation split
began with #170337.
-/

namespace OddHighExponent

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem


end OddHighExponent

namespace OddHighExponent

open Finset

def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

end OddHighExponent


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddHighExponent.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddValuation15
open OddHighExponent Finset

def Window (n s : ℕ) : Prop :=
  0<n ∧ n<69691719376257 ∧ 57395628*n<43046720*s ∧ 14348906*s<19131876*n

def exceptionCofactors : Finset ℕ :=
  {539076367315, 3111667858805, 3406364020015, 5819460886235, 5984127273305, 7112622754655, 8022372523055, 8483373904655, 10662316553185, 11106908029195, 15187789011835, 17273429145155, 21488361385535, 35739877428385, 36375043886155, 37586017270285, 38872368402265, 40143464298835, 40395455957065, 40981092141895, 45656577029155, 53480050713445, 56190141603805, 66992595416945, 67026619080905}

/-- A cofactor in the necessary window outside the three certified exceptions. -/
def Admissible (n s : ℕ) : Prop := Window n s ∧ n ∉ exceptionCofactors

theorem admissible_bounds {n s : ℕ} (h : Admissible n s) :
    (57395628:ℚ)/43046720 < (s:ℚ)/n ∧ (s:ℚ)/n < (19131876:ℚ)/14348906 := by
  have h := h.1
  have np : (0:ℚ)<n := by exact_mod_cast h.1
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) np]
    exact_mod_cast (by simpa [Nat.mul_comm] using h.2.2.1 : 57395628*n < s*43046720)
  · rw [div_lt_div_iff₀ np (by norm_num)]
    exact_mod_cast (by simpa [Nat.mul_comm] using h.2.2.2 : s*14348906 < 19131876*n)

inductive State where
  | search (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

def State.Closed : State → Prop
  | .search n s p r => ∀ xs, 1<p → TailFits p xs → xs.length=r → LastRepeated xs →
      ¬Admissible (n*number xs) (s*divisorSum xs)
  | .power n s p e r => ∀ a xs, 1<p → e≤a → TailFits (p+2) xs → xs.length=r →
      LastRepeated ((p,a)::xs) → ¬Admissible (n*p^a*number xs) (s*powerSum p a*divisorSum xs)

theorem prefix_ratio (n s : ℕ) (xs : Coordinates) :
    (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem power_ratio (n s p a : ℕ) (xs : Coordinates) :
    (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) =
      (s:ℚ)/n * index p a * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  simp only [index,Nat.cast_mul,Nat.cast_pow,div_mul_div_comm]

theorem ratio_high {n s : ℕ} (hn : 0<n) (h : 19131876*n ≤ 14348906*s) :
    (19131876:ℚ)/14348906 ≤ (s:ℚ)/n := by
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hn)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h : 19131876*n ≤ s*14348906)

theorem ratio_low {n s : ℕ} (hn : 0<n) (h : 43046720*s≤57395628*n) :
    (s:ℚ)/n ≤ (57395628:ℚ)/43046720 := by
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h : s*43046720 ≤ 57395628*n)

theorem close_search_size {n s p r : ℕ} (h : 69691719376257≤n*tailMinimum p r) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have bound := Nat.mul_le_mul_left n (tailMinimum_le_number ht hl)
  rw [hr] at bound
  exact ha.1.2.1.not_ge (h.trans bound)

theorem close_power_size {n s p e r : ℕ} (h : 69691719376257≤n*p^e*tailMinimum (p+2) r) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have hl' : LastRepeated xs := by cases xs <;> simp_all [LastRepeated]
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (show 0<p by omega) he)) (tailMinimum_le_number ht hl')
  rw [hr] at bound
  exact ha.1.2.1.not_ge (h.trans bound)

theorem close_search_high {n s p r : ℕ} (h : 19131876*n≤14348906*s) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right ha.1.1
  have one := coordinate_one_le (fun x hx => (tail_primes ht x hx).pos)
  have bound : (s:ℚ)/n ≤ (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) := by
    rw [prefix_ratio]
    simpa using mul_le_mul_of_nonneg_left one (show 0≤(s:ℚ)/n by positivity)
  exact (admissible_bounds ha).2.not_ge ((ratio_high np h).trans bound)

theorem close_power_high {n s p e r : ℕ}
    (h : 19131876*(n*p^e)≤14348906*(s*powerSum p e)) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha.1.1)
  have one := coordinate_one_le (fun x hx => (tail_primes ht x hx).pos)
  have npp : 0<n*p^e := Nat.mul_pos np (pow_pos (by omega) _)
  have hhigh := ratio_high npp h
  have bound : (s*powerSum p e:ℕ)/((n*p^e:ℕ):ℚ) ≤
      (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) := by
    rw [power_ratio]
    push_cast
    change (s:ℚ)*powerSum p e / ((n:ℚ)*(p:ℚ)^e) ≤ _
    rw [←div_mul_div_comm]
    change (s:ℚ)/n*index p e ≤ _
    have m := mul_le_mul_of_nonneg_left (index_mono_exponent (by omega : 0<p) he)
      (show 0≤(s:ℚ)/n by positivity)
    have htail : (s:ℚ)/n*index p a ≤ (s:ℚ)/n*index p a*(xs.map fun x => index x.1 x.2).prod := by
      simpa using (mul_le_mul_of_nonneg_left one (mul_nonneg (show 0≤(s:ℚ)/n by positivity) (index_nonneg p a)))
    exact m.trans htail
  exact (admissible_bounds ha).2.not_ge (hhigh.trans bound)

theorem close_search_low {n s p r : ℕ} (h : 43046720*(s*tailNum p r)≤57395628*(n*tailDen p r)) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right ha.1.1
  have dp : 0<n*tailDen p r := Nat.mul_pos np (tailDen_pos hp r)
  have low := ratio_low dp h
  have bound : (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) ≤
      (s*tailNum p r:ℕ)/((n*tailDen p r:ℕ):ℚ) := by
    rw [prefix_ratio]
    have tail := tail_prod_upper hp ht
    rw [hr,tailUpper_eq hp] at tail
    simpa only [div_mul_div_comm,Nat.cast_mul] using
      mul_le_mul_of_nonneg_left tail (show 0≤(s:ℚ)/n by positivity)
  exact (admissible_bounds ha).1.not_ge (bound.trans low)

theorem close_power_low {n s p e r : ℕ}
    (h : 43046720*(s*p*tailNum (p+2) r)≤57395628*(n*(p-1)*tailDen (p+2) r)) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha.1.1)
  have dp : 0<n*(p-1)*tailDen (p+2) r :=
    Nat.mul_pos (Nat.mul_pos np (by omega)) (tailDen_pos (by omega) r)
  have low := ratio_low dp h
  have bound : (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) ≤
      (s*p*tailNum (p+2) r:ℕ)/((n*(p-1)*tailDen (p+2) r:ℕ):ℚ) := by
    rw [power_ratio]
    have tail := tail_prod_upper (show 1<p+2 by omega) ht
    rw [hr] at tail
    have m := mul_le_mul (index_le_limitingIndex (e:=a) hp) tail
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)
    have full := mul_le_mul_of_nonneg_left m (show 0≤(s:ℚ)/n by positivity)
    rw [tailUpper_eq (by omega)] at full
    simpa only [limitingIndex,mul_assoc,div_mul_div_comm,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤p),Nat.cast_one] using full
  exact (admissible_bounds ha).1.not_ge (bound.trans low)

theorem close_power_split {n s p e r : ℕ}
    (fix : (State.search (n*p^e) (s*powerSum p e) (p+2) r).Closed)
    (more : (State.power n s p (e+1) r).Closed) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  by_cases eq : e=a
  · subst a
    have hl' : LastRepeated xs := by cases xs <;> simp_all [LastRepeated]
    exact fix xs (by omega) ht hr hl' ha
  · exact more a xs hp (by omega) ht hr hl ha

theorem close_search_split {n s p r : ℕ} (po : Odd p)
    (skip : (State.search n s (p+2) (r+1)).Closed)
    (take : p.Prime → (State.power n s p (if r=0 then 2 else 1) r).Closed) :
    (State.search n s p (r+1)).Closed := by
  intro xs hp ht hr hl ha
  cases xs with
  | nil => simp at hr
  | cons x xs =>
    rcases x with ⟨q,a⟩
    obtain ⟨hpq,hq,hprime,ho,he,hrest⟩ := ht
    have hr' : xs.length=r := by simpa using hr
    by_cases eq : q=p
    · subst q
      have emin : (if r=0 then 2 else 1)≤a := by
        split
        next h => have : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hr'.trans h); simpa [this,LastRepeated] using hl
        next _ => omega
      have closed := take hprime a xs hp emin hrest hr' hl
      apply closed
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ha
    · have next : p+2≤q := by
        obtain ⟨u,hu⟩ := po
        obtain ⟨v,hv⟩ := ho
        omega
      exact skip ((q,a)::xs) (by omega) ⟨next,hq,hprime,ho,he,hrest⟩ hr hl ha

theorem close_search_jump {n s p r B : ℕ} (po : Odd B) (_pb : p≤B)
    (bound : 19131876*(n*B^(if r=0 then 2 else 1)) ≤
      14348906*(s*powerSum B (if r=0 then 2 else 1)))
    (after : (State.search n s (B+2) (r+1)).Closed) :
    (State.search n s p (r+1)).Closed := by
  intro xs hp ht hr hl ha
  cases xs with
  | nil => simp at hr
  | cons x xs =>
    rcases x with ⟨q,a⟩
    obtain ⟨hpq,hq,hprime,ho,he,hrest⟩ := ht
    have hr' : xs.length=r := by simpa using hr
    by_cases small : q≤B
    · have emin : (if r=0 then 2 else 1)≤a := by
        split
        next h => have : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hr'.trans h); simpa [this,LastRepeated] using hl
        next _ => omega
      have ha' : Admissible (n*q^a*number xs) (s*powerSum q a*divisorSum xs) := by
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ha
      have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha'.1.1)
      have bp : 0<B := by omega
      have high := ratio_high (Nat.mul_pos np (pow_pos bp _)) bound
      have mono := (index_antitone_base hprime.pos small (e:=if r=0 then 2 else 1)).trans
        (index_mono_exponent hprime.pos emin)
      have one := coordinate_one_le (fun x hx => (tail_primes hrest x hx).pos)
      have lower : (s*powerSum B (if r=0 then 2 else 1):ℕ)/((n*B^(if r=0 then 2 else 1):ℕ):ℚ) ≤
          (s*powerSum q a*divisorSum xs:ℕ)/((n*q^a*number xs:ℕ):ℚ) := by
        rw [power_ratio]
        push_cast
        rw [←div_mul_div_comm]
        change (s:ℚ)/n*index B (if r=0 then 2 else 1) ≤ _
        have m := mul_le_mul_of_nonneg_left mono (show 0≤(s:ℚ)/n by positivity)
        have t : (s:ℚ)/n*index q a ≤ (s:ℚ)/n*index q a*(xs.map fun x => index x.1 x.2).prod := by
          simpa using (mul_le_mul_of_nonneg_left one (mul_nonneg (show 0≤(s:ℚ)/n by positivity) (index_nonneg q a)))
        exact m.trans t
      exact (admissible_bounds ha').2.not_ge (high.trans lower)
    · have next : B+2≤q := by
        obtain ⟨u,hu⟩ := po
        obtain ⟨v,hv⟩ := ho
        omega
      exact after ((q,a)::xs) (by omega) ⟨next,hq,hprime,ho,he,hrest⟩ hr hl ha

/-- A terminal factorization at an exceptional cofactor is not rejected. -/
theorem close_search_exception {n s p r : ℕ} (hr : r=0)
    (hn : n ∈ exceptionCofactors) : (State.search n s p r).Closed := by
  intro xs _hp _ht hlen _hl ha
  have hx : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hlen.trans hr)
  subst xs
  exact ha.2 (by simpa [number] using hn)

inductive Certificate where
  | done
  | exponent (fixed higher : Certificate)
  | prime (skip take : Certificate)
  | jump (bound : ℕ) (rest : Certificate)
  | solved (index : ℕ)

def checkBounds : State → Bool
  | .search n s p r =>
      decide (69691719376257≤n*tailMinimum p r) ||
      decide (19131876*n≤14348906*s) ||
      decide (43046720*(s*tailNum p r)≤57395628*(n*tailDen p r)) ||
      decide (r=0 ∧ n ∈ exceptionCofactors)
  | .power n s p e r =>
      decide (69691719376257≤n*p^e*tailMinimum (p+2) r) ||
      decide (19131876*(n*p^e)≤14348906*(s*powerSum p e)) ||
      decide (43046720*(s*p*tailNum (p+2) r)≤57395628*(n*(p-1)*tailDen (p+2) r))

/-- A transparent square-root bounded primality test for kernel certificates. -/
def primeSqrt (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ m ≤ Nat.sqrt n, 2 ≤ m → ¬ m ∣ n)

theorem primeSqrt_iff (n : ℕ) : primeSqrt n = true ↔ n.Prime := by
  rw [primeSqrt, decide_eq_true_eq, Nat.prime_def_le_sqrt]
  constructor
  · intro h
    exact ⟨h.1, fun m lo hi => h.2 m hi lo⟩
  · intro h
    exact ⟨h.1, fun m hi lo => h.2 m lo hi⟩

/-- All states available to a certificate chunk have already been closed. -/
private def KnownClosed : List State → Prop
  | [] => True
  | head :: tail => head.Closed ∧ KnownClosed tail

private theorem closed_at {states : List State} (known : KnownClosed states)
    {index : ℕ} {st : State} (matchState : states[index]? = some st) : st.Closed := by
  induction states generalizing index with
  | nil => simp at matchState
  | cons head tail ih =>
    cases index with
    | zero =>
      have equal : head = st := by simpa using matchState
      exact equal ▸ known.1
    | succ next =>
      exact ih (index := next) known.2 (by simpa using matchState)

def checkCertificate (available : List State) : State → Certificate → Bool
  | st, .done => checkBounds st
  | st, .solved index => decide (available[index]? = some st)
  | .power n s p e r, .exponent fixed higher =>
      checkCertificate available (.search (n*p^e) (s*powerSum p e) (p+2) r) fixed &&
      checkCertificate available (.power n s p (e+1) r) higher
  | .search n s p (r+1), .prime skip take =>
      decide (Odd p) && checkCertificate available (.search n s (p+2) (r+1)) skip &&
      (if primeSqrt p = true then checkCertificate available (.power n s p (if r=0 then 2 else 1) r) take else true)
  | .search n s p (r+1), .jump B rest =>
      decide (Odd B) && decide (p≤B) &&
      decide (19131876*(n*B^(if r=0 then 2 else 1)) ≤
        14348906*(s*powerSum B (if r=0 then 2 else 1))) &&
      checkCertificate available (.search n s (B+2) (r+1)) rest
  | _, _ => false

theorem checkBounds_sound {st : State} (h : checkBounds st = true) : st.Closed := by
  cases st with
  | search n s p r =>
    simp only [checkBounds,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with ((h|h)|h)|h
    · exact close_search_size h
    · exact close_search_high h
    · exact close_search_low h
    · exact close_search_exception h.1 h.2
  | power n s p e r =>
    simp only [checkBounds,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · exact close_power_size h
    · exact close_power_high h
    · exact close_power_low h

theorem checkCertificate_sound (cert : Certificate) (st : State) (available : List State)
    (known : KnownClosed available) (h : checkCertificate available st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact checkBounds_sound h
  | solved index =>
    simp only [checkCertificate,decide_eq_true_eq] at h
    exact closed_at known h
  | exponent fixed higher ih₁ ih₂ =>
    cases st with
    | search n s p r => simp [checkCertificate] at h
    | power n s p e r =>
      simp only [checkCertificate,Bool.and_eq_true] at h
      exact close_power_split (ih₁ _ h.1) (ih₂ _ h.2)
  | prime skip take ih₁ ih₂ =>
    cases st with
    | power n s p e r => simp [checkCertificate] at h
    | search n s p r =>
      cases r with
      | zero => simp [checkCertificate] at h
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
        apply close_search_split h.1.1 (ih₁ _ h.1.2)
        intro pp
        exact ih₂ _ (by simpa only [if_pos ((primeSqrt_iff p).mpr pp)] using h.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [checkCertificate] at h
    | search n s p r =>
      cases r with
      | zero => simp [checkCertificate] at h
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
        exact close_search_jump h.1.1.1 h.1.1.2 h.1.2 (ih _ h.2)

end OddValuation15



namespace OddHighExponent
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddHighExponent

namespace OddHighExponent
open Finset
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddHighExponent

namespace OddHighExponent
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

end OddHighExponent


namespace OddValuation15
/-- Gamma-coded positive integer and the unused high bits. -/
def readPositive : ℕ → ℕ → ℕ × ℕ
  | 0, code => (1, code)
  | fuel+1, code =>
      if code % 2 = 0 then (1, code / 2)
      else
        let result := readPositive fuel (code / 2)
        (2 * result.1 + result.2 % 2, result.2 / 2)

/-- Prefix decoding is untrusted data preparation: the existing logical
certificate checker verifies the resulting tree independently. -/
def decodeAux : ℕ → ℕ → Certificate × ℕ
  | 0, code => (.done, code)
  | fuel+1, code =>
      if code % 2 = 0 then (.done, code / 2)
      else if code / 2 % 2 = 0 then
        let left := decodeAux fuel (code / 4)
        let right := decodeAux fuel left.2
        (.prime left.1 right.1, right.2)
      else if code / 4 % 2 = 0 then
        let left := decodeAux fuel (code / 8)
        let right := decodeAux fuel left.2
        (.exponent left.1 right.1, right.2)
      else if code / 8 % 2 = 0 then
        let bound := readPositive fuel (code / 16)
        let rest := decodeAux fuel bound.2
        (.jump bound.1 rest.1, rest.2)
      else
        let index := readPositive fuel (code / 16)
        (.solved (index.1 - 1), index.2)

def decode (fuel code : ℕ) : Certificate × ℕ :=
  decodeAux fuel code
end OddValuation15



namespace OddValuation15
private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xfeec,2), (0xaaaaaaaa,4), (0xfdd8,2), (0xff76,2), (0xfbb0,2), (0x7f76,2), (0x7fbb,2), (0xfbb1,2), (0xfdd9,2), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x3fbb,2), (0xf761,2)],
  #[(0xf760,2), (0xbfdd,2), (0xffbb,2), (0x3fdd,2), (0xf762,2), (0xfbb2,2), (0xeec0,2), (0x7fdd,2), (0xf763,2), (0x1fdd,2), (0xbfbb,2), (0x7eec,2), (0xeec2,2), (0xeec3,2), (0x9fdd,2), (0xfbb3,2)],
  #[(0xeec5,2), (0xbf76,2), (0x555555,3), (0xf765,2), (0xaaaaaa,3), (0x5fdd,2), (0xeec6,2), (0xeec1,2), (0xdfbb,2), (0xeeca,2), (0xeec4,2), (0xf764,2), (0xeec7,2), (0xf766,2), (0xf767,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16)],
  #[(0xdfdd,2), (0x3f76,2), (0xfeed,2), (0x55555555555555555555555555555555,16), (0x5555555555,5), (0xfdda,2), (0xffdd,2), (0xaaaaaaaaaa,5), (0x555555555555,6), (0xaaaaaaaaaaaa,6), (0x5fbb,2), (0xfddb,2), (0x6fdd,2), (0xefdd,2), (0xeecd,2), (0xeece,2)],
  #[(0x9fbb,2), (0xeecc,2), (0xeecf,2), (0xeec8,2), (0xaaaaaaaaaaaaaa,7), (0xff7601,3), (0x55555555555555,7), (0xeecb,2), (0x7eed,2), (0xeec9,2), (0xfbb5,2), (0xfeec02,3), (0xafdd,2), (0x1fbb,2), (0x7f7601,3), (0x5feec0,3)],
  #[(0xfbb7,2), (0x555555555555555555,9), (0x2aaa,2), (0xffbb0,3), (0x7fbb02,3), (0xfbb4,2), (0xfeec03,3), (0x2aaaaa,3), (0x7fbb00,3), (0x5556,2), (0x5feec2,3), (0xfbb6,2), (0xaff761,3), (0x1ff760,3), (0xaaaaaaaaaaaaaaaaab,9), (0x2fdd,2)],
  #[(0x5558,2), (0xbfdd81,3), (0xbfdd80,3), (0xff7605,3), (0x55555555555555555555,10), (0x97fbb0,3), (0x7fdd81,3), (0xff7607,3), (0x3feec0,3), (0x3feec2,3), (0xaab0,2), (0x7fdd8,3), (0xfeec2a,3), (0xaff760,3), (0x8ffbb0,3), (0x2ff761,3)],
  #[(0x7fbb03,3), (0x3fdd80,3), (0x1ff761,3), (0xff7606,3), (0x87fbb0,3), (0x17fbb0,3), (0x8fdd,2), (0xcfdd,2), (0xd7fbb0,3), (0x7fbb0a,3), (0xdfeec0,3), (0x3fbb15,3), (0x3fbb00,3), (0xbfdd86,3), (0xff7604,3), (0xaaab,2)],
  #[(0x1feec0,3), (0x37fbb0,3), (0xfdd805,3), (0x3fdd85,3), (0x2bfdd8,3), (0x3feec3,3), (0x7fbb0f,3), (0x9feec0,3), (0x3feec1,3), (0xff7615,3), (0x57fbb0,3), (0x87fdd8,3), (0x3fdd86,3), (0x3fdd81,3), (0x8ff761,3), (0x5feec3,3)],
  #[(0x3feec,3), (0x2ff760,3), (0x555558,3), (0xff7616,3), (0xe7fbb0,3), (0x7fdd80,3), (0xcffbb0,3), (0xbfdd85,3), (0x555556,3), (0x4fdd,2), (0xff761,3), (0x7fbb0d,3), (0xbfdd87,3), (0xabfdd8,3), (0x7fbb0c,3), (0x7fbb0b,3)],
  #[(0x4bfdd8,3), (0x7fbb09,3), (0x4ffbb0,3), (0x1ffbb0,3), (0x2aaaaaaa,4), (0x1feec2,3), (0xdfeec3,3), (0x787f76,3), (0xf768,2), (0xc7fdd8,3), (0x55555558,4), (0xaaaab0,3), (0x3fdd8a,3), (0xfeec0a,3), (0xaaac,2), (0x5555555555555555555555,11)],
  #[(0x7fbb08,3), (0x77fbb0,3), (0x7fbb0e,3), (0xbfdd84,3), (0x55555556,4), (0xf76f,2), (0xf76e,2), (0xcbfdd8,3), (0xf76a,2), (0x6ff761,3), (0x7fbb15,3), (0x1fdd80,3), (0xfeec5,3), (0x4ff761,3), (0xc7fbb0,3), (0x8bfdd8,3)],
  #[(0x7f7615,3), (0xbfdd8,3), (0xff761e,3), (0x9ff761,3), (0xf76b,2), (0xab01,2), (0xfdd,2), (0x1feec3,3), (0xff761f,3), (0x6bfdd8,3), (0x87f762,3), (0x47fbb0,3), (0x3fdd87,3), (0xff7611,3), (0x9ff760,3), (0x9bfdd8,3)],
  #[(0xf769,2), (0xfeec05,3), (0x1bfdd8,3), (0x9feec2,3), (0xff761b,3), (0x7fdd85,3), (0x7fdd86,3), (0xfdd815,3), (0xff761a,3), (0x2aaaaaaaaa,5), (0x3fdd84,3), (0xeff760,3), (0x47fdd8,3), (0xebfdd8,3), (0x6ff760,3), (0x5560,2)],
  #[(0x7fbb0,3), (0xf76c,2), (0x7fdd84,3), (0xff7618,3), (0x67fdd8,3), (0xff7603,3), (0xfeec08,3), (0x7fdd87,3), (0xff7619,3), (0x1ff762,3), (0x43fbb1,3), (0x3c3fbb,3), (0x447f76,3), (0x1fdd8a,3), (0x7f7605,3), (0x23fdd8,3)],
  #[(0xb7fbb0,3), (0xff760,3), (0xffdd8,3), (0xfeec15,3), (0xcff760,3), (0xc7f760,3), (0x27fdd8,3), (0xff7613,3), (0x4c7f76,3), (0x687f76,3), (0xfeec0,3), (0xaaaaab,3), (0x5555555558,5), (0xfeec09,3), (0xff7617,3), (0xf3fdd8,3)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .search 55 72 107 3
private def z0 : Certificate := (decode 4096 (inflate 669 0x76ed15fb17441ce062247c55a11201ad606e5c3651f5090b6f471060e23e57ef0d03e5c0382a02122f8d0055b05054de1afa82a8d7f262207e966a891f8bf1416448adc32245d660f8f8422464ae9ea22b92fd092f55db9de26b3e99a66454830913eee6a6f53106466c08f5061c2ce1066c5c1033220418c1135007e40f77b9b5df4977bb9bb304025a64cdebcd218b583acd7f161c0be1462f13060c5fb08ca0c68ce0ce0a6989a377c94d0a1e3e218183ddf3e77c80ef2d3bc40631a02cd218633b44836987fc584ecfa81660c3027d6d63cd03cd4011215b7ddcdced99222b42fca42f4aff90e26aee9a266484830ec3eee6ce391106425e50f5521c2dc106585c0f7557bcadefb677ca8efa877d08deee6b4c100fa993d60b3486160022c8ba3507031237e837812a7e8ea783a0b3647851c3279a00418bf08032de56b78c06e2a1b838575e58030c60cb21fc808306506141b321d418f51154d3d4d093ec4d264ff0a9e0ebc8493b98239d846066c89aeb8e4199083fd305bc684f1a3bc2008b7db1be526f77352608837bb9bf254bc955d1a00c0a18800fef5710623634410630630ef0f66c15f56c8d02c5f3e17c5a88ab0f93fa0a783a72125689a791ef736f2c481f773501f2d01cedf707674c83b0529c218d032ec21b50319468cb080d495691a12468e3eea3160288f96b0e0a139825660871bc3d6b056540c691a060be862f8e4e558310fbb9be0f96b0e76a1febbddcdd9826660a38d028deee6c4c108d7db2be4c57d42be384baaa5e1e059a82e3ef3a839e1f382b033c0398d086340a57c74970a22c14bd080ec792b022b18226bf8d009375b1bcac6fb557c71575b2bc3d4b3525c288b3b05c1d79325cc14ed085640e6eb0084c12f254215e1ec582a0a06278701a686021c21f5036d4c86b0522c21e5031c468a30810468fd0809c794f0e05411601c92a15cf0f2cc151903abb385eee6a4950ae77b9b59f1c59d6ccf1419d414f0fcc0359f1d19c28d305d5b7264398299a108c8196a10b481e481a4f90158351e52decb146)).1
private def s1 : State := .search 55 72 89 3
private def z1 : Certificate := (decode 4096 (inflate 652 0x9860a2c03c0dc1a367afe3aee8905c6f052417e1e8a8ba4bec1843c2d2117473de3e5de8e741817850f20c6789a24cf076d42475875166f7ccccd91e2a51818843f2061c1594aa97b62104878bfe20422fee000ff9fa2e06646bc0c4ecfaaba26c856cc19eabf932660cbc5fc74691230f0d79175ea3e3e18891d6ba700fed5ef153ecc83d061f37ddcd337cb4b73566c0c0ccb9a997a2739a8e6064b89ae53f2933d6c67056d4249bcc49cd5930369424938d1c41939b063d4147052544d73a508cc811063e44d5da530cc9a1062acccb20f93aee30803fcb0fb06083de1637b30062e91f210ee4508ba3f6283cfa5e3e25fe99e3e1981956269e27c4067802e6b10f1f10c0cb18301c2d0163a3430ef1b2837f6c5e7fca96b064003e063057d6c31364ea5e6a703fc59f63f77370cf0b0d45d5da2690fddcd7c59803fd07bc29ed0675e79af4ace91222ac2fcfc2f5be087c9ef736a9e2a69991520c2c4fbb9a44f9704e6a8981819473528f44873b10c0cf1135607e8e07ada0e0ae08494398f7dabbe8eef7735e60859c430ae77904f102778ba3c77031dabe3e5289001e21f96a860c1c77c3cb5061b63cf30310a7e92a7838dc3f2963c295106395c5e10900bf60a9e81bba0667e04e2186b8d831d7321f8fe286a8910fe4662fea19703782fddcd173c143a879a942243607d4103d437ea3e0d58498a22884bd6f7e4789ab7a669991520c4589af30ecc8491a269e47bdcda47851220cc4848843eee6ffc4681f7734be2278d13e102b8d19e10678423a065b842da073986ad6420153c5d1adb818ad9f157a44804c0890adbf1c7ac0c645f907fc878c49c2d097e51c2d11061b07e7f740c7c4671a0b4c13530454debc9b88069af350a1fe5895833657f1c76448c29f95aa60c89b43fe126788a49dfb5f8336126abea2e6a858195e26bde99a66454f193f50278abc664b8b988e6a1181ae2126cd621eb643858420cf084804fb357dc1c2d3056c68253052c68731a39c22710c2c4a07b00)).1
private def s2 : State := .search 55 72 73 3
private def z2 : Certificate := (decode 4096 (inflate 675 0x46b05247c9001f8f9fa24197bc14e6df968f6ce9df19de0a766fc3cd717492de0a7c6fc50cd12151be0e2957c1c16f38194d3f2d6cc1851960484e0633b70c91f156444821dc33575f185104481d90205c8bd06049de148e8303be0346fd27022f2fcfaf12486cbd67254f360ff050788e64026fc15443f7734d33364811e6ae11fc29b11753a0e240921cc9ecbf968860cde2fc1c580fa81126c8400c19a3a357c24b9f235c4570ef8fa7664ebeab6e6ada89054dfb615c0d97092b17e206188ad72c0f2bd2993061297ddcda13c2c9506608fe542b9d8e2240078c24c3726141919685f424e81f96bce7620890759fd0c80f53eee6bf6d6f9ed8a6e1219dca9a0c081bc297506045e0725f93592665857c70671f281fe524189008807fa080624137bc2d3f9555afe2c7b2fc516512170be14eef39a60c72e718ee404ea887260785903c47b82a9e123ebd28eb0e58487c5f23dbaa6b081d0e505a9f9f19e14cc830aa6f2f58c792e343fc14a29f8c34d1f062f27dee6d7b3fe2c991fbb9be1b831113ef736b96241813cd50c7fa3b8e64c91fc404c8fa83b60c0238448c05f8c34224754fcb54306618fe5421833e70a208919c3f2e40c194d684fc24b5723741911850ecc87d060e9bf70778aab664f6ec1bf88378521a0cc3848fcbeee6bdb495115cd3c785f773585f1842cc9850628445605f963ce6af9ab16664ac830519fe133c1fb32f55aa60af8819cbe4d8d1a4346ef5fd0df703072ee06b55fca9ab062b17e2026d104f16841fca50703205c99d063ed85750609571659317caf7e5fd639e2a39f319e0e0f13c29490624eb04f0a914ccaee38aa151f12073ce066b1dc4828e782b198fd833cd4b27f8e8d2247d47c2d55175411e060e09cc89b174809e6af2890558f3b3e4485a8fa8367ca48891f6ba3207d4103061fb7ddcd377c8cf73b6ec0cc711576989b3263418c3115fd3d8b09215f4973512c0c505f77362de3c833ba122b4fbb9b2cf87ab20c96848619fe133c5433327a515150922dc483135f87e40e39d9c606dc848ca492f5dc651f00)).1
private def s3 : State := .search 55 72 61 3
private def z3 : Certificate := (decode 4096 (inflate 829 0x62ae9e0bf0f50f9c0b062817e1e01b32fbce79f439e161ef3ae7b0e782b9c7f3f39c0c0ed9bf3660c4d4fc615912062ce063c67c7d99120089a2e8e19c0c61963f70e01333883e3e762fc0c28327fc50b45ff9a49ff183117e062b62bfe2c1c5b1fe0ee369cd90014403fe20696dc4800cd729fe207d45c4816dc7fcfc38ff8b33d747f881b04f9358cd908943fc3d32487fc74583f83b041f033281e0c6e03f94ee7f8b3e9bf15659fe40a69b21df5364316a6c9435f95727f9634a6c815e17e0e6417c1430f38303db31201a98ff276e8fe1e8d1fc3cca3f8a028ff27648fe1e511fc50847f93a787f1079a3f04189b204d43f880c88f0378e8c6e8781bb83f0a760fe5ab09b204683f88018c087819b81f0b1c0fe30303fc585c07819d01f0b280fe30c03fc580a7d83031f6df8839d7f166dafe4e178ba2c77031c3be0e835fc72490d97cbe5ead6dc14b5cc76c184e6f8fada24115be099b891bc1438378590e2e8f75c0c76af839ecbf0f66f886b061b2be0eaa5fc9ccb17448ae061f4bf5d2f0b4cd9953174925e0a622fc61c51204a2e06190bc15e0bfa382e06682fc40402f839bd3f185e4480879830f72cc7b41a53f2e0cc18004ae1bcacc12f12260c1013c2df9e738dcd63060a6a4fa1f91b460d3499cccb6478fb7dbf03072de148c5c1b9ff10081bfa0ba7fc99d73b602fe2a75819e967120cabfa0447fc58425f7736877f717ed96b1201316649f1fcb51735671fe580b9a918ff1c02cc8323f883ba125947c14f08f829d7e4ecd1a4346556fc51ed1203136c63583174bf102b17e5ca5fb85e0ab05fc74f912028e60c3667c5559120b79010d3818414f056ce20c5174504e0637b70698f0b6665423dc24d74fd726c45d150197cbd5630830f6343f77c1c4aef83aed7f1d174481c3b81a8d7f1c3b44832b785baeccf3ca921bf1443448406f852f72a532fc3cf36660c5d2ee782b5ed22c89018d3c8fb1613f140244810e38185fb8cac4212cc188ba5b161703c2c61e220c186953606207d0619b7e86f7851ba8a959a432667d8d0bd20ff853e22ea3083fe0ef41fbb9b2647fcb5430654a1e2402504489827830480f35480fe0ebf8490d5f0523c455ee781ade127e67c14c7115489e065d88a898f034dc24b48f82848dfb840c4800ad84981bf186acc91b174d2bfc2ab819ca22bb17c1c1497a80e7262fe80cfcc17aa8a60c7f89a989f0a5e419a3695ccc9b91741062240851c0c608f850e3aaa18302d07032a57521684fc24577a4bc2453a676c0c9b7d2dc1468df94c121b2f71c21ea55)).1
private def s4 : State := .search 605 798 193 3
private def z4 : Certificate := (decode 4096 (inflate 447 0x58d706248be0a0f10c4802758ba389703782fe4c39c9a9e1672b32d3ace1e45ace01f9580726ef8c3b606dbaa036ac1581972229317c604b4b7cc0c57876b4244a9f930ce170299a106936402ed7f163a17e285c890c99f0a7579de30623d74ed725859901696ec0dcf9e5bc284d0630d84d54509418685f9f85e1402a2bb20c1cfa1762695804ccc0165bc141cf3819653f2b74c1875a26b0fe84a38183887031654d5fb03bc7cdb031237e58eb858eae784026fd83091017e4dff022ce0a4389a09552f558000871830c91f1f444482d8b3c07e4601b1b6e0a49ce724e51148570a5061617e93751de1c429f9034e16b4830ab0f388615800a01fcf9ef0a17734df2be784ab832ec5bcf90627f3167057342453875556145090813e5ce382c921aac1cb7e585b829fa2293b69b2fbbf3fe30e70b7641828cf8a3a606daaa32696f18193a2695b221f9e4e88a46da54cbf049f8359c2c59c827c50d30375550934b38c0ec86035445316d245f7fe7bc60ce160c830749f1414c0d655404d2ebc04d004d9f0f3641820cf87b520c65c624e0aa2848c30eecaa511580639c14e78369c14cb134f6f589061027e85be1987e4f46300314f07496c04f1578c0c561f9518e16e8b1c08ac0378c0c761f94ef969090923e5def81201e90916e9523032144d3e0f91c00c0a4c321e14b0835641a87851550b64)).1
private def s5 : State := .search 605 798 163 3
private def z5 : Certificate := (decode 4096 (inflate 492 0xabae0c296bc0d765f853997f0f1d2fe566a9b204063f881b98f0318a1e062003c0d4ebf8e99a24116bc2deb6630e549c9f8a252243627c2945953adc909661445d318b6c5a5811202bee0a47ce0ee0a87d97c0b31147604bd610d418f597b24cce51a0108cff163eabe0a8b2fc549a7f953aa6c863e4d938b3bf1226c815c68d46bf8e9ea243957c1d68bf902160c7fe717b9c13d4a587f4331c0c8b5d0e62ce95d3fc4536ef8c0f606396fc9c6dc2dcb1a0c206fc70eb030f2be305581842b951999599707391be0a087ac4802065fc60427f8eaec7f18291fe3a843fd2543120135a240835c0c622f83a3c7f4339c0c4e4f8502a2e95fb053520750c18620f8ab822411b581d770521d85cd0634c4515816ec240f9d396736ed9bcd9619332b22e0e5a37c2d12bf8a08cff3f06c4802965fc404a27819691f0b1e0fe30e03fc746d12151be0e2e17c1d4f855a448109381a86d0d30fc6051121a5b8635304bde14ee8312e228ff8033029daa15606a58487eded28302eeae1d805e154699959e7076237e2a633fcb00d364bbae0c02269fe2c5147c15b41f8ab40ff206ef21af0b46d99bdd50cf53ec770fc8d63c2ee3f07f3f61f99074b2ec0cfb114d9be302dab2d6062da7ae612362fc83405888a090b0317f4e892f5dc7900972fc29acbf91a6a6c8054e8c383782b497f4365c0cc05f87b1a2e9d53c143da92cdc9d1e720c18f1721f4185adf9fec4697a1697e402b8582a0c36a78a2b4f9f339e3ed9819af07029996dab22)).1
private def s6 : State := .search 605 798 137 3
private def z6 : Certificate := (decode 4096 (inflate 563 0x3e2122f2bc0c1e9589001dc5f851b17f2b594d916a589001b85f83ad0bf071fb9e069b4fc29263f878e47f1055e8d53a35d07e14781fc3dc03f8836d7f260ec181c9bfe9ae063f2bc14269785867aac5830885f077fe219d1745ace069b1fcb13306012d2240514c185da23c27e30848902dc703032c60c4bae810a3d8ee07f164ef4c925f2f6644d2a0f8c034ff2c354d922abb992a6c80358be0a862fc55d27f9514a6c803d0be0a6567c143493831e09f056de8d53a338fc8a9f225b7e30ce89024b7030fb5e0ad65fc9d8b6678c5d261782875cf0b0f79db3061565947884d45d125381a947f2064c1804848901ce30611db8a61f8c3a2240e51c0c0e1183186ba0750c18258b80cbe5eb1f895fdcda9b21c3536431aa6c84154d9362b8307057061ba5e06ae2fc1c4867a5910ff26284d93683830b00f5663448146bfe92e06f85fc990bc273c1459964eda529120efd8e1ce470fe58318302947e611c0df9685a0fe9243818f81f0a18788830607640801f973ee0adf84804dd06054de1b2f5587616ed85af97f233d4d902165fc3d74bf878a97f0f292fe5c8a9b215e53645016243473c0c1a7189001701f8507e2e973bc15dabf8b0d15f07722fe2ccf1fd24e70326f0df51741852240f09c0c5e8f85273ac3183021470324d75d968520fe8243818310703786150112085ac9f1141b76066b88a49df144eeb66f0d97b6e1010982381b121fb5e067b57c149aaf858597f103d2be0a6c57c143e798903053121909e062623c0cea0f858e07f103737e20102bc1548bf9fa2e067fe70754f053e738de1f969c60c39b72ab1004eb1860c14c5ae2d22089018030617b7e4e1eb98ee160eb996e1616ec1be308db64921b2f7ec207b22)).1
private def s7 : State := .search 605 798 109 3
private def z7 : Certificate := (decode 4096 (inflate 711 0x4b91748a4e0c7a27c14944f829889f055c27e3e623fc58f04f8285027063013e0affd1a7f46cf0fc54787f8b1cd1f0563e8d77a32aa3e0a1631c18143189009e87f93b687f0f0d0fe1e6a1fc50a87f93a287f0f790fe30643fc9ca43f8c090ff161c11fcc1189005b83f971c26c81760fe5cb09b234c3121aa1e060c30c4800da0fc29a83f971426c8c50c4800d20fc28483f970426c8a10c48001341c187607818450773504d906903fc804136420826c87604d90074f92a34688d1ac34648f91c3e40800c483ef782c0a67339996947032407e564c9b2111936403b93f155d1fe2c0b54c481ca989008947f8e828ff1d391fe92c989031931201a48ff1c091fe38623fcfd131204226240d04c483813831409f0504bc624036e1fe8e7189049c7e371ff8c70636a3e0a0f18c482c6383070c70607b4624035a1fe4e1a1fc40e48f828848f031711e063a23c0ca88f828f08f031211e067047c1440478197fe406384d902ac1fc40628781b1b463643c0d341f853507f23284d902e41fc403843830c10f036107e14f81fc403a83830ac0f036607e14181fc4004903fc98413641b80ff164c68ca9f24468de1a36868c18018904007c87bc14dedf883bd7f1d1f4480b38864ce673335de875874517e2ac93fc9825364398a6c82489fe38613fc71827f9300a6c873e4d9045e3fca87936418b8ff1641a7e2af63fc59aa9f8a958ff1d731fe4c8c9b210a93641308ff2c5c4d93e63830c18f03023c26c82641fe54e09b209407f930026c865ef95ed12139be0e030344818ebfeaae063457c1df8bf9f32e063d17c1c6c2f83a217f1d41448602f83a7ed23c89069cf0b67655d768498fe7e338198786baea9a60c66e70a49f0ab24ce668a8485d1f23454d9181589001f45f83a28bf071385e06ac2fc2950bf87bc17f105817e0e802fc1d5e9f851bc7f0f078fe20dd4fc29863f883513f071631e06ddd183d61364c30ece703fc804136430026c827744824778581e2e886dc0c0c0d83024d7033697e20a25fca9cb060925e0a0b05c0d20bf8b030e7031365871967eda5691219e892b685cda549120584e06d1b4a12240b71c0c9e1f971c60c0a9ccbe5eaf31c15eb22)).1
private def s8 : State := .search 6655 8784 211 3
private def z8 : Certificate := (decode 4096 (inflate 424 0x236e0aab848c9bf2ce7926229cef17b67dd33671570b3541824af8a25606c5aa396ac2581912229e17c518b4b42c0c414f6f4246e9f961ce0a5789a0a492f60070df23e920f3ed78f9d7cd785aecb14c584886b4e5819322293c8912c44888a282f1542c0c816227e0ce7050933e5c3382b1a122aa243558206fc83ba4e88a76da5ad9e74c59c65c2ce5f717c614b0354d518b4b42c0cc111480be30f9a58e60625c3bea122a9cc3560bdd935e2ab58183714e5d862973091b63d4b032a44533912c588c1114405e3ef98197ee26bc18cfaf388620535062358455e3ae3cbee2f95edcc9114425e3ec5fedd41ee7851f20c4f89a33280c33c1db5799bc3582aab9e10b9b3db9522299b7b8a0c342fcfaea30a78cd3f2059c2d590614e1c55d392578020aff5bda5e817caf405888a342f1522c0c19750799e142c831ce268833c1c10a7856bcb00312c0c798f22c0d23790bc2805062fe34d9451a418549fa0a9e1464b1d4500d1d905e2a85818dd3f2039c2c397e19c140e9382b4a12384fc982705a2715f90637f3167054b42453877556145090813e5ce382ce5581e67c3c99061727e7ca7838b30e2f0fca9c70b9a1810d090d93e5c53828489f1009a3e2904560214f1f64f984f070549184498182f7c15801804f80d5814cb64)).1
private def s9 : State := .search 6655 8784 173 3
private def z9 : Certificate := (decode 4096 (inflate 436 0x7bde0e9f848eef4b7d96c50f9b5bc54db6c6fca8b70b7359c3782eeb7612272fc80d782ce92ac28a8310a228fb2b661207d019367a078e6c2f0a814cd4de6c817e229b77c617b031eb7e8fb118e99db03136985b0345e7c6f0a13418e3617d514b5061997e86d7853aa8a4a83042da6c88a6c5f1432db0bf270964ede22830e0bf20814cced1a01bf6064f88a75df181ec0c5adf9f6c443a636c0c74df8e0b606f3cd8de14c683146c27aa2a6a0c232fd08af0a3551515c8c8932229317c514b031917e4ee2ec5bd85061417e41029995d570701bf606043dc156f091ab7e583b829f62297ef15739cf24e5c370b437f95f183ac0d3b541ad592b032944530af8a056aca5b653de3091617e4dbf38445060581882b53797aea4a805fc2402ee83095bf3f3bc291dfe37cb5b70508ee4cd060e6e50d0620df7ba9d848ee9ef5ac296121857caf08f9ac2a73d651617e7c178508a0c14c8a070d949bcbd562582942ba3bbd12e228a3bc7c3b033eecdb70b6b58f9e71bef48bd114dd71b5061997e83781ad3c425f9632e1672830da9e22c7b17fa178fa160650d9f045e9f8e9e6073997b00577a39c4518778a876065dce16e1656b9f3ca3b3e91ba2293ae16a0c232fd0ef025a78f8bf2065c2d65061353c795a62c0c1c178aa160660ce7fc6fd33cc0e6f2f5580dab02)).1
private def s10 : State := .power 5 6 11 2 3
private def z10 : Certificate := (decode 4096 (inflate 622 0x113a214d42eee684847ef3890a5c7120b24e0c4ef92117f161837e59a029c4d264f881ca269fcd183fd30463be3a9b8aaaa1ac282a54df036883e067147c2cbf1746bce96b58187edaddaa2d606adaa4915bbf0cee5cd0604e05479e1bc29f5feb6bb7756d46d51ab036aeea185b53c1c326f9596e0af3cde04e37de91fa228bbc2761205e4b361207ce8495f2b55c2ec862c39aec47d88a2d6f1f36c0ceb622cecf9e1837cafa4fdcdde0ed7de49ea228bc53561205c23161207dbce6bc88f2a7696ed81936229d37c515b5626c0c717a41c247e5f907749d11418d60623ad356066ace610625f956105c5f94d121aecb8b3e1223d3176064b88a73b67db119622885bc7d9b0334d888397ee8755f2ee4b37617835673085288a3314f98481b6e99dd4ccae818186ddf0f2f709df0f17418e77d1dc15f709175e9575869c24386f9774987584ede6f03d2fd08af0a55418256d62ec314b98486eded2830312f0a804ccb2ef8ebf75af783bdf43b163c2462df8e3b6064d88a77bc79b1146228c1bc541b032f588adb3e48695f2bceb973d8a3e5f76e7488a2acac98481645337b40c7caa86b0a0a5d43c19c8df852487ef736a06242737c7cb07f960c26c9c61c18628781800ebf25568c8bf20d10e0c0a10c483043e420ffc83a29607f18181fe3ad03fc74a07f93b207f0f240fe202e03c0cd9f22603e16d01fc40c80f858407f14924bd5cb5830c32c4747c15efa34be8c868f8284cc706042c62402261fe4e061fc3cf43f87b687f145a1fe4eea1fc3c543f8c250ff27050fe28e43fc58644781834231200a087f2b044d902bc1fcade13645386242b43c0c1661890014c1f850307f2b184d916a189001541f852507f2b284d91e21890003043830810f030da0ec6609b208607f962826c86504d90e209b20085f25c68db1a37468cc9f2227c812018907007060a00e0c60f94121b2f97ab193067a954bb40)).1
private def s11 : State := .search 65 84 61 3
private def z11 : Certificate := (decode 4096 (inflate 667 0x601f2e7bc3cbb057b40c731a02b5e28cb8aa2e14d985a660a94a588e14a182c30b94d08cc150a781a5a64bdf395f50b7851967659818fe1c4c89a0da7506bc50a74a4bc8c4fb817cb18fb667d1d1eee6cc791c8f7734a3c80384211103347028c5703c74620c7fc61d7552c4d942ef8aaaea0e58322ed2f3adbae6ae58191a10da849a798c7da81e9403828d21c758432a06608428a648585bef6acf7736e3c899411a10f481ab694a77b9b49f2613ea09f161643bf238871c2110c3046c106fa3abe38ab850560a51840389f2063cad8f1411c55870a60f5e706335d41d70b2acedf30314468c91346b3ddcda9821d4fb817c9c133b49c29633571c7d475563c50475523cb90fc407cb00fb6fd4e5561592adcbeee6e8be5a97e839eaa338295a10b084982268927bb9b9305f4681c8f773624aaf870140fb827bb9a11e45ca3f0e881b769447f0a3e4d3c5643bf2469a90eaa878c00eb607885190c9787a160afc818961c0623c60871f41c28030b3dc50ef209a1912fa8e5a7264f582a3264858294a1094f9c65650e0d465690e12438e1081043881083f4d5ef2a9ea9e37342b1c610f884913b467e22bddcd592a309eee684955f0e0623ddcdc8f2c61c0403ea11eee6f4651b2824421c10376d280fe107caa78bfa41ee5b3d5bc6ced355bc8268606e40cad080fc6507ea40c2df7183bcfe501990cd0c2599ab2e14a99aace0e84993c60a2c877e4510e3042081087ec2976f736ca04f486dc516eee6cc86686134cec974a0bc50274a33ed49f1c11d298fd047c9df7d007bb9b91944ca081087ec556eee6fc857b0a75f42507685b6f71280ac08c1f80e4650477934f1232116c6e48ac3642131031a438e10806ca09d0556d6e789190a36146be24eaaeab09c654d0e2a42039195c438a108074a0ed3b5bc9a78b3a406e5d4c5ed21d714923017b0723415ab152bca602c37bbb9af21044a08d055ad6e989a90a562bab5ed2a7ab78d87a42f5a85311b3a354d4af499d12a169580200e505b51ca76979015506977737242a585154c302)).1
private def s12 : State := .search 65 84 43 3
private def z12 : Certificate := (decode 4096 (inflate 804 0x1fc6c838c71c2c716351c2d51060e638110617694c3031907e87741a07e9207853020c50b8afa06073bc51771f1dc283b059bc357f2113c389c07e6c796803890f61c5357c14311e5b9be2a13aa9d79be42587e30b089035ef0759c24417a58c24505f901ce16ec8300993030318e0ad4848e43f2af79322695f8923180385ccdfb072ea3e6aca1fc29b43fda9e6240d20c488edf973b60c895fc59623f7736d8f0b1645d4d6e540fddcdab593622a26fc99d73b1adb0beee6f5bdb906674247a9f7736be86989a913f2913d6c27056e4249d134aa3fc3be0b83dee6dba0481fb603c29010660424401f7737e608d77bb9b730429df70efa0bbddcd998256710c2f4a029212f44d1cc78aac6067ab89f22689ba3221222c02421238d2806062f8d04e60853bc3ddb0b56c142f2549c9514afa0abe390486ad24275843781f033cc21940f81b4a64845fc601755104d9007a843407f2a53ea3e0849924a0c7c84206a88981af2f3cb64424399a1ec14f70835fb9af2b6bc51571f15c1e090d56d7d148f7734ce7066133e0688992ec7fb816c4825195131e64b41fc8c0fd07dcc8571747ca0de9fda8ceac359932a0c242fbb9a16f5a41955091e27ddcd227c4085135707e9287a510e0a5089ac38ebba51de28dbadade1e8d9a86e0e9a9935616d59aaae0e248d12610718438a070286186361cc71c20c0843c28c106246b00f1f00c0cbf4e26c1535031a468711a012ce2a3383b520619b22262adbaa8c0ff0f3acec1d120325f6af785216769581bf264c2830ee1c7589a563ca84fc814fb8e58351eee6a4c11c8f7734e4a8743f405f2917c5959034640c6b0e03590c51b2f4219a5fa82aa6c8653ed917320b45d04a3a806e6a358196210fe8491e26928cac53eee6993e2803adb8e763181af6b6a39d84606769db0664a0a2b56762b852966a4b83bf2647985ae66a73838d61c4a8412a10e4818861c4284544aec7938420c58c600e0ade818ce34045bc51371575c28cb0b62c15b94b71c286305f669e185643d0480ffa1bbddcd00df224abb47c28ab3526c0c711a2cc4d04b3a83de30d3a80de5aa7e22be4027e20be824f773724a8b47bb9b71e407e5710338421d1031143bd62aa22ac87180dd6d6d365010e24268d1dd9f3b4a1fe380baaa460ce81fc98cfc42bd2b4042842f2124689a0d874a3bed4df2003f115eee69c952119554688b081bd208b3505c7d6eee6fc796f0e0cc79477c4c4c9a305644c82305fcb42070d577197b00)).1
private def s13 : State := .search 845 1098 67 3
private def z13 : Certificate := (decode 4096 (inflate 699 0x96b033544538af8c39606d9dd644264f8c3c606210fcfee83b8d08e340c37c75570a0ac149308084953f1e42ebced1b0d33f50998905c9fb60dc0d55093017e2849992d22e9827f8487033b44d457a1507ddcd027c51833214418200fda81e2afba800e0a169829634398d14e101b92a9a340f17bb9bd25448bddcdc92a102fa817c74e75573cadcfb667ca6035e19c416b09036dd93091e17e548b8590a0c39c38d03f267bc3d9b0b06c1435254e4950ee787b660a8c81d4abc5387bf20cba2fc1c87135613e1494832807f3e13d40b7057e42430978a9c6643c830f43eee6f13e201007f11df2a3bed4df1d75d29af2d6bf415f16514c90b0b02cd417074e4c9b30523421e9032d421a903b215c4f2ae498a228212c0c91114a0be28b981bea121b47c402330461be3a2b8fb2e0e2f8709e1c0867c70a70ab218a36a9849ac6fd467f10f7030d93dee6dc816626bd2fcfc4f50dfb72125d89a551fd013c2951064a561ad3266c1575325ac14f3086940d253262c143b1e5dc38570e334202d1e5ac38144f773523c95a8962800212c0c605f93b320c270fcfc8f0a50418ff0816c680082819da10168f24a3c8138c2d630ba8a382f4a32e4d9fb5d89e626b24fc98c73b28c0d89093644d1c07aa80e16bd9aaee14cd9d86e0e0b67bb9b71e4533ddcd98f2114fd027cfc9eee6a47902b19a98e2a638f8aa1ab01ea7e4e48830e03f3e77c806f236bc5197070693e4027879c61631828aa88c30ccc8f9060611eaac382b02125f841de108e8198e10ba81a6a645582b4a6425828114fb627c984fa827c74c75563cb88fb647c7288b0059be58579725e280b8f9ce14198281c8f1411c1da1039cb055b354dc29ab3b15c55975b4bc61e74a73cadcfb667cb14fc427c58550e32423d7a70acd0c033870b61c188f27e328e47c58617bd53326419859a67653852266a138fb8e94c78c28e94478806232a0876918413850c6165182bc297fb10c38f90813438e9082a42191032c421614bfd8291f4347c990f10a92ac2b1959438450ed38921c488400b569081983dc552c886768385206760383d642119412a98807daca00a5540960ad38)).1
private def s14 : State := .search 845 1098 43 3
private def z14 : Certificate := (decode 4096 (inflate 697 0x5e88a9cbf49043fe4eee0fc14ba87ec1866c8f683fe38d41fc1ce887830b08712039c0ff102e81e0c7503d9dc07f95980ff0f75afe301b3fc71fa7f938897f14549fe8ec58907817060033c9936412a8ff2c324d906fc3fc807136420626c806087e2a783fc581a41890290312010fa240f5dc0c58ef8fa3a240e6dc0c169b818b0df077f2fe7ceb818f55f07632fe4cd5831d4bf10102be0e0f52c18b45f8c24a240b45db05f151144802018ba2de70315e58d7ce3ef39d768824365f2f559320c258d02c2f1f22c0c19757f68728ae848afa6398196e2696fa14ee25d89a354f1f34c0c9b7122c4d2baf2c9be2c7753c185cd3890e1a7120f3866c85534d93eabbf0526c86544d908e09b21dbb0628b7e1efd8ba255703712fe2c9fb4097446a27c5589120bea40c91fbe2c3e07858c22e8841c0c615333ecd77053ec4513f045c240bd241c240fc90d2be579d80c365eb992a188f2375c2c75cdae0aa0c29ad396063a2fd06ca242fcfc2f0a4141881627742402ac830953f3f33c2919c827cb9a7050eef529c2dea920c71e638e0adc848ef00b4dd156665711c1c481f77375e3364e03f50407fc71f7502a4d90c778c2807f146dd6c1b060a4c177965d4c8a5174dc956f6e1e468981f91a5dee6dc812610f7848c6f44ab13fa121967cb96705536c94f1f14f984f074e61b9694848a78ee1819b226952accda10311c6c0435819ab662b859cace8b8598a0c14b7bf20c23e9aa606204fcfb7c210fcf90f0a48418f1715f7456f142dc7d37159cc358d0b52419faafab24664bd8ba3d0f506cf341fb511c0d610935574df0876c244f1a396716fc4ca39a64f4830863459ed35f6dbe454c991063cc21095445d6d070b604187f1a17c6802ad8282a6f0d7d42d572de9376b0c58485ede9283112c2828313fb4d3829fa2688df3e30c078f906060e77ca5df2c5bcb56f10174681504af2ae28699923cbf0b4a419c44f819c626a233d5823326a45d1287ada07260fe235e2a41992aace77d419e2abba814e0a6b843733c6f773511f1475d5587052ac21a18617bb9af304b4954f1a0116e2a9b8503616758282a090d57d7d1f22)).1
private def s15 : State := .search 10985 14280 47 3
private def z15 : Certificate := (decode 4096 (inflate 585 0x200c0dbf691e4485b961f659576966448143381b0f0a74890754f0b4d59995952627e3024890889f0a31654ff721e59839174f6a5ad854c4480ed1ea770aa1f8c322240811c0c238b4a62061661045d396b09bbe467b8296e2289d8a1e12046dc1557091937e530486cbd793042b1e5af5ec35e0a4d2fc619512040ae063317c7da51201ad2242e27c2839174ff7015900273d3b091197e4184224452d910cb3b646783aeb3ca78fb2606384fca8270b7c5ccc705a94bd5651829da0a094dc0cd0df878462e95f206c0f0b0079fa46c88a32eae6c309e2a498182c8f1f48c0cf9134dfc451802bc20471a1ec6835304ace218cd852ee1e5f9d040ef05020960c3ed12907f3fc803d2f1512c0c5a9f8eb26067ec628e0a6c89a77e24089a7e608e77ca5df1629fba690c36c6c27211dc6ddb0a4dcb678952abe6144be22ee06496fcb9db06128be3e8c89063b80639c1555b063c54a3030601e2afb83bda06218d06e4a842bc3c4b0b62f5f5e6e8d81a7888940f637004cc7caeee6d3de0a2837c2925174d7718f091f97e59c10330e0a90cf3be8e6f8b2aa068a818e2340b67ca9cf0f0cc16035e69c3cb7107ac28d723a6254aa5aa0026745d6fc41f23f962060c7d88a252f157cc0cab713fc20471a07abe92af8b28a06828189e1c0867c814f1480c35733103d310d4c41a5e41003135ddcd33bc14a5351c4480bbf55424409f9630e1690830de34006940c83c08f2463c8144c2c1305a89580f5f415a98b4ae90fc3f2661c2cc10615c686b1a0dc950056840b61c0c27d0c9f1632c3102607f40ce7082ec20591a14468271e40172103a870211f4207ca66fc57cc2db3055a40dc9033e53843055040e08b06a40c85082e420557c6040e48b05c40dd1032253b30118ca27f50030b07ae55402ac2b0c)).1
private def s16 : State := .power 5 6 13 2 3
private def z16 : Certificate := (decode 4096 (inflate 736 0x51bb9a87d6c2317f3e2bc285b052a42033212d414b90574c7c4f20811a214b08ba8c5f1f00448d5114501eaab7883ba06338d03cdf265bc3d9b0531c20c7ee6bcb5af1435c54d707154e56bbb0803e28fb83bba06ae8182cdf3e37c7537076340cfb080dc950e579715e204584116102c8d0b2355286aba788641c140cf78a1ee0ece81a3bfa6f9f9be3a1b83bea066d8404e4a852bcb4af102cc20b3081a46aaf0d6d414320f8a30606d0848501f2d01c15fd4b1dc28db0539c20a70803b5e46d7878d60a558408a340f17c74971f45c1f490d6e414e91341906065089a601f187dc55f70a6ec1408b78c26e0e8681bea060e57d055f1c25c1df90327420331e454061abd98832e87089a300f1f7dc297b0b1ec155d564dc291b052ec20db080385e5a17878e60a66840b6f76464c1c45a520c0c2f3044bbe52ef951de5cb78c16e0e0d17c982f0f6cc2d33050a479311e42d44c06089a0d770a4ec2ddb056b40d2d032ed38b3055a40c530e10c380295a315802ed82a5a06fa819661071840def8f881fe023194f4652b342b00de71539c28d30b14c15f14bf5106170230aa60a8481ae20654a72061722309c6163182a2206014ae4bd83487006008703c42a4c02aa16a25a1f3b08d135239e64b18ba7ed61a23c2c49d508c18616e7e62071174730e06ac1fc98c3e5284480e21830a6a6420fc61c11206a0fa24183152e53486296121f2aa8e4ccd833c57f2a534d9389bff06f121b830f06f036837e0e1b75d8d7536493ae0c296bc0c5cd7b635e068b2fc1c206b830bcaf031595e061a55d9d953641294ff164897e0e4057c149e2f8299c5f057b17e0e5317c14fa2f82b68bf07328be0af22fc1c1ec589009627f8b1285f0b642fe207c17c2ce0bf8a184ff3f42c4804c13fc5840178197d9f0b5f8fe30be3fc586ae78192d9f0b678fe301e3fc580c5c9b23c7312022726c81038fe20dd4fc29b63f87a6c7f0f358fe201859c184267818d8cf031d19e061119e4c670601218ff26064d90ef49b25da7633a4d92ad3e6b4ece349b261a7732a4d93c5383050a706001a89f055227e2a123fc998936431126c86424d904023fc70f87f8e0f0ff1601ab0ff2958c48044c3fc9c0c3f881591f053d23e0a3280c365f2f97cbd72479db591ebb)).1
private def s17 : State := .search 85 108 31 3
private def z17 : Certificate := (decode 4096 (inflate 713 0xad8506e5d4c43531133a054e815247ec618eee687d9a35058c1895720641863c72dc1c830819c385b0e0c4793f194723e2c30bdd18bebe7615a22a30bc0cb9115693e2a25993c3c4739aba6065a89afb4a3baaade20a2990160aac9926616e99ab4e14499d84e2a13a531e30a3a811e20148cac21c2aa23f65ce11fc1495135033eaa31830883eee6eabf70978aa0664dc833eb426f773581fa803c286b3b4dd41af0f02cd4174a73c41893244cd4270a18cd4c75023c8c8fb847bb9b3194583ddcd68cad21c248712210908198210c099207af466dc58d9053a42ca70f09c618f42a6d5d7c7d6c1626a6d818a2903d85a0dee6d57c75270a48c2d4305274151b0772c1e70f38e01ddcde37ee3e0d08493e104b8436a062d8714a103a877b0b1086840c6f481dc606eee68c84252172c1e70f394d34f31150a2e244203f8c5fa84bd41a70521c210d324ac2d8b3b45d29cf0f18cd4c74a23c61075003f841f4307bb9a11957c6c47480ded6741290a56ab4c4257d434805c526eb63eb60c90578c1da30770c550f2080165c11746d34e97de32f2340a47d241f1d1bcaa98949086e623a8dcdd6600891e4df0550d40b73552c0c6d506bed45f1d31d288f2e43f401f1c5bbb9b3211ad20572eafaa6362ea42ce30a77737663342c98f6cf785394bf5506c18414801419fd0938e0c2fb817bb9a71e43a1f6a0f7734a32988cac21c7e8296a6ad77736a4229a412fc33a10d2017b5a003a80749da9e41022b04a62149884263003121ddcd9cd1ddbab98703e503b8d8a6365c858ce1e9391c08c6077734d1fe1ba23264c98298210fd8f9dddcdd9087242a5853cf89401b520670f49f8681a45587cfada60cc8c1067b40c430e2142131031bd2177b6940ce909bdace8113a214edcf26bbada903397665754829c3e046026c8cb05e8294a16f387a4e30c79f536aeac10438bd05394d52f439d1f20a549d89e59765e46d635bbb257301b90b76953c4357d634805c8eeeaea42ce1e93f0d00890558d2aecb48db46b7764cc88c0228dac60ea18aeb8654809cbaecac8d8e2904391d80893513bb9bd312c4d58eee6d4c4293150c7ea4c141c51648777362622b1852107a8a68552b22)).1
private def s18 : State := .search 1445 1842 29 3
private def z18 : Certificate := (decode 4096 (inflate 739 0x5243f912438710e0a6ee02adafa65cf0b5745d16b381bac7f2a4cd145d0615d69f3037b5c163037a686e8908487e60843bc3d9b0b46f5e4a9992a3c5f4717c82050c38c6c28afdabc6241517bdcda2b81ac612754fc61f3327c45d3acfe26409713505e87e1f7734d1f1848cc9119307f400f1540cc801671bee0df4137bb9a1304395f70af8e32eb6978c22e941787be66af383bb264d985ebd331513d1c1f1d41c1cc1081fc6dfb0a3dcb67a899405755401d52143e75cc181d902d4452c2f8c1a606e2848491f100a4c112af8e92e3e8b838ae1c33870349f1c49c55555e09c517b32062fe28ed99367aaeb9db76061067ee14f073987ddcda47cb4473b30c0ce1135007e7cef77356608e37bb9b1304017a10dc8195a10cc818961c4a841ca10a4818351eee69c6527194cd44e91b0403e8f2804ca02b2133414f5055ac1d2b072942e68eb9057d502f8f85ddcd373c14993b2cc0ca93b50c0d934a7bc3c4b056640c5d0e02728071f7bcaa7a9d908668ceb8e09ddcd463ceca91216520f11751b7e38b1990220c2b8d12e107d842aa062b871ea1031871f2101e8cab21c059eabe36769dade5328334151b50a625670ab8b3360eb58ab5e3a979057d31210fcc45d1becbe61ecbe238e0636a40220c4c9a9ee0e89a819e28c77737e32958ca100f143bc71af2745c8e685767aec13403507f51f058d55073b5dc548eee6e4c14d1a0693ddcd48f2291eee68c652d19524381b28274159b559e21298b98d856687c8526e1eab87b2e475f4257d17401746c4d1b3a42e045b1f3b12f690bbb9accf87b4fa0af94d0083080b4c5d10328420fd05234152b0742c2a685b1f3b12b554cc19b5a374d40a73b18c0c694832cd4171f43bb9bb1e5ec38108f7736a328807bb9af21374ed6f1c6bbb9b52114d21170f39f1281d956a7cec07bba12ee939885662228da2615aa264d4570744d408f23bb2d21c0ea699a0a958aa5e3a67966652b0242e65591a20c203931644c8c30b21ed81eee6c465093c56c6ce5354bd0674428293276a79066533fc06d34491b1c46efe0ea696a1643db4e813400ccc48905fd8329a5a9a95e874d394ec2f1c33bb9bb3119520272ebb2f237224129e38c78e8a9562aa424e1ea37b9b69a152b0269a152c1227687901582b02)).1
private def s19 : State := .power 5 6 17 3 3
private def z19 : Certificate := (decode 4096 (inflate 747 0x3e2065a3dac88755e79b216a3880a236c18aab4be7602f1909c64a95d9ebb0e4c431310f9f5b2552d8f9d80f5f3b054ac05e91a6dd4ca1e6a4d818a6362b8d07a609698224df3f37c986f100ac9518af8e32e2acb838a234288d0205f1c79c2973053b702c8d98a89e580382bfa063b8d0156f184dc55370a06c2deb056d52c170a1cc14f508354200ec791b1e28aa86aea62133eb60a91348e68810615c687d1a0533e4c27878460a3f8d93a16db8a0de853a154e5ab1417aec1d7450424631a0693e404791a1e1ebb8c0de385793cd0aecf5d8431ce08304a4a958f21f94038f9de38d79057d0f77454ddb31038c2023194e465093c474e8631b1346ca90bfe03674298d89a366485b8e290156056621a98866c0248d954c33434d04ef4a421fe5681830e01f1540448316b05bde0e4f88a39ef07822ad8d060e484ad0819c38470e0b4790062840861c0b47d1d1f169bab6be87afab5df0a1bc5d345782b847f3f11c0cd7622cc4d19be7442479804740dad031746818af9025e1e458297a106e8455e1aaebba66625e840763c8369c29530b54c15c9035240cc54e18c15d10319438657b9c1584f269eaac0f032b4d45d1205ce8c55d5b4242e8f96a8e0a3330418c113479be2c208d04e3c8753cb54f102e420d9081557947105e40d390311c38351e494790c278c38e0e988185bda0fa183e4d3d49c84571b9caac6edd4291f508b81a226448eb01f50c7851efc2efa4ca0fb080f4855903354ec270762d548f107ec28772e9e222503d8dce556576ea0c67076a40dc9031f438371949c650a078c1de3ad79392e29375585dba8563ed5ef07584c90106244218d0317d21530576d288f2d9e2b21c0d9d1ba0aa5adcf10f7752c6c2b343e428b30535420311e4fc6508c78a10e3e0383b3614ab87a2e1f342b33d762d871091f0536421459b07bb9a5254e465570e06ca34e33a4006161b7b9b6500e9d16a0ac5a557d0b775746e685667aec04e383aa206f0818ee366a85b2e1e738a19e41fc32421c5031443bd840843820633a406e28577737242529d85e3a677734e622aa414e4702300f6369583b66145396e650b980f485ab152bbb9a9210dcc5330a49f868022a438e29015607662169889237ae74d2b3285bb2d2364885a54aa8323c80ac1298a46145542cd14ebb)).1
private def s20 : State := .power 5 6 17 1 3
private def z20 : Certificate := (decode 4096 (inflate 760 0x2f884beee6e1ee0c9b2fc54e83f838f887121310e240d083fe54083fc3d381f828f907120a9066c9120cd912207fc58b4078302d00ff93100ff106003e066f77c14f6ef828397b12193de06006537e0ef06fc1c4a57818cd2f031825e06cc2fc1c66405fc40c2cf829f19f052f93e161d1fc3d2a3f879647f18091fe9289890059c3f881051f0b5d0fe28d43fc70c87f8e210ff4270c4802741fc50507f8e820ff27740fe2074f90a00fe67dc0c30f7829d5bf0f33c5d143b8184d6f053d37e2856890159b061d1be0e0a0dc0c1ceb818116b063997e206d2fcadab06152be3e2a890089512d24be5f2f57610fa5a3dac44106486e9df2d3dc14f711469de2a5df36c414b78525a0c4588a3f020ac0a0ea87581a77755c4d418178a6aec8af0a25418216d5cc24376f2acccc81f903d0ff0f0687e16350fc14fc47830b447121488e24027e0fe0e0319aae0c384bc0d905f8536c7f100918ffcc3b39026c9401c1862ef83bb57f2741f886be32bc15e8bf8e28a24073cc184b963cf388c9f91aa6e649831e386028ba25c70316db8fa1f8c2a2242a47c28c9956e62031174690e0610c5ae30aa089001952f97b82268f40c4802557c9adff2940c48168d37d8dbb064923e06cb5fbb9b6819b23db7323d2fe466d83330bf070fb5e6a883fc58f25fdb2ae067a2fea09703542fddcd20bc152e3f7737fc8464ff40a703428fddcd3fb05c8f3b5444816c38199d61120410e6470f12060ca01fd0c07323f64ddfd03bc281d065dc246cdf7734fbc4188afe9e312fbb9a0af8a39664b28313222ba2fc98973512d2df3323e6259fb8ca0d53eee6933e56b39da66066389ac53f299bcbd5ea787a8e3077964f10d3c41b5e414c4d486445da685becbec2802240569c1599091087e400385af60ae6a5bce1459829aa1072840198f2b63c8ea2d18518a0c8b2fc287906652fe3ae9990fa0c0c13d55a70576424f5134a23f6a87850820cc0848be344f840d63453a73e6767385166763383b526429858a67693838da1c6c847e131035543575313644d40a38916c2f063c44d4a77993cc7f0f0ecedf1122887e30ebada6e6ad581892345989afc3f270ccd5f7503bc61274a1bea0df4327bb9b7255d46827195a468e3082a421453202c1561321ccd5670706a3ddcdb8ca391eee6ac650e87e203e8e0fa0c355bc65e9558ebb)).1
private def s21 : State := .search 95 120 23 3
private def z21 : Certificate := (decode 4096 (inflate 919 0x1ca0ab881ae2064ca70460af0b6491e5057b8fe9273819b79c19c5bdf42578fa975aa78f9260623d2b860644c600e0a778419e10061bcac6f1835c54d707ecc35e50b6a37e0aba8490d8f063ac4d4ad7819a626b943d5923325845d1687a536e0a4489ad8bf4703d6f7e1b982d13f3f77bb9b1bd76ceca30314c68e91347abddcdacd0d66afb83a2a641d85b9676db838c2347d84176103a8d0aa340581430b53a0ac9574f7993ad3f051bc38965fdaa2e0646842047eee6d91e16a99d9c2245c0fc6027502dcd51b035c4c9350652eea32af4fbb9b3f40a83f5087852020cfe818f6346b8412e10a6f32bddcde92a5a4ab48d0305eee684950ce7e833e4067dc33e3ad38fd5e1ad48299646878790616818297a0a9d8a9de3a37954f10b4c4115e41342e2f9d8cfb4b9ddcd637cb6eebd4fc744eee6f4c11f4d38c20b13539c1db103d387e420c9405a426a85ce0e50766804ff0f41ee1ef4a0dc2c25066b66ddeee6b4c11e2f773724a9f8f29e1c0f47bb9b7194423ddcd68ca100fb59401a78a38d96a6ad79f4e8d50b9c1ca14376eab8beee69b5e7694890284f4a09cd4a30364424c9135fc68182f773624ab7870723cb98710a105c842e264d1829c210e0992060addadcf54f1b11d2037b59d016bea9a412e47342c2f9d8608406e42159099a0a5a82b562a578e25e4d5f43ddd15376cc8cb3c898b06f3403ec20c93b45c1da35b63c50871501c1d9b0a55c3d170f9a1599ebb128ee2409a693a22afe9b6e94d79595f702f8eb8eaac78c10eaa879181f500f8e2dddcd9908b690ab87a2fc33a054dd6c7d6c386a0db9a830feee6a85e0a4689a8c3eee6ce69f33b79d28cf2353f109eee6a4790887e803ddcd48ca36506e9dade53282b4ec6f1d4bbb9b92172c2817a89d10a0a6c9d99e83375727cec06afa42422e8d8ea36328da260eb18528e470245d00a11149cc5e10908cc5190312520f70f01ee2743e8d8ca36788598e47023119ddcd177ea02f1f13bb9b68fe201e1423d40bddcd18f215be76604c8f70f65ee27421a43ce1e53f0d003d3178c558eee6d4c604561552039067b424f5134b4c501092044d631a084c5293214cd5c70776d4278b38d886900be25006d4859f428008a011276c7935d9694851c8e0487bb2369a0ea68329a308dc0558b1a531e308777376421f3eb69cf1d63cfa9a0aa6d5d58d1aaa9dee6d47cab8cbfa436e1e0be250011403c42cc6f736d34154d2842e4464bb2da1c6c843c2065ddc4a0ad3b6bc74ceee6dcc5330758d2aecb48da46ab765246eaeb050c1d0307bf842629583b6ddcd99884a625082c891ebe769afa13a07500c905244d48f3fa69420b01561776d3a394ec2f1d13bb9b33144c1dc350e32a236a1a5719611bcc014c2c387bddba952aa12ecb88d88290f76ea54aa87e32e2904387bddbabea537ced5902a2c2d02)).1
private def s22 : State := .search 1805 2286 23 3
private def z22 : Certificate := (decode 4096 (inflate 697 0x588405987071793e2a7489034a7031f13e14d2eb22790c7859f2cc708ba5ad68f848a6f46ab120774cf959ce0ae6d0a9e2aa9818304f074e6c37c94848e74a11819b226952accda103783beac099911e2e8963d410b9347f10c70372424e35d3244d48dfa1a1ea1c92844d695a7dd556705774c9a99398283a69ba528e168d9a946060e57bb9a20f9195f8807850566a8181bca64808300877070c4c12b34861f636368f84e0ed8819d210548407a328d07c750707204207f1b5ec29772b9ea3a50159c1da2a9a8903a746ff485ddcdf17c8eeeb94fc754eee6a03e301b83bf206188f2251f2947c810f2b43c600707154e556b76ea22806b0ff41531216521a9175e0be0ef1849ee268923d55870b504197d031e468930813c38cd080fc655d0e0321fa00f9301f500fa14a0fd056ed567a9d90bb6149bf0ca055395e9f5b2576ea148f2d23c3cc3054840dc103104382f2109c84152808c84f5059cad4fad82d4d5411212d20e5c898b02121b98aaa06e9a505e1e8982aa206288701e7888940f637382d2f9d85c9d992244b6fc3dc7b573d6da70b51bdcdac7adfbceb085940cad087a40d293244c174eb0819821080818ee905b88356ab4c474e8653962c41c1032042027210cc848d05354158b1f73c754f20811647cec5ed6d4b0611d20c9060a48539031b520430b19ed65008a01aa0ad1add7d3f310ecc7b2c991cf5542fa52726c9990a3c7eee68e2d4b5531cd5836ca43a66a9383a46aa07e24a051481dee2500e9d18a0ab9a55dd37314cc1d9355cca56047883b3614eb87b2e1e8b975dd0d9945d34691b82322504889a3a747a8406e62dd83b26b75f4f4c5f30748d6f328ba68d2370465ce8a11354c6821216a4c9e305224ed6eee6cc84293142d42ee9098b66ab7742665791b344ec8f29922c1cb0742c1d331553c748f1dabaac31214440c754855c3dc7d0a00d2905387a8e1e959122e81a77040c794815ee2740ca69d26aa7a0d008905344d48f2091204a70f51caeec858021eeca68d8e290a391f19491ba92b0694869ee28008a69a26a479fd34e105c903d7cec329583e7d6dbbd76192aa1dbe767dca56302)).1
private def s23 : State := .power 5 6 19 3 3
private def z23 : Certificate := (decode 4096 (inflate 574 0x23210e9f5b06d8a2c4fad817455debb099f5b0552f0f9d8268535dba8a560aa1456abab0f14e02c15790313c38770e010ce2a3383ad20625bdcd0ac378e3bd761b9827660865bc5137150dc1de50327420211e41fa8830b00c15bb153bc8278959c1797cec55ca8070533c20f7080cc9518cf9f93e3ac3852060a76828d6367285ce0c50749cf80f1540c0c9f08094790f3d4ec8429211746db30764c5608af0f9d82d304613e38b78eb9e7d4004500353119491560907c752f1d53d068009a68573007cca12ec9c98856b20377aec54c2822b3d8108f2423c852abc2ac0a890752f052527e5af1b38ee169683042b87c830953f1d64c0c6e1f94ef86c1f9fa1e14e0831a2e29e818116f144dc566f5e0dc3ceedd43b9e28738face0ef4819aa10148f20dc70a58c2da3057840da103287ba8cbb9621fc221890d21c5b2fc3cf7e10bc29b7b823c7c6eee6e66957b517c82bebb8703e8042840341f276040d01033742c77181bca672af2f9d8ab0f7cc2d7305334205b0e1ac38144f9611e1ec18289e36668586e1e959c2ae54c7e8286240d07bb9b4cf9181f6bcb4ed6caf181bbb9b31e4f485c9031cd21c30562d6c0f0f6dc41ab0a65c8e708b93ae60acc818961c0b07d041f1c6bc82be909087662199a24e7e11890b61c430fc61c75021c14b1087240c7f487dcb67abb8d8e6904b8c39ddcd7989b276678e89ddcd998cd1c71c29c2813052f414a50533b9e38a7965d92d31811944fc437cb08fe127c74eeee6ac8431217cc55ceee6dcc4233144c28c6f736d34691b65491582a8702e740da00ea362c8d8ca48b148cd487076ad42be84bbaea36a9ade650d765246f54139885a624882e48993b53c748eee694c4913b43c7202c020414b25543b7cecfb94ac208ab)).1
private def s24 : State := .power 5 6 23 1 3
private def z24 : Certificate := (decode 4096 (inflate 1052 0xb1f5b0b83eb60b314581f5b1590a1f5b23582aca0692819ca101d90842425c829120ab18f91e530470cb43e76114682925484791b2807d0011401646c511b823062062858ce30478ebbd760a80b0d0f2c6f9d83a7d6cd80db0f2aa099501560a214d985a660ad4818d21c0b9d0e636368d99216138a411687d6ca807f1831d40a70b48cd4f70a60ced270776d427885afa8636f9a55dd0d995146cb13563cfa9a6885c08b83e7615a1035870e61c168ca129887cca66621a98e91707d6c2926412830aa1c518469d090320421bb0762d42ee86cca8a36f1a55d90fc65446e08c18812a16f38c31e3a0793a5600622bbb9b1212e4d4cf20bb2d23620a43ddba8580185471403c70debb152ac694861c500eee6f9f5b075db2f9d9ae1741cca5545af9dab76ea14ac0b0b488c2476ea309f4247ca98f0f50c14b50b65c3c671813d0e80158128e5487daa0e06c0992520c27a41960a6a9a90e0ef9a55312f3172c1d5355bba3e9a648598f51400ac094729143fe4d3c5f17ddcd627cb698ba0fbb9b33047d00cd085240c79485deda500ca698a6a17a1d34f93b33c744eee68cc4594851cb6ec99811707cec1b438331948c651a0f8e15e3aa7a0d001b4d0aed01ebb0f4655e8f850066a3b8f9dddcdf8f22251f90c4852b074cd43329598b260ed1addd915245581dba8c07bb9a6079d81606469d9aeaa1795d317b0e3e4206d4800cd4ef1c63bb9a1217cc1d0355ccaf236f1a55d90bc65446e08c18812a16738c31e3a0793a5600626bbb9a521314d5cf26ccaf23628a420e1e776ea673039a432f513a17520e7b6a005a62b1addd909c650521eedd42c00c2a38a01e386f5d8a9562ca428e30077734262133eb68debb152ac694851eda9a1098a06a0df3b074fadb57aeceb232a984eedd429587d4a6f9d82a585dbb9ae7d6d9bd760a56058585991208c70a08c2dc3054840c7b1b1b46dd30758c2847238130e7e0f773552f056ed28870b2df855f26a62aa1c0fa01ea0a549d99e83403a414d13563caaec959115c1ebb13d21ad175b1be14cbdc09eaa438582dee6d37bb9a32545500f9085440c71484df12740ba01b21633db5001f4d2c4152355bb256445707aec3521608fddcd113cedeb033a4d5b74a5bed45f42a693a109c990a60ac1a801f6c0f7737e421490a96ab5f42e65554849caf32a2a438e1ec3db534e10b8120e4ec182bf62af7965310f99435d925310aed037216a4243d214a40d2b4ae505ddcde9087662e983ac6b776494c52307822c11b5039ced2303214d4e75013cb6eea687162103ca416f6b3a06534d93b53c718eee6d4c4913523c7208c34bbb9a20fda81eb6378a29ddcd78caba1da72c4d5074a03bdcdb28084c52b55a62c63632a424f514007534e13543ca69a509d81e41b403e6523311446c6d0a801894eee6ecc4893513cb38ca88d8bab6df3b54958449ab9ddcdd989a276277737a6230a430f714d05af9dab76ea2afe1698ba6a1995946dc350bb2f290a38c1bd76609d81ddcd09886cfad86637cec9b94eb8411b36c3caa65e3282366d7b9b57cec152b1435be3282366d7b9b57ced5bb750a55484c50355e32fa14376ea9aaadf3b26e38aa61abd761531abd76758a2b0ebb65f3b5aedd452c5aedd5d540be7655c80b1fb)).1
private def s25 : State := .search 5 6 13 4
private def z25 : Certificate := (decode 4096 (inflate 928 0x6fa1007052e769870b18626c1e07e97e0ed52fc552a7f8e894ff2c054d9202bb98ca6c803f0be0ac74fc7d6c7f900d26c803c23e0a49f9069ef0b5bc5d16db818c8df073197e1e85f38960c2a17c1d7f880745d18b38186d4f050f89e1632b320a2e97d491fd2588903d470308f71243f9f88e0641ae8f6a6520fc61c112029060c22a9b43113399a033ef3818b9ec1f830f59f0a4689e242567c2998878906ccf3b1e2fe0e931fbb9ac319b263c8d943d9c53066b17e0ee91fbb9b233830484f3b1e1fe387889079c31215a3e94509b21c63066fafe58d18324d7f3e51cc837662245d44af8383487327745d14439935a2e9043cd599120981e6a7489001803f7735f526f88a96dc356fbb9a447858ba0cc21fc987735384481ab7ada860c085bd558306091bdee6dc80c1beee685ad7b0927e70d73b6ec0c2caff09de142a832ee120415cec5bad1bc7c1bfd6bc7d6b03d7ccccd1a0ec650ce38295a268cdf2d364478fa46060f43c55c3033644d27f11160091134701e2a8181983b40385bf60ba486bd210108f285ef031b9de067717c148a8f8294dbf2d56dcc730638a7e28a4890fedc17b58356f0a53418c311465e10b091b53d039eca39b3ea78a9a606224fc99270b625cdc705054065ebd8ca05f03fd4181ff4220c48d06f829c01f35361fe381e89185bf144d448d25f87bda2ebccb3047eee6eb1e16ac8bafadc2c07d2803062fc4576df930ee6aed81bae1265b13e6126cb13ba125789a2ccf5559c2d9906534242e4f7b9b54f0745424f3134b13dee6d13c1c6e1f7736f1c98832333647aaa8e0a6289a843f4323d4187053644d4c1f9015666d0991f954fb6ea9dc6f57aa3d58f00650029313ec50debb0540580cb8eb9dba8a560cad46c82b462a879037cec1580212eeb28d9c26a87a0d34fb1837aec9b0fc9054fad90bb7514ac2af857cec45cb19ebb0a96064ccd706e62248da8614776ea16006105bdcdb400b4c5231f43bb9a93117529be760ac01097753521271843bb9b93150c7c0eee684c5f7266f9d9b6ee699f5b1980297cec458a2ac3a7d6d2bd7632aa97cec2a5895dbaaaad97cec45d42f9dae76ea29581932a7cec654cd80651b2842deedd44af9d95255826806482b8695c6484c5f72a6f9d9371cd5ba6a1995946ce13b43bb9b131204d40eee6f9f5b09b7734cfada37aec15016109ddcd198a26957646534c13b03bb9be7d6c9ddbaaea537cecdb9617ceceb77374fada57aec2b590217cec799196196ee689f5b2176eaf22aac32f857ced0bb75227d6d0bd76799196116ee689f5b42f5d9e65c9f3b3cddcde3eb699ebb15314aa8059c98aa8a5603c7cec59ca562e76eab22acf5d8c959df3cc8d3e762aa217ced73b752c7d6d33d762a63a7cecf377358fad933b75591f15314ac054f9d8ac2ca527cec56165293e7659ca58a9f3b2cddcd63eb6c9ebb15854b122)).1
private def s26 : State := .search 5 6 7 4
private def z26 : Certificate := (decode 4096 (inflate 322 0x4f83617fa08b818e532ff8e3253f035119e24014833e0c200cbfe385e4fc0c38747fc4084d39b2080c9f81835547f83978a736428947f050e248ff07313c5ff1633a45ff1c3307e064421cd906600fc0c32d577d2cd2bf838351a7f880dc97121b12e2403402fe3e5f1fc28b69f85acd3f05082666c803429e0c0e191fe56523fc60a23f83829b0ff90130ff23061fe309a1fc1c02f60fc15c60f818744336408303f051d80e241840cd90e003fc3d5ebf880797706171de06383bc0c7ab781818567f8e3ccff162a1be0a3360afe1e5e5fcb97536408597f234d4d90cea9b20414bf96b2a6c81412fe46f29b21d65364005097061785e069c2fc2830bf879217f0f182fe20902fc1d7e9f83b3d3f07000e8e70624b3e0a1359f9474b3b1b326c85264d90c8c9b2080c7f8b11c9f056b27e0ec64fc1db49f8a9a8ff1c151fe2c6127c14269383000a44f85a247f18711fe2cf427c14cca23fc725f2f97cbe5eaf04c18fa5a5f3b5d6b7)).1
private def s27 : State := .search 4895 6480 229 3
private def z27 : Certificate := (decode 4096 (inflate 425 0x212fc9ce5f7b7b4a0c32ad096d90461e0c570b45418435a72c0c276f297a05f1412c0c585f904d0cd8729585e5063e4451b654cc240da02265f7ed1d085e2b3955a920c1cae22ac6cb859ca0c36c7a960619b7b8bb02f8a116d9395784e0a0d2bc28554579753225488a545f1412c0c785f93a8a0c1cb7a0a0c2aa22adb17eceb9612292fc9b0806db9d2c212831e2228bbaa461205e098338f385d44fb800515e148a8310a228fb282aca89b811606d18484ade4283022eabedd544f38035588851145a5e2ae581932c444cbefc382f9770543b0ba97fb4f385d90bf7412d3c7c5f9032e16b28309a9e3cc7916060e0bc550b0330673fe37e99e60701af1c20c0b2bc7cab03066281a978534a0c7488a32ca0dbab86a80581a06121f67c3d79060739e15af746871421a78e8bf2025c2d25061153c495a42c0c1ee78fbe6066fed7fc569f94c061ab00fe442a2f8c09606898487b221cb7a0ac6f3859f20c374fc7573030cb3e476430001e3090b0be5bbf48d61039fca0ed3f3f73c28b9cd67c3e185600182229017c61f3565cc0c67877b4245a9f932ce0b382c1fe268bca02b288eaa36606d6848499f149bac1bd58676c328354fcf8cf0a6641bb2ac0023b0c67838953f3f33c289906811580039c3a1a12214fca6fe002a986710c)).1
private def s28 : State := .search 5335 7056 239 3
private def z28 : Certificate := (decode 4096 (inflate 426 0xfcf24df4370b437f95f183ac0d3b541ad592b032944530af8a056aca5818ca9eb1848b0bf26df9c2228302c0c7fd3a2435bf0805e05c7b01bc541b031b97e54eb85b6aceabc16118b091097e58cbc1680c96131418d11144dd5430902704ff83a3430ef1a001872fdd274453b5c4d4187a5fa3e28734f1717e4ccb858ca0c3aa78b2b445d685e3e05819032fff13f4e735e008ebd0af96f24b5114695e2a55f36281c978514a0c6488a22ca09baa86e0f981bfa121767c3c79060539e153886201eb0916d68ab0329445316d2e588c9114425e3ec581962c450d9f0436cf96ffd3d79ca4d218822ac0c625f950ae16f2bf6dc0fbf58c24685f956fc09c12fe35b9063bc4d1994475e6490d5818a228f4bc55cb030759416178528a0c4888a3aea0fca37aa8b981aba121967c3dd906abc35580d4bc54cb030659412178530a0c5088a32ea0dca3baa83981a3a121e67c3d5906b2160e9617151585061817e8217853f28adcc4fd0f7134b33e3059b65780262a290a0c302fd0c2f0a7e515b9e8fa16e269667c60b36c86ab0001f67c60f3036f42427f408b3e1e6cb38ce16cc830a53f29a230018e78a8e6067bb89cf06338287c9f23811583ccf8a3669699818c70f045835ab0a6d819e0fa45800833031f27e4f223000d53032a986050c)).1
private def s29 : State := .search 5555 7344 233 3
private def z29 : Certificate := (decode 4096 (inflate 455 0x36e1226bd22f378151ec06f1f7ac0c4e5f961ae165ab1e740d8442c247c5f9032f05a0225854506244451d7550c2409c12feb25eab56c14657a69de702fdcdb5e2a75818acbf2a35c2dd57ece81f6ed9848d8bf2cd001f7e68b090a0c5088a32eafe8481bfe4f89a566660126981b0317d68eb0376e79af0a75418b56165514e5061b17e92978534a8a62ec644a1114c0be2805818bd3f271e6268d0c2b001bb79bc236123dad156067288a52da7cb115222884bc544b033c588a17de085d9f2dffa7b659433c4d2b3886201eb9b2bc54ab031497e542b8582afdb703efd63091a17e55bf02704bf8d1e418efacca23af304af0059506296736eb9848da9ea9ac346121217cbb82a1ac2fb439419a7e82e78507326cf8a4121ac1797505f1432c0dd37062d590b0328445302f8a0169679818af0ef6848f53f2059c175e604cc243a2f91e803d910a0be300581a06121ffa0759f0f4e59d670b364186bd380c35580c4bc544b0306dd41017853f20c5f89a37280cca3dae05981a5a121c67c51550d560f29ee1ac3fa121b67cb7fe9eac23b3e67838e53f3f33c289906a8980514f17a7e4cf3858f20c3bc38f53f1d2cc0c1c678aa66070c2b0001ce7851720c6789a23280933c1d4d540cc0e72ab000d53f3e33c285945067f89f10822b04a9f900ce0a0769c14db83d514ee25ded34e0b245800cd3031d27e419200996050c)).1
private def s30 : State := .search 5555 7344 167 3
private def z30 : Certificate := (decode 4096 (inflate 442 0x25a8308cbf27355f9570b8015c8b030bd7075060eabe28b58188cbf27354186a5f93b2a0c0a9bab56705060de2a0d819fafbdd1de3c6b031e97e419d2544504958198a228372c0e1ab5deb1aceeb85bea0c2fad1d60619ae06b26af8c15606392fc9d15061097e4e7283544b6278383c6f0a33418d31144e041f786ed516b0366c24235c35418138a52ec0af0a7975322e9dd0be47af2bb46060b1bc294d0624c45158105de13b541ac0d1b090f5715506056298b864bc28e5f7c8aa775af2b9460619ef048df1446c0d4709087783b5c4d58d570b354184b8f4ac0c215c797505f1432db0bf270941a690c2c72c457a1c37e4c1b8581a0c3fa78aeb43581834af1f2ac0ce597c20fab4e581898bf2cd019222829bc356ff10396e1656e69be28cd81b4ee00da59d6067688a555f181ad2cab0314d3df3091717e4db73a44506258188ab4c5819a32f4686382b06dcb96e0a79bea6e1626f19be280d81bf6e0b5a5b56066a88a495f184ad2dcb031353d93091917e55a02c4450445818a31e0581cccaebb838777216ec6e58d0628e73babd848de9ecdac256121c57c8f08c5ac266f3651117e84178518a0c12c8a8761757f424552f73c2004ad818f1bf1c26c0c50dfa0e057b090dabe57dd08db438af8a25606c584842da1db794ace8b8598a0c34c7a160618b780b133331c687b0c)).1
private def s31 : State := .search 5665 7488 233 3
private def z31 : Certificate := (decode 4096 (inflate 429 0xeb848aaf4d3d9605079f6bc7ceb031597e4c6b8586afd9d03edd73091b17e55b702680b16161418a111465d5030902ffc9f134a956668366eb70283cdde1db0915d686b032d445356d29588d9114725e3ea581992c468ce704302f95f05fd9bca1df5944af0050dc8ae0eb12af96f24f5114695e2a558183314094bc29a5062a445196504dd5c35402c0dfd090bb3e1ebc83029cf0a99a00575a1ac0c6a5f9f6294b090c2be578409e44222f8a31606b18486b2210b7bf2fcf385b720c2b4fc74736c9bc35601aae32a0c52d9e1173091753d535868c24242f95efd43585f687282b4fd05cf0a0e7099f1482578028a8310afbb74cc24754f44d61c3090a0be5bc140d613d79ca08d3f4233c28d989d7981b3b24bc28a50632584c54541418405fa139e147ca29739bf42dc4d34cf8a16607af41296066488a472268b1102228f73c55f30337dc4cfda39c1434cf95ace0ae6dd59102e283162c2c2a29f20c374fd25cf0a6e515d993fa1ce269467c51550d61916060cba835cf0a1e418efacca02ccf074b5513303636ea18601853c4e9f961ce165c830cf0e35e9966060c33c54330386ac0006789a21cf1f6cc0cb77129f6867d79c20038cf970ce0aa6ac2eb42a7854090a3382b1ab0dad929e15aa21dc49bcc29c2e44800eef4a906cc006050c)).1
private def s32 : State := .search 5665 7488 179 3
private def z32 : Certificate := (decode 4096 (inflate 427 0x44d060a778fd114babe3075818ecbf270d70ab8aa83096b495818415f1872fcec87fd28b6ac8d818c2f4dd848dcbf2ce495a22836ac0c6b5a2ac0ce57dc20f8bf20dbebcb3be0296e0a06e7a4e12386fc9ba406ee9dac2ea831ea228bc52561206c210b2fb76cecaca6488a2a6f0d5ffc4657a1237e401b8591a0c20bd0ef1e358182caf156ac0c959cc20871ee5818d8bf2adb952228212c0e730d76631b7054dc24757a79d614709081be5ddd5ed619b86c5094bf492bc2895e3b6ae7376574eeade128302a730d5cfc537090e9be465b8285bbc1037c61eb035ec24376d08d70d56715c2c950618e3dcb030ddbc658917c604b031e56a735e70418005dce16e0a6588a4772a683091bf3fc08fe9e2b2fca8d70b0d4185b4f14d682b0306a5e2a65819d2fba01e5698b031217e59c197ab9ef10041de3eedd6fc1179bc0a8e1228d33d6065e88a6eda66b112a228e2bc552b03315889997d00785f2edfac74375286cf827f89a54ab333ac6819b15dc246d7a45e7f02e3d80de2a0d818dcbf2a75c2db56755e0b08c584884bf2c65e0b4064b098a0c6888a26eaa184813827fc195666574dc1d0f9b5bc54db0307e05a779c0bf6123fad1d6067688a56da5ab118a22882bc7dcb032e588c9b3d00685f2bdfb873d753fe0fff0197acdab38)).1
private def s33 : State := .search 5885 7776 233 3
private def z33 : Certificate := (decode 4096 (inflate 408 0x1b3606b3b8036062fad1d606332fd06f0b5848695f2bce842da1d17c514b0364c242391095bc856779c2df90617f4cf3f367c525eab03f482f5c1d7a2b8ea8316b398452c24634f5cd619309088be5dbf58d6183b0ba8dd3f4973c29b989fa512bc015d4183b5c0d64d5f2dce9ca228c2bc542b0306d9410978538a0c5888a36ea0cbabfaa87981a7a121d67c3d39899c430ac005ae8714c5848c6b4e5819b22293c8992c44888a382f1542c0cc16237f30e70508b3e567382bdb36678acde1ab00c571e5062e6cf6ea9848aa9eb1ac286121017caf82feac3bb3d9416a7e8e67852b3130286201b309135694b03224453d9124588ff1345b9e2af98193ee247e62ce0a1267cad670573426af0d56056dee2830b0bf3eba8a29e374fca9e70b1e418578716a7e3a59d699e2a9981d90b03c2fc99170b115cf8206ffbba123b4fc80e78259c14978d46418c7134ad44c07088a53227fb89de268c73c7c730323dc4978319c1420cf91c30b060b09f28a9c8308d3f4233c28d9452678fe90c300df0e334fcb1670b764185b8714f4c33ada22c0006b89a24cf152cc0ce7713ee31a7059c1800833858320c2ec38eba724582ea121b27c402bbd91219a7050314e0b01560011509a9302050c)).1
private def s34 : State := .search 5885 7776 181 3
private def z34 : Certificate := (decode 4096 (inflate 463 0x236226bd0f1bf264dc2d4d061c5e85f5a3ac0c18d78a8d6067abee74738f0ac0c425f966dcd91141a96065488a56710c3360072df8e07606fbcdade14d683156c266a2a1a0c3f2fd09af0a5d5143593b69ca229c57c512b031097e4e72fbdbca506195684b6ca25790106056c5f709176995b032ac4533de34d88831145b5e3e758193ac47abee7428af91e110b86b293339a032445116578de65eb0cd2ba0c1477c3dedf737cb8b70532c451e378ab375b8106b5e143a831da228abc03714e5aa05606858485edeb28302acac9c305e1462ec0be465599a7a0639d3076062ed32b606abd82de1466831a6c286a28ea0c3b2fca5af0a4d51455060a5b4f9114b8be306581898bf2749736de62830d2b44581aaa5eaf3bc4034ef8793a0c63b08db13b973418246f95f3cc31147b5e3ef58183af00b2bc28550625445158a05d95337012c0d93090f5bcc50604dd543b00bc2a01332f1be2c1477cb477057de856f1f56c0c178171e7b02bd848df1eb58199a2299b69aac44288a3d2f1572c0cd9622265f7e1217cbb82a1d85d4bf8c79c2e01332b07cdf1836db1bf41f80934c0d818feb47581bb73cd7853aa0c7ab0b2a8a72830d8bf494bc29a54531763225088a605f1402c0c7e9f93af31255999609b7d2dc2c2d67e91072fdd3b4452b5c0d4185a5fa3e28534f1b17e54cb85b4a0c2aa78b2b445818302f1502c0cff83ff89fa6aa97ab1eb38)).1
private def s35 : State := .search 5995 7920 229 3
private def z35 : Certificate := (decode 4096 (inflate 436 0xa5b266f96f3c31b93d7deb89a8311b2f9d6ac244b4f42d61d3ba17cb74089ac246f3751fa7e84e7851f3eff457424552f560246f1f46c0c1f784ede6f0f5848f6b455819ca2294b6972c45488a212f1512c0cb162286cf821767cb7fe9ebce526656066044f5a5ac0c7b8f2ac0d2b792bc2815063e584654571418585f9f05e1422a280bfdf43bc4d3acf8a2e60623e9d121ab00ed713593ae0aa0c72bee11f3091753dd35858c24342f95efdc3587f66f282b4fca5cf0a4e7099f149cd78004acbe10f9114fdbc65061d17e53651e53c505f9302e1602830ff0e3b4fc7473030799e2ad9819af073486201f39b4bc54cb6c2fc98970b095fb7e04e0bfa122f4fc9bfe0639c14f78d5641897134719e2b24af005a5062a6cf40b1848b29ea1ac2fa121367caffeeeac3db3667838a53f2933c2b5e8212c0c685f9522e16c2bf70409ff57424569f931ce0a0659c14e78d0641887134ad44b0342fcb0170b6159ffe0739c155d0919a7e547382811670529e341906a89580c0b85a0ae7ff031ce0a8e848f53f2059e08670521e3618583fe3479450e4185a9fa399e14aca2a33904f885138adca2bb20c2d4fcf8cf0a1651419c827c4288ac000499f184cc0d4d090c7d037bd1a41855376002d4f1574c0cdb7132eb3f60d53c2869453241b301d27c4019ab015aa050c)).1
private def s36 : State := .search 5995 7920 181 3
private def z36 : Certificate := (decode 4096 (inflate 429 0x1c77c3d1d061f37e8ff0155e868df9606e1646830c2f427ad2d6060f2bc55ab03356730831c7b96062e2fc9b6e7488a0c4b03999b3005bce0ee0a63cbb6e16b6c49be302d81a2ea84dab3d6066e88a4d5f185ad2dab0312d3d8b091897e55842e4450465b65684b033c65f7eaa97ab1ef106bde762fbcdade2a6d818c9bf2c4dc2dcd67e901bba9d848ecbf20e481b3a72b082a0c4288a3ecad98481f4064ce6fd639b0bc55552f569de1eeeb18ee0a43beb6e0a5588a6772e6830d1bf49c0882f43b2fc80d70b4d418474f1ce3c2b0305a5e2ae58193339a01163d8b031a17e55bf804ccbe6f962ee166eb98ee0a5dd9b6e0a6588a47726683091bf3fc08fe9e2b2fc98d70b0d4187b4f14d682b0306a5e3e65819d32fa01e5698b031217e59c180cbd6d304019e228b3bc7cbb0339ecc770b7b58cb70522df79e5188a6372fa830dcbf3ebc0ce9e252fc80570b25418434f135694b030785e3ec58196367bf145680b031fa7e532497b76100043c247cdf9336e0a5588a67bc49bef48fdb375c2db5e857c61ab037adc12b4b72c0cd911498be30a5a5b160634a7a8612302fcab827f89a08f303a94bd56095bc28adc237c8f9e14dcbeba95c2d418cd9cceb561235a7b16b099848745f23d0326b0d1d95d4405fa185e147cea7d1ddba2acccdf38)).1
private def s37 : State := .search 6215 8208 227 3
private def z37 : Certificate := (decode 4096 (inflate 455 0x116228bc0b8e1228bd2f7657866e7caf1f2ac0c725f900ae168ab9edc0da078c24785f936fc0dc13fe35790627c4d1d94674240a5599a1b9e5188a63bc6ecbf248d7d55c2d55060a2be301581a16a865a5896065888a585f1822d2c0b031fe1d3d091da7e40738299f07332c040df2eee876b81ac9d719506396cf08f9848ba9ee9ac2c6121a17caf7ee1ac3fb379415a7e52e78527384cf8a512bc06ee846b86a83072b88a8310b2fb74cc244d4f44d61c3090a0be47c140d613db2ca08d3f4233c28d9d867c8e710c2b00dab031ad692b031097e85656cc243a2f976803d910e0be300581b061210c88759f0f2e59d670b764185bd39cc356004c217366cb85b4bd02f8c31606f1b8216acf98197e269b67c50f34b1cc0c5b8773424729f900ce1702861580465818c8bf41b2ac6121a17caf7e18c884d9f185cc0ddd090cfd02ccf878b2e63385a320daf2b00d8b0358e842f0a61418a1617e514b90619a7e82e7853b28acc83053e85d89a56c88222c0c505f9302e1602b9ffc087382bda122d4fc996705030ce0a5dc1c30ac0c0bc2805063fe3479450e4185a9fa399e14aca2bd3efbd861580af385af2c673c12ce0a96848953f2c19c140e5382d18b04fc6a728a2c830e53f2933c2819450a4185537e28728a2c830a53f4333c28e9453241a70600036b744f9694e0af2aa49156001427e8227853e20d603f6b18daf)).1
private def s38 : State := .search 6215 8208 179 3
private def z38 : Certificate := (decode 4096 (inflate 464 0x1eb7e385d818c5bf43d8aee121337cb8b7050f778286f8a03606838485eda15ae06afcab858aa0c39c7856061fb7aca0c1d17c514b031917e4e559995cf70747e6f62e7d81de3eed81899bf2c2dc2cad63e781ba4fd848bcbf26ee813925ab0b2a0c7288a3314858481b6e4ccbe8193b0b2c065ef78400d7b0311b7e85b114e99db031337e38ad81b2f3e378529a0c49b081a8ada830ccbf416bc29d5456578eda5c88a6c5f1432db0bf270964edea283092b52497bce10276fc80f7053dc452ddb31e5db7053aeccb70b0b760df1846c0dc7707ad2d6b03234453caf8a356ac15818869ed984898bf2cd0192228362c0c695a22c0ce111454925ee38406ddf145ec0d9f090f3be1e2e831cec276830777296c99be5bcf38c4518378a837fb780795e146a831aa2289c503ecad9b829606a984866dee283036eae1bc85e14828340a666e8d039ef0a4f4188f1145ec5cf0914de9b779f83cf36378a93606286fca8370b7d59cd782ceb5612252fcb05782db932c292831922288b2ac61204df942fbc1824bddb0800024ef0a27418c71147fc137091d5e967b2c0b0f3ed78f9d6063b2fc98d70b4d5cf3a04c23e6122e2fc9b6e04d01e2c222831c2228abaa061205ff9be2695914ccac0075c2454df9516e0a6988a4bbc41bef74edb335c2dd5d857c50ab0372dc1cb4b52c0cc911488be30c5ab2160630a7afa122f4fc9bfe7789a0c730380cbd9f38)).1
private def s39 : State := .search 6985 9216 197 3
private def z39 : Certificate := (decode 4096 (inflate 453 0x11f794bbd16dc1537091d37e4c5b82966229aef1872fdd3b5f4d70b0d64d5f142ac0d2b540ad594b032a445322f8a0969645818a29efe848bd3f26ff9de2682824bd56004bc2402b6830e9bf295bc282dd837caf9e1fae2eb135c0d418f57dceb961229a7be6b0a9848645f2bd03c6b0e1cf5d45e9f9f39e14dce6b3e1f0299960002c6fca9370b6341860df8e3d606ddb80d6062dad15606292fd0714f98486c5f2bdb867221217c510b0340c2437f40933e1e8cb1cccb0027ac0dbb090ed7035063d58595e3ae1cbee2f97680c9114425e3ec58182f280e33c2819063ec4d1aa78381a690c2b0755f181ac0c5a5fa3e28638f72c0c4d5a52c0d93860bc2985063058439453a4184c9f94a9e1414b1c0a1884e49aa229ab690b2fb7265f4970b09418242f8a01606beaa366966981996269127c5193f3d798095114e5b4f9b3db9532e8b8588bfccf8a2e606ceb80669629819a6269227c511303d7a082bfdb2aa743755f4244e9f8eb66067389a53e855b8946268f63c55e303a895806a5818cab4858189d3f29ca25a121867cb9a7050893e201027c51e3036e424550d58013fe5bc60ce16f4c493e30c981acae0f1a5ce5580419c14eb134cef549061427e8227838ef013756015270b12418204f8a3c6069cb8346d924560437a38830cc3f43df0e43f2980ab03a8f8a0c606f4aa6ac6a1f9ff2eb218c71582daf)).1
private def s40 : State := .search 6985 9216 163 3
private def z40 : Certificate := (decode 4096 (inflate 458 0x68089042d66f88a4fb67bd9aee0a63ce36e167683074df1816c0d977026d59eb032f44536af8a1d6acd5818d69ea5848c4bf2ac2172228232c0c758f12c0c8997dfc125eb89820d01120c01e16fe830ddbf1c5ec0d9f542ec0c62df8e3b606266fcffe08b84878df23e7853bc1b57c616b0356c24336d09571956765c2de50617568cbf3b784b842f8c11606242fca6092f5735e20d0b417e22897bc7d7b0333e5d770b575f8770536e5cb70522c453db91341870df94e045f4f1997e58ab85baa0c35a78c71ee5fea5e3ea58195367a01663c8b031c17e41c19bcbd56158280c01120097a0c236fd08ef0a5778ddf2b1dc1427b94b64f7226831c767d27ec245f4f56d61ab09092be5d8452d61b3b2b2888bf434bc29c5d8c8b873d7540c24553797aca4a802057466df902ee16ae830e5bf1c0ec0df75456c0c45a626c0c50df94e05fb090dabe5bdd0cdb424af8c25606a584862da13b794ace8b85b8a0c2cad1160614b780b90cf91ce266e28181103061803e2a00890053d0601276064388a7cdf1836db1bf41f80934c0d818feb47581a773cd78506a0c7ab0b2a8a72830d8bf494bc29a54571763225088a605f1402c0c7e9f93af3133899a1003063fd89ef0900a3a0c3e6fd1d6f0a1b7a0df2b2dc1439b9037fab8da8315b67c95ac245b4f52d61b309098be5da054d6163a1ba8c0bf430bc29f9fefa27af33797aac7b02)).1
private def s41 : State := .search 7205 9504 193 3
private def z41 : Certificate := (decode 4096 (inflate 460 0x9bbe5c7b82827621b37c615b0355c2423b95341893617d752b85ae6abe5d9d354451c578aa56060fb28292f0a49418891147dd41d757f5c073037b42434cf87c0a665823d898f0900b5a0c326fd0d6f0a33418386f91f48375c6d736b86a831ab398462c24434f6cd6113090f0be47bf68d61dd8633c1c529fa099e15229998021db1937e589b8599a0c24d303606c3aa1d60633c7b5606352fd2714c5848415f2edb84f221e17c518b0348c2431910f33e1e2cb1b4e17009996000386fc98370b034185f8f5ac0d5b546ac0c738f0ac0c5c5fa3d95d3ba17caf401ffa0499f180cc0d0d090b93e201627c8e710c2b001db091597e55c935445256d215f76e64ce02e1682830759f186cc0d6d5474d58930338c4d284f8c3c60724af021af0a3541838af91e102f6f29418396f5e418ef8c59c154d0910e1d9558614243e8f91b8e17642b06ab84a8318ac2b2e15bc058967cace70539c4d10678aba6060f13c1c1ec7852e20d642c0415f2bc2046de82830759f0f56418e78369c15d5091561dc558766eaa28332f9aeaced919e0ebacf337b45382b4a1224c3b721201862017d8633c1d8da153c5553031627e581385912fce3ebd1900364fc7593031c27e822783b72121d47c8cc7050923e47344028b3ec78f9c606330fc81470b5458e04805642447c728c0ca5134c63a448228c0c621f9630e16708340104118197226952b0152b64)).1
private def s42 : State := .search 7205 9504 157 3
private def z42 : Certificate := (decode 4096 (inflate 454 0xe01830c2a6bf848def48fcdec54f865bc55db031337e405b85a5ae7cf02749fb091797e55dd02724b56165418a51146629f309036dce997d03270d75824bd5c3788052d6801fd09ef0a1f7a1df2b3dc1438ef8783bfdb96b418ab9ce7ace1234bd30eb09ddd2be47c946d612b79c50f8bf474bc2965060ee459386baac6121ab7cd2667a8d01503e57ec0cdf114ebbe303d818b5bf3ed88874c6d818e9bf1c16c0de79b1bc298d0628d84f5454d418465fa115e146aa2a2b919126445262f8c29606322fc9dc5d8b7b0a0c282fc8269332bb2e0e0300448025e8308dbf423bc295d060a3be5a3b8284f7296e16e44d0638df7a4fd848be9eadac356121257cbb08a5ac36743651917e86978538bb19170de6ea81dd4e266e281866d6b01fcfb20067dc141677850ba0c7388a3362bb848daf48bcde05c7b01bc7deb031b97e586b8596aceabc16110b091097e40cbc1680896151418d11144dd5430902704bfac9ccbd7f1e4420e06f01fca90306385744f7a35c451c778aa76067dd9b6e16d6b3f3c937de91fa2297ae0ea0c2b2fd06f02da78c4bf2c65c2de5061b53c658f62ff42f1522c0ce17de08fd3f1d3cc0e8d3337c3802008ba2def153ec0c0cbb8282d6f0a1b418eb11467c167091a5e9879fbc3b73cd78a8d6062d2fca9570b155fb0807d02a612322fcab4004df942c23c831de268cca2db750299959eb02)).1
private def s43 : State := .search 7535 9936 181 3
private def z43 : Certificate := (decode 4096 (inflate 486 0x700f8f802241f77cb5f70505ec43e6f8c1b6069bdd6e5cd062cd848dc8ae0eb12af96f24f5114695e2a558183314094bc29a5062a4451965075d5fd701cc0d1d090b33e1f3899a015f0908bbe5cbb82823621937c619b0359c2425b94341883611d7a2b8ea830495f2ec218a22882bc7dcb03075941ee7850f20c7789a23280f53c1d357980cbd60f7848d6f45db122e121637cb79ee3d80de3ef5d6de11b9bc53961229ad056065c88a5f2278b11de268c73c7db30325dc49b8c29c2e0133438ee0a09f8068df1846c0d4709086e4f506375843593ae32bc6af95e10b9114525e2a258183f280933c28990621c4d16a78382c4f1597ab006ad818139ea3848c1bf2cee93a2293b69eafb9d296cc570b796245f1462c0d23705cd5833032ec4d364f8c2a6972f60004f5061397e7ed78526b26af96e74315c29418396f5e418ef8c59c154d0910e1d9558614243e8f91b8e17028615800b5848d4bf2cc21b22295c897f98b38298fb4d385b53264f8c22606a2aa1c75aaa86ac1cb0908571c5062458439060a33e1eb4e693e469382946268f63c55e3e6df578136548c24614f5b6c0cf075566c4f1524c0c409f9338e1638b1a8e0b0c2b015e70b1e5cc67053ae0d270530c4d21bd1c418561fa1ef8721f94d11822cb194e0a69ed04e0a4e89a771ce8830d43f3fe5ce0b00853c1dc59fdf2b21233e3946067289a531d342b001d986e5b921229d2b860632922b00bef3e44d2f9a6841b300350c0d51ba2b018b3af)).1
private def s44 : State := .search 7535 9936 149 3
private def z44 : Certificate := (decode 4096 (inflate 472 0x11022414b59fe2297ed99f2ebb829cf663b85bdba86f8c2b606abaa336ac0d819fa229f57c60eb561ac0c7b4f72c24725f906108511413960626ad2960664d9e8205332b86e14608ba2720e01fca803d477cadf7050f3be1e2ef1bbe1ef683177385b82b2e1232bd34eb0fd8485d5f2deea76b0f5cde28525fa095e140ae464533b2b2b261211b798a0dd997ade4a800c5adff0917b7e587b8291e229eed94f38db829b72e5b85a5b846f8c1360693aa036acb58195a229957c506b564ac0c634f5cc246c5f956dce91141096063cc79160648cbcd2665c57c58396b04bde145e8319e228fd8a5e1239bd2ef65f045e7c6f1f26c0c50df9306e1606bf7740f9d5ac246a5f956740fb736584a5062a445116578c240dbf385f7833997aca4a8620c18895d1054c32ef8c37606b784849df0f4741887616b73772a683070df23e9106228b6bc7ceb03065e012578532a0c5288a33140db2ba6a82581bc61216b788a0c0abab070ce78ace65eae0bc40c81f972060c2407c7d0112008fbca5d819ce229477c503b031337e7ff01e37e384d818c34cf581af742d78516a0c66b09aa8a8a830f8bf424bc2965454970b224888a485f1842c0c605f93bf3a8cf8a5125eee84001203f9fe40801f973ee0a0fd8861df1876c0d77090eee42d0622d858d06086e4f5060eabe47c92344516578ab575b8a06a5e1432831d2228ab282eea91aa3e6069edd33e1eec830aa6f2f5699f6b02)).1
private def s45 : State := .search 7645 10080 181 3
private def z45 : Certificate := (decode 4096 (inflate 467 0x3320ff8486ddf2b7dc1413b10b9be286d81aae1211dc99a0c69b081ba95c6d7355f2be49aa22892bc7d2b0307d941c978524a0c6488a2eea09ca23aa89981b1b750299958063d8196e229aed8baf47988a346f1526c0ca39c75c2df563e49eafb9d39445295c054185c5f9f594714f11a7e4cb3858b20c31c38cba6aa97aac1a778a97606066dc1416378509a0c7188a3302bd848de9ecdcfe292b792bc7c2b031717e404b8584acfff022ce0aa6848853f2069e09270b2acccc28e830095b030273d47091837e59dd274453b6d3d6cf3a52ce32e16b2c98be288581a06a839a5ba6067589a549f1414eb6890d5600c5b0303f4987091037e41dd3b4452b6d2d6730862ce12e1612830505f147cc0dbd542cd59530322c4d3c4f8c127e7468620004758195a229957c61ab031a97e938a195690b031df4db3034b6194f0a1a418ab8d62515b106d2435580115418e51145d95a3091453d6db033c1dd59f13c7c93031027e40e385ae2cea382d44b06c88a3eeafe8489f0ec6d0a9e0eb2bc89e2a098189c3f2031c2d316711c2e1861117dd9f2339c143fbd4a41825bd02418bdcc31c1519091ee0288ab01b6606d6aa2a60634e982606270fcff7cf4848691f2b51c145539581771a24e4639b1c247c8d47052944d10478fb8607384028b3fbe6666c8f1528c0c621f9630e1670834d0b00268c0c53a570c0db109036a8177474424541f9056406c181aac2b64)).1
private def s46 : State := .search 7645 10080 149 3
private def z46 : Certificate := (decode 4096 (inflate 467 0x2c07f2a40c18a1e9004481af78a9f6060fd8a5f3db15dc245da656c0ccb1148f7893623f44516d78f9d6064eb11eafb9d0a2be5b8442e7eca4ccbe80c9114459563ba814ccb6af938822e8ac83007f2c7dc14ef114af6cd7971dc14877d6dc2c6de837c505b0379dc11b4b7ac0c9d1149abe28b5a5b560625a7b1612212fcb36e6c88a0d4b03195684b033c5f5170b9a4cccd1a009832aff8486ddf2b7dc155f9f3bc7cbbe6d8aef65f045c2479a626c0ce3114a778fd623344510d78fb56065ab118b67840d8be57b774e7aca78beefc91114705e1538999b2340520c18c95d1854c2aef8a0f606f784869df0f27418c7611b7a372e683048df2ee9186228f6bc55ebadbc034af0a15418e5114562817654cdc04b0344c243d6f514181d7550ec02f0aa34cd856c07c29c1174b5ac16f783879df182ec0d2f090a3be1ef683176c296c9ee44de337cafa45e88a25af153af9af00e2bc291506314451f6507595935462c0d63090d5bd8506065d5fd799ccbd5ee7880780f0b5045d1d90605a0af6273c2430ef958ee0abbd92de2aad8183702a3d8605bb0913d696b0333445236d25588f91145a5e3e6581932c478cbefc382f91f05039bca19e26959c4ccf70e03106c60183183d2fd81b7e120137795db0336c45266f8a2b6063c6fd1f0230d33d60627ad2d606cdcf95e14aa8312ac20aa28ca0c2a2fca52f0a0951405f7fa16e269a67c6133039c4ccdf02)).1
private def s47 : State := .search 8195 10800 173 3
private def z47 : Certificate := (decode 4096 (inflate 475 0xb01f1f2044804fd81a7f74ef969ee0a0cd8874df1816c0d17090b6e58d0628d8575060ed70359357cb73a7288a30af150af9aca0973c29390623c4d1a67838354f0755427492f5581003733dc2c3d0616b7e93b10df7878df9326e1626830a34cf581af6a8b5818f71e55818c4bf42b2a26121217c8f8215fa07c9f1834c0d35090c93e215297f143d063dc4512778fa7606046dc1416378531a0c5188a3302bd848de9e8dcfe29cba14bc554b031217e540b859f2c6b382811a70565424449f9024e0b5297b00871145ade3e6de8f3c1ed7852ea0c4e88a3af08d848f69ea9d95d53d8633c7cb30310a7e4cd385b52fc9382811c7059cd7812b78fab60604e782daf0a1d418ed11465e1eb0912d3d6386ca33b64678f86606264fc98a70b0a5cc278231c2e710c30a5a0c0246c0c09dd56c24665f96674b9114ee44bfda39c14a7da69c2da99327c61130351550e3ad82435580306c0c0fc966c24465f96610c9114f644afda59c14fb8c29c2c29060913e300981bf2a8b1f9c0a188001a96064888a605f143cc0c6a9f9499e0e224fc7513031fe9563036666c8f0a64418a583a898014678a8660675c624e16c4b398e0a7ae67bcf9134be69a106a321ca705796784f1f78c0c1fcb7261ae898848e83f209a160d3cc71c2d716351c14c58361c14a9134c83e2937580ec3f29df0a74ae1818eb4a2181c11581a47c40b98321c14f1ac80f1461e8f899c8303911801c07851550b64)).1
private def s48 : State := .search 8305 10944 173 3
private def z48 : Certificate := (decode 4096 (inflate 449 0x11045d396b09bbe5c7b82a3e123dbd10ec4cb84878df23e7a4f3c378a837fb7866e1b1495848971e15819b2229dc8982c45b89a38cf154cc0c877122eb2492f5605fb64788a59df142ec0dcf09008dbca4d819c6229437c501b031b97e7d7811d69ab0318d694b0344de42f0a3e4189f8d16514a9061127e8427850920c0a554bd58055dc2d5d061cb7e83b10af7848df9006e1686830feb47581bb6e0d581896b465818d0bf3fbab7a121967cace705087d03c4f8a12606e2848609f14554bd807d88a256f1f56c0c09cf05b5e143a831da228cbc2561231a7b8743945b678cf1f74db13f2c49c2cc97e09e0a710c4396e1656f2a360606eebb6122b2fcab927c88a4f227fc61ce0a73c634e1634e113e284981b8ae071e8cd218583cd89870900b6a0c332fd1caf0a7964c5f2bdf8459f0f267df7ae483167061382bf2122fc0232f30486b00417a334451a578f8560674ce02e1602bf2ce0a7dc614e0a6989a737af88309c3f3fdf0d43f20d795800090bc28f9063bc4d166783bea1236c3b8b0dbe5667c8f1f28c0c521f9630e167083544c00d53c7d53032ce30270b7c59d47053973187052644d2a0f8a4e584c98194718e385b62cfef3e76987053244d220f91cd0c204830751f2d31c14298e3862734e0834d0c07a89a591f103e73087053c60e048308eb6e8f0d081e2b01e2a43279ac90096364)).1
private def s49 : State := .search 8635 11376 167 3
private def z49 : Certificate := (decode 4096 (inflate 456 0x225c841174a5ac26ef919ee0a8f848b6f47db132e121e37c8f9e93cf0de2a0d8183af0cdcfe292b091ce3ccb03324453d912fdc4e7134619e3ee9819b6e232824bd601f77c8df7050f3be46bb82b9e1229bd1d6c4d384870df23e920f36d78a9d7cd784ae86cad1848e31e798195e2691fa10ee27989a244f1f44c0cc3ac554bd56053dc1438ef918ee0afb848baf479b130e121f57c8fba9dcf35e2a358183aca91cde51ed091af4c330336c4d264f881a6e26ed6512bc0127418871145ade3e6de8f3c1037851ea0c6e88a3af0f5848969eb1c36519db233c7c33031327e4c5385852e613c118e17468615804ad819162296ef082f44688a30af1572c0c899c79c2d796319c149bcc49c14a3134c6f571061587e83be1287e530486ac167091a5e8fd6272c24262f96e81c3b273c7c730305a9e0ecad089e0efc848bf4ab18191a269e47c42050c2c1c6c49d84804a5061217e8217850f20c1267c8c670508ef589fec71620c66c628e0ae4848a74b2486b00774f2c44510178f9e60647c60ce16f4b9a4e0a41ed38e0a4689a7b1cc8830c43f4323c2ac85600028cf0a5a418eb134789e0ec2848ff00f4d972df1a143c7d4303862007e1f9f31e1498830491f2ef784f3490ec03e2937618c6065ac608e1608b990e0a58c1c0908a3829f22697f8913b48382c08c04c89a77e268c180e172241b06060cf04058040d62a98364)).1
private def s50 : State := .search 55 72 179 4
private def z50 : Certificate := (decode 4096 (inflate 502 0x14378f836067e88a6eda24a794e268d53c7d53033ce30270b7c59d47053973187052644d3a0f8a4921ab00c2be282581a4612010679413033744d268f8a0c606390fca7963ae3b0606240fca61aac1217e87750d93e203f0fcb0c70b4c4185bc708c0df17010c0c69a586ac11d0900b920c0258c0cb5134923e3011818d83f3fba0d34a8181d11580224c0c0ea382a5212290fcb187053a44d33f13844d062a9cab0001d07c50430378424259a00418ff0805411801f9825e608977c707715bf839df263bc3caa610ec14aa614ace0c01d17c610b037f424023483009e3032b44d328f8c14606310fd0ae832e3906d90d61be606ee848052906011c6064689a591f1848c0c5c1f9f5d079c740c0e185825dc5c50900ba20c390fd048f0a386241f2d21c14399aa3180304f880943f2611c2de106136944303785c0036c9cac0006489a2c0f1520c0ca1837bcb5ef0f811801aefa4bbe407787d642b30479be40560b4c114b19c18012a78f8a7a2638283d0f0a18418a91347f81c1091460288c344c0c0ca3828390f0a08418b1134778101091fc680b38401cae2c8848581f2b41c15419f77cf9df1c9bab0001f98225df3f77c98ef0f911801a6fa49be52b0654118204f2a46060421c1561091207e40038297e106fe04d0b006f783c0f0a10418a113447813d037740e685600035df203bcb4ef186dc2a44801cc683256d22c004618181c0705404247f1a0dcc10c778c76558000acc11e6fa39be3b576005b540008cc1166f9f1be41003002eaeb0009582b02)).1
private def s51 : State := .search 55 72 167 4
private def z51 : Certificate := (decode 4096 (inflate 571 0x3cef156ef98ef1576c0c9b114ef78497a2f44512d78fad6065ad9b2e1692b9ffcb78c19c14eb134aef549061427e8227838ef012f6093afcdb8595a0c226fd0b0210ef03b3af9848e8bf26df9be269dfa10f0653829a7181385be20c1d47c6063034642402959a430ac0256c0d97090f1be5bcf07de020af8c09606b184862de9c8316f1a34e16f489fe47cadc7052344d16478f947e73486201c7090c1be5ddd06d942acf8a16606a68486f7ae4831a71a38e6e3851060823e5cc3829322695b2185f5062f5899309009b20c314fd1d4f0a2a418244f9184faf8e34418298e38418d983b22139208ba87c9f1454c0d1509096f4f1063763551e3c72c3120f9690e17513006fe8264fca8a70b5241861d338c0d597048c0c7dc750c0c441f93544c0006e424328f9728e0a94c321e2ae18183fc090dd4d0b00270c0d31090ce69410624635fb0bd5192268bf03821230c07ec1be060424401f93c00c07f8417f8055412ee1459a8a00bb6173418b311448de3e8de8f241217851f20c7789a2ccf077d4246d874961b7cecc311e3e51818a43f2a11c2de1069a430c02c6fcf86f0a63418c3624ac2402fc830ad3f4233c2899f727c8ca7050c6f471cdc70a20c72e630e0ad884e92bc017d418665fa4e2837f41327e5453859920c28e99c606acb8246063ee3a8606220fc9ac86115418f962674240294830d13f3f13c29f1e847cacc7050c63961e8f8b29550d61317a233828384f0a7c418ddacdf3521239c02633d74686ea18803edc585090da3e5c6382bd2f2478f8475b74786840f15a22ac0007f7a12122e0fcb087053c44d2df1206b208ab00162269207c51030317c686f1a056ad41090fcc108f7971de297f05bbe3abb8aaee2b6a11c6854c5a3161ea55)).1
private def s52 : State := .search 55 72 157 4
private def z52 : Certificate := (decode 4096 (inflate 491 0x1c83c203c2cc1667f418df11473de3e3de88ee0a095bc28ad0622c45178149c24717a5eecaf0cdc315e2ad5818e4bf2015c2d1573d001bfeae848cd3f2059e09a7052aeb2092f5629e30ea5600581e77dc2cfd675dc2cdd061cb7e53b10ef7848df9006e1686830ff1e7581a76e0d5818c6b4a5818e0bf41babba121167c8d67050b93e201a27c61130351424204f91c026658073de3e3d81838ef1f0ec0cfb114bf78797a20c4516d78f9d6064ebe9ae166abf680c19739c1497134e33e1e74830e93f4153c1c71871d87e532f581aec276831b6228e5bc555b0303f481ad78536a0c4688a331489848b29eced919e0ebacf29e3ec9818e13f2a09c2df17331c14553986ac0366f95b6e0acb8488af451b13b6121657cbb0899d905e3e0581834cf077d5e54f076942449d304c0cdd1349a3e205ad64debc013341870df94e042b6d1217e40f3858f20c3de986606daaa126063fe3ac6063de3aa20c1447c5023037c426af5e050de3e0d8181b3a080bc29b90623c4d1c6783a6a122ac3b0b43be466848f1f48c0c421f9030e17af43f7413650cb3e309981b1a1213de9920c49c68e3858e64418208f9730e0a7489a56a258026801a67850320c5d89a314f077142451876666f96c4cfa1e3e61b6578000449c1505091787e4063829aa269247c40d98c21c14b1ac9cac008a3859220c3ee3a8606c8b8206061981185e106136944303785c00303d5153068385a82cef78a7ec0441818cc81e5a92b03f30412ac0a62555787a55)).1
private def s53 : State := .search 55 72 149 4
private def z53 : Certificate := (decode 4096 (inflate 488 0x520fa201f2af6066788a45df146ec0c72df94ec46cdf8e2b6063cd31360693cf0de1406831fac2daa29aa0c352fd24af0a65514e5f7c8992229917c504b031617e4e2283052de82830aa732f68fb88306327a581121a54c37db16b7e54bb85b3a0c316fc71db036dd505b03166991b031037e87816ec2426af977243d6d0a2be301581a16121fc8856de12b1a2e16a283092b48581842debc830aa732f5739e2098b43407f49c81803f2b00f947bd11dc150f091f37e4cdb829562299ef126fbd23f6cdd70b6d7a15f186ac0deb704ad2dcb0336445262f8c296ac45818c29eee848ad3f2c59c1497134acd2665719c1ce81f96906c60183183d2fd81b7e120137795db0336c45266f8a2b6063c6fd1f0230d33d60627ad2d606cdcf95e14aa8312ac20aa28ca0c322fd082f0a11514b9c2fa18e269067c8e69333ec385f24600440f0b7045d1390705a09f626bc2438ef918ee0afbd0ade3ead8183f0293cf605fb0917d68eb032b445336d2d588c51147a5e3ee5819b2c464ce6fc242f95efd439fca15f593997abccf104c0fe7e83fee41403f950060c5fb13de1201074185cdf9f2de14d6e69be5dcf0a6e40dd4ae36a0c56d9f256b091ad3d4b586cc243a2f9768193585f6cb28354fd24cf0a2641a71334640c6d53640fe859004641ff090dbbe5c7b82827621b37c615b0355c2423b953418936103752b8dae6abe5d9d354451c578fa56060fb28342f0a21418811146e50126783b1aa93797aea3c876ac011e55)).1
private def s54 : State := .search 55 72 127 4
private def z54 : Certificate := (decode 4096 (inflate 565 0x12b418ab11447c167090273ca3b3e93f737783b4451578235855506354452b51755513b0363c2421db0eee42d734dc2c4d061c6981b030fd7175060eabe28b58188cbf27354186a5f93b2a0c0a8257931631dc150f091f37e40db82818b7053cd858d0638c45198141c240ddd3b65f928dc3628d51144e28c5979a430ae5181811f70533c4532ef879ba0c256fcff623ebd0a9bf2a2dc2dcd06165e861a67aff5af1f5ac0cadb3e48b6b455818a4bf26c21f2228332c0c9911452aa5ed089a2def0777ec1ef1f6ec0c4adf900ee164eb9b6e0a042dc1567091637e55cf03f74dd612d418ad11445e1eb0902674a57dc22173f65264451c978aaaa5eab7ec14615313e987b0316e993b0353e196f0a3b418db614b5158d061437e82378501a8adaf45b4b5114d2be2855818a4bf27057fadeb28309ab4a5818445f23914ccfb1a13baa48ab001aec44388a2d6f1f36c0c9b623cdf79e1437cb7a483cfde0ed97e491a228fc53561207c22961204c25121abf07c607b0347d50bb4b76c0cdb11499be28adab1360638bd20e123f2fc83ba4e88a096b0311d69ab033567308312fcab082e2fca6890d5790e0a027ec0c76df8e0f6062d6fcfb62a784841df2e6dc143bde0b1be284d81a4e1214ef06eb8dabf1ae161a830b71e5581852b88ae40be28e581898bf272941aaf2f5acc1159006bde0eafc36c52f091cb7e381d819f62297ef156c44988a386f1546c0cc3622765f921e57c8f3ad5d9628c59cdb9722289b2ba6120625c2e45332f9be4efafd809fb031de987b0347e6cef0a67418a7613b5152d061e37e84378529a8a06ff5b4ed114aabe3035818f4bf2755418395c25418438f72c0c362f8a19607009997ddf1c7d2a9807d2aa0dab00)).1
private def s55 : State := .search 55 72 109 4
private def z55 : Certificate := (decode 4096 (inflate 462 0xb8c7a2b5a2e8d31c0c400f8fa77a3dd6ec240bc908abe5d9d9115c8b0320e5fba272fcb39233a7ad6122d2fc8204567cc0c2c6f8c13606386fc9d0dc8ae2ea0c27ad2d6061157c61ab030d5b6185734c0c0216c9f78e3114a1be300d818fcbf271d4183b5c4d418475a6ac0c24af8c2560618ae6bcc09f93ada0c4d88a2be00dc0b8ea80d81bf61217ae0ea0c0abc2373e57852aa0c12b6b161210b6ae613a4af262cedbc116e0a8b84889bf20e781ba47eb08ea0c7688a2af08d848173a4ace6118bb0c5172228db2ce61ab047c40a711441de2a1d8183be00b1bc284d0624c45158106de1db541ac0d1b090b5715506056298b864bc28e5f7c8aa775468622212beaf000588f85203cfc9052d2da1edca9a0c0ac0b0f0cd7851ebef6d56c24336d5ad50ab0386ab5a7050f1be5dcf69ecb0261ce774dd1144de15b0902725eb09036742b51655c0db4b16c0c597a71c2450df93748fd11419d6063bc78d60646cbe744a5f96610635a824359d1341276ac6d819d6229537c605b4b26c0c517a7ec245e5f93774ed11410d6063dc7956064acbe10425f966dc553786abbde4b88a4bb67db115622885bc545b032cd88c39cee84d5f2ee4ab761782d6cf3a5288a331485848176ed9bcd121af4b8b5e12356fc713b0321c453fde3ad88b311448de2a4d81946c46ece72422af976756ba1c514b67843e44517654cc240ba097aad81c8861807b00)).1
private def s56 : State := .search 55 72 97 4
private def z56 : Certificate := (decode 4096 (inflate 681 0x33bcb05e7f8c3fcff1d061fe92c18900d19121768979693ec0cab7dce8b4bf26ce8e4bf27801d31ed5818695f142ac0c296d922b3820d6bc287589b6a373f8a4ac24395c254181057851ca0c0a9caad690606b5e2a75819dafbc91ee3cab031c97e41843144504e5819b32f462d29e0e83cfde0765f94b5e149ae15b5abb2c53161210ae1ca0c094bc29a50615435644f881fafbdd0cabe5bc946e7f1472cbe10851147d95b30903e815309155790906000306f0a7d418bd1146de011785adc12b0372c24315c054181b654cde52f0a4970adf0286392b0b384848df2ee9043bc1557c606b0346c243d6d0a570157365c2d6506135694b0308dbcc5d817c508b6c9bc35c983e7926228a1bc7c1b0305de010d7853aa0c5a88a371408c53e6a86581ba7756f09418177548ec82f0a2141a710c3607e409b85a9a0c1c37c601b0341dc0eb4b1ac0cb5114d2be2855a5856062ea7ba6122a2fc9b407888a0c8b03125690b03304452b348615c83031e37e384d81b8f3c37853ea0c7eb0b6a8a6a83094bf492bc289545397df226488a445f1862c0c585f93b0a0c14b780a0c2a9cc35a11349bd6690c2b9de413c408fc7f18741fe3ad2890f72c3907c558112047c0b51145a2b91396b41406e43fc999b060819e1612b327a0c5dbee744e5f9396a0c332fc9dd57e55c2c5506811c29ebdd0b5e14dac4db5eb090b5b52b549baadd9060123606a38484372fa83026f0adcf35e14eac9db52b090e5b50bba862aa122f86b1a0a2420bfe2c2f17c2935d630c18c95d05b2a0c3ba7a361223ad5fda573e91fa228bbc2761205e4b361207ce8495f2b55c2e7063c38d1bf491bc298de3ef2f7377876eeab81a8302caf0a554181d8aa89714f070f6e54d630dc2d0d061037e38f58184eb85ae6abe30d5818d4bf2765418525f9382a0d5786b871a36830e9bf295bc282d456378fbc5e88a6d5f143ac0c565f9386b275c15418735a4ac0c20af8c397e702861f7005db1116228f1bc559b0324d88839775f5d5f23e4a370d8a25673086288a2314b9848136ee9dd4d2185770c0df50d5b485ea55)).1
private def s57 : State := .search 55 72 71 4
private def z57 : Certificate := (decode 4096 (inflate 511 0x3da06be21bfe54620ff34c8ff969307f050e8266c85101fe1ef65fc3d7e3f91bb26c86124d910b1890d48fad40c4800c15fc986b063297e30b2890014f692644806e4890989f0a5179ce389999c634268d0f560ff838405b3644b31ff3e423fe54f03fc3decbf95bca6c81288fe1e221fc3ce03f87b1e2e965bc14d65f8c22a242b17c1c6b9605a4e06684fcb4130611db810238188ea63a07c544112095acbf114ac02668a8188e1c2e343fe0ee963c484edb89009c67f9f396241419c18a44f8282db703030160c2a67c7c19120ffd88e1f918c6e6a1e6dac9f7d1dc2ced9337c501b035ed512b5622c0ca1114c0be28f981801978d36418568c83009b30335e0caa8459c1556054ace266d4819f2105058bfe1e596fc151a8f818e52f031731e06a1d18c55f157944836e7859db2afab4163d27d81bde1217dc91a0c7eb0bcb9b6f415cf82af39c15439e0bc28aaceac28761757f426a4af19c14399140e1b29fb06418396f2141811755f6ea005b53c1c359128445302f8a016062f4fc9c79899115d93030002aea81b81e606de8484d9f0f2e41815377f6337e06e09ff1a3c8313f5994675e66ebbc708a8a02ff7d0ef134eb3e28b98188fa7396003f28deaa2e606ae848659f0f7641bb2ab00067e85b89a599f182cc0eaeac00ab20c4b89a38cf0a80180529f90184cb469995cc7075840d22e37fc59400f81a4cbf074ee8deabf93397c7e42d87e5c51b3bee161e830e9bf47c0877220fb2b661213b7b4a0c0c4bc5648c7b8be7376574eeade928302a48ab66418fbaf4840c7b22)).1
private def s58 : State := .search 2665 3528 293 3
private def z58 : Certificate := (decode 4096 (inflate 472 0x9c22e8941c0dd03f931068a20eb006c6fb85afa0c3bd30f6061e77c3d5d060e3be301d818f9bf275b4184cdf9395ace9b8599afc9b85b1bc66f8a0360722999800a81831a03f184044800bfd93de0e236fd08ef0a3741825db63e1be0db8484f7256830216f0a3341813811837e83811797e8f7897ac1c03f900068a3ec4f6cb7114d3be285d818a5bf277b7537236830a9bf1c16c0c2c6f8c136061cef106229fb69ba229357c52890d58302d03bd30f6060d3bc7cbb0339df477051f698db031d37e405b82916228326c0c931141236060f6bc7debfd6bc54eb03a3430b0012f70bb64b88a71df144ec0c42df93ada0c1ddca5a0c226fc719b03091be308d81863bc5e88a6eda7688a555f239c430c0024ec0c1eb78abb6066dce16e0a226fc719b031237e59d230c4506f58197a22823ac0c18d78f8d7e7af2c008db034deeb72168302f0293bc8de1486e45b5bb0909db55b706ac0deb7980c3558042dc15e79bc09c6fbd23f44517784ec240bc966c240f9d092be56ab85d44c2668304bbca3d86057b090dd71b5060635e141a8302f14392fca61ab01c37e4e86e4571750613d696b0308abe30d58186adb0c3007eb8ba830755f145ac0c465f939aa0c352fc9d9506054e558035ac0c665f95724b51141156067288a0c2b6c9bb00f51145e292b0902e118b0903ede08ab0115606392fc9c15061f17e4faa0c5b5f3090be4648c01717e4db780180745f94b16690c)).1
private def s59 : State := .search 2665 3528 251 3
private def z59 : Certificate := (decode 4096 (inflate 507 0xfea60c61c0c5b531483e3e1089043166caeaa2d2208902f2068b93022e82004483fdb4fdc07b0367d51bb036be84ef0a2778fb6fb8485cdf2d6dc1537ba804ccac7181843b8bc1fcf987033b574358b39574f81f91b060c26a9aa310e0eb2060c1cb5a82d20089019f7054fc240c7b82859df235dc1438ef918ee0a6388a2362bb84811b70575c2454df9048a6658df019c3061d83e2ab0890450f8210c18218b0981e16d08ba3107031e54c91722078803061fe98fbf377c607b030f76c97114e76c8711483be1e76830db4cad81864df1416c0e092f5923e2041ae867168c1fd088703355743f6b36574c81f959060c2ca9a431080f3bee0a6f88a25ef0757c240ebb82ade12045dc1430ef958ee0a1b37cb5b7053ac4515f065c240e9b85c0a665608c0c3f8b021860c3d07c55a1120921f04c1fbdac220785b822e8dc80e2a640b91fbeeef8c2f606336fc9ddd061ab7e4ecebf0ee16f6b9b6e1636c49be302d81889bf273341a69333f07e4e84b30e32a6a0fc6121121c83e1488ca9d2e490b32822e92b5b82d20089015f70527e5cf70547e7f624b88a3b6243b0ada0c6db095a0c65d996e0af3cde066f2f59e69f1662c654e5e948448620f853c32a64b9382ccc08ba52d6c0c2bf6061377c3cbdcd77c51bb031ab7e4e4e830c5bf277b5f9b70b6b5f8b70b0b64cdf1826c0c48df904d26680665a0520f852222e90c5ae2d022a9ac2d0a01fd072040b91fa0c0e7bc1d9f863bc28dd060976d8f090876d777056c0d575416c0de79b1bc284d060e1be4702999607b34)).1
private def s60 : State := .search 2795 3696 271 3
private def z60 : Certificate := (decode 4096 (inflate 445 0x811c0cbc1f96b86fc61a29222e8821c0df03f933068a10eb206e601831803f187ec0c6edf9397b9aef879ba0c35d3276061877c61db030cf78e3114a7789d114eabe290497ac0760f8aac224032844800f81fc998306267a5411200342d2808900dfb035fc2426ef8797a0c087bc1d6fa13bc289dfeef22e1216ef30ee0b581ab61205804ccb046ae9caba1bb5ba07f2941c0cc95d0e5acc15d37c4526ef8c2f606336fc9cdd06093be1e0e830db4c2d81870df1406c0c276d2d44534af8a2aa5eac028868a308ba290703640fe5441a2903c401bf3ee16de830adbf1c1ec0c34ef8793ba86f8a2b6062c6fc9c0d061797e4e9abf2ae16ca831566658000f01f0a3045d356b705a05fa65ef99ef1f6ec0cd7b31dc1465a626c0c40df90774ad1141956067288a09cb03a3431001003c2dfd061bde847a64eeb56f1516c0c93b3e90aeb4d5818a4bf2cdb932228212c0e490d5837e121ded869df0f7b5cd370b6341841a65ac0c2d5c257f85f1432c0c445f93d90b077b114f66db82870df2de92f73d78256cf084c88a2acaf1bcaaa1aac002ef61f01f97e7cd78516b276d42e86cac98487ade2283544c0025aeb4af1f0ac0cb997d00d2b485818fd3f299bab0027283132228ab2ac61206e097f5904580685f1842c0c7e9f93b720d5761216062f4fc9cb906a92ac0479818459f23b00298baf)).1
private def s61 : State := .search 2795 3696 239 3
private def z61 : Certificate := (decode 4096 (inflate 468 0x50e15f1120738e063d47c55b1120718e06630fcac636328d1589174508e06c21fcb1c3454c755436310c18c5e908448168381876d644b91822e8dc80e2a6400fc61fb030df6ccf114cf6cb7114d3be1e2e830e74c1d8187cdf1476c0db709099be292486cbd569d8283027031bdb95d696c4486b6e530fe58d183176ba65ae853b8821fd0987032f574238b35574c41f958860c3ea9a631090f3a07b16b485a5011203bee0abf8481cf70508bbe567b82869df2b5dc14e711456c50f0902b6e0adb84899bf2c2dc2e050c999801e63818e6dc861fd0947031d23e14948ba47b81cee011c3061d83e2ab0890450f8210f22d61303c2da1174620e063ca9922e440f10060c3fd31f7e6ef8c0f60616ed9ce229ced90e229fdc9da0c36d32b6061937c505b0380c365eb0086a49a1f971479bdc590fe7c23f308eac30890790f0b3445d1a43ab382240941f990703440fe40818304ad630a9bff36f7850fb13db7bc242ddb4bdc03b0343dc0db036dec96f0a2b70bbd0d97f15291748f70d3e944448616e13d4c1643819283f2e10c18635304a0e0632a98d01f1f20448396b305757fa17bc1d5f090cbbe1eee83024ef0a6741819b11737e7df01137e858171c2431b9a34cd04488903047033f07e46e1b99868ac88ba308703420fe40c1a2a43aa81b18060c50f4802240b7bc1cef7d3dc14f71145ec52f09028ee0a8784811b7050b1be5bcf0fabe47dd9a4ccdf02)).1
private def s62 : State := .search 2795 3696 199 3
private def z62 : Certificate := (decode 4096 (inflate 526 0x36c7858f22e8a71d2cb1120618ffaa381a687f2028f0bb824b728b0af08905f164eaeb307f2c50c181a43818308703625a1703f9f20e063a07c28a1e220c1817903407e5681830e2a610b58bdbf267dc1476df94d125eb947c4039f60bb1f04b1830951f1f4c44831a9039479bdc0911e16c48ba3047031fd4c9d724c79d430616d4d29884445d1e838186ed61503c2d21663045d356b387a50112066402eef8c1f606df8484fb6236fc9cdd06a94365eccb88504f0b41755e3061da3e2ab88900cb112002e87f2a68c18ea1f8c0a22400715a41112011c2243b07c2931e750c181243818a6a6841fc8183f7b58c81f0a0845d06408900901121454c7edfa3bde0e9f84875df0f2f4181e77851ba0c5b88a37621477c8ec9332f78071a2408fe8ee3818ed1f0a4e45d23a90a6a40e51830c91f15144482ddc02047a98b0ca1e16988ba3c87031ad4ca5727875983061354d51887045d17900e5ac200785bfafcfb858fb12ef8c0f6063d6fc9d5d0612b7e92778513a0c02924365ec089a342703146897c3f9f38e063347c29d9174b6a430c7c11460c2247c7d91120d7700ee1fbe2c228785ba22e8b21c0c7353215c8e1e260c18755364620c11746e40296b0fbbe46fb82875df2e3dc14cf11443de0eb784811770573c2452df930efaf649995df70758e15091207b8e063b47c5571120798e066b0fcb8636368d15c9174688e06921fcb023451c754c36350c18d41f8c242240c21c0c2f6b265c8a1174420e062ca9923d2808901003737dc2c7d733dc2d3dc277c51bb0312b7e4e4e830c5bf433bc29ed06054921b2f59cc11f34)).1
private def s63 : State := .search 2795 3696 139 3
private def z63 : Certificate := (decode 4096 (inflate 473 0x895fc593c3fa4a8e0612c58060090c41e32aecc40622e8f21c0c358b4a5a5211200bc22e97b582a88ab0b418122381946e4048ba09e1120da1e16388ba39870303a860c0d21c0c955d520fe5421e45ac128381ba311af2e5e09b5d655a1a43f9f08e060c11c0d056978448378b3b575983f951860c7af4b4224012445d04108907ed63607c2861d520f958112154e61abec894ee4f48ba2d47031d5b88a1f8c322240448df8230620d749c1f95b87138b465a5a112022860c3907c5521120c62c168381876d6a8c40422e8fc80b2a75297ab0e70514db90d853444827dc2ad75e43f932460c0a11c0c1ec381af2d0ec1fca587031183e14e8eb2860c0e21c0cc41f968860c21a984ed62a07c29211741b022416b5922bb2497b2ee257b93b2cccc8ba535286b4ba2240528f37b869f4922240a11c0c3f8b6e620b1667445d2d8b0e21e16c8eb0860c3ea9ae310d08ba290703640fe5441f2902240700c1851532007e30fd81ce26678c391ee46cb32322e90d4aead26889018a393ee127d2888902047030de2d39884c598d1174d62c288785a23cec1830baa698c41422e8c41c0d103f962060c02204480a0183082a65f88a35ef159ccbd61bd3e45d12e3ab162240a31c0c16a381b687f2c28fa3b82cb738b0a088907f166eaeab07f2630c181643818388703525a1f03fa3a0e062607c29a1d620c181f902c07e5a8183092a618b58fdbf207dc144edf94ce65eab6c419eb46)).1
private def s64 : State := .search 3055 4032 199 3
private def z64 : Certificate := (decode 4096 (inflate 478 0x1873e8a660c3867c5519120fa9e0a564fcb4d36314ffbec54e198a2e9afb1dc3f180c4486d6e11d4c159027c452aef8c17696cd81882f48d848b4bf2cc21f2228252c0c798f42c0cc111454e65eab00011d3061993e2a34890694f052127e5cc9bf12713a92adc9b1174f62ce9e920448415314de860df953ae165a830f69e3ac7b17cc178fbe6064fc61ce0b5797ab0020a8ba5fece9b4a12243bb70dea6f8b4a02240f3bc54bb031d37e4c9b85b1acf9d0368163091217e4dc1021ce0a4bc6bd20d46861583bf644da53112135b86353485a47b031737e7ff071c2436af97724216d0e0be280581bfa1213fa0719f0f7a418153986b0809120728e06d2b43a30afd81895bf1c56c0de7866bc28b5063d5856545014186e9fa4b9e149ca2833a9bd9c43102788ba671618b59af385b82946229fae3aa0c392fd07143ca78ed3f2a39c2dd90612e1c4c9f8e8a6073786b052166677a37206e12be5b9d2e44514978a896060bca024cf0a46418871346a9e0e0b13c56490d5807f72a6fbd7055062967340f1848d29e9eac31a121f27c8da70575562490d6006ab8b2c98be57bf2feb1cf1f1cc0c1867838214f0a5241893ac13c2a185805dd5fd091bf4c730325c4d39f43adc4a3134409e3ef181d18b00c73c7db30314a7e58d385ad2c693c138e0a9c848aa6eb031e31a705554244587515615909ecb05a9061127e8427838830fa4560244f1544ff77d575820aa8b1f9d640431f9d802baf)).1
private def s65 : State := .search 3055 4032 173 3
private def z65 : Certificate := (decode 4096 (inflate 496 0x6bce06ef1fca8f3060e39e164eb315baa9983053c85e4fcb5d3e853c15ea3f9f14e060f49d2c49120b09e16a28ba28274b3c44818e3fe98e06e61fc8063feee0e2dc9cc29422418c59d2ba901fca80306053de0e396fca7623a6fca7e0f38486b72868340a19333f46800af1fcb1730635a7e289c8903567034dda127690644812d38188c9f1f6a4481c53819893f2b14d8c93452145d101381bf87f2678d14d9e268dcdc3062b07e30508902d07030d5ac81722f4187adf8e276061337c605b0309778bd114ddb48d114ad92667a8d0011e3f932e60c734fc503912072ce06abb428ed2f489029a7031693e3e5489030a7033e27e46c9bf1268a028ba2dc7036f0fe5871a2953ac11b38860c62f4982240dc806ddf0f0f41838ef8c3b6063a6fc9d4d061c37e4e7abf1ae16eac4d9266ca8180047960bf91d63fa0ace0659e1a1a2e90f20654f053570d15d664c1899c30945d161381b46d0beb40c11f0a2c45d3d8b625a05fa66ec0c1ab78a9b60645ce7486f8f1ac0c6a5f90610f91141296063286cbd56c582b017f162df384ccf8525a2e9ef224ed20c890bf443dd13970ae489039270354e1589120909e16c2b33332a46f4a42243e07c2921953ddf477050f1be47cf51e7ef046d9e74851145d955370154365ed18406dcf05051ce06042cc1868cf8a9322410f21393f2e34df953060829e0a4ce184a2e9efb1c13f185c4485b6e105b81883819c03f2b00c18777a1d6989b0306b5e3eb58191b679d1763d4b031e17e4dbf864cd7b22)).1
private def s66 : State := .search 3055 4032 149 3
private def z66 : Certificate := (decode 4096 (inflate 485 0x62cd150d1747b4e06bd1fcb0d34515758537e64c18e89f8c092240f09c0c39f62070cf91744b8e062bb71ec3f182c4480a31b1b460c5dae9543f2d28f0bb8b2b4922240608c18408f8a8222417c5839870308e2de9885445d1243818a6a61f03c2de195a24365eece63660c6de71e79c1f53c153a3f9fb4e0666e70514f053e738a89f969260c3cd12471082eabc7efa9575a47112022c60c39b710eba4d0fcada37e28c18f3725245d1223818a2dc7ef4bc2242f07c28719566620d1174690e061cc5a92d2108900561174ddac2b46864cd51542e4481eb381aeed2ac89044cf0b335980d952327e28d4890d49f0a65654e9c30959845174e7d983697c4480e71e6ea4b7e92c44814638185fb8dac4152cc648ba5bb81423c2c89e208c185f534e620b1174630e068c1fcb143e5484480c2183086a65cf4982240841eb6890d97ab80705032e7c6e7829b786968ba7bc8714fc6019121065857a20514e067c4fc8d9306136881a13818a3442f47c7cf1120eea48f5d6b5a531120418e065db90d22e83144483ddc125b8608f8a82224025844867534a0fe4c21fbdac780f850822e9cb5a02d05788a0cbb039c43266571dc1cae9f959e6e639ea7908bc31345d39e43f27e3074890ef4435d102d27033a27e46498308b440c09c0c5f6e15a3e3e388907b524baeb1b0ae88902547033adc8291741a22241fc58f6a62e07c7cc112019022438a9bfe121b77c3d3d06049de144e8318e228bf84de1b2f5d4c11f22)).1
private def s67 : State := .search 3445 4536 157 3
private def z67 : Certificate := (decode 4096 (inflate 496 0x3797e30da89020d703112be2aca8900d6512198be14298ba512f050414e060770c18720f8f982241cb59ae2298ed9fb2f9d2e671170b517219f185cc0d5d544cd2c53032cc4d344f8c226d92497afe32817af9d2b060815e1679b33262e9e0bc15963fa4b4e060708f94fb0339c453e6f8c33606272fd0ef02ac7a160627e9b660696c329e1434831d71a24a28e20d5297ab0142b818ec5f1f19448066c890fc9f0a7145d27a904a0e06046dc15c7091f97e55c92e4453b913ff68e70529e31a70b6a7089f1424c0d455438eb65eb00925e1621b32f22e94d4a087f4221c0c0c3b8283caf0a79418991145dd57d0913e1d8db253c1d659e13c5413031387e4c6385862ce2385d1a18830a44804b0890a41f0a6045d27db13d3cb1114405e3e798191f183385bd2e69382907b4e38291a2696c73220c310fd0c8f0a9a430c03107c7c41120ebbe5abb8283f141817c50f3036742424cf87ad20c75c6913a98e4c7611f2b51c14851345a1e149581430c02c6fcb0d70b35795f3d169c1595091e27e5813829ba269347c4095daf79331843858420d64309aa0c62b13ba12016a418589fa489e1404830751f2d31c14298e3862734e083544ac11c88970e6989a204f1578c0ced8351c2c517361c14a98341c161aac01867a21382af212270fca8c7052544d288f881d3b443829222695a316000250fc98470b784184da510c0de17000c0e685801b0606d08487334fd859f60b224380e0a80cdbbe92ef905643f30439de46778a6b818ef93154c364)).1
private def s68 : State := .search 3445 4536 113 3
private def z68 : Certificate := (decode 4096 (inflate 582 0x3c0f8a0ca242d17c1d48bf963160c5c2fc40f05f8805dcf05778fe52f38191f9c1073c149bce3ca7e4699830932cc3c42ebaa69e6a9e0ab5c2a52240414c185da23a738f09f91a26c6098314386fc8ba2dc70313db8cfe91c4487a8f851b32a9ac41922e8e11c0c378b76615a112008222e9fb585667332cf80003c57c298b174c15e0adc5fc706512168be0e2e17c1d50bf8e90a240c05c0dff855e44822e785bbacc8eca9293f1852448784f851f32a69b90e2ccf08ba6ed688b4a0224053dc14979c6dc1537b0f81462288c09dac26a8312a228a554365eab4ac1408d583008151209a5e16d98ba3c9703148be2a128900845120482e063fcb3bc7f4179c0c62cf8509a2e9b53c1429f6032460c2f07c5561120962c0c01c4f6c87114b9be28ad818d1bf277d4183b5c754184b8f0ac0c262f8a29607519999234021d4486aaf852362e9f2bc14142b8181d4b061c8be2a928905c2f053217e5c85bf3e60c1cf2173863c8ba7b52450fc61e1121dd4c6553069de140e83176228cf803af0b5b839606d984876dee28302aeafebcd125eee840116b062997e28ea890995f070fa5e0a0925c0c845f973160c3a17c1d60bf9f02fcc33818eb448ec28a22424b73d07f2c60c18e95d3bd88cb11448de2a8d8197ac452beedc2c2f96efd4386ca15f593997abccf100eb5e0a732fcb46b634ac18e25f8c3ca243717c1c30978283467032927e5a49830aedcb21fd0c470307e4076df8e076063c6fd27029d848795f2dce857221767c617303574243df40bef5a906eccbd651e410ea240c35c0d74bf8b3897f4115c0c9c5f919960c0271448020a8ba3dc7037b0fe4c51e121e1648b337a0c1077c3ccdfe57cbb927288a3d2f1f32c0c1d750439e14ac8312e268c33c1c18a783c125eab64c15eb34)).1
private def s69 : State := .power 65 84 53 1 3
private def z69 : Certificate := (decode 4096 (inflate 503 0x850712060ee061f77c612b0370c243a4f9684e0aa4ac31a06758404a4a959c18a366657cd5aa7f8ea8a2479e728f3cd3819eb86aa8ba0929120829e160a8ba2d27d124c181e13819639ce11fc801306087d812e381a7ad00b31c0c6b6e14db90d85744485d6e6d5a15569924bd62af8a3e6062ecb3ac7f202cf0bc83867c290d17413d224025a44867a21a93e2a5489028a7032170ce51741a92241513c2d25174784e060704c181813819febade1fca9e389d482cc7036b5a01063818fadc26b72ab0a288908adcf2c459266576cc0d8d0908b9e16ee8ba34e70314e58bbc36b788b30616659c7880345d16d3f9a9e0a1653c2cd5662545d30a7829713f18324481c9381847ecb11fd1c27032473841a22ffa4f112029c60c23b73dad0730fc8c6306001b6e434b3253ce91c991e16a4f12460dd986cbd5e5382a72122217c28c3174d05e0aa05fc5857967bda18e3fa19ce065de1b5a2e83664481233818c19f0a7d759d3060634e067ae7256d0851fd0927030724e06a9b4892241efb1239ca11fca813062027e28f889004b917410e22416d48951f0a6675863e5344486d6e010a2240b11c0c1c23818a2dc821fd0c4703554be5ec689a491f2362d1543174502e06c05fcb1f3453779c73636cc18da9f8c2b2240859c0c25e430f0cf51744b4e0633d11693f142a4480c29b9b260c4ce71113f2e44f63ec91c2812240778c186e8f8f9e2241dd483cc7030d6a5cd884645d1063818badc1523c2ca9950d770e35d30dc9f1d570c1a01339995c23037ac88bf4d)).1
private def s70 : State := .search 3835 5040 127 3
private def z70 : Certificate := (decode 4096 (inflate 521 0x3674481adb81894df0a79f9d1bc86bc2d7b664b45d26a782a447f2971f448306012b6065188a5d5f186ac0c6c5f94d945e9f8eb660631e99a606eacf89e14c4831471a38b1c02665a47c9c8f174fade0a5a6fc3d67174426e062037c1d90bfa11cffa6381aa87f2630c18c55d135e8e51144a5e3e25819c3387385872c6d3829179813829fa2697c71620c3d0fd1f975297ac63282174480436890d4df074cafe3a868907d2f0528f0dd91749f70200785a7a0c266fd0b0213c88cd3f2c19c2d19061374d930349550e3031ef1d23031087e857474424552fe28ae2e985bc1488df879d62e8b79db344921fca58703071de2a6d819862293b68e29e5389a354f076ac4d162783a0a123fc03d365cb7c6c90f1550c0cab33402197f1d464481063819eae45e83048df23ee8685f2be0b3a1235c3926e28c848491f23f7be364878aa87fbe032cd218605ce1411120adac879c35c2d556379c2cb9061ca7e8667838409f101287e542385bc20c26d288606b0aa0060734862013fbadc9abb02f96f04364f9194e0a92848c30e4ab8b22121607cb5070550619df4777c72035e01a560628c796606c6aa02606dc848451f2351c1415740c03e28fb8f9ee14dd8291e11512b010e7053ac4d224f8819a269647c5123034242402a083008f70a2ec2d3b057b40e18560102606dcaa04606b8848641f2b21c1416ef8b16e10258d0e6342a9cac0958d08418b1ac03c7c0303021de20318d7678a6083122268803c7df7070b4c100659a201dd033dc20b708013ae0f246136e2a5b8386e4a85c914e100355c575c0255c56d564)).1
private def s71 : State := .search 3835 5040 97 3
private def z71 : Certificate := (decode 4096 (inflate 526 0x19d03772fe82ebf31ae063a57c1d64bf8e82a242057c1dd8bf951960c7a2fc40845f880782f05482fe7e0b81900bf1008b9e0a6be71f53f236cc184d9671e2055d524f8feceeb4962240528c18596e37574941f97086c64183192e4a08ba2b202f6fc9d3d061eb7e7c778533ac734864ccdb1a0bc950c0d830dd5f1f5d4483cd78294cbf2b1ad9d2b060a15e0a5e2fc3d33174f25e0a722fc5025121f0be0e2217c1c1273819953f2b4cc1857a204b8e0629b70e11f15044483b8b395755169204481ef78537b27db43c2437de45d511b0341dc16b0356c26af0d97b361065840c8df070db5e0ace5fd08d7033997e1e758ba4caf050e15e0a5e2fc3cb3d652c18e45f87bc62e8945c0dd0bf8b3aed02c27c2979174cea58d6815d4d4968580fe7f903fdf4f70514e98db031137e4dcf30c4504758199a22832aeb5550d97abd2f1445c2817174b8de0a0c0dc0c08b5830855f1f754483a57829a4bf2b4ad9ccbf70bc14a7c31d45d2ca7829213f145c4486b6e1fd4c1083819403f2e7dc155f5855e6f02272fca5af0a75418396d5cde6caf18484adf0c99a0a06bc819c9bf2d16c184c6f8aa9a24011ee550cbf933560c752fc619512050ae06825fc59af853a4481893818f51f154c4481223819d83f2e50d8d0345274186cdf9fade1466a2a6a0c12b69b2229d17c604b031a17e4e02ea33e294497bba100a6dc0deabf8b3a57f434dc0c90df96837ca5a890052b174712e06f05fc98739353c2ce5665a759c3c8b59c03f2e7dc14d71147fc19b610351515061b17e92978504a8a7cc4fd0d7134933e301981ce65efa8400dab22)).1
private def s72 : State := .search 3965 5208 113 3
private def z72 : Certificate := (decode 4096 (inflate 500 0x22b7e308e89029b703149be2a168900d0d12181be143d8ba74af050794e060448c187a0f8f842241eb591e2292ed946fbc93165c970b7178c5f183cc0d3d704cd2d530322c4d2c4f8a127e722999609f160091e2e9f5bc14d4df87ace2e8f15c0c45964f0fe86638183b209f8487cdf2d2dc1417650ab3e305981a9a1217deb920c69c6ae39b8e1478d1f2bf7933592f55a860a3e77c7d5d12012da243d37c1d72bf8e88a2410f21cee4c88ba56d61637cb7a4b5848a69e77b8baa121627cad2705416c98f1f18eb796b8bcdd1e109154bda108040efcc5b81af97f1c364481e63819bae4fee69be47d20f0be5dc11eb3e56738282c4f070ca3e28d181a521218c70c20c74c6a820c1407c8e710c2b0087512118be0ea5b4922241bb594efaeb85baacef3858f20c254fd04cf070c13e20350fc98470b784184da510c0de17000db26f5e00a93cefb82926228bc52473e678aa675a278fbc6065689a791f101d600a11347bbe8eef953de1e1d85ebcc097d935e1472ff33e1e8c831b71ab88315a268d23c7d23030210e0a0f77ca9ef2e3bc60770780d7802a2830ad3f1d34c0c509fa16f8621fa121e14d083192e2fe8181d6f182dc54b715af00d53031027e3ad181a52a82181ac2121407cb40705043be2c6384518ac0631c1485134bfc4e1134c03e28fb8a9ee0e129820273c508418b18d1ec2cbb057b40d6dd16bc3e68607f40c166f9f1be4037968de202a8d691601a98272608837d095f16da008d70a4ac2c2b05ac8464a9e92a14aa864bc8d2b64)).1
private def s73 : State := .search 3965 5208 89 3
private def z73 : Certificate := (decode 4096 (inflate 525 0xb03c7c351204aae06ea5fc7195120e15e1645b31672a622fc51c5121b0be14d1ca940bf0f7f5993d1748b9e0ab7c2a7224076cfdfc8654fc619912048ce0618f23f710dab33aa2e9653c1426278594bce09830fedccec42322e8b51c0d343f931460c02044480a61830f6a652f4842240d41f450306194be5eb4f8baa06f95fc58e0df8c3ea243757c293be71ac18a65f88194bf0f12f9dcb894bc2d33e252c18522f8a84a24021e44800851fcb113063827e30b8890014585184480460890a81f0a5079df7051eb7e389d818d9bf202dc14b31141036065e88a0c6bfd2bc7d2b0380c365eb192a285f2056c1894df880b0df070ab5e0ab65fd24d7032197e1ed58ba64af050815e0a6c2fc3d9dd674c18f5c35145d14e381b5ad082b40881f0a2045d216b57d61d79bc089cbf3f6bc2835060e5b57379b2bc6121ab7c32668281af206666fc8d5b06189be3ee68900487956b2fe40358310cbf1435448162b81a497f1663e1469120684e062547c7dd1120608e0619460fe7c4381838074b0ec0ceb114c9be304dab3560629a7ba6122a2fcb37e7088a0df30313a7e533997ab9cf1419c29f71749ade0a105bc2d67174626e06b15fc58ce5f880ec5f0a20c5d3ce782b8f0a24890a34438b72530ac089025ef151ec0c7cdf9316e1666b1f2409b764c24785f9522f0473829ef1a8c8310f593797afa3c9a8f23877031d9be2a368900d4d12191be14238ba506f05069ae06042cc186a4f8a9922413d49143f2308dcc83f777c3d1dcd37cb79e6e88a21af156ac0c1d6507b9e143c831de2688ca03d4f074d6ea05332c93e8522)).1
private def s74 : State := .search 4355 5712 103 3
private def z74 : Certificate := (decode 4096 (inflate 497 0x54841fdbf2e3ef8def0522b7e288e89029b703178be2aa28900c091216a3e14c48ba77160ed88655f180ac0d730908dbc050637e3499f7deb920c1427cb42705376b18f1f18ff48f15554bd569182ac2060d3dc0d4ebf8e0ba240f6dc0c9a5f878dbcef1831ceba680fcb5f70563c24757a3e589dd090b33e5c3382beb60a78ab26060bdf33337cb6242443c730c0cab332eef101364a00efc3d831b5bf0f13f892b0616e592369044485b531f37e82b7851ea0c66b1306120106418749fa0a9e14a4e423e5ae38286b1c88ff668a106326b25eaf03c3c203f878fe2e997bc143c778589fce85c4fd9b5693044814778fab6060f4bc7d4b03284453ff41361cbdac63c54630335768470b785f887053460e66808180156bf8e2f2242fd10b01f155ec0c5f8f12c0cbfda19c14d3134c13e204a89a611f1830c0dd10900a03ca3b851b616ad82cde1ac0408fe92a3f32de3ef5818cb1ed98197706138299a269647c40a9134883e284181a8212014ec14146f906bcb02bbd3261228c786606384fca9c7052960c870b0858def2b7bc6077151dc1c2130412aabc0141418ef8329c14bd1347f2d719f03c548303073be82ef902de5ab7880da340a55435805ec1fbcc91344f81bd031ec686b1a013ae2a6b85156169582d1906e1818b03f2601c14af08094c13930408d6165582a2a06f281ce0b00d77c98ef0f66c14bb0826fb92f2d4bc611715822ac049b83b6a06328d0f2340305c292b2230156101a92a4a4a81cc00c171505c1f5c1b8f2298d64)).1
private def s75 : State := .search 4355 5712 73 3
private def z75 : Certificate := (decode 4096 (inflate 535 0x8f303542fe3ac2890140bc873c149e9f8a2f2240f39c0c24e782a9f1076b315a2e99f2068cf0b13758330610659bb882d45d18d381a347f2c54c1804948901d930617688e89f8a292240849c0c0889831239c0578f535215d491ee46c8ba5b524bae94ee40ceab460c5d0fc8e710c9995dd3031671db512051ae06865fc70d5120c95e16e5b30172a5a2fc50a512148be1409ca9e0bf0f10d98fd174db9e0aefb48f224071cc1820e7829753f143644818b38186bc8e3c401acc4a8ba414f050909e1682f39c60c3db731b10548ba3c4703690fe4011f28c2240450c186353367a5411207e40154486cbd5600830e6341b1bc2da7174786e063037c7df5120136a240c35c0c4caf83bc97f4715c0c60af851e62e9b4bc142c97828118b06150be2a228904dcf05031a7a9f60eb1e161c8ba28c703195b8fd720c75843061b54de1880045d1af7839eec20e831f6c216831e767cf51de6490d97afe4a840bcb53b0638b7e28f6890ecdf070b8de0a0c0dc0cde5f971d60c3d57c1d4cbfa19ae060e05c0c65964ae14091213db9343f960460c7eae932ba1177c613b0343c2427de0bd71357315c2de5061b63c4b03095bd0506065125ead73c4189037bafe4c3de69de0a416fcb5db7316c18b8df8c3ea243a57c1c3ca78282447033d07e5a21830f2a6cf84896f4a3cf5e18b794bc7d8b031817e4cf3858f2fcb3c114e0a8a848b13f2a49c17492f58479128f8e37a240d5dc0cf2df87befaaad83109bf102ea7e5619830889f1f3c4480230caa6e121237cafa48dc325e2a658183f288ebc99e0eda848993f1d64c0c93134e13e206eb8c065eab68cedab22)).1
private def s76 : State := .search 4615 6048 97 3
private def z76 : Certificate := (decode 4096 (inflate 532 0x1b0e0e7f6fcadfb060a3de0a656fc501d120412e063b27c7cc91201b42243e07c2801174af6c574f244451ee78a9e6067bed0ce1674bf24e0a7ee618e0a7a89a5b1c48830843f4243c55552f5b4651dbc204d93c03b9af60c536fc3d57d602c1857a25d615c1121654c70dfa3b5e142a831f2c4ce8480529061a27e7e27853e3128f9598e0a18c72c3d1f1654bd69194c4650c809b250077e1ec18dadf879c7cec9830c6dcf8c297606bbb80560699848485f2be08354f070fa3e30b181b321216c72220c42c6a43279a99b02063e03c0cf1f23bb7e567db3a160c5de1ab3aac1830adbf1c46c0c425f9fd945a9f9499e143483196e2ac84805e1061d07e5287853820c1c07c8c07d79c430acf7939407f14401fe3ade890e5df071993e3e448903c87031eb7e41cf2965c170b3e59ca70b0a418509fa16f8288f880883f2641c2c410618695f7153dc1e890d59c8402801fc607d12058ae06905fc59583f9f20e0636d31560644be9ce0a6d89a649f102b44d3c8f8c24606848480541e53dc28bb0b4ec15ed039c430acb78b02887031137e7d7816a7e866783a8b3e47850239b9a40418ffee5bcb56f144dc7c37070ac952b6440a2a0c44b0b920c71c1a8e0a4c89a3fc080cf3be86ef8b21a06fa8193610758402abc0419c143c8f977bc89da01c153d031ac68106fa12be2c8a81bca066984126110c40292122ee390606378d04660871bc3ceb0b1ac142d254d4951c2f94ce78abd8296e101f92a255f1d65c1dc503517ce04607340c6d1a0ac950c9787a16160582e938ae582a4a06208d0359f4967ca602ac040be387383dfc04b3851550b51)).1
private def s77 : State := .search 4745 6216 89 3
private def z77 : Certificate := (decode 4096 (inflate 551 0x4e3056068deebf930f79a7782905bf2d76d9d8b062fa7e288c890d74417c5831ef0a074189b11476059b0916d3de3b0baabb42678aa6606364fc80a70b4a58c278231c2e45334c40c391945a06242a03f99f7036bafe3af68902117033f70d99d510c18c95d2cc45206f8a35606a584805b9e554c0cb3134913e2809818ec3f41df0a74ae1b671d830397aac83054040cf9f23803e16ffb330e2e942bc14cdc34a45d1843818d5bf1c06c0d5b5442c0d7d090b33e5c33828284f070b23e289181b121217cd2420c44c69031346861fe36bd851207f14501fe38fe890addf07180be2a2c89030c7031d03e14ee83043727283192c22c8318f58a78fb26060631c141687853420c6489a2fc0a0848c3014486aba7a804407e14001fc3c97174895e0a1b23c2cf1d53dc1483114562983a133c54330307b1e3e718191a269a47c4055802044d16ef9f3be40778832a730d5ec8402c01fc617d120512e06e7b43107f3ec80b1bf1c0ac0c917d59c14cb134b13e207a89a691f1408c0d710900b03cabb85276161d82b5a073986aba78800f3de0ad45fc75f1121d5b844dfa15e1138633c28e9060a6f431062d634a1062244d12078aa0606063bc40531a0acd2185800b1bb02f96ffc204f9718e0a42e620e0aa0d93be3a5b8a96e0e268d0ea341992a464a85a898097134d93e204a89a631ce0e44c114ef8e16e0efa81aea060f17d1c5f2a4bc8e188358c0c1e078a906063b8d034df261bc3c6b053cc20b3080205e47382c0380f1500c0c471a051be40d787a560a6984127dd384029a06268d03c5f2c0bc3c0b0527420ed088118155031a468292542b9e1ed985ea8102f9339e1e5982eac670e052b02d64)).1
private def s78 : State := .search 5135 6720 83 3
private def z78 : Certificate := (decode 4096 (inflate 489 0x168c2c603f959026c857ef61ef057dafe38ce89039d703492fe2ca51fd1c27033187e5651f29f60604e923612352fc836e6888a73227bc60ce0a4de624e16a4f193e28f181b72e0d181d4a5eab48c14e1080820e0c4c07f5def0b37f546bcdf22c70af08902b20afb82d606b58484c5f2bd0024cf070913e280981af2121dc71a20c4ac6ac3d19a304185544af2060a3b8d83503120d00e0c126bc2c13664245d298b31df79299d0e51f5091d61d39091987e54a385923cac1e8bde287b8aaee141d82d1a18ad8506e5a109b200bedf8a2ca240a09c0d756855c2441a612c0c469f9634e0a71c618e1668b190e1610830903f3ff006660805340e710c3ec6deb0a1c0fe201d2bc15c785784485d531697e8565776854f0a127a31c88831731ac083182268b77d25df1625c20053786ab69887304d9144189001623f90186ce6d81a8ea8b981a5b362783b321214c71420c1c07cb4070508cc12d30471be526f8b1d6113486185603f8805bb8c0b49d606a5b83a606cad0ef989090ee6841d498276608166c2c9b057d40d75d181430c0075dc15bbb00bc7c730306b1e3e31818bb8e41819031877878b6164d828764a9592a3c5f4717c82c8560015bb4c385842fc7796ade1ef582996102c8d0285f1c79c7ce70aa320581063fc200c379735e1e958292610308d0359f1c59c566eab032de2065841e6101492a15cf1859c1d1903822b00e9796a5e1e058293a102b8701bf80967c7067074a40e00607a40c737bef8ac2b51)).1
private def s79 : State := .search 65 84 89 4
private def z79 : Certificate := (decode 4096 (inflate 719 0xae366685a6e465a9d0325011909550f4c4aa2b5c089407a42564bd1e7469f93b03f15681fe4cdda28fa0c30d3216069eb83c606acc35d161090c668bb0535c20e7080235e5c578a0ae3ecb83c121aadafa169896354d5607f950826c911bc1507681897e41ff0c29e3e89818350f1f10c0c41c71dc295b053ec203b254cc9502c5859160b24af0203703482fe40b1a2a0a0c31e9bc606ccb810606a0bcbbe3a9b850360a758405a4a9a92a01950186ab07c8f851fa8a54830df4ae181aa2a8bb8fb6e0e86818ea341e92a1c2f0f7cc2cf305b2218b7050204e0ad4c301e2a4181834df2937c70d7077940c93080849508e79719e470c2b000c513445d13d03677f55f2957c7497074140cbdc08f22a88b001aae0e9281a8a060c67d0d9f1c29c1e08b01fc386f0e0134e2a5383b1207b40433e2cc481a120752560104f2363c535c0a9cf14c28a8ba3d070347c242d6d0f23e3061818803f3e77c59f5036d40c451a070be5417878e60b512b069df23e9346b0b88486b345d85bb60a1d92a664a844bc3df3054e40c677b86160a11146a9e0e0c03c28bb0521c20bb080385e5a1787ae60a66840f6f74630b128a3d82b5a06268d0aa340205c55e7075640c5b0e094792b382b000a708134681a2f9f8be2cac81b320635870289f299baac0033870249f3f27c59b1034c40e48c06240d09add704e328255814c537580d8bf4273c28a94500418471a07abe7caf8b28a06c28189e1c0867c814f1486b0853033d5c4d7081f4681e2f9f0be2c9c81ab2062d870389f299cab0438010c682b254385e5a178819a107a8404a3c859c1800c578a12e0edc81bb3fa4f9f93e3ae38acdd600349c1df1035c6b602c04c40dd16c5581f94b2822c0bd1347dd0106f9015e1ec585a160a198f27a3c8713c3e705608fc42725458be380b8abce0e2d870d61c0c27c8270800d495102f8e2ce2a33838c61c218702a08ab000c61c0947cfd1f1cbf809471f11c2bbe654aed008f78804a4a8f67c74671519c1c630e10c38153758009e70a2cc149508394200cc795b1e47fc008c60becd3d4980b081aac15246001ccf1869c1d49036240c1c8f94c11800a47c75871561c56d4192b55d6000785b16059801802b02)).1
private def s80 : State := .search 65 84 73 4
private def z80 : Certificate := (decode 4096 (inflate 629 0x1a92a299f1c71c1c9108104387f1b27414f71b05a6e29376192e2ace890e1df070d2de0a0c4dc0c90df970360c3f57c1d9cbfa11ae060b55c0c68af83a217f1c0e44845966a8fe4c49831239c4dae87316981fd0507032457438ef87adafc9b8591a0c3fad2d60612ae02ba82f8a296063cad4365eb892a319f261ec18badf88185bf2e76c18566f8fb5a240129e5584bf962160c4f4fc61991205a4e06b1b42cb0ad089029070317b7e7ef783b1e121d37cb4b70509db42e2f8a29606c98485b221367c3c396319c2d1906154de5efa8417e008168c14e108074a004c682b760eafa621a7a8994054b07682aac2baa7d3017b0713c6cbf3a074a02b212b95e593c4ec84571b558ae1e5b8a2c16524619de3ad03fc818136438026c9f7bc143067858cbc4e183075df1456c0c6b8f22c0d037034c0d55090913e5a138283b961907c51830368424299a7ec2d7b05a3430b32803d311ec18900114bf93067a88785ac2cc6a831732e73829d6268e13c1d99b023c55c3030701e3e018197e104f84008b7070acd2186d8d92a16c41fc8dc1364490624004f0fe4021e69be5bdd0b33e56338294706a382a136174604247f1a0136e3e5b85136168d828295f2982435594c42a3583121181e067c07e08c30611e98ab034cd515303696c37cb8848473480830766099982051b0b06c15b5034d6b6090d560b80f033697e201537c512b0311a7e8267838f43f3fe5b233c07850f60a5b84062609f92a042b0b72c15a5034940e490d560b72c0c6bc2845d427cb927050823e56c3829c398778c36e0ec6818da343a8d00c971525c2ac8560017e268b53c1d39091ee0121091871c77075340cbbc092a192f2b4bc42a2560014398b795ade2065841e6101492a19cf1859c1de9039baac061b8abae0e248d0a2340d67c74670a74c1608ab03a5e206e8413a10118f2114f14922c0271e4ac790aa787b26172240392063e870a96032565451f00)).1
private def s81 : State := .search 65 84 61 4
private def z81 : Certificate := (decode 4096 (inflate 723 0xc147fa4bae063c6fca967053a44d06eb85296168582bb2068c819ca9ce185d18e11b4419e241131c190ebfa132e64e6f17749a9f97166ce998316786268ba28670310658dc9f8c2d2243b27c2935956ae2095174614e0617fb3670aa489005c5174b7d80282f3bc6fcf1c4ea4ce1f959c727a9096a4a7724645d21a9a24bd5bb76d68517030782e06d05fcb00b060805e0a27cb33ed2dc89049cf0531f39b63f961660c0859c0c1c3381b8ed0bd1fd1da7031d93e145af3aa60c0929c0ce49f918a60c31d104fec2a27c282517413122412fb1c39c3f47c55f112000cedcf6b425b0a9889030c70343615d112011a2240e51c0e5f2f5724e0a3fcc01e2cfd848bfa621819ae101492a0d270a58c2da3057840da103287ba70584ec2473961f33e2aec89009591219659663f932660c14f20fc9f0a3d45d36a782bb6d07ae72547f2c14c181053819f386b2cab247f4349c0c00e1c281224027c44812e3818ed1f155c44810e38182cc70312db9cc3f9498e063147c561b2f5792dfadd7a985e1fe92a305f1c29c1fd824870a21c1f9097a0a3d90856686761c14865f8c1aa243a57c1c48af8382997032317e46a5830945f070722e062217c1c502f8f80a241f73c149fce7bda4b912061ce067de1ada2e83164483de4126587e4f8abd224025a44857a27a8fe40a9830714f051093e14728ba4fec89b41bebab61fcb0630606a8e0655b91932abc1fcf9870300392d2aa97cbd56e0ea49500f95fcb09b063237e30468903dd7036f2fe2c965fc75d512052ae063457c54951207b2e064e2fcb8cb6342d1475174514e06d91fca913452a758237e50c18c5e93044817900bbbe1e1e83071df140ec0c74df93a9a0c386fc9cf57e35c2dd589b24cd950320c2044ef8f93a24183bc2cf79542afe2c486fc500d1217abe145df12d60c532fc409fc36375593f763c2cd9e228c187e0f8fac224031044800d784841df2d6dc15975876e7f143e2fcf92f0a2970b22a1c3652892f5739e1ec982a3d7f1d774481e3b81a4d7f167aafe7c5b81909bf2366c1804ec8900459174588e06fc1fcb043060901e16feb396e0a51bef24c5114fdbc25061217e537519e1c7c9f9334e16d4830cb0f02999709f277ae61ea55)).1
private def s82 : State := .search 65 84 47 4
private def z82 : Certificate := (decode 4096 (inflate 611 0x2963e781fc29281f85a117f14081fe2c2407c29cdcd17caf83d956d7d12b989104cf063733e760b3fca8b1365321e06ef5fbb9b8b782a7c7eee6f79000704fc8c1306087d97d693c4480c718308d1f1f6c4482da90518e0610d4aeb10348ba394703195b82c4785a932a10ee1faba4eb915666e5b8392240724c1865a22c738a09f91826c6f1831bee4dc8ba31c7031edb8d61f8c262243947c2919956d621a9174528e061eee2cad2488900509174c7700238ea986fc61834d266577cf44d3063327e30d489034a7030c29e0a5ce1b4a2e8a49c0c79a22427e28848901de36738c18af5d3d87e46b18304b52e6b4862240568c184c8f8a9a2241dee03c470309771c5884245d1023818bea61d43c2cb1950d62c941f91d46666a4fca833d453c1422a785baa2e8d29c0c53a22e70c65d624c1879a268e2105174404e061bd48658f0b0e5995917496a4a7e90c44816a38184fb8aa1fca5470322d74696e2887e30088901dc30617d4d39683307e566183000e572b24ccac498181dd5375657d2ec14407e16015fc3cb91747605650903bde309b8abae1465859160a9ca5b8e15463446cd66f9dbe07f155f1fddcd451c1839dc2c70c45664178813fe63c2d79e278dcce3c2d496c3f2d58c1825a9a897907032d65db3732cc18cbce24a7e5699f1f9107853a4480a69830cc9f151a4482ca782828a7030ffd973886945d14938188b441213c2c45950bea49f5d33dc839d558c18b7721659919e218ff88f0b3a45d2b0c99b273ec78a8ca241a4bc2c53174612eac228903417e605c0d7e3f953e7d0e7828d72ca7c2bb2241bf21579cf31fc993306060ce060d69c0d3b68468fe8453818d49f0a65758530605a4e066c4fcad93061d6882df61213e14428ba0809120fea4df5d19a3e2a3889000736e635a1f5853444812a381bab0a288900d9112abcbe5eb147c41f524704edaa55)).1
private def s83 : State := .search 65 84 37 4
private def z83 : Certificate := (decode 4096 (inflate 562 0x2008320336ec1fc0c8c939b26520ff8a0f17f0768a3e06b307c0c1a65890213312043c6240e70c485487818dddf0a63c5d22b782878af825cc1874cf8f932241d53e09e3060e6a4244785a122e8961c0c4b533a5c941e77dc153f86d890e228bf81162295a34cccd1a0ec650ae8f3181ff3e06c481cb18902077033497e1e66ea9c60c7dae983d2408902b205535e998112032060c24a99403f180044815246ec451883e8a060c09c81c2bac01fca80389fe7c002088ba7ed61303c2c61d520c18455378620411747641c03f900060c027ec0c26ef8c2f7e7646cd61196968448358b39575083f903060c0941c0c188381a22d0d01fd27202807c2901e200c181af7850fa0c4f88a39ef070f76daf09154de1aae39c14238b2d5c851174510e0621a99b3d26089018836340c18b15d2807e460183042d6ffcdbde0e7788a29ef1f1ec0c8f626bc240b468625af2c38187b166ab91222e8c21c0c7d532607e30a089010837340c18915d3007e5a01e43be28fd8189dbf272f41866dfa1bde14ee83008bb6ca2435c7da70c1857534662151d510c18218b7c614c112029060c32a9962ba700fc8c03677dc2dfdd477c50fb0315b7e4e1e830f5bf473bc295d060127607332b9a6061bc58650f0b0c45d164381896a662b93c3acc1830eaa6c8c41822e8dc8072d61003c2dfd7e7dc2dbd8977c507b031eb7e4eae83095bf3f3bc289d632accde50902386fc61831e83f18284481c4381843165cb90c22e8a41c0c4553347a4811202806c6fb859face7b8597bd0ef8c376062d6fc9c5d061cb7e52778523ac655999744f075f4de1aae43cba7a89603fe3a401fc553a7f8b3757f4375c0ff6fb883491f032db3e0a476fcb9aa552f4a07a55)).1
private def s84 : State := .search 845 1098 107 4
private def z84 : Certificate := (decode 4096 (inflate 519 0x29a06c6818355f4957c7157074540cf3080d4950e179705e21382ba0e0ea681886343e8d00d571555c1d15031646835254385e1e4585a160a2a9cac3761392a18af2b2bc40d30824c2029254205e30f383af206278709e1c2a9cb0115037940c1c2f9f8be3a0b83bf2065e8404e3c8733c8e6856068be2cc281b0a063f870359f2a73c3cb305827140b0b02c14bd0809c791ccf8e2ce15fc06b3e3ab383b320646e0400c0ac8188e1c1e8f22afe0174c156903b50b288c06340c7d1a1746804ab8f8ae0ef2818d2341292a142f0f42c2c0b05154e55f3d400764a842bcacaf1024c20e3080c49508178a3ce0edc818ee1c2a9baac06cb8ab2e0e288d0a2340817c71e70a5cc14edc09a18125e617d0c5f1c79c1d39033b420331e45411601092a7e3c8673c3db3055640c670ed22b008e7879660a46840f6f700418ce0e8c819ea1152560154f1829c5554c0594e5580019468162fa38be2ca281a8a06208d02d9f2673c3db3059c1603525494950285858160a5e8404e3c8e67c71670a9a160511a01bce2af383a72062b870663c8433c8e046017c386f0e0733e38b3852660b02300ae1c0867c75a70a34c2e00604640c5b0e0d4792b600493e40560acd0b0001fc385f0e01ace3eb383b32063d8705a3c8a822c09d080319e5a6787ba60a6a8455f8a99858660a5a8406a3c8a80f15530539700aa8349c1ed42c92715b30508c793d1e42a9e1e2985c88c03d870f61c0d27c75271580f1453052942054ac0c47914acabac006538f94e0ee481d5d8052840423c952c0861c2a62d6402898290a11df564010334)).1
private def s85 : State := .search 845 1098 97 4
private def z85 : Certificate := (decode 4096 (inflate 649 0x268d09a340315c54570a72c2dcb05923ea101b92a1caf2e2bc408b083cc20591a1646aaeab14c145d1a0dc950e5787a5616958285a4a9a92a245f29823f2103e8d0355f2a6bc3cab0522c208b080325e5a978a4115cc787836160d829b6101d92a295f1c15c1de5035940c1c2f9f8be53377242000c6818fa342e8d009571f15c1de5031a46825254285e1e85858160a2a9cac232815ac2c6b0508c95232542a5e1e2582b8a06308d03d9f4267c7272ac0ac95026585a960a71840524a8817c75e7076e40db9039bab00c9796a5e1ec58298610208d02d9f1c39c54e7159bb00c3080fc790ae78a1ce0eec81d5d560773c3d73054e40c577bc90399f2033c3c330b802043305efaca1aac05abe4cd787b560a6584197dc9796a5e284b8ac117f19420de1e7582936103a8d0315f1d65c7d970712468711a0acd1510310c687d1a06abe3aab851560a458405a4a9692a058b0b62c2e685611c1c16af9f2be3aab83b2a06458405a4a844bcad2f1030c22705dfd03d5f1c35c54d70711468791a068be3a8b851160a418407e3c978f22a72ac072be52af8b2ca06b281892340a17c982f0f7cc14dd0837422705811468044b8fa2e0ec28188234178f219cf0f6cc2e68601c468711a060be3af3851e60a4e840763c95fe03d9f1d39c1d39033b420331e4ae486f0e0733e4067878661798018ce141982c0102e982aac2b462c042609f92a19af0f6ac15550311468162fa38be2ce281a8a0737558460a1f92a5e4a846bc3cab056540c791a068be7c2f8b28a06a281ce56d19428de5a37881b6104de049508578c32e0ed2818e234388d00a72bcdd85e4a872bc8caf103cc20b308094950a178c02e0efc818be1c37bdce0b01592a664a8152c2d4b0538c203125440be38f383a72069c81ce560798401c2f230bc3c0b053f4205f0e04b3e3904e291616458290610178f2359f1d59c1e09c53cc14dd080ec7914cf8e0ce2bfb0239e1e5982b3206238755d8046840f6f655409a61658a22ac7a55)).1
private def s86 : State := .search 845 1098 79 4
private def z86 : Certificate := (decode 4096 (inflate 497 0x662fc3cdd060629e142883132268f77ca5df261bc40042b8fb2e14658599616552cb3e38ab8f8ae0e2c8d0b2341a92a56b233838664a874bcb92f1024c20e308ababc4f1455c1d150316468591a01a2e3e8b8ac91a54e2ac148b08164681a2f8ea2e2a8b83e9159f56540c791a0b4950897879161645ebc08c0348d04a4a850bc3c0b0b02c1768050bc3c0b053f420bd08a92ac06f383b7206dc81dfc0239859582baf2b01bfe260fc81ef2b3bc51d71555c1c2ae281800ab080cc95232540a9616a582a4a07245789e209a819d6101992a1d2f234bc40930838c2348affa8ea340c57ca8af0f32c14d30824c200c1791c08bc8f9335e1ed582996103c8d02c5f1c25c7d17071846bb2b5ddb2a063c8d0345f2a4bc3c8b0530c2083c08120997074940ce3080a49508179739e1f02300e2341892a102f0f3cc2d7305922c0411a05b3e38738a9ce2b0160372063b870ab8a589243558024dc282b051625e20aa81aaa06658411780553bc38029585a560a8a81bca07002d33e3a6b83baa06aaf32be842f9025e469791c89a90300bd61675829378125462be3acb83b4a0692d68be530455a460a0d57d255f1c55c1d15033cc2035254385e5c17884e161030bc9502d5859560a458405a4a8d17c7517076140d85f39a15804ab8f8ae0ef2818d2341292a142f0f02c2c0b059c201a50312468142f9505e1ef9829ba106e84408c0e2818c2341092a15cf0f5cc2c730bda00de70a3cc149d080ec792b003013a101d8f216c0158f229595286ab07b00)).1
private def s87 : State := .search 1955 2592 331 3
private def z87 : Certificate := (decode 4096 (inflate 481 0x64b93822e8220448396b1854c6edf9f3de0e2b6fd05ef0747c243cef87aba0c0e3bc289d0631c4511b1d795cf3f3b59103f18604481b900a5ad81883f59cf70b6f5f8f70b77761df142ec0c72df93a3a0c216fd096f0a3b6275e571cc0c0290eaa060c12b5b830a0089015f7056fc240e7b82845df2e5dc1424ef95aee0a5388a3362fb84819b7054dc244cdf9616e17348625aa8208902f202407c2881e200c1816f7850fa0c0a7bc1c7adfa3ec472df9fec58f09083be1e76830256f0a6b418eb11454121aaf19c14336b1654d216940448316b3fc45047d819de22821ec0c1a778f9775a778f87606216fcb1b70536c4506ad81956229537c8e690c2c01103060a5ac801f8c3f606376fc9cbd0619b7e4e6eb38ee16cebf0ee16f6ff1be306d818e9bf274b41844df94c121ab007bde0edf8484ddf0f2f4181e77851ba0c09d88c5bf43d88d9bf3ef83af75b94b4181e378ac921ac03bc4514f783a3e12065dc152f09028ee0a1f37c8db7050e9be5c5b829962288f83ce1205b22043d93edb9e1214eda1ee06d81a6ea8ad81b2f0c378519bb1b9a8980d71141276066388a0ddbfd5bc7d5be65bc545b031637e4dcf24c45150d60085bf2c6dc146d7a55c24657a79c2458df8e1360671cb86e17462c037e055b0b9a0c79b089a0c49cbf4987ba9a16019f01637e8f811c37e7f8161c24206f91cd1001237caf9e1837cafa47e88a2a48ac037482eaf91f77240b6bc7ceb03a92c03aaf91a56050c)).1
private def s88 : State := .search 2465 3240 131 3
private def z88 : Certificate := (decode 4096 (inflate 481 0x25a1fe8e5189029231207b86241161f3507f76bc2d4b662545d2df6630fe86a381819f705040de149a831aa228bb2ac61238a7bdb3c6783a6b0c278f92606304fc81c70b5c59d4705804ccae238382523121911e063743c0c488781919bf0f68f55530632738941f95b060c2f6fd0b6219b68e0bf2679c2cb9061aa7e3ae981a6ae089818bf4ab1818b43f3ee5b12121f07c8d870b2acccb7fa2223e16221fc3d383f87b5e2e8b55c0c6d96408fe7e638183720bf84861df2e2dc141f650eb3e28d981b9a121fde8520c59c69e3d18e5478d1f2bf79b358aa97b00badf87b47aac983086dcb8b497606dbaa0560699848705f2be08354f070fa3e30b181b32121ac72220c7cc6a43b19a9c431061c89039c70320dc901d52dc2c4d7325c2d45061ba7e8394031f30e5689a3c8f1f28c0ca58c61c2c616341c14a1ac9bc358042f49f60624d30560699aa36606e68484c9f2d29c1415be0f83e286181aa21211cd0820c50b8b2a490d580c1bf1c72c0c7e9f94e50449f9f09e14f8831bae28484804c1061c07e5207853f60a4f841de115286ac0515a2cc0d8d5404c0db90908a3e46a38282ae81807c51f71f3dc29bb0523c22a2601127e9227838b43f4923c29e106365c5c109009760a8e81bda066b84518ac0edf0b83f4943c2821062c5c53d03032de309b8acdf8ad083192268d03c5483d13bc40731a064df8afd82a7a06aee88de21b40acc133304031be7922dc2004eb83eac1aaf905802b51)).1
private def s89 : State := .search 2465 3240 101 3
private def z89 : Certificate := (decode 4096 (inflate 511 0x146f18541fe82a18904887d441c18edf20820f12038304807fe7bc2c7fe75ec1872ef8f87a24007f37e20182bc15c8bf9f22e06402fc4026a78290b9c5f0fc8ce30612db9d58842754c3060e62df185104480a01830fdbf270f5cc770b0758cb70b4b760df1846c0c3302864cdf5036d40c3a43830b10f037107e14f81fc3c303f91a826c81680fe1ea01fc3dffd63ec18f6df8791e2e894dc0d82bf8b3517f161133e14ba8ba454f057cda0736e555a1d83fa0b0e064ab90c22e822044816f783b3e121a77c3d1d06072de14168303b02372fd26f15286cbd56d582b4a0604184d900820fc29b03f969826c8920c481681890980fe65dc0c406f83bf17f1c214487796598fe4c69831cb9c57ae85f16f41fd2487032e57426ef87abace5b85a5a0c2cd3036061dae3aa0c1c57c502b031b17e4e92830aa1b2f78c20c3082423e0abe0fc7d707f8b157e40e60c482c838312be484d1bdd7f471dc0c1c2b818905f0775da5a91210e89fc3f932c60c43ae9daba12b5bfe12276fcb177050216e0a51b096a0c4688a3714c5848136e44beefdc3baa34ccbecf9619e204f07c2d383f8c260ff4130c4802041fc404cef8504e2e996bc15b8bf8e1f22429cb0ab44b6b4b22240861c0d2969104483007859facedb8281fbaed848ccbf26ce81b4068b0bf20c6f89a3b288ebcce65ed684000e48f829111f0560e8deda35d07e3ee03fc5928bf9f82e06594fcb4d3060102224016f41852df9f2de14a6c4abe5d9d0cdbc85060eb3e1eac831cf06d382baa122ac3b8ab0ecdd402665631c7dab22)).1
private def s90 : State := .power 85 108 29 1 3
private def z90 : Certificate := (decode 4096 (inflate 556 0x68c29ccbf8a0aa240e7bc1ceb134591e2ae181982269d98228df16048be922f901759f1d25c1c711a1446854ab4cc1435254225e5c1788186119829c28cb0534c2039254a495039849c1c162f8e12e14c582986101092a7e3c85911651f2752c14930814468182f8ebce2af38540900a281906101f8f219cf2d73c8f300773c3d73053b422006027700ac054aebcbb4d1028e246b0bc18e4ef9ab98ff1d7c4480a85830482f052817e4605830402f052fa7e307c8909f2c1973c142ce785aba2e8939c0c5396438fe867381819b3061365957880b5994d17415121aae08c1848df9f3ae06ee5fc7075120b35e0a4b2fc410cbf903560c6d2fc615512009962e82454482057828dc5f0a6cf58cb060114a242517c1c06628903917030782e063417c1dc0bf9482e062017c1c6f9677e14791211e59ef852e44824e785b3b2afbb426c7f4959c0cebc34b79d33063cf3848cf8531bac198303da7f399cccacd5818d30e556fc3d4f663dc5d36b782ab57f1c6b4480c2dea0de0a546fc618d120486e061f6bc15bcbf93a76cccd8ba51af050d95e1635eb1560c3c57c1da4bf93a162e8f65c0d78bf95397cad2890114b06148be0e7c2fc60c5120722fa28583160bf1003be7a8e782859cf0531f0c6d174af903a338182da70315e896a3f9f14e0631d13647f2c24c18a9ce1c688554497cbdfd13413ee0eecd1a5346b8d1a203f1f601fe3a003fc99fb063bb7e20736fc403c7782a4d7f291dc0cfcdf880696f052e37e204d2fc8d2b061d8be0ee85fc9d3dd66cc1829e476da5291202a260c30d11eeba4d0fc8ca37308c18fd722c45d1e43818a6a64cf4a82242207c28c1957fc240a7b82a3f7538864ccd71a1ec88b54d)).1
private def s91 : State := .search 2635 3456 103 3
private def z91 : Certificate := (decode 4096 (inflate 509 0xc8819089f0b188fe1efe1fc3c5c3f8a030ff1c6744818cb81b417f165f0fe7e63819843f2b30c18049d8181f3a85848d8bf2cdf97e2693fa18f985382967061385813ee8f8a2c6068cb8246070197ac6328bfd2413f15011fe3aec3fc711d120f15e0a45e18f22e90d48500f0b6f4187cdfa0fc02f9115a7e4cb3859320c2e4fc759303695c0e30311e94a3031887e85744c6ea665721c54871f191fe7c4989009f87f94bc6240a00c4816cb8198f8602eb3860c72ae9b6229e37c60eb0346c240202f2ba6065589a449f1424c0c5e1fa4ef86bc708c0c6da550c0d9109154bde108184384e27818b84f036427e0e3a03c0dfabf8e20a240f09c0cab7248758770b2b58d970b49418605f9f6503a4f880dc3f2631c2dd10612f1dc3035c5504303126965ec08400086df87aba2e9553c1438078587bef5c094186e9f8eba606244fd044f071cf1c11061307e5374087c4471a0b4c13530454121aac04b8e06cab43ce122fc7b16062d4fc99a70530f68c70b545cc870b70418701f94f8033304029a0702862087be64bc7c0b0310f4d13033b60fde5489a7be25f8413e10338d0f6340106c16a50d580405f2339c14ab8c71c15699bba2c21224c02ba06ce8196e104b8400cd70aa89806fa548c0c441f9600e0a4f8405a609a982056b0b1ac155503455b272c1387601f1400c0c571a049be526f8b3aa06aa819161079840aa6eac033de283b83a9a062e8d09a340265c7c970765411580a37c74d7074540de503060be53246032a06348d092340280ab00c179585e1f6013ded2b51)).1
private def s92 : State := .search 2635 3456 73 3
private def z92 : Certificate := (decode 4096 (inflate 583 0x5b9061dbbe0eb75fc9d1fd66efa0ef0559afe3a8e89015db061d9be0e7a6fc40c4df958b6c64d83191bf0f31c5d121b818c0df073797e30ba890ad5f0a0ee55ccbf93bd62e8b55fccaf05452fe38ca890050b174815e0a014cf9d4b6712f8d2f053e17e46c5fb85e0a190bc14f05f87a862e920bc14a05f878062e8f79c0dff683bf388e9f972e60c2dcb25f0a9c890a72c17f226ed22c89011336774c1a050c99ccd759bf025b46ba0fc54d07f8e320ff20084d92043b1a826c802a7c9e01f8f900ff20004d9007b6fc3c9f666bc5d2a7782b757f1d134480c35f195e0a722fc51451205bce061ff232f103ab33ca2e93fb0404f0b3e788e30612db975887245d122381a887f2c70f95a112030860c3ea9953d220890372015a3432665803c289b0b350fe28143fd1d23120c88fc623831ffe41c61f50879321c1820438317be446f92503f15701fe2c345bc140ea5830a85f152144822e7c12a7d1f608b1e16ac8ba3d4703165b89d725479d83061d54da1883f41876df93abac6db85adace9b8599a0c1437c501b038143266ba81882341071c189a8f82acc3f1f461fe2c6247c141811890698706377c864f782921bf235ad9df3d8f210b867c8ba4752650fc6011121bd4c5553059de148e83176228af8026f0f5b839606b984876dee28303aeafebcd125eee840309f2c424d91ef189024e312062c6242c63f9803121a3be141d8ba68af050494e0601610fe4ca1831f3d2408903cef154ef9b02f5c35951309165680b0327c4d3bf429dc4cb134789e2ac9819c707229995dc70a18c2c923f879847f0f2f0fe289c3fc70a87f8e93a243237c1c54cf8a9d2241213c2cb995545a0ab11450de2af5819eafacb8594ac7ff3de30670526c4d3bbd32418709f9489e0e27c04065eab28cedab22)).1
private def s93 : State := .search 3145 4104 73 3
private def z93 : Certificate := (decode 4096 (inflate 542 0x63383bd206b4fe93e7e4f8e84e15222bbde7c0f77368170619b9e062273c0d889f838e45f151e44812e3818e41f0a7f64f72ca83172c21c8312e268b53c7d53030398e0a0823c2961063a44d11744842471805f40e890d56cf5000927c804f0f04c2c13050dc6537194ac091b1551d5545364014210c15fc9873cd23c2dd1661d418959cff9f6268f13c1d39b223c5423030681e3e81819022697982016dd19a430fb1b1ec385b0e094790042840ba1c0d47d251f2781158af2a63f108b121d438f82f82a2264b91fc4039dc7fde5af1f0ac0c16a78a8a6063be38460674e600e0a6f841de10071bcb46f1066b5e5ad7884d218e5838e61c29870623c908f23d1f1615438331943a1e5c8791c08ac17a089624178cac42f036c4c9a63f8a28eaa6d837b168bf9021f7013a5b16066bc604e1638b3a0e1620fbcc10cb78c06e0e9a8188a342c8d00c1715924355f774026206988195210648408af890819c211fc744c8f5174cc656a8f853866a7d81b426416830e21c54b118a268ff027a06cefeabe52af8e92e0e82819bb811e452aa1ab06440f4fa71a5f18103922c847505dc15a13245418910870c2429195b61c501f901de1e8d859d60a1c92a524a8673c3d33057a40e18560b465351944feaaec643ee02f1f41d296705604c989456ec152d0313468551a0102e2af383ab2062d8704a3c95a3160e1081843803004a465609f9501fc3cb061be5857878961645828663c918f2114f10654e558208700954b17dee2e80d57cb12f0f42c2df3050f479351e4289e2939602b004cb852160a768419bdc279689e1f34300184f0f58c2c6305a92b0148fa0a3e396a2c420b30c)).1
private def s94 : State := .power 85 108 37 1 3
private def z94 : Certificate := (decode 4096 (inflate 898 0x13f04f40d54be3eb60f31159699771535c1c97080a4c108379735e204d84136103a8d0aa3405811689f2776c2cdb0525c202930441be38eb83b6a069a818315f4157cb12f2e4bc5272ac23c6077071ac686b1a051be381b853d60a6d840764a9592a042b0b72c1565035940e88ac43c402b30443be38db8f96e0e318d086340b57c70d70a6ac14cb080f4952d254089616c582aaa1abd9085e60803dc206b1a071be526f8b2ea06da818ea340c57ca8af0f32c14930824c200c1791d44bf3a019ee2a7b851760a071bc6037077d40d75ad57ca55f1c15c1d650324c2039254305e5617884061abc90808f7155dc283b0b76c15ad4b75c296b052ac20cbee4bcb52f0f62c14c3081046816cf8e9ce2a738ac061ab04740cb70835c20731a0026a0655840464a9e92a044b0b62c14c3080fc7916cf8e9ce0eec81aaabc0d37cfcdf261bc403b25462be3acb8ab2e0e388d0a2340817c71e70a5cc149dc086158313047abe2c328d07a4a864bcad2f1030c2083080bc7908e78c0ce0e6586215af1008c95162f8e12e3e8b83882343f870359f1d19c29d305a22b000b2819a6101492a524a815cc2c730523420251e454e5800967c75a71f29c1c7d0e175ef300713c8c4f10fc6485d0e012a980ab0aebde7421bd54627fdaa01ff1d62c0d05a34e68cb5f2317c8d9f25468d61a3307c9febf9397ecccf8ba51ef05099de16d7f11760c2c77c1d46bf939ee2e896dc0ddabf931b7ca968901d9b061b1be0e546fc504d120686e060406c18fe5f88010ebd86bc1430d7829f4bf0f5ac5d265782954bf102c97e1e25ea8560c612fc3df3e272c18462f8fb4a240158d9943174905e0ac05fc70f912043ce06f7b410d3f183644814b38185bc810f24921b2f97aade9c892a01909f853047f2b024d91cf189038e31210b1ffa3189020a31204306240e5dc0d7abf8e1ea24192bc2c0b662f654a49f8c092243427c28799524dc9b1663845d3b6b785a40112031ee0a73cbb6e0aebc3604c31147de0ad615541895114ad46665c57cfc5f2934c485ca7819e49f0b128fe202113c0c0c389b231c3121821e06476fc3dc7174cb5e0a180bc14f3c34579de3062bdc9a9174508e06bcb43a2d03d6fc80770b7b418757a1bd686be62bc7dcb03266cf4038ad016d93997ab5cf10334203d1e4593e52aa66420cacf8589c7f0f358fe1e131fc61647f8ea80ff1d4d4486e2f838d89f15424483647858932aaf84804f5061697e7e57850ca0c1217cb7821667c3c1989dea920c49ed04e0adc8489f00b4bcc065ee4e0479331e409a616a98292b81002f03e3a9e3fcf9731201310ff4240c48102b818dc9f0a1e788c3f777cb577050b2be5b8464c24494f31dc545090ba3e56e382a3342478aa46060eba22342078acbdc1087ae619ebb)).1
private def s95 : State := .search 3485 4536 67 3
private def z95 : Certificate := (decode 4096 (inflate 620 0x70be2c2f8704e3c8533c8ccf102d420b508094790e2791ce0db1b7c4c9b8bf8a18eb6d29b2009108668fe5451e13be5c5b828405f2d39c14cb8c71c15699bba2c21224c02ba06ce8196e104b8400cd70a9a431ab077140d450320c20fd0817df119033d420351e49479024985a260b4662c29933b429fe824f77375970617438928f85ac66abe8905632afcb0281eee6eabe28c5818f93f4153c1c621f9f5d121a177ca8ef0f26c14db0826c200c9795a5e1e95d79582f200bc50171f79c28f30b5cc15d94b69c29530539420a50803b1e5cc78a4e556f38c14eaa4a9b2289eee6902e0c42843543f0a58cec151213438da9f8c08ea091a2a066a7981937066385aa2c603858039b30430de28eb83b2a06348d0e23402924355b7741bce0e76840ce1c238707a3c968f2249f161f4382f194231e57f5a23d20acc993497f10524c9231747a3ddcd523c2d6335304482b195037e828f773415f1461d41670503a0e0afe818d634298d00d971f25c1d050313c38331e41d5e1ad4ebc7904d3852a6162982a9206a48190a9c3182aa206328708af7382b07a3cba03c0c211e5503e14b19dad606e89914a0c328710e269e8cab13f2643f13960937c81af0f32c2c4b050ec792b1e42a9e1e4985d910062840fa1c2e8706e32938ca391f161643835ed9bb0563355cc0ca90851424650e2344d160f773641f2d43ed80f0a20cec7707050be4ce78786616698287e3297f6d11580623cac8f1461c55870a50c140c0791ea9e1321ec2cc33b6dc29833b35c55075b2bc5007500bc40391e47a3e3aa38aa8e0f37558341f2a43cb80f1441c1c2b003221fa0af9001fa02fa083ddcd892a2e5076a72c60aa881fac590eecb09071541c2903d7ac8c21c618410210dc8197a6a33838391f2a23c3d430b81185f7147bc9caa597ded49f2a9eae6f8f081fe6aeac1bc6c54b11dea09f161a43839ed80ab000a081c00c146)).1
private def s96 : State := .power 85 108 41 1 3
private def z96 : Certificate := (decode 4096 (inflate 802 0x1f902a6712f14d73007eee6b16e0c3a6fbb9b391364680ab796ade1ecd8298e103e8d0355f1d55c7d570711468791a0b4952d254acd0ae23850760a129827260861bc3deb056d40c751a052be82af8b2ca06b2819a611462cfe808778a36e0ee681a9a060f57d1d5f1c35c1d550322c203d254325e56978814611512b0de4efd859f60aeea596e144d8290e107d8401caf2e2bc3d2b053cc20691a048be388b8f82e0f642f4e8300f973de307b8a9ee145d8281c6f180dc1d75035d6b55f4157c7597076940c93080a4950c179585e2101af22e201798225df2977ca8ef2e5bc60b70705abe4cd78795616958285a4a9a92a1c2f0f42c15050317c3812cf9fb3e5301af0ce20808481cef181dc7db70a56c2c5b055352cd70a2ac148b083cc200e179705e1ef9829da10338702a030d6a4140eb78a16e3e9b85236160d82aea962b851960a5184106100433c8d4f0f64c16a26010c685d1a09c953b25462be2c3b870463c8713cb44f103a422705609c9514afa0abe40978806a3c8a27c74c71531c1e68560cc952325450be2c298707e328723c8c8f0f9a2182f1439c1c168f9611e1ee18598617024319e20138ca311f1d21c5648b00108e146182c8901642b1de22b92bcc9fb1747b9e95ff7b68d4da31521e068a0fc29483f878107f105668d69a35207e14f01fc3da03f882c03f0a600fe20bf5fc591ebfa11ee060c3dc0d0ebf8e1ba24153bc14f2df8828d7f2a0ec18fcdf8c1da240175c5d0696890616f05171be1433eb1360c021d4486aaf83809e5120432e060d45c0c782f83b017f4279c0c579614e59b78516448799671e15e91209a9e16dacaa56d0b91fcf927033a70c25174ac326733715e45f277e8fe5c749b224d31210a9e0606724d900940fc29af174cade0aae5fc752512110be0e3bd12c6d258890344703415a4a1120981e1610b327a8ae6830a1bf431bc287545054183b9134445382f8c01606374fc9d3906154e65ebd8f200a30828c20212542b9e307383bb2d92456a1e46229b26c17631e4d93633e400f845782a3f0a448903047037a5a10f091537e58eb8596a0c0242c0c083382a6a12324fc9927053f44d2e8f8816b07ef2e730870b28418552f5e465068b8aa2e0e3f870be1c0d67c75670a2cc148d089a1c21c384bc0ff2f42fc1da05f8fa38ff16432fe824b818bb44c21fc808306083be1eda831aac27c8315e268e33c5433030204e0a0923c2811063e44d1374444245980606ea8d0c37c6cf5fb)).1
private def s97 : State := .search 3655 4752 67 3
private def z97 : Certificate := (decode 4096 (inflate 584 0x1b2e2acb8509616c582b0aacb3851660a46841ea100453cad4f0f24c1688acafa7a3ca32bc0c95087897e2a93a82526c8f47bb9a23785ac66aa28907632abb70281eee6e0be2899818fc3f29df0b03f3ff03ba06258d04260872bc3dcb0b32c1421254aebcfd1b0385e300b8a82e147985ae60aeca5b4e14a9829ca1052840104f2e63c5288acbba68d7060493ddcdc01c18630e3aa7e5627dab8e066c843807f3f47bb9ae6f8c08e95b70301f6c4785243fd304acc102b585b560a59840624a8b67c75670792435e9054940c212545b3e7ccf9619e5c678c0ce0e0927cb04f0f44c2c13050dc6537194ad18f51b3b4219a5f839ca10c71fca84fd061c0d71320045d128f773455f2323f852f0a08cd5334b20c0c9f080e4c1213040a9616c58297b811e4433e390186ad662040bc3d730519c383d1e4b479124fa493e40278805e328947c75471551c1e1ac573c61de3f87ba66ad4890104fb82bc29633b4cc0dd13272418650e3544d3d195707e4c87dc78010af9605e1eb985b660a1c8f2523c8763c8ea25808c79045385326164982a120684819729c5182b2207ebf58aa72b06a4c89d0605a3ddcde27c61475011c2ca33b50c0f4ebe81ac2649d82b82640d82811cf1419c1dc903527f51f29a22ac00f8819b211f81d438550e0ceeff22487765581d8cae03f2a23ed4df4207bb9b1304483ddcd992a7232b48d06232bfbe212066c840663291f6ce581a72c420690e1243839bbda0d21c618412210bc81942108c81a0264a982af6b6278805a328ede408c2c182a8206c081903dd003381f6a4f9501f704fa14a085081bd20638203c5248b06040d01033f416a4b100cedc7157bbb9b71944ca0c94e00c2e44859ea36500a558de909182bb6948788056b213908a98f3c524380359009550b38)).1
private def s98 : State := .power 85 108 43 1 3
private def z98 : Certificate := (decode 4096 (inflate 730 0x621818a61c2a5613a26a20fc9c1b052ec2027254ec950295858560af281bca07022d13e4e5d82a3a06358d09634020dc5437076d40c751a0ac950857879961665828724a9c92a568c567bc588f0816c681c6f949be2cba81aea06268d0295f2a2bc3ccb0534c2093ee0bc8e18565bc9c01063fc204f1a1dc6833304014e10218d02d5f3e57c5995036540c791a068be5497879160a4184107816462c1c7f1a09cc13b30463be86ef902de201f92a355f1d55c55570716468591a048be388b852160a7e8406e3c9b8f256c85da000cf70a6ec2d3b057b40d6d0325d396b054d40c651a19468064b8a92e0ea2818c2341f8f219cf0f2cc2f5e998394306f78823a065b841ae10398d0c6341f92a00cb081e4681a2fa48be2c9c81ab2062d870389f2955435599940b760a358d072609498220df4257c99af100b495182f8eace2ab3838a61c318702a1aac0186e14f5859d60a9a81baa0665a73a60a94818fa1c2e8700a88c02ac208b08184685f0e08c790074840ca1c0d07ca608ac104682b1e4f479144f8b7ac25ed922b07b0e12c38211e407e4710eabaac1e8f9611e2014f6ead914b01c5602c0052a983512c2c2126889a64277e7c4d908b89b219b13642a626c9231f5147061991e06f5d18988f4b641fe40c09b270070606375bf100d35e0a612fc40d05f958160c3dcb2af10daeb0a785f660e14711203b460c3ab7146ba660fcb9436760c18d9724845d17901454cdf11453de3e3d819eec487848aa6f0d97bee100b17c992f0f62c14c30830c2015015609e1eaf1fc3dce3f8a3d8ff1c291fe38e03fd1d77e605c0d8e3f902a60c74e70b6a61277c615b0359c243f5c15418c561117519f0f7678d9f2e69c14eb134429e2ac9f309e0e0a80cbd5e478808a341692a112f2e0bc4083083f420371e4239e30b383b32073959c840e87e2316241a8ca858f0319abe3e928900d111212d4d4f796bc2965d467c3c190626e3471062b44d1a478fa46060741c1416ef953de5c778c0ee0f39af16e200917cb02f0f42c2c0b050dc79271e4299e1e9982a32d93958c84b9084097e0e0b07bb9a83782b82644eeb1460c46ae93a2292ae3f20c1067c61930313f1d2303425c0830370424200f91bde202d8d006690c2fce83dfb)).1
private def s99 : State := .search 3995 5184 61 3
private def z99 : Certificate := (decode 4096 (inflate 596 0x5abe54d79715e302b8a8ae1465828102f1879c1d39034e40c18cfa1b3e38d383b5207515cc1de932742fe2853a50760c52843d17f2c63ed9c7035c4c871174723ddcd0ed87232b84fca8c7052a44d2df12dc2097080dc9508578c12e0ec2818de1c27bdd90ae67938d60a45840245f200bcb42f1879c55e70a5cc140ea78a34e0e9481a52060c27d0c9f1caf04e300ba52ea6c8733f1157030e47942df9509fc2978ab8e947382ba264248315210ec8487a32b6c00fa341992a142f2b0bc408d082d420391e42d44aec793a560ab2818e2340573c60e71539c28b30b4cc15e95649c2913053e420f9080231e470c2b91e5817d435624178f2d15f07464c9bd060613ddcdd27c51c74a51c2c633570c0cc90860424450e3bc20690e29d3973056640c4b0e1cc38046385256185723c9ccb057140c411a0239e28b38f8ce14e985ba60ad4a584e14f1829b2106cf75450a17e2006241b8f2bedcf49912a0c0827bb9bc8f8c18ea08385b466a0181fb1ad03784c91b05484c92b0503a9e309383be206b8d6d78047383b32061a8f2389f2927c984f2b13c61c7070523e4c4787a861746312ceabc13942149090331f6c6f9011fc2afa1a3ddcda92a341eee6bc7925195dc38291956df15103d38567058094790613853c6167182b620698819d29ca182b8207396184eaaf7883a264a582a2264b9859866ab3850866a538fa0e94278a00e95f50e4650d3830077da8fa0a3e54479772987070541182119db4e14a19d84e2a43a531e3003a511e5607d423e413d5a4380302300921c388705232988ca2e500a80b140fc407d041eee694651f2830420bd3501c29b6f736ca015016100e14fb96cf51d280a954c807f083e4d3d57c6d3b559ea2a505682dfc1b2813c6cad0b2a98ceeee69c849d3b5bc9a78b38dda99b0a2ca6fc3280aa153338)).1
private def s100 : State := .power 85 108 53 1 3
private def z100 : Certificate := (decode 4096 (inflate 746 0xaf080b4c1061b853d6167582a6a06ea819969cc582b0a063f870be1c0219c55a7077240ea50d5f4c4771a08cc108b7883ea066d84136102a8d0ca341e92a00c30817c3810cfa393e2c8481be207512dd3408f7919de1ead82b9a063e8d014af1415c7d970a22c2df3055652cc70a48c14b1088616a9a0f37c71370a7ac14eb08068be4ce79199e28538aa4e14718281c0f0f4ad19041b851d60a558402d9f2c53cad4f1871c7cc70a48c14080791ce0b01992a11cf105c40ca908f60921c28870423282822ac049383e9c710e144383f2137415db0a8120081081bc6ddb0a4dcae7895802016b1f2bc80ac0c594dd56022dc1d0d030ec9518afa1abe409796a5e308b8382d9f2a73c3cb30b4cc142d1e4d4790a278a2aa1aafbb27c370614468fa4f829da10b1c43266a658190a10fa848fa1c4989a251eee6a23e4647db21e14119a80696cb852160a768415bdc279689e1f512dd341c6f950de1e358288a341a92a4a4a8e17ca45f2a0bc402b1e4633e3ad38f94e0e3e870baf75168c1da5324b8fe280baa917d11e50b7e4e499ab26067c842921236871d3588f7735e60998cace34168ca8634004e40c8d080e479311e40b4617513246c16af9f2be382b851960a518402d9f2a73cb8cf1459c7c670a74c140e478a08e0ed081d783b255819e068a9914fc417e82de14399db660635871b2268271d546f1851c296503544c98b05784c8730b30cec670a60cd4a7070423e408787c30b079840724a8817c74e707334207b0e16c38291e48479128f8b0a2f7382b1a61090c29ceb65382b326430830723ca98d0118fc467c988fb527d0d1eee6d4791a0f773423c928cada1c188caaaf88081d11820582af2062b870154f1429c55270a58c2da3054452e72b04e4c8d10611c38ff080a479651a0391f50cf9511f704fa103ddcdf8ca241eee6ec653919594382119565f272ac0593e3a9383fe3d62c8705232988ca2e500a822c4533525c1df13234c14450e2a420690e2c42091084840cc1086040d01327dc60eeee6dc842b02301f2100dde01e56078c1de93280ac86048663f111f2750cd7d4819a80e2a03a84f51b282742db7b69406642cd8ac9158027bcb27895908f63665801817b5b9ea3a50568596fc3280f485eb1580b00d50b15c8cb0d5aad312521329626eab)).1
private def s101 : State := .search 85 108 61 4
private def z101 : Certificate := (decode 4096 (inflate 554 0x135035540c591a094950ea7883a207a7fc8c21c208706e42159a1583d254305e30d383a62061c8ca3e502f8d9da165b8a411560533c6027074440c3f2113c6ddb0a0dcba98958120543052f414471b3542c5723cc01678822bc76a4ac00a54b102301e61069840624a8f67c71a7072a420590e124383119484651b28054dd561292abc3f4117bb9b79a2ccecd70a54cd41707424c993051943bd834871221070842820640843f62af77735e4227a436e2937558205f1c39c28d3053a42015bc9ea6e422b8db3615344bc79531a0793ddcd38f2389eee6e4790a47f0a3e4e819a80e147b7b9b65027a40ee28b77736642469a8de53045819a10218703c1f277dc41ed0b2dc506f429d691560b27bb9ad1e4413ddcd78ca150ef73683e4e7b7b9b6501d90ab62ab777366423da43ae4702408860a5e828f6366a858ae479812438e1080dc853b073d4d5af2aa629637fb018de4e2b8a5fc192823414734865c52fe0055814b124e2a660a74840d21c0b9401e988d9d096370460b860ac0818ee361a908e637245603250099d016b206afa14aa858018533053a420490e01aee20f5852ae574c4ac88b2199ab4e0ea8992460a90993060a6e9a9de4eebe24e825214ac5648ac0330e1481829da0a358d9ca17aa2c421a10330421fb0756d6e78822bbb9a521abab0192804ce80b5919d20370f15eda7405ac81abe852aa1abea18d954c39207ca00cb78e95e2cca80ab0133a044e82a5540ace4658bf81e7a8a940367403abac1fb4a9ea2a5066829aa6a5793e60094c4257d14aa62531731b10d21e714b50da36ab06d0064ac802014b075cc2ac015452a980a583ae6156052d6ebe85bbada376a158298bdf192c4cb00)).1
private def s102 : State := .search 85 108 47 4
private def z102 : Certificate := (decode 4096 (inflate 991 0x580cb78a16e0ec681a1bfaafa4abe38ab83a2a06598406a4a870bc8c2f10861de361b9824e608c77d0ddf205bc403f2545abe3aab8aaae0e3c8d0b2340917c71170a42c14fd080bc79371e452aabc8b8c1ee14dd859760af681ada064ba72d60a9a818ca34328d00c971525c1d4503184683f1e42b9e1e39858e617642fd0002bd828f6341a9824a608a37d04df2c6bc402325478be3a4b8a92e0e3f870be1c0c67c71a70a14c2ec8728d8c03f267bc3d3b0512c6829304c4c11eaf9f2be54d78806a4a8c17c75671f19c1c530e18c3814aa86b620a7f8409e340877c9c9b054340df50336c209b081546800bc8195a101a8f24a3c8158c2c630ba89d2360f37c7537072ec204d1a1d4683d254e4951acf8b0fa1c138ca108f2ee5511580837c9dab055940d45033b420cd0812df111033470270802f4207b0e12c38211e4dfb51f161043bb2c03a420c9081a438490e0c46503224321e30038a80e14bb87c01080791cf513280a955093d464a054c14aa568c601f46837254295e4657881661069840724a850bc5017077e40c6f0e1bc385539564f502e19d924ff2643ee12312058ae06e05fc59583f9f20e0636d31560644be9ce0a6d89a649f102b44d3c8f8c24606848480541e53dc28bb0b4ec15ed039c430acb78b3ea06ba819361075840ca34007140ca308084953f1e408e616d98299a10118f23c9f208616274326bc0cd5087a97e3e93a83b26c8827bb9a07785bc676728904e32acd10241eee6f0be28d9818a13f3edf0883f3ef027a062d8d05260846bc3c2b0b72c1431254aebcfc7e773ead4f808cc11a6f9f9be3aeb850d60a45840245f200bcac2f1819c7da70a24c140fcaf5430c11b07abe8eaf8e8ae14e582986100a27c998f2e23c61871ff5107af3830b560a5984082340e27c9c23054840d41033f42cf7185bc8268606940cad080bc6505ea40c2df7143bcfe501990cd0c0748407232823bc9a789190867541790822501a9092a179203d7d14ab05491561698238df4137c74d70a2ac14b308050be54179739e30338ab4e1449c172bd50c3046d8d322cafe28aba80d60c79842c6d20ba8705d9323c7623cb78d0158fc417cb08fc467d051eee6ec791e0f7736a3c9a8cae61c1c8cabaf89081942110c3046c10afa10be3a8b852160a6e840309f2a63c8c8f1461c57d481ebce0c64baa82e16c59db26063b8713e103d8713610188f29e1c0523f111f2c43ee11f4707bb9a3194703ddcd28ca5232a88704232a087016706142c14dd081dc38144f93b860ae081b02065e85aee30b7904d0c817db781993272c1529326cc14f9087c40c2d195a438291958438610e204205f485dcae7aa78d95a763794c11560733c5067076c40c39194403e8f280ec84ad0532c08ac1e8f2fe1c1c8f2d61c0947bb9bb1941a0e94078c3dddcd7909ba7677964f1571b56d6e788a822c0550e0503e4edb8a0de853a0ae60550ef605232b08701678ab8d91a76d7a3ce8b505922c06f1b0f4844b1b32c00c2bbe84a00b4c56c6c95352bca6fe0052c2bbea5add7d2a588116daa55)).1
private def s103 : State := .search 85 108 23 4
private def z103 : Certificate := (decode 4096 (inflate 706 0x441990820cc08487c5a7f85a34df670a1fe56e03fc51ea7fa1b162401220fe203a57c2813174905e0abbb49522426d10eadcecc2982240ac82fe120400c1816f7852fa0d592ec0c61533fc4516f78393e228a80adfbc40aeafe121bedbbe13575796e0a0440c1815903007e5601830fef44f88a097b0333c4515375bdb41f90785a1203f9fe40600f85003aafb8289dbf2c3dc2cbd0619de8b7114143585622c07e5a81b18060c60b93fa0c2fd31f7e6ef8c0f606cf84847b6356fc72bc328308aa63407c548112018022420a9bfe121777c3c7d06053de149e8311e228fd8849df0fa89eb1e2089015036700c18a15d3fc453eef87afa0c276fc717b0308bbe30dd81ade121aed8a5bf20a895d8b0306bea032f55ba60abf0404e065777aec3c8b830d49f15704481aa7853c20c1298205ab055540d95f32abf206368d09a340315c7c570a0ac2dcb05fd8660ada8189a343a8d008571515c29cb0b32c1648ae53c3deb056d40c751a052be82af8b2ca06b2819a611fc27c9ceb054d5b2340c57d0d5f166940da50324c2268b881886340b57c70d70a2ac148b080f4952d2540b1616c585cd0d57c0fc952f25409561695829e6101692a245f1d45c1d8503417ce70708700cd71535c1c651a11468162f8e12e14c582986101f8f27e3c859c160551a0132e2acb83a4a06288d0624a8773c3d730b5cc2e6858068be7c2f8ea2e0ec28190610178f219cf2b73c8e68806140c7f0e05b3e4ce787b660bb407b3e3a73850e60a568455d601d8f2299f1d19c56fe0319c1d54c132c0a185f5f3b178278903da7033117e2812890f85f070e85e0a110bc2c23174782e063417c1dc0bf9482e06077cc185f964fe20bd667745d065c890093912020e7133886160c7033b5f5db6756c18b4df88189bf2b16f506f0554afe3ac68901c1b06181be2a068907daf05063ae061a6bc152cbf938362e8b55c0c4caf83878af0b32e543e97829b8bf103317e1ee9eb2960c4a2fc3c936638f898b890bc2ca3e222e4c2f05682fe920b818100b737cc18de9f8c2f2240a79c0c46cf8fb7224011745d1c73818c72c7de71379cabb45125f2f724459ed52b9bd760775b9d9f22)).1
private def s104 : State := .search 53465 69996 83 3
private def z104 : Certificate := (decode 4096 (inflate 467 0x398f0a4c70b1c28831cb1af0831f2268d43c54c3030210e0a0d03c284106386b3c08084883012486adf76370fd277ccccf91e1428f1e39e1062e634a1062a44d10878a886060441c141007853f6167d82b7a06278d0ee341581430e90e00b120c204fc74e30376551a3036a5e796848485f34d0f403e5643828681f2b41c15c10914600bf0801aee145d85a760a8e81ce218dd8383d8f0a5c7a11f2b31c14388f91fbcf98c61c15d19eba2c2122cc028212300fca8070b7ec1412ef8b11e103d8d0f6341698256690c2b2de2c2f0fcb0c7052344d3c8f8814a2698c71c20c1d07c5143031e71c8303485c00303404243f304bcc100ae8181d6f146dc7cb70a9c430e71b0913e201d47c5063031a87e93cb1f07e8f74746790f0a707633440831431a7d859f60a9e81a7a06065bc40553786b6a0a71b899a268fe5a521239c02e21236d2a86063c0fc81070538630070b405cdef2b7bc5177151dc1c3130414de1ab001b46064ac608e1608b390e1650e6e6941061c71c03031fc685f1a0196e2a5b85236160d8282a490d56001319e43c5443030701e2a81818ae340e37cb1af0f2ac14b30834c20062aa22c0781fa3f806f1a15c681c6f8e9ae1455829a6101892a424a829caac0a038287260989821caf0f32c15c5031fc381ccf934d0ac030dc55d7074540c491a0c4950ce78796617344024a063f870399f2a33c3f300d67c74670a74c17561a8f21ac164)).1
private def s105 : State := .search 59245 77364 67 3
private def z105 : Certificate := (decode 4096 (inflate 492 0x284e0a7ec638e1638bf18e16e8830d43f3ee58411f101307e5843859420c32d288606f0aa10606380fca6035e24c14789fa389e0ea2c331e14b8830771c18831eb1ac88314a268c23c5423030230e0a0843c29c1062c44d1be0484247180406ea050c2b08e1454bf24e16c4830437ab8830ef8e31818b43f3ee58c43f4323c29e1062e5c55109009820c340fcf80f0a60418280f9680e0a1f98256690c2cfe8749f9314e0a6989a489f102f44d378e2c7091f1828c0c73a508c0df15430c0dd1090c83e5a4382837c01807c5003037f40cdfc09826660959c430bd280619e0e0f13c2849e327cac27d747cb4c7052d733dea4c35d1b1091360111091607e580385a020c021dc1c3130454de1aafa620d330321c4d2e4f8c2a6ac09819fb986385962e6a3858a3c78e1841859c77dc1d9d037b798df4757ca9af2e2bc42095e25c406c9fa4a9e1414831e6268913c1c1cc785063b08f91fbc200f96bde1ead829f610268d03c5f1d45c551707d79608b134689e3e8981986e27a89a3b96b0848a3009681b1a063a8d02c5f2c0bc3df3052742064aaaf0384f1544c0cfd713544d1d747f40d3d0307abe92af8eb2e0ea2819fa10138f216a28771c153958784242f30422de4637881661049840424a8733c60670786b0d635600c0ccf08084c1372540b161685829ba10198f22c9f20a31800eb78a06e0e8a81aca060d67cfd9f1d69c1d29039c158004e8407a3c9a8f204e30b58c1648b01cc38530e0118e2b0160ac60a2a580a98b51)).1
private def s106 : State := .search 62135 81048 61 3
private def z106 : Certificate := (decode 4096 (inflate 492 0x7640c83134fa3e207689a551f1818c0d1909008a20c0208c0cb9134b83e2861818e83f29ba0f34ac181d4abce9828085303596c84f07414242f8e1c7a11f2b31c14248f977bd490918e00d97164424220f9720e0ab0d081e2a41818300f0a9c431a10310a7e40d382956269927c40e3134a6f5f1f747c5163031ef1ca3034a55023037c4242e0f96b0e0a0cba0681f1420c0dc1090a6690106206368d0c37c6c16a785353844f91a4e0a1827cb9c7052760cc7054666f96a4848a700b8848d83f2a61c2da1e560c0c080382afa06de8195e100c9cd79b7105b4244a9f930ce0a0749c15a59e13c5413ad63c7c630316e94a3032960c87053844d31f123c20b7081cc68531a00b561734862560ef6848d53f2019c2c19061b61c709f9304e0a6e89a4d1f103d44d398e4878c1f143dc1d6d0318c687d1a010ae3ecb85296162585c0a18718d8116705634247c9f9534e1654830f30e2f0fcb0c7052e44d2bf12bc20f708084c10e578c32e0ee2818fe1c2f8702a490d7641418a78a8a6064989a709f1404d5803032bc2021304bc9502c585a160a6e840663c8f27c8218560913e300981a0a121e47c40353047abe3acb8f92e0e27870ae1c0b27c752715a22b0409fa3b1e14f0a28360aaa818e234308d00c671f69c1dc96c9cab06c1f9000e0a074bc5117074e40dd9030713e524f8eb8e2b39611ee0e0917cb1cf0f4cc2c33050c479211e42cd0b0013cc15590312c38730e0198e2a638ac1158004c40c450e1e5efbe58841550b51)).1
private def s107 : State := .search 1445 1842 59 4
private def z107 : Certificate := (decode 4096 (inflate 527 0x14222825cc0cb7134933e301981bea121c27c403b30449be386b8aaae0e208d0be1c0a67c71a70a14c2ec8728d8137e81cf650e3134411e2a218193e107b840ba34007640cf5080a479311e40b4617513246c798f7cc0cafcc49c14401f952de5cd78a32e3e8b852e60a0763c50c7074440de10386ab026cf8a0e606250fc9c5b055540d65033f4209d081edf15103d38321ac074678df273cc15e9034a40cf90836420657c4040e72c04940c251e47a3e928f9511e46878c20e0e15fe0148f1461c57d48185bee30778e49160179093a0aad8a8de416033415eb15560b636ac9c20525e317c60f30316a7e4e508309e342d8d06e4a9992a285f1614c383f194391e464787c30ae878ea1606274fcb167053644d041b8539616c582a7206cc8192a9c1182ac2d9445819e268c13c1dfd030f4951ecfa4b3e40a79709e30e383827780791d19021d829a6100d27cb18f2d63c60471f61c284305054dd80ac8186e328847d1c1f2c03cb40f187bc9ff80443c60071f7bcaa7a9d908ce37246015a161b8a35e52ab05ce82a8c9bac02acf878c20c3d8d0245f2714c15f1034c40fd9a71c43803382c0be341b92a19cf107c40ca908f60d21c388704232829bab018cf8e38e0e48840821c3f8d93a16db87a57680743c41fb0a1dc8e7888940f63724580325016909aa0b0160167680215c2873052142017bc03cac0f183bd26501590cd0c06c8406a32833bc827899908b637245603e50069e22e74358dc0558022bc80aa8280f1523053042015280f484b505922c04f1b0b4844b1bd582a742a58405580135c418b15d7014c56a058a98b22)).1
private def s108 : State := .search 1445 1842 47 4
private def z108 : Certificate := (decode 4096 (inflate 817 0x1192a148f2b43c3e006132c2cf1061b87e93be0f23e20390fc80470b4441843a570c0d717050c0c65a510db21aaf73c3c23050e93e465382967981382b0b0dbe4e42477807a4245a1f9328e16288300823030230e0aa8848a83f2621c14f1134b7c4918301c2e710c2e83e7e0f9f99e0efa848bb0e8a848f3a649818c13f2c71c149d8c31c2c317e51c2c51061487e83cb0dfc4641f9510e1610830b38e4181a42e00181d1a1858fd23ab0ba848777ae4831671a04831fbb4e38299a268fe5b533e878a986060c03c7df70a1ec2cbb05051be2d3786ab6988679c2db90611a7e8e67853328a94830b3a68981b0ae0b181bd34374704242f30421de1ecd85a37af254cc951e2fa38be4102861c6365f89a39cf1f1cc0cd7134933e2819a5b260649ed04e16f8b190e16e0ff4c10eb78c26e0eba818ca34228d009171f05c56495e79c41fd0903ace0ae6848a53f2069c2d69061561c421f9020e0a778411e10046bcb4af0f12c1483081bc3818cf90590bd40012e6061c67c61d3036d6e89f2b29c1585585740ce7080ec95332540be616b98299a10168f21ac856008d20c324fcfc4f0a24418e91347bbe2c2c8d0624a8733cb4cf1029420c5c0a3158044181b7a067384176103c8d0016903294202f194dc65053755828df262bcb52f1879c1c104f9331e1e91858460b376192e3e0b850e704c78c28e0ef081ac20704560ee1c168f200c908f582a48c349c1c108f9321e1f223001394838ac0581512b009af3f9d0a960d58abe6069e84867e81727c50d3031127e8427838c13f4313c1db99f23c29e1c2cd0020c5ff72de56b78c06e2a1b838326f0d65415030917a7e587385a720c2dc38e93f2629c14d3134913e207a89a731c90830401f143dc1d6d0310c687d1a010ae3ecb85296162585c0a18718d83aea7789a3ccf156cc0ca7134833e3069ab2860650e62de5ab7881961079840524a8673c6167077a40e035e29c3c45fefa2da121467cac6705454247e1f957bc08378c2ae0ee281b0a060c67d0d9f1c29c1d555e09c618b0328670e7051ca7e543385b920c350fd1d0f0a20515cb057140c4f0e1dc3806938aa4e0ef881aaabc638815fb4b3828a43f2001c2c7b055340db5032cd3953055240c6d0e134380b0c40a120c0977ca86f2b6bc50971f05c29b3050331e28a383bc206b081d11803c8d07e3c938f22c9f3f27cb3ea12f683e5304e2a26167182aa2068881fe405246128e1461858860ac0d6c0584438aa0e140182d4960fd852ee1e5530b6e28aca3161ea55)).1
private def s109 : State := .search 1445 1842 29 4
private def z109 : Certificate := (decode 4096 (inflate 626 0x153a314147ec781924bf232cc187e0f8f902241fb68751f1408c0c481fa1f80531a1f46800ae2bc4016af8e2a96525420de5637880da34152a9705f2706c2c1b055d40d75030395e470037df0bb082ec206d1a1346805fb2cc1416af9f2be54d79715e21aa052be4c579695e1f6032c208bc02b07a4a8a6132a6f0d6642c27a8a00419706158be0ef784818a7056a4244c1f963de467787b760aaeb62e2608007bbe8eef933de56f78808e340156c152d034b40e6eb38f218070b005cdef2b7bc6177155dc1c3d304039a07384640c08038297e106ff71de5a778a0ee3edb8384a60806340e72ab64c15818677c74f7153dc1c671a11c683d304f4c100e6e8ce0b44f8b0c38efb852f60a77840666091982055b0b16c15cd037340c0ed7885115631828834afb850f60a5784046609e982045b0b16c154d0353745af0f86201dd032bc20233042ade5ab78814e10638408634218d0046b05a23011d031ac681c6f9f9be2c8681bea065d8417610029bab0126f8e26e3e1b838ba342e8d06e4a9392a026eb0084c13f25408d6163582baa06aaf9ea85d1a01aae2aab85256161582c88c02a8d0aa341192a464a85c903c5f204bcb52f232b06a4a9a92a54c53986abaec8120c5d26e7829ae268e43c7cf715bfb5dba8518c192a3f9f30e64eee466861060e83e46438287b3460c4c89cd030330e0a98848983f2021c14c91348fc4d1da41c166ead2bc408d134f23e207289a511f1808c0d0909008c20c0210c0cf1134b03e3041818e03f3ff00803f20a89f61c0f6ae615ebb019e2240f43c54f7077640e005767aec12439939a0c1207c60c3031d69543031107e53017bc20e7080e23e289181b121210c71c20c6cc6b43d19a70418553766c20bf003e4285dd559c14eb0820f023295802ce9233990d07f0f6a419199f17cb0c70b6c41804d1e8fbd89091087e58c3829b22693f8953b44382963590d584953f5967aec7b00)).1
private def s110 : State := .search 2185 2880 179 3
private def z110 : Certificate := (decode 4096 (inflate 462 0x42ef838e1df150744826b785a6f2adc5fc58d49f8a112242747c28e9e730c18b55d2fe70770532ecc370b5d64d5f180ac0df37022c0c00ce39c15ed091aa7e5833c114e0b2299958040e890bcdf0a4dc5d3cb782831170303a260c3d47c5431120e770a41f95b06cebb829372fd22b4453d5c054184c5f94d94414f1aa7e583385a320c3ec38f13f2980cbd601f6bc1518bfa1a2e060404f9521120881e16c08ba31ef074dc24457a46e1aca89cf05e3ef9818ad3f2059c2d597369c14089382a8a12304fcb1c70ba3430ac1e0bc2c3d955b5a0e9e90044876df900ee0a5988a73bc72ce680917d79c2db99367c61330363551535604c0cfd134ba3e47388615826a7828384703033ee0ae7848f9bf2ce793a2291b69532fc127e0d670b167209f1434c0dd55424d2ce3039c430c015c583cef0a5b418cb1146605eb0912d3d6386ca23b64678f86606264fc98a70b0a5cc270501f66bc00027258b091717e4e9fbabfa1237c3a9b42a783bcaf2278f82606370fc80c70b4c5f9470bb21801ae78aae6066bc1b4e1634b384e0a5ec198e0a5a89a4b1c88830f83f4743c5688b06b42420cf879520c45c6be3138e34418288f96fbcb9ac9cb09d3031e27e7c27838df4a31818978e1181be34287854e0c07189a609f103363147053160d870b18626045604ef84ba508c0c6dc710c0d1109d22c0398e784183b9a0841b68004466c0f0aac8096364)).1
private def s111 : State := .search 2185 2880 139 3
private def z111 : Certificate := (decode 4096 (inflate 566 0x42ef83aad7f435dc0c16db8188cdf0772afe38e689098df0778afe548d83141bf102b97e20106bc15b4bfa4aae06492fc4032e7829d79c6a4fc8c530615689038816789a3d8ee20b0a308901843061754cf15d3fc4537db3dc4534ef8793a0c3e6fc70db030f1be290486cbd69304011dbf10153be14678ba70ef057eafe3a36890f4df07171be0e895fc750d1205bae068e5fc7565120a85e1641b321b2a5ff4b62242947c29a995355c961664045d3eef8c2f606356fc9cede8dc89a0c30d31d6061157c51ab030a572a3332f8be2c975fc58f2df8a23a242077c2877d556c1894df881d1bf0f51f881be32bc2c33e77cc1842cf8aab224033244800da1fc81230628fa4e11200222d20089009bb034bc2420ef87b5a0c09c0a0f64d78526bb16d42c242f91554365eba92a047f174cbde0a0e5dc0c0ced830ccdf1f6b44838b7829b1bf2e26d8d2bc20bc14bbc34d45d28a7829813f186c448536e1bd4c17902007e5afb82a3eb0cbd9604565fa0b5e146a83052da99cf595a3090e5be19334152d7d121ebbe144f8ba41ef05050ee060456c18426f8ab9a24141bc14ac5f97316e61983077ec47b92522e92ee1e83f187044875531dde864df9526e1646830be9e29c7996060b0bc7c8b0328673fe2b4fc8271332bace0ea0d1895df1f0f44826778595f2a9d5fc58f8df8c16a243c57c28e3d56cc18d3ce3fdc8e9d570f8d0f0b5875403061db7e86f7838aaf42b2fc81570b15418634f1663c0b030739e2ab98191f18b385ce2667387005bf174cbde0a1d3bc2d2f17448ee06c35fc58e4df880c85f0a2745d23e46ada5f1121edb857534c5a40112069de2a9d818c9bf2c0dc2d0d73ce81340d1848e0bf2ae081d670539e34e9069c4cd1f34)).1
private def s112 : State := .search 2185 2880 109 3
private def z112 : Certificate := (decode 4096 (inflate 550 0xc6b85a16cc398ba752f052317e28d28902497030825e0ab85fcf917032617e203c17c1c905f8a20a24077cc186f9677da0f69f91ae60c0021f0ced662b788b3c233c2ccde24cdcc33c853c14dc9f96ba60c1d53c14cc9f8a0d22423d10494f050a29e168a8ba20a7031f689b23f9f24e073986cbdc51145b9e14cdf3b560c3657c1d54bf939962e8e15c0c3e97eba5e1699b32a62e924bc14c45f8c38a240945c0c321782bc17f4705c0cd05f880805f0737a7e30bc89010f3061ee592f6821a7e5cd983000cbc3735984dd50cc1820678581baae9b39a7d0a7829e93f2e54f614f053927e2894890a74417fb04c4f0b6945d1493818c89f15924be5ec7b8825b7033337e5cadb3b368a238ba30370340afe4cf5a28b7c435b99560c452fc519512050ae06174bc14ac5f87ba62e8d25c0c522f83970bf14314480845b38160c502fc40a69f958e785e451e156912030a60c3627c7d49120f7d812e38186b52a6c40d22e8c51c0c696e0da1e1638ca853170099cccf9c767448183b8189cdf155b4481a5b81989bf2b16df89b455ec5d14eb81b397f205ad156bd62ad9c2b062897e30f28902597030f25e0a4a2fc3ca3174602e062dcb1153f18064480ca9bf1260c58e71dc3f2b38c1829a97d6145112028460c3f07c55e1120ee2c14438186ed6e8c41822e89c80c01f0aa343266577dc1c6cef8faba24024744812db818b4df0762afe849bb61be14e38ba586f050bb5e0a071ac1862af8fbaa24132be08cbcd0bc1420e785b5a2e8e19c0c7ba22a70c05e238c181a3183077b82847c28f117413422403304484d531203e3e808902def0a1f737b6e784861df2b1dc157779824365eab56cedab22)).1
private def s113 : State := .search 2755 3600 79 3
private def z113 : Certificate := (decode 4096 (inflate 547 0x16a106af709e462787826179841c1d3e9f8fb78ff164d07e2abe8903897031c93e14aceb08784ef958ee0a1c57c8f6ed1848c29e5db8a0a121347c8cc7057a5e48f1508eb6e8b08481a665c07c9d53054a40c530e18c3804e38ab8e2b2477417f2f02fc29833b5f1fe3a083fd0577fd49c0d5d857044810778521ba96f3e418af8d0a418d31347b1e3e7181813de0b03c2981062844d1eef8e1ee3ebb8551a189d8392a9cf182ae206268709a1c059115daf2c23f858b1200282644d8ba2167031423e3e10890086b0342e8728da8486b7a58f1a3e5cc3828481f2301c15fd036f40c0cb7880aa6f0d6d414311e47a3e848f937d433194423e38c38ac11a50b622fe46c7e8316241d8cad82f03544c9823f8c30e948da2a3a0c23c79e606b6b82c606b4d0dd1c1090bcc1087787b36168debc953325458be7c2f9040a18718d8ba1c138ca77da8f8b0b21c1af6c9158d8993fc7f1451d29bb0632421e4bf9021fa093a5a960647ed24e1678b990e1660ea4c10ab78a26e0eda818ca343c8d00c170a4aebd0e479191e3023838341f2c03c8e446311d41cb06f626c7f2643ed447565cc0c9b8331c2d516301c2dfb0523c20313045abe3a2b83b4a06e2d6c061ab07840cb14e20c2e005970cd4111209465737a1a27e4c63829d2269ef89ee106b8405e4a862bc6097076140c5f0e1bdeea28643c4031194ad64710e20d889d134672d2109186014d03435b2340d17c802f0f3cc14ed08a8a0054ac013860668c19de5cb7881561045840724a8773c50e7076640e18800cc950a179585e2046841ea101c8f21604813cc2c730509479391e4209e472241b4e0e21870faf76007a3e7c8f905802b0c)).1
private def s114 : State := .search 2755 3600 53 3
private def z114 : Certificate := (decode 4096 (inflate 521 0x772fc3c8b174102a2403394480a65b3a960c0d25c0c722f83a917f2612c181e8b818d85f0a18c5d04a2890642f05d257895d609c143e23830e88f036487e14a21fc4032c383049877e684d92a43830f10f031421e061341f3507060920e0c3103c0c6c078184407061a01e061001d8cfb0633b7e20416fcb8dbd41bc1522bf8e0ea24052ac1870af8a82a24194bc14108b8185dcf0567e201d1744ace0634cb0554f0b0d6542bf62c738ff726e79d63062ddc999665a754a3069a4ce6694848883f3f78c4812718903563121d31e062463c0cfc8f85ae87f103923e0a06444d91811890808f0327fc808309b21441364099e2e975bc150abf8e1ea24054ae4d2f053217e300289034e7030f79187885559825174d09faec785873aa31830badccac41122e8f61c0db83f901860c02484480cc1830eaa658f4902240cc84ce66fe81882340f74c4876a78192c9f0b468fe203713f44e13647206243d77c2997d62ac18dc5f881d7862aeb0260c1063c2da9d670c186a0f8f84224030044800bb84864df2ee7a8eb0d5cf628645fa1a5e14628305322de8481a8d332cb3e3ad3851a61c3873c0caccf829719f053033e167d1fc40c80f859de2e8f75c0d34bf8b11b9c2447c2831174a62de1851ec0daf5446c0c678f0adb0bf43b2b06121767caffe12fa0549f1414c0d65090913e210497b0a103d870349f202b98e0ef34fc1d9a9f8502c7f0f670fe1e9f8ba756f050d39e16668ba35270350da0855d1f37e409b8591a0c3bc785606b9b8016062be9966063e4fcf94f0745424344f95a4e0a1747c42af2f7a4207b22)).1
private def s115 : State := .search 2945 3840 73 3
private def z115 : Certificate := (decode 4096 (inflate 524 0x19ce14398295a1066f729e46a7878a60a72844e19b070783ddcd761c18690e2837e1e5a8ba73ec1677cadb705396cf82b6cf29e0ebc848ef00b8848983f2a21c2cc1e53dc1c3530471be4d3886162500279c7ce70a1ce094f1829c1dc903727989f4247c8268574bcf8ab120c479685781be264ec5fc60c75b304d90048843c07f262dc14a9114a644e3134fe3991e807c5083031bc681e6f9f1be2cba81b6a0655841978102862960e4e841da102b870ce1c1e8f200a50818c381e8fa123e2c9881ce56121332be0a94990497f2313f11b3120fc6540ef8f98eb6e5830ea1c58e705232bc2fc81670528c4d368f88112269acd0f60a5b840a6340957c70571f65c1c611ad2435f9050219e28d38f94e142985b260ac4ab18e1431829521064840aa6eab0229f7061890623ca817c7dc75514c184d0e3e07e5c47d43de14119d956acd181933b40385af60a1f92a6e4a817940c711a0849508e787ebd00f881ae2066c847e0757c5840ff3a45586e32a86fd251eee682be3023aaace16119aaa607f9665616d033ec2023254d495023985b660a7a840723c8a86b0d470a28c2d23054452fd4c185ed0a9085342423195b87e8e0f773691f1421d5487050395e28cb83a0a06bc8182c9f4927c74270aa3184230b08c15614b41c2a446361d55470b30cecc3033842181587940ca30809c792b1e40b261649829f21146437288707055fc490e206b01eee6b4c100418409e1c0b27cf89f165c40db1039c2140f10a93180fb837c586f0e0cc7908a79189e21f8194dd802a580219f2a53c3de30b38f5f6800f606a32952b014cb46)).1
private def s116 : State := .power 95 120 31 1 3
private def z116 : Certificate := (decode 4096 (inflate 926 0xabc3017224a9492a118f23801b22a535fc1ddb092fc4d043b853b616ed82ada06aa5bc951aef8b15e10026dc295b0b56c2f688b838f34a41819c3b4038297e106ff71de5a778a0ee2a3b8384a60806340e1aac63c3c61063a634c1063473007052044d1eef8e9ee0eee81aba060f37d1cdf265bcad6f1018c68050186bc21036d2a8606c8aa1060690cf781fd0337c203b30431de5677881ae104b840e634398d005eb05abc358108000a83f2a21c14d113497c4ff082fc202730429de283b83ada06258d09634020dc54370a7ac2ceb05072be532486ab2788711c2d11061f600781f9520e0a5089a63e24f841de10199821d6f182dc1dcd0318c68631a013ae3e6b850d616d5ebc0a1895838a43f4323c28e106266b2e80a03c2801d49824e60810ec2ddb0535c203930461be3aeb83b6a06ea818345f4917c835e560bc5899134a83e282181ac21212f884e608e77c70771f6dc1c531a10c6814af8b32610288d02d9f1c59c56030d61b06066889a481f1800d2d770a0ec14d70825c20085791a5e1e85829ba102b8703c9f2986ab0481f9481e1400a2a760af681831c7083ec2008979185e1e798295a103d8702a1ac200c0cbf4e76c158d0319468791a019ce2a7383a320625bdce0ac1398200e7081b4681a2f9f8be2cac81b320635870289f299cac006ab852960a7e841ba100653cad4f0f44c166eab000d61c0827d091f1680ab01a8fa4a3e4f590423e4063abd78cedd47adea0e89b21550bf8eb4606ef0fc28dc3f95ae26c814b0fe201d51c187a4781b543f0a450fe201a11c182023b3ac26c9661c185287818b90f030890ffc03e6bde0aab5fc75ad12030360c3d57c1cd25f88148bf2362dcdf3062bf0d1d1744ace0624cb1593f146a4484a4f853cb2a91c42f22e8c71c0c39a9435a4d112008922e9cee00431d650e24ab339995c430317c3844e781834b3121899e066467c2cc63f880bd8f03030760c3f57c5435120b25e0a6b4fcadb37344c1829a938dc951174c62cd1e97ec0ddf7036d58eb03334453caf8c2569625818e29ede8489d3f2039c14b7ac9ccbdcd081046816cfa3b3e40556a40caecf829b59f0520b3e163b1fc40d48f85a307f146f4486e6f83879cf050738e064d0fcb5230619d4d903fa4e401ff069e86f095848a71ea5819e2229ac893ee26389a3d4f1574c0ceb71814ccae13839461061f739e5ae7878e60a56840ce1c0a922ad8305388be16b85fc40d28f85a507f0f06f88b3061a689f96940448577a56c246a5f9532e1612f2a66060449c1505091787e4063829aa269247c40d98c21c14b1ac97b8210040bc61e7076e40d39030633e86cf8e34e0ed481cd0b3280211f70a58905a32ae53c0c7a6f8f9aa24020c448416e77e786f0a65418296f16418878d02418dd134431e2ad1e890e0a0c03c28fb0b5ec15dd0311c68553986bda76d58015c9ebb)).1
private def s117 : State := .search 3515 4560 61 3
private def z117 : Certificate := (decode 4096 (inflate 591 0x6a608e37ca4df2a1bcb9af1835c1c162f9325e1ec5859160a1f8f25e3c8473c3cb3056640c470ea9435773106b3ddcd661c18670e2417e5667dc14e064a842107f3f27c98c6df9509f898a0783ddcde47c60875b61c14c1134dcc1020d85ad60a45840724a8817c70e70732d90ac678b39a063e8d01caf1815c54570a32c2d4b0571558e70a1cc14ad08337b94f2353c3c9305b21f236896fc282b356c9fe3a0ba50660c0c67bb9acaf8c14e94b3858a66aa98190a108c848fa1c4289a251eee697c425195946825254339e56e78812a10728407e3295a89b23610982355f1d15c1cd3081c468511a084953f1e46b3e2c238707a3c8713c8c4f10fc544e91b15468f48f82b4a64daeab9f6b782d42179090e4794c1fa093ddcda07c51c75b3bcb58fd037c808fd057c58510e334206b0e0613e848f8b2aa1ac8828da341592a152f105140c83083f4206f0e13c383b1e4016a10398702d1f3e47c9ea2842bed9970338c21498539d2bfe35871b3584f7735e60908f28e341b8cafa3426871d61032871269c819da4e140982fe0e9c086180a3080bc7904b385266161982ad206d48192a9c9182ac2d93958be676e9818ce1c4489a09275b6bc51c7554bcb58fa817c808fb867d051eee6f479160f773523c80d38d2f7383015a100b27ca94f2b53c51271f09c29638203c526eac1ec38d7080413ddcd092a351eee6cc793b1956c38231958c3bd67c840921c74a72060b375580109033e420d9081943bd612ddc11606c843920654842e20688993460ab09938616219ab0e14419da0e0fa45806a329c8ca201f1d1bc844f1bc9342642185b066a838500676f7a3ca0bd054ed42788abf83e501b909da0acd8aaa966f77737e4237a40ee5d3c5dc6ccd0b4a9550f3c4ac8454b16deda502ba426e28ab044a0588da85312d38)).1
private def s118 : State := .power 95 120 37 1 3
private def z118 : Certificate := (decode 4096 (inflate 902 0xc0b85b820c2387036500c9d55d887b9a816069c84962268f67c81ef2d7bc40af082bc20471a11c68022d82830df299bafa3c8403c60c3033a768870b7058c070b4072260867bc6177076740c7b1a16c68069b8aa6e148d85a360a0d57c82c8573bc9cd106256b08f1508c0cb9712c44d13e06042441807740ddd0311c68166f932de1ecd8298e10438401caf2d2bc61971565c2a050c2e4e82c8f8c24606a48487c1f2361c15d15848424319a7ec2cfb050ccc1333042ade1ecd82bead91a058be7c2f8b1975e5fa0004d1060411e14b0831d2268c43c7d8303345c4ef0812c6812af94abe2c8281af2062b8702c9f2a53c8ec8c983bb2121ec71220c0e43c2921063c44d1a078a9060640b896610308d0399f2967c594903625b2bc63878620c35d2847e60f8c30606d0848701f237bc50b70707b3e586787aa616298286e32938ca56185723c59f179ba182268d37d0cdf2c4bcad2f1479c1c1e8f9531e1e1185b860b445580d83030fc95162f948be54e79699e2853838211f2043c3e705802b9e28338f94e1409859c60aa8a580e2b045601c8f2d23c608715f5207af92fc8a21c208705e4215b0102107e82a761560274155b1556064b3514799ea0b38292d1f057d87e3e6c3fc80b136401391f053d23e0a1711c18d88f82b274691d197fe467f91afe4a6d1b6b4645f934b4641f90650706237c83af7859beccb35fc99db06082de0a3f57c283b174935e0ada5fc58ac5f883e17f2022c18100b819df86aecab2c7f4219c0c00f5b4a522403524481e13818e09f1f0244816e3f338e0635b73187f4331db26f2f97b6a269007ea00f1f131fe7c198907da79369c18964f82858a7fe49e4d27c809c18984f829351f057887e2ad83fc594ebf8b0f95f0a02c5d329782a617f16166599b68588fe52138193ee44c8ba0d91120408e063307c2951e760c181f9024575bf546ec0daf5476c0db7795bc29cd06096e6050c9998634128f2146f0f06c2deb0509c952725472be52af93c08bc4f8e124ff2c314d90cc29b21909364d28efcf583114bf18214485b96096a41483819003f2e3dc154f9f1bc551badc52a765756f42477d36cc0ca7134c7d0cb7130c4d1ec78abc6072497adf765b84096340c37d04df166d40d356c8d0215f2c4bc3d4b0538c20e3ee861ee360231d2811364523ddcda1bc174e9d1fd242703079de3e6d818e6b4058196f1853829fa269347c40f9134d83e282181bc212015ec141a6f960de302a9bc35593c418ee14ed859b60ae681a9a0643a71560a8a818b234348d009171f05c1df9031bc38271e4399e1f647cc28f33b459fe5867db0a624338719be4b4993062e928f2b49f0a44cd461120022264ac830b21c79c1a8e1688b3bde5af787ab60a7d840ea340f17c75171545c1f5e5673bb9bdfb)).1
private def s119 : State := .search 3895 5040 53 3
private def z119 : Certificate := (decode 4096 (inflate 599 0x803f207bcadef145dc7c770a76c1408378a3ae0e9a81baa060f17d085f1d25c1dc50328c2021254339e56e791d90ae67a3a76240773f8577033b4217a3fa0b3ddcdad4ad2643e8312a108b848623caaa788a1c6289a2c1eee6f6687b0b4ec1427254ac950c97878160adc818aef7643d46c200f8a1ee0e8e81872608c37d0cdf206bcb5af1855c1c1c2f9039e1e1985ba60a108f27fdb5e31c51d755354d918af77368af0528c21df090299f6ca7851a66ad181b526470830c61c6089a423cbb8d06e32a98d001a1325cc15990312c38730e0118e14958615c8f276ec151d0312c680ed78c1ae2a6b85156169582bcaac33852a60a42841f3dd0c2b11e52bd890255eee6ab5e0af299013c417e85d48d0842424351e5807e7e4f77376608827bb9b1304fc654d1a09c65691a00382642982b1206368709a1c058615d0f165b40dad0310c682f254295e20d281946105e8408e1c35870623c802c420717ba3158731a3a97e5637dc04e063c8d182228a17bb9b78e1ccecf70725421a5033142179037c4c8b3054c4c9530b68cd5270a08cd5c7070483e3a2aa22c1756c8d07a4a844bc41590339420c50813438550e0f6ee8c9b92aa6b44ba57bd05321ec14cd087940c291e5ec383f1958c386d0e2e420550e2a420c9084440cb1086874670607940cd3080c4950453851c6163182a2206b0819c210029cb0d175001c15793246c148d084140c311e58c38371953438750e2a423d658847e521032842181ad9bab01acf8e24e0fa71c438610e0bc84dd0576c2bf8ec990e60a628421206168cad21c148caa21c3087102102fa42ee573d53c6cad355bca648ab0128e0e60840be369d8516e5b3c4549184a3ad91e20c0990060addadcf5272176c2937e19408e901b91c89007682a363ed7905641d282b4151b50a627a42b5854010032653152b34)).1
private def s120 : State := .power 95 120 41 1 3
private def z120 : Certificate := (decode 4096 (inflate 512 0x1b4383b210bcc6b24a841fe101b98239df1d1dc1ded035b40c1c6f9f9be4c37968de202e8d02a72ab58c157b073c44d1be05042461806f40d3d0315c681e6f902de1e2d8294e1063f735e46d78c1ae2a6b83d5e1af6828288f0a78418d9134721e3e21819e2e27f840de340e77ca5df165b40dad0314c6812af9315e1ea5829861041e06bdb3073344d1bcb424240a4382bc2122c0fcb0070b2041841801946825254339e56e78812a10728407e3295a89b2362d0fcb3de5c89a0843033444d240f8c006069e819ce9c7982ab20635870e61c0331c54c71555435d1050f23e5aa38290a2689ba3c212071bc60571f25c28f30b6cc15694b51c29c30586158318e6841845c72dc1c830819c385b0e0c4793f194723e2c30bdce0ac0a43c2981f792a09670a14c2d13054c40d51033c53a70580f49508678826207a7fc8a21c208705e421581180f9080683e4c079581e3077a4ca0332181200bd0576c556f2ca623202ac0353125212aa2a72ab134382730429de283b83ada06258d09634030dc54370a7ac2ceb05072be5339567d5225f8abe4ff1c189fe38843fc81bb894bc14a29f970a6fce1831cbd240890def46eb13c6121817c8ffecebc99e3ee98182c4f07616877c8c848f78e918198a269047c51552f56f296f165f40c9fc098266608156c2c5b0529c203f2545abe386b83aaa06aa8183c5f4717c992f2d4bc8ea2565bd1c9eee6b26e8ab19d85a24158ca9f2cf0993d22e9bc5840df2ece9432e3382b2b3fbe6a424538078424681f9300e16fd8283cdf1621c22710c7ac29d4ab)).1
private def s121 : State := .search 4085 5280 47 3
private def z121 : Certificate := (decode 4096 (inflate 663 0x3a741607cb5070570561dd0333c203d304b4c1024d85a360a7d8406e4a8957c7157074540de503068be922f906bdcb1579d556d3649c7974b78199a10964fc7da755184d9124f773752f050391fa037852466ae5818b21c6b89a5c9f103544d318e70722608e77c74b7074340d7503078be8e2f9525e31a486ababe8360c0c701f93af60aee81b3a067b8416e10258d001b50326c2023254b49502b985b660a7a8404a3c8a55578271435d6cdd364325fa0cb8184e3caa6fc98cef73685e3ed3a82ce0a94992120c5284332121f8caeb01eb36c20490e22c2031254fc7902e9859a60a528454a1af8828e03f29f037a06678406a60820dc28eb0b5ac1555035940c834e44c15716c870caf70c3446d1d3247afe56b7daae6240957bb9bddc594c9350608495609f938666a7b850a66a1b8fa4eaad78c38eaa9791b1fc22f9611f6ccf8b0e21c6c840aa1c0f07d1c1f2986b420a7f841be10119822cdf1d0dc1cdb0815468691a0bc793b1e4593e2c2a8707a3285863062aff3fc816fe168c48731a2717e1e559dbd60669843eb3ecf77347e2b4992d60ae49909616899a82e14719aace3e63a829e28a3a509e20148caf21c1af6d1156038812e10538405e4a8e57c7197072d420430e17438331948c6513faa3188375035c2d6b3b5cc0c691a3c44d102f7734a608533f845f2724cd5270a38cecc71531d408f1411d410f2343bdcda0f9601f71fa9caac12af8eb2e14a5829ea100e47c810f2b43c60071501c29770f9a158ab087c5e45eee6bc951acf773624a8553f409f2728cd4470a50cd4871f41d400f1401d427a9f90af6143be84a02b344192e14b98298a100b07c9d41036040cbd0b5dc516f209a2182ef7368be54e7dc33e3813a87d5613250c15413240c2c033b7bc9a7aa78da76a13c464a0cd0b9a204e305fc83650159099a0af58ac9162719a98e0ed08199d0707374d4ef209e2ce368daacf1173a2d42f541f908325016909aa0bfb07ca0bd0511d2037146bbb9b521354d4af2980b004b1bb009690cb8a2a98338)).1
private def s122 : State := .power 95 120 47 1 3
private def z122 : Certificate := (decode 4096 (inflate 583 0x2c0bef3644d1974684240ef78c2ee2adb852d6169582a8a9693853c60a7484153810c3c46c0def6c42475c720c0ca1da6bc41590325420c5081b438750e0f6ee18bb93bc20c2a0fd06e8e08487260860bc41490336420a908f58d21c148ca068c580903e5677878160ab4818ea1c0503c61ef3e94056426682cdd58248d0389f2c23c3d83051dc6ccd0b75c3d2b024138e14e1829fa0a338d96a16ab91ea82f2108c841d3a0ac01022b886b817d95605734a0830c38e7b8391e10358d0e6341592a7a4a8817c58630e0bc650a479691e290d5e4c4cf0857b7e2adb853393f076d4c8f117478bddcd2ae0166af1818463cab8d06a3cbe8d0e61c75840861c71841f2108281fe1594b21d558f1451c1d610332c30d11b0300e0abe81a7a063d8d04a60842bc41e90329420f9081d438650e0b6ee18bb8e8eea099830e6344188a7e4abf4fc75975b21c15453256c14ed087140c251e5cc383f19574386d0efc0ca1decd3ac20648843835b39559ddba833dc28bb0b0ec14e708174681acf93bc60ae881a2207f938420410e02d190eb7f0e40c7084b4245d1a2f6312fb537ca82fa857c71675b33c41b13218c15913208c2dc33561c29833541c55075b03c61eeee6bc842b382c07e4a9b92a11cf1849c1d9103084651b281dc6ccd0b0dc8e688e57bb9ad304cc954d1a0733ddcd18f2309eee684790847e203e4efbe24a0272176c556eee6ac84474875cba98999a185f3053e420450e0603e4e5b8c35e8f3a0aed0fd087640c7d0e36420450e2c42021195fc6c332146c28d7c49d0d690ab91ed006358ca241f1d3bc9dd7182bd2675a46128eaa478a10ea00787aefa12803d315b1b254d4af2992301db075ac1cc50b8018d6eee6ac842d216ac1cc50b4ad640f5f415a9cb4aafa14aa813132a08ab)).1
private def s123 : State := .search 95 120 53 4
private def z123 : Certificate := (decode 4096 (inflate 563 0xd83031807e4cb795b5e1e1982be2062c870167a8e940ae367a82b2a6eab02bde282b8a82e0e848199210188ca096f2ca625a43d955808271f51c1d810327414f50518c6e48ab0703e38b7905310b5f42e48471b254148505d58fa362a581676808f02ba064b84156101e8f22d1f1c61c1cbd0576c7c6f2ca625668593ecd46b0314c68911344abddcd392a464aa48d0349eee6e4791a8f77376328443ed81f271deda501990b362a377737a422d8db2a6eac0b4c1162fa133e3ae3850460a4084032501e9096a0b3756086344b840d23461841ba10ac818ba1df8f5fe43f215ec1c8d351bc8298b58db56ab4c4ac08ac0563cb48f0f00c15db075ac1cc50bda0ba1c748419210f0818fe907b8a2dddcd99086a42d583ed03119434f11b3a064e815015980ea13d434f1471b354d4af1d0bbb9a1210ac00c0f58532e1ef38a40586d77735a4239a412e1ef3e25002b5902ddd0a5617521670f2aa0999245580129032a420b1080dc84471b12c6c2bb4024f52b210e484431b1b46ff60d9d03e801b98d4982738c29e41df2ce484b0e0cc653519434f5112804ce80b024389f504f9311f6a0f9f03ddcdc8ca127abb8d91a76d78ea5ddcd49085754139099a0a7282a160e65c9276953c4cc851b0772d2abe889d1f20b98094843f311346e009290b960ef9a55dd134026416fe06bba3a802a560da90338c29ddcd598d802c6580180471b5ac1d8b0a39c3f2462829b20aa98ada8e905329550b59024f12d21084845d1ba92ac23217ac55aeee6d48421217cc2966f736d002b590c48437311546f5cc5aad7d09775346ca90b4a95506a7901583b3154c28aa85ac80d4f274a96056152c1d20a32558ea90538795814c2592b0162c16164cb00)).1
private def s124 : State := .search 95 120 29 4
private def z124 : Certificate := (decode 4096 (inflate 759 0x18f3d837cb967053dc20711aa92b8be762805f12eff08de2a59818b6340977c58cf080196e142d858b617b445c1c6f1a13c683b304ecc100f6818116f184dc566ef68401907052844d19e05f40c4f1a1dc68043b8a8ee146d859b60a0a37c5a185947c58d1134966901c898235df1d5dc1d9d034740c1a6f9f1be5837970de20218d016a2b0818741f1810c0c581f9f780401fa13be3a7b83bba06678407a60865bcad6f1031c20c70810c687d1a008d617642dca0000d03c2981060803e5cf7881de10578404660865bc50b7075340c431a1f468046b8a9ae14d5859560b5786ab2788661c15515850424219a3ec2d7b0508cc12330432de1ecd82a9a06218d02d5f3e57c5955035540ccb0822f035e758d9b2269d07c60435600c0cff0809cc13b3040bb6166d8292e101498230df1d75c1db5034d40c18afa0abe54579725e292486ab2988621c1561587f40cdfc098266608156c2c5b0529c20213045abe3a6b83baa06aa8183c5f4217c812f2d4bc8f5e6150514fb054f40c671a11c68045b8fa6e0ec6818fa341b92a11af0f2ac2d2b050b4952d25468be530186ab000ee8199e101e9825a608126c2d1b053ec203725472be38ab83a2a06f2fe8be522f905910014982106f2e6bc40eb083ac203d254285e30f383a72d9375602d5f3e57c5995037940c511a05b3e5867878661734303ab5a2fa18be387383a32065a84691601092a7e3c8533c3cd3054a40e48ac03a9e1ec982d64144f901582b02861cab6fd45bb9aee47e0fc1d3a052b0b5054c424741f9310e0a0601c15fd0313c68771a01b6e2adb83a5a06298d04260856bc3d6b0b1ac1433254cc9510afa10be41af2ba5e2c6289a0d43032244d3c0f8a10606e084863e21998234df1c35c555707104685f0e0533e38d3850a617643946c238e244185dc710c0c240f8a00606ae8190e104d840d234004a40cc5080dc653b1941579871868c0da98643c2861c2f8bba0643841d610248d082341d8f200d908154381e0f93430ac878b212122ee38860648c635e20ec8192a1052840da1c3a8707b77462c15318f78a1ae0e9c8187fda8fa1a3e54879701e280383ce0c0a68192610168f209470a30c2c43056040dfb0a5dc3e68580e4790c4788202066e85b6e3037a1ca348c07040c3b2119c6deb076540558026bcaa98952aa0a72b57aa3d1f22)).1
private def s125 : State := .search 52345 68580 89 3
private def z125 : Certificate := (decode 4096 (inflate 476 0x56f9e9090b63991e347cafde1307cb88705544246580345c541090803e560382bfa06378d0de340a80c355df52f44d368f8811a269ec70a3c68f8c3860636d2a8606a8aa30606d0848481f2e01c1411e009cc11cef94bbe4c7787c0a185e07c75e3031d87e53be1a87e93cb6267d0f0a186273410831e31ac0831c2268c03c7c0303033de202b8d04660919823cdf298243561194409e14b8c4a3e5663828711f23f79f318c382ba33d7458424598050424601f9500e16fd82825df1623c207b1a1ec682d304ac0a18567bc58ddacdf3d2122dc02121221e3986d81f9510e0a58ed20e16c0bf00e16fd82afa06de81818ef1016c6835304d4c12b34863b60e1d47c6063031a87e93cb1f07e8f74746790f0a7076334c0831431a7d859f60ade81a7a06043bc406b1a094c12b34862b60e0218c0cb5cc11c2c917361c2c61e8cd1820c34d2a0606200fd0fc0278d09e34159825660805b40c0e378a4debc001b6954303645c083034867bc0fe819be101d98218ef2e5bc40fb082ec20751a154680b512c0441f2e41c14380f9180e0a7f8406e608e77c75b7075340d0d03062be86af9025e5a9791c30c090aa00606fe8189e340877ca96f0f3ac14ab0822fb82f2d0bc8e705601bee2afb83bba06358d06260846bc3dcb0b32c1421254ace100d6818ba340c57c812f0f22c14bd083742348ac09c950e978a12e0e828189e1c3b876918051840fe1c0e67c73563b870219f29558096364)).1
private def s126 : State := .search 55955 73152 71 3
private def z126 : Certificate := (decode 4096 (inflate 512 0xae20c4ec68620c7a89a348f1528c0c09ef04a1e14d083152268cba3c2123cc024364078ac061ada840437ab8c4a3e4663828691f2d51c15c90914e00b97154424320f9590e0af0cf81e3e41d6f82490d5c47900384fca44f075e6858f0a2c70b1c288312b1a08831f2268d43c7cc3030310e0a0d03c284106386b3c08084883013786ab90f0f4a7609f2b49c143e8f91b8e0a76ed18e0ab4d972d890910e0131091d07e404385a43ca41e880e0ac0848803f2c7bc3d7b0b5ec16710c2c7e81627853120c1027cb9c7050ca3e5663829ab99ef6267ee898848eb00f0848f03f2641c2d41e500c0c0e778c0ee3edb852b6173886172500334c0d35090c93e201f47c60e3031987e87be1c87e53cb7c6850f0a6870b3480831ffdcb795ade289b8a86e0e054ac0a18599d0354f0a2a4188b134689e0e0963c29319347cb547050823e5cc382933068382b02f2ef8e16e3e9b8389a342a8d0464a9e92a2a090d610a606f2848489f100aa3e2831818d43f3fe58b83f3eba3c30cef901de1e2d829f6105d8401d2f234bc5097159243558384fca8270503a8e0ad4bc91e3e118182c0f1f40c0c771a049be543787b560a798416610040bc8ec8617c514d10612e9423037c55003035f40c5b1a041be54d7878560a4984146100a55435600348c0cc58321c2cc1675bcad6f0f3ac148b081a468182f8e9ce2a7385430ac0035c2037254ac95020585be60a568405a3c8927ca608ac078be7c2f8b27206ac818b61c0e27ca648ac031be1c0369c7ca7075240e44806a40d290310dee00806c40cad64)).1
private def s127 : State := .search 1805 2286 47 4
private def z127 : Certificate := (decode 4096 (inflate 483 0x76621a989c217590ecc4625f9384a0c242fca42f0a3e418df1346a9e0e0c03c28bb0521c20bb080385e5a1787ae60a66840f6f7512b29e2c5288a36cab1848154705684247f1a094c12130442be2c2d870723c8763cb7eb5e11c516b037ae7d2f0a497a09f104042425304fc951e2f9f8be4ce78807e328947c70471f61c2a185643c590b091b56993032a6306f106e40cf508254207d0e1b43833bb204228c560a33e1e4083086340f67c9d13054c40d91032c4209108184380539609b60af28188e1c0463c61871ff5106168182af60f37560349f1d51c1cc10817c6dbb0a2dcb6788a922b0120f93aee28b7a1ca02d21911803d211ac6d2b15d703272b00aa01eb090c2be47b72544d1aef8e0ae0e7a840c61c3e8707632998ca37f5462b3bd7607c23c612364fc75f70a3ac14dd080413e58479691e30438fa0e1401828aa72ac05bbe7e6f8e9ce14c982992100807c9a7a93908ce368d854d0b041840423c8c47c7407072b415eb156bc82048351c2943052f414471b3542c5723d504e421e9082a75525603a7405ef967f80461c158d034540c5b0e0dc650c8788376145b96cf1173a154dd80d481a1206248707e4219908267415d5162101b908ce36258d857242b8d96a0a5282e600d5f435dd2a560298a48c02e420c9080fc84771b16c6c3121812180f0f4dc419d4c4357d0b921ec6ce5053e417562e8d8a96059cc00daf1d0bc82ee85ac83e801b988a95602652a9804c82994aa852c0ac2b22)).1
private def s128 : State := .search 1805 2286 41 4
private def z128 : Certificate := (decode 4096 (inflate 752 0x1a06065a8406e4218909720b223280e0accc311e3ed1fef2d49b0e5be2122ee39860737559360a94818f93f2669c14abcc49c2cc96309c2d09061f87e85be0aa3e202d0fc99470b1441873c708c0d097030c0c4da550c0c441f94cde1ab78ca1e78807742422cf878b20c73c6ad20c4ded14e0a6989a384f074167d8f1f38c0c18478fb86067489a67e23f8d005db056b40d2d039cc35cd0521415d3090f0be5bbf60c247e9f957fc0c3382aab3cc78a946060c03c55f7077b40c431a0dc9508578789616c5ebebcdd1b0785e14c283142228b73c54f30333dc4ad1347dd1c1091fc68061b8fbae0eca81892341892a19cf0f2cc2f5e99838bb1ec58185d9f145cc0d75ba47cbbdeb0ac2aa06698405e3c9b8f205530b14c148508a9435f1050d8be2825818c0bf27424185c1fa101e14dd859b60adaa5ace14698298a10428400c550d565d904a5819a32fff1f07e5403859760a8681a6a0669a70a60ac4818da1c3a870161856038ce0a7489a09d70a52c2d0b057640d19033953823056840e8c8176c14611a0ac793d1e4513e848f957d429ed9bac0124f9031e56c78a08e2ac3853060a0a92714430b60c15fb157bcaa7a8abf83e5013909da0acd8ada9db155bc80ac1e90966186108c14d5052642ca70fcc7ac3acf969ce0a1c67c8c67052ef30a7056567c4f077142451875e4246e1f9538e16d883009a3d1f7b1212210fcb187053644d37f12a76887053c6b2895e20c14950b69418785f9f05e1442a2bb20c25e986606faaa22606bcbcf2d91090e6687b053dc20d7080335e56d78a2ae3e2b83c121aadafa1f328fb2962228a0bc540b0337c4d3acf8a066ac81819de10149827e4a8112c2c8b052f7023c8f27c72030d5acc4738f52c0c382f8c3e606de8484c9f2e09c15c9585340c9b080d4953925409661699829aa10148f256a258a00173a5c88a32caa18481fdee0848de341c9825e4a8f17c585b0e0a4790ac796fd5550d7841485b3d03870dcb2dc204d1a1e46821254dc7910cf8b0ea1c118ca190f238620c8b032ef3107051346839254849518cfa113e40278807a3289de518c040c195e208c8194a1042840ea1c328705b7738409e60a218707632998ca341f3f07c9d300f93ff00a878c20e3e03851ee5b3d454a02b9801ade53280f484656a7ac1d94b05951166d5)).1
private def s129 : State := .search 1805 2286 31 4
private def z129 : Certificate := (decode 4096 (inflate 543 0x521174ddbc010619468611a054056a7d6c3647eee693de0a7f89a993f3e63d6fde0451c141047853c20c5c89a36e8e8848eb0088cff81a109154e55c978c3aafe176ea0ca5120d6f4730524420fd053541648b23eb64a3175a39e068f1fbb9bd8b7a424421fa15d171ba2b906062d8704f7a94c993e5a93828609f2b09c1579091be00cd716a424388f977bd89b023c7dc3fdba2a33d7482579130520420ef13446512d0914e1d35091d74c53031a27e58138290718e3858e2fc6385ba20c2d0fcfb961847c406c1f9610e1650830f38e8181a82a94486b7a16db8811e268d33c1d8d091f61d95091127e3a49818a13f2a09c14ddcc31c2cb16351c2d51061087e8f740e7c4771a0ccc12330459be5337af16e2091848a0bf2c79c2d790615e1c7c9f9534e0a6589a789f102344d258e2878c1f183dc1ded0318c68431a018ae2a2b85296162585c0a18718d8382f0a7e418df134639e2a398192ee26589a277cb8848ab00ce81bda06218d0295f2c4bc3d8b053f420bd08abc355d774080a0c274fca5cf0a76418d7ac33c1c1647850c20c1007cadef103ec20db080f4950a178c3ce0e9c81d5e1acc828f31e05818659f182cc0dcd090993e5c1382b92b0a681936101a92a724a812cc2d330535420291e4ad44b140011e6061267c6053037e4242e0f9590e0adea592e14058295a1046840184f2b13c3ea2803544d1a078abee142d85bd60a8aa5b4e14c982972106c8402a72ac0295e46978c3ce2a73853a704478a08e0e65811582f1e4433e8e4f9309e20168ca2779b40d479391e47a3e2c24870523295912158f1451c1c180f94c0584238381b240255306a25747aec7a55)).1
private def s130 : State := .power 5 6 19 1 4
private def z130 : Certificate := (decode 4096 (inflate 674 0x8d053acacbe760ad81e1320dc3ceedd46086242d57c1d03090c23e5c0382966103b8703d1f29922bcbe762ac50d07f8e96606f4d82be4c679709e1e6182b02d9245585dba83421fe84a381953982787bee473c42d7d17401346c2f310aa260e599a1e20ed68190a10199087e6219a000dcf1c73ca55f7641b9e417742955a3072e415b30ab00766256ecac121031cc6c1f400aaa6140b87bce4658a0005e71473c7154b2988424217988da37004199e5577452a980b2822c0113a0aaa60e10908fa362a5588e2897a0ce81f400bcc42a552d5340417a15001b4009cc6a4ac1746c4d1b3a42ec03a8d954c3b40018a0a858fb9e3a67955dd15015b9f5b0218d9f2167387ace286794eac6d1b4cc1dd30aac876621998f7d931556489005c82b662a678e29e4100301d2165387954c293879582d00402a63e278e2a9842790184cbdf1646d64b19c189875b43cb90e7f88060ef05782fe38d8890e2dc386fca6f091d099e14d4e4638d10639635c106346b00f1500c0e035e75c3d6edd4a35e0a4f0fc61cb03535e40f1580bb63058891d49f0b6a45d582f83ada1213cd283126f8d000d97164424220f9590e0ab0cd81e2a41d6f8272ac4bc3d517311c2c11061f07e8f740afc4581f9320e1620830e34a8181b02a90d5cc7906f5911797cee7d2a98f5f5cc6dd46f8190d8f0639abe0aa6d182507032edf5970b115cd270b02418258e2841869a57dc1d1d035b6b6030d5a48474f7991ad3f051cabe94c5830809f0a4b79d33061633e3e4c890048d667d45d2ea782b76d27489029a70356da0f49f8c15224158615cd11213d4d1f686be153912061ce0687b4bb224035644818b3818899f1f664481a33818e19f0a2345d29e405b4ffad381bb47f2034f354f053d27e46a9f2a52241599ae07f2c2dc14945f8a24a243117c29e395542fe4ee18ba2c17030a05e0ac05fc75f9120097a2e9973c1402ceeb0e6c6d9fbf90aa9f9696785e409790a3c34345d21e42f70d751744b4e06edb411b9c6a4fcad53061ce894b690a44843a280c365eae0dc2deb003546cf4ab)).1
private def s131 : State := .search 3335 4320 59 3
private def z131 : Certificate := (decode 4096 (inflate 592 0x1407e4e3d82aba06ce8196e106b840e634006d40ceb080cc95232540a1616f9829da101e8f2349f2955579272d201fe1e559dbc0ff2742cd421120dc795e5f9fb3ddcdb17c50674a19c2cd33514c0ce50846561513256c1511327ac14f30834c2008e79199e1e69829ca11643146c51a57dc1c8f0816c686b1a0e4c1313047abe2c328d0464a860bcb9cf103d420b5080a4790b512bb1e82407fcb1afb83cc4810af773494f051fc38c51144b3ddcdc67c8ccfb513c28d33b28c0da93238418530e285c4c9084540f4ee28189e1c3b8700d271549c1df10355578c7105f40c671a0b4c10a37882ea06758415610228d0f2341492a00a5081f4381c8f94a3e390d57f1922819b26660aa01c48106f77377ecaa990da0c1c92ae93f276ccd503033d421ad035a4c81b05724c82b0b44cd4970a38cd5e7070583ddcdf8ca381eee69c650c479591e290d56f190eb787b360a868189a34074bc60971545c28730b4cc15294b11c28c305861956fc479c0c6d1a354451e2f773677a059d90606118f2ea341a8f2a234398717a10218711a107c842d207f86252c874ae57aa8c5607abe4cd787a560a348d05e3c9d8f2349f3f27cb3ea12f683e5339558395eee6f33e28cba528e0a7e8433a061e8f2e234128f2ee1c298711a103e871ca105c84212067484262ac83a501e29395580897076140c251e45a3e928f9511e46878c20e0e159a2285eee6a4c10e67d40be4ec99aa4e14719d98e3ea3a511e30c3a521e46877b9b41f2c03ee3f5375808e1c0463c61871ff5106168182af60f04582326469828ea1c54847acb108fca420650843020680993ee30777736e4215da00583054040d7b0a6dc8e788691181c13220c1501327dc8e7ab78d9da76b794ca0cd0580f15372b9e21ac0cdaacf123217ac28aa86a62299b3a3542ccb34)).1
private def s132 : State := .search 3335 4320 37 3
private def z132 : Certificate := (decode 4096 (inflate 570 0x604891113f2d184d904683fc98a1364890e0c2c43c0c0ee09b209607f951826c82281fe40209b21d8136403203f15101fe2c0f7dc0c4eef838f5df076bafe389e890c5df077dafe2cab5fc705d12058ee06d35fc711d12040ee065e6fc8ddbe51b4480656890d4df0a65f585bc81bc2ce79554afe4c4de10de0a2437c1c606f8397cbf103b97e20ce5fc75b512069ae064b2fc414cbf8e06a241f2bc144caf853572a452fc40d25f880a15f1f0544806f2890bc5f0aa343267337ec242d305ac68320b83008bc7f933726c9539c1848e7818accf037aa7e0e3723c0c408781885df0764afe8eeb818c15f0a78c5d221782858cf8204c18668f8f9622417ee01d43c8b58700f0b4045d1af783bde12041dc14eb97e7b8f0d782b44511783944504aa86cbd5e9795b9e1e5d85a760a8e81bda06045bc40631ad22ac73052c2be0a4717c2d98bf881699f0b428fe28e43fd254312009972a9d1fc9893063027e3098890204703565a141696ec0c4da646c0d07b06bc29950631585c5456e418469fa119e142ca28d3d04f91c0a665749c2883057042451805f40dbd031dc6810ef962de1ead829ce10538401daf2e6bc51d71f35c1c2b0c2b20e2a2b3fca84fe166c481a8f96334ff4947bb9b073b3b560c622fc3d65e208c1855537dec9af1f2ac0c16e78aae6067389a43e820c392a268823c7dc30326731070b305f80705a2578f71044424581f9520e16c08308300338d07a60865bcad6f1021c20fb080dc950e578a2ae0e8a818b234348d00d171545c56490d5c484511a273be16059a94cff2673ea143121dc3884df8a0ceb699a29c6769581fe1fdb047bb9aa4f9721fa027838d83f29ba3033cef932de1e0d829d61055840112f230bc52495e05c61ab00)).1
private def s133 : State := .search 3565 4608 47 3
private def z133 : Certificate := (decode 4096 (inflate 662 0x1cb0a04418b91344dd012078510391304bcc1025d85a760a7b8406a608e37c7437077d40df5fd57cfd5f202bcb4af10824355f5f4d4957af781b8a64b75fc61e75b664d92f1e5011e0656842497f1610c38f31145a3ddcd0ae14676d981b22640cb1a8e1648e6e6801061dc681a6f8e06e3eeb8388a343c8d06a4a9292a575e570bc9d11f7f8ac2121c07c8c0705404245f1a09cc1006b840c6340c57d085f166e40d390311c38124f90591130a16cd5e03f83a6a64a58ba0d175b6dc15f93271418dd08676ea3cb84fd0d9eee6aa3e3053aab0e0a0463f115f2623ea15f1c61d282f2b0bc40f5082d420291e42d44aec793b43b00f8a206062f8d010ef146dc54b70a6ac2dcb0541558270a38c14a90832420554455b0e56039a8e07f1f3dd6d8536438df6ca381976109dcf8bddcd427c4179325ec15593246c2c333535c29533525c7d275b0bc60275033c4023195b43835195d4381e0fa383e530d6841489134b669010617c6818ef938b60aaa81aca067e8413a103dbe2a207a7064355dc645bbddcd331c18ef08692fe3a1badf493532467624ab20fc9c733b35c29333525c7da75b0bc50a74a33c8c4fa867cb18fb627c58590ed38921df9155117131023de467787ab60ae6818b2340553c50271571c28a30b08c15a1d19c158471a3744535305bf4cd75521c15e53256c1483085140c251e5cc383f19574384d0e3a420450ed396210b0819c210e0d6ce560e6818fa341a92a1d4f107440cb108fc8c21c208706e42159a1946fa8e5b2a64f582a4a64858296a1094f9c65650e0b465690e12438e1081043881083f4d5ef2a9ea9e37342b0295f2073c3d1305f587232988ca2e50378d95a0b375822a646582b7264d98298a10f88185a32b48705232b0870821c7e82b76b73d49c85db0a2df8651d9580ba1c0d07c9d77145bd06501e90ed05d0efc06a32a48701a7aa78d95a7637a0ca08d055ad2a989591204030519c6cb50b55c5202ac10438fd0519d2037146bbb9b521354d4af2980b004b1bb009690cb8a2a98338)).1
private def s134 : State := .power 115 144 31 1 3
private def z134 : Certificate := (decode 4096 (inflate 693 0x923c29930b30c15eb0774c1da31f43c83681567ed88f0a1cc14d5cc11c2c916361c2d61061307e7f740f7c4701f9000e1640830838efb8abee0f647240dd1030da3e56e38299b06a382a52f3cb7c4245d8074424541f9510e16108300883030200e0afe81bfa066f8404e609d9822a090d6c420671b26dc4e3134409e0e9c848ef00b4848d74a91818f83f2061c14e98c21c2c217e41c2c81061fc686f1a00ab60a0a9bc356d2109cc4f71341ba6064d89a549f1864c0da5090a13e201707c60830315c687b1a012ae2a2b83b8a063f8704e3c8633c52030d57e65021c830e53f1d34c0c2c4f8c24606e88485e609998220df1613c38231e4389e4627887e2a2748d93f18b382a1af2a7839b2268b77d05df2c6bcb8af1425c1c1c4f9509e1e3185b460b5170c1c5a9fa499e0eda848671cdd8289234138f2663c8927d049f26fa873db44582eb0c87851760a59840349f2a13cb58f1811c7d870a10c14153960a020c3e8d02d9f2704c15d1036440ff248840c21c029baac04b383be2061a8ca301f429404e427682b362b0460222061f9089e36ed8506e5d4c4ae60029b8c35e8f3a0ad80162aa22b0441f773781f2e5e4d918798903c73121239e060d2cc481a9989034331206ba6242b53c0c402781861a3121e11e060f7dd5875120c95e16458ba249756364481ed3818392703448fe4c09e16a44d6e49614e1120ce2ca55d740fe588183033200c7bc547b03061de2a1d81899bf202dc14f311414121b2f71c206d0e1169583032460c07053fc20ff08039de5c778c0ee3e3b8386a60805340e185731c1d7e5f8a8f4ff1d1c9fe38543fcb0fb060e15e0a654fcb4d37e08c18f5e910448615308778645f9602e1602830ad3f1d4cc0d8d7064c0c509f8e9c606330fd0f7c94848511f2df7c0266f081b02063a0fca6e8340fd27c0a0c33be40f7878f60a578419fdcb796ade285b8fa6e0e109820a030d5c465124f77351b70618c38e26f82972108f0fc7cc74a684d902d68ba694f0538dc8011745fc19bb04bc7d0b0307a9e2a6981966269c27c406b803a44d10878ab060648ed00e16fd828aa730d574f53d7f)).1
private def s135 : State := .power 115 144 37 1 3
private def z135 : Certificate := (decode 4096 (inflate 836 0x1a9e854d0a4c4367d6c40562b391b4e0a3c4fcb0270b224187e1f9f31e14d8a2bc20c2ce3aee2a3b838ea34328d0245f1d79c29730533422af0d7a42d27140cdb13f2762418409fa3b1e14d8831ea268cba0255f2c4bc3c0b0b3cc142d1e4d4790c278a2aa1aafbb23a9a2d4fd24cf076d42423bd1c41818ef9035e5a578a22e3ef3852660a0463c6047075840e1ab49883328c6848749f2e71c148f081146818cf938c60a8881ac2067084182102f8d856705737aec0ed3829c2268e57cfc5f1c49c29a305284201d2808c84f5059baac0a378a02e3e3383ba207f90bc841f3a0d484950b9a180e908d385e42338d89636159121e7a849e22674089d05600832bc82be85bba2afe0333c71560c9baac2b311a27e4e78830ec3f2963c29d1063544d1dcb0521e1480e14c1253040856166582986101b8f2299f1d69c56030d56e6532219b2106fb608c480e97d430e06718424e12308d14a228d67bb9accf95b9fa0a7850666ab1ab38ea0b78a18eaa3787a466a2b8a88e9497881ba10768407a3c8453c52030d6242cc72e49c15c59fdf1ea268923c7d23032144d3e0f8c206962b853160a6e841da100453c8c4f0f78c2ea25663ca9eef7369d62416982995f075d4c97d06068bddcd327c60175051c2df33b70c0ced0860424570e27c205b0e39d39633579c28a33559c1de13214c2d93050dc6527194ac30ae479371914278fbc606330fc9947052144d061b85056162582b7206ac819aa9c9182ac2d944577193a0fe81c1ff2c01cec4d121007ddcdc53c14b70878c2421305027e3a2ba83de2082993960a9c993e616d99a9ce14e99ab4e3e53a809e2813a87d43519524383919544385544584c41ac78fac606250fcb1870b587fa4a8c17c70a707f60921c388707e425e82a7615464dc99473b289fe8647a82560c1c07f11cf0a1ecd42303474c8818992ab2341b8f2ee1c0c27bb9bf194130eb7ca41d6c0f2b03ea01f269eade369da84f115283342e8ceb93b432730450be7ecf8e98e1461829fa0a238d96a16ab91cd0cc439aa2606258d17610208d1ba1056843d2063a871921034871c2101790b760e7a9ab5e4d4c52c6ccd342b0215f2a33cb84f0f30c1581031dc6c3521062ca08ab078bddcd492a3c9eee69479311e5f4381a0f7734a328807bb9bf210ac859b07254ed2f20fe05a32948ca16788b9d02a740afd86a32b8870a21c40e04851b0a35bdcdb3a064e8c505d51da0a6a82b160eb98ac059d282b41495352bc9abea18d8da90b391c010497965dd075258296955f47d00f90580205a72331a9ddcd59895bb2ab)).1
private def s136 : State := .search 115 144 43 4
private def z136 : Certificate := (decode 4096 (inflate 555 0x95ebb0a98d5ebb04a9e3e29818a43f265bcb8af0f0cc15f103164380b3d474a0571b3d41595395a9f5b00e03c7d37075a40ce908d385e42338d896361581158104f8e80e145b95cf10b5f47d001524608ee30d7a4ce81f400dcc6aeb01f46db30764c2ab21598854c0ac922ac2a7d6c1262694de9c20c398d0ca340b27c818f0f50c146f1b2b42d37186bca672d596a50ff0f64419003fa3a1ea1bf3044d5f1a0dc95451a1246883080a479430e0ec65650e0503ddcd88ca0d6eee6ac84474875cba98ad8dce0ae2f5d8057b0b3ac14e50819438690e04ca023210e484150455839deee6e4c1272556468184f7737e328f07bb9b5194e465510e074a0ad057ad2a9885afaa637d9581b210179088e36b583b16147387c88b2319d88e0ebdaacf511283d42cd7d09d022747c82b66b777457ec0b3c46ce8731b1746ce905923096eee68c846b4815c8ebea98d8da90b38c29ddcd598c89027395ddd09994a9551b403642c67b6a0022804485d80c9052aa66628985160b0b2922b002a9859c60a7e82b363ed78e85e417742c0904778ea5e59774dcc43331abb04171433cfe8006c907a625882aa987575804a3c9b8ca1e7a8c940b636318d9720bfc39421f1034c4c923052f4d4ef2a9e2b636d5aad31095f5f46cd93533c83680e9402a7417989320a6485c00b2dbf0ca0153a31415735bbba4e62e983a26ab994ac0106e7955dd2b310ad80f93573cb332ba8daa6b79942d640f764d4c4aa8ba696216a37b9b69a2a62e480b7742665174d1a46efe07bb2269a2a56066b20ba00228016989a217592e4eccf1c13bb9bd311a5214723efac61423919550b765646c910b4a9582a55400c95856031550a62582c4cb00)).1
private def s137 : State := .search 115 144 29 4
private def z137 : Certificate := (decode 4096 (inflate 932 0x29960c320fd055f2023c3cd70f59c8f3285bb25644708fab2246c6fc60133208418d708365c591090883e5c8382ac342078a906060c03c2a68628d07e329027cb9c70527630c7057a66f96a4848a700b8848d83f2c21c2da1e560c0c0e0382a8212300fca807053fc20bf0805492bc918291a0adaac24a1218de9e20c4ec6ba20c5ae67bc851347dd1317943c7c43ad03c54030327c20ef0801a6e0fd9af1ae201867c51d3034d424324f9724e0a92ac3b2121ac73820c48c6ab6164d82936101e92a245f1c05c1d39037640e490d59cc42df45d4243a4f9694e0ab2848d13f2009c14084382a033e6f9f9be2cf281aca06308d0259f2033c3dd30bb21594f164742424cf879d20c0b13c2909062344d18878fa060647a72160adc8188e1c2d8700dc71571c2aa25da682b28e68487f7a948302d0f0a7ec2d3b057d40dd50324d3853054240c4d0e1d438150d560619f1434c0c789f938020c258d0fa340665c7d170a5cc140ec78a18e0e8881bc2070d5809f4a7b839a61037870ae1c128f2523c8b47c58710e064e5580957c9cb3054a40d890336420e9081e5f26eb005a3e40479591e28438aa0e140182e918060841fa0a9d8fade4d3c4ad809d0566c546f202aa12789e90955150d70c3df6076eb7c1e84e32257cec152b1831f0cc0c9b134cef5890617e95f7072cc205f0e1dc38351e4e479168f8b0921c148ca568c58a686cfad916418c78c29c15850910f1dd70a42c1495080623e4c879701e28038abde553d454e558df3b00953036e6855f2c33cb54f0f08c15410313c6c2d211cc6e72c122c17f038870821c089406a421890857680b07cb27a939086a42298d8ba37245603674398d8ba367482eadf30774c2bbec9851550b0232719364f8a0a606d2c331e14d8fbcc1064b852e6165982a5206a4819729cc1829968c5603c808735341fe58039d822243f8d136fab7dab1e140d9d90606228d1b6100d67bb9bb1e4593ddcda8f2723ca98705e32b68709a1c74840ca1c44a7518bebe76136565385993fc8f8c0c606a8d92be58e7879260beb0e465291947ca06f1b3b41688cd8a346640a1fcb4473b664481207aa8ce0ade990420c67843ba06348d146102b871ea10178ca9a1c0443ed81f2a03ed6503fa41ee28777737642769aade41382f2f9d80651c2c919392a3c9f2927c71870a00c14ad0512c6c65375582d0f5031c2d2106686845eee6fc791a4f773523c908f2da1c0907bb9b91947ca0dd05334d46f2765eda74159a181b9031943831194bc843d211cc6c7d1b81191cfa867c70474ae500e953d4dc853b075ad6e988a9d14a0a5c9ab9e5324581c210278dab60ee58502e1eb391c88c2c19d80e143bdc4a067480dc3d97b89d04242f983c9160398db160e998514e47591cd20972dafa863626a434e28a7a0c0586678e89e40554dcc5330764d5732952c08a36ab0450064ac8116daa55)).1
private def s138 : State := .search 2645 3318 37 4
private def z138 : Certificate := (decode 4096 (inflate 672 0x3d7d2f311e46c35311671906478ea1e52ac0aa2bf61c908f8bf3e4bc2925062244513750639e146cf413e5c138286c1f2d21c14818c3bc60b7077d40c751a19468068b8aa2e1502862163e67a1de0f9114525e2a25819a2229c17c61f35670c0cd1833bcb96f103ac20cb08094950ee78a1ce0ecc81ebdd30a31c3db50616d69cb030d13e289181aa2121b98246608f57c58770e08c790e279689e207484544b34d07af9d84188a29af1f6ac0c709f9510e0a7d840259f2053cb84f1471c54c70a48c14062aa23f620bdd839e14b0831fe101a92a299f1c71c1c9108104387f1b2742db7181bca672b0336b1df4257c71670a44c17d80f9404e427682a363ed794cdd580a67d249f1d61c2883053b4146b1b3942e046128c1481081dc6c5b1b0c48754378d91a0a4a82d5d80a583be61560062ac2b342c1220a7085a060e388db860eaa7ac418315655fc491b51e79af0a1564fe88884876609a982255f4357c982f100a4791e8f8ea8e3e2383d79871877aec14378536a0c46be98e0ac0bcabe4e9982b92068481fe0a908165f288ab3bb7502f76ea5d5ebb070de3ef5818e43f205bcadaf0f0cc150903164380b3d474a0571b3d415953956053347982b120698818a21c1b9087a420a9d057f835bdc652d19434f5192804ce80b0240aee473c42531193a06d02aec32bc702f26bba2ad45c82ba615600b4d106878e2ecfad805534611bb04010bc645addba9d37cbb9e6e88a214f1f28c0c531a094950aa7882a20658841221030870fe366e82d18b2be76014c2e2831c798d78c1ce3ed383aa206708406e420b9d04a42329cb054b052e420690e1843819280d48431210aed01e0f9501e5b3d42d31153a07d002b223016a16cb879ce2867904010f7743e6514ab02e6514acd22b002f76ea54c5c52c10e10498406e328907d041f1d1bc9a9886afa1604560423e3ab79053125210fcc44d1bd508e367285a2e1e338a29e53ab1346dd30732954c2138a2c16524600d6362e8d9d2169387c00c0998524e5d76455a8491b56400c01a98864aa612b0298b22)).1
private def s139 : State := .search 2645 3318 29 4
private def z139 : Certificate := (decode 4096 (inflate 852 0x2b060c4589a345f1c21c1dab154bc70cf26cca56445a1f3b1448f8197222ac4fcfee862e630e0a5ced30e1630c4c88e71a08c792bbd72418244f9704e0a1f47c8dc7056e4244f803d5c5c9090a23e5bef4267d0f1570c0c1d74646c2e90486ab44f0f5dc408f134699e0ec6848870eaa848893f1d24c0c509f9504e0a6ee618e1658b1a8e16a8830e43f3fe5847e23f8d04e609d98231df1c9cc355b3c4357d3c2f8c21606c18485d9f2bffb3ab0ba848777aa4831071a50831e306f787bb60ae6818ba340c57d0d5f165140d850382435f9051217e540b859f20c3b4fd05cf0a36515c90615e94c3034455077156dc1df503194682d254285e1e7985ae60b2486aee6205d01c222835cc0cf7134d33e30c981af2121047c402130452be3a8b8f82e0e33870f61c0927c71555e71c419309095bcf90607a9e14988318a268e03c7cf70a16e09cf1459c1da9031e47902b1858c617513a46c2c2f8a216063b4fc9cb1061907e5207853b6164d82aaa9633850a60a4284173dd5140973b08f8835a067584166103f8709e1c1e8f200a908114380d462c05e608265c28f30b6cc15a9037240cf94e10c1541039cb00470e0a4793f194723e828f9021e201581201e1036840ca108204205f1ba92ac19bc9ea6e423b8dc010d3d49c84671bb53361458654355c1f3b05f528e81af2064884072421d989920a4882c11607d6c3a07eee6c0be286b851120c61b8b7212010c4187a1fa391e14a8830711f2ef78431c70fbe69a1062a6b1550d584952d1e45a9e1434f46f4c90634e35090620c4d16c78abc6060631c141a47850a20c72d672d09091f60131b2ba32360878acde1abf8ca3e500d73c28b99367cad67050b93e5ad382957989382b4af22783bf2122fc02b212330fcb1470b744180411e8a0e0ae0848a03f2c7bc3c7b0b6ec16890d67414850574c243c2f96efd43091017e54f3c10ce0acad831e3e91818300f157dc1d6d0310c6827254215e1e2585917afaf3746c451b215f740302fc99e70b164187e1fa111e1490a28d60af281882342f87009a71f29c1d8903b23c60ea58486ede628303ccf0a7c418b5134781e3e01819ee9c8582a72063d870d61c0371c55c70aa89769a034ac0d0bb04bc2985e847c41ed0336c208b08184685f0e08c790074840ca1c0d07ca61ab054de5cf0a0c626608345c28730b4cc15c9036240cd94e60c1688b038c4d11747d40c271e4593e7e4f9031e56c78a08e0e06a3204ab052b4201a8f9311e5c878c20e2a83853ee213760312061e8ca381f41de4f5372115c6e04600fc844f1b76c28372ea625600805ac7caf295832a88ab03b751e55)).1
private def s140 : State := .power 145 180 31 1 3
private def z140 : Certificate := (decode 4096 (inflate 755 0x228006bb25c0f1d23c80fd072c42cc70f11c8caaeb8b12216c387d80611b2b6d03b312a673823b4fcb1670b56418529fa4a9e1458a2bb60a868188a342c8d00ce71f59c1de90312deea25613c838c8f4bc54cb031217e4dff3144d049b85056162582af206ec8196a9c9182bc2d9445771921311097e404b8584b908f8c10606368d01ccf1829c55270a58c2da3054452e88bf3eb60fb2d37aec24af96e1087134421e3ebb83a8a067a8404e328341c29f7239ea3a502b8dd19d7163b44d359a7cc1549036c40c710e0dc842321074e82b3430232062c8705e424e829aa0aa583ae62b2456063db2811c6c531b3e41754149090a0a7482996b2139884663df329626eac1e46ccf8319c14749f9624e1664830e13f4963c2961457ac15950314468411a010ce3ed383b92075286afa62280fc99b03f853766a5689038deee6edac551a39c4d1a2f7734d1f2e0bed88f0a02cec83035e4c9fb05764c95b050309f6acf9031f6ccf8ea8e94a79191fa04f8b2e206d881aaa1aba9888236ae848499f2319c14eb134709e0ec084810af1405c54e70a74c2c53054255bd4c185c31030a444194e1f852420ce61fcf80f553dc14ef084942435305971cd7551bc4179325cc15193234c2d533b49c28133571c7cc75563c51475b23c4021195043855447ec8dbe760c33e286981b2af287851b60a71840389f2063cad8f1411c55870a60c1415446ecadc7357c0fe0eb884963d2c1991b20c5089a83a63baa9de286bad95e1ed99d8ce0e5c8436206648422206f0991860ae09930616419d80e14fbe24a00b466dc80be760993e46538294a268b37d255f1c19c29e3052c42017280ec84ad057ac292b383541d59092e07e5aa39a85606220fbb9b00f8c3ae945791a5f702f8e14e94278a18e944787b066a838393a76b7934f1471b7ad42988a9baacaedd4030212318d0349f2023c8d0f0f5dc606f1c2bc9e68617ecd5b71f75d54af0f64cd4270a08cd5871521d400f0f1dee2501e90bd60ee5a557d0b022b02d1f1d7bc9a789e90862422e8dd5d562e871d2101f90b76149bdace85b4855c3c17a89d05e62d985488c0ed851ae5d5f42ddd13400ae48ed3b1bc9a98a58db96955f42ddd6d1b3a4ed4f29d58ba369983b262aaa589cdee6da009a90338784f5140152ac1940052cc4eee6ccc42a613132a08ab)).1
private def s141 : State := .search 145 180 37 4
private def z141 : Certificate := (decode 4096 (inflate 689 0x6e321dbe762a98a14438780e1ef76ea54aab38b3ee38aa602cafe0f5f3b056976ea257ced497511f2341c1483081cc385d0e076f27a849e20d2f209a1585ebb02b7cec2a7ccaf0848d9ade5c9787bc60ab081a82062b8d96a0a5282ce16716560e6340827d051f1c3bcb298929087e62268dcd100ad8ab5e3ae7966652b310ae486d1b1e46cd10bb00b236325530a48b02ec51627d6c3fb0c478f806062f870623c938ca140f183bc75af2725c8e68585f3b0449f77365df0f2841901091ec68870808c794b0e09c65550e11438b1080bc85bb0a2df8650099d12a0a2a9bbe6306f5d8257cec5599dba98b79b391254e4950cc78a10e2a0383b3614ab87a2e1f342b33d763aad9ce6a723fc709332027a24ab88d0be1c668406632bc8706232bf8daf6ab3d42d316b1b394d52f1d73bb9af31ecaaccedd408d60bf82c70242358db960eb98534e2904560aa3451e0465790e1a438a1080cc85eb0a15eda7429a422e1eb3e85002b3154c5608b00f484950536415531513c73f60f9d1aa16cbdc4e8134026415935bcca4662f1856601d4005d342531ac9d26aa78e31ddcda988a95812988a96091aadd914acabaac066f5d8257cecb50ac54c337aec14ac3af10cf076140fd6288703e74149090a0a4c82aa62b04558150a8787bae574c435dd15401146f48c02642ca70f51c52fe04bb214b02ba92ac12be760a962d76eaa7a60b83ac206c0818f636528582e1e3387a57f8ab7736c9fc4e5b7264e98292210c081bf6b73d435314b1b214edcf1d39f12800aa01520b045580c87075ac7d2f1666415931513c82446110cec07076ad56989490b160e99a866511402242dc7b5a6856448074c7c4f1c23c82b21598b262a2777346621298b86150041a1e38ac70d2b8c8a613152b0040994c04e8298a167387a4e28c79f536aeac03dd92d310a4c6008303c80c7525602650089d0ba36228d96216a391c890f3c59c6c434839cb6eea68d88a90e38c11ddcd298c88c03c8db460e65b01e26ac79f5349105ac8229a15484c50315656b8024396f1914ab05714872be3229560ca69821603d453454b0b50b0b300)).1
private def s142 : State := .search 4205 5226 31 4
private def z142 : Certificate := (decode 4096 (inflate 532 0x6d0025310b4c4b94d07d341b4d0a9757cec035d935310e4c6008343c71582c922ac1d4006594c11146b9e3eb98191e269267c6013565dc285b053ac20cb0803b9e46e787a660a5a840961d5286abb328ea68595f2ec21d2228bbabd212055bc50d71f65c280b0b5cc15195651c282305fcc30ae07a1d343caf8c05606b9cf89e1450f1cc10673853a6162982be206d8819929c0185d18aeef5d8229a333eb613b0911e3c73033644d3f304325e28b383ae206128ca301f429404e427682b362b3955b5dba8130b120c54c185e28538fb8e0e90819fa0a66828e63738412ce0ef081902106e8296a0aa5838de63a458142103b8db360ee58502e20ca923014b1f0bc70cf20cca56c06c8299216554109e52b19a1601b4d07534711b152ad2edd425d90fc64a4c454ab0bb7502c387a0e57c64af7c7d1556648e1052842d07145539630ef5d9c72eb385863d1254633e7e4f8eb0e1481829da0a358d9ca17383141d430740c540f295585dba856f9d97b9e03c7c37076a40ca9082c420372119c6c4b1b0acd0f9071f41ed4db773433469859c60a40840ce36f583b16147387cd100dd8f8de3a17935dd3b3108cc7543e8d8ca365885a8e47601e46cd10befb2a48b01c46c611b1f456fe0377aec14ab0132954c243c700f1cd71826a0d818da94d787ac616e1829da0ad58fa5e38e7955dd15045580cdebb0a9609af736a3e3ab7a14e8113a09cc4e905194938a7395ddd0f7644d36a4ac0d4c42931efab244805dc80ac152c06cfad92b0623284a6262421d9888a36f1856a815401146c711b8018143075582ea4ac0b0088f29a6854ac062cd802d22)).1
private def s143 : State := .power 5 6 31 1 4
private def z143 : Certificate := (decode 4096 (inflate 827 0xc4f1c63c708f49a682afe676ea133286bb21f8c9c98856006024414a10b41c52fe0101c8cb19802dd90fc642f193131c90526210989021759012c6b20303c75debb15714b3df0b155157f00a8e1ec387a0e5bc64a954d90748c1d430740c540f29bf80c0f1d77aec55c52cc010fc6437190edf3b5659ebb185208dd43eb69e3031c468670e0583e593d49c84352114c6c5d1b9a1599ebb05534114d052a96203e85e136ee6d4c10c279191e1ebb8c35e7d3a07d003731ecab01abe762ac104f8e9de8328064e8373126414890b81201f31f33c758f26bb256b20ba682a9a2a5815aaeac065341ebe7654980db901582a56084c42e7d6c6b8fbb557c74470766c7caf1c73cb332999885768053086e1e7395ddd0f7644d36aeb00b4c49105ac8229a2cd584cfad92b0a980ac14c6c551b44c1d230acc00d0f41a6854ac0c80b002e7d6c95854b080ab004878e01e38aa5d1f5b060829f61f5902b7cec2a585fc114d05af9d85536428eedd5756823031bc384b0e0483e4d3d4ac84252110c6c6d1b9bab93e760f9f5b06d919551abe7694ba9254331e5c8787b6e30579fce8174009cc7b2ac05308c70776c7daf1d73caaee959885644601746d330778c2847238020c8f274a9605615cc03d7cec1b45556a76ea357ced114183b9a6cc2d9305284204f1b66c1dcb0a05c41953774c615ebb3dc4d5b53704248f080b479530e17438e9080fc857b0a4dea2502da42ae1e8bd44e82f316cc1e6eba3eb60db0f2aa397ced6e7a24a8723cb50f0f4dc50af299d036801d98cd0c4af5d9ce26a64fc74974a73c3c233b21c7d075503c3dd7c49d05242c58a85ddcd09084e62e983b326ec06440c671b5ac1d730a69cb73285d57b1a10311d20d72da62e63636a40ce28a77736662649a89e41223009a36a983b460ecabf82680748594fc34006d34910580b04470f2b12276878e2b02a8babac04d0755304ca5826c3caa8e5f3b54b05244202d2139414990564c544f20da0169884bba56621698866448048c7d0f1cb51f64695ac874fad855854fada25c1d210316c6dcb074cc29272bcca2a48ac32ed85eee6ec790a07daca0133a3942d17a89d03a805482a26a1764f4c56315922b01b3a04d00551b1a46e4484a62a6363aa414e5b995146c494811c5202ac025d929310a95509765c46d434ae322956031632afe0b0105e3827a3d34154da9714872be3229560ab50fa36228dac60ea18aeadf35bbba1eecac8dac6b77642f19339206534411b5530c0eee684c4813b77aec54b0bf80064acef864ac15452b2a4ab)).1
private def s144 : State := .search 5 6 23 5
private def z144 : Certificate := (decode 4096 (inflate 597 0x60f9d883232b050fad9500fe28a981bba0672840764210909b20a44828aa36ba98832802a62c08b83e760f0bf260bcac4f143bc71cf1674c55f1054cc29a7233646c27313a414a90b2aa860ea983b262aab0298a08ab03b75020b9766504e7935dd14aebb205e71833cfa800ea0054aa5f5f3b02f3109cc4751b54c1d9315d59320aa98aa9e397f0109e87400a960f10b32c0906e78e99e5577452a9e1050fcc45d1b6cc1dd30a801ba0e1f989720a4c82ba62aa78e89e53fb025dd0b9946500451b80181930a09caf328ab50b236b18aab3680c9d086362e8d9b216338794e29015637cec0273cfa800ea0056626482c88c0e983b261413975d915ae08cc4791b78c56d4348dab3540233cfe800ca0046624482fec0d9943dd9174d1646efe07bb22e9a2a5602ea4ab003c60ed18577d230a2aa17be15453099504589f9589f5580193072242dc71457719099947d34591b553f620c98a89e38c7935d92a553d41c2d312c414910580b04470f2b0298bb40094e1e13975d90d76455fc2edd4189e3ac7a3d341b4d0ac01e71678c1da31f23c750f2980b00e10b61c5154c141c8d2b00301520a78829a2162387b0e4798035d90fc64e4c42b590181e834d152c202c034414e10b21c52fe0141caf8c952c401003e8aab0aa61cc0fceec3752dd003683aa982652c058ac2a580ea1456058a986af5d854c4af5d94a0a44829c216838a6ac711b17456d42cd70b0114d052ac0d600aa54ac052f9d8ac2b062f9d8ac3141489052842d0714d58a2362e8ada859ae19455628b8784e1e4396f1915016357d7d1b1e520c70f21f869a20a400e47004090e1e776ea54aa85e32c2362e8f8a9560262a54aa8040c1ed4aa603ee38aa61bbd767d87954c2554096164aa60074fad92b0a9862a601d646585580d5ebb1530d5ebb192b0aa8a613152b00)).1
private def s145 : State := .search 5 6 13 5
private def z145 : Certificate := (decode 4096 (inflate 631 0x147703e76118bf2dcea5ad8ab23b751a8b81a96121c982148f0f4dc8e98815cc1daebf8e2f6620b5ddb173310237785a9d70286f0a2aa16685647aec3c379d8a224272fbb9a8cf8a16eb65787a47aef19b2410336429526c86404d9181b818af2ca91fcf9c7fd41c0d203f904e0ba0f8e0de84da7fc584eaf851dbaa91831aaba5688a52b87cff13e28c9818ef4a9181be2a8aa86afa426a82b1d5f035113e067867e08a3061a54d7b0912d3d0d091527e3a71818a43f2a61c1491837bcadef10b215d2f161e19e06706fcb40b061b23e3e1089047bc1f47c50a3031607e7fe012c68631a072be38cb853160a7e84018e7072f33e41af3346c16a58901913061803e2aad81912229d67c61934b7dc28db052ec20eb080305e284b851fef8a281a8a06aa7b42008979705e206184401e903124681c2f948be2d0175420060b8a82e0f0041bce0eab05e921ab9988d53712059ee0612b5bd6122c2fc99a70b624184b8014c6827254325e5c1788008971f45c28aa5a67c812f1038c20a3082a95c67072cc20252549495028585c00eb0e0132e0e92818a234288d00a48c07140c611a184680b0030082343f8702954c15cc15590486b120abf9a28e92fa7db75147b5913606368db460eab905653cec5823e64c683052421733d0e801541c1878ef83b1311003a46c08458314ae418830ce343e8d0299f2613c3dc305822b4be7602bee0a6089a62608453c51471561c1dbb0a0dc3e045767aec20a3830537a25859660ba71fc6d3b076ac28970f9a2ce2ce281fac510e07ce829212141499d745411601a9094a0a3e8d97a80089d02e802a62414f9052abc60e368d95504ca922c03f311594e204282ae60eaa5d4c421210bcc46d1b80209cf26bba2954c074c5565ab18c6c7d1b2e41600e183be60eb9850ce29ae0dcc44d1bb50b3561b98876622a56076622a585a82b312aa14b0599c1a67e3d891355f3b0ac0c3eab279d97ce36ea7c7a55)).1
private def s146 : State := .search 5 6 7 5
private def z146 : Certificate := (decode 4096 (inflate 105 0x89d10a6a1777342421c4dc186c0781b597f2a64c18abe95ed2c53033b769870b085f8ef235bc3deb0586aee62130bced09121883e94db8296a269e7f3fe20615dcd900756bc18780b890e967120e2266c80343be0a5557c1422f3831659f0548a7e0ef44fc1cb28f85d90b287853d4aa5a5f3b5d6b7)).1
private def s147 : State := .search 85 108 67 5
private def z147 : Certificate := (decode 4096 (inflate 517 0xd27c70470a20c1433280100e14fb882a9752107ca07f1b37414aa574bc75ef479406e42152a98577143bc80ac1d908a98b022b0241f2c9ea00ae378b102107e82af60eaa57d7d0f3d45ca05f1b3741600613dcb67a8994054aa849ea3a502a612de52c5fe023f4aa7d41421194fc845f1b152ad97101fc6d7b0a5dcb67a8e94056b21b9089e36ed8516e465530b6e5d3c454a054ac15c6cac168120081083f4157b157bc9a7a8ad757d00dd8f9de553d4ec84571b80b08ef209e256422a560ae36cd85155093c4b488c0079e276422b8db3615590cc84471b46c555608940ac2b6003d3114c2652c604806ec1c2acd839021040840fe36152aa560e108ca7e422f8db76143b8a40584f7954f527211dc6f5c278dbb6145b919550b3c453099504600821c208705e420a552f2420c07ca80f2e9ea2e50378d93a0b015fcc40677a4ca03b213b4155b15bf83a50159095a0b6a56c7c6f202b0464259d5005f7147bd1e50139093a0aed8ac078a3b974f1152819c6e00859e23250238daa98437a1ca054c5c9004b72d9e222502a5608e367a859582d00401aa166531491600c07d0c1f2c9ea7e422f8dd4971210100e14fb91cf51b281bc6ced05fdace20278da7614db91cf1156a56c29372d9e254b0668586e4658922c006f7934f5372113c6ddb0a2dc8f30035bca650199099a1760334151b15560f636ac91200332123415eb155530daf2030996c006a6258ad22300013b0a6dc8e788c940ce3701560127891908f6376a7ac28b059c9005d723a622958358dacad416c9000d50b55c8cb16aac8096322)).1
private def s148 : State := .search 85 108 53 5
private def z148 : Certificate := (decode 4096 (inflate 631 0xf86f033e93e0a58e73a6121727cb8270552424741f963de21d95598e208b4fc29c3e21dc14589f9008e1650830de34238d07e4a809cb220a1019c18a8df87b5a0c3d4fc74c3030fc95162f948be58679699e285383ce0ac1cb59962689ba29a06178f23c9f4927cb18f2d63c6047079c181a9090bcc10857883d20662841f2102a870ca1c1a8ca16686024c202d1e4128e14a1858860a8081bf6143b8a41160368701c0f1401c55ef2c9e256420bd23006f1b2b414593c411de406d8d8ee3655456ac1b2813c6ced055532a0a4e858ee30b794aac15280aa152a5540b6e473c452b0671b2b1550637a38ac2b38409657f144d44859a250c24378e5ec14691a0dc792b1e4493e524f907d672ace320405063cf69ef1855c1dd9030bc65188fa103e58079181e30f78e4e58481818b2341d8f21fead081982107e82a763eb793b3615342c0fe1c1a8f2148f106040cbd0b1dc41ad05174f102599a204230520538e71b17c6c56eb8c3de4d3d4295caf1d3bcaa7a8a5609e36554549158036dc40fd055ec1d54ea828be36bd852ee1e552f4e817281bc6c9d05d709e3676859582b212b55d56003f42df7183bcfa501390d49c505374153b153bc8278952aa127a9d908ae376a56c28b059c901e788a940ce37603342c37232c2a9808d8aac4b0599a16016c78f98606368d0424a8713c41110338420a1081fc6dbb0a6dc526eab051be3873851260bec0403e553d43ade2cb9908be362b75c40ad342c0b61c1b8ca190f106ec1cd71b0531a0a2f8d8a9b50537417beb2822ac048383a760e17908295b4c41bde8f280dc842a5572c1d7b157bcaa7a8a55308ef2c9e229583b8dab204600298e3608de4f52f211bc6ea4d28297a0add8f9de553d455a9bb153bcb278952b076422b8daac1757560017b1f3bcaa7a93908ee3701611de593c4ec84571bd70ee36ad851550d3c4b6480b3c464a0471b553086f43940a98a5603d312a969a18daa55)).1
private def s149 : State := .search 85 108 41 5
private def z149 : Certificate := (decode 4096 (inflate 565 0x162dc18655a55338ab123f97e28f9993120c1d8f21c0f18449fe58a29b2557b073b8be0ada2fc1c10d381c05752107056243b4bc0c928f8597e2e8d79d596b03922b2be84254d91205890948f033097e5ad9830f2dc0a922de6207254d90622890548f0b6845d10378a856067bb8c115b99409407f10540fe406b85a4a0c214fd1c4f0a5458ff80539c1585091187e4c43859020c238d017540977d1cdf266bcb4af1445c1e02ac134682525484951ccf90580830837420477b2aa1d4f1449c555821870ac2b0c308420c2a6320e76db83ba206013c2fe30ec3fca554d682a04bf070506e07003ec6c22ab830f0af035927e14e38ba542f05575a0505f94c917f310d1ae0c0a00c483a67859f22e8ec82ee1217c885604e983b34bf0731a7e2870890801f0a0d418c9114519e0e15812a60e3d73c0c6ba2314451c678fb26066a89a5c1f1440eb608ab01876061e27c512303744242f304ccc1106f93ff00e0382ada06c6819161069840be1c0a92300c308374207b0e1ac38211e455fc164f9309e5cc78c28e2b6a7c40db10332422c064840d21c2a6132a88ab0006897061511e06aa56cf1062d3fcb155364bace0c2077c54e5120d7d80e8b85c88aee7939a17f18074485a2f851722e93c5beeb0e284e915d77409b97f0f3ac5d06ed81912229567c5093037642437f1ecabeec836a9fe5495c4f6dd5090b23e46c382a02123b8d05260819a1769a06404d916e3818a4bf2774418581fa181e14ad858360a8ad6cdd5808baa9212071bc60571f25c28f30b6cc1569f3fe04e608225c29730b4cc1529035240cd9c0da004d3054240d71032a423d834bde6004c38afa9030b7dc60ef29d70821c1b9093a0b6a4ec7d6f202b0464259a3161ea55)).1
private def s150 : State := .search 5035 6480 61 4
private def z150 : Certificate := (decode 4096 (inflate 492 0x39c20411a15c381c8f9321e20f081963805b9400847070483e580791c01eb074440cf14e60c1602aea62211f42de21e20148ca56009583ac20648a720617922453a0080152b02b382b01c8f2e43c43d9eb052ad77100583e4dcabfa6e20a881b220644a70860ae081c9195050623e868f9621e46878c10e0e0c07ca648b05840ff248840e2f9246110e2bea60c14150161a0e14818282b5c308700ad41530ce0c1a70b4652a5f940002d1946ef2008d83aa206c8819129c2182b8207246575e32998ca211f42de21e20148ca5644858387a32968ca341f4907cb00f10abab0490e0e4653919467ea448503c8c0f1801c1ea4ac184383f21052a986f793f7cadd955809470a48c140dca21c5602aea62148f1811c54470a70c140e078a491a5d78ca311f4347cb10f2343c6087070603e532456ddd00b081b420648841c2102887006446110c1541035040c81ee80184830b40c1501adbf8201f2c9ea0ad4bd83aa980ac9bb002b194423e868f9021e47ca21c1c1524575dd01a716438690e0946539edfd7f01c0f9483e4c079581e30f793e6031194403e85280bc842b603f42cf7183bc735c378d93a0aaa611de4058823001a0f9521e5c078a20e2a8385007afaa0603e820f964f53f2117c6ea4ab07ca02f212f4153b0aac85e426e82a76156027415db15560ae36acda000fd0b3dc60ef3e9404e4352560de364e85b6e28b794aa986b79fca02b21b015a0aac1640558035bc9a789990954c29b95cf12a62558086f2962984cb34)).1
private def s151 : State := .search 5605 7200 61 4
private def z151 : Certificate := (decode 4096 (inflate 519 0x861c168ca1d0f2e43c8cd17cd38b21c0a552b6788251c1c160f9572a02ada620d470a48c2c230578559070a911a6360423cbb94c38ffa8438291184c3056840d21033853a448443cb80f1441c1c2b004281e300383d498403838ab8a56154e5800423c61870780b5a0ae8ab30e146182c89eb07fc7e0550e1943823bb24420710ed238a0bf815438550e08c65231945fe8517b9117e80006440fd9a716438690e096ee04560190e2bea60c2c8305606b602ac1c43829194c46511fa80ab0610e104383f21056b87f1b2f416c06e82f7d65375604e328e47ca51f2623c4035194483e53246941427ed47d051f2a23cbb94c38382b79025cc1db1f38ca211f4347c810f23e510e0e0a823d20a07e530e3fea10c2d83055074604807040d41033042081081fc6c2b0030a060a8081bf6147b87c010f3d4bc846f1ba930cef2a9ea2958278d955150456005a3056440d1103d39621034be3020704565dd04638399211ebf586a329a8ca3bf5d96a6090f1821c57d4c1859060ac0d6c91580503cb40f1401c7def209ea0a02ac104383f212f415bb0780b09ef479404e422a55826501d908a960ed8aac604560032206168ca341f4907cb00f2303c600707ecb00490e0a46529194403e860f964f505245601e7a9f908be36dd850ee2901613de553d49c84771bd709e36ed8516e465542cf114c265491600241c29030b00c15fb157bc9a7a85911805f1b6ec28772b9ea2a51525827614db91cf114ab054a0571b2a98537234ae48023b974f1152819c6e00859e23250238daa98437a1ca054c5ac8043714582c95934)).1
private def s152 : State := .search 95 120 67 5
private def z152 : Certificate := (decode 4096 (inflate 524 0x6c7ce328847d0d1f2043c8f94438382a08b5988198f0f28c17d6168ca6a328907cff780788765560211c1ff224870e21c148ca623288fd41156007040cc10830420410e1fc6cbd05da00def479406e424e82bb6150030aee28779fca02b21ac876427682ab62aaa618de4065811804d0e0623e4e6182b420690819c21050840c21c029bb01e103094651c0f9483e4c079581e30f793ff00a078c00e2a03853ee473d46ca015246017a16bb8a1de93280ac8600611dc616f2994054ac159095a0aaa618de8fa456004430514438211948465172817c6cdd05fe01e7a8b940de364e858ee30b794c0558079e276422b8db3615590ac84671b46c5556089408e36ab0ae60005e82b762a77964f12b21abb00ad0b4dc506f43940a956089407a425543d312a958020023213d41554c26bc80cbdf164915600324203d19417a9830b20c1581034040cfd05ecac0690e0281e30038a80e14fb974f51b280549156004040cfd0b3dc60ef49940764357560127a93908ae36ad855642b2119c6d9b155583250238daac2baa01a0e0e40840be36bd852ee573d474a02baa02cf5132813c6ced0b2dc5202ac02cf1332111c6d1b15b523614eb91960b3224004e423b8dab6149b96cf12b00402362a37965312a560f484560ba92ac002d8dad62aac12c6d656a0b6a80241828fe365e85aee28779fca02b2181200dd0576c7d6f209e26643576019a161b8c35e52ab07ce82a854ae4802db8a2de832808c848d0bc9022503d8d954c26b91a56b2002d42d57232c5aa4480018de553c4f486a4b00948464ac801800a952c4010015312ac0d22)).1
private def s153 : State := .search 95 120 53 5
private def z153 : Certificate := (decode 4096 (inflate 504 0x1b5606240fca9af2b4bc3c93057440c1a07880341f2a43c8caaed8380bd4c185c011b0a70c140e078a5fdd70f70c15614b41c5756d0ab00e2b016002954c0a22ad7cab03b6006a38383c1f26e54055b4c44a3e7e8f9011e20168ca3779224ac1cd9081d438550e0cc65231947fe8717b9117e800168c1591034440f4e58840d2f8c081c115977407b3d62c8706a32928ca3bf5a4e288616c182a8206c081903dd980a465100fa183e593d4140584038fbde413d415fc17280dc842a5609c8454c132cd0b0138ca77da8fa0a3e54478804a328e07ca648acafa09c7072a420650e114383d194b4651bfa1843bb2f48284e328311c29c30b30c15a1034840ce14e9a1802d194683e920f9601e46078c00e0fa45805232988ca201f429405e420ad5a02067e859ee30778e5fc17281bc6c9d05d709e367682aa986b794b1604560198e0e648408a1deb0b465351944febb2d482876328211c28c30b50c1521037040ca1080141156006840c910838420510e18438211940c0900c081a02067e859ee30778e6adfb0a3dcb67a8994054aa615dcb67a8e94054aa879e22a502a612de52ca82300231941fa9830b60c1581036040c81eefe0140f1801c54070a7dcba7a8b9402a48c02f42cf7183bd26501d90c00c23b8c2de7f280ac86b21d9095a0aaa618de4065911800c078c3de85280bc84dd054ec2a44601bc6d3b0a6dcba788ab53b6145b96cf114ab064a0671b55822502c923001d2815c6ccd0b4dc8caa614dc506f29583d62ab180200f505560b156158118daa55)).1
private def s154 : State := .search 95 120 43 5
private def z154 : Certificate := (decode 4096 (inflate 827 0x5972331a5e926d890e96f033993e16f41fc6165120024e121bb7c08e31b06376240e65fccdf1422c0d6d090c13e566382ba2b0da819e611382fd340c3e9b27ce793ee3376027839de10218d0ea341c92a424a8a67c586d0e154e5693117bde064647c2db3d5eebeb617426c20711a10468331e4f479144f8b0aa72ace3204b5063be0d07057340c611a0289e30638aa8e14e185a860aa0e8ce0ac17cd1d60a82818e61c0423c50871541c1cff1b28420df1b0301e465e9400a72c152c1559031743809ca01c1dfd050a4652a9d838c21c2a7b41403600acd0b01d8ca1c0f10056f0aeb78b06232952b8de548788054aaf583a420670a7400c2418282ad40a567658070840b67a8110c140c0791954bf3a0483e580788054aa5d9d04a3292f6fea00658d8a21c188ca06b2188ca06c00a58411600221c7d070a20c14157f65c3c43057040d4103307ba006120c2d0305406b6fe0807cb27a82b52f60f600aa2bf6006040c81083f4157b0780b0def429406e42152a98577143bc80ac13908a98b600bc84dd054ec2ac04e82bb6145543cf12a8a558127a8e940a984b794b29602c595138a5f5fcb4e93642b860c25ad3c7e73047abe52af9005e5ce78c0ce0e0947ca672ade3201663f9506e16fcf403e305b83a8a061c8f2351f3f47cb10f2de520e0e0aa22dcfad81803e14cc8317b98b78c32e0e8c8184e328f07cfb78078c20e3e01829c2102d9ea0288ab0196e2a6b83a32067c8405a328150c15210356cf500e081954f71b01a0e14552e4a01bfa1843aa4fa829a29c8185c00c005efd190e67878c60ab08185a328dde16e5000076f2c1280783e4c878806232952a95caf2c43c8d0f1821c1c180f94c059505fc8e2f9ab7052efe00b00aa6eb0f60340f100d465120f94aadb710d38b2f8a081c0575210583e8e0f9521e20188ca5600798d8b21c348704b77224272907070ad80a108016b804ab054dd800443c610715552d6420fde21e2014f6c05d5050783e8e0f9321e56878c20e0e0a9230fd42185b060aa0e8e48e10828420610e01405860385007ae5530bee216a0a98a08b008c6523194583e8e0f9521e201580172740150c2d43057040dc10330420052461a0e144185a060a80d6c0586038f80e140182d4960fd851ee21ae17c6c54b015e91800e07ca41f2603cac0f187bc9f30188ca201f429405e4215b01fa167b8c1de39ae1bc6c9d0555308ef202c7ec00bd852ee573d474a02a55308ee573d474a054ac1dc6cad0b2b05ab2079e276422b8dda95b0a2c164aa831bd1c56159c1587a55)).1
private def s155 : State := .search 95 120 37 5
private def z155 : Certificate := (decode 4096 (inflate 567 0x206122c0fcb14f0fac8f53eee6b23e56039a86e14c99ab8e0e01210fe28468902a02c682870b7061c29e068c0fc2883174d29e0af4b40d53f2049c2e045ba0009b07f960160c624fc61c11211b7e40abc128e0a9884f65673104276241a65f8fc82d2fc81670b2a4187a1fa191e14c0a2856173858c1c5a47819db867a830358f0a684189113443be926f9615e20159a1588f272cc5d1443818bd3f27184185f1a11c682f254ac951c2f8b0aa6eab01ba606220fc9c6b057140d050333420f50814c3803342c04a608205c29330b34c1509035c40ca9eefe01c4f1831c7d470a70c2d4305507ce44601c438510e0fc84dd0576c1e02ac17c6c3d2806cf10258bf80cb7105cc840a62b51ba0a576bc9cca580b158550d560da1c1d908a96463a57296f4726c4800c55fca9f3c823c2e44f583971df05113be147a8ba4b529f84889bf26d0013def0dd4d1d3071e95e06492fc3cbd060729e146883172268803c7d770a26c140ce78a4e57531153de063357c29f1e2df8843f2a01c2cbb054340d350334d38530b9c15d0f16752fe5213818c0bf2a71c149f08068be4ce79199e28538aa4e1471c15190d842944d12ef8eb2e0e5a840861c2ebdc65231944fea70560701e148d829fa100c27ca98f2d23c518715f5207af342c0763c87fab420660841fa0a30870ba7a812f4a000ab4dc426ec04440c0ef78b30206ac9ea04bd2800154c71b2842004aa7d608ac15da0000a571bc7107070a95daf2c03c5107070a954eb1b14438211940d64211940d8014b19118039194603e820f9501e21ab6040d01033f416a4b07ec28f70f2a985770f2aa0995ae07ca07f1b2f41600859ea3650152c13a0aab0a9581b2809c8454b076c28ac2a580ae36ac2b430b6d5)).1
private def s156 : State := .search 3565 4608 47 4
private def z156 : Certificate := (decode 4096 (inflate 462 0xf5f4f3ee0c6d77c15b29f8a810ff2a4ad15cd0610d69b3037d427b2e28285d0336422560c095bc28c50623eb04f1558c0c997136c20451a054e57d3104381ff3e42c481ca3819db2e138289e34189824e4a8917d045f2c33c4037ed47ca688d0829d51f0b12f5ba486cf5d0db0812468411a0ac793d1e4513e2deb094652b463846c1ad78f9e6063c0fca96f0f42c14530e0dc653b194783e7c0f93a8206005951160f8cfabe4c17878a60a228704a328543c8d41030b4650a5f9407a328dde16e500150c1521032a95d6f16154e582a582ab2062e870110f102c420ae0383ac2d8fe8285a328dde1553b071643825ed553da0a02f530616552b8de2c2a9baac046383e9f4e5efd7ac2d1942954cf1b00a860a9081c00e71b3253943054840e02be90866328847c58717b80185c3050381e29ab0120e2bae054138a1182bc2d8b7908188f100d46513bc801f63632870477648840e21d577541591034440cf14e60c17f62b87b860ab0a5a0e2bab68558071580b0014aa60411560019438450e0f6ece108abaf242198ca3c1f4207c990f100c4652b980f4652d1946fe8610eabac1a1033853a006160c14156a02955052456009870a10c2c4305507472448841c21028870072450840c21c02d70821c02b5054c5016028206a081903dd004201e30f793d80fd05152b014c5b00821c1f9082954c27bc715602592a980dd83aa982652c058ad0c)).1
private def s157 : State := .search 4255 5472 71 4
private def z157 : Certificate := (decode 4096 (inflate 476 0x3b1e28e383a6206e8f9c899b071cc38530e0847901f81d438188fa1a3e41023cc6c391e4a479184fa193e41f50ac65188f8eb0e3ec38ac11560b880523c8827d091f2063cb58f1431c1c1fbc43c3e68560198e2a6385346165182b2297ea60c2e046128c1591034440cf14e60c1648ac11438450e0b6eca108abab0590e0d6ecc108cc04b7660846480360154dd6025870e61c188f2623c8f47c58757b8ca108f2e43c8e045c9d01c4f1449c7c270a78c2de3056c558470a08c14b1089a16e80006240cf9082e4206d0e134383bbb2c420697b9a20131037440ca90832420457c7040e046148c1511037840cb14e20c1648acf5fac35bb30422446150c15214b80b0d0707056b803df9baac0094818423c8f47d1d1f2a63cad8f1451c1c160f9372a6eadcca00d90813438757b8ca66328847c58490e0e4652b022b00c471511c29c30b30c15a15601c5648acf586a329a8ca3bf557583420690819c21002d5b8206608400afe0cfd6b804ab05411600231c28a30b48c1511037840cb14e20c166ec0d39621034870921c1cdded035194483e7fbc03c42aec341c55070a40f5eb2188ca23f57f07ca00a55402ac2baa00a86162182b8206a081983dd980e465180fa083e593d4140586038a80e14fb8840586f7904f50a55434f50a5605d5d6008de4f52f211bc6ea4b05ec7cef2a9ea2954c23bcb2788a560ee36ac80205772b9ea3a50152aa1e788a940a984ca56056422b058a98b02)).1
private def s158 : State := .search 4255 5472 47 4
private def z158 : Certificate := (decode 4096 (inflate 473 0x308da5c1f032237e4629e10be2809818fe34054bc51e71f59c29530b64c15f14b21c1cb1082d6f21881838942f03592fe3a79819f22698cd1960aac818fa1c0231c1caa90818391f2947c7154e08404e328523cb48f14552fe420723c5147076440d110380166500351c28a305f669e005e94000c908114381e0f94c05cd05008860aab0ac30bcbe760537a7582a7206b48186e329c47c71c71571c1c54af03c405d0e0dc650e479711e1f002cca002098281c8f1451c1d11034440e48ada62104f2e63c51c7070523e544787b8617b42bc75c71f71c2963050311e282383ac2070458362064ca73860ab081d5d560e47c5bd6168ca1644800b46513bc801802b462b0285f2a53cbbeaf881ae3fa8f94aa9e108084791e8f8e98e2a6383c00b7280006e328947c71471551c1e48ac9e20109034240cb94e28c159103f5faf48afafa104f1871c55c70a58c1408478c30e0eb081c11582e870da1c13ddfb3d60a922b04d0e0eeecb1081a5ef3015dd9621034bde48022182b8207ab05511580763cbbebf82a95d070a04c14b9082e7bab20383804e3056c40c750e1d438152463414e50829420637c4c40ce9080cc6533ed922ac571029420a50810c387d0e0beeca908114381e0f94c11612101b8e2ae3852c6163182ba296c3852860b04560da1c1d8ca76328c47c58690e094652b2230946165182a2297ea60c2f55ec1e5f1c103912150f100a7b602c00603e536a154e59f22)).1
private def s159 : State := .search 4715 6048 67 4
private def z159 : Certificate := (decode 4096 (inflate 561 0x23870f61c1a8f24a3c8e27c585d0e0dc650e479711e1f3438c6c8d0816c385b0e09479391e4513e2c368704e328523c8c8f0f9a15dcf274cc146b0e0e479291e4613e864f967d42b194623e3ac38fb0e2b397a4142d1e41a4e1489858260af881ae2066ca70460af0818b21c2a9cb00430e0bc652f1944a3e7e8f9011e20168ca377934300ea1c2a8706632918ca3ff438bdea8c908f5fac2dbb2842355a72c420697c6040e48c3f508705004381e2015b000954c19c1600aa78a14e3e9385126168982be2aca3851460becf64e0cd1b0cc790aa78829206628410a102e870ba1c13ddfb3d60a9cb120a128f208270a78c2ce3056c40d31032a538c3056840e705802b1e28638fa8e145185a460a88a5fa9830b9a180650e114383d194b4651bfa1843b48c361c29430b50c15214bfd8341f4907cb00f100ac00c2c182a83a3590c4650360029582b343008e1c0d27c9d13054240df10336420d9081d5f1e1032c70270580e47906e3851c616b182ba206e8819929ca182a4207382c0198f1851c55470a48c2c230578559070a9a20111037840cb108fc892f924560b21c128ca4a328efd48908879701e288383856008503c600707a9308070715714add9560041305134383b194ac65188fa1a3e588788073db37580291f2a23cbb94c38ffa8438281180690e1243839194e46519fad51c21028870c21c108ca07246084182103f8d856c07e82af60f6a4ec1d54c132c0900118ca2c1f4707ca90f2b43c6107070aed006838fa0e148185a060a80f9c00c28182a020680819ba0b0030806167b8a1de4055308ee303794ac0ca659120031194846517281bc6cad05d5af614db91cf114ab054a0471befb2ea4ac01b5e3a2a613296302)).1
private def s160 : State := .search 4715 6048 53 4
private def z160 : Certificate := (decode 4096 (inflate 465 0x1d47cad07053f420530e1b43804138a84e0e3687549a1080613e5427879c61671ebc00ef1b0e479007c840da1c0947cfd1f27813d60e25870523c988f2209f161d5ee328423cac8f23811a63629870423c908f22d1f1615438331943a1e47023082616f182b62ac23850460a58847f0d908135f11103d3856448723c403d194583e39246002c1f26e56ac150d5607a3c801f4387d7b2ab420639870523c8413cac4f103642244bd838a61c188f21d8f2efafe244575bc9cd30b54c15295671c28e305fc7e01504594842d1e4b479124f9f93e40278806e328947c71471551c1e6eb89080ca70a64c2d93056240d09033e538a3056440c450ef58aa6eec828209f4247c818f2d63c50c70707ef10f0f811582f1944a3e7e8f9011e20168ca3779b40ec653b194623e2c348704bdb24583220644a70860ae081c9186c38383b7900300140f14bf806188164c14c508317b98f2d63c8e0060be29206628407e32978ca04630bda2de40a7880623c8827c71c71f31c1f48afa620da71569c29530b14c15494b71c2963053a420a9c08115c2f1d69c29530b14c15c9035240c854e18c15d10319438457b9a3e60e0927c804f2d13c50271f71c28e3050311e282383ac20739601f2105c8409a1c26bdeecb1081a5ee048463c61471551c292305037288715922b0550e1943823bb24420710eabaac108f9621e201cf6ead614b41c2b240140c2eb205a318daa55)).1
private def s161 : State := .search 4945 6336 67 4
private def z161 : Certificate := (decode 4096 (inflate 517 0x174c1569036a40ce50829420637c4c40ce9c08ca67db37558ce28b38396a1025870961c148f2623c8827c58757b8ca188f2b23c8e70e9838ae1c0b27c9d93056240d09033e420b9081b5f11103d385a32959c15808a788312067c8417210368709a1c1ddde9c590e054e5802e8704e3293f6a3e528f9511e20128ca381f2982715230b48c15e1037840cd14e40c2f681e8ca2c1f3e07ca90f100ae4bf248840e2f9fb076f00f10a92c181d1b0014ac159a15814cf8eb4e0e4a840a61c31870423c9f8ca2d1f1619438231942a1e47382c50006d383a5206108f23d1f4747c998f2b63c6147070583e4dca9cab0144f93bc60ad881a620674841521032be3420648844e0c013f6a3e528f9511e56478a30e0e0ade408ac0361c55870a50c2d43057052e48b06840c910838420510e00e6039194a46519facc062328807c9ec07e828a9580a654138a69829ca100f47c818f2d63c50c71f51c28a3050372bd5382b0184f106c40ff074840aa1c32870477648840e21c2a9bac01c8f9311e5a478c30e3ec3852860a0603c8ff80b07d1c1f2a43caf94838385730128ca381f2907c980f10cc05232948ca201f27802100f183bc7154c23bc80b0658115800b8f9c65188fa1a3e588791a1e3043838301f299bb00450e0b4652d194483e920f9601e21a45601c0f2e03c50071f7bcaa7a858018403056ec54ef209e254aa849ea196f1d152b0471b2b6d00058840d21c248707232948ca3e5005d50201f479404e425682996b21d908ce368d8aaac11281ec6d5615801800b3c4cc845b1bb52d61458655a82d02)).1
private def s162 : State := .search 4945 6336 53 4
private def z162 : Certificate := (decode 4096 (inflate 525 0x398d0b2340b47c587d0e1f5ecaad0818523c988f204e30b38c2e0070be0c61c108f2158f23fac099b075a40c954e78c157103134384d0e02c08eb1b0b479351e4493e7e4f9309e201b8ca251f1c51c7c470a9a3160e148f2523c8827d091f20fa866328847c758715822ac104f9031e46c78a18e0e0847cb10f0f81184e30b58c15315661c28c30581185a3055452d870a50c1648b06455bd42182c91800907cb00f2380202a26031420c5c039438022982a920631870861c0331c7cc715922ce420b27c58630e084790ac791fd604566bcb14f2e53c60a7070413e58c787ac616b1ebc08b33a0219e30d38ab4e142985b260aa4ab18e1431829521054e04d0fd1b02a9e28538a94e144985a260a84ab28e145182fb3d9383346c069385126168982be206b8819b29c9182a22062c870aa6eb00bc65371944a3e7e8f9011e20168ca377902308c60aa881aa20644a70860ae081c91560a47d051f2a23c4025194703e53246108e1461c101e2901560b2f8a081eac06038aeb81544580014903314203f194fc65023185c08c71b0f4792d1e4693e2c218707e328663cb7eb377941599034640cb508354204b7c7c40cb90809c653b19414dd712100ba60ad481a5206728414a1021be2620674840663299f6cdd563388232061a8f2389f2927c984f2b13c51c7070523e4c4787b8616e185ce0b540002920642841f2102e870da1c13dde9c590e054dd601b8ca4e328e47ca51f2623c4025194703e5324558391f2623cac8f1861c1c1dbc91184230b08c15614b41c2a446130c15a15601c575690ab00e2b016002954c1a318daa55)).1
private def s163 : State := .search 5405 6912 61 4
private def z163 : Certificate := (decode 4096 (inflate 558 0x14cf9519e56678a34e3e53850a60a0763c51c7074c40dd1f39a159cf276cc14470e0b479351e4713e7e4f9309e201b8ca391f1c51c7c470a9c1594f272cc145b0e0d479251e4513e824f9509e201df6a3e3a238a88e154664c1c570e0793e4ec982b1206c4819f2105c840daf8c881e9c2d194ace0ac0653c4189033e420f9081b4384d0e0eeef4e2c8702a72c017438371949fb51f2947ca88f10094651c0f94c138a9185a460af081bc20668a720617b40f465160f9f03e54878805725f9fc8e2f9fb076f00f10a92c141ad55300aa8a9cac01acf9019e1ee9828961c148f2623c8827d091f26fa866328847c718715a22ea620e67c98cf0f34c14530e0c479211e45a3e8e8f957d423194783e39445602c9f1d49c1cf908174386d0e0ec653b194623e2c348704bdb39580c61c0663c50c71f51c28a30b48c15114bf53061738401d210328708a1c1e8ca5a328dfd6938a6185a860ae081a82067e82d5d868385006167b8a1de41602f42d77145bc80aa612dc5160b29bb00cd081ec38124f938260ab881ae207f8fc0aaf8b081fe455395580d27074240c37194723e7e8f9311e5a478c30e0e0ede4e10271828eaf7194cc651e0fa16f10f100ac08ac0148c15e1035840c910828420410e02ea8180fa14a027213b4159b15bf82650199091a0b6a46c7daf2958c08c0298703d1f2718c1551035440fd9ec165f101039cb01b1f38ca311f4347cb10f2343c6107070aff008478a30e2bea00c2df7183bc7248b00dc849d0556c546f20b019a0af58aab05b1b56408c00a47c9dc3057040d41033f42d77185bc83680100c15bb1f5bc9a789190e6004d79f4e82a581932b56035bcaa789e9086600601cc6d590030054c302)).1
private def s164 : State := .search 6095 7776 59 4
private def z164 : Certificate := (decode 4096 (inflate 571 0x9670a4cc2c33055a40da90325539e3055c40c4d0e134380b382cd00067383ab206168f2349f4927c804f2d13c5027070723e404787a46161182d115f7640ae60aec8188e1c0453c51271f09c28130b78c15715611c282305d3c31230727420670e0593e4ec982b120684819f2105c840daf88881e9c2d194ad18b0168f21c4f104240cb908364204d0e1d5ef77f9125ee706031420168f9531e5c478a28e3e238504704078a4dd580351c29230b48c15e1037840c91080141181f938420410e17c6c9d05d5bf614bb974f11928152ac1d2815c6caa610dc8d2b342c02d9f2a73c3d33051ac38391e4a479184fa193e59f50ac65188f8eb0e3ec38ad115d7643b9e1ed982b32062d870144f1809c54270a78c2ce3054c52c470a70c1618605640c8d080d47906138502616f182b6206d8819d29ce182ac2d944603520629870158f1831c54c70a28c2ca30544559070a9c180850804a3e58479191e30238a88e1461c14d100548408a1deb0e465291947ca00baa0403e8f2809c84ad0532d643b2119c6d1b155582250192b7678ad9829ea1035870289f2778c15b1034c40ce9082a420657c5040e8c5816c38251e4309e20b881fe0e90815438650e08eee70560309e1e71828ea1c118ca5a328e07d041f2c9ea0a08ab0118e0e58840a21c308705e424e82ab62b245600def2a9ea5642238dbd62bab0b484d50b2b69160128f2289f1d71c1ce90815438450e0d46539194403e4f342b0158f0f18c14490e084653f2113c6ddb072cc08c1a707ca027212b4151b1f6bca7f60066c28d72da622b5c054ae60066383b2206108ca3650278d99a161b8a491560341c1c9d0566c546f1dabac0173a09486b20ad581e78832bcb2be95ac80517232b057be0a629582b22)).1
private def s165 : State := .search 115 144 47 5
private def z165 : Certificate := (decode 4096 (inflate 822 0x1e8f8e24e3e1383a1206aa58eecd5081cc38184fa093e2cb881ae2072455b6e20f4a5a4e1489829f2107c840118f238116e74118f27a3c8b27c58630e084790ac796fd668658d8319f2c53c8d4f1829c54a70a64e098f1831c1dd103545b26eb79880da70a54c2c53057240d49033153863057440c650e195ee685633c584b0e0a479311e4413e848f907d433194423e3ac38acdf8af1859c60ad881a620654a71860ad081c08ac138ca391f2947c988f100d465120f94c9160a881aa20644a70860ae081c9158228707b76708455d84c38382b7900300180f23b005618800229e309383b1206848182d1f3e47ca608c6ebc79331e4793e8e4f9329e20108f23d1f1d31c7cc7079c2160e198f23c9f4727c994f2b53c61270705a3e4cc787b46165182ce0ac679539e208c8196a106a840961c39870623c80364204d0e0523e828f904e0f51b0733e38338392a1039870a61c108f2423c8b47c58550e0cc650e879721e47463016a100a27c984f2b13c51c71571c2863050211e30c383ce5580209c28e30b58c1531037440ca94e30c1521039a15806a38aa8e1491858460af0ab20e15024211e30c38ab0e14a1828180f23912150f2343c6087070603e5301560921c1cdde48e108016b8025530d18ced52aa05d4c005b3e7ccf8e8ce14e98292a100827cb18f2363c60c71531c29a382e57aa18612cc14f5081ac38144f939c60ad881a62065484152103cbe4e5560653c6127074240c371944a3e7e8f9311e5dca21c1c2b342b0104f0f58c14450e09465291947ca05f1b3b41608ac0723e4e41828ccf72d9ea2a50338ded002db8c0de853a066ac39212b765805a840723c8c27c71c707d38e21c288707e426e82bb615342c0a61c108f21bea9081902105e82a762ab78ef65603a870381f276dc506f429d03248ac05ca00f4c46ce84b1b80ab00697901550b22403e2066c8404a32833bc827891908b63704580a21c0994016988e9d55d808d8394a0b01600a98b00300fe36338d84a43525580caf16655a82a8abf80085055530956054ae480ca787a260af8818ea1c0503c61ef3e94076426682cdd820982ae207eb03cf5132815c6c8d0b75c8e0460fc85e420f9d06a424a85c89025b882561500401550b22402e207a7084650637905313521d22c05f1b11c6c3921a92ac045793d8014cabf805b70f35c418b1580b014b07b50b202c00dcc4aa8a5816730003f415db076ac1cc50b91204570f05c52d4368daac2bdf14c6c5d1bac814c56a0c966c00273c7156054a9580a952c0ac2b22)).1
private def s166 : State := .search 115 144 29 5
private def z166 : Certificate := (decode 4096 (inflate 723 0x3657f2a21c2c2b056440c5b1b801707cec2227f6ad7852b676cb8a9cea0278a20e2a2b3fc98cd3643a6a6c9839c1aa4de8284d7706251be0af20fc542d120d19f05847f6794f15822b2be83100fe0efcd19f3d2f581a66121467caca7057a5612d032ec2055375666518407fc987936422a60c0c2bc2899063cc4d1a478f9860660b89e610288d056706c8d84503364a8066c8724c184da654c0c300f8c16e2a1b85396162582af2ace385518d11b1be59ab090cef44106052be401791b9e28338f94e1489828190f239c1581e67852a39b304122e14d9858660aa481a12064ca710617382b0146f0f02c14630e09c652b194583e920f9301e20159a180b5080523e4c8795a1e1ec185a02063f908140f14564f50137600a21c0907cb00f2337c6c717b6ec1c140f94ab6788030420aa5c9400054ab0149156000180e2aaa58c8425bb802d60e90819c21002bf82bf50040154c3921a438490e0e6ee02ca829c2103087006008603c42b2012aa16b20a07c980f10802100f10ac809595903cf504aa602b3be2b0a989550d581f5b0390fcb04f23e535e3aa794eade10931c206d0e0f83e83bc1b4d91c2d89021e3121721e0752574f54eeab50ea36f18510e28aa5894e5a483fc3d843f882307f2a4dc2d150616a7e7ea7851628a6d82a1a06228d0aa72c48598e305d3fcb0abd4eda6a121e47c8d870560424771a0a4c1006e840ce1c0927ca688e8829f954c203ca9be762aa42623a43c0c821f95b6e0a5e89a37c0daf9c79124fa093e4cc79711e30c38380847075840ed42b0ac31f727050fe5c99e413e30c181aba06308d07a3c84fa8da1c2687014aaa08186e328723cb88f0f2a95def1c71c2863053a420a9c02a95cef16fc0ea1c0c47d051f20801ee360351c28a30532423d9575cc840054840ca1c0f07d081f29fd800697b31579aedd4bb54ac160d1466c877dc2dc5fe982215f4317c7027072e420d9082b08e0e178ca5e32812a95c07070138e14b1829d21074e0400b5280613e2c2687076328523cb48f14922fa42108f203f03a870311f4347c82445b9d0209f2cfa856328c47c70471f61c5648ab05a3e2c2a87046328743c8e44600211e30c383ac20724600381f2962d44e5077d2ac7b00)).1
private def s167 : State := .search 4495 5760 67 4
private def z167 : Certificate := (decode 4096 (inflate 552 0x27420570e19c383d1e4b4791a4f8b0861c1f8ca198f2dface55d7745b3e4e5982b32068c8196a106a84096f8f88197210138ca4e32829caada7102f4203b1e41b4e14a9858a60ae481a920662a70c60ae8818ca1c32bdd18c046840349f2c13c8c4f1809c54270a78e088f1811c1de1037840e88c014c38211e4fc65168f9f23e55f508c65160f8e4dd580663cad8f1851c55470a48c140c878c20e2b0461a8e1491858460af0ab20e15aaf67b0797c7040f5458840d2f88081c055834be40580152b02a72c17cc149d080433e40a796a9e28538fa4e1489828198f1431c1d51036440e8c58a000d67074640c251e4713e524f9509e56278a38e0e0a47c988f0f70c2dc30ba31602d1e4124e1489858260ab881ae2064ca70460af0b64dd56004240cb908364204d0e1d5ef77f9125ee68807440d510332423d83cbe3020724558211f2c43c8d0f1821c1c1501560b21c2c8704b7701560921c188ca06b2108ca0954c0564d0ac0259c1de9030e479144fa093e58c79731e3063838311f2a23c3cc30ba3180d5080613e54279731e30638f98e14d18281f94c383ce5580271c29630b18c15d1035440cc94e50c15c1039bac02b194cc65108fa16f10f100ac890fca61c7fd441ebc010c8795a1e300383d4958208705e42152b06e42152c0b26ec00c47904e3852c6163182aa206a8819129c2182996685600b460aa881b2207ecd38d21c0181180590e1a4383119484651b28054058603851ee5b3d454a02a55308ee5d3c464a054ac19c6cac32922b000a881fb34e24870e21c108ca0a48ac0301e5d3d44ca0771b3342e00849ea2a50238dd808d0b75c8cb1fb000ee36cd853ae465543d3114c2655a82d02)).1
private def s168 : State := .search 4495 5760 53 4
private def z168 : Certificate := (decode 4096 (inflate 590 0x2ad858560a1f47c58e50839420311e4a954d90e0593e7c4f8b29206c4818861d576842000d48192a10148f2523c8178c2ce305822d6420867c58730e0a47908279589e206c844d16b0733420470e1ec38351e4010a103e870351f3e47c5a6eadafa0169035a40c950839420537c6c40c99c08ca5632859a160950814c38530e0847901f815438188fa1a3e41022b0623c988f23d1f161d5ee328423cb90f2381185e3055c558470a08c174f02437d433194423e38c38ac91600361c28c305912002d512c04a3c8713c3caa6a87008670a74c14d508254200c279689e1f222b9de38b3838349f2a53c3c930b24c143f194bfb608afa62399f2633c40251e4713e3a138a84e0e2e870da1dd957531067385366165982a3206f48196a9c8982a12062e870da1c029cbf3af1e4633e86cf9029e5aa78a14e0e0f47c818f0f18c2da305154dd56b38807a3c8d27cf89f2c13c8c4f1809c1c128f9611e1e9185a460b39560144f2d13c50271f71c2963050311e282383ac2073761b8e147185ac60a98a588e146182ff0d908fc0eaf8f08196381aa3a420557c5840c9108abab0657c6840c91089120025194703e537f00c31000b27c994f0f64c2d9305084793fed8239a0a76841da1033be2520672840623c908f204e30b58c2e68599d04e3c8a67d059f2a33c40391e4513e38138fb8e0e26870aa6ed2828399f2633caccf1869c55a70a14c1408278a38e0ed881a63e7386cc1cdd080633e58a791a9e30538a94e1449c131e286383ba206a8b64e56b31009a60a9481b9206528418a103ebe3a206548404632918ca5668560184e2a13851c6167182a629623853860b3442b1e30638a98e14d1c121e31ea812118f2e23c5147070583e4dca922b0550e08eec91081c43aaeb04452fd4c185e600070845496015a318daa55)).1
private def s169 : State := .search 5365 6840 59 4
private def z169 : Certificate := (decode 4096 (inflate 528 0xd495040b853e6167982a7206ec8199a9c2982b920631870c61c0271c7cc71586b920a1692a385f1c05c1c9d0815c38670e08c793d1e4693e2c218707e328663cb7eb5168c1de5031c46831254339e20cc8191a107a840d61c25870723c802e4206d0e0523e868f90430b0288d07e3c8473c4119032d420b50812c38730e0a47901f819438160f94d11580967c70670735420730e14c38311e4fc651c8f8b0c2f7342b0154f107240c85082e420550e1143835bb9bb004d0e0f46535ed07d0f793d42c88c03f8db7614db96cf1156a56c28372ea6254b07a859626eab010ae0e928194610178f20d670a4cc2c33055a40da90325539e3055c40c4d0e134380b0c2ba1e3a4b83b0a067e8404e3c8219c28d30b54c1529037240cc54e28c15e1030cc30c0828197a101d8f20da70a54c2c53057240d490321538c3054840e8c560299e1ee9828e61c188f27fda8fa0a3e4c8788765560329c1cf90815438450e0946539194403e4ffc02f29071501c29772b9ea2a515758076426682bd62aaa61b5e406132cd100c2818de1c1d8f210cf104a40cc5082e420550e1143835bb9cab0271e4633e38d38398a1026870aa1c168ca4a328cfd4e580b4818861c06e520e2a03852ee573d464a348ac0423e4e0182b763eb7934f12321d5016788f9d0b63700300b249c54cc15e90314c380e878c20e2a83853ee5b3d474a02b022b01d8f0f30c145f1b3b42cb7186bc9a048140c14571b3d42cd71480ab006578e8a95605cc00d47077040c3b2111c6deb076549180dd839ea0ad58a95e530160031a505b5405580135c418b15d7014c56a058a98b22)).1
private def s170 : State := .search 5365 6840 47 4
private def z170 : Certificate := (decode 4096 (inflate 525 0x518400c671519c1d69031adee00f0818ee1c2b8700da71f69c1da9031cc3aaeab20c14411a002b206668407a3c968f205930b64c14c508154ddf50530c207f0e17c38371e4011a102d870249f4927c598903425b26eab25c3d0b0b02c1579036e40c9d4e34c15a9031cc38730e0104e3ee3854e0ac178b0fe1c1b8f24e3c8a67ca59f2a33c40391e4513e38138fb8e0e36870aa72acbba050b051bc383b1e4ac7910cfa113e40a7880623c8827c71c71f31c1c5544580319f2a33cb94f1829c54a70a64e098f1831c1dd103745b272c025420e50814c38630e0feece90815438108fa1a3e5304558309f2a13cb98f1471c1c188f9511e1ee185ff0f9082e4206d7c6440fd8168ca57681b8ca251f16f585a328591185a30503f298707922c007ea10c1602ac02d44c01492a205f1615c38331e43a9e46a7881ca1072840623c8a9baad571845c290b0b02c15795619c2833052d420d5ee13c8c4f0f04c2e70564bc9d4b05184683f1e4bc7912cfa4b3e40678806a3c8927c71271f09c1c5d0e1743855447a414b3080a49504f3850e6163982ab206cc819ea9c4982b12063e870fa1c0231c561ac4829a6101892a0ce70a6cc2cb3056640d19032d53913054240c5d0e17438050d7c41431254339e20cc8191a107a840d61c25870723c802e4206d0e0723e7e8f8e511560359c1cf5081ac386b0e0e479291e4613e2c2687076328423cbb9544600961c1c8f2523c8827d091f20fa85a3289de4d0c03e870ba1c138ca56328bfd55d560e47cb10f23e520e0f52558341f4907c980f10c9102102f8d8a958378d8a96059a3161ea55)).1
private def s171 : State := .search 5945 7560 53 4
private def z171 : Certificate := (decode 4096 (inflate 534 0x1e5030a495102fa133e40e796b9e30b38382c9f2653c3d930b24c143f194ffb61ae482996101a92a0c170a7cc2cf3054e40dd9032b53853057240c630e18c3804e38f98e2b0d57dd904ab83aca0649840424a8239c28b30b2cc1519037a40cd54e44c15f1031d438550e0543579310f4950e178c02e0ebcf9c7910cfa113e4ca796a9e3093838211f2043c3e188245c280b052742010cf9629e46a78a14e3e93853c60a04e520e2b44602720633870194f1871c7cc70a48c2dc3054874668603d4201a8f9511e46878c20e3e03853ee21045600bd48185bee28779fca0332191180571b46c28d7232aa16988a634e0b01d92a564a854bc6117074140c271e4533e82cf9629e46a78c14e0e0d47c808f0f30c15950d684142d254d4950c178c3ce0eec8187a3c8927ca49f2663cb88f1861c1c1539558285f1c79c28730533420168f9011e56478a10e2a83850060a2a9bac0dd081dc38164f939460ab081a420660841fa0add83cdd580e27c744707204206f1b76c29372b9e2564460384201d280cc84f50532e60026b8a15e52aa60ff0122f9f8be3af3852e60a56840289f2663cb88f1861c7fd441ebce0c205829ba102b870389f2708c1521035040cfd0b3dc616f209a181d903334202f19417a9030b7dc50ef3f940664334307e03919411de4d3c48c8433aa0bc8411280d484950bc901ebe8a5582a48ac0239e1ec982ba206388701e788c940f63632822c0b908f58201f274dc51af3e9d057541790846420e9d056008115c435c0532e481a0f964f50d3c4115e41224086e1ecb884058085851550b590135e3a178e6b817400a9620080158ac2b22)).1
private def s172 : State := .search 5945 7560 43 4
private def z172 : Certificate := (decode 4096 (inflate 574 0x49981ab0d5cc53c404f0e1dc3804338fb4e0eb481896f7222e03e4e7982a72062b870ae1c0369c55a7074a40c730eecace42050bcb42f1879c1c18cf9519e1e69859a60a1c8f2523c8413c8e70798d8e2341892a624a8f67d1d9f2a73c403d1e4593e38538fa4e0e21870861c0a9caade7105140c83083f4206f0e1bc383b1e4016a1025870389f2927c59f1037c40e8c5733c58a30805b3e54e795b9e28b38f8ce14e9c109e301383be206f8fea3e53445766502058289ef71e4cc7910cfa113e4ca7880423c8f47c74c71f31c1c5544580319f2c53c8d4f1829c54a70a24e098f1431c1dd103545b272c039420e50818c38430e0feeca90819438108fa103e5304558309f2c63cb98f1831c1c188f9511e20ca8230dc71571c2963050211e28c383c118463853460a04e520e2bfb0523e2c38bdc0100108ca57bf64403f206378709e1c0319c5467077a40c6b7bda00e0e388d0a2341892a00ed0815c3810cfa113e2c9481a520629bdce0f31b34c20930814468611a0fc7900568408e1c0b27d1c9f167240d490318c3855395c4840a978828a0641841fa10378709e1c1d8f200b50812c38144f9493e2cf881be2070c2d5000e9787b160a3f8706e3c938f2399f2967ca8cf100e479144f8e04e3ee3838da1c2aa22adc71415c294b0528c2016cf9539e5c678c0ce3e33853a704278c04e0ef881ae3fa8f94c356d310285e1e79828ae1c118f2463c8b27cf89f2a53c403f1945a3e38638fa8e0f0c2c04e3c8219c28d30b54c1529037240ca54e18c155103164383346401aa1039870a61c188f2423c8b47c58490e0a4652b022b00827076731e30238a88e14218282bf60c47c990f2b43c600707a92ac1c0f9483e593d415fc1f2809c842a560ec8454c5a31587a55)).1
private def s173 : State := .search 6235 7920 47 4
private def z173 : Certificate := (decode 4096 (inflate 714 0x5f0e0dc790a679199e207a8416a101a8f21c4f239a1586f165940c930838c20611a104682f1e4019a10238702c9f3e27c5949035240c430e15511b90509495142fa08be58e79739e3073838219f2053c3c530b14c14311e484790b462b19e4e5582bca06248d0102f1479c7ce70a6cc2cb3056652ca70a24c148508214200cc796b1e470c2b31e2cf281926101892a0ce70a6cc2cb3054640d19032d53913054240c5d0e17438055e11c41650338c202125411ce145985a660af481ad2066aa70260af88189a1c3a8702a1ab01fc3812cf938660ab481b52064a841ca1029be3c20648840aa72c05640c2d1e4493e7e4f9309e5cc78c28e0e0cde4d0b00713c60c71f51c29c30b30c15c1ad922b008879181e30f7a3ca03b21a92b07f1b2742db70f4a9550b3c4cc8454b07ac559544600564a8857c70970720c205f0e1bc383b1e4ec7918cf8b0961c1c8f2184f2b13c40d90836422a25da6818af1465c1dc5030bc791acfa4b3e40679699e30d3838289f2613c3de30b38f5e1859a680c571515c1d250330c202f1e412ce141985ba60ab481b520662a72860ae081c30b069840624a8f67c7567073d420730e18c3827194ac651ffa154e5820582b72062b870114f1471c54c70a08c2cc3057074670812cc14a5080783e58079181e30f79f4a03b21d22ac06a383942102f8db76145b96cf11524600ee364685bae1e95ac80d2f2962cd0b00957c98af2e4bc3d8b056140c6f0e0319e28338ab4e148985bc60ae8ab00e150c7dc5925035140c7f0e09c790ea7883a207a7fc8a21c208706e42159a15821254239e30d383a62061c8ca3e502f8d9da165b8a411560733c6027074440c3f2113c6ddb0a0dcba989581204c3052f414471b3542c5723cc01678822bc76a4ac00a54b1fc050be822f8e9ce14d98290a100dde01e56078c1de9328038de5337582f206238707e328543c417b0a6dc8e788f9d06604560513e584787b060a3b8d91a16eb87a57680603c3cb7106ac1d95ab16c6c312180201590240292062c8704232859e208af1dd230483056ec1d1b072941648b016c6c531ba9301f30a2aa16006007cf11f3a074e80b920a4842f31b0055156a08484196a2cf7cb302)).1
private def s174 : State := .search 145 180 37 5
private def z174 : Certificate := (decode 4096 (inflate 889 0xc58a056065b1f3b02d6045c747b031fc68431a0493e3ad38ab4e0e94818e61d527242006538f94e0ee481d4956a1828319f2c53c3cd30b54c14291e4c479082791c093b0701b4e14a9829ca1072840104f2e63c5208ac9e205b30b2cc15994b29c2893053142085080331e5ac791cd0bd3a00966169982bd206f4819aa9c0982be20636870da1c029cb0da70a34c2d530572559c70a58c17f0748402a6ec329c54a70a24e098f1831c1dd103545b208b05240cc54e18c15d16c870caf7b40847901f815438188fa1a3e41b4001521032870211f4207ca7f6001a5ecc4aaaf39dba8c0bc28d91f1ccc9b23f878120c1c92a663c803d420b5080d4790e2791c00d90e0299e1e1985ba60a128f24a3c8513c5248af9ea09670a4cc14f5082d4200e279709e1e8982c11593d413ce14398281d4f1829c1d2903727989f4327c726eaea6215cf1439c7d670a2cc140ca78c24e0ec481b12060b47d1d1f299bab6be813cc1539037640ccd08234207b7c5240c85080fc652f1940ce0b7400086616e982b5206d4819ca9c7182b62063a870ea1c0a9bac1a90325420e50818df1b103267023299f6c115839870a61c188f203f03a870311f4147c83f842840faf8e88199210118ca7a3295d51729c5182b2207ebf5e91800c47cb10f0f30c2e44800e4652a8a55578cedd57da86a9f94b14ced87aa002f25472be52af8e32e14c582906100967c80cf2d33c61a71569c291382e57aa18608d8da341592a464a844bc5117075e7ce3c8867d1c9f2613c8d8f1851c1c180f94d117e7d6c06a4a9c92a1dcf1839c1de9030ec65160fa483e4c079581e30778e4e5840b83b72065a8404e328241c29f72d9ea3a50338dcd0c0ac8198a101e8ca0def2a9ea5642238dbd62b04580d21c0b94012788d9d0963724602b60e4a82c05802a6141156007940c930838c203f1e44b3e3813839621028870821c1b9093a0aad8ace5603f870be1c0827c988f0f40c14571b3d42cd714822b0530e0583e4c078796e20d583b2a48b0384205f1b11c6c3921abab01f3a054e8156a1f46caa61d50359f4227c74470a60c14dd0516c6c950b811846305304204f1b1ec6c2921d50be3656829aa0b57603960ef98558037312aa2a02ac02cf50f4c474e81f400ac0104579357d0d774ad80373115316c0089d06e6215ef8c965c53296248ac00186103d870c61c0d07ca80f0f2dc412b0765411580d07ca41f1c5bc829886afa1644879e212988c9d02e815256052423e8dd4980e98515aaec020420dd052d415cb077cc2a4487a6216be8fa002b5c10908da3759018aea4ac0257d0f99452ac0b99452b054ac0298960b2d580d2f419d036801598c00c2738794e28aa6084e4658bf8042714582c9596002dd914ca629582b22)).1
private def s175 : State := .search 5735 7296 53 4
private def z175 : Certificate := (decode 4096 (inflate 579 0x215f2712c1545036140cfd082f4206f7c7a40cb50809479251e40a26160982c30aca79015e1ee5828a2341092a424a8b67cf99f2c33c402d1e4693e3a938aa4e0e3e870faf70c3146c08578a32e0ea28185e3c8967cfd9f2633cb4cf1869c1c144f9309e1ef1859c7af0c2cd3418af8e92e14c5829fa100e67c98cf2d33c61a71569c2953050331e28a383bc206b081c35581292a305f1c79c1cad0811c387b0e0b479351e4713e2c328705a3285a3160371e4299e20b4819aa1052840ba1c268704776329baac04338394a1036870ea1c1e8ca6bdbfa822ac00c8819221070840821c2f8d93a0b245806e427682b362a3794aa98437905312a606532a6eab011ae0ef2819a6101892a0ce70a6cc2db3056640d19032d53893057c40c750e15438150d5e4c408579725e1ec582a0a063787018cf1869c55a70a24c2c13054c52d070aa315825254205e307383ab206128f23d1f4947ca88f2343c6107070ace104f3850e60a668403d1f2023cac8f1421c7d070a00c14553760332062e8701394038fbde553d4ec8433023069c1f280ec84ad0546c7daf29fd8019b0a35cb69895ef8b209c532c2d4b0530c207f0e0733e4e1982a920684819d21064840b2f9445828a062f8704e3c8633c41b103f61621038870c21c1f9082a6eac0dc791ccf8e14e0e64840921c388704232979089e37342c0623c8743c41fb0a1dc8e7888940f637245580907072b4151b1f6bc832406a623a742a5581604805e40c670e084790e87883f6143b91cf111281ec6e08ab0389e286383b820613908ce368d83b2a48ab0180e0eed839aa0ae58ac05580f9d016be95ef8ac2b920623e5807878ee20b5850ae4722301da0a5a828c637ab14c6c54ac05d4958049e21ebe82bf8082f1c5530b5c012c2ac2b22)).1
private def s176 : State := .search 5735 7296 43 4
private def z176 : Certificate := (decode 4096 (inflate 570 0x6b981ab0e7135d74de7070299e5a6787ba60a5a840d61d5757729e7074e40dd9e667d0d9f1c69c1d2903fe03e4e4582b0aacb3851660a46841ea100453cad4f0f24c1672ba908724a9492a205f4317c81cf100cc791e4f8e94e3e53838a61c31870209f299cababe8917c802f2d0bc61e71579c29730503a9e28d383a5206e4818309f4327c7288fc8289234040bc51e71f39c29b30b6cc15994b29c2993053142085080331e5ac791d18bd400122e0e5e8409e1c3b870663c918f23c9f1614c38311e43b1e47f5fc430b00533c60671519c28d30b54c15295671c28e305fc7e01539560194f2b53c61271549c2813050231e30a383b22068881cd0ac148f2309f4327cb3ea158ca311f1d61c7d8715822b0430e1f4382fbb32420450e0583e53245582d1f2afa846328b07c7248b04c559870a50c1648c004ef00f2380202030d6017bdc679199e1e198296a10358755d5621828524a8037420770e0633e82cf8b2d206d4818961c0a9baacd70f12c2d8b0561559670a2cc148d083d42008a795a9e1e4982ce556cb8804a4a8a17d045f2c73c8dcf1439c1c1e4f9029e1e2985b260a108f2423c85a3158cf166940c312547b3e8ecf9539e5c678a2ce0e0d27cb04f0f24c2d13050bc652f194ad18ae278eb2e0e92818424a8b67cf99f2c33c8ccf1819c1c1c4f9009e1e09858260a1b8ca6e3295861f2360e17c70170727420570e19c383d1e4f4791a4f8b0861c1f8ca198f2dfac30ac0573c41590323420f5081ac386b0e0e479005c840da1c0e47d051f1ca22c01e4f9329e56a78a24e2a93850260a0423c5187079bf15130b04c1571034c40cc9080032a48b05c40cc908f60921c01cc07a32968ca3bf5ab5040c8108052a984f78e2ac0a95a31587a55)).1
private def s177 : State := .search 6355 8064 47 4
private def z177 : Certificate := (decode 4096 (inflate 621 0x74bc60971525c298b050339e287383ab206cc8182c9f3e27c70a707a22d242062bc41a50338c20a308104687f0e0bc790046840f61c0d27d249f166240d896ca22aca71855c1d15030e495182fa18be58e791b9e28738383c9f2653c3c530b64c14211e484790b0c2b09e4eb582996102c8d0385f277cc15b9034e40cad0833420477c7240ca5080bc65271941579870f2ac14b3081c468102f938e60aac81b320646841ea1035be3a207ec0d4652b462b0345f200bc3df3051dc38331e48c79164fa393e40278807a3289de518c05e840763c8369c28930b04c15d1036440cb14e9a1580c67882120674841921034870e21c108ca0a08b005ef00f2d03c51ef3e9405643575601e7895908f636652a985d714582ca72ab003ea06ba818ca341e92a1c2f107e40cdd0827420770e15c38231e4010a1036870311f4347c82185aa68355f4957c70570a52c14a30805b3e54e79719e30338a8ce1469c111e30c383c3571310215e5c9787b160a82818de1c0553c50271571c28a30b08c15a1d19c15825254205e28f383a32061d8ca3c1f3ede01e56078a3de39375607e3c8967c712707d38e21c308705e426e82bb61534301f210168ca09ef2c9e256423d8d99754108ca0c6f2ca625a4357600963632b54d0b0072bc50571565c1d450320c20371e4104e14d185a460ad081a420660f7518c07184186101b8f2249f1c51c1cc1081bc6d3b0a4dcae788a9bb0de7076240cc9080c46504b7954f12d21d22b027194683e38f79386e3057a4ceb48c06ec1deb072942e00602541454ab0132a48b00c49521254329e306383a420613908ce368d851ae47022b0463c8523c5087076ec1cf5054ac292baa16438211942cf104578ed5d56031bc70af2780205170f2a9864460164381b2808c842521054055815908b636298dd4956030bc74cf2955809657f00aae28978e39e53ae06d002a6255300e90555854b102)).1
private def s178 : State := .search 6665 8448 47 4
private def z178 : Certificate := (decode 4096 (inflate 532 0x42be409796a5e308b8aa2e14058281ccf1459c1d19037a7f49f3f27c71270a861da361b92a395f1d65c1ce30818468411a0bc79371e4733e2c2d8706a3c8713c8c4f1021420f908154355b7641aae1495829a6100c17cb1cf2373c50e71f59c28b3050329e309383a9206c4818391f29af08e204d841d6101e92a245f1d05c1cdd081dc38570e08c793d1e4713e2c228706a3285861842b0524c20611a05b3e4e5982bd20694819f2106c840caf88081d11824582a0a06378701d4f1809c7dc70a28c2c23056874670811cc14d5080523e4c879701e28038fbde553d42ff0371941a0e1401859ee287794ca0192455801bb0a2dcae788b9d5495804a623156159c20087081b468751a078be549787a160a37870763c958f2349f3f27c83ea12f683e5344567190ad78c2ae3e2b83b4a06718407e3c8359c29530b24c1571034c40fd800655117e7d6c05a4a9292a182f1479c1dc90308c65120f9483e593d4bc84771b9c1848b0527420730e0623e4e0182b762a77934f123219a209a70a38c17f20d94056426682bd62b046038206278d85a42258dfec043793b2e297f002ac2b02300464a8d17d245f1c05c2933052e420120f9501e5d3d44ca0771b194e560308d09e1c0d47c810f0f7dc411b0a35cb69895812104f0f10c15fb0766c1ce505922b0311944ca01f3a0357d2b920d48431210af7cb9055530a48b00cc79391e43a1e300383bb60e6a82b962b046188e0efd8536e1e6b883162b24608ee28378ea5e4f9802d7d0b77452a980ac911804f1b1ac6ca5052e41602ac0e484431b1b46e02c04cc28ad52601f20a99855802ddf162ac2b22)).1
private def s179 : State := .search 155 192 41 5
private def z179 : Certificate := (decode 4096 (inflate 582 0x691a158b05856840102f0f3cc2d73d78f2663c8433c3cd3056a40e08ab7dc41650324c20930814468009c819da10198f2463c8154c2d53053970270564bca8af1465c7c970a62c2c8b0541559670a4cc14f5083d42008a79709e1e4982d1156f3880f234070bc60171505c28f30b5cc15395669c29530539420e5080209e5cc78a4357331042be384b83906102f870de1c138f2763c8c67c584b0e0e4790c279589e205c841b2115178c1d95033cc20392541bce14b9858e60aac81ab20646a73260aa4818861c3e8700cc715af28e20718407e3c8359c29330b4cc15e9035a40cd54e04c15716c870caf746301ba100c67cb14f2353c60a71529c28938223c6187079cab004d3850a616c982a920684819329c4182cdd806c841d211eb1a438291940c890e878c20e2a83853ee21ab6040d01033741600869ea3a50152c15a165886ab0fa587aa0021304395e282b8ab2e0ea28190610128f20c470a50c2d83054040d7b0a1dc5272ab0315e28cb8f92e0ec28191a101b8ca0d070a00c2cf7185bca6500c9cab0182f9fb3e2ccc840b21c0f94012788b9d031950bfe1f210128ca3e500c9401ebe8a9230403054ec1d6b073142e448155c3d170fac816ee9530c08c01292a299f4927c70470a20c14ed051ac6ce50b9a205c30b60c14ed057ac1d4b07da06e4216908a6362e8de60133a084843731801809905558560060144387f1b1ec6c95052141648c31bc752f2aafa0ea4ac0c4845d1ba9301531558e48060b878ce28a794aa982d38a2ac15c509c8cb0ac16491600130c15fb153bc74af20afa16ee8a922c06b1b72c1d730a69c5202c373c754f202aa0c4f202b056b2024bd0e7409a003202c233c744f29560315615ef8f23656192b2006002e6523310a9582d312cf7cb255402c95922)).1
private def s180 : State := .search 7585 9576 43 4
private def z180 : Certificate := (decode 4096 (inflate 506 0x23582aaa06ca819e610598409234007e40cdd080ec792b1e40ba616e9829aa10128f25618b9838c6341792a14af105940c930838c20611a104682f1e4019a10238702c9f3e27c5909035c40ea25723c598d037d40c751a08c950c978830a067e8417a102b8703d4f1849c1c1e0f9372a88ab41c3c9b057d40d7503194683d254385e20fc8195a107a840a61c218704f7650840aa88bf3eb602b254cc9508978a22e0e8c8184e328f07cfb78079681e28f78e4e584cb83a8a06468406e328341c28030b3dc616f29940326eb03b420530e0423e4e0182b763eb7934f12321811580a8787bee208d851ae5b4c4ae482b2106ce819ab03154c338300d634149824260846bc6057075940c2925440be84cf9319e5ca78a24e0e0f07cab950d604146b1a07abe54d79715e1e6582a4a0633870118f1411c55870a60c2d03055ec1e8c5606abe40579695e1ea582af20631870150f1841c7c070a3dcb67a8a94056706034c20c3080c479188f8e80e0e5682a362ad7907f0e5080f465180f8eade4eab8c25e5324581c2102f8d88e361c90d5d580f9d02a740ab50fa365530cd1005d840664a8c17ca59f1c31c2943052f414471b3542c57239a181e50323420a5080b465100f8e2de4eab87a57f8168ca5232859e22e740a9d02bf60e9403674149085e63921cc6c8505195fc06a79016248ac0128e1441859ee1eeb8a15e3817906a83d2135414f9056cc2a006105c3c671453ca554c129c51560abf8045723afa1aee8ea054960b983aa615df44c555900402260eab058a98b22)).1
private def s181 : State := .search 5 6 37 6
private def z181 : Certificate := (decode 4096 (inflate 552 0x2c994c059379800e378c3ae2aeb83b2a0679840724a8369c29130b78c1551036440ff202a22dcfad814c681aaf9315e5657879e60a94b64380c078a3de93280ac84cd059cab03b25442be8e2f8e94e14b182fe41b280ac84cd055ac566eac0693e864f8e7a9f70f4dc41cb0a812150f0f5dc606f1c2bc9e44825bc829885afa16006031414d90bef95bb2c01d46812cf9509e5c4787a060a9d83bd60e5285c08ac0e27c988f2d43c3c77141bc752f27811809d0b4dc3d97140bc74cf29d5a560ef9852ce29ae0dcc4751bb50b248b007ca033213d414c5055cc1e48b018c6df30774c2ab21d9884663df56400c02e8db660ec98ada993075582c55c551c8d2a8afd8004b0e0483e4d3d4ac84252110c6c6d1b922ac0f3d464a05b1b18c6cb905d5062427c829d20b7f075001140152c0ad5760031a5055cc7ccf1d13ca6fe0313d0e80152c1a21665ef8f236b18aab064aa614058006cca2e9a348deb8162a580c95960058b3f600049be526f8e9ae145585a960a728409a1c0e07c9c77181bd0e500c9caac08d787a660ad881b22063f8d9da0a6a8286604560613e58879701e1edb8c35e38978e49156035bd0e500a9d07e62158021ebe85bba268015efb6614539195507a4580251f1c7bcaa789690842422e8dd5d56059e23674398d8ba367482c9180b98a99e382794aa986278e2b059015600dcf2abba566215b007a62588595854ac035d918ab0a96244800ac8429211746d330744c57567c82a662aa78e5fc06c79f53454c5ac804271823c9ab2054a9605615b0000ca58560b154c2bf80025210dcc4551b44c2a008353cab329698d49806532d800976452b054c12cd64005932962008015854b100)).1
private def s182 : State := .search 5 6 29 6
private def z182 : Certificate := (decode 4096 (inflate 640 0x1946cc10b7bb751cbe76549560071ee917273d418aecf5d80df7155656409d2ef95854b00aa5515ae08cc4611b7dcb0be760ac010f7645981ff2a56e26d6294fca9c70b64418481fa13be4cb78807e3c8e67c74a71529c5688aebb2229a1471c18528f8a8f606244fca887053ec2012cf9029e5c278a38e2a638398af83a870291f4147c82c0198ca47daab054357e7d6c9ddba9b60cd90c81830b53f42df3da0645840663c8231c1cd90836420ac23838da1c2a6c420168fa3a3e2caa5681e20b881b635aaa5c4650ec78a38e0e9881a63e7597bc58148f8e08e3ec38adabd62a612aa1aed881b03f2edb98358af948be3a1383b120621870a9a9ee13c8c4f103e420b908a92b40f100289e301383be206b8fea3e53245ac840042840fa1c0d47cf91f168231a0a4aa73c60ab88189a1c268701604b583a520672a71c60ad8818ea1c2a8702a08c249c1c1a8f9531e1e51859460bfc008c60ae8818ca1c22bdc8900168ca14ac0b15578aedd49bd600607e9580246ff23e465b1f3b04f5a5580964aa603ead8b02c9580a954a955005c88a29d30f2941854c52b0242f0a2e8f9d87b89ab6a6f68187a3c8b24c14470e0593e4ca791954bc8f8b372064ee0479331e409a616698292b81026ec1d055659c2933053d420f5080229e5c27879260b3755bae280b853e60a0633c5067075a40da9030713e524f8e04e2b3755aae20a281906107e840be1c37870763c802d4206b0e0713e524f8b3e206f881d18fd1b040be40e796b9e30b38face1499828114f1849c1d89034240c1a8f9f23e533955ace201b8f2399f2967ca8cf2e53c51a7070613e5427879c616b1ebce0ac0369c55a70a14c2c53055252dc70a18c14e9082a702686114c15c9035240cc54e18c15d10319438657bfe14a106284086f8e88195210118ca463295812104f1471c1c148f9311e1ee185b86170242fd433194423e38c38ac91600211c29c3059120039194aa56a25727aed7cac3e9551e55)).1
private def s183 : State := .search 5 6 17 6
private def z183 : Certificate := (decode 4096 (inflate 642 0x2c6ea4c4d105552d256da9b2c71e177734e626882824a7037bc2454d5881e7387795b5e46553e428683f878620c1092a7a3c952a9b20e3f870341f2955300ada45a450833240419e9031a46dac2f81ae53f07610fe419d3f44d04bb853d616d582b8a06fc8195a100a9bab78c9f3eb64f04f8304352c9848bba60181976101b8f20dc70a28c2c23056840dc10320702705d5f3b00c5b8597c7cec430be64f00fc14fb8c2bc8dcf0f48c158103340be0ab7908248b12002a95f4c41344ff4242c482693a2c00bd3a0304a6c8c22c485467819e9bf2352c1861a20ac00aee78b1793f2b58c184edfa1ade14928302b56b7848615f2ee0b6a120580218170b5641851d3d70813f26f7d80a9ac58166186c83bf600718e0de3aaf5d88a2aaa58a8676d78b3a93f15614482a7a83a5d7f1c34c0d8909152b0be76068e6243d07c2941e38f2167a952a95d1ebb051be40c787a6e1f004281e1e4b87d640b994295502658123a745282ad59f030b85e0ada1fd1d070330c4530af8a0e75b245594e20a017c0c56976ea28a7031287e84ef8e1ce140985b460a608401d0536452ce4206314d900532fc8eb2d78b388bf15389fe4cc29b2502706161be0e15801c6362f73c0cdadf91a560c3ad105600617cc5d3be4595a356821fc8077d72a9840d0605714ac2aa22c4fad84a3be062f4fc80accf5d87d4706542fe3a21818ce1c318700d030505296241729c18aa5e94000bff250afe53ae9e20caa7f9322a6c9665c186607a5b022415cc25e3a353fca895364bace0c2077c54e5120d7d80e8b85c88aee78b0c50f033017e5629830b81f1f6ec0cd56281158060d81be6121267cb4a70566553f60c33c2971063544d1174a92ac12478f986066089a0afe0f77c816f10d70c6340a560298b0c2e8f9d8be80b01581428cd916278f8ee14498295a0b002b83d760c0bc280b0b78c153b075cc1ff6076ea04172ecca269a0f5f3b3247082aee2cb2b526e2cb25530159aa3e961ea55)).1
private def s184 : State := .search 5 6 7 6
private def z184 : Certificate := (decode 4096 (inflate 230 0x434805ea2746c829c13f236dc149913461be86af8e94e14b182922100d9405668ab948f9da476ea3147035342433254321e1eeb9757d2b003441d010926c20750efc9fa76b79057d102c7fd045b120990e0c726fc619912a930a0a1655f0bc8232fcb1670b6a418461fa091e15222bb1e2cfe07c0d4ba3740fe4da02344d04db850d616e582a0a06dc81cddc1054419e24107bc2dcdd5dbb4af3e022c20411a1bc383d1e4aff29a0352c0df5b003c29eb052f420104f9611e5a478a411583ce38ae14b98298a100bde01e5a078a411828582bd20626870140f187bcfa51a460322063087016788f9d55d809d8396a0a958ac05801a21c18d31bb00aa88fb6ea7956b7)).1
private def s185 : State := .search 5 6 7 7
private def z185 : Certificate := (decode 4096 (inflate 146 0x4177734242d9a517cec51dc0f9d8268d06a329d908a956ef3b062b85a3dac501067a40c511b6dc9de01f85ace3afa890709f232c1ee10569131d760f9d02958529aa9e382f5d82917035d1f5b01647cac6f1471c5554c261c28b0599120980fd8487a4a9c8f22e502a5581dba830dc29c30b5dc602f29d702280348d954c2f76ea5b2406bb23d7cec6dc82c01e3eb64cedd4a980b265ef8393e760b15514ac05d5d56b7)).1
private def s186 : State := .search 5 6 7 8
private def z186 : Certificate := (decode 4096 (inflate 19 0x6e62ab948f9daef3b03c9f47479d82b312b0a956b7)).1
private def s187 : State := .search 5 6 7 9
private def z187 : Certificate := (decode 4096 (inflate 3 0x2ae8eb7)).1
private def s188 : State := .search 5 6 7 10
private def z188 : Certificate := (decode 4096 (inflate 2 0x2b7)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s26.Closed ∧ s146.Closed ∧ s184.Closed ∧ s185.Closed ∧ s186.Closed ∧ s187.Closed ∧ s188.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [s7,s9] ⟨h7,⟨h9,True.intro⟩⟩ (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [s14,s15] ⟨h14,⟨h15,True.intro⟩⟩ (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s17,s18,s19] ⟨h17,⟨h18,⟨h19,True.intro⟩⟩⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s24,s21,s22,s23,s20,s12,s16] ⟨h24,⟨h21,⟨h22,⟨h23,⟨h20,⟨h12,⟨h16,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [s25,s3,s10] ⟨h25,⟨h3,⟨h10,True.intro⟩⟩⟩ (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [s37] ⟨h37,True.intro⟩ (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s51,s49] ⟨h51,⟨h49,True.intro⟩⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s52,s48,s47] ⟨h52,⟨h48,⟨h47,True.intro⟩⟩⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53,s46,s44,s42,s40] ⟨h53,⟨h46,⟨h44,⟨h42,⟨h40,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [s54,s38,s36] ⟨h54,⟨h38,⟨h36,True.intro⟩⟩⟩ (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55,s34,s32,s30,s28] ⟨h55,⟨h34,⟨h32,⟨h30,⟨h28,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56,s27] ⟨h56,⟨h27,True.intro⟩⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [s67] ⟨h67,True.intro⟩ (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [s79,s78,s77] ⟨h79,⟨h78,⟨h77,True.intro⟩⟩⟩ (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [s80,s76,s75,s73] ⟨h80,⟨h76,⟨h75,⟨h73,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81,s71,s69,s66] ⟨h81,⟨h71,⟨h69,⟨h66,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [s82,s63,s59] ⟨h82,⟨h63,⟨h59,True.intro⟩⟩⟩ (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [s91] ⟨h91,True.intro⟩ (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [s93] ⟨h93,True.intro⟩ (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [s97] ⟨h97,True.intro⟩ (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [s101,s100,s99] ⟨h101,⟨h100,⟨h99,True.intro⟩⟩⟩ (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [s102,s98,s96,s94,s92,s90,s87] ⟨h102,⟨h98,⟨h96,⟨h94,⟨h92,⟨h90,⟨h87,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [s108,s106,s105,s104] ⟨h108,⟨h106,⟨h105,⟨h104,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [s113] ⟨h113,True.intro⟩ (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [s119] ⟨h119,True.intro⟩ (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [] True.intro (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [s123,s122,s121,s120,s118,s116,s114] ⟨h123,⟨h122,⟨h121,⟨h120,⟨h118,⟨h116,⟨h114,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [s128,s126] ⟨h128,⟨h126,True.intro⟩⟩ (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [s124,s112,s129,s125] ⟨h124,⟨h112,⟨h129,⟨h125,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [s131] ⟨h131,True.intro⟩ (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [s133] ⟨h133,True.intro⟩ (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [] True.intro (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [s136,s135,s134,s132] ⟨h136,⟨h135,⟨h134,⟨h132,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [s143,s141,s140,s142,s137,s139] ⟨h143,⟨h141,⟨h140,⟨h142,⟨h137,⟨h139,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [s144,s130,s103,s109,s83,s86] ⟨h144,⟨h130,⟨h103,⟨h109,⟨h83,⟨h86,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [s145,s57] ⟨h145,⟨h57,True.intro⟩⟩ (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [s148] ⟨h148,True.intro⟩ (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [s152,s151,s150] ⟨h152,⟨h151,⟨h150,True.intro⟩⟩⟩ (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [] True.intro (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [s164,s163] ⟨h164,⟨h163,True.intro⟩⟩ (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [s165,s162,s160,s158,s156] ⟨h165,⟨h162,⟨h160,⟨h158,⟨h156,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [s167] ⟨h167,True.intro⟩ (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [s171] ⟨h171,True.intro⟩ (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [s173,s172,s170] ⟨h173,⟨h172,⟨h170,True.intro⟩⟩⟩ (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [s175] ⟨h175,True.intro⟩ (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [s178,s177] ⟨h178,⟨h177,True.intro⟩⟩ (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [s180] ⟨h180,True.intro⟩ (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [s181,s179,s176,s174,s168] ⟨h181,⟨h179,⟨h176,⟨h174,⟨h168,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [s182,s166,s155,s149] ⟨h182,⟨h166,⟨h155,⟨h149,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  exact ⟨h26, h146, h184, h185, h186, h187, h188⟩

private theorem close0 : (State.search 5 6 7 4).Closed := allRoots.1
private theorem close1 : (State.search 5 6 7 5).Closed := allRoots.2.1
private theorem close2 : (State.search 5 6 7 6).Closed := allRoots.2.2.1
private theorem close3 : (State.search 5 6 7 7).Closed := allRoots.2.2.2.1
private theorem close4 : (State.search 5 6 7 8).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.search 5 6 7 9).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.search 5 6 7 10).Closed := allRoots.2.2.2.2.2.2

open OddHighExponent Finset

/-- The cofactor of the full power of three lies in a short rational interval. -/
theorem window_of_fifteen {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : n.factorization 3 = 15) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    Window (number xs) (divisorSum xs) := by
  let a := n.factorization 3
  have a15 : a = 15 := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  rw [a15] at nEq abundant deficient
  norm_num [powerSum] at abundant deficient nEq
  exact ⟨mp, by omega, by omega, by omega⟩

theorem primitiveClassification
    {n q : ℕ} (bound : n < 10^21) (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : n.factorization 3 = 15)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q)
    (five : n.factorization 5 = 1) : n ∈ ({7735156660500774705, 44649032720882076135, 48877600531341373605, 83502903046723595145, 85865685720817027635, 102058362432628412085, 115112277252671550885, 121727143204121462085, 152992588626212118795, 159371990368472339865, 217928172066442314345, 247854828374918595585, 308334499103432860245, 512828177411295525195, 521942121843356682585, 539318266311713328495, 557775999073839074355, 576014835881803623345, 579630640750521677955, 588033879902482158765, 655121977729681383585, 767380274042505954615, 806267116189828791135, 961270521326370029115, 961758723716331320835} : Finset ℕ) := by
  have np : n ≠ 0 := abundant.pos.ne'
  have three : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization np).mpr (by omega)
  obtain ⟨xs, coords, hfive⟩ := primeCoordinates_three odd three
  have len : 5 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons] at h
    omega
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have hm : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact largest x.1 (mem_primeCoordinates.mp hm).1
  have q3 : 3 < q := by
    cases xs with
    | nil => simp at len
    | cons x ys =>
      have h5 := hfive x (by simp)
      have hq := xmax x (by simp)
      omega
  have qmem : (q, n.factorization q) ∈ xs := by
    have hm : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np).mpr (by omega), np⟩, rfl⟩
    rw [coords] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · have h := congrArg Prod.fst hm
      change q = 3 at h
      omega
    · exact hm
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have rep := lastRepeated_of_max sorted qmem xmax repeated
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have hm : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos hm).1, primeCoordinates_odd odd hm,
      (primeCoordinates_prime_pos hm).2⟩) sorted
  have nEq : n = 3^(n.factorization 3)*number xs := by
    have h := primeCoordinates_prod (n := n) np
    change number (primeCoordinates n) = n at h
    rw [coords, number_cons] at h
    exact h.symm
  have hw := window_of_fifteen bound odd abundant primitive exp3 coords
  have limit : xs.length ≤ 11 := by
    by_contra! beyond
    have small : 69691719376257 ≤ tailMinimum 5 12 := by decide +kernel
    have middle := tailMinimum_mono_length (p:=5) (by decide) beyond
    exact hw.2.1.not_ge (small.trans (middle.trans (tailMinimum_le_number tail rep)))
  have fiveDvd := ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization np).mpr (by omega : 1 ≤ n.factorization 5)
  have fiveMem : (5, n.factorization 5) ∈ xs := by
    have original : (5, n.factorization 5) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, fiveDvd, np⟩, rfl⟩
    rw [coords] at original
    rcases List.mem_cons.mp original with eq | inside
    · have impossible := congrArg Prod.fst eq
      norm_num at impossible
    · exact inside
  cases xs with
  | nil => simp at fiveMem
  | cons first ys =>
    have equal : first = (5, n.factorization 5) := by
      rcases List.mem_cons.mp fiveMem with eq | after
      · exact eq.symm
      · have tooSmall := (List.pairwise_cons.mp sorted).1 _ after
        have atLeast := hfive first (by simp)
        change first.1 < 5 at tooSmall
        omega
    subst first
    have seven : ∀ x ∈ ys, 7 ≤ x.1 := by
      intro x hx
      have larger := (List.pairwise_cons.mp sorted).1 x hx
      change 5 < x.1 at larger
      have original : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
      obtain ⟨k, oddForm⟩ := primeCoordinates_odd odd original
      omega
    have fits : TailFits 7 ys := tailFits_of_sorted (by decide) seven (by
      intro x hx
      have original : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
      exact ⟨(primeCoordinates_prime_pos original).1, primeCoordinates_odd odd original,
        (primeCoordinates_prime_pos original).2⟩) (List.pairwise_cons.mp sorted).2
    have cases : ys.length = 4 ∨ ys.length = 5 ∨ ys.length = 6 ∨ ys.length = 7 ∨ ys.length = 8 ∨ ys.length = 9 ∨ ys.length = 10 := by
      simp only [List.length_cons] at len limit
      omega
    have hm : number ((5, n.factorization 5)::ys) ∈ exceptionCofactors := by
      by_contra outside
      have hAd : Admissible (number ((5, n.factorization 5)::ys))
          (divisorSum ((5, n.factorization 5)::ys)) := ⟨hw, outside⟩
      rcases cases with length | length | length | length | length | length | length
      · have tailRepeat : LastRepeated ys := by
          cases ys with
          | nil => simp at length
          | cons z zs => exact rep
        rw [five] at hAd
        exact close0 ys (by decide) fits length tailRepeat hAd
      · have tailRepeat : LastRepeated ys := by
          cases ys with
          | nil => simp at length
          | cons z zs => exact rep
        rw [five] at hAd
        exact close1 ys (by decide) fits length tailRepeat hAd
      · have tailRepeat : LastRepeated ys := by
          cases ys with
          | nil => simp at length
          | cons z zs => exact rep
        rw [five] at hAd
        exact close2 ys (by decide) fits length tailRepeat hAd
      · have tailRepeat : LastRepeated ys := by
          cases ys with
          | nil => simp at length
          | cons z zs => exact rep
        rw [five] at hAd
        exact close3 ys (by decide) fits length tailRepeat hAd
      · have tailRepeat : LastRepeated ys := by
          cases ys with
          | nil => simp at length
          | cons z zs => exact rep
        rw [five] at hAd
        exact close4 ys (by decide) fits length tailRepeat hAd
      · have tailRepeat : LastRepeated ys := by
          cases ys with
          | nil => simp at length
          | cons z zs => exact rep
        rw [five] at hAd
        exact close5 ys (by decide) fits length tailRepeat hAd
      · have tailRepeat : LastRepeated ys := by
          cases ys with
          | nil => simp at length
          | cons z zs => exact rep
        rw [five] at hAd
        exact close6 ys (by decide) fits length tailRepeat hAd
    simp only [exceptionCofactors, mem_insert, mem_singleton] at hm
    rcases hm with value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value | value
    all_goals
      rw [exp3, value] at nEq
      norm_num at nEq
      simp [nEq]

theorem factorizedClassification
    (b q j : ℕ) (h15 : b.factorization 3 = 15)
    (hb : 1 < b) (hq : q.Prime)
    (hmax : ∀ p ∈ b.primeFactors, p < q)
    (bound : b*q^(j+2) < 10^21) (odd : Odd (b*q^(j+2)))
    (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d ∈ (b*q^(j+2)).properDivisors, d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card) (five : (b*q^(j+2)).factorization 5 = 1) :
    b*q^(j+2) ∈ ({7735156660500774705, 44649032720882076135, 48877600531341373605, 83502903046723595145, 85865685720817027635, 102058362432628412085, 115112277252671550885, 121727143204121462085, 152992588626212118795, 159371990368472339865, 217928172066442314345, 247854828374918595585, 308334499103432860245, 512828177411295525195, 521942121843356682585, 539318266311713328495, 557775999073839074355, 576014835881803623345, 579630640750521677955, 588033879902482158765, 655121977729681383585, 767380274042505954615, 806267116189828791135, 961270521326370029115, 961758723716331320835} : Finset ℕ) := by
  have hb0 : b ≠ 0 := by omega
  have hn0 : b*q^(j+2) ≠ 0 := mul_ne_zero hb0 (pow_ne_zero _ hq.ne_zero)
  have threeDvd : 3 ∣ b :=
    (Nat.prime_three.dvd_iff_one_le_factorization hb0).mpr (by omega)
  have threeLt : 3 < q := hmax 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeDvd,hb0⟩)
  have absent : ¬ 3 ∣ q^(j+2) := by
    intro d
    exact (ne_of_lt threeLt)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.prime_three.dvd_of_dvd_pow d))
  have exp3 : (b*q^(j+2)).factorization 3 = 15 := by
    rw [Nat.factorization_mul hb0 (pow_ne_zero _ hq.ne_zero), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd absent, add_zero, h15]
  have largest : ∀ p ∈ (b*q^(j+2)).primeFactors, p ≤ q := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.dvd_mul.mp hpd with hpb | hpq
    · exact (hmax p (Nat.mem_primeFactors.mpr ⟨hpp,hpb,hb0⟩)).le
    · have hdiv : p ∣ q := hpp.dvd_of_dvd_pow hpq
      exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hdiv)
  have repeated : 2 ≤ (b*q^(j+2)).factorization q := by
    have hpower : q^(j+2) ∣ b*q^(j+2) := dvd_mul_left _ _
    have h := (hq.pow_dvd_iff_le_factorization hn0).mp hpower
    omega
  exact primitiveClassification bound odd abundant
    primitive many exp3 hq largest repeated five

end OddValuation15

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1.H3 := by
  intro b q j h15 hb hq _ _ hmax
  dsimp only
  intro bound odd abundant primitive _ many five
  exact OddValuation15.factorizedClassification b q j h15 hb hq hmax
    bound odd abundant primitive many five
