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
  {844052189075, 1345417358575, 7981335645275, 9520702510775, 25337777355925, 43010450869025, 52461884333825, 53912383174525, 58848077046575}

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
  #[(0x5555,2), (0xaaaa,2), (0xfeec,2), (0x55555555,4), (0xfdd8,2), (0xaaaaaaaa,4), (0xff76,2), (0xfbb0,2), (0x7f76,2), (0x7fbb,2), (0xfdd9,2), (0xfbb1,2), (0x3fdd,2), (0x3fbb,2), (0xf761,2), (0x5555555555555555,8)],
  #[(0xaaaaaaaaaaaaaaaa,8), (0xf760,2), (0x1fee,2), (0xfbb2,2), (0xbfbb,2), (0xf762,2), (0x7eec,2), (0xffbb,2), (0x1fdd,2), (0xf763,2), (0xfbb3,2), (0x9fdd,2), (0x555555,3), (0xeec2,2), (0xeec0,2), (0xf765,2)],
  #[(0xbf76,2), (0x7fdd,2), (0xaaaaaa,3), (0x5fdd,2), (0xeec3,2), (0xbfdd,2), (0xeec5,2), (0xdfdd,2), (0xf767,2), (0xf764,2), (0x3f76,2), (0xf766,2), (0xdfbb,2), (0xeeca,2), (0xeec7,2), (0xeec4,2)],
  #[(0xeec6,2), (0x5555555555,5), (0xaaaaaaaaaa,5), (0xeec1,2), (0x5fbb,2), (0x55555555555555,7), (0xfeed,2), (0xfdda,2), (0x555555555555,6), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaa,6), (0x9fbb,2), (0xffdd,2), (0xfddb,2), (0x1feec0,3), (0x7eed,2)],
  #[(0x9fee,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0xaaaaaaaaaaaaaa,7), (0x6fdd,2), (0xeece,2), (0x3fdd81,3), (0xafdd,2), (0xeecc,2), (0xeec8,2), (0xeecf,2), (0xaaaaaaaaaaaaaaaaab,9), (0xefdd,2), (0x7fbb0,3), (0x7fbb01,3), (0x3fdd86,3), (0x1feec3,3)],
  #[(0xff761,3), (0x3fdd80,3), (0x1feec2,3), (0xeec9,2), (0x2fdd,2), (0x8ff761,3), (0xeecb,2), (0x3fdd85,3), (0xff760,3), (0x3fdd84,3), (0x1fbb,2), (0x2aaa,2), (0xeecd,2), (0x555555555555555555,9), (0xc3fdd8,3), (0x7f7601,3)],
  #[(0xaaaaab,3), (0xfbb5,2), (0x47fbb0,3), (0xfeec02,3), (0xff7601,3), (0x3feec0,3), (0x87fbb0,3), (0x23fdd8,3), (0x155555,3), (0x83fdd8,3), (0xc7fbb0,3), (0xfbb6,2), (0x5556,2), (0xcfdd,2), (0x7fbb02,3), (0x4fdd,2)],
  #[(0x63fdd8,3), (0xfeec2a,3), (0x43fdd8,3), (0x27fbb0,3), (0x5558,2), (0x555558,3), (0x8ff760,3), (0x3fdd8,3), (0x7fbb03,3), (0xfdd805,3), (0xaaaaaaab,4), (0xff7605,3), (0xfeec03,3), (0x1feec7,3), (0x4ff761,3), (0x7fbb0a,3)],
  #[(0x9feec0,3), (0xfeec0a,3), (0xff7603,3), (0xff7602,3), (0xaaac,2), (0x9feec2,3), (0x8fdd,2), (0x1fdd80,3), (0x13fdd8,3), (0x3fdd87,3), (0x5555555555555555555555,11), (0xfbb4,2), (0xff761b,3), (0xa7fbb0,3), (0x2ff761,3), (0x3c3fbb,3)],
  #[(0xfbb7,2), (0x7fbb0c,3), (0xff7604,3), (0x7fbb0f,3), (0x3feec3,3), (0xaaaaac,3), (0x55555556,4), (0xff7606,3), (0xff7607,3), (0x7fbb00,3), (0xc8feec,3), (0x11feec,3), (0x41feec,3), (0xe1feec,3), (0x3fdd8a,3), (0x55555555555555555555,10)],
  #[(0xc7fbb1,3), (0x9feec3,3), (0xaaaaaaac,4), (0xa3fdd8,3), (0x3fbb15,3), (0x7f762a,3), (0x787f76,3), (0xe7fbb0,3), (0x3fdd95,3), (0x3feec2,3), (0x555556,3), (0x3fbb00,3), (0x8feec5,3), (0x61feec,3), (0x7f7615,3), (0x7fbb08,3)],
  #[(0x1ff760,3), (0xcff761,3), (0x7fbb0e,3), (0x7fbb0b,3), (0x51feec,3), (0x7fbb09,3), (0xd1feec,3), (0x5560,2), (0x55555558,4), (0x43fdd9,3), (0x9ff761,3), (0xff7615,3), (0xaaab,2), (0xe0feec,3), (0xe8feec,3), (0x1fdd8a,3)],
  #[(0x1fdd95,3), (0x21feec,3), (0xff762,3), (0x7f7605,3), (0xa3fbb0,3), (0xaaaaaaaaaaab,6), (0x2c3fbb,3), (0xaaaaaab0,4), (0xf0feec,3), (0xff761f,3), (0x7fbb1,3), (0xff761c,3), (0xffbb0,3), (0xff7613,3), (0xd3fdd8,3), (0xaaaaaaaaaaaaaaaaac,9)],
  #[(0x4ffbb0,3), (0xd0feec,3), (0x91fdd8,3), (0xff7618,3), (0x4ff760,3), (0x7fdd8,3), (0x447f76,3), (0xfdd,2), (0x81feec,3), (0xaaaaaaaaab,5), (0x393fbb,3), (0xdfdd80,3), (0x5555555556,5), (0x27fbb1,3), (0x1ff761,3), (0x5fdd81,3)],
  #[(0xcff760,3), (0x3fdd8f,3), (0x5feec0,3), (0x1feec6,3), (0xe3fdd8,3), (0x8ff763,3), (0x31feec,3), (0xff765,3), (0xff7612,3), (0xf76f,2), (0x1feec4,3), (0x1feeca,3), (0x9fdd85,3), (0xff763,3), (0x8ffbb0,3), (0x6ff761,3)],
  #[(0xd8feec,3), (0x555560,3), (0x3fdd8c,3), (0x8feec2,3), (0xaab0,2), (0x323fbb,3), (0x3fdd9,3), (0xf76c,2), (0x497f76,3), (0xf76e,2), (0xcffbb0,3), (0x7fdd85,3), (0xff7619,3), (0x427f76,3), (0xb4feec,3), (0x87fbb2,3)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .search 425 558 131 3
private def z0 : Certificate := (decode 4096 (inflate 551 0xb38e0bc3ee26fb83bba04338a0464e855bc385b0a66c1021274fc8d16afab2be3d9f4300e6ecb3fd25deee6d82f30b77b9add7026b4d97321430ddee6b29c086d143c87e2aabc83060c1691a95bf2445e41d70a22cf46b020605e3479811ae1894f00a3006acf11e279b3653b7210bddde6b0f2b035df1e674091d0216c50126f930de1c0d82176105d8401caf1f2bc64571a15c1e20b23dd84013c408b66e348b8e62848dd1d67ad08b8295eee6b3be2a2bb0a6e09f852e445eee6a0be52177b9b74e3aa03214f0b22418fd515253421061a4499dca406324e9393a16630f300f6283d8a024df1d4dc2d1b043ec20372349f7d2b0a4ac1115027940a1e8166cf4091714c5087de5acf58117062bddcd537c65979035c10e30864ebc5eee6ab3e50e77b9accf071a27e5bdd1c418ad516c53441061844991ca5ec10af0833c22630f403ea04268a0295f302bc39cb042cc20d3c30bc7c2f1f98995aff95bc1d5536254182d235fa7e5c177b9b4cf07414d8298c8dabe24c967bb9bb762e43127c2e0ac29a3d82034df2e1bc7eba581d45018af9795e1c65827e3f0060bc7fb81991aa8bf2425dace704714d9e9c98dae30a73b098e14e8cc6e421061a4499d4c0af6dcd02ae9601a2f97a5e1c45821061041d74710e17fba9e16859e8260437869eaaec3850c32ff6004184f141dc5002cd820566a6020c202f1b4339e52e78fc011ecf7735aaa399eeb4691267530571411c5035274976db5029c160271b4399e3e5530b667ac18108224cb77c796d024b408c70821d7d2b31402ba048e81020df4957cbdaf282bc460ac166c103b234ac8d10afa48be4d75052be8eaf9725e56978ac05601c91a298d0f)).1
private def s1 : State := .search 425 558 103 3
private def z1 : Certificate := (decode 4096 (inflate 585 0x1c47c7ece1707caebc98848ea7c78a8a421214f3ddd819377d25df338795da7077d4d9969f851d67aa71fc1c4514319be14e59bad4ff304bfa4b3171a29e04042ee0985170839e146690a24a7021ba3e26d88b80c61170720e043f6fc74bb0263ebd6f0b63418832540aaac8e283090bf440bc2df9643672fc032995056decb390a9cc3852c32fb908418791265d3029581fc502f274dc9d12ef8eaee26bb89aaa20d2840d6287573f4e4eb859c5c1aaf7737d370626c21025f838b2285307c294b37481fe60ed831e1bf11197e830c7823887f5c61c08c5de2048536ef889564a840dc10f525420ae14b2830785f1942c09836e1cd8dd30226ea09f1514e0645415709e1c88830869fad1d7aecc2c8932f942083122a280a68f608ee813ba0457d7575f1021ec50fae783096286e73c182127511de04268a1819f0a6acdc447f8f2ca6c1b90a4a46b037c2cb3214a85e080c09c0808a1830c81f1a4045c2aef872da0c6592a043506082be1c12830505f2905c10afe133c68b30206e3413dd22418c3e163c4e454156b1e227cacd79d1afb32c212349f2821230f57d9fb04073be3c47840f6282d8a056ba7a868b81717063bddcd07ccf10cb77b9b400ff930dfd2458b82d5eee6928f7723523be342bb593724977b9a96702714d875214484e04aeb2953602a6fc98370a3d4187a5f9219604a9b73e6043dd08660426a033b1ab2848709f1fc404eed1c9caa20400224313d583843129507ec10df081dc5018ef9236e34db838e628398a0524e98edaea055b882b80f0e60419fecf81302127e63e5cefe930c5c7b142403e0853843317f1d75e415306134508fde0acdca117048bddcd977ca02ef7351de0e252fd252f0b71418e125403ea9a84830de24ced03a3968f95d9c2b50707a3cf3960409eb1c)).1
private def s2 : State := .search 425 558 79 3
private def z2 : Certificate := (decode 4096 (inflate 660 0x15d0192e87fc75343f839a48fcd48cf10a243fc54c43f83b811f020f386788a383fe66660fc103ca19e24d833c4084d7f0e4b37e0eff2fc2df4bf889952f020e02e0c3673c09c69f85bcc7f111389e041771c1862c78106547061b11e043743c080c109e26d07060015dbf0e07c85020790a1d5bc91bc296721432372e75e5b5e084d2fc7cabe82bc10fc5f8caca2e3317c1c3e178201d8517160be16c190a1df3060eb9e145e90a014e3f978e79a678208bf428fd4162141a0bf7c247859213f04022f0ff15370fe262e1fc2c0e1f8201d287f870103f040fbae0c6957c11ec5f83bbd3f070cab93f075227e0efb0fc2db43f873f07f11199e07f15081fe666f90a04b7214d2de08176bc28bbfb6ac181a95e6a5e083e17c2d23214b05e08c05fc78c69f88a2c7f2f4cc1812d38111b74ca90a00661290a784f0400973f6b1c90c79a47821943f2928c1834478240e73392c58809672e566bc74d470b44778a9b47f13668fe0e3a29c5c1ce47fc79d287e9b6e0c7037c10a42f823d53f137d1fe3c8d0fc1c14fb811a5bf2976c18546f8382197021e0be0e3e67c4d59170a19e085a4fc4593947c45c1e638114fbc5490a0c11170da1e0835e60d81f1a5045c06808b8a398bf84875df0e774181c7785a3a0c7d92a356f079944282ba93a045183cd812bce8848abc7723c4312d582455fed3534450232359ace2e3c8a18ccf83090fe0e1b59c1862278131c3f0b1e0fe1cbf90a4cef040f15e08442fc39ed21431a60c72dd20a428f31c094d656e594580f85802429777c547b7c16c0870df8f3b612332fc995704294950665810c8bf1d62c08e12542cd6725605c1c184789e6cf90c4bd60553e2c4311a0789e70e157fb20330f78fc3cd70d1f450cce7cb95dee6a363fe90af981adc7170b48d5cf78134a04611bc0808689e20132bf983560c7e2fc658517042ce0483b2bbb28288b83987021703e26a08b83def0b0f418d725401f1bf1e1197e5eab8512a0c3ef1090bf1d02e05cf1a1cc08b70c418aa65415719fd31c)).1
private def s3 : State := .search 7225 9517 163 3
private def z3 : Certificate := (decode 4096 (inflate 504 0x556a4911707b0e04bcb2ad07f5c21c08a41f9588704208b804812147bde26fd8113e4a863dc283d7b1dc108b2543bae08195ac244a5f92196046492a785f112fd44e70c4419e34e9811b6a3039c9689f1e616a4e11715f30720f89a422e1f03c296121402c2ca5f92a25ef1a5ec08cf2542aee142ebd86e086692a1857042a495238e414185f4064e9c4b801527e5e53851920c244fcce39392c03c87025a595703fae20e04540fcac83820045c025e8308dbf563bc2d6dd337c7dd7040fe39c50608638b90623e246704434245d8079665f9090da3e3e559ca0c2117012822e2207c2cc121497541af78386cdf1526c0907090cabe1cf2831324a817e7f362cc8305c9f29e71e6188913c69130206da82b3587a01103fa480e04480fca003825ec080a9b822f6122b2fcb857042a4953c2f889de9cb3821f6ae5385053d04f8c8260482b72c604159c43cc02007c2d7d0627c9500e3a6b4a0c342fcb42f0b1e41834cf940ce0819bf31393556c418cd57d1b921229a948a94097bc697b02033ae080f0bc2d05062fc31061ce9b3e51ce0b5f909cdaa8620c7ac4d9d890910c498b8a3083b04958101de704674245a9f930ce087586267a841c4dc0f58911c2891c9f6eb603cf01b96040739c116d091ca7e4dce22c312dd43753ae06aa708e1408c6709554a00018a70449424509f97790cd0c48dd8854eaf192af382b001190916df6ce5c8626eb058c4dde0aac14df6bc74d4560910c418aa44c2ce8ca24c8b30a2a522603c212349f20213684120702ab009550b9f)).1
private def s4 : State := .search 7225 9517 127 3
private def z4 : Certificate := (decode 4096 (inflate 561 0xdcd4ac22e33e60e79884ca1822e0a41c0991a96045c24078530242817f5913d061eb7eac7785abac80ec61be225592a64df1516c0858df99b1a0c14f781a0c3f2fc90eb020eabe2ab5810795f113549524af8fcd672798a01dc3061b83e26708b8650f042d07e52a1cc3079bd532778c1214d754a01f8a8022e3f6fc79df996bc2438ef940ee08c7cca6efeb7838b1bf561bc2c4d060a1be2283d9b5e0e9d848755f0e2d4181e57859aa0c092bc1c5542a0aad6b040304704308b8590f0a544851c43810f81f137045c06208b82c07021c731003fa4bde0e9f84855df2b3dc1034ef8887cdf1576c09b709099be221ef7a9b2e1b8521a0c3f2fc90eb020eabe1c9a830455f156ac086a5f99b2a0c312fccd6506aece4ae4b8383d870203a860c2507c6921170c21e086c0fca5839840fa3aa60ef1fa0c6f92a14f70447c2446df8f39f32bb8484cdf282dc11579969ec86f071037e92d7859eb9aaf88b375ed783a56121457c38e5060525e0eca885055e178880d11171423e16f890a6d0f040690e040660c18740f89a822e11ea9203f2800dedf7043bc95087b821ae4a9277c389d0610b7e92b7838e9bf1e1437e60eb8536a0c23f1098bf2462c08181789816046fab9ce082a9d505ad08197b8608f898222e1b43c29b12140392ca4c0fc6441171103e1660fd8060c60d813e4a863dc10b725422ee14ce83041df1576c09777816df06b023549538af8a856f845810c3c4ae848cd3f2e59c1097a898ce4ae3383957bca490a708f0409a1e145890a3c87025a594b9b01603e162090a73aac0d4bf6049fbc37604256fc753b021737e88b783b8e121757ca0d704082be221c17c540b027f42427e00e6c5e9060541682ab54c11eb03)).1
private def s5 : State := .power 25 31 17 1 3
private def z5 : Certificate := (decode 4096 (inflate 807 0x1927a278e9f0ff335248512b78d0d60477862419f1578d8c770b26c10cb083cf0dcf2973c7e1ec989850feee680b1ff0e0a0ffd2fb810590f3d6045c062d811164a874dc12b6ab0d661b704099be52db82064df2b2dc10f325458de0e938485662584bc1cdf25439ee08236fc75bb0212b7e5c3b8218e4a8276c08db2541ab604085bc699b02068de264d810e1bf260dc12070f3727e5c0183043aa1b77ca5f70457ebdef072dc9508bb8214e4a883bc1d77090236e08eb84818b7040b1be569b82070df1f0dc10832547b5e2732a5092c81090a2c0702680fe5c01b21fb9aef8891e4a9e77c55bb0212b7e668ee4fbd6d061337e3aad81044df1966c08246f889464a9837c44fd254babe1c559c9967c3e992c6543167d84a47f7b9a42b170a29e7a528b8986f020b06f24069e20d7a7f8e8f4ff1d2e9fe4c3a9e20cda7f920b4ff2e4d4f1068d3fcbc353c401995f040e2af04653fd4d2b1701b14ff560ac5c242b831c15f040bb2ec8ec5fc64b27fa99962e1465d91a8bf8aaa4ff4752c5c3c4b830005e17811385f041985e040922c5c0c229e23d0b1706a162e0a42c5c00d02fc2d80bf872017f0e3f8fe22ef4fc1d9e9f83849e7061cb9e043173c090e9f83899cf024da7e0ecb4fc1c58e78134d3f071439e04c34fc1dfa9f8380c6c7f972b2789e59c186a6781094cf021499e041f19e3067060e8ce0c00090ce0c4867c1030338302dd31701ae8ff241d1fe3a3a3fccd5a3f888a54f023193e087d27c10da4f852d47f0e6a8fe222253c081a298b80040a7812093f0b7c8fe1cb91fcadc93c43992788a64c5c5627811989f04059262e2a82c428341a0d055ce9831cfbc375fc39cebf8721d7f290f4f10e6e9e20496bf872cd7f0e09afe508e9e2141d3c433da788a76c5c46b78101dad3c408557f284b4f1122d8b83d9b17073362e2b1bc080c269e23d1b17072362e06434f102fe5fc455e5f83895af020f9ae0c1d35c18226b830d1af020c1af18ab830ecaf020f2ae0c252bdf0ca7f8f3c4bf070c0ae0c4057c103acb8315c5f044717e34d93fc79345f838388b170982e0c6417c11405f8383573170f1ce0c4967c11fa9f83805463f8a818ff33768fe227527c1070a7811f89f043313e087227de5093c450262e0d78c5c10f18b814713c4336278804987e16861fc39743f941a27881150fe50289e21d913c40a487f29244f102421fca4113c433c278800e30e0c3143c090c1f859d07f0e6a0fe2b05a0d06834155b22428f2a95ddebb)).1
private def s6 : State := .search 475 620 89 3
private def z6 : Certificate := (decode 4096 (inflate 649 0xb2bc4cab02214952e2f8aa96f8f98113eb2738523330a385323f950404184f14059be481b8d3ae0e228a0f2281a91a4a4695c515c2f3025c1180f7831a24aaa61c5c2ecff4ac62e2ba0350070612d01a8178201027373ac08ed0c5e17e3a519b0320c52862ab00888494a189607bdcd76660424914e7bbdcdaef981ddee6877c9137611bc38eb3775c68d78b6bc44b30859409a53652c11c5026548a940b88890bf440bc2df90637e7b4e0aee9a32fc1685b9b71a4dc1db5021e45025234205e1cb9850e6159f2c30612752fcade73d7645c2ccf7b9a8470253424881f8a9a66c86b22620cdc848491ef735589e10934431380ffbd304b1439c20c7084340875142ac202d235a4503923544501ecf7735e368473fe59f2d555281ce785bb20c5bcf19e0e0f43c2cc1060ec9d3d2740b561495827e03f1b46b3e483385d74cc739eac22e1467fe56f1a74cd9350619501afe00d83ff287858820ca0c8bbddcd193a5a4eb58a009576b2bca4afe917c9117610bc38f33d39c2c733d59c1d19360cc2aba8459c2899061f600797d7bc395b0a26c103d234d48d0817870e608cc810661e5610d01bcaf95b4e7a25811e618a9c00b224d2e13ef16f7870b66e9b8d06f16378896610d28124a6cc5821fa10bc810ee1a568408e1a46d743d0e538228b32ee8112e101391a67bef9851e608568405a368927cb684ca53e439cc2849baa2578423a04738429a043a8a1561045843ca040f67bb9af1b4dc6d4f0d0633ddcd18da194ef73693e4d35435c00ab78cbae0e8a8134a040967d119f2469c1dc9029a98c6336545915b3d4dc2deb3d35c1de53632c294b3725c1c4f0d3b420ad08664085b0d2d420391b54c34553a600355f2f2bc390b0a7cc103d1b4b7b04f15992b0066bc815e32cbb0a5e1c859b82e34f3b0b9e225a847f9a93614c10a5086240a70800b46d0c279489e2232ca96a10d4810c61bfdfebe30301602e205f00a954c2719e98e3463c5b1e23bc0311e2ab311e2c8f15582c4cb38)).1
private def s7 : State := .search 475 620 67 3
private def z7 : Certificate := (decode 4096 (inflate 725 0x178c1107090dabe1c9a830595f2955c103e2f8fb2e0899848ebc46892a01fd090bb3e56f3823bb22e7898e6040933c1d4daf33c1d750917614d3023aea3a879a89c73c2789a260461d447272f8811aa18ba2dc5c1047c5a58ff1530cd9debf873820ce94fc1dc1092183e1480832603f071dc50a45f959ddee6a05c08f708698feac6f773454f0407abddcd023c101cf785a3a0c6d92a346f0756c247be244e442f07774241a678d266042e4fcb8a70a2a663100731c2a39394c5f0eb024ee4caf0772c2430af872cb762f9592e081c17c7c170440c247f802bd45ad090e33e3e338231afea7898a60408b9bb32762724245352ce8c955415d4612c9d9e2489ef734239ff1e664243ae58b8f624dc59f4d1ef7351062e0e43dacab0611449aae7821c218bce83fa6c4490a5e4ea3e60f6286392a5a4eba6fcb86ef7340de269bc81ae080957bb9a82f888c53f2f69c28a9061a61413025e5bb6c29a967475eb43c2cab39de881bf496bc1c7a5fab15e0ec5848352f0b694183d8e11418e125409f20c6f86239cf135cc080cb382037ba84831fa188eb52d212359f2e2ff66784242b3587959071a54cd8cadf8212618a471c5c61406c1eef6a39b9fa2e25893516f043e43167fa54424c09f8ab066ca4fd80e7a408b835deee6d9be52f78c8d8df1135c21d30912c50f125451bddcdf67cac6ff9d3867a827f518e1468830e6a59d6c5e183021c4498b3587958070701b56044a92a1d970a39661170a5174f1c7c8309f42998108a80c9b98b624c923c2de10636545414d2ec111d027b408d7089c43cae378f0aa80d111c184940688de086e862bc9f1a58cd8c52140a220c8f848fa24d7f7a420c95da81ed60b8230212195b4241aef77356fc1d9ebc604f69b0e32e37f4ffc376baf36a6c908313610f0a6af6080b37cb86f19154cb9f43433ae08cdccb661215c728a0c4892a05790627d38670424c31136a726cbffc105bbeb8ef981de527788886280598c3ceb1660c24bcf7830ae80d57dd90c9065a8fe5e139bb222e0c63d85770a74419577830cd9f9063a431478560cd929d307bdcd3a03ecf7682b8a1b29cb77b9b40f132de42ee1791aae28368a11e103a8a1ae10558425a04066bc560b4a55c65ab00)).1
private def s8 : State := .search 9025 11811 83 3
private def z8 : Certificate := (decode 4096 (inflate 486 0x37c885fc900517053ce046bdd3da42842cc18b29f889193f2824c185a8f899a22e010048500e3848755f2855c110b930bc688b020669d4d0906e3515091661513023f4312f76234310501a0ad6308703c55c5171d0be0e2f67c697917049ce043667c2da521438460c1603c28fd9775c2835061717e5a978386bc02c4fc98270a024184f4fdb352dce1b8d3d8371a15288304008c6428b05c086ecf89af22e032445c5bcc4bec9af0b39633620c831b68ab88315a188d23c692302025c81eef97bde50778c8ee0f3aa516e220442c185ffa788fe5a63810256f1a46c084c5f8eae60443aca4e08568627aec7486267db9c70534bb04071be4d3187962580f25d8c05170c99e08710fc7c439735c29158cd8ad20c34c2ac604298933ecc24f5f29fb0a5ec101a6f8f4e21eb583bd17f2f12d90652145b0e04216fd706f071dd019a6783acaffa0644183b5010418a1450ec29db044b409cd020235e2b3288308c517002a87f3040c182eaf94aae081067ca0a7043755ece98dad317d024f408126f969be5e378fb5e222a91528002b6fcb9d704284950cb98102d8f1358c087d5260c0881573bc385b0a66c1027234ac8d10afa48be4d9f2b000ed4e61c2921973bc7d6f0e7ac10ab081e450142f923ce26f385cd50220831028a4d8503608558406a468a17c75e7077640a74c136c102b2348c8d0e17871e6089c8108f49033008a282c8a0305f1d39c2cb3043d422065806b3e3a3383b5205f17a4084ba4db8ac2b5d)).1
private def s9 : State := .power 25 31 19 2 3
private def z9 : Certificate := (decode 4096 (inflate 579 0x297cec1a23e26f5b8ab4be760911e14ba8305bda6b8d12e0e1749c1c470d0793e4ca78f954bc8f99b6614d982046369e8da194f0e14c2a3878d59da10338683c9f4927c7929027240853a4819ee2c00664088d080b46d351b409261449827f662589606e3680234207b0d0693ea64f8f31204c4b8c155f464339e2a738382c9f3053c39930a64c10211b4fefe64b07658da70b14c10a508294200ec79431e2b3258008a70b64c10c5082170d8f2b63c7e0658009c6084c84132100ade00d471ae261033bf6132a03106ac39f9215703e26ad813907f2d21c081e83812e352608b877aa64d83c07f2640c18d01f8a9022e014048506fd8117e4a823ec0a0310614950d7274e51891716741c23f978260c7fd815f601463c110c3fa4a8e046dd80788f0424ec0821f943860c2fe63b07f330c7ed43e843c1149a90845c0cc18309b9864d81603f1f40e60030628778012147bde0edf8481cf70457c2466df979ee080d3bc1e070f9c9c2fad7889b93f155a45c664f859aa428614c18849f8899374a2fd8260c1763c297921431c60c3d47c4db117018622e00550fe5e51831e43f192445c00fcd49c22e036845c6a0f85822428620c181803810edbf1d6ec0832a7d9ade0e4592a346f0720c9502da8315a4a8280c4282b591a5a469b33c10143381010d3061a93e26548b8614f043627e5049cba27a627821bfbc5c90a458f043587e32988b8a7dc26f702c87022107e56c1830f3980b3bc1d0f6e66c0927090c7bc75060795e0ee5c9a5e1632fe0be2310a0ab42f0e64c11ffa91e45c1873813eecab31fd4c670220a7e3ee9c19522e010e48514a3813887f2e50c183c078510242813b7a3dedae5abe562b821524a8b0bc4c8b020769c1867859d20c6dcf6342b1c9c95c271a6aea95ebb)).1
private def s10 : State := .search 575 744 53 3
private def z10 : Certificate := (decode 4096 (inflate 660 0x65b506648b8784f0a114851ca3813e07f2e4dc100fe44a6cc0f1aec024df2d37c91570759408e3080fc6d08e79419e3f8a4cc68c1173cb8e78836ecd8d72146adf16a9831164ab647c2df5067bc24765f77348df1932cd9c56424419f1090883dee6ba627a6cdd852766e3b8389a28758415610ca810d229f80848d7f0d0dc6d6f0d0533ddcd98da2a03105eca80f6f453a208991fcbd138c43c10769f9304e1498830ca24cee5276f2178c9ce0e8c817f81e8fab6b2ba748b1f83fe962c5c30879bb4a2e0f7bdad77041f501b24f8c8c66c288310a18a689314073d7dc68f7613bc65376b1bc442f1b5bc34331b59c34124f7734a369c8daa61a0331e2d8f1f8795c8f3349c7cc9161813e169c90a1d570415f8f7240830f628298a0564680234204b0d0413eac8f8f2aa20c8852309fbb43cdd55170d81e7a308b8392f6b05c1073126bfb50336004189f0857408a7084340975361ac11653612c100ca77b9a49f3013fdc9f2431e2d8f2963fe7e71057f5d02638f98c8eee6931e140c90a105704596ca9865840c228378687a369a8da209f1e1a43439bfa12ac26479e9ca2e3847d84e3060e8bdee6b73c2c8906766bc0f8b7bc45e53612c11f9365cc29b33759c2d533729c69276113c65c76163c4425185c43429184cc3d081b8219be54c75408331b4713e904f97b1e3e478ab0e0e0a9d2cdeb36394183c8f7b9a08f0b7ecf57707654d8cb0411c34b50814c37fa7c842e20474842a204c89b04608d09b286080a9d30521061ac50142f99b2608b8816fbac58840e21a02e28210f61bba5a6c0d8218610fc8105236b18686e30a6868aa1a648463cb108344212102284218181992b016cf9204e0e58840e21a308685e406e822b617032c3726cd98218a10f88105a30b48685230b0868821a40840de7ebb94d2d77162b4f46f2dbd00b8860840de2c9d85a6e5343454898623c591e22809b00608ddc5d2d272076c2d37f79608e7eeb8fc7100568223626d7935b0152c2b41066ebf4cd05b3f35c577800653152b31)).1
private def s11 : State := .search 575 744 37 3
private def z11 : Certificate := (decode 4096 (inflate 653 0x13e41842df923b6041337c655b020c9be225992a68df1138c9529ef4341840df96d0977e030a5e0c3d25c5c524b8b8784b3c4013dcfcb24cf1024c0fc29601f82265bf075797e0e7117c10facf821419f047927e0e904fc1c9c8f822a43f072a83e081901ff1401f838f1df134745c125b811d1bf0e3ec8506ea8b844af0a52c851ecb810198b060502e046f4fc452e3f978e776678202da7024ed941a93810cba028e82fb52b88b8cfdcb6b2a1b28688b82a0b41a0aac51061bc3438c785132428b51c09b56524ec04e0f85962429943c1169944845c63cc1373191a96045c1c038128328fd811be4a9377c448f254010e4a8e5bc685b0224c95007a92a1457040e8be3e4b823c76417839feb2f3854d672dc810de24dc403fe1c18833999f025a424d4c7bdb0e6e963fd710f61724f11487c8122789907bdcd4a18b8050106692fe3c57843b47f2f3bfdd27027b4d905214518e043f07c686117018022e0b3bc1dd77f1bc69eb021197e5c2b8522b308b8201ce704474247a9f97ace0804e719751039c9789f5347cb8138c63c119da92c45c1ea38136acad21fd1047022087e50e1c13422e01774185cdfa3ade1686830795f2955c102d8e7e7f362cc8318eb3ce6542445806166559091540682b38c2093302379ce2e21a0370a33c4314e7ace3fc9113023e21e047e862ecdf0766424d85f870a20c8d1fd108f6124e60873d2845c55126df55e1093fc95340f7b9a1ef070bc9d67e23dc2123090d49d5f40649bddcdd67c55b3021f5019b8d1c685e30215d4b6cd4bf91e16f08317350559cac20456820312702246e879214ab1e081843c10cc408b82c6f0742c24258e567f09f1f49c103c8f95e8d0909174f8e15177408cf0823c206b14154ca949b9586e7a550fd8c4b3601c851417b58e7f8cf7b9a147027b424f5b02ac314e5fa429f202b8214618bfc29c66cf48308e24debf3220c9cd9a1f2023850c20c84bc1066ca08312218b8f500e6e01813fa6c7d8202cdeee6d76e651057d191f00)).1
private def s12 : State := .search 13225 17143 43 3
private def z12 : Certificate := (decode 4096 (inflate 530 0xab082e17e2aa28b8885f070db9e080e39c08fa9f8fb660c3afd2cc7f5c19c081ad3810cfa0d5d49922e2ce82d87f3068c188bb0256c02eef8c8f604f784851df110e7bcf59755c2855061897e4865810471ca2e9e392b359c9fe1a198c2049b214f95e08792fc39f3214532e0432fd2787f4831c081c038127e121f37cacb70405a5e0e1567c64b302534242f7e72418b3455c41823551474d1f29b39333d4155a8608288684230812a97668143bc28f7214696ef8a88b85baa7e92a695f1131c313b7e5c72fcbad1a549f7133dc1c4b1414c5021274bc8d0132883caf34b46cb06f163b429b7155bcb602b3951aa7a5e8b81d6b061213e26088b85cdf2975c1183994c42439504ec28db040ac8d23234285e1c79823b2042386da21e7a8b0fe2c13900ee2ced8596e57434ac00d51612cfd6f21410a22e1f37ca0d7046f424629f977900c778ca6e0eaa8122a040b67d719f2419c1da9021940620e48206e403b8b0ce2c1e900b62cd589c89d104234f53d170d48147a94bbb9b06f88bf2121bf3da55d026b408db5f4cc13fc31868861a02a508e1c3b8716e2a378eb5e662b8ac8966b777345ef043d4f4311709481fbaf9a12618827dc2c9b0a5ac11a502514089d5f38c137d8fe30aa84ab0250d1f3406cd00b544add4b53d6ec08e5377cc08433f44418146f9815e56978abce34b3859a6080623c658707a12ac04979205e3b84314df822e9f83608278685a369c8da2d1f5347cc08f110870262580bca8aa850bc45c9022e420e908c7f18391840f7003d2e8ef481083f4113b0b8e1806f164ec2d3729a1a54aa86a1a3e682a60a552b35)).1
private def s13 : State := .search 725 930 37 3
private def z13 : Certificate := (decode 4096 (inflate 763 0x188f1158408d10824420710d14434311840c0dd3133d45c0c55830ec9f134c45c3aef9426e08c9cca12121ea80f6149d8204e469591a112f0e02c11b90215c36d10f3d459b6a78b82d87366d0fe22f01fbb9ae878239e124592a5d5ef73695e16fc8333a1239a035c9f1504cd871644ecdc770b26cf43707554d92b0a0acf5970717c34dd0837421390211c348d080d46d4ba4ae9584f2421c1d4102304203f2004cb03b202b4119b1a1bcb60af08520e4292903b97f1d0bbb9b067822e720bb8218e1883ce11e1073d2c5059140848d0062840ba1a0a47d1f590f2d568232a6a8fddcda55c18f1373245cd00f821083ef7353de16d2832075ec7b0d9c5b1439c20751432c20f3086940883085e409b9366cc11e93634de48ef73523e5e47f483e3b10704137a608410210179009e2c2b8b046403d8b2d617dc03d5a68472fc652eee6995e148bfc84e042e9f90a0c3a9fae319274192e16798516608d481292045caf88608a081441810474dac33065087e16137b9b52736724852d2a440fddcd077c39290641424260f7b9ae98c69b1d60837869da103d869aa104a84292047c842e204d89b0c608c89b046080403cae1efb923dead2c074b0332023410b5046ac1dcb07ee1bd76239fad64296902c97f240bbb9b8af8ab9ddcd347caedabaa929ddcd391a3d9f2449c1fac24868a21a1f901ba08ed85cd53726aa2fd9f612c4f13f2a738fddcd073c10c93d02cd89906164fd110664424511269c9d0a97fc8be4c677b9a19f1d71dad8f11484d98304404d8030a7dbdcd72c09c81db1a5bbb9ab2019c59953a5797cec022bd12680c9a042407c821b2089985c0d0b5458d01913425566dabc8a066548c81226c2278718608c0810ae2c1a900667087b6a9a80db47caedaa18935aa0e37b9a45eee6848d164f7737236908daba1a0907bb9b91847cb0bd04334dc6f3365fe6681598981330754c2d2729b7a2b08e9b5b9e1ce3fba3e6186584345f161ec58e5043e4120aca9d9ba10cc810d27e119bb0e16019ebdeb92c27410b53d2bcbaa8a98b0fa7e738fee045163c428c71f2a984c7f907cc296959004a40218b0da2da2124fd833d01c2c77f9960ce7e1b8732dee6a9a04240f983f1c731662c1d330b29c7ed8399f92e575450c584d3f19c554f4780b0ccf2413c98aa9b952660ec9b5dbd2a581145956089d8c95931)).1
private def s14 : State := .power 25 31 29 2 3
private def z14 : Certificate := (decode 4096 (inflate 737 0x2d868367612955b0cb08ff0862c338687a369e8da349f5327cb84f110bc611a8f9228e35c49d2ee540573c54e70746408351b4713e5a4f9809e52278cb8e0e0a47cc08f0e70c29c30a87a460ec2813f2042786867d8a788b920462847f47d0d174343787eb63c1a0f96c41c104fc07e368d67d119f1d19c2cd304394201e8f9711e56478c90e264385a0608159ab6e3c418417b5d1b4793eac4f8e84e17d230420152c0f480b5049d2b0331b4329e2aa389b0e0edd85a6e1c2b88c15581b8c2241f4707c906f30a321aa885cb01a869690062402e8b56d560a9a036761d955b0133b067d274c857bb9a3234c85e08502fca40b7b5cc18969f8a8722e3efd048cf040534e047a4fc7d53061f7411c3f9698e040b21c0845cc4fdfcef1a76c0858df9806e147acc0aef28b8228612302fc99e704032ce0863a2cc6725d27c7be1f03a420e908196afa2488440cc316183be16eb90a70af04508fe5a238112e4a8034fcad4e8848f27cf68135a042e8a0315f264bc388b042f420dda580c415d6d43b1e326383aa2041e8c22c1f5c07cbd0f2803c5507070acc5630766d84fb0616cfd352143d515e5f99ae20c3a89327949d850b6089abe0ce16a98218a107ce1c3cac479731e3ec787346099ac78110f1941c4d070b40c2803047ec1e70688b17a7a203fd4e585007c108d3d7ec08d53d42c08633f14418126f9315e3e978cbce267385ba6f2478cb0e0e65879c22c0e47cc08f2923c394304de8c21a05a5a3658278b1da14db8aade5bc53bb752a83e4c81743f9750d645f96cb0bb4ea3282fb545f4501f3b2f420104f9711e56478c90e348385a06082a9d2b9be7601b0e26c383a82044084102101b9009e2c2b8b07a402d8b2d6273a61a0f20bb852066e85810ee7e3d8223720978fd197f0d054d0f90810cfc230430420152c0f480b5049d2b02f2009c80571666c1deb0b35c38571132c0cb2bb7b9a0df1d1bbb9a51b46cd0a908394dd87077cdae968d9d91a084a820aaf405a1a22583d8b0d62c4a8214a090330badee6d47cbe8ca4868a67e81821f27a3797db56b1618c5855c71cc594b0742c2de70ebaa96d743484816b076cdaea88b9d82a02c373c75cf2eb7a2954b373bb9a9200eca9b30b69c7f6e998594e3e5543dbd7516192a985c5)).1
private def s15 : State := .search 775 992 37 3
private def z15 : Certificate := (decode 4096 (inflate 697 0xe47cc08f0e70c10490d0a46129184403e900f9752d0532594a8392044afe615452f41738b75c104f7ddcb020c238a0e6281d91a00cd081ac34104fa4a3e3caa8832214b667c1889374a45cf86f8211c3ef736b8e046b92ad1bf1d74cd9c9060701f17775b4d99b0a46cf5d70b0acdd971a25e402f1579dadcf110fc615d0d09c614d0d0423ddcd18c27a30bc868aa84ab21c44b10812434710d0403e5d4b4352d04b79850d23201ec5a64ad6f9d83d20478fe5f465e37e5b34244950b6d5d7aadabd8a0245f3314c11f1024c40bada61c43403352daf9d8c5c58160cd607c08753f72485680f85b8dee690bd85670a31bdcd4a7c5e20df08474089b0865408770d33420168f7736e308c47bb9a3184f461590d0e461710d14434c1081fcfcf711a12ecfad8e8a4204308687e405e8213a08ad83a360e5a82356273266ca286ac37c686eee6bb5e084a9b89604629bed90b61b49327a2b85ae608628402c1f2603cac0f157bd4e5815900aa74b33eb614b8b42c19e6bfa44d0f69f7b9b5c7719f9320cd28485a548884982189d93ab6280c17bb9af1b4793ddcda8da118ef73523e66419e80e16fb7b9ae58379f8ee2ab77735640669e8de4d382f2f9d8208683658278b0ce2c7a851ae1c2b8ca5e48178ef652edd49c816cbf8eb5ddcd617ca68ca8c285ddcd791a36766e841327ad383e68e1080dc80173409480653a72c646eee6da5e6e168b82268578628a80cb9d99a18aea909ddcd991a92281a953326c69853266e1383ac26ca1823026cfb8716fef2c025194b169c18a0e1c9014a087c822e634678e99e5d6f4ac70c20b7b9a45f569d95b5d2ae41127af7a4d689d042d4114b075cc2fb81b9528a6cb98534dee6867bb9a5ecc32b21a48840be7ebb9450d571612cfc57190bbb9a1200dca9b31382ac0a90422411e31a63cb554b253bb9a91842e197b1639429170e19c554f2dcab26c2077b9a01f1d23bb9bd205ac2c97f79a0867ef3870cff33bb4181630b51c7caa86c32962c42851ce1c538ac0560e1c5d1973163e4f5cf569d9b208549e89e5bbc0129e913b052ac2b2a64c4c4eee68ca854b058c4d975a34428cb03)).1
private def s16 : State := .power 25 31 31 2 3
private def z16 : Certificate := (decode 4096 (inflate 598 0x1b5a0a960f10466408f5080946d061385bc61471827c131023a57dc304e8cd4e91609c6d14cfa433e485385b2609fd06a3e5c478f91e32238988e16e18200c55427ec55e707564088d082d420391b4613e3ae3839d2118f1a43429184c461172c054e95cdf3b062468473c7ccf0e34c112902724087d0d0cc610c0788ab6161b8fd19153a72c445b0d1ac341fac43c7c0f0e2dc55af1d4bc77b20523c3977196bd72680f9d86e542aca86640258b2960ed985b4e3f750dca8e9042242ae844821550a95ee0104f0e58c10550d08c6123184583eac0f97a1e2218e04c4f916234dd3d170d481d4bf8ea5ddcdb77c4535090f23e515e604244f140e76cbd0819c34124fa213e3df04c40955105d4a8211b45a3eb9f351c2c23042c4201c0f9801e56078cbde932c0bc802b312b01e5d4b5401e04769b8222e2b9f8da0c1a903f2121c90343273b36c201ccf9829e3e278c98e34a385846f3353f42c1304366961bf50583e60878710608208685e405e8237626779750d2b386dd2483171c434b80f821ba6e3d8115a7ae9812372170254f4b70b45bdcd62f8eb9ddcd18da0d470b70c2943045040901022f4126a595f3b01c8fa3fcd870b10c298304204207f161bc582b2019c591b0b75c7e706a899c0ff2441e41f70a00cf58b021dcfcfb047ae2caf1fa3282280a9a7f47d3fe9182100a9607a405a824e95c5f3b009071a01c1d7b0b1dca28686a1a22580e9a0166287a5ae628379f996087a9eb8e162b7b9b41f449a142101f952b616b37b9ae680a9a02a0aac0ac80232016c59ab0762c2ce70e8e16537f7f995ddcd3900c67eeb94d514b16134fde71933c9a38826bcbe8c9c9005e543a8b470c2cb7b9a258189025634e77735240139536616538fdd42f2a26410890aba366d76d49ca9d30744c2cca5530a4e1c56324dc4f263098995d9)).1
private def s17 : State := .power 25 31 37 1 3
private def z17 : Certificate := (decode 4096 (inflate 686 0x8a787026087484152101e8c2341f2d07c756f26a3216a8859896c7ceced02fe6a38988e0fbd27428b70e65c542f2433cb664b015434120fa4cb01b340c480f9043a4120ab00e48085042a411e31363c9aea328b0922d741c45957682b0118f0e08c28c30438420610d10434172c0ac803520034e0f913401fe3a83c832e084e9b96e26b77737a4686a32fa1a14902c20485b081e1cb37b9aa5816900524015989b216b18275825184e46108078abdeb92c05cd039200fca855d933b75188f77371af0430421717f9613a10469ea4e0ee5c801e2a177734e407c9e8de3a677737240218b0da2dc50120e0ebd8d1de3a3797551312009ca8551682ab05f3f6cc108d3d41c4daeee6fc8031206ac2ce71905caedabe8b0aa2c6a8b40cb00d9a0a62c3a8b11214e38ae544b3f65caea8a18b0ea7e538a89ddcde951e26ec796c0582938728e2aaa664ec8904344dc8f262aa0d0f262b07254e189ab3704c84046308443ca00f0e00c117b1a3bc906f30a321aa8859896c7cec45afe48f77736b1c9b7b9a0df499a7e02920f81f26e4389b9ddcd88c216deb38b1aa0862824e1674407bb9a2379e8c8ff1d1bbb9a4cf7b9a2e6f9b595ff22fae4ecbd0866408793f48cf5870b40cf5ef569613a085a9e95e5d5454c587d3f39c5664b63eb634c1c8c21e969790076402b8b2360ea585bce1d312c2426cee90a1296bca935ddcd98da4a40c4810867e8182367214349ca91b0752c2de70e989618136034854dcc5ae2c07376dc1d736b53fdc9f539d97210a8810b27efb7b9b65819903d626d77736a40109021616737b9b67615ee01e8687a327a401c900fa2cb983aa6170330bafd24f9205ddcd88c24240dd83a672154464ecf90a09bdcd73b054ec2b9609481a93604c10993701dae9695953b6d74343619533f45c55ceee6dca8993733c904eee68caa066017459730764c2cc72bc32560084b6ac62ca9b0db50f8659458b10a51c7e006129fde687c8504dee6b9d9b208449b89e4d865a459a31aadaac0f8643f5d2a5931fa6b40ead1c214554b4a9e361c321faea88b2a982438f960a10a2b0551560)).1
private def s18 : State := .search 25 31 29 4
private def z18 : Certificate := (decode 4096 (inflate 750 0x4ee453bdcd24f8e9f22e0b39c092f65558fe90b3811253f1f0ce0c691700bca428c49c09823f930c79287852624281407ed77043ac950a1b853ea0c1157c652b0262de18b7c5cc088f0c4f33e2a59b19a604324fcb60b415789e1cdc833ec0f1711d01ba859e21867046aabe0875862d98f023cc316c07810c280df2bc109d0c54b3e26b19b11a428124419643fa411ed6e1830da24d303c28610668594910c5c37e3c6f84266121d93ad0bf2d77bb9a82f8cb6ed6f3821ae189cf0196b293821fb1263851620c1647c5768e4bfaaa82be8c20dea5d783e962e0d30723086a5a664018900da2c9983a262705580de2c318b3e60ec98598e57864aea80427ab568155aadb05071558a56008643c3903042f429770e15c65cf569d82a761581989076bbb9da6e1383b56d74b4e4819b075cdaea8899d9b214d37b9a676089d8aaf4023bc912f479a02a76119516209a211cfd770e25fde68219fbce1c53fbcec3d2a58c4d8eee6d4ab700c9d8f22c388b6f0193b22429c6f735d681d5a2842ad80aad055292a60c2cb0594ac010e0787006084e8526e1c8b8c99e893b044ec557a0c4617f14064b0f9080e481bb134bbb9b3200dca98b0b69bdcdb3b154fda70e09c7e06627bbb9b72750c5013343642334269fb6fef2c154fdd6f736cd0135a3e4ddcf2eb7aea2ca9b5dbd0b034086e1c0b8fdb5096f45d686916e3a57174b43db543166cd86da86b7a8a2c589bb1eb95a3442a386145fe65866821526e177735e54449e99ddcd3950725489c86191b5a2442a388078c688f334a954c213f4d68593f51c38872b8021f0cbc9f98e57865a4fc470eba0822c56304dc0f263275d413f01c7d2b6c0195e3a6796cec1b5ab4180491670c1f081f3eb64cb6c0250d0b6d49ca82d2a1245a44c32bbb9b5200dca9331a53bb9ab2a0b4a9a30bd500c8f53ad02954c323bb9a52a384f50f1dfa1f63e9f3eb6ddebb1640580d583a6626a79211e4d75394dcaf2433bb9a72a0d4eca9042c4f48f26ba90a6e57773524019953a6c36f4f4a9938bb7a130ca48b471009189a1e3bf448e2f0c9c952860f841c4fd87f9ad0a27e43fbd682a5603165eedd4c99be20f5f3b0ca560a9580407a4af9d8aa6101ddcdf3eb65eedd4c9550a55403ee60553080fd2be763ee8eaa61bbd767d7b9ad7cec55854b11c)).1
private def s19 : State := .search 25 31 19 4
private def z19 : Certificate := (decode 4096 (inflate 912 0x27b2cd07f83bf6125e92a2cc8ff998513f045113e041a44cf102a04fc28809f82071e33c483c678842e1fe2a8e1fc1d5a8f8107c633c452a1ff48243fe5e183fc4444f781018f8b7811d0df041195e045057c10a22f8202573171239e04004927e0ea44fc1c7ac7810898f021591e04b50fc1d921f838d50f021d21e042043c09b81f83a503f077407e16a01fc7c013c4029d7f1e59afea63b81105bf0e4dc850e2d83189bf11161be164390a19eb06059ae040b55c0822578201c1517023960c114bc10d45f8aa4a2e0562eec2f04442fe662190a1a73399c9602f075b4094b0918f89b37f4bc1d13b30bc688b021c17e4c0b8520af6f382018e704474247a9f932cef2338218e8b31879b6281e72cf120e59e23064ff921917f0766b9f303e9e21c553c422727886124f10cbc3fc74087f97842789841ded5b642cc85128b812c17f263cd91d521439272e718316c3f150c45c1e238106d0f042d778112144a0e042ce61fe4a897bc1cb72540bda0c5d92a00f8dfab0de0ee384860df159144282bf91a46469157c44525f978ae14f2830b8bf2452c09536e62c08485f8ea16043fa033f4ede848759f2839c103de00e33e2a998131a1210f006efcd4830aa851058c8d2a359e2012d360c97e080c66c5c244b831ad9f044527e0ec50fc4d707f8f20d7f1d1d45c10cb810bd9f136e45c1833811a93f2864ded63646c4851243813107f2e20d913dcb77c44cb254f1be2a4d810fcbf334d41834af8722a0c3e2fc914b020f0be3f0f9c9685f337d405b30e604851cefa40be4c87870ae3e552b83d76362fbb9bca7822121277841d61082b1ace26b383a32042d8686a36958015c870734c23f0288a00139023b420331b48c6d02a9852a60872d74e0cb1608c8d044b859161485823f204bc811babee9827f84b0d12c3406138984e0f105eca81e2f999160882813f2045e841ba103bd5ff8d5080e46d291b40bc614f1824415d6f4022a046984052468279c2c730a6cc11990266408f55f24c1189021f4345d0d01a8e26aa8832208658406a468e17c91e7073b420670d19c343d1b4b46d124f8f0fa1a138c2108f2843c7e1e6049408c3080bc6d04b38586614e9827f9a9023957ca30444408330f40ae608568402c9f3053ca54f1971c68c70b28c1008078fcc4ac0433c4529023e4209908114371e1cc3cc9802a8685a30928c2301f499606e40158e2017b133bc9a86861bc9ae866823d626ac16c59590f2b83d761827fa5a3173427e33ad0b19e0851dd1ebf6698311b74aa90a28a70262d95d3651213e168290a404f045f59447ee6b5950c3fa4a8e045def35242821445c1623810e11f0b224850ee18302587023b6c119656a0fea64381030870242651c1170df54c9b0480fe6001831003f157ec080ebb820aa6510a0ae64edf2aa0e48eb779d87a55)).1
private def s20 : State := .search 2125 2808 241 3
private def z20 : Certificate := (decode 4096 (inflate 477 0x839c084dfa45ea49917147e97a3f97ba60c764fc44d49f888558f04530feaca3811e7601843c10a9b02fc9526ef8a8f604296fccdad060b7bc8d061f97e48b5810595f152ac0820af8acca82c00d19e0841dd0ea429d53c10f49f8c9522e29e808fdc0961c08b41f940860c36e6039ef074bdb95b0245c2435ef0341814d783ad6fe578582b9a2f88a2613689ca013ba91a45c7bd05c8fe5c098317f6079d805faa881fd700702206c03fef4b648370a7d4184e5f92356041457c38e5bb17c544b021a17e4d392c028a7024ce5171170c31e14b490a043121401403f153ec095f090d3be2216f781b246b851aa0c392fc91cb020ae39c5cb17c640b029ac3cb02bf73a87f2608c18bdb0266c03cef8aa76048784874df110dabe1c1ac90ae14f283098bf1d12c08398e016ee630f413222e1743c28b12140842428025c951eb7899b6044592a00ad25432ae081717ca5970454ecc2f07304950af3824ca20c0620feb88381035ef07052de1666831264a881bc1c1c5783ae6f0c5812c6121cc700a0c0ed3c8a940b01c081e77838346f0b43418fd254735e0e0f4bc1d537842c0943090863879060439e2701e781177790dc117b091397e5e6b820119704224950282831024a8bd3aba1205cfa0006d5811ca4a9857c64cb7c42c087f8067424469f982ce090f30015170a1141861e211e14b30207a9e27d90605e167cb22b3a7e081960329eccb9b5e6783c0d0018d89d20d682c004cb8a)).1
private def s21 : State := .search 2125 2808 211 3
private def z21 : Certificate := (decode 4096 (inflate 528 0xb2642944bc103217821a0bf0e00c8508f9831df74ee90a24e70273d9537651233e168690a40cf045ed947bd04ad95f23fab24e044cdd24a42832245c1ae3810951f0b7a48508518303d87023b6c1c965740fe8e83c080e0480d49f6046792a15770418b7e5cdb851da0c266fc9a630f9ca5a040124c853097823617f1d1145c782f838fff4afd4b722e0a39c090fa93645c2a678505a42812348500564fc5469171e93e16aa90a00d9ba61485024c90a7c8f0465650111703a87a687821503f156045c180381055df196ec0830ef889d64a9937c4493254a7bdf5fcc54e4b06c2fc5545170682e04e05fc79df946e45c1c73810b99f1a3645c18b3811e53f2b4ce61d364754851a53812547f2614d90f921438c72491831843f153845c124381077aa68ef00242897bc1def09030ee08bb84810b7040a1be561b8204d5f2835c120310a0b0845170702e04c05fc795f942e45c1873810d99f1a5645c10b3811a53f294cdedd364354851c53812947f2f14d90d92142346f6e1831d83f156845c1e838105baa40ef37a0c3d6fc753b02099be2aad81048df112f49536af8891a4a9587ce4ac0402c18be9f8896f744efdb6776678505a42844cc1850cf8d0322e035a45c00e51fcb993063a27e2a848b80115947845c04908b8f81f0b68485088183025ef077bdfcef0b3b6ecdf1149c24286f88b76f0d5812d6ff42a0ab032e782051cf0436ee92d21432660c49dd01a428d69c093b655ad94604f85a72429a63c11b5651ef31f165700fe90038113e4a855dc107cdf8eab6042c6fcb837043f49504b5811ea4a834ac082b319c96dab1c)).1
private def s22 : State := .search 2125 2808 181 3
private def z22 : Certificate := (decode 4096 (inflate 569 0x190bc100805830bd9f133e45c2ae7bc8e7926782064cf0a0b4851633810e3f47edd0ebf6698308fa0d51fccc95214414e041b13c1032278504a4281114853827821813f150245c16e3810758f04670fe8ee3811ef6025f718c3f150c45c0cd18309bdcaab29e43f1f48c180061ef01242815c48508e18340273392fd981e8b812e17f1d5145c3c178528642817f485005b4fc54b91714b3e160e90a008bba53485020690a7d4f046eea5691702aa796a7821893f197245c1293810644f04788fe662290a0405214fb1e081363c29b921431c60c3df73587f33264851863812187f2e68e0d5117022460c30f71383f191845c16438101d83062e6c0ab399c99224c512e302f0a18c850845830d05f1a4145c067c8b8012e3f930e60c434fc55d917002cf288c8b809e9171b93e16da90a10d3060494e0431e83e47f3064eec4f041e13e16a290a090917013e22e2ff70ad1f1a1c45c1e638116fbc2c90a0c31170f91e14b490a294702030460c0e61c088db0720fe6021c67541e03812c07f2da0d05a10c4124a2e0b45c08642f8988a2e0905c08c05f943e72e79b203a428b59c09b63f93166c8c690a1dd37b34c18cc9f8cb522e0929c0830a78217374d290a2927021e740909f8aa122e0778e60e3062bec0f61f8fac60c1063c1135946445c0811830dc1f1a5845c22878202087020ef55903f99882428a01c087edf96d0a21415bc9d04128b82517021e0be26c28b82817023fa7e3ef9cc2e6c87690a256702758fe6059b221bf6e9cb9a60c464fc55a9170714e041f13c1099ba294851093810d3a0504fc640917033c6f6718311f605d0fca5a3060b11e08e2d4bc22e0430c186a0f8d2422e1043c1018838104baaa01fccd7dfc9ac3e72778a00dab1c)).1
private def s23 : State := .search 2125 2808 157 3
private def z23 : Certificate := (decode 4096 (inflate 520 0xc39e085d4fc45d63f981660c0d19c0818338120eca9d1fd11a7021993e16ea90a1953060514e04624fca45306177402a27820f09f0b3148504448b8504f042027e223747c4cf117000f7dcd6b2a9b28188b83d47025d650d117012a22e0a5544282ab5e41812f38119f746e90a09391707ace042667c2cad21421660c0919c08a29f88bf6caad1fcb5a7020594e04d5d4a522e1853c10f89f88a647f2624c18a89f8a8922e011148506048b8404f041ba3e163cfd9c704d88b8b7dc030c45c1ea38103547021d7b9943fa3a8e043cf74c61f392ee345ffa11b3e34dc8b869cf0429a7e22bbca2b22e0859c08b3ba63485040c8b85d4f0415f405a4f8d1522e024a45c63d05c8fe60c9830744f041113e166290a584f0448d94809f88af87f2f78c1814e38111fbcec90a01cc3f9698e04006d6a4d117018a22e0f11c08588f8d1222e0911c0a6b0f9cb4a120542c18d05f8ca0a2e0057e51b917012722e3167c2ced21439660c0f19c0849fa518fe5e19c629e082b27c2c3521411522e020a45c43d01313e34a48b83127023c6e94521412122e1813c28052147b8e040738c1810e3811ef60961fcb863d363c1016a38136aca0851c0859ee127b945940445c408f85ce6725658c083a17bc8160c2017c69f91709b9e08045cf4dcf040e99e145690a2167021a7e8c3ba3d48508e9830afa0f51fccc55214514e041f13c103a278514a4281314853427821c13f154245c1ee38106d8f04770fe88e38119f6035f71cc3f190c45c0ed1830bbdc9ab29943f2928c180071ef21242817c4850ce18356e83415c23fd31c)).1
private def s24 : State := .search 2375 3120 113 3
private def z24 : Certificate := (decode 4096 (inflate 534 0xe5083ea3e086947c10ac8f853a87f113c23e14fc1fc64007fa42ee04057ce09f1170831e149490a2587021303e34c08b8093b021137e3af5810b4bf532bc1db3090c8be508b8206fc01c67c5433027d42427d40ac72725649c1c00fb0fc4d587f923d0ff244c1fe5c1de5a5e084e4fc7d939230c18841f8c8022e2b6fc78ed2540346121f67ca5e7047b6bccf1374c081373416cad4f4848b6a4918110a189fe12aa82ad43c39bc3f889a51f0a430fe1cf41fc39bb214422e0431e82a87f4811c081e7789876046992a40df111678897e153c68d30222d5c270a0264ae04aacd9cd90c49d40ab39484083663c92c2789801c182297821693f196c45c1c43810cdbf473bc1c4a5fa4a5e1662831424a807d53509061bc499da074418288f95d9c2b50707a3cf358796018fb813e57f1d1e45c1ee381127bc2090a19b70a33660970a314185f406769c33d41dfa8c70a344187352ceb62dcc1810e224c59c43cac020245c124381095bf2f4dc1085254302e143cbd94e1464830c280cbb5062ec3cf520e14c0830829e7b899ee178a2b03c07716fcb8d704324950a73851b32e93851120c27f5da837581278fec00830de280a77d1ddf2d80d28028a830d0bf1d6cdc680cfb988e24cd23c2d11063e545214d1ec119d0247408b708ae95808b382116aee385162f6c3850c20c228932e9813edb5a04738443cc041c4a8e1428c96e4c10614449994c08f6d8d02a1300b90c4ed60c10c4fc9d12ef96bbe3c53e1cc4b0249f3ba04ce8116e106b8400cd70782ab00c77942de2a5b8d26e0e1391a2b44076bc64d71335c1eb6b04d40955020a9550857871582d8a)).1
private def s25 : State := .search 2375 3120 89 3
private def z25 : Certificate := (decode 4096 (inflate 571 0x12bc6107c11781f899c0ff1e5207e0e0b00c5c3803831801f045fafe3c3977c1df6bf8f3cd7f561dc08e2df873ee42825b45c165b810a4df0b05c850e0d8303d57022c97e22d45fc79c0bfa402e040839c09b7942645c2067821193f117c8fe5c49831913f192245c025c90a08b1170831e082a47c2c29214224706708b8ef98030845c2a559cce4f912609d6085847c11821f8d3e0ff26384f10e309e2418797484f10ae09e210c13c42882789041eedef0461afeac5b8102c577c2e45c2a678509a428a69df0f1170718e040e11c09043f97187d087820eb98d0ca3f6047792a15770410b7e60db82089bf1e51c2460df8f3b6122b2fc9b3f392b1ae16a582039231700b707f156c1fe88618b85c87060f10e0c6907c102a7782181bf0e02c850c85831bf74e690a29a7024ad955d651783e161890a490f045c5944edf92176040e5bc4d5b022cc950c1b820ecbf246ac08725f980ae086c92a0c4b02aece5c50261409fa1f85a687f1f544f100d10fc1c34c3830850f025d07e16941fc39ef214bade081b4bc10805f8739bf629831313f113da3e164c90a6c8f040ca1ef2018309dbf2d7bc2d5d6433418206f8891a4a9657c652b021f17e66528307b1cc2830c0bf269ace4aef38596614e61fc44f48f850a87f15721fe88918b804b83f888e4df0b66c853457822617f243645c49fa17fb935943845c10438126328008b855df285dc10326f888655f192ac092b09082be221ac720b3073851720c3dc2966053aa0ae636918da19313c4a18ef6289e27c47061111e04b10fc1c2af78203897022ba7e5239830dfa0911fd71c70207b0e0421e6243283d8135f6ab785b9a0c4992a04356429418785fae05e1642b22720c1af010e189f27c7e63392d93e931c)).1
private def s26 : State := .search 2875 3744 71 3
private def z26 : Certificate := (decode 4096 (inflate 599 0x295f4757cb92f110c48d102f8ebce3473838ae1a33868219f1d69c2d530a9a96668168daddaf026a4d95cbf8aa4ec2f89e200c9086e0fe5c87fcbde0ef5848dbc4ea848b343e61f78ee450acbde3e778894e1043840ba28268a00a0b1057d5118af9725e3e978a92e0e0f67cc1cf0e6cc28b3040f46d3d1b4329e1c29854d4b53415c34e86f850666e833fcc14fe91cc5c4b0d3123e08c49b2d64280eb2ae12168c2a4bf1d1cc098d78db393236660424272742ade1c8d853d6081191a7a468d17d4c5f2d9152917111245029234c48d1ecfab33e60e78887a368b27c74a71329c1c630d10c3415425dca814cf7735d27061ec34a65f95a9dee6d39c08a508590fe904f77377aab89b31ac8a19bbc6047084292120d03c4fb00e37d1cdf2455c1d650238c203f1b4399e322a80f3eda8345c1cfd081bc344f0d0ec6d2b1b4433e3dda0a46d08279489e226c8443d530b02cdd467f998666e9c8b86a36b707c69276b00c18430d234952f185517e5ec77b9a8cf070703ddcd2e11ee0ee68121a040d17d105f1d79c1d590223422d10f54c1c18cf9729e3ea78c94e265385926f2c78a98e0fbe545c674c154cdc5b0229421c30910c34d70c46a3ddcd027ca58ef734681233750df0076b6bc65970761409f9020793eb84f8ea4e170f2b008271a71c2ce30a58c11d17c61c2cc30498a2d1eee6f83e56c77b9a10f0b28cdcf71a11e416f1561d85af110ac6d1e4f8ea4e2613838ea1a2ae28251f2e23c7c8f1911c1c120f9701e3f1c2cb466ebb858466e1b8d30f16d78c90ed6978884a368c27c90c71ae24c4ac198c246308f07c78710db4158450d26c20b1084540891086158d270b38c10a908326ba06582c42049ab6040b2ad09b01608e09b366080663c5789c85840a0ac341c1c158428421197c51c2c2304344232c012aa034c3486da10135)).1
private def s27 : State := .search 66125 86268 61 3
private def z27 : Certificate := (decode 4096 (inflate 462 0xbd082b514d1062d43112478d2460407af0390f0b28418c90c445996109164f9c17f03c4d55105cc6d00a2848c30af1810efc7703d565470a64661870a784186d1266d9833581a7a9070a60418515200c09016e82d29c304116849302715b9e3026e5fed4f48486aaa48830411f28af0741f28b932212329f1a2a2c0848401f287bc55f7076f4093d029c43cbf2c0314e08b2bf89e3409810258f1a58c08474fda1cab3672e43137583243133ed60c09e14d60609f70b3ec28fb044f408771415c50553a8833a083e4fcbda779c420b6ac78d2c6040b23c6b6829a7e74d989b9192189eac1be104f8408e283d8a005eb041541694ab870320c26a03394f0b0a590f10613d4bccf4b724604c4d9d99e1090a541bb042dc2097080335e50578c8ae262b83c1620adaa205e9061d27e5aa7859920c69cf5cc19a03472d1f2bb387e4e9393a196f0e7ac11d5021e4501c2f968be678a2dcec022483147c2c789bc60476a89e3c2ef9216e269b838f228348a0205f1d39c2d3304192aa20b07e424268f945c1199957408e7080ec8d33df7cc29730433420351b4343cb076862651f1568d8cb70b3ac10f308fc011cf1f33c38d304394226a560d23e2a21be2ae1665821fa105ee1a9e52a787226093a560a27c228a072468473ca0cf1139420a5080ff02625800a1608dc810f61a2d8680dc71371c2e62800bc610a479591e1d004084614e1851550b5d)).1
private def s28 : State := .power 125 156 23 1 3
private def z28 : Certificate := (decode 4096 (inflate 588 0x2cc7dbb060d5f94b0a6cc134c20868de2c2d8b415b32b34c191c9f83ada1261ab95e22319f1721889ffeb4a94edc8432f692467a74ab62c29ea553644ca117290de0cd92fc2c1d067dc245687811ec1f0418a1e040e50c5c64878103843171421e042f03c08ec0f821181f041c81e046207c28103f8c980ff1e3c03e083803c08800f8209ddf0b2fc850ebdc107a2e3177c1c042e8b82c7702060ee043f37c1d3abfa236e043337c1c6a6f83a957f1d0b45c7c6f83b657f245345c32378504e428048afe3cc15fd2037022f97e1c3dfd9d60c572fc445aaf858b7f63583020d70206aae04152bc103c57820d15f07712fe3a8a8b860af04178be0edc5fcb8cb060792e044a2fc4436178215673399c9742f076d4082073c1998ff26464f13833830dd4f0212a9e049c4fc1c4887810c5df0764afe3a2a8b8bc5f07682fe4cb9831f53f113127e221863c11943fab08e047ed8057aa70d811e4a9677c553b021b37e6666e9fbd75061597e48d5810515f150ac082b0f9c95c9707194501e2f9325e1c25821c61051e1c0d31025f17e34393fc90527f8e8f8ff266c4f10edde4a5e14d190a0485214f31e08921fd118702022ee080c6bc2c95062e495109783a061237c029b6b8d796c84f1a04c086f126298e1498c928e15009ce6818afa42be3acb83a4a047184062468773ca1cf0e989b21a252bc091136592fe224617c29da3f871007f0e7cc851473810c3a0dc1fd10870205ade262d811ba4a9157c4441e23ee794f1314c08935771c297197d198a9d5e2a43133e79c9781f1e078be4c978731614c58207e369f8da19cf0e6cc11590211c34553a5cc8002d19bbc0ff3023bdcd6ab810b89f131c45c041d812cf669783a7a1214d89939a8f95dc027e7b92c212249f1de10022dc2c9b0a9c43d1b1a6aea89ebb)).1
private def s29 : State := .search 3625 4680 43 3
private def z29 : Certificate := (decode 4096 (inflate 669 0x468201ebcd8bfa1e35c10481e35d818549f70b5ec10ef080cc9d232740ab6142d8239a04a68101daf0e81c3cb12c18450d6ef822f26cc75fc44391b5c33e16899eba22e0d47bb9a6ef94b1dee683bc1c705fa9e9d3593d0063935070418d1456ec28bb047b409ad0202b5e1d31879d62c6c8216a188e23c6b367c8626fdaa1be760c1577bcadef1133c208f080c49d0e578a8ae0e9281082283f8682a451076428181f8208a285607c1125363748529235113e16f99e8822e37869ce4a8c67bb9a8af8884236b5f1b1ff366544d9fb0a48cdcf707174504d14078be3a8b85be60876845a21e5e9d80d230221626e43489317ec80830be282b8a063b66e840ce1a0927cb49f1e4c408cb5d68c1d9d36100fe329bb0bc60c1d91aa4bf3322cf76c5e843c2122786903e4cf7736a4e9e8dac628128daca2800744d9d304644d993042c421f1025c6079f864166ce9a8a80820c30a79ee0e69840be1a2b8686a36948da2d1f1e1243429c09a962b41e07fe54b170fc9d664f899eed621830524ebe4fcc1aef734589a53656c106f0d20c20670d33420f508ff14a10c4812126cf1822626cd1bc81fee0f934d4aeef5d8390f0b70418d159bbb7a04368a01ccf1929c4d270b58c29a3044458e84bf3eb60910c5b2be16bd9baf604ae9b12a0c1093aa6fa577b9a5df1d25e412f11464d9d304524d9130a04cddc70b68cdd471a11e2c8f1561dad0f111550980ee8133a043a8a07fd82788f20e108284207f166ec2db715e287a4eb189324deee6a540ab3765c2cf33d59c1d893678c138c68840a21a60841021080811ba7a77a9cb09d0456dae8695989841b043b420630d0423e66fb8a9de892c08c80f50aee1f610ea810ae1a7a840c61a7c8407a30ac8681e96af8b1da7ab796cb0cd0446e428c9e90196065812c3437184221e229d85a6e534345cd055a212c34a50813434a9080e461510d0252d7716334dc6f48961ea090560282043b8b06a40398b5802918504341d2c2b4106b3f15c652f47b000daf3325c7ee87a9bb5e664bfbcd2b6c0153096338)).1
private def s30 : State := .power 125 156 29 1 3
private def z30 : Certificate := (decode 4096 (inflate 580 0x61be5c8795d2d193407d680d864d5681dd742c70aede760b224c9ffeb4e94edc842f7692467b44378c98e0e698624afc04c623e2a71810cea5b66a5e336c48487c1f28af02acc1ef6e71a10909540810628515fb0a98c3cb60fa383e3ae981136b253853932e138501319552c418474fda0e7d762174499a87858c20c74a8bc29ac0830a3d7ca407264e9793a166b0f4ec2d972839c29390616d01926785a32c8e4830930a09813f2f1b46264e98fe8115e101293a1daf1f6bc44f3082cc2049141548a20b89004654282fc9173020933e2a19812ea121827ca6e0e8ccb6a044584062469f8da05d30a34c10a508adc41f1041e17ea61783b7a1211d88120c0e77cbc6f282bc54971305c2db3040331e2bc4e42c2051056f5d18978588a0c6092a18e7047d6becc6d8409228208a056369e8da289f1ec784b7f425580e22778624762e083096280c17ccc9304f86fb4c68840a21a029d2b05d5275c2d0b0425420108f97a1e3e078cbdead2c09c8055d90325e2ab383ae204128c2301f499604e40768233627d90118e0fbd09c80671646c2cd71f8e180bd0411c58d50a15c7fe21c900a958159a9f6a6fd8b82c5f2400c080cf78a9ee267b85b7608678440cd9141f15e040c72c5c4a97811345f0a0a2fe223123c08084d830c95f133945c2417821653f2b74e5ce3060891e0866ef0c24291ea97e4a8f3bc4cbb02058de0e0f2bc2d9506314951697838382f077f5e07302474242db19c4e5990230420208f945783be7b91e2b3697064698be812fb02ef96bbe5e77949de22258a0051b0ac51c21a0d27bb9b03b83768926f821f210fe0fc4dc761004f1021a90a484f042d778dd061637e3a95810a0bf5cd38ea80cfee9120c7ea8a929a10830d224cee5203192749c9d0b3587a7721bc)).1
private def s31 : State := .search 3875 4992 41 3
private def z31 : Certificate := (decode 4096 (inflate 666 0x5316614242e8f95f915999624243f5018418e94530418d189bb903c2ef8e9ee0e8e812da040f57d715f2e2bc7caf1182d289728481fe2a2bb0880ff1f4bfa48b170a48d46ef8982ec2d5830de1a424fc44291b5d17e5e27fbe9d313652418e9087e5b94302786cddf246dc2d9b042ec20332348f7c8b0a42c2a070f7cc68cf1d78c08eda8f2ed9a9090e5d82bc2e08d224c9a60f628258a02d5f1d15c2d4b0430c202f1b49c6d1501a52ce50377b9a5c0ff99a566e5a8b86a46a827c69179070c18411436c952f1b5397e4c677b9a02f070613ddcd3e138f21773a4211d02544d95b040cc8d3d234285e1c79823b2042386d6e94d38ab1e8fdd5c4183d76624242e0f95d795109124498a7788852468b67c74671a69c1c430d1f6921e5663c74f761124f1166f7735ccf042ec2167090325dee6aeea167b9d7e4d9c1061dc34ef082b4216d023d421757c31d84cf1951d854f0e70cdd271309c1c335d324581da0344189557af3a3266f99a1608ac813d20452847f44dab5040a1e7e85a420cd60fc2c8106710feacef7735fdead9ebc6047d842c3262f7735e468339e40cf1569dad4f2813bdcd44f9331dee6d47d4d1eee6ec61188f773470f352bbbd7605b39d3c2078d67065140dc6d0c2788ac2045084182102f8b276165b8ace9563e89365cf04284314a9f971ddee6aff8eed6f7871967a8b85b666e3383be26cb1820921a70840c21a40841fa6ef797d2d4f1676d86868c960ca74ac0b70803026b4085f0d097b08f1160408bd0a1dc556f489605662560803dee6b23c2d3b371dc4d37616bc38733d19c2c933709c1d113670c10410d3f4113b8ba5a7640ad8586dee68960f67eeb8fcc4ac0473c7d4f0ee96f44f160b4804b1682ac4733d19c4da79013c38233d61c2c833d01c1d3b90a1a09aeee6d480733f65c7e068723c3903044ec1deb073142a386723fdfe603c852d132c3b410b53d2bccd17f79a0ab2a17900ce2c258b5a0c2bb7b9a65819902360e95c85510595074d01f3b0a9551d3429410f93773c9b6e32560ac2b31)).1
private def s32 : State := .power 125 156 37 1 3
private def z32 : Certificate := (decode 4096 (inflate 586 0x607ab2f9d810951797cec0298a02c5eba39cf131cc08629f98738f90c4186e16e58531608dc812b2046aaff496171a12bbae909504d9f196cc092db5d03039b23412ce16298522609f0df1e2bf352b3bd76133eb61030913e14d3022c43133274305e2ad383a6204148c23e58378b1da145b8ace95e5f3b00fcce0d9b3e602795b1e1c41823760ef58394a09c503a9e1ca1822f634b79215e615442db52b1c302020456853ae1c4b8cb9e3b226031626179229e495b582660e8989aac062a62c0cb0c1859320c7dac94e0892c8d98db081245061140ac6d231b4713e3d8f0d6fe84aeeba3d0f617d4f11e07c59660c70862af98ce9b1320c398a14ab2d77b9acdf3362cf4170b6ccdd671319e414f1949d844f2913fa51f2f63fe51f1e14434a1a5a12fcfad93bb750bce6542479a148c08df0808c8d06d385a2614f1822a2059a3442005425b9f5b2750fc10990c5d23e16208322612208936efc6d9ebee168d9bbae0e829b2e6083186ff44d0d3a420a908cd16211d1484d98304604d80304154e95cdf3b0ea1654831e69de46f4094d0213c34391b4311e2280811ba14db8c8de912c15715aedd4218e6ed88b8e624def79820ca88486a4ea18a0ea28798407a36b58687e30b6868341eee6946106777736e402b9f96e574351c58f5376bcb674d5888ca24cf37c74670b58c2ba47e822b60ed5838ca64b078424df0835c21750216c34e5081d434c908d37446f3f1dc646eee68c80252072c1e625818c34180f9750d23200a4807d1615580630d3642031185fc58ad3d1bd22585a8214a7a17975b55d16155800d4b47cd06b161f458d90491308eeee6ec807b3f55ca68cb98b0fa7e738a99ddcd3950aa02b01f459b30764c2ed83e9f9ce576d53458653f49c7caa6129c38ac549e89e3aac0aa2c557a)).1
private def s33 : State := .search 125 156 41 4
private def z33 : Certificate := (decode 4096 (inflate 637 0x32bb7502376ea54c4ab1d41dad0914e17827d8416610128da27e6438393a08cd898de4d464ace1573345c75b37189321df2419c2d630ae91fa08ed83b560e169c1601c4fa9fcdef2fa1a5a4010900ba2c2ad10764014900ba2c339506655aa07cec272a2a413e2788518e3e58d12ae4819812eb67ca5ac294b04394204d0d0703e663b8c8de912c064e95a5f3b11618b431c5c1e47b0bae14488329b6aef7736a4e8b17bb9a9234bc6d770d05a3ddcd38c23c1eee6b4610807f4cb00d4351c58b5376bd72684a854e0e5072c1569c83850b6081b27cb88f2843c38f7155bc90af339c210273d1ac087f143dc20fb086540bb5fdfae98d108de89e7edb8a8dddcde9007240a583f140209857489d047ac4caf2473cc2da8ad10fa1a4c8419210b0810ee7e5b8ab5ddcda9012a7a978eb9ddcd79509a7ed38ade80d43435511b3b1d4584516cab372146425517d16264dccf449d952097517458e90a49c3a0085b6ada2c549ba9e8f3b22413e2588528e3e5858daf0c954548980562b02c1b8d45409b902fa86230979007a40398b0fa2d312b00c871301c1d6b0b25ca6a887b7a1a06822bc90cf26b7a46555b581d2088989b1e4d74062b244c0596cc5f5367c74470b00c29770e35c652f2473c9a62615c41949b217bb9af1b4cc6d6b0d0583ddcd28c22e586e8536dee6a96036684a82316d75442db56d16992c025184fc80352018c59f30774c2f70708430204bdc5d2d09465cc58853d73d5a766c821527a2793470c0a583a66169394619158452daea887b7aea2c449b89e935a0cac617004129e5d864b4aad8199532616e37b9aeb4349fa8e3fb72c2cac0002d429970e19c644f489dda0c0a983ac60eca5530447155582b780155c7ea884b6a32763c8b4710d465cc594b6baa21edeaa8b1126e27a4d68b104b0016de86c3229562a9fa4e1ca37b9a6b4152b026b4152c065c390eba54c3f10e4a82a61329581d5a052cd0eee6a4a8560b0b154c300)).1
private def s34 : State := .search 125 156 19 4
private def z34 : Certificate := (decode 4096 (inflate 933 0x228b3ed7f1d7b45c2a589d8f802ff921da2e057dc114b091417e4c53852120c319f0c6280166c1154f5840012d0202c0125022dc20069b83da0d11400876081293a4a4e8e37cb4df1e3eeba385719c2c3b0a76c1025274e49d146fa39be3c5dd740d1902079be485b8d16e0e318a0c6281093a7e46804d40a64ca8401d6f0e56c10e70829c200ed79435e2aeb8d1ae0e159898097080a49d3127409d614b58226a049ac0c1558041bca1af1126c209ba58a0aa2805cb0355f1e55409550232c208b08b416014afa3abe5e579495e1daa0132e16a58529614554325e3e629952827290e13e788f5cc5c908f8506e42a917c1d37090a8de08786fc45c2bf980360c406fc55f5170087642832d45c38d7820f95f0b3ac850e55c1b2a2e3457c1c04f28b82597020432e042d17c1d28bfa212e043117c1c5c2f83a617f1d5145c642f83bc17f242145c2417853064280402fe3cdf1fd4de7023bee93d2143ae60c7b4fc4472cf8593a42861cc181eb38102567020a99e09689cce5db090b33e50bd83095df0743afe66d790a1d3bcb3bc1106bf921da2e0436c186a6f83989bf113a37e3e4dcba360c486fc39072147bae042757c1c8e5f8ab6a2e3557c2d9b21402e97f332ac8510ab81068af04712fe480a8b80473214ea5e080114fec4b7b62f342f042a17e5645830782f040905e08502fc3803214fb9e085fdd0fa428a79c095f652da7e22734fca0730614fe90fa97645c5dfa0899e08b3ca2322e0574c1ad10f9cce4ae698117ec0037b9a5f03f0291e3257a4cec3d2a0381e66238715814c5cb052369427caf105ec4dc19993b125212399f3e2123ef1b0e1430c1f040d6970424711262ddc810c485620b105cc61112c12a7e60338201d2704496444f1304e058f1af30b69e918114a9d5e2c43125582bc20cf0816c504b1400ad60932883aa148b8f9ce08f6848d53f2619c2819061b600709f97e20dda8bb162189ca8376084b84086280e57c91971365c1c41141548a20fc823261682ddf814d090f93e57ce494244fe3af01daf1915c1d45024140810cfa493e489383c0620f8821420891848a0bf1d5cc08b74eaf086281e91a72468967d1d9f2f53c4423184583e3b1070410645f8e816045786246fc3d8226a0427868158f1551c4c470b10c288304404082b35411e6047e8626ea0b58220a05da0211e2a4389a0e16fb8fd2d1d2c0ace0c04d847e0391b4723e4883839da08cd8d35e482a82ac3fdf50e461094b4135e5f464ac70c1d13f410cd0412c5b701190072400ac202268152c4d4c2618209624ceb13136687858c3775070418f14560418a1f203c4c0302033de22338a0464e9193a3cdf2d80d28c3044a4d986bf870266eeb3fd251eee6d06f301d831bcbf0e6b7ed63061bf317faf5bc681b020785e3485811de1891f00b300668622c8f13da18ab2c3853432f69306a26b0f2fcb0be5530bcdab00)).1
private def s35 : State := .search 11875 15620 139 3
private def z35 : Certificate := (decode 4096 (inflate 456 0xb03f6fb823bf267783b9e12316fc79d7091537e5c9b8519b060d81014d70446c247a5f982ae085292a615f11364950a8b821fe9c73850720c1467c65d3026d5b9936378c089da8804e4ae638387ddf0e2f4182cef8ca76043e6fc915b0265de11b0251c24206f8fbae08086bc1c3e2f8c89604b1848431c1c8316e8a348305afc44c623e53e42343116478d6d02a559ca0c7b0212b7e603b821b64a862dc282d7b0dc280d061797eb8d7838795f111117e4c0b853f20c2bd0a660486bc3260428d09c6043389322d494848511f2bb3d0556017b4186cdf8e8b604246fd106f071b97ea6d78596a0c6692a01134d36418634065a9e1654f413e3f880ad5551d3aa9c20c6cabce21e5808fbc4d06081be50eb820655f2935c118b0913788f75179424384f95e21b9af63c4f6c0fb33a35f669944180c3d9b5e2675c095e3465811a24a9817c445d803f43112c789ac6045aa708e1408cbdc8b157c516014d7898d6040c0bc68f3022dc3139e014600b59e23c4f366ca76e4217bbbe7cb022f125a12214fc98a70a7260fcc06af2a2123289316d25086262b15d4021a12264fc99270a1260f6c07b9222122cf55a4810c4fc9d0510601ba188863c6b6805b9023947d852f608ae81066708651c299183e081def153dc69770b4ec1262560fd60493e3bc20671411c502d274ac0d0050a8aba04478416e10198198000a681401039f)).1
private def s36 : State := .search 11875 15620 101 3
private def z36 : Certificate := (decode 4096 (inflate 511 0x10b70a0b418346f8ca3604e3bc3d6c6b58111a4a9e57c55ab7c0ac0843e26cc244c5f9712e086492a0d8b021a17e3a45811c24a8a9d441d10c472de0ecbd98de344d810e1bf300dc280d9275c100eab822d612352fcbd570403b2e085c92a05a5062a495189783bc6120645c10e1254282e08c1848aa85107fc20083b853daf65b821e64a844dc10a3254c7bcf5061b97ea6d78388fc4392fc98570a4541843e21317e3aa58103c2f1362c08d1254382e08302fc740b02add05970812b7e5a778583b186f94b6e0811f7a9a0c14f781a0c7e92a11d70476c2457e25ae658b09082be50cb822e732a9d7a5e0e342fd4c2f0b61418282f88a0766e785c02725837c747b02030ee08fb848b9bf2f6dc10cb25489be227192a1837042f49508eb8536bf8af8cb5604b5bc256c6e5811324a9317c554b6362c0849e260c24605f9782e085f86208f3719150563234002def1a3ec0816778d176045392a61df111537e3c4992a286f1a06c08fd25423ae14dacc2ae084a92a1457043e4952f8e19418745f96a5e0e3cf10a0bf3005c2805061fe0047852cc081ea785a56633936c3404fd810adbf477bc1c52dfa39de1676831b64a8059d340d061797eb8d785b6a0c1157ca4d7040e2be1c8a8305f1c32831d24a8625c1113091e789c3994742434cf94ace08c6ccb2aff05a0af23680400fe60fb8219e4a865dc299d976dc286d061937e90b783860df111d97e606b8506a0c2d2fc74ab0272de1cb021317e48c5810c0bf49d3b3a121667ca567040df50244f8c8260482c8c8a82ab38cf5ab03)).1
private def s37 : State := .search 14375 18744 61 3
private def z37 : Certificate := (decode 4096 (inflate 507 0x5530a4d4850e29c609e14d290a0585214c09e08be1fd4dc702038c706a88b8448f0a7248512c3810981f1a6045c049d810f1bf1d7ac085a5fa995e0ed9848445f1f45c1037e00e33e2a19813ea1213ea05639392b24e0e90811d53f2b2ce49d3062b6e99521433260c32e828b28408b8ddbf1e4ec247a5f9332e1452c1166040649c1185091fdf6e05a8626aec5cabdc8f19ea152883044ec1cfa9f8c8b22e0c19c097b65730fe8823810bdbf2446c08d5254382e085b86253c0618625fcbe67a535a183ec1fe105f840ee280877cb675105ec80ad792cc1849fa4e8fe921381031ef1376c086a5f92016047bab94e087e8624eec7c8626fdbc1785357b04059be5eb7940de3f3887a360ee589a0a2e1d73c29dd21441cec6a08b84fde32831c24a81124188359d1952188da62fa04238a0b6280275c68d70b6ac292b041541620d28221626428b84dcf0a4f4851873812ec7f2624d9125061ee8513025e5e382b084835df1d6dc2c9b0436c2023234f77d0b046548a20afb6a00f69f8cbb22e3527c2d11214abbe32d5b1f98d94efb1f6081093a5e46842bc398b04414084f0d03628b0091bc682b022dc313a4f8aac6c6db85836084584166100673ca0cf0e74c1095a5a12ac1c67859e20c5af959812af9725e1c05851e608168da6a368613c5684c3da2e21214ac046468e17c74e71a59c1fb4298683d1f2d9d2c181090f76c830813c341e4fae13e3cf8817c270851bc44371b4633e3a538d24e0e268686662600219e2a5383a1204b8c0de80022868341f2d55809635d)).1
private def s38 : State := .search 18125 23430 37 3
private def z38 : Certificate := (decode 4096 (inflate 599 0x541ef7357fdc9170524e0489b2a8752f88b829c7021ea3e26d88b828c7022187e50d1bd946c8c490a304702410fe4ce1b2063f6a1bd8860c620fc65c11706a0e0415ea913bc6090a24070214730801f8cbf6041377c44cf2548bbe225b92a69df0e6741852df92076041b37c655b0255c242b0387ce4bc6f9331e32628b8a85f07502fe48bc8b879cf0421ee8ad214899e081863c29c9214590e04b8b29564a8062c242a2f9422e08c1bfb9e34d9810371af2bfdcd79091bd3fcc5a8626aed009c98a1a28868915f0b5cc8508a583188bf113817e56d9f431e086c0fc557b021437e3a15813a6f0598129a121d27ca4a704055a82fed50c0951090f5418106285166b0f37c58410d1fc58bd042a966682837c4df5170d35e148d90a3157634ec08cd25433ce146ccc18e14e8e6d41810617c5010ef9226e341b838aa28328a07a469a91a2a0b1071410172c03d0d152c15c58cd0a0dc7e005713d1268726fc3817f90dc0822ef8ab9604fe848449f28f22133286811d6101c91a63be9985066084ad7574c5160bc803b2015c5847160d4804b16912bfae9f5bc29d6f73436e04399faf2428c9a1a64a8749c1041ea5bca1af1565c69170b5cc100ec78a98e0e888172220adeba12969d9006640238b0b62c12900aa44e08223720ad8316a6ea68b82a687592a22687ba757843140b48d392344b3e8ecf97a9e22118c22c1f1d88382081e9016a084a823960ec583c8962abf48de26577734b1c0b7b9a50f0b39fa4df1d25c1c95081f4344d0d08c613d184703e3d3530b2e1c8b8a85e3ae796ef0533f1472654c6811327a8b83b5204158c2341f5307cbc0f28a5a36580a992c085047cc1f780b9d91610269f8e609fd0583e4c079481e3277a9cb02b2098980e90a2c7c0690d0352d152c19c58b50adc07e400c9605a406a855d40946452ac0b35)).1
private def s39 : State := .power 625 781 31 1 3
private def z39 : Certificate := (decode 4096 (inflate 708 0x76408dd0a2a9852b3d59c1ce908fa8211f4907cb554bb9006f0e648408a1a0b07cb6c06b888861a178c26e308947d1358478885a308d07c9a629983872368c27c75c7073a6961bf508c613d184583e3c28868ab8a238896a11da14c341e8f9831e1c518263c2d184d461120fa203e4c07888aa74af6f9d8124f9309e5627871c60898817d40a878c90e264385b061441823030342602e204d8b8c34231842a1e23bd30420c10817c59bb0b2dc578a0ef988e166182122100f9604e40568223634d796c1561a61a4341c0f998ee3237a44b02d2081960311843d0d0657975512bf13d4105316de00156159aa154ef73593e6045830502f046fe51b917041ce04bbb2b4c7f4419c08fc9f95ba704888b8057d0612b7e92b785b9b9aaf959ae0815c730b9bb136418d789e726a123ac024b329c84da2725631c1c180f96ab6868c75d8c15170a19e087e0fc7d837b55c29e5060eec4690612687cc318932ecc3889333947d850f6080937c7a710f5ac1f7bbd28420050179411e2bfa206e04572fc7d6b061bfe81cd78598b924f9594e081847caebc48acbde2a3b83a9a04368a09a280325c4c97076548a940b88a4204188c23e583f8b17a14bb8a9de4d1c3545906bf9205ddcd05bc106a0f8591a0c4292a34cf1354c08cd512dc204314042beac2f8f27204ec810f61a0e27c9b3e89839c2105084042308b960265806a1a2258238b1ea15032d5682b2065afe912c28b7e1c2bf4a0e04529b996042e9fa620c0f37cc1af292bc64171379c2c33040391e322383f4620aeeba017b0b1dca28686a1a22580b9a0128c8a82b7652bdddc81f23f975197a5fae4d0cf4eaa2b2fb6d5cc50182f9992609f0df698d1081443405425604e402b8b2b60ef5859ae1c2b88a96270558336d6bb822d6c2d3852afef6a62e2d6f1573bb9ad2343a9e23bed31a2100e03ca40f193bc7674ab0195ea734054d031200fca85501588aff26f96cd0ab080bca9e902264ddc707e886e402b8b33616eb8ff703120084805d16adacc2eee6ac6d0d6d534343b2ae88be2c11900d62c9589de80b6d46cec2a55425b5790d0a4610f434195e5d544ac7102625bc90af3380205170edbb2a74ab)).1
private def s40 : State := .power 625 781 37 1 3
private def z40 : Certificate := (decode 4096 (inflate 552 0x3b1e326383ef823184583eb80f97a1e52878aa0e0e1598966b40a27d1c9f2431c2c630432420160f97a1e52878ca0e268385a0608159c3060e94810861a178c26e308523c5447075840839184603e8e0f9781e514b45cb0153a5737cec0309c69c7074c408a908324202d184483e48038395a08f589b5e4d38306f8450d0b46135184352d192c04cd00b033072091083042033201ac5863161571c67165ac1d8b0b39c3aea52821b208e989fd09904329550bdc0391e322383f2025184703e5a0f9801e52078cbde67312cd686eef8d2dddcd67bc10b53d1245c252075ebe68758620bb06b8410e10228a09228178da00f90813434188fa483e4d0f2d568128fa27cc470b30c1091080603e5e079452d172c1bc589d04e2a0e3f4b5fbbe16dbfcb2e04cdb59c60c1a902fa1214902b3273b3bc20122f9839e3e678a94e269385ac6080703c392b352c5681c8f9230e16a1850860850840821a0b9601e868a960ae2c468506e3f312b9bd7624869901f0a20cf4007f8e9dddcde57c546eee6ba3e51465b53d2eee6dc8d113420c20391b4108e16218510608fd89bde5d43454e958df3b00d071341c1dfb0b5dcae9685a1a32580f9a01a8c899a0aa64b0404d939062f4dd630211cfcab046ad84cf29a32961a089a7586d3f20c10ed041ac58e50a9c208ef241bcba8c969004a40398b0c62c2ad13b6d617872aff3acaa2e21a319f806086c9b8de5d6f52c584316156883d201ac59ab0772c2d170e79c5744259f98608c5b0d2d212076c1d336ba3232680b9d8aac0030bd22680b9d84e555b561f208cca325e54a583aa6c36d474ec2b6c0dca83b2a152b1b361b6a1adeaa8b5d055162a98527f79d8a985d9)).1
private def s41 : State := .search 625 781 41 4
private def z41 : Certificate := (decode 4096 (inflate 744 0xa261409821334b0dfa82c1f2f43c3883041fc58bd0a5dc54ef449605641354dc752707f826205f50b4612d184381e320383af60e4682356265796f152edd4066911021243429184fc803d2012c58431698a08870756c2d571faa216da8e9dda0ac0b9a0524042821d20865ba8765454825d0f104561972c3e868ba1a0a47cbc8f2843c384304de8821a05a5a2658278b1da145b8ace9667d6c3826c601fcac0ef73524e043b9f8520c239fb020c5a9eb6e0ea5c585e2a177735a368723c4541022f42977155bd1e58159c1ea0e988108a1b8f0483e4c079581e1c7b8c9de48b799bae2a57984e0b8be7675936bf8e80f16d3851edee68b1336d6978ab5ddcde8da4a40c4810867ea1822e716078716e229585ce1171e20420fd04274115b135bc75af2eaa21eda8a82ac1bb6173ca286b5868366848840a67ebb95d5157161b4fc571953bb9b1200dcabb80c9602e681c9018a084c822a6276011cfc0304394ddaf2faa2c62cf9c5d510f6f5d4586560025191134174585516d505240e585bcfd33b174fd670e29fde77684094e1c989d829561595326262777346542a582c626cbad1a21465dc02fe6a38d08e0fd138420a108084611d2c05cd00d544acc4ac0321c4c87077ec2d3728a321aa88b9d82af404a5a1ea88f9d8da2c328b471041797db53b2a06405603c8b2c626ac1971c550d0783eb80f8ea0e1601853ee1cbb8cade3ad799a2e3f3842a1ff2b783bf716f795d2d6d1407cd0e50812cfc230a65bdcda0f9239ddcd3900da7e1b8732e233a601fa147b8736e2a37ae4d011340dca82b960ec81710266e2c8f0e15fe65818902d62617773724013952e616338ade80f4643551173b134584516caad71743435514316364dccf539d9d2084485256008373cbade9595056e87c9bb9e5d6f55459536bb7a16d805c326a545545d68b10a51cacaa8ab0000fd0a6dc38971573d4e760c9d8ab2a1090056543c8b2c6278408ca8691632edcb37504cb0571614c58b90a19c38271f8e21a86bb8b3d71743435514316364dccf449d9d2084485257540f9d832761e951a2156c3e4ddcf2413bb9a32a164fcc72bc32d22dbc03e191b5a152b0793f71c648eee694aae81632fc42d2a0a4ab6e652c7d0b10428428aa96953460ea1b0f5d2a58158298a5540a58cb00)).1
private def s42 : State := .search 625 781 19 4
private def z42 : Certificate := (decode 4096 (inflate 569 0x1b953660e6e67c1132bfa482e04630fca543061537e3c204fc9a06599d83477362fc8518d39b272428415de5d7046ec244e5f931aef2ab8212a4a8145418852547a5e0ed98481c970432495084b823c6120d0bc2f14b4848bdab002cd6804f9872a2428741c295b043d4204d0dc78108f1961c1d6102552de4000e41635c552b8de6651851460888b190e16c1854712b070cc6133184783e920f9821e2218e0470c2e1822c205d12457e388643cad0f1941c1c1501586f4a108016f0180f8f401005530c3cbe3e761751f370945c10c78d3c22e1b43c28712140ba242803107e32e08b8b81f0b584850078ef08242814048521d57fed5ef072bc95087b8216e4a893bc1d4f09020ee08fb84811b7040a9be565b82058df1f4dc109325470de0ea3848aa0b4155a43931b4084a429613c11c23fa384e040438e0c31170d91e143490a3147021a23e26488b809e1170730e043de62507f4421c08440f85a02429777c44fb254017a4a8a6bc4c6b0235495006492a1917040fb3e56f3823bb5fa79d5055a677b9cdea552e8f9d808eeba6149185155072f71cdde3022d423ac003a423ea0847d241f2dcad0d01fd1f4345d0d09c6127bf47c7b8c1adff64671125420530d07a3e6631826f95102eb75b1e00dece0ae4799b2608c4810ba1a0723c64471a11c2dc30a70c11a17c01c4e74b29501c4f1f13c39e304f80ea1a0743c55871a21c2c430a60c11410202ce0ac108da198f19e2222041a8c2241f4407c980f2b03c540707154c95813dfa3e48c3839221038868a21a188c262308f9601662580f4610c8788a82044084102102f8b37616db8ac156038868100f157bd4e58159019a09a201ade5f434f482b6b00e480ac2aa12c0fad81f97cf6bb70bcdab00)).1
private def s43 : State := .search 71875 93744 59 3
private def z43 : Certificate := (decode 4096 (inflate 463 0x245f4423c4d2302214312176134f889e103c4d830234627ecc0c97da6a5b67cbee06a8624aec428627f859d6c5352182ce1221892f6f60611264530554a54c1061804e4247752f30d6fb673155d870a585ef72908308a24cfa6072b03f8a05e4e9793a35df245dc69771382f3d0f1149424317e3c418dd4574418b589b398bc3664c5fd0f1ae082c0f1ace122189cac0fe28011ec11dd0257408cfae98c3cbb2c009120c3fa91c604ecbc6d12991b13e2121ba83420c1107ca2d21207ca2eea0848c27c6f84009770b4ec283b047b40a710f2b2de669483116188db983b4098830591f2bd18411f28af1329d72444241b4c404245f140196e265b85a36140d8202a0b105948014a7898a60469862489f1904d8fcc6aab88e1488c930e14d08305aa07d8233a04398a02d5f5c57c79650269408e30881c3cb134008520c24a033bba048317a188eb50288f0b046efcf690f49d252742b5e1c158234a04308a02d9f5c67c9b14d98386d1f29f2332123df1a8ef2f78cb6e0eba8126a040c17d205f2459c1de9023569620b0664242c8f94e8d4999534089b080d48d39df2cc29330435420291b4acd4c228831ca188eb30355f2f2bc390b0a7cc103d1b4b7b04f0e9a984a10617c5000d281186101d8da66368124c2913049c1853b790bc64e7074640bfc0827d5b593130011cf1519c1dc90252408128f96c15800e47c91871361c4fe834868a98b5d)).1
private def s44 : State := .search 3125 3906 31 4
private def z44 : Certificate := (decode 4096 (inflate 854 0x7f0d0fc80f5046cc1da3072c411a313584a82d2a1a45956f76ea16068533caf9cead7e35a5091260105091ff8dc70a1c60fcc04d1a921229f559cf90c4bd60e957b9112af0387958270b1dc442acf8cb6604394fcb4cf071327e5b8d796d7ba44e4d5471063351561063a7840f1ace01cef1112c5029274acc61e58960962ce9848a8bf2645c284506107886a9f970ce087d8626fa86e86246aab08306b8401810ce280937cb4df1e7540955023cc20b3a591529171953c91cb020f0be328581306121b67ca0e704596657d022dc202f234ef7d0b0a7cc10ed080f46d1a4f96aaa94938730e506b8506b922f8aa96043c4fccdfb047340975022cc20e3081bead71020f7cc471a61c4e20b49500cab023e495278e784185714058be66698221204b88119211d61243403352daf9d81457c65f302796d5df2f6bc44f70d02b1e32238d30e16218510608fd83cd4b01d93a424e8733c552707444083f2013c59db0b0dca28c95ee05e368763c5447074040833201ec596b0b81981510224420372007cd02520196881d2c05cd00d544adb00f54417d05942580d22c68852860e248b2b5be760111e895a052a982438aac16560094a88325421ae08a5d969ce90c46bbe926f9335e3e578ca2e0e0e27cb98f0e68c28a304aeb863407ae0de167a831da4a8715c1115b5a615610308a0be1a118da6a368c27c7b8c1cdfd0956038720e2aed9596e14a6830755f1534c0919b237cc12f0e74c10750d0b46135184603e900f9852d0b354dc78ac1b17ca1270421c205f0d11c34148f97a1e1cbb88bd6162b8c8aa64ac0b48d0ac78c90e268383ab6166b8722e1d03302220440841ba085a823960ef985e580b46494803f2a1345aea42821d20865dbaa6165542f70135a1245854cd8708e1cc38ff5d14ab4bb7500c18981e5aacadac58728eba14b2be761164a92f78720c368933ddf2425c2cb3042e420120f9781e514b44cb077163342a6aeb8ea1e3a07a456854b93eb6103612dc109f0c49d55ab0476409a9021143429184252d04d7975512b312b0bd760261a2e343383f20fd0a1dc3957154bc75cf2681960510d044b0392031410990454c4ec004a3222682e8b0aa2daa02dbd332a0a9582d2a2ce580fd74375d212aba2f9d8076f9d8aa8a55305070e01c7cac2f5d83d7ced137a01f295bc38d304df7205f160e4b01b3402cc4ac054309e3e47872ee32d7ae4d011340dca855c72b410c5046cc4ccf1d13cb602c179c654f2d9d82b080bad0d22cabb415802652c03658338b0c62c6c850ce1c138fc7106e79209e4d864d4aa008363cc30c952b0152b004016208508515504b1db9952b1c)).1
private def s45 : State := .search 3125 3906 19 4
private def z45 : Certificate := (decode 4096 (inflate 617 0xb9d972087527c116f9416c08384f8ce75110909c9d2d2745abe3c013ac296b044d409358180ab4cf1121c20fb080235e52d78caae26ab83c0ffc1893a1daf0e5ac296b040ac8d3323442be90af8ec15691b451be5e37871d6086d8413610062bcacaf1515c69970bee04e0e1493a106f0e3ac11b5021d45018afa42be3cb28134a05f89c181f5021b45027234295e1c1585056081a91a4a468a99300eba58a0215f1d65c4d97071c4505114155e8042b83aca04248a092280305c4f8e348a0385f4417c7ac00142c290b04adb05f3042aa09653288322088b922122e0c23c68f70776408f9082a6ba38f3971260c8f5fc90933614724aa5727aec04698115a1074840ae2c368b0b22c91838d22cac819607cec1afaace5ca7578e9a8e1581bb04524090d0906e35550908df949060a13e57880da3e53e456424573e3554589090823e515e5c6d50f1a50c081966786cc0f1399528a30a10c2939060d33e50338206c9f29e7196ae938224b23735e4246f3e66424477d51c28d18348c080b5e4c4244d7db91921891ac1a2aff69ac3cac0385aae2a45812861217f00719f190cc086d4064e345940675cde90906a1e16e083042a05d85076081093a7e468957d115f3381c3cbd34054ec625f8ea96041817c55f3024f42422cf95f3939997b408c7080cc8d3ddf5cc28730423420251b452aa941388b9764978598a0c1ef0322121d93a6a4e8957d215f260bc44291b47a3e48a389f1294c38732a0c4292a10970470ebed47b8409a28228a062469b8da219f1e1d43423184321e3f0f38458189789b16042dbebde1c958208e1a148da42368e47d1f5887888567056085f83b0465408670d0331e2a2389b0e16c18520608fd83ce0c0ba8118610128da08470b10c2983047ec4def2fa5a2bb20309c1f901f9009e2cad8586e51464ac70c0608402a58119016a09600035616cb8fede84ab779d9ea55)).1
private def s46 : State := .search 15625 19531 31 4
private def z46 : Certificate := (decode 4096 (inflate 616 0x10450211848c82d81d8da8757da0a46d08279431e226c8440cb12c0ac6d10cfa433e4ca788862368827c75c71371c1c55d925c44dd080633e5ca78fa9e32538994e1649bcb1e2a6383ef951719d2bade8245c4c17076e408ad080f46d04538592614898221204f8811b2bfd24440b8c2aa12b7ae807e408dd083b420231b4593e4893839f2102e868db491848c611a0f8f4d4acef5d815cf1959c4d6707ff12a10188da09c70b28c2823044840b7a408402a74ab01b4e26d383a9205fd0cc61040385aee5143464b04716992c1c9021f43423184301e22ad85bae3f46455e80e478a90e0ebd839ea08d58995e5bc713c585b160c482ea1c9002954c05950980b04940841140bc6d0e6788bd2046a8412a11da14c34311b40132103a868311f47d643cf1162cc2071141445016cf97b9e1c99820d61a1c8da52368c27d209f2e63c442d184483e4d0f40c1d15027940851140fc6d2fec33c5467076a4083b184783eb80f9301e52078abde3b4266c4451141845012cf9819e52678734609d117c583d201ac592b139d30473043e4238c288682a5816900524015cb0311f3003c7e9687a323a680f9d85638602d428570e79c54cf2680212a887b7a1ad80a9d854b13130116105984062468b67d719f2419c2dd3043e4201a0f9801e514b46cb077163342a6aeb8e8ae0ee28130a0437d246d2d1b4311e328383a760e5a8225627c54bb7500dc812b2058f0846137200b48053161745a628341c1d1b0b65caea884b6a2a762a80ac0d50442c4dcf1d53c9be2548524e1c553098e2ab2d10152f0e42c29f3043d4204d0d11434172c0ac803520034e0b00a27d111f243bcbe869a9004240368b40cc0ad83a96167394db5096f4ac0106e7975bd2b2a0add02d2a34428ac2aca804f71fa1a1aa88d9d89a2c228b71cf90432411e31a23cb7e81fad06a55740b6a802638710e3e560315514ab009952b1c)).1
private def s47 : State := .power 1 1 5 6 4
private def z47 : Certificate := (decode 4096 (inflate 735 0x4bada5dac4830a11c7cd6bb0a461252a1a41d54ad3b988776103c7edaa48b0745f155d1f5b00d77cb88f2903c652f2d552fa22848111a144b8ae101d5a10459560e5f3b165226b9d8471428420b9043017e3e648b1162ac68b83ec4fc817f8690d0dc80ad04bd29dba806f408e908204207316194582b2a0cca8aae18594e3f6f4296ab40213d2276152c1e214658197cf6b0fe88e2ca585a4e22998d29e482796ab7ae8074c2d272bb7a14aa5b5f3b02b2a19459130bb601f0c969515515055806e541d950a9792a17458990a19c38a715c275d0f6d4bca8272a15459530780accfad804cec751619458890a71c572a199507a542c8b6102d2a1a45be82cbd009cf569d83a76159515209002babd760f9d82676268b0aa2c448504e2b015717cec0253d1e760fad05a55751e4586916ba0922c5530c7100b983ba634a79209e5d864f4ab700c9d88a2c2c8b1a215f158c1d230bdba4626ac15405801e9516208688240582238730e3e5605316d80121c5560b25582bb25d6c2fa6c1d9ba0e26e77735e541f59c18682f83bee120649c1149091578def293bc65d707154c99104189f5b0940fc1d699367d589f3308c1165184188e161182698aa573bc7bad8f0583e5bbc2dc453102df152be6182242051c2ccd0128fa26b08f2b23c5447070483e5c078fc70b93400b46099acd69b4c34d5b0205055dca804c389b0e16218508609bd02c7108878ca0e268385a0609684281e3e078c80e0f5b560821a1f9002954c37bccf6e5615441d3113ec311ccfa9eb0aa838e8c66c3d82292047a86872368613ca44f1136420d908d500e0e7a841ea1035d5a12047c8406e309b8c20662798b014cf11ff1aa104a840a61a29868423680266961a0c47d2359382b89e6679821da10338682c9f3324c11090242408b908364204dab4440b4c159a9e22c2f868de1a0c67cb94f0e14c10630d0fc612f1846a3ea68f9711e22168c2341f269a95c0f1e5640999021ac34391b4209e23f03a420e908fafd42d879a960b5080e46d184f8eb8e0e74847d71e1c8c252308f9601662560513e5e27872c609f50d46139184403ead2c09c80550556037e623839fa089d8d2de5f434f482068120c10771623429d715ca80caf2eaa254aa82a12bd7adb6a954d6bb)).1
private def s48 : State := .power 1 1 5 2 4
private def z48 : Certificate := (decode 4096 (inflate 441 0x1b788f66e7bb0ade32a05fc4c00bf838d44f024287e0ef15fc91b9170a29e0845ef1424298ea8ab8a419bbf4d6bb0d49d6b143ec20a4eb9e210487f9415a78815bc8534378218f745c90a2047021873157091c37e3cc984890bf2f79c29398264c080b700b34702cac4dc02a5cb101ae15b7643112c78d2c60408b5400bd6609a3e51702b43110c789f981a4785c70e912608e3768f95dc08de123c4f6c0923c4e44adbb8218f13f30b7c6a3850a20c0ab0017464a862388f1a48c0ab6ac097952302525ff080c23c6b3655308220c59804e4ac037dae5f4d73b0ce1a6684332043265c5c40cb8b80cde7f96a362e1579c18e0cf82056385b27cc0253c57365ff1e16abe165690a05f9fb78f358f0a1e7ece30608b1e08f61fd24c70282af08f041a74123a94245c61d040d95bd945c45c14e38133b52388b82cc70287b92ca2867c2c0dfb74c181cd3811993f2b34c187bd00e29e082127c2de521411922e1d13c10c89f888d09f132245c003ff737acaaeca0e22e0f31c096d942c45c04988b830c7021f23e34e88b8aa454155a6a0c3cfd0e19f134645c10338117b743a90a0c69170f29e146a90a34a702030a60c0b49c08d89f88aa47f3024c183c2782038270250d941ae3810efdc23f73db28588b897dce6b2a1b28e88b83547029d50570af88bf6625b9a2f96add47af4d6bb)).1
private def s49 : State := .search 475 620 127 4
private def z49 : Certificate := (decode 4096 (inflate 556 0xa36087d8417610072bca0af1555c685707819d61a051bc5437075d4086d1413450062b8d0ae16e58539609d904c10c70810c5016af8e9ae34ab8388a28228a07a469691a2a0aaf63c44631407abe486b858d6085584046469eefa961425827140ad7870d608ea810ca280f17d245f1e4940925029895804ab85a5608798406a469aef91614458540cb01e91a192f0e62c298b04b41580897871161445825a0c0308a082280a55304f304560b274ab009360843840fa280d57c91571355c1c79141e4502d234d48d2b032b98e0ec6810fa281791a11af0e2ac292b040f48d2d23468beb82f96cc999080106e0eda810ea281591a10af0e32c28cb040e48d39234acc5066b83baa04658404646854bcad2f1138c20a3089896018af9725e1c65827e0e3080305e3f0340a9609f80a48d312341580048b83b0a0482815a100fc813f2e2ab0339e3e9598960146fa39be48eb83b6a0475d748d08579425e23f824e9664b1c3b6a043a8a0315f2f2bc38cb04fc7e00c178fcc504ab83a2a04798406a46844bca02f1198a01650234c2039234285e561788de8068b83b0a04208a0fe1a0a80ac0411407b3eaccf935b00673899ce26ab05415580235c1d5502114503d234325e1cc5853160815819605514042be4c978729608718414787032c02c5f2f4bc398b0430c2083080571c5114060be48f38d3ce0f600102e0ebc8137205f113c344f0d152c3b20016450122f9705e1c85821fa107ed7658048b85a16087e8405e369b8da2ac00379c1db90213c36b6b013c341ccf96aa980568e1803123440be48f383b72049c8148980bc810de1a0e67cb7080967c7554c05965402b9821db5db72b69561bc0011a1055452c0b331)).1
private def s50 : State := .search 475 620 101 4
private def z50 : Certificate := (decode 4096 (inflate 594 0x25890a296f1a1ac08bf512a67a98f68125a04072bcac57073ac20accb83936104de1955850204abe88af9315e3e5788c05dd5f6ac28ab04654099502adaacb30409c8d27df4ac282b0479409e5028e1f61a052bc44f3083cc2069141a452b6ab0099614658234a0501601c6102b154079e3d2fd212f0b4659181061dc50146fa4abe3c052c8be60d7888a95a1788b6a049a811d61075e1db1e7070395e3e578c8ae342b83c055a6788b6a04dac0abe8eaf9795e52578ad81d304072be88af8f22a04f2811661059846e065140132e26cb8589615f11a45069140948d2b74050beac2a80c4160fa8486eec1193a30df1e72c202723453e6be75852d6089a8126b03bc5cc106d14134503b234ef7e005967ccceb0a3ac103b234ac8d18afa3abe3b600cc102f234235e52d7889961045840f2283c8a05638658680cd707754095502042be922f9325e3e978fe58062b8d0ae0e2c8a0d2281291a56ea3c8a008971325c2e008049409c502802073e61545919b046d58cd7135725e221d91a54ae8b838056b0a1ac11d5027540ad06b8687fbe358535608aa812aa05682e33e66f5821b6106de195e56578a8ae262b83de953041f4501aaf922ae34ab8388a283c8a05a469691a56385a27c7935718a0aa280365c4d970b52c294b0a81a011502454081a2fa98be4d7516450068b8d22e27840385e3e178fedf3e600395e224dd2b66100f57c99af2b6bc46b6bf8da1daf1f6bc64d71335c1ed0dc810106f0e3ac28eb040ec8d2b23462be8eaf8ec895ca7873d6085d841b786578f95e2a2b898ae0f0565420186f9735e1cb5821d6107584010af292bc55971365c4e0ab08da056b043ac2033234cf7ccb0a32c11a50282ac05514042be90af8f34a04928165804cb89b2e0e388a0e2295b558112f1130c22d80305c4d54c1ae9807b1c)).1
private def s51 : State := .search 35075 46128 101 3
private def z51 : Certificate := (decode 4096 (inflate 430 0x4a1810caa4aa7fc200f7232626d301571de22f8848bbc75e3a4313b582255ed268d440cfd1401e74b90c4df08c371f5d98794f20dc7b2d582012ce0943c2da1063a7cacc88848f27c90d901e273a5625e2202db09624ceb10fa24cb43c2d610626545114d1041871126772881060803e50f788aaa94c98219bc3624a5fc8f1acd837ffad3a6a2b02c9f143e4078d0060440abbde56f78767cc30d017986b7db398aaec3851c2f7b948418451267d303958104498af78fbde327b83bba04ee814069431820f6a5b429566ce6c8626eb06486247dac1812c29a40c13ee16bd852f6089e810ae282b8a0aa03105ee1da97fb13e2121ba83420c1107ca6e41207ca2eea0848c27c5f84009770b4ec293b044740b1483cd8bbd55e2a56772e0cc7d9810618449994c0df6d9d0223c208f081ec52b7cf03dc95193a634212249f3021220bebde3ef7888ae280176c116d025b40aba580f54141060a79eee1793a5e4e8977d4ddf1e23c20065b858b6150f40b03a60f94ddc372749c9d1cef96bbe3c7b8400d370b9a9807f1417c5006bb89aee169d85076080d37c78c7089c1604f14018ee263b85bb6146d82038df1e9896010efa49be4cb795ade22298a00a0aac022de329b89a6e0e1f91a17541493a53b6bab8c05861b8386e468ac200cd70bb6016630f)).1
private def s52 : State := .search 38525 50592 107 3
private def z52 : Certificate := (decode 4096 (inflate 428 0x4e5fd8f1af30348f13da14a1894bb0ba7c5486223ffc13c539070a105eeef9f2b14e0ebcd95a919091ecf9c9091cf8c470a0460f5a04b93c2123cf1da4910c4e560c19e80c415c278701319e558c084752db352f19b424243fe7af02acc16f6e7121090e541010630517145d47c78304f94e203a8f8fdc0f559d1a9327666c4244d3e64424451262a0e1460c1f600af78c9ee347b858f608578415e1131879e21a0378c09796ef33d36b62524242155584183be7b905bcf6948424493e205453d023bc20ef0815c501505a5016e01a47ca74662abd79b17fb3222123c9f3821238f1fd901823dc1c2b27463be90ef972de2b0588300950c4e554118ce16b4654f60c096178ec282121807ca6ee0977c78cf0811c507b140b49d2b8a300ba9ea18108afb692455fec80bdbde56f78a9ee267b83847b6d68112e119f41286042289316d248a77d901977bcadef195dc6977070f76d2d0239c22ba5601e70e14ebb9fe105f8401cef1f3bc6477131dc1c35db5340a20b01853df7074f4093d02063be90ef972de3eb7888a628029d2ac067b83bba04ae8103cdf5637cc16f2b5bc445d14054c958063bca4ef1135c20970814c5043140095615dc059be3cc6813ea046d84137871c300fa282e8a076469591a0ac00172c11a5024940954c225c4d638a)).1
private def s53 : State := .search 40825 53568 101 3
private def z53 : Certificate := (decode 4096 (inflate 469 0x304fcbbc84eab98e1498cba8e1428830a7d7620bd6055eadc8420c3ca7e71216e40dc6034a04c114593d01e20c1daa8620c7aa2b220c72f911e279b02578108785b820c78862369890848e27c8084857145df992604e2c9da939090ed5431060d23e53a30c23e53675c4245d3e3254561090d03e5369706440f1a00e060b107242014278d026042fa7ac60466abe8c950c4e5d8f90c4bfb75a98a6843059c3843139c2ec08224cf77cce070f2bb0e0ed2bc3c604bcd95a919090b55451d347ca6ce1b07ca6bca8848aa7c58a8a82121807ca6eefe810be28378a02a0b4a10c100204c623e51700b23e57a329566ceb8d95999109114f9a109125f7ec40c1bee0e1d93a29df4777cbcef1599441602b89332d4258933ac484848350f0b187f2a0e0831628ac083143e4078980604047bc44671408c9d3d27459be5b05882c0b54544418854eaf153e566586d40f1aec0200f1a7dc2cfb0a5ec1014ef8f12e10298a0aa03cf0208e14f0e6d4121061153f3838f5d307f1417c50372749f6d1d02030de2b01e7816e478a75a5c191a62fa04be81031df4937cbd6f281bc444d140acd4b02ca9670a159bb97e106fe1ade56b78aa6e341b8385646959aa018109085417b0433c20f708020de3ed78a9ae26ab83ce0c06f840464e871bcac6f112ac20cb081645069140ac0cc04b8407e469befb9614658238a057a00956141582052469891a56008225c1c54ac0295ad10f)).1
private def s54 : State := .search 41975 55056 101 3
private def z54 : Certificate := (decode 4096 (inflate 443 0x2ae6fc8486eaa58830451f28d18711f1fb3a1212219f132a2888487bcf69686c80f1aec0200f1382c41e908125019d73414241ba06c7f2aa68831aa8a888318bc3ffce816e40be52820c688622698a0848c27cfe8141695d20304e1404c6554b10611d4b6c39f5d887d1265a1e163083132a288a68820c38f5f2901c993a7e4e8299441d1081e5019773105019f6a4e64740e8f45549106315156106264311dff50c080b6907728810630431114c5f4097d7182d2983040913e51880da3e53e43355f4694bfd89f109174f9d1091578f7210c1e7009777f409fd022fc2027274ec9d1532882e30e17aa9620c66a28a20c72acd9cb90c44d99919303c4d83020701e27d830431215813c50029d823da04b6810ca651060232123d9f2921231a9674751262dc8f14e41c284197fb0020c3f8a0be28012ec101c6f93628b0259f3e2122ea7a860422beda49157fb202f6f795bde2abb8d0ee0e1893a09554a009c20c6cabdc8f10c45d31c19103c4c030204bbe5aef972de3eb7888ba280a554418044a75a4e1f2a62fa04238a0b6280275c68d70b6ac28ab04154e96048abddd01b277c90b7132dc1c4d141d450332348c8d0b38300be281593a116f0e7ac296b040f48d2d23470be5b0556038df1d75c1d9502456045f4717cb78e2a8a02c5f5c17c78cbaa0122e340b83c01067385960b39f)).1
private def s55 : State := .search 45425 59520 89 3
private def z55 : Certificate := (decode 4096 (inflate 471 0x1c7e5735e6c98f1358c0816478d6d0950c4e5d87d3e3a6790f1ae0912ae8385183317781c3df10206634709f96dcdf9b5d01620c1eaaaa20c4aa28220c7c8622d0f1ad681ae40de50820c70cf5318109104fa654a10c102c4f95a4e081027ca3c84ea75c1e9b5b129212319f3621226beee4a18360c080b776042461eabb97e105fd74c61e5c07c9053021a501937317c499b6a5664c8f0b5472eaa08831f28a30831d3e4878d7040d690672801062043116ef921ee267b85ce21e7f8b0214f0b52418284f95e203a8f8fdc0f559d1b935f625c4246d3e64424457d41c28c183ec01def157dc68f70b1ec10af082bc226b0f4ec1c589f97a4e08418627eec5686266aa68e5f97363ea96b5d16ee0bc2121607caed20ca605e4e8d77d4ddf2e3bc383b0a9c43caeb78f0709f1904c086f1264da87b1265d89c9af23c2de1cda81420c64a2a820c68862380f1aec01def1111c502d274316e1738879ce2c00466d48f1a48c0816878d6b47552e0962af7727c20afc31bca46f1575c1d9bc3ae9580a238522324c385343f9503041861525dc1dad027340812afa22be5e579425e1d5d4167419ffe08a29ebb85bb608638404e469defa9614c582509601107ca2d27f840464e8937c75d70755409158117d1c5f2d9d2c02327430de1cd58222a04248a0205f4967c760ab03ec203323458be3a8b83af204dc8140cc0248a062468673c38b30ad5019cf0e4cc13080f27cb5639f)).1
private def s56 : State := .search 575 744 99 4
private def z56 : Certificate := (decode 4096 (inflate 427 0xc93027142431d40f797682989332c43889322988e810c6281791a18af0e52c284b04b443cc204830be7c3589316ce748627ab07b841ae101791a18af1565c1d850217c346fa4aea13c807b3b136a078d006040e37d20df1d55c1da50228c202f1b4399e3f0f2c004e1061a549771a6dc1c7514194501c2f923ce16398219b4b42600315f1d45c4c170711c347b0d0713e3b05602f2049c810249f4427c74271391305d3040846d3fbfc201d8f0e4eeb2e81598981f90909dd839e5cd89224c8a60a628218a0295f2425c2c8b042f4203b1b4ac3cb076a894b3d665f409dd0205abea6af8eb2e0ec2811fa101df643cc007b4afa04258a0a6280265c68970741408770d0cfb26a800d48d0ee795b9e226a8412a10108da2b440e67d1d9f1e52409897180ac095c363ca58f1fba0251f30b602bb20218df3386f840724e9893a04cb0a12c10fd080ec6d10cf8ed0958007740897080ec8d33df7cc28f304334202d1b4493e5b3a58009e70766409e9020413e93ac8e205530a64c10371849f02008371c1c54ac029582b034002cdf2e6bc382b0a52c10271b4ec6d0ea787326093a56001d90216c344b0d0138e346389d8006938d04e0e3a86d6d581b8c20956025640cc00134c10c508fe80c5501602e205f00aedd91716132ac000029895903)).1
private def s57 : State := .search 575 744 89 4
private def z57 : Certificate := (decode 4096 (inflate 548 0x13260449ac84e14f8cb98e14188305aaac8830c6a59d134499d66114499fca50418d151605353b047b4096d029c43cb92c037380f88414241ac7899c6040b23c6b6839a966cb959af1921891ac1221894f6bee347b8386bb732a51ae2ae9811d6a261f0da9d90915cf9a90912d3f362ef1d78a959dcb82f6f794bde323b8d36e0e1093a0a65105d4803a4f8a8a6c6f18113ab263853a2f623852220c17a80c20c2aa96706f141dc50069b89a6e16f5851d6080a82c4160b2ccb721215aaba20c5aa2a220c42a7578a90c46d317d0211c505b1401bae346b85b561455820aa451058009630223565470a645ed870a584183d507ec115d021ac501eafab2be3cf2812ca05f8cf958007caba0e1440cc0de5637873560859840e2280f67c91670b4ace0c06f8415e10066bca0af0e32c10c30817c341ccf8ecc9581893a04cb0a12c10fd080ec6d18cf8ec1581f828c20371b4319e32d385e58063383b52042986d6d8229825d02d0f2b00569061550190a785a92c838830aea5b66a5bb36f8dad99c1090bc9d087787336148d82056469991a3c5f5617c9a070f308520c7986226e60ed00620c1a47ca7461ff3d78d14e7bc647707734085d141345004cb8d12e16c585628ac1227c641363f31aaae2385223248385203f927438de32eb83aaa042c8a092280280c4186f1b1ed8954e11c28117b7bca5ef0e16c10bb081d450162f8ea2e340b83e7d0012f2e6c791264d306b1414c5012af9232e16258210610138da76369587a0039274395e5657889fa106e84067d8a78725606580b48d25df6cc29330435420291b4aee06f0d0134e265383b12051c4025204e4810fa1b5b560198f1f4ace17a55)).1
private def s58 : State := .search 575 744 79 4
private def z58 : Certificate := (decode 4096 (inflate 467 0x471063b7c98f13f3013460823c2de1062e4311b6674424553e446ce98d084d6e20b58da1daa5802a4e14a483052fcf8830dea4b1810f624cfb10e7d647858220c42a8ba29a10830b224cbe528397e7bb843cf038795847070cdf8c90634d15f1062f626e0468622ec4e4c891e279b04fff5a54d4560593e287c80f1300c08ff080dc9d372742ce21e7f8b0314f0b32418284f95e20268f945c08d4ed1b9323625c4246d3e54424657d41c29c182ec01def157dc4df70b5ec10ef082bc226b0f4ec1c3c4f8a9260430a0322e62b89332d4b4d911e1648e4d4161062651421062243116078d6700b7705bbe60f794bde323b83cea945b888112704616cd8f1a38c081e4789ed8734fcd9f2b35e2a43133582c43135c2ce3829a3d82034df2e1bc7e630f2b0de5ed3bce2105b563c6963020591e35b414d3f3a5cc4dc8c90c48d60910c497b4030240535db04041be5b32882fa40003f4311b6a56424473e72424534fce8dafb723255d070a30649ef283bc65b7136dc1c2f2342c0e1e58008a3a68f94d9c3be7b9182ae778ab6e0e86810ea282a8a008971a45c2e1e580ff9ebc1af3ddcaf080e49d1eaf8eaae0eb28134a04069a958156615c507b14061be48ab858560871840424697f64c4ac036dc4cb7075d40865140d48d0c17871e614b9824c958062bc398b043f4204f0d0633e4d1c4122e0edc811da101e8da57e2338687a368a55300ca65ae9587a55)).1
private def s59 : State := .search 575 744 59 4
private def z59 : Certificate := (decode 4096 (inflate 695 0x1a208bc2fc2cd321432ee08224fcbd470a187f2a0e0830a97f2741f04795260c0a02d78406f8461b8c4999661e53c8371912e3b60a23c6b367c8627eb02a9f1e2188d03c6b3848abfd881987bc7e6a5639c1d29091ccf9f1091f78d870a1860f8206b4b82123889316ee4086242b1cf33c44734fcda12ddad744242a0f95dc81b4c0a7b40302404243f27433de56f787574bc4f9868ca55911c29e198dc9420c3289322cc12ac0c3d5f67ec117d0213c504f140ad754902008a3a68f8ae6c6d4f50c09516e60c0961090903e5369045302727473be88ef931de1d9f2f23e66c883043cb9d135494302645e338d0848701f28bb83ddf1e3bc20571415c50332742e7cb00b43c2c61bba83820c58a2b020c50f901e260181019ef1119c50232748c9d166f96aaa20c06464e98d0848927c808488224c57bc7def1115c5002ed822da04d68143cac06b49c21894ac1fe105f840de28278a0053b04069be5eb794ade3f352c0300f1300c081aefa9bbe5c778f9de223d8a0059b049d2b02f2740b76145d8233a048e810196f1118c5055d900976149d8223a04f6810116f1118c505505560156f192dc4cb7070c49d03b825c2097080106e0f1c30936080f57cceea076bc3a0080a0abb0c929518c273c431560c33e6306120561cdcfd225e4a80a8965c099da97cc08ad4538632a0d0fe03e57b98015d770701ed00d677c4247de3af132189dac1131369346a26a92810318f13f31ea1896bb0a67c5c86227ffad3a53b7210bdda4919ee7b9e2a71810218f1adb1aa189abb0867c4c8623bfea181192b3b97064ad270d457599021fcc50ccb8210a8af0c654061bbf3ee638ae8101f460e23c2d110631786ccb8848da7ca8c8d99e1090ace0accb838fe9e7181272dde67a424348f95e8c116209fb5430274424335008418f1451072fcf9f3ac34bf9601eb44d126721e16552e531290912df6ce6286242ec6cc4dc8a959dccc4c3140238e14d8830ae24ccb506aec31beb0e14f0830daa5ad745bb823ca7e7155106f70f108284836d4ec848ae7cb4848d6fa2385323079d03dc99109197aae4588626ab070abe28c30d0fee1eb00)).1
private def s60 : State := .search 29725 39060 113 3
private def z60 : Certificate := (decode 4096 (inflate 446 0x14a78d0a6040d13c4c930228c3131d41bcf8cde123c6b6c6ac488e14c8c959cb959af1d351c282c41b5080021a123ed0aa604224fc99270438d38270a02660c70a6c4186712645a8257610df5870a384186d4f50c09516ee08b2a532a5748364f94f38cb5749c112591b9af212379f3321223bea8e1468c1a460405af2621226bedc8c90c48d60b159b4cea20be8c20dd3020629e2629810d30a89811069de43b6a2ec5a8626bca91813929a70c128604648626785c1164499b4c1c54a75cf0214e14e4f45f909061fd48e30219c49996a1ac499247859220c52a8b629a508308a24c843c2dc1060d03e53690a542710f2c032e6bcd968131060f55451063951411063e4311a878d6b40d7206f2841063867a9880848827d05e786eaa588308ea5b61cfaec43e8932d0f0b1841899514453441061c7af9480e4c9d3f274148a9401744185b4f48c084312645884d126721e165083192a2d0a6a020c2089323947d821de10578467cac07b390aaec3852c32fb908418791265d3039581bc502b274cc9d1e6f9343cac05af132189dac112189ef6e71a14d0060c770b36c295b0488300a90c4cd60d10c497b7b0a0a6976080e37c9a7060785e3b0a08485e4e9beda5a040598a018109107a9ef283bc4473140141558075bc54b71a4dc1c3b234540560a68131a04052bc7e00856bc4454ab009550b8a)).1
private def s61 : State := .search 31175 40920 107 3
private def z61 : Certificate := (decode 4096 (inflate 449 0x2dd0a660463abf38eba8ea1a6189a27c651302515357182f311a189e47c576c258933ac421a7e746d4f50c09d1090ace21ff00d6c519061f614d30219501918d125019ddd42418c3514e534310616c499647858a20c1447c7ece1fa82c39b5028418a9a89c43cf50d02ace14ace9ec4e906136845302165019b731850191dd3c418bd5166535510612c499c47859220c1047ca2bc13a8343f9500841a6b0f2c23e3c0f33c1dcd0914e0135091d68593021227e4d883f539c70a1c648c70a744186b1266d882176135f772d0830caa5c1785e003029ca0419063ed15290622d39270428c3111736e5fd8f1358c081a478d6d0e50c4a5d85d3e2a7840f1360c08e1897bc7def119d73c3bd434c31257e424182e8f8a9c6042ba7ed9696e48c0989090823e515e07d302f2744bbe88ef979de1d038796012278d2260420d09c60476acdc0b50c4d5d8c50c487973ab8a6b0304bb85a76141d8235a0522a5004f1060ed54310616d3d230218c499f66127af94fd852f6080d37c7aba605664c8f0b54418295538418e94540418ff0813c50571400936081587a0129090a555a1e8f3ddc33274f49d126fa21be3c4dd2ce9602aa7f604f141dc50049b8d06e1675852d6081598a04fb0423c20b70803b5e56d78caae26ab83cc500a68131b02afa3abe4c9795a5e2bc726f0d2f294bc392b6c0112e348b85db00b9f)).1
private def s62 : State := .search 34075 44640 89 3
private def z62 : Certificate := (decode 4096 (inflate 500 0xfec4790619e15b3021ca7e5a67838da80cd53c2da9062ad45a54d424187f1265e8171060ea3e3f700f554d1e8aa9220c52acd9df1091550a20cc84011170a61649e70a6e4183db11641853a174c084d4067634594066f74490638d45794d2c418471264680d1060d23e53a30c555e1cda80420c32a0abc0f1168ebc2f1a7cc0810e78d3660425c2866045dc494e08458627ba871862509f1504c09f94d6c60b6c4a86253cb9d1d44999661c44982959ac3cbf2c0b0be3285810be80cdd38f680cd33c1d4d9353c2c69fcbf3920c59a2a120c41f0b1e26f18101ae00f43c2c61062a7869890848a27d42882de400242c08ff8939c29399819c2899060bdf9a9061961593021c27e5b7317c499ba04c418f5517453501061fc505f140ec9d08778fce21e5e9600405061be847302475e03302434241b8d55424237e52418284f95e20328f8fe8d89091f4f891514f408af0823c205b140ace21ead8380cf3022bd5d670a165eda70a5a6eefce4830d30a89810ae24cfb10ea24cc43c2d4106385455d02038de2b32a50007da154c09557804c09b991b1222121ca80f6085b841ae10066bca5af1915c4c57075573c18a7898a6040b23c4d23021154803023bc203527420de3ed7889161059840922819879606f3e4442469523dc1d6d0229c2027234215e5097889861135402421230a78ee0ee6811f75d2342a5e569788ce0b00e37c74d7077940bf01091a19cf2973c7f2c0a57c90970b22c10bd080ec6d197a0081608bc810ae1a0a80b0159020cedcad9f)).1
private def s63 : State := .search 38425 50220 73 3
private def z63 : Certificate := (decode 4096 (inflate 462 0x2e2e58be3205810df0ab98133adc598139a121467cac670404e343c4f8c92604d284872fc84831868ab883076aa58830451f28d196a188d23c4f68159cfc01a978d29604090bc690b021fe14f30233d5d670439c3129e036c31264f8caa604aaa6a930609811fa1897f29c6042b89332d431a9386e34f60c0a82ab20c107c5f97b2e084492a585f113fc312fb16e4183ccf8c9660429d0ba604babc0a6048a848789f1f49c10116a0df094302444242d5020418c1459ac3cbb2c000445f1922c08605fa4e9c67406469d2d9133c2de9e8bf1620c7aa2b420c64862340f1aec014ef111cc502b318798e2c0d2bc2d15063e4951c97838202f0b5e7f19f2859c10244f94e209557b934366ef8e8ee26db838ba28368a076469991a0a0b1056d510c2b82366123a2fcb91704023ce08cec9a9e2629810308f1ad6892a47b8587608538406e4693efa9614258219714560e8be564b8234732ae8487b62248317a8a90831629cf7871b608a6810da280c57d245f1e61408cb8a4322e08a1cca1a1214bf1220c5ca2af6145d821ce101b91a295f2425c1d85024140ab71061016c6c98115b13b970648ef2b5bc38eb0432c205914050be3af38d1ce175d300174698d781e267b838fa28368a03c5f1d45c2df304276ba6a58009d60859847e00e678f99e1c698214a11dc0305e50e7889ea105a84053d9b815c3404938d04e0f01580623690f65b00b5d)).1
private def s64 : State := .search 42775 55800 61 3
private def z64 : Certificate := (decode 4096 (inflate 507 0x13a106092a405f113bea19f151cc09ed4d26608d30226c313a4f8c8a6043ca032ee638d0826043fa93c604dcd9680b1062b515d1bb9c43cc70d0423e6652831924a8645c10c12547e9dddaf73c69b38133c68330221c313fd415600d30c4489e34898114712e3853e325e42b566e06a8624aaa08830bbc6559c95987076ac2430af872ca0c7492a044506384950ef38213fe5a75b6c8cf134cc081aa7899a60475d47505f3e297850f1ad6952ae838528330f78ad0a20ada5a0495061717e3aa581226dc8581206120dd3b3a121ed88b3a6cf948ce081227caf109c848ce7c6ca8b82121807ca1ef193dc1d5d026740a85107b410665f932ae080625c11637f0bc680b8173c687371d09c6045aa7578b10c49560af0833c205b1412c5002b5824ca20ea8213a4a9557c55ab024ac2420af888685f1542c086f406799e0e278933ec4d8daf29fb0433c2039274a49d02558525608f2812ca05038795c2f1e66c2434af940ae08f9848d8bf3025c100fce615fc8f1ad6825df2d77c7537076d408cb080d48d0c179485e1d8a3745808cb8514a0c2c2fd4c2f0b26590410613c501c6fa41be3cd28138a042f868299f2f33c3aba6131418474066a9e1638b23b608c6810ca283c8a00ce71339c1d190212e926a5826c31284f8ca46c69b858d60869841c786679599e1ca9820ca84b06242435580cc8d122f8ebce2673838961bda0413e5bc507bbe3c2c8a062468733caccf1129420c5ae989800ee78cace0ffe4a408168fae23e5b055800cc707cd222050040b861461851550b5d)).1
private def s65 : State := .search 725 930 71 4
private def z65 : Certificate := (decode 4096 (inflate 512 0x1ad6045a92a495f150ac0973090e8be2215f2e74711267bbe3cc6813ea04328a0245f300bc3973042b42314668b073deda83028af0b3941899254519e2629811eaa26b840ba280f17d705f1e4e409590216c341c4f96aab9f6f409aa0c0e4bc2ce90638e788f1a50c0881512cc2061140733e5acf8f29204c4b8c41600cd00420c608622cdf4737c98af110f46d124f9238e26e3838aa74ac0335e52578c82e26f385866080723c644707e8cc9840b8596614e982292f8c385886090561b4e265385826080643c650713e3be20474af90609600623e3c2086d6d5800c20566258040de0e8d8481d97046f424429f97b8e1428830f27c3a8a05a468773cadcf112d42095080c46d14aae7838af0721e798f1acd9c2189793a24df1e1fe92368653ca54f11364209908879580290830ee280e5bc54d71315c2c8b7913c65c707df2a2e33a607e0830815c347b0d0e46d01a61a692068633c54a71349c2d63040381e2bc762409f1023a57d0304e3ef8f15f801854379b6004aa8598980198d304311a6fa41be5c9794a5e2af38383d1f2f63c38230a70c1284b0072be4c178fb9e2a3389b4e1689bca1e2a4385cc4b00e27d209f2f63c7c8f1561c1c152261a8e16e18518608e0c0c0586438990e168182056d8188c22e580a55836580a5605a0658009e608f48135205fd2e69756808176402d18574ba2908118387aa0d6fc1f4807c9a9685b6042309f9009e2d6c09c80571655818adb800b061481822f634779750d15bc05cb03b202b413e8ad8d0de4c56062ca02c01ec5864ac162ac2b1c)).1
private def s66 : State := .search 725 930 61 4
private def z66 : Certificate := (decode 4096 (inflate 693 0x160c28ac1c8c21d970a39661170a51418298e3e4184f851cc086b406499e0e3ea033d4f0b5a4189b5179534090613faf4068830511f29b3866a060ddcd61e5c07c78625f9332e086492a445f1130495218e1e7f19f156cc0873a174c09d57858c0999090923e3f6707d302f27473be5aef979de2b3a882d640005cc243b8e31418d125409f20c6fa71ce085b86220cf07495fd8f1adb0390f1ae09a2189cac0ae280166c12654a0dc453b0908abe3eab8229732b1848731cfc831de8a788315b135e2c7ca98ae810d628398a008d7076ac2045141e4502b8a2b25e48758119a4a9e57c652b0262c24362f888405f150cc086f12645a869eba62ba04398a07e46852bc38cb0a52c101922a53ce221657c642b027cc243a2f8f92e08b1ccb921219a82f6145d8206e469d91a152f0e42c1179021dc341501e7818970a714187d4066f75516466c11b50216450491401ace343383b520429868aa84ac1327e6063852220c349f0ca281291a15cf2973c44950839420211b4ace0b042d4709f707068be5e17873661499820523698f64e0c2bd8225ac6f385966086a841ca100663ca58f1f98985eb040399e32d383b9204c4810391f2d82ab001fe394202f184dc61057a0063c14ac0b5750083848dcbf3035c29d5061cf88785f97a2e084092a47c06e86246aab08306b8401810ce280937cb4df1e7540955023cc20b3a591529170e5d418ad254595e26558118a4a803449513a77942451804c424454f7dc1d1d0225c203f234295e5657889c610518440e1e85839464a821ac0895254a2be2ae581266121117c4431e560c084f1419c50046b89aae0ed281082281bf619e2b01882bede811d4181c5785bca0c6c92a302f1a2cc08a3513bc204b1404abe8eaf8f20a04bc810ae1a0b27cbd4f1fcf980262f8a86604d2848711f29af20332f28114610138da56368164c29130419441601af3bde2a5b8d3ae1615bca9e329383ae205f00acc4b053d2c5059140848d01fd1b434148fa46b3b81691a52468967c785d0d0ec6108478fa1e3f03308e608b4b1a8e16e182658251b4075b8c0ab0000690d0a702d8029d2ac7a55)).1
private def s67 : State := .search 725 930 43 4
private def z67 : Certificate := (decode 4096 (inflate 497 0x472fc54d5171474183090aede2c614ffdc23170d89e6ec88b885bf1d04c085f5238c08eda8bb11aaf1c584240853822ca122c4fcbd270428c3131d42f567c876a718e14188307bcbb46a5ba20b791a005d4066a9e16d483156a2d2a6a120c3f8933f40b8830751f28b8046aa68f4554910629566cef8848fbd722a53660873ac8ce14f4bd94e14948308a80cfb9853a82ff538e14d8830aea5e6465bb6839a7e6c7d1267d99b1090ac0e1e5729c2c59d3d89d20c6da2a520c458622c4f1a24c08098804e81b1062b7cad4f4848b67ce4c8d8909b343c6b5a26f5cca20b48da9dd50557b7cec1b2bc28cb21438ae089c848eaa50166c65f91732a3e14ce90a87f4818498e9d884142441806e66644aeb91e69c93821c69c1385213928f8abc604dcbc2c7033a7bc2012678387fa82a4fcc0a70a0a41879a124c09257804c087f4f38c087712675a9990908a3e51a30d23e3f8a2d0be665c8311e8a2c831cfe46789866040729c1017dd52418930c475cd850910601b9b2b533326478d6d86bea51c285106054ca20af53c45fb1c2babd760106418e5894bc65a71349c4e02b04d4249d0c4823e3e9385193d04f8ca2604a2bc3c6c6718176541e891a31cf131cc080e338202d4f0b5a4189b9ec6a2a1222c024aff734164d8f1378c084f7d31c29b192b84c61e8281090bf1d02c086f4064e9c7b406599e162c831cea2baa6a520c22a033fba64e593e5188085f8f1cdaa9620c56acdc1e90916cf929091550a20d23f9dcfbf16e40865a42b1f57b00)).1
private def s68 : State := .search 725 930 37 4
private def z68 : Certificate := (decode 4096 (inflate 594 0x13cbfa4dbd36747fc39b43f88b707f2e4dc29550611d019aa785b620c00525e33a36a7a86e312667fe44af5bc3851063967ac484848fa7cd8d959991afffcc9870805d8829e5cda12121fa82c20c4ca2a420c11a81820c2a9d316100db1063cb9d7c4242f5018418e945084183d505041a6a6c8a001e90916f8d470a1460f3604af3a2122af1dc8f10c4b5609157fb43cbacf8f2d21235f528e14c8c16740f725442465eab91621896ac1c2af0f2f33e3c8c848f67ce4848a7c6238502307ad025c9e1091678ed24886272b040cf2aa20fa84012e06a8624aec42862411f15ceae29a90c1b0604488624bdbd818449994cadc4195c3d19ca189cbb1f21897f6eb5314d0860f387086253da018108224cf77ccf3e8062424433e4c424751262ee52182ce016eec084882faf7872f614bd82574c0b8b728604c8848441f28b483a9810e13ee26fb85af60877841de110f403221222bea0e1460c1f600ef78abee347b858f608778415e11352b00f387086272b03f8a005bb04574095d0233eba626160418a1515f4080e778aaee343b858760932583029abd82029df303bca4ef196dc4e0ab004bbe3c678408e283d8a05a4e95cb0001a6f97ade52b78fc01002c55505596f430360c772fc390d21479de26aa5a4a86a4fb5aaa789201eeddf197cc081b670c5f9f1062f515b1fcaa8620c1647caf464a862388f1348dc674f38400185090813e51e45e6d58f1a58c08116a5a4241b6272424534fcd90a189ff3c3cb8af8f24a9a04830be24cbd00e3768f8fdc03d555472eaa888318b135e5c424554a52c10cb0c4893e32c9812ca9a84c11c6047686277cbe61ec499f6212d49230210d3f3ab884837ff01882b5cf1122c313c4f8c9260492a681304b18115a189947c57cc2d89336c429a7e6c7d4fd6b62ff01a536608fa993827ad5)).1
private def s69 : State := .search 28675 37696 127 3
private def z69 : Certificate := (decode 4096 (inflate 442 0x1d5090cdf8c9cb27ca3101747cafc89c848ee7c7aa8a92121847caecef8848350f1a30e06cc88c9f2a630f374340469810c93f2e49c10934e09c28099271c29b10619c49996a095d8437d61c28e1061b53d4302745bb822ca7e72654a68c101aa78d2a60422d09260471ace20dd0c4ddd88d0c48a3e2bb66a5351182d6932189de1286042289322cc34a7f62710f2f83e3cea848ab42c9810913f26c41fab2e38536330a3851a20c3589326c410bb09afbb928418654f60c09e16ece0a3d732a51860809b9b0b67a01c6eeaae88316a8a488318a188823c6b3a07b903f9460831a21889a638212289f3fa0505a5013106e8623ad4ccd991e35b40611e279b3e4312f58154f8b10c4681e359c3855fec80cc3de3f038798057eab816b122385122f6c3851c20c268933acc1eac092fbf620418614f7dc69f707c5160355564418208f94d9c260f945c95109194f8d15160424200f94ddd7d021bc504f140ad74b018aabc20c5ca29420c64862210f1a60c080f7704729fb0a3ec11bd021dc5077141573c08c38534325b970418591266d3031581bc5027274ec9d18ef8ed095606b90681f2bb4b8212389f1fe10031dc2ddb0a36c1274ac0320e1420830e3d74c0bf6ded0235c2097089c180417d7bc7def1116c5000cad10be28378a0055b040548984bb838524e81d50051b04adab00b9f)).1
private def s70 : State := .search 31775 41664 101 3
private def z70 : Certificate := (decode 4096 (inflate 471 0xfe80cbd3abb2667858b3a7b13a418db454a4188b0c4589e3449810131009d03620c56f95a9e90916cf9c991b121367ffce89bd742a5046081b67ca5e70423d3967047364f1a9a848eb00f2848b13f2f49c28498278c080f7066424477dd19aa189abb14ab3672e539870a186ee72b0810605f2905c1032cf949ce086ba70ce08fadae3595091160125091c27e601385013067181012e0b4848b7d5a32943129763e53abc64abce4d10d0202e147cc91ce14ece5ec41906176855302115019f731450199dd02418fd5156534d1061ac49924785b23a68f94d9c2b50306ee6b0f2e03e4885811024a8479c29b99259c299906086c569061568593021a50193731fc499fa05c4189d514653511061b449928785a420c1a07ca6d21793a566b0f5ec1c04d9810a680c833c1c55406663565b2eea120c17aa9a20c4aa28420c58cf01e260181010ef1118c505522882c07d4065e34454065dcdc5afee9e3d15518418a94500418bf081dc50671400a36082a80c418254c924e14c483042fca8830fa9ec18108224cb77c79ad024b408c70821d7d2b0f2b00d1302516cad4c484876a0c0c649d3b2740b36148d823ea04dac0c418062c4da4ff0815c50126f923ae26eb838f2282c8a04a46959896049523dc2c3b0429c20372349f7d4b0a12c10cb312c034df301bc386b043cc20b3080205e3f0340b56085984072469891a0ac00345c1d05027e40ab6ac0239e50678f9582b5d)).1
private def s71 : State := .search 33325 43648 89 3
private def z71 : Certificate := (decode 4096 (inflate 477 0x6892a1817042fc3113a7474241a6789966040f53c4dd30236c3127d41e600a3f213c4c13023f539c70a1c65ee07aa768c950c4e554910618c49904785ce4adc40585e34458102dcf1a3cc0867856cc08974e19c10bb0c4df508b0c4f13e32498134a9a04c12c6045686267cbb614c4999621553d83020cce4e10d0292e08f1bf85e3405c0b9e3439810b70a998110e9dce2ac3133d434c31244f8aa2604c2a6a63079d3a43133c260c08711266530553aa52ee22898486b1c02831fe8a9c831eeb2b38210e188bc6bab5ea78d326040e13c4d130220c312f7610cf8f10c4481e27d820565ef283bc56754a1dc44121785a0b18cf941ce081a67ca5670421d3b9cead7e35a50912601690912df5870a5860bb0073bc54771a6dc2d5b0a9c43cb92c001424a8fd3bba122bc039a1229d0ba604264fcc0a7043ce25c70a1c661870a58418651267d3037db5b408e708194ea20c682005f90613e1473025b5b833027d6d71a8a84872fc98830411f1faf0701f2bbbafa049e810116f1115416940018e84d3024d5e36ce4c8d99010909c9d0ab78703614f582046469e91a345f5317cb79e0853c69130206a1e35c11053c770b56c10fb080ec8d33df62c288b04883059192fb1f6085b840424e8957c79f3080e48d2923414e9806f8415e101c93a19af1555c1da50218450411402cc4ac0335c1d15021c45021234239e1db816450182f9339e1cd9826e012cf9319e1ce9854010269822ac2b5d)).1
private def s72 : State := .search 36425 47616 73 3
private def z72 : Certificate := (decode 4096 (inflate 475 0x2261216c730b92cf8fbce081967ca4e7045b4246b8021d45d5090a93e56538222b66278d1270373416ced49c848eea4b18119a1891bb16b3d41614201857838a8bf484bc1d23910bc2cf9060eec439063dd14990631f854f1374c080c5382037bac4831c7e5737e4247f3e766cec4e4c9fff3a3af5d055621820a4bf2432c09337822c09c3af0bc1d3d090aec5d9cb67c7c67040b93e57ce75424558028d4569090a23e57675c647fe21c0d32854a7dc440acb823a766178d116040b73c68f30219e15b30239d64670434c3131d43943131e5d6ba29a80c10ee166d852b6093a882e640036ac09ab090c2be221a17c550b0217d0193a710d019d8d6e5fc8f0b1841835503ec287b040949d2927441beacaf8f4c61e798b0b4bf2615c2815061b788605f933ce08578626bc0568625aaad0e5f09f70747408531418c5004ab8d0ae1665852960905e7884bf564bc2da5647e4184f850cc09956e48c0971b5a637a0447840524e866bca5af112cc23f019c51583a2f8cb16c67981176b2e3853a3248385203f927428de2aeb83aaa04348a092280280c418645b1a660449aca8e14f0bdbde5077870b6085dd2c50162f8ea2e340b83e7d001027c57683c8933a98258a0a6280957c91970b62c10830809c6d3b1b4ac3d001c93a1caf292bc44fd0837420331b4329e1c958196035234e77db30a4cc10d5080a46d2bb81bc3406538994e0ec481471009481392043e86d6d580463c7d2b5d)).1
private def s73 : State := .search 41075 53568 61 3
private def z73 : Certificate := (decode 4096 (inflate 490 0x231b4425e0ed184893c4fe848bd3f2f79c29b9836cc080c33823ea122e4fcc39c75d4750b35949c10e34e09c2809060bf94e3026e5b96381a1528530434420f5254d2be225c92a6f1c92830685f1942c087f853cc09dd6e6cc09ad090e33e3e33820371a1127c65930259424257e7c418dd455474eaab0dd83e57b99c95d07071997e4cab8218a4a9f17c4489254f63985c967c64f30215e85b3025b5b9530279424284f94790156208fb738e084862a0bd850f609358796658005ac2438af871ca0c4c92a05450624495080b821be188ed3a5b22a78d126040f23c4f68428625eb0389f1de10238a0f6281a93a56710f66c1c40dfab35e165ab21ca0c2a2fc758b0268db9d302656cad4c484876a0c0c649d3b2740b36148d823ea04dac0c1620bc900306f1a7ac08ed254cabe3255be096047092a19a70a72648470a1872ea0dd823da04318a0255f4457c79a5024940a070f30c5804f58119a4a9e57c652b0262c24362f888409f15da0f224cea609628298a0255f2465c2c4b0420c20271b4ec6d2b8a40216122e2fc98170a364181b88039de2a5b83a6a04aa810205f5667c756707ff12a115d42bce08f2848befb5e020de2aab83b8a04c2810319f4927c74a707a12b06f126691e1610b235608b2810fe1a2f86809a71329c1d89029a985c10613c500092811fa10198da46368144c2813049c185db040205e2a7383bd204d48103d1f5cd64c4c00733c65a7075240989020723e5b05600291f2461c2d2a5540329635d)).1
private def s74 : State := .search 775 992 67 4
private def z74 : Certificate := (decode 4096 (inflate 493 0x376c0858df99aea0c232fd10af0b764189b0c475a81e6f978de1c9585196081b8da1d67077a4084ba4ae9584f2456c0870df9996a0c382fd58cf0b424188d0c41942c8b5823ca04308a0fe1a0369c68a7075240b3ef1838a1bf1d5ac0837e550c09210908c9d252744abe3c338686a368413ca18f11879580bce125f56f1f1bc64571a25c2df3040209e326383e6911029a96008d78a92e260b8596614e982292f8c3858860932560114f2b13c64c71a51c2dc3798e1846304444096102384200595e30d21a148c206006140c11fb07b606e40152c0b38a0256c08d325433ae083c4fcb8470a684187f1419c5021db27420470d0713e5a4f8f26204aa883a2081557c39090604bbe603794b5e2a4b8d02e16d9820198f15e27216102a12b01f4c26c2071141fc34331b4f46d144f8f63c25bfe2801390235420e508174344d0d08e1c6505560148f2923c54871341c2c03041540584438580614fb8a9de3bbc07cb06f163b413083b8b19a14560b4c500eed7d88c7081145049140dc6d2b1b4693e3df50b4610b382b014ef11494089d0833423b4318686f0e70d2cc9802d8684236978c2311f4847cbd0f11156880a8794a1e32038d3de614b42c00c2018237626779350d2a554252d3b200c954c21b8aaca0ac00c48d049385ac614d182723a250e1c0cb00623c64871a41c2c030a3dc54ef268e201bb1a5bcc28691905b0332016c5956062b470c00703c65ef5696076405682580021b945190d7435428cb004004a4056152b02b1c)).1
private def s75 : State := .search 775 992 59 4
private def z75 : Certificate := (decode 4096 (inflate 688 0x120e0ef589aac51a457c38d5062549502b2831d24a8745c1091254605e0ebed939e26b981034cf132cc08a70c4c780498023431124789a46047cc4ee4a192b48ca854a7dc452709081be221257c542b021317e5a97838e0bf480bc1df591ee963a75548418f1455ec29bb0447409ed0203b5e1d31879d62c3c6fd4c6f0b03418bd254535e0e0b4bc2ca5060d33e3fce0d23e57673c625ef155dc1d2d021f4505d1401b2e26cb85896150387b161616830e1bf471bc2d75063b4951e57838282f0b267251f1fb80581f28bb95e101293a20df2455c1de50269408102f96c8a20bf95018b7041f97e5c6b8506a0c252fcb4af0b3e590a1061453db7132dc1c65141e450142f921ce16d9821ea118a54c1c70df9996a0c352fcb4af0b36418eb9eb502cdf2f1bc382b0a32c10371b4ec6d0ea7870a60901882c0181785b920c4e86237fec1811debec5823f20433868f61a0309c69c707882c03f274cc9d1eafa22be5e978884a36831846d08c79411e1d312b05e468b17d105f3073c442f18477cc471a61c4e0aac144507f0d0cc6d004c847d4160f96de818cf97a9e22118c22c1f1de3a92c6c3858860922600381f24adab00b352b03a682a60b9a0c386fd1c6f0b5d59015061b17e3a2581306f089812f2ff626442425505ec10f70835f0daf296bc55571a15c1e0b1056d5106cd811c64a9037c54eb0256c242caf888599f1514c087bebb108224cd77c75b7077d4089b080f48d0e178f85e2322882b6da811341840dfae35e169a831ea4a8e2bc1c11dd144183c0f945dc25274a49d08d787396089281082280967d119f2d80d2867116dc241a37839da4a8f2bc68ab022bc313e4f8c9c6c63b85a360865841e786e794b9e1c198212a115be7dbd02fa8302caf0b36418ab0c4431e279b24544cb08124501acfa9b3e3c9481392043e868ab9e0378c08d90c4d709771a2dc2c6b040319e2ad383b120484c0ce9560106c29ab047140905022b57d63045440b8c19989848b044e40999022557c2304585c74433868b61a188da00b10812692386144c11b17c41c2f541dc3982115b5580054ab02cd51e55)).1
private def s76 : State := .search 775 992 41 4
private def z76 : Certificate := (decode 4096 (inflate 576 0xf39e08b384890bf2450c08f708d53bd762017e2d607f8739242b407c2d85066b4247f1260952f69382126af8830c31217e3c4186f1266da8573ea12bd6f0e4660cd3023aea09f1514c08594065dcc518504c085f4f38c09397fd02620c66a29a20d5ba50560823c025a12394fcc0670a06609530202a4e08d2848913f2ec41861890ea1bb137033625470a74418348f8aed1290902cc61e7386804f9bb67c5473021ae153302635b8d30275424324f9594e0809b987d1f1578c09b90909d54b10633514d1e8aab23a68f94d9cf90c45ffe85cf63bdcd2fa82ab9be76161be26fa8b8212f0b54418b14e2bc572adf3b0905f614ec18f69f7b9b5c70218d01a44f8af04f34e49c2949cb27c551302615e1e37c58c0b8a80c613e53ce0cdf9c9060d5f9890638d3b1082848fe7c9ca6c3ceb14029ce149c830f680cb33c1c31e01327e5c53851520c32c2b2604b2b72260420d0bc6043789326d4ec848651f2bb80591f1582d28f3041fe14f302775b9b3026b42438cf8f8ce080dc68449f1964c096509095f8890628d14f18caab63f88f94dc0f50c4591e3451c0ceb9ea788bf6385757aec166b810d0bf2db9aea044e8416a11682e2f9d86e2ffa5370219d01a24f95dc025d40813e32f1812f2122ab02c20c11ef87304998118e189867c65d3021b501938d1968593021a685130251647baf8831fa8a38c1c1620b291a19170428495302f8893e189d67c64730247535998374c089b0c4993e2aa98108a80cfb98930a89810830af1812f36ba06c418ad450c6ee6b0f6a3f9dcfa80ac4fad8070be8ecf9230e16fb8fc010a178aa1604c18487d9f1f79c1019a70933e2a998131a1210d8ad20c6da2a520c1ebf293964f94620c30c4409e34f181036d40a9d441dd083e9587b00)).1
private def s77 : State := .search 37925 49476 61 3
private def z77 : Certificate := (decode 4096 (inflate 509 0x6e841324a8171418b1254485e348581019e7040439e166c831ae188933c1d4d0918e01b5b2c6b2b26278d32604344fcbd270a6264b1006f2505cd080cc6106d581357225783b66121dc738bd02f9402e081b67ca5e70477424578025d45f5090b93e57ce4d6454f1a14c081b73416d6d48c848b69e918118a189047c55554156a1e22bdc8b5e263581020af1a72c08745f92316046892a1817042fc3137e023c313ccf8c96604c6a6a1305b43143121e5d688a24cfa60c2a542882be96837ac08ed2542aae14aabdb2e1432830471c22830a0bf247cc084f406669c794064f75f10627545f14d50418711266729fb0427c20afa59d4416720078de16c6b21aa0c392fc75cb026cdb88b025f4241b8d4142433550441823e7b484e4e9593a3cdf5637c78bbae81c3cae578e8b6047192a60df193adf02b022e4950e0b85372f6e38516393503041861525dc1dad027340812afa22be5e579425e2b058834a081e37c551b0241c2426af8f9ae08b5ccb9a1212bf0a20c42a29f614dd8212e101791a395f1d65c1d4502614082b8a5cc1c32af8faae08a5848b8bf2659de6d2be8109628318a009971325c1df9021dc3433ecaea1457044f424629f937900c778aa6e0eaa8122a040b67d719f1d19c1da90287985e90634c311b62049be60d7871961425820763699f629e1c49854d4b04af0d301caf9825e1cf9852e6081a8da4a368613c5674b060665e50228c20271b4ac6d02c9851260832e2800411409c6d0ea795a9e227c841b34b0558009c7075440b350040b861461851550b5d)).1
private def s78 : State := .search 39775 51832 59 3
private def z78 : Certificate := (decode 4096 (inflate 510 0x1a4f970ae087c92a11970a6965d170a11418505fa385e0e13f00b53f3059c2859061ce143302435b8d371c28a6042ca032ee692848709f1fc407eec1347c7cab392e13eb88f96b5e0eb5bf95e16f2e6e3825063c4950242831824a8f73c4df302021ce080e33c2c990631c31106783b6a1236c032b2773696c84f1a44c08609f9784e14f8cbdc2b74155946085e821c64a8f6bc1d5b0919f898b091097e3a6581088bf2645c10a12543bce147ccbb4e14548309280ccb984aec3289315070a50418514f7dc4df707a144167200a9be221357c646b021297e8857838e8bf2d4bc1d839133c2c298caa8a20c52a29820c48f901e34fb8385bb686814ca94eb8c9b604eb84858df110cabe2ad5810c4bf482bc1c5f406469d15b5d02a39b5050418e1452ec283b046b4092d020235e2b328832a083e6fc98b70a0b41848df968de167ab204a0c2dd0a2604dcb7705a10906bbe3adb85936086d84046469eefa1608ca914415f6d4032e121a37c7c37045ec244e5f979ae0806c43535fffce034df4437c74d7077940bf01091a11cf2833c7f1499838306f0b5d418ed2544a5e34f981156a24086221df2475c68d70714450611404b3e3a33859a6090188300a70c4b13e2bb46c42431580f48d142f8e9ce26b383f68530d07a3e5b426124604488627e4e8d37c787f0d0efb14f2953c44b9083642270582fc20cf0810c50009c8111a101c8da62368168c2a62560fc8d1e2f8f0b61a0634c34168fae23e67dc0948d0072840861a0947d13e7056003d1f2f63c38230a70c13440050409595d)).1
private def s79 : State := .search 925 1178 53 4
private def z79 : Certificate := (decode 4096 (inflate 726 0x113417458451680184172b3dc112f0914b7e60db8535a0c3c6fc78705f930ce087ed45d8b10c4e541bb0425c204314072be48cb8d12e0e208a0aa45107e428e7116bc2420ef8fb6e08cb848f1bf2e0dc1009886a64c0f1aec034df2d37c74d7077940bf01091a11cf2833c7f1499838ddbf1d2ec08326f8a91604b6848609f29b83a332da81116101891a7e368174c28d30429422b7107c4104edf932ee086d92a0853022543127ed7dc68770b46c1008e78a8ce0ee481292040947cb620aec32087b0229c950ccb820d7d483851f608e6813ea0445af9a608e4810ba1a36868161e56023ce084286209370b0ac284b046e40959023557fa4b0b8ce9602b8a0112f1539c68670b14c2913046c5f1070b9895802698221204b88119211d612434030330718490d0c4613f201bc5ab6ab0403e614b49c805716c209e2ced83b295608960552b38303c60eab1e459803f971ee085392a0c0b023cc3137e5d6ac2121ded9c6103f868319f4927c7989027c5c6946388b807f497bc1d6f0908abe1c0483025df2f1bca5af1525c4c170b6cc100cc78af1390b0814415bd7421ee086892a3ed4be8105a468b67d119f3053ca04f1971c1c120f9301e3f35303aa1217a8336083f86846369a8da209f56d611e2218e04e0c06d8406e368371c2ca30a08c13a3bd204201505560389f3308c11210250408fd0a3dc656f26cb00403046ec4cef30a1a46402a80b00f50a35c5556062ccc4c2603fc953aef871ea0c3ec2f043723448be902f9319e50a78aa4e0e0f07cbd0f158830d3b021427e5d693ec2012cf9829e50278ab8e2663858460803154e96042cf3be3acb8396a1021868ba1a0639434450d0961e74b014450124f99f4ba3bd20420bd044ec2e065809c61068385bee3f4b474b05716cb00477191bd225816905d4133415856066017549d70b42c1095080423e5e878f81e32f7ab4b02720157640c978aace0ef88104a308c07d265813901da08cd89f64046383ef4272019c591b0b35c7e38602f410471635428571ff8872402a560563880ff172101a8c20cef26a1a66403d8b4156038868265805a3226682a80b011b073941202c015317e2208682a5804a322a02c05ac1cc50ab600963f1044d014ab052b02d03)).1
private def s80 : State := .search 925 1178 43 4
private def z80 : Certificate := (decode 4096 (inflate 522 0xb7ba30418231b4846d0c078aade912c055e820679b9822e08e51720c67a2ab397b1467249f28e71b6188953c6953020463413dd62418a3f2eee7ceb1407c0581fe184344f161cc58f90a59c7e388653ca157046ae44af075cc244de278c24585f97a2e14c2c11e6040439c11ed0916a7e5eb38214e1898f0176b3ce2ad64a70a72418344f8a92604e2bc026f87181402725827c91ef2e4dc1127936bc68eb020595e265581084bf1d32c08a92542a2e087092a505f1131c31364f8cb260492a69a304a181112189ee1670611267bbe6735879de2ced83870df1506c08765fa3b5e0e292fd1caf076ce452f0b3e41821b152418a34514418c50c46a1e34a18101aee0c77c996f2b5bc56751073410a50a67418c72544ade26ad811664a80334951a9783a5a122ec03521231a7b06043f8a0564e845bc39eb0a3ac103d234b48d122f96c8a20aeaa2051d061337e5ab78599a0c4992a3daf0706f7531060e83e51690f49d352742b5e1c958234a04308a02d9f5c67c9b14d98587a0c0b5bc2d2d063cc951c3789836046c92a00a5f2b337a04ae810355f4457c90970761408bdaef667caea78f3df26b7839a64a8b4bc69f30222c313e8f8a846c61b85956087184186100633ca14f0e14c133e580c9be22be848689f28b83a2123489314ef110e48d16cf920ce34d3838861a3ed243cc01847c57b09e8114e106d840b228006a408a5080dc612718414e956014ac294b045e409d9022d57fa4f0b8c15867385ba614a982212f84385b0615960946d291b45a3e3c38868334436868670e40846a82387f88295605879587a55)).1
private def s81 : State := .search 1025 1302 47 4
private def z81 : Certificate := (decode 4096 (inflate 785 0x1d90042406c8211208d189d80152c0022e1212f7bea0c5e92a04d50635495082b821fe188d33c1d15b363c69630205fff5a448625ab0278a0055b047340a751063410f90477c242cef94aee08fb848d9bf302dc1008b38234a120d23c4f360f77d4ddf242dc1d75023ac202d234285e561788c8a20adb6a6e540f3bc2c9d0621c951cb78d0b6044a92a00b50c44d9901091bc5006eb8d1ae0ef2810a2281091a11cf0ecf958cf33504851ef783ade120455c11ad091927e5ca3853c20c389f08a281c91a19cf2833c449508394203fc0ae9b22c0b7bc2c3dcd57c45b9090e83e53694740866cd823aaf83385aa609fd3e70e1e5623cccbd0612b7e48798104fda7b898ee16758515608e2be24e1609821321054d743cc05dacdc84d140e48d21234533e924f9309e221e8c2241f269c16025274102e1699851a608c4812e20474afa0609c500392046c841d2118fe3052308181a01210250408fd0a3dc656f26802169689960ee2c32fa2b63437931583d202ccd4b00bad0d22c0badb098f2640c1841cc7bc240eb3823f2122dbea0e1480830f62800614089d080f46d351b40bc61471822aa20aec324a5414eaa7f6a578391a188843c6803022dc20c7081945000f48112a101f8c25e3081aea460e2407c4c01170615e1664e5d61950230c20bd0811c346b0d0846d0068840e349352b04bded8830a29eab8395a11da18c3427c08c23c1f1e154e98250830b6280e17ccc53045c4093102eb16210388680670603f420291b41b0e16c18510608fd8d1de5d434541581be0c461172c1bc58ad0a4dc578e0e96046407a824058072851638a0343d1fae8a645682bd5500feacf783a1a1218aaab608208a06636968da309f4947cb88f110c6fe84af6f9d80ad385263d127458be48d3839d2118f1a4343118484611b2c0571414ef9202e16e982132100e07cba9697900ee2cad85cc504b385a2609d607cb027203b4111b1a6bcb60ac0584085f1608c806b164ac4ec0025bccc570e4adb000ca560ab440511c2981060f48d1ccf8e84e0e68840a21a208686e404e823362732560ea280867cb98f0e30c105f163b428b7196bcc2628249c2da304384201d2c08c80f50482b01810215c5835200cea80b464185e5bf40aa2b8e14f621e2a0383ab60e4a8219770288686e40119002a69682b0168c85aa216e81f950a9619503d0d1f34074d00b750a4802f2aba05515f40848019f42cedcb303)).1
private def s82 : State := .power 25 31 41 1 4
private def z82 : Certificate := (decode 4096 (inflate 528 0x1853dc7076ec686f1d0bcc2da9d950ab8e278b0c62cb983a261663873462722601e208748b0665444822b7ae87c325aea199508a2c89859550307164596313565d0175a15854b11c30bf6087c8404e40468210a08998d29e4d9613c50405fa405e167ce6b3e50738207b62ace5ec5190621d5f9cda8489b00caccaca121227ca52704715fe45105849d08c78a83604bdbfb5e0eb5848715f0e057345f2825c102c2f95a2e08e1848a3c44fa8bda121a67ca5670473644cf130cc08138d556cee6a2848830a718115a1891bb1cb50559c958470756c1c16378591b18af94bae081257ca057043e4950e0b8223b658d414246f3e424245d1262ee421837dc1c2d27449be886f96cca941b9451924ef8cbb6c68d8117a4a8635c28359745c28f98cbf0120c33a966c451265d304f141dc503d274b76d757182c415d4643db51e778593a0c7d92a396f1a16c08d3254010f3d73524245d3e6f4095d021cc501aaf9315e1ca5821861041845a21e5673cccbd06041de16d6831164a8e1bc692b0233d44890c445316d02734081e2fae0be3a0b83a72045684032034a29c45ef090236e088b848c1bf3005c2959061460077140949d08d79595e22418417b5dec53c54a71380c41c9040b3be1cb683025cf0b62418cd9effe70cf5f22c11790211c345b0d0104e34e385d74c06a92a0fcc448626384db89a6e165582010cf1529c1df1025c60684ac01aee16f58535608e28120a0456afac608a88171833383009e1a338684a36988da351f1e1c6937072840ba1a26868670e3291308c71351c2dc379ba962103886806008503c46d80256574ceab)).1
private def s83 : State := .search 1075 1364 47 4
private def z83 : Certificate := (decode 4096 (inflate 662 0x25200eca8c90424410b10a32ea839203bc951e7789976044392a00a32547b5e0ea1848ef00bc848ae9f9d1678eee578404a4e9c93a046b0a2ac1115027940a070f2d4d0153b0400e041a77c643b025dc242e2f9482e08eacca02121993a106f2b6bc44e30830c20271b4219e2ad385e7cb93b11459a1a93ec0830ef8ab9604fe848449f28f2213328681156101c91a63be99853a6084ad7574c5160af54ff25463de0e9184812cec0848ee281893a4e468d17c784b0d0c46d0cc794b1e22aa883c20850ef07a0c282fc77681293a295f5617cb9cf2973c55a7070523e5c8788b2a84ab032ae08ca848369855840a2282f8684636968da309f1ee304b7f426037a04228a01d4f1909c69c70b28c2ba5d102cc4c04e8403f58479491e2a438d20e1601820aaf40058408a108204206f164ec2cb71fd500d6f479607a41743d411582ca1300e10a21c3ae870851c24295ea9003f1936c08749f999020c358a086281191a4a468b67c787d0d09c610c479491e2b1056f5d292a1503e26c08b838ef0b1e4182176534088b08fc0de1a2b8686a3680324238c0aa12ad07113ec952b8e384186714068be66a98221205f0324234c24868066a87d19ce10348a03c9f3328c11610248408c108204206f16154c98255823720431868150f1941c68070b3dcae968a96057b80563c3943041bc58ad0a4dc65af2d9130101020cc805b166ac2f540115c5554c1989802a8a60960e01f8c91604ead9bbe60d7872e6083ed246123184683e880f9781e2342580de28298a0259f2e13c3ba4208686e404e82336263796f64102f8e84e17d230420152c0f480b50482ac0e9081a434172c03d191b3412c5af4023bc91af3325c7e008165c47080b15489805d841a610128da251f2441c1c9d0466c4c6f26a325606583d42033184703e4877999ae2a5796f1cd10810434152c025191560010de3cf28256d60218b0a9582aca8190f0e1dc546f244bcce38825bc9a8c86aa217e242821b215b72b7c44b1631410d90a802056715565d01d3b15854b103)).1
private def s84 : State := .search 25 31 37 5
private def z84 : Certificate := (decode 4096 (inflate 620 0xa00f938e66c28cb042e420690d14434192c0ae599ebb051ae0436a7ace349383a82044e8526e1ccb8fc0cc0768407230979004a40218b2e60f7a0092e535442dbd1f5a0cca8d9168e2084f1e2cd68193b052c16584054ec6516153420844822b0598402e192c561571d16bf8e91604218a0e2280d47cbd0f2903c39371fcb33d762237e2cc93c422ce085fb532a040405c101ce785a720c47f099e0e96848970086d9e35357f53c4d53021127e4c9385193318803f91790917fae65105785e32f52a9b1f6bb7531d804a821d214938728e1ce38aacac00016619193b11458ac878f3c626c796ac6008022411631363cb554c068c4d64ab00994b1957aa001f5a0b4a8aafb9998e324796aac04cafa026b4152c1550a95db836b4157dccc471f2c5b00fd74bbbd760a41c08d7254fe3911061dc50162f999a60884812e2045484758690d00cd4b6be760550a81830c0bf48c6b7a044d8404e368371c2ca30a08c112102de902100a9d2ac047b8d06e0eec8114a10118c208070b5dca2868c9608e2d32583f2043e86846308403c455b0b75c7e8c8abd01c8f1521c1dbb073d411ab132bcb78e278b0b62c18905d43920052a980b282ac02c582c193c2afab0be3a53858c608488402658199011a08b589cc9580927d27e643859ee1c9b88b9617034321e1cbb8a8de3a5799c7104b7935190b5442fc485043642b6e568e1806d0d114341f2c0ac8035200340d08078726e32579205e3b950b48073161f45aea1795054b02cb0004d70e45c55cf1dde01eda899d854aa8132edc7516192a984ac0aa2a44c0058b1560072408c90834420272011c5873160ae58094b4cc80392010c5833aa094803f2a1345a008333cbade952b0152b004023626d78e85e616d42c00c28b870ce2aa796aa982d38aaac158403dbd062a5815854b0162ca02c005cec4d161945b08328b0a984ca55300d10a3298954c02c9582b1c)).1
private def s85 : State := .search 25 31 23 5
private def z85 : Certificate := (decode 4096 (inflate 947 0x3ca7023bc2083082ab0e5ce89e2d09f0b4ec29f304e88e62c1a7bc10aea799adff65713c78e6df8c8322e0c1bc2e009183a3d7f1d0c45c2eaf873120d751eb7e4cf38218b517408d40aa82654c9581f3b06d9ef73491e16b9821c8073c428d8ff2b561fe225267c29723f8ca90ff2d50c5c02a590a015a3f979260c404fc7e6a798689a1a05771fe50143fc38ce3f873907f155b45c128b810f49f1a1245c06508b8981f0b3f4188f25403369ac2830dd3f2d80c41b10819c59aa478b801fcbf978e60c1e23c28d12140b6a0c7292a15e7043ec311773765fc8f13cd8340f1aec1fe106f8400cb7070acc61ef583a6634cf0fc0834b7822547f5351c08f7254e1be2ac5be674d151604242a6b8a072b040cf2a9f708001c33c078d0060440c4bde3ef788de9ab79bbb021230bebde1c7d852f609033945000389f103c2efab3be60f78737614dd854c5c5020f7b738d0a6a03047b858f6143d823ba04338a0aa64fee1a0e14a08309224cea607fb69e811de1057840ce280ae28e6083c9f242123889317ec80c11ee0e1593a31df4877cb96f159d2b8cf11685e00302604243f274ff6ddd02021de32db89b6e17382c0300f1300c08ff082fc2004bb8387a4e8b37d70df269c201bd023bc20ef0801b6e0e1293a38df2d82b0d77135dc1c2ddb7340a06614ec101a6f8f14f4b600035a04051bc7f54000a96272e9899fa44fb6ea09a7076cc4d56228a1aa100733c795ebf979a718af8aef0470e480fe3e009e21df70450ed48f0b8015c0f1d581fe48688b8445f2be71fe102e8a0359f2d913b6222d6fd1c2f0777408b3082f4203f18446b32c0f57c74a70b48c294304274111b13b00118f1941c4c070746c2d571fba846405a8210a09bc064d0133b152c0e90a2b0aa64c927bb9b9ec6c0fe14582fc10aaaf821351f046c07e0efa5fc903917187e8688f899c22e1303c2941214038e9ad2830d0bf2d0bc2c7906c51f21a07752c0ac051ec1854af83a7e12152a9d22c1401c18408f899b6042ff55a4db088e1fa16e81fc7d813c421ee08fa848ae9e5b85996099637aec12c18b83def1a62c086f140f48d21234209e2a2385c0d971e39c20b3080bc611a0fa383e4837985192b1c306684f162d428570e79c572a11900e62cc583a6627016026634a78eaa984278eab05932580446f044aea554b2951b5673c4a29e7ae33fc74f117097bdc992f215a9c63850620c16f2ed1a96e82bfe1018bf3e20c5ea2b63f955744182c8f95e8ce59e23c4d23719d3ce10384fcc0270a024187f4f38c093978f308ea5b612c49936252424308f94d9e84ab3ac1025d41027e4ce3852e20c27a92c604acb76d86b4f48c08631266589f1090bf9ebab2811e6a2e2a69e20c378932740d8fe23e53700d55591060a55411063e55ebd0188346100429c29c9061a50193730875077126298e14988308ea5b66a5b9230218d3f3a3689336cd228833b86f59c16ab41f2a98daa55)).1
private def s86 : State := .search 25 31 17 5
private def z86 : Certificate := (decode 4096 (inflate 688 0x189ddcd995101673c43bf60c0a5531208aa27cd844bf8c94a2e6e4fca043c927c5736358a0053a9f852353f0a2c0be48371fc1c52b38b8adc7170d9ee0d0039c340e2e3fca09c7f8898cdf0a4d2fe2ad63fcb602b68da0d5e3f83b899f021f8de04812fc1c5287812903f0b8e15c27073eb9e0c3739c5c1e1d8b82033171109e040f2dc0902bf96de8e3042e05e0c107ccf10c803fc55a27f92250ff1d2745c646f838c99f13ec94608007fb3e04fd47c081e618b8e00f02198be0ef51fcb963e843c10cf254a3be233a55a06081a2dc18d82f8205daf0a5cfed53060b11e08f8ca276042f2fd21af079d2ac0a009e205d5214909e085aef1ba0c346fc902b021817eb8e785cc4ac020245c7dee786a55b023b495084b8215e189667c7e628055e44af077f42425b10a6311f1fdc0a8bf1d1cc08fb89c419b511c4022a1210bf1a20d6840aa39bc2fa0f3d6b0994417e7d6c95dbaaa83ae07f482bc1d81090ac8d29234309e2bc45040bb8af5d8b542ff8ebd66c028305a4ebe8a08a282a35c5c02192fc12b6ad0bc39e304749be043859c5c3cfbdd8ce0c1061c18980f820512f0a40c85123381236ca7e0fc5684cc840593b3c4887678815e2fe502c9e214413c421560c33fd2c728088b8f798216fcb56f0b7d418ad25402aa20f0840b17717048e1ff481ec5c06be8b8a4df0767ea409170d11e0868ef2da0c5992a05a5062c49516e78d2e60405ae9601f1e03a2278884dc086e4f89b122e021ec09b7b52bc1d03090b6c529c947ca7c81f07ca6bc88848b224c1c518e2c2f3dc5c2afbb21aa428d11c086adfa3ade0e2fa03234e8adae8151cda82820c70a2a76141d8235a04e681628ae578f205df026583e045d47c29003f8c80a2e004ec243d8e7a418cb4544418d959b493e10238a028df2435c4cd7071a45018978739608ac164179f54403a97f4959c08a21f949060c306fc784fe3b39221898ac14e1043d748d00ba91a1caf112a9a228072bc7caf1915c685707552b5cf11062be8eaf9795e50978ac05ad08018ae262b85b961465826540c978a92e26ac12450562a9144162f59c1b234d5)).1
private def s87 : State := .search 3625 4680 67 4
private def z87 : Certificate := (decode 4096 (inflate 432 0x8220c50aba5e32b383be2040721c1c450dc78a9c1080cc610e879421e3e557ec1fea118c2150f1f2a966580211c2dc304803b60e0743c55870780ae640002ccd4b0558407a368b47c78ba0f8f15211f50783e920f96aa9772000f491102e356d5b434075b1e0ade26e1cd18201d0f1921c2e005f9a0291f1ee306b7f95007449108ba816705818e92308148c2ba4ab20c1003d24440b8d5b56d0d00118c23c1f1d80ac6401dc3e9b8c0a80ab68c8723c57880b07cc10f159130c47070683e5e878fdd40221826f602b00acc4ac03e266b357407c7833184423e48c389c05ad040dc6127184723e3dc60d6fec02b870c609be54408c95f50c112102bd0291f2d47cbc8f11094611c0f96c89842385b86080703c572a2cd5a8205aa00182110040cc4c013c3f5b8c0a80ab68c8158c286304df2a20464afa860890815e9170e68c13359a3c57d8304d108a1a228687b0e70d2e578c1ac398211aa0d61cc108ba806e82abd000550d1543423184f461160f8f0a349b8eb63f8c1ac398211b82c420d108126aec00907cb80f110adb02987de00154c2e38341f2f43ca00f1541c1ed06160c288304604080b0030a060880c0fd1fb07ba02963f128420c1081043405016100e16fb88e105f160a9580a65dbbf6167b88e105f16152c0b3b72741156054a984cb31)).1
private def s88 : State := .search 3875 4992 71 4
private def z88 : Certificate := (decode 4096 (inflate 477 0x98812c6308138c1099082642014aa57d2d005c8409a1a0e47cb7e7602dc4589023e57da30454408450d11434552275410104fa413e4cc795b1e2a63838211f2e43c3bb8178c2351f53d611e22168c2341f26cb04e309ddfa3e3dc60d6ff8ea881112be21826f644c211c1c120f9701e3f75009060901604e0ac0138c13e03a868ea1a0a80b3a080118c11d17186fd6d0561bc79090242408b95f28c13358fc78aa44afaa201f1027c408d9082642075abe41635d0330ac609bedf192bea182242050330b46145182322f8438588615b8324231e00dec710e87888737f01600281f2dfa0aa64b00a46d104fa4eb18f110cc61108f9230e270569410311b4413e928f9831e56c78cf101e0f9321e1d315cc1c27184eefd1f4747cbc8f11094611c0f96de8148f9811e52478cb0e0e0e07c9a386108c29c3045858d0713b002c1f3043c4431c0802110f110add004aa60cc5001f8c22d1f5c47cb88f2823c6447070683e5e878acc96015e0461108fa46b10f110a6ff44228687a30968c2341f1e184345595e30d21a12c3c7108878ca0e0e0ade0281f1e80200aa618198008479421e2ac38d10e1621bcc70c261822420490811c21002ca8921a38868530f9514434311840db0211840dd014b18e18039184603e8e0f9781e23aa0c461211847cb00b6c0fc805f16152b06f16152c0b3004080614fb8abde3b8417c58dd04ba13a08ab02a54aa833bcbe968a5609e2c55452b0152c158552b03)).1
private def s89 : State := .search 4625 5928 67 4
private def z89 : Certificate := (decode 4096 (inflate 533 0xa67cc0cf2933c55a71a29c2c530403b1e2ae383a6205be0acc4ace78f332047a8416a1035868961a1c8da00b9081b4341c8f96fce74b3950359f2419c1cb50812c37b4148da62368f47c7875a48c2108f2923c7e705613c79e9020946d144fa393e5e279431e3263838311f2f23c38c30a9c1580289823e204b8811b2104c840eb57c834697b20118c29a3045440b3444af88609bd82ac15102eb69859ab5040b2c1e8c27a308b07c78510d1540561d12457e006110de6d800fa4e0ac0259c1cf5081ac344b0d0a46d291b4413e3c26d24610c479491e2b3a55a4e22568407a368349c2c930a44c11f1025c408d95fe922205c6154e9580d27ccd130442409f10236420d9081d6af9058d74e1005c840da1a268687781184623e3c348687381dc0128e342385b8614e1822c2c68389e8b1e168c26a308907c78550158747a248afea839bf07c7a006120c102a55402ac2b3140332042d868144f1509c4c270b38c2963044c58c470b70c126a6025420104f9331e3ec78a98e266385946f2878c90e17383006e308947d1358479591e2a23838241f2e03c7e6280cd22205a62c42069ab4040af40b07cc10f2943c650707b4184430a10c11c181de0381f2f03c47082f8b054ac0b15415600413c47e074841d211f5fa87b0e70d2cc9802a8686630918c23c1f5607cc10f110ac0d00b081744e108284207f16b41858304404097b0b1dc57082f8b37616db8afd15b07652c165a20066b4c58840d21a2486852308181a037ac08117a14bb8cade4d0042d2d1d2c15c5ae8568526e2aab03166388009c80ed0446c69af2d553086f26a3254c265ba018ad03)).1
private def s90 : State := .search 4625 5928 53 4
private def z90 : Certificate := (decode 4096 (inflate 536 0x6f409b502ed0144f2b13c38130a2a98a1a128da05130a04c12006486804530472408630d10c3404e38d18e272259c800052840c61a0f47d591f1e4c40a0ab1900154f1f53c54a70707eb18f0e18c2863041541579200194e265385b26144982312c66385b460864841934bd90713e60279489e32e3838291f3023c38230a70c2bb8108da42368b47c78550d0cc610e878fc0d0ac78c98e0e0847cb90f0e30c2b2c13c3f5b1e0ab00038c1adfc05800b1573c144f937c03d1b4693e48938d24e0e21868fa1b682b3de3c0927cb84f0e44c2813040bc6137c081a360e8cbe24e1649827f4f9080331e3f032dcd006338d0ce16e9851a608d4b184e16f1821b2104c8402a64b0900319f2e53c7d4f1929c4ca70b64de58f1931c1f7ca8b8cc96f2a009a608948139204528418a1021d5ef8a90808c6123c09895806138984e1671851c60898b188e16e1824c50ac78c98e266385b46080743c64870b81a118f2823c57880b07cc10f15d10aa1a19c39a21038868aa02b04458c870b60c2b540038422b6b00acd4b00154c11290214c34630d01b8e26e385c0cd71619c34231b401ca1031868209f4947c793102993aa08668411a103dd5a9205fd0fc612f1840cc4f3160533e5e679429e32538d14e16c9bcb1e326383a6204e8b8cc96f2a0ec6d0433859a614a98239204e48118abeb1823a2e30d1969270e9838349f2e13c7c4f1909c4c270b38de48f1911c1f91c89d2c03f184fc611a8fa9a3e5c478887a308b07c760aac1b43427184eefd1f1e1a43425bfd10ea1a2a868670e68840921a2ab00311f2e43c4439bf80ac1e17c41c2eea0120c2ad8059a98daa55)).1
private def s91 : State := .search 5125 6552 61 4
private def z91 : Certificate := (decode 4096 (inflate 541 0xd67cb8cf1f33c54671a69c2cd3040309e2a1383ae204d8c0ce9596d409e6082b86846369e8da2c9f5c27cb84f110fc611bf331c6b89352b89e5e17872e608338687a36968da249f5327c984f110bc61128f9228e27c4a12b2de811cc10cd080693e5ea79409e32138984e16f18201c8f1911c1d1102e4509580f27ccd93045240989023e420b9081b6af35d60b70270600846d1e8fab23e60c794b1e2bc40583e60878acc9601d8c276308c47d1d1f2e43c4421c08e187a48881720d15f8e21d0f1f43c548707b421c0f1501c1ed81f900295602594e9600f67cc1cf0e2cc105b0d0946d391b4513e8e4f9789e221ddffcc471311c4e84aec3209e70b1cc108d080693e5c278f89e32138984e1671bc91e322383f2391105808e1a0d27ccd130442409f10236420d9081d6af9058d74e0b01c8da0dc70b38c2963044c40b7c54afb0609c5007c0e9082a423eb8f0961e0ab00d46125184403e932c0dc82d08403c64ef5396056416c09c80ed043295509434532a0aac0399e323383ff8291b4613e904f9331e3ec78a98e0e0847cb90f0e9a9580ca787326083e8686e309b8c2391f4447cc08f110c70262580c46d0663858c614d18266b90488400bb20054408b10824420610d1043437200ac7100bd8d1de4d434cc82b6c25bcba8c8c55309af2d62c0d0094810c61a0563c54c71331c2ca30a28c116163992b01e8f998c609becd1a21070840c21a0282ab006c385b061481822f634779350d156000b6e3f43444b07b16c20f62c32560b2f40026420120f9801e514b44cb077163342b2c015dc656f479607a417506cd04b1655da10019900f62cd585c0100b2c20095903)).1
private def s92 : State := .search 5125 6552 47 4
private def z92 : Certificate := (decode 4096 (inflate 602 0x8d2542ade525787026080e27cb49f2409c4d54ad43c39530a14c10291b4c7b20068d59aa1025868289f4727c7971025c40a0ad68208f56e48114a10108da7e308118c2bb8d799a6608f4817f8d55f04c11f1021b4344d0d02cc54b070b46d351b4713e884f9809e221b8c23be6a38d08e17312c1ca1029868c61a108da00e9a5868211f4847cb60ab06240909023e57ca304cd08a1b8f155e81e8f9831e22198c223e6c389e886dab4440b4c16e0471001e8c22c1f1dca80164aaa5003b40a5791e222586f68144f93403a2007a408d5080946d391b408261409824c59b074e409d9023357c530472408630d18c3404e38d18e2732594804f0d0ec6d2b1b4433e3dda0a46d08279489e226c844e14b070ec6d14cfa3b3e5ca78fa9e3253838209f2e63c39630a18c1055c559c39730419c343d1b4f46d1a4fa993e5c278885e308d47c91471ae24e956d38885a368927d4c9f2613cac4f1509c1c1dac23c39230a08c2a706018c34430d0fc612f1844a3e3c228687a308581960f9081b4344d0d0ee1f4dc6055e8128fa9eb08f110b4611a0f936e0a908196afa24884470c211820110f1941c4f2a00defc45510601dabe698235205da14c3404138d38e173136c582f1b44b3e88cf9319e56678cb4e0e0a27cc04f0e78c29e30409f0270f983bf2041d8da299f4767cb94f1f53c64a7070413e5cc7872c61431820aa74bd9505e368259c2c330a0cc13fcd48112abef1822e20426868ea1a059aaa60e2f868399f3374c11a9024a408e5082942043ab4c408e9080cc6123bfa12c0470d0329e329389a4e16898502608b8b1a8e17d2d369a6a600a46d104fa4eb18f2b63c54c7070783e4c87874c4ac0331c4cc70b68c28a3046458c870b60c2a066128c133488811e2be4182688450d114342d8720422386130c11a16380b0887070aedc2a589a96daa55)).1
private def s93 : State := .search 5375 6864 61 4
private def z93 : Certificate := (decode 4096 (inflate 465 0x245c1d79020ac6d18cfa433e4ca795a9e2a538383f58c7870c61431820aa84c4820c2281f8da11cf1146408b508354204b0ded0623680364204d0d0523e8fac9a95c8f3302c11790215c340ea78c94e265385926144982212c66385b460864841134b425580967077a408391b4513e8e4f9731e50c78c98e0e0c47cbc8f0e30c2a6a6035420184f9789e50c78c98e346385b46f2878a90e17383005e308d47d4d1f2e23c7c8f1511c1c15056019211a61c434510d0fc801501586f481080caf6163b8ae105f166ec2db715fa2b60eca582cb8a0142c10dd081dc3410cf998a608a48131205fd3e4205dabcd7582dc09a95812cf9819e1c6982768311b4846d1e8fab23e60c788846308d07c7684ac0593e4893839f2102e868da1a138c276308f07c7855326031204178c2251f2dd621e52878c80e0e2a82b00450d09461291847cb05f163b4138e13901da088d8d35e5aaa610de4d464a984cb03300ce1a1e8da114f1142408f9082e4204d0d134343387204226a8164c10c50806eb08f2843c54871341c2c030415415603e8681d0f1941c4d070b7dcae968e96057700403c64ef44960664046855d417341ac5b6ecb1548980528407e308251c2cc30a10c1101027ec2d770eee0198f114840881082f4113b1a5bc905522600de2c568526e2ad796ef0022b8c8a98b1c400e21a07a1a22583d8b0cac0005ac2c571fdbc05800e9a054ac152b0152b1c)).1
private def s94 : State := .search 5375 6864 47 4
private def z94 : Certificate := (decode 4096 (inflate 654 0x248c646d251b41b4e26d383f6bb40c27cb602f08401d4f1569c1d29024a408184fa413e3b7a1dc445b0d0d46d0e278f89e23fd3e69644ada1a04b30a4cc11197c49c2c9304fe9f2100663c7e62798b07636958da219f4927c994f110c46d104f8eb8e3463838aa64b09000c670b0cc29d3046a40929023957ce304f80ea1a3a8682b8ab3888961bda0a46d311b47a3e3c3ad246108479491e3f314309e2a138d38e1671820188f1511c1f9105560fa1a2e8686f0e648463c160f96de81a8f97b1e221e8c22c1f1de3ba2f8c385a860922600341f2f43c5602b0052aa20b00633e48d389b4e0fdaed0309f268e1821a0633c65a707ff353024fa393e3a1389c159d0409c6d271b4533e3c3586873d8279589e225c84172113872c1cbd0813c3477a48da66368f27c78530d0c46d0ec79431e224c844d5730737420770d15c34231b48c6d164f8f0c61a10f631e3ec788cd5b3070dc6d06338586614e9823520494811cabe71827c0750d1d434153a55a4e22768403c9f3053cad4f1949c4d270b44c1008c78cf13359a9a96008a78aa4e26938582614f1822e2c6a38584609a69c1807d0d17434371849c611c8f8f71835bf82b0cc70b68c29a304645f0870b10c2b2c15e0461108f8f0921a1ce047108478cb0e0e0e07c9aea58af906099500196e81587a0179025e4089d083b42067ab4a408e5080c46d211b409c614b1854e0b1340102e0e4e840ae1a3386846369e8da349f1e10c343f184331e56c788cd4aca799a16086e840319f2f33ca14f1929c4ca70b64de58f1931c1f7ce8b8d09f10451408fd0809c6d0433859a614a98225204e48114abeb182262e30d15434154256e1902398211a100d27cb84f1f13c64271309c2ce37923c644707e472284ac0593e66c9823120484811f2105c840db5688816982dc09c180211b45a3eb88f97b1e50478af101c0f920aa0aac0391e3e478c88e34c385886080ab00211f3043ca00f1501c1eea7084182103f8b056e85e82276165543d0d14b19c16daa55)).1
private def s95 : State := .search 5875 7488 59 4
private def z95 : Certificate := (decode 4096 (inflate 484 0x48be3a0b8393a102b868ce1a118da7a368d27c78630d0fc610ac795b1e230f314580c178cbce0e9c81046368b27d709f2f53ca04f1909c1c1a8f97b1e1c518574a20b295052468773c54e70766408351b4493e884f9809e56278cb8e0e0ed611e1c618232a20c15cc11d90211c3408a78ca4e26938582614f1822e2c62385986090f40866086a840309f2e63ca18f1931c69470b08de662580a46d06e385ac614d182723a250e1c0cb00423c54871341c2df71fa5a2659682b008ef4496066407a855d08d045ac4d582c992b01a2fa98be3a0b859e608568402c9f3053ca54f1549c4d270b04c1008c78af133488815754307614086f0d0ec6d086788a5204528414a1021868fa1a17c3e9849a49a98139022b4203d1b41a4e16898502608f8812e2046cafb060942607fbb40413c64c71a51c2dc30a30c114181ec80c27073a4231e348686230908c236580abd0037a7e851ee32b796cb2d06019c59eb07652ac1b34164c9804e84066368f27c74a707fe8da1a3a8687a309adf83e3d3a5811a1035868389f3358c1335c838420a1081fc582b313014a10138c209070b7dc7e968e960ae2d03301a2100d960564066823d627600023616ab94d192bb7165e802a982392042e868110f1901c69ef2fa5a7640338b4c98098810e21a04a5a3258238b0cb8e2f8b04640358b25627015803a68152b5a0c18f0403e669b88b6a14ab8ac8980ed839aa08e589c0580318b2a985015801a8c82fa0552a56018a98b1c)).1
private def s96 : State := .search 125 156 53 5
private def z96 : Certificate := (decode 4096 (inflate 479 0x6a469291a102f1579c1dd9020f46d1a4fa993e5c278f89e2a13838251f3023c38c30a879a22c0c17d259f1d39c2cb3042d4201c4f9809e52278a98e26a385b86f3354339e1c99823d20425868198f1911c69870b60c2883047ec1e706046408b5080e46d062385a8614c18220204fd858ee2b326031204228681e9689960ee2c46853ae3fb80a46106b797d0d3d2015405802d8b1ca1574155e802f9851e608568408e1a0d27ccd13044c40951022c420910818434053a560ee1a0867c994f0e24c131e1c8c252308f960de2c76824c958168da249f2431c1c9108104345f1627428b70e4ac0cb01d8c2140f1176c2c3728a322ac0033bccdd7192bd4e695b558014b0b2a98606807a40853a48c2140f1176c2c3728a322af40663c5587077ec1c8d045ac68af2de38de2c238b052415b55808af33ba05a388048408fd04334107316dc07a401c9002b08089a054b1f11ac586316adb0173135656d802c5665800568419a10168da3fe6c38397a08ed8d0de5d46464c961fe134342d1842d2d043798519252081981110228420272005cd03920cb0168686a32052b6c02d510a55418aac00170c10bd0456c1dab078e181db0b75c399711b000c2f1d73cb5560258fc45b1629410f90480ac05d16152c0b37404cec2a625582b78005040857162d410a5048e2086f2fa3212a88ade00dcf1d558152b74074d021200640580e98595854ac02dbd2a8a5656d600233c9ade952b054c0acdb964cb00)).1
private def s97 : State := .search 125 156 37 5
private def z97 : Certificate := (decode 4096 (inflate 610 0x1831377aec3a7d6c610c1046f97e16e690a650f0429e7ac4b681042468c67d589f3013ca18f19e2005230a08c1154e0840108f2843c7cac15879fa26ef5d8b947170728e047892a6efcfd822ea04378681d8f15e226204b18c2198f112a9921a1b8c24e308255b06086c84076309d8c2176fabfa83c1f2d55809871356574ed071aa3e26cdb8fa86f284bc38530419c610413838ba1a36868a95621820184f1971c1d71026c6072b4b400fa1a178c2118f2963c4644aea1a005d0d0dc610e479411e1db8960184f110dc6113f351c68470bcb35e4813838251f2e23c39230ae9415800ed611e1c1185386151c300190f155605aba5657aec4eeafa2ae66652c95dba9a18cf10ceb851320c1a93a305f4467c79090259e1ffa7cd2aad430412c34291b4309e5227889b2106c84470df16000861a1f8c2198f2b63c46f41b872a608e4be38e16b1821321074d7470ae579829e52a78aa4e0e0b47cc18f0e68c28a304ee15e3a9385a26080463c67899acd40cb042af8c608a8817d445a4dc004a304cd63f1e2aca803a255452aa20e5873e960b57aa0016cfae33e5ee78885a368d27c91271a49c1c430d1f692625e9a03d9f5667cc1cf2973c5567070693e5ea78712614898205e3097e04e10b07184500ce78cace26b3858661419822d2f81385826085c84173873535458312342b9e22ac8111a107a840b61a358684a36803e4205d0d04a3e888f99c3de30b62c1105021bc340c678cb4e26d385aa6142982292c6e3858c60874841535d352dd68047383b32041a8da249f4427cc04f2b13c65c707076b08f0e08c29c30a9a9603d1b41a4e16498522608f8813e2046caff4911021a434553a600c61a1f8c25e308d47d4d1f2e23c4439bf82ab008c79411e2a238d30e16c18202ac00847cbd0f2803c540707ba9c21060840be2c15ba17a089d859550b43452c66a617a9551f00)).1
private def s98 : State := .search 125 156 29 5
private def z98 : Certificate := (decode 4096 (inflate 598 0x21274583ea72c0c4803d2a8015dbcec4fb7e0eb29b26608c0810c0ef02389be087f07c29003f87400b32c11c59aedf85b1d7f110a19e08fad49f604fb84856385d9a06e544303c1818c18b859cf0a7148510838129e121857c44248f8aa86043f8a0ee282a992bede804807e16bc90a1857041ec498a83853f608d68121a0445af9a608e4b8ce95623889545f04668fe8e43810b93f2eaf12e100f67cbccf2b53c54271371c2ca304002e230826550956f76ea0cd5170abbe3e2b8214a188977c9197072d420430d1769230918c2341f1e0683e4c58e7afa0aac0cc611b341f458f1043042b54168c2383b1705ab62e341bc082a552fcb029203c81e0c2901c5c5a17811edbf2b6ac1843d00725e169cf413e51e4992beda9b9513c0f06071ae04604fc7dc3061b37e88d78580ac8d0830a2a43b8d16e273a7a41163075227e1676fda6e08304fc99870a70418771416c5037234015a102d868309f2da12ca5404584f11c23812ef27a050632468359c2c530a24c13e1bed30034c16e01580a62882fcfad819fe9cd090a83e52f787316088c810da1a0231c6b88553c43408c787146145182401fb0b18c137df519690aa6f8b01c8f15e22220488814057b200128e17d2d369b54b78f0311f2f23c38c30a8e20025c045441605af09beb8af920ce16098202dc3040dc6113f351c4f89016f410128f9711e1c9185046090157d0d01be2a420231848f0200ad83ae2c6a385f4b4d1c3ec586dabcd7582dc08e20023184783e3b95006f559105808e1a29d5a6204ab30c10371849c6104aa5c61c6d0d09c610a478f91e1d1c56c1c430d10c342f872a423ea0f07d241f2dd151908278cb8e26e385ac6080423c6587075840a0aac174346d0d09e1fad8f056884da4c3962103486da0ac15c3962103486da0b00110c137b015802a74ab0fcc51e55)).1
private def s99 : State := .search 625 781 29 5
private def z99 : Certificate := (decode 4096 (inflate 506 0xae3851820ee681758bd0462c1ce4df8730e4295314583eb78506e428678c1868df8eef0870e75c853237821d64a8f33c2e00c1838f1bf530bc1dd1090f49d2b74395386f1945c4fe845d2ac059c5779d81ccf96ac131022d428170e03c85082d830a9632a031760c516fc39e12144a5e0f015c4a8127b810f89f0b754188f4eb4a9a05b81ab7e60d385263d127468be4daa038de5657871a608b881405863383efae98f0a96270806fafeac7b810c89f0b6b6ec9f1f8028616ff90a29970247650f3022b624ef1fbad6818818b8c00f021697e60e3850c39b23440be3b22599f5b00c73c6863718a06636928da1d0f1901c4f441091a1c8f1541c69ef1d1bc9aea348685e40768212a099504cd053161b45b082e8b0a98258ec80c807f96a4e04224fcbbeced821fa1035d2471d7336bc850e53850220c1a91a2c9f4727c90870b7dc7f2c2f5d804f30a54c1091081bc595b0772c2f7020868366818901f20874855d453162e429670e49c7e008149ca30c852aa05271f68c2cb05981a0157b277d715f1d49c2c230a10c10ed047ac4e0ab00dc613d1843d0d1b341cc585d16cb02258089a04e5454825d46d162a428270e80200a90a3a458332a2aa295805312cb8e07a1a7a401f9509a2ca9838b38e6c820ea2cc4820aa2c5723ccca71f2c5d43b2a16e1902538f9922c199515515f40cca82a60562ac04cb15405600353c98e916074ec75161945b08328b0a98259b600d4f2d9d829560c9d82960b2fa07a54592c40580089d88a2c5530b8e3e952b0152a58058a98b03)).1
private def s100 : State := .power 1 1 5 2 5
private def z100 : Certificate := (decode 4096 (inflate 403 0x976b53b989071323cb5ae7614434491634c5554d73b08e2850841726e479827cec023dc2caede76042368a5656d565d6c2da6c41851cdee69ad078fad847afe3bb417c36b6e9888ee28158c242308e9a02277683eccc130446c682f30b7a17ae8aca83ab4208b136225980205d7332b41856176ea14aa8049c242a58dbacaf45d6c35a6cf59b80e34677734e54157bc119c3f93155230b73b75104b810caa4b389a4e0ea0811da141b8712e2b055d1f5b27d2a96a6067fbb3ddcd68da2d6c7f83854aab58989ddcd19510588ff822443f134945c1cd785ad20c1eac26a0471841fa1033868b61a148da0a74b0950b2263a3fc9013021c45054ab33b75288d9e2d8af023ec95685f9212e0f9a252be15bd001b81f045d2fe3b0158c801af58b8d5af0237a3e080470c1856df93470f3163a1be14415fc659c7fa41462e132bc100c5b82296122a9138af2e49e228d7024b8fe6091831503f1946df0e30298a660e5437c1052cf858e24290eaa3612322fc9867040220e153154c1c1e378590a0c6b862204f1adb152a3dc01e75e1090ec9d2d2745abe3db82bc2043141345025dfba9d61079840c2280280b08170b2cc1054ab0793e67b72b0aa20b23eb60fa552d524d6bb)).1
private def s101 : State := .power 1 1 5 2 6
private def z101 : Certificate := (decode 4096 (inflate 327 0x29dcd56ea281f562eb61410248c2d4edd4a96a5cd77b9a01f539d92208d38f17cf6b0596f0bad85a4d8d729b7a822c5995b2a788d0bc2cac4f5d811fd3c4319e2a77ae4d03b2aba8fe2c7c8534e2b8407af9d8db93158327d6c99638ae761926e2797a2a788a7ec7cbe7655d58d07f83a0726af968be3a6389c056c7d6c0d09f1360c385106ed7183d200eca8352a38412067d99aa608ac724d9c304224106a57812e2541811c1856f76ea0c587fa41ce04314fc98aa7a8384d1f2bb49061100410ce0eab0298a0ac260ad99f06344584a838b83407022a9da0eb35fd71c7021227e4c553d41cf8df870520c6caca5e3f6c17aec02b9850a6096c07cb014b05968808649e21fc8718419a1016e0401671d3045c1a6f9204e27c44ec4ec00209c1dbb1a1bc7602c03e428671555304c71f4afc4870808c6109434d482d06023410b90a19c57780151ca70c952c0fa26cade004970e49ca6de8ac2017ae9895154c36c000dcfad92b054ac054ac0cd6bb)).1
private def s102 : State := .power 1 1 5 2 7
private def z102 : Certificate := (decode 4096 (inflate 32 0x15aecae76573b081082d49a8c90950a9ae76114fdeedd4b1f5b0f75d81d0f1f4a954d6bb)).1
private def s103 : State := .power 1 1 5 2 8
private def z103 : Certificate := (decode 4096 (inflate 8 0x15aecae76573b0d6bb)).1
private def s104 : State := .power 1 1 5 2 9
private def z104 : Certificate := (decode 4096 (inflate 4 0xab7556bb)).1
private def s105 : State := .power 1 1 5 2 10
private def z105 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s48.Closed ∧ s100.Closed ∧ s101.Closed ∧ s102.Closed ∧ s103.Closed ∧ s104.Closed ∧ s105.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [s2,s4] ⟨h2,⟨h4,True.intro⟩⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [s17,s15,s16,s13,s14] ⟨h17,⟨h15,⟨h16,⟨h13,⟨h14,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [s18,s11,s12,s7,s9] ⟨h18,⟨h11,⟨h12,⟨h7,⟨h9,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [s26,s27] ⟨h26,⟨h27,True.intro⟩⟩ (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [s33,s32,s31,s30,s28,s25] ⟨h33,⟨h32,⟨h31,⟨h30,⟨h28,⟨h25,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41,s40,s39,s38,s37,s36] ⟨h41,⟨h40,⟨h39,⟨h38,⟨h37,⟨h36,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44,s43] ⟨h44,⟨h43,True.intro⟩⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s19,s5,s34,s23,s42,s45,s47] ⟨h19,⟨h5,⟨h34,⟨h23,⟨h42,⟨h45,⟨h47,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [s49] ⟨h49,True.intro⟩ (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [s57,s55] ⟨h57,⟨h55,True.intro⟩⟩ (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [s58,s54,s53,s52,s51] ⟨h58,⟨h54,⟨h53,⟨h52,⟨h51,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [s66,s64,s63,s62,s61] ⟨h66,⟨h64,⟨h63,⟨h62,⟨h61,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [s67,s60] ⟨h67,⟨h60,True.intro⟩⟩ (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [s75,s73,s72,s71,s70] ⟨h75,⟨h73,⟨h72,⟨h71,⟨h70,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [s79,s78] ⟨h79,⟨h78,True.intro⟩⟩ (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [s83,s82,s80,s77] ⟨h83,⟨h82,⟨h80,⟨h77,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [s84,s76,s69,s68,s59] ⟨h84,⟨h76,⟨h69,⟨h68,⟨h59,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [s85,s50] ⟨h85,⟨h50,True.intro⟩⟩ (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [s96,s95,s94,s92,s90] ⟨h96,⟨h95,⟨h94,⟨h92,⟨h90,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [s97,s88,s87] ⟨h97,⟨h88,⟨h87,True.intro⟩⟩⟩ (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [s86,s98,s99] ⟨h86,⟨h98,⟨h99,True.intro⟩⟩⟩ (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  exact ⟨h48, h100, h101, h102, h103, h104, h105⟩

private theorem close0 : (State.power 1 1 5 2 4).Closed := allRoots.1
private theorem close1 : (State.power 1 1 5 2 5).Closed := allRoots.2.1
private theorem close2 : (State.power 1 1 5 2 6).Closed := allRoots.2.2.1
private theorem close3 : (State.power 1 1 5 2 7).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 1 1 5 2 8).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 1 1 5 2 9).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 1 1 5 2 10).Closed := allRoots.2.2.2.2.2.2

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
    (five : 2 ≤ n.factorization 5) : n ∈ ({12111226364183591025, 19305268554378327525, 114523442909835964425, 136611674901776972925, 363569410866873723975, 617152959547708905675, 752770699350811879275, 773583772319623994175, 844405584670139343525} : Finset ℕ) := by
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
      · exact close0 (n.factorization 5) ys (by decide) five fits length rep
          (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
      · exact close1 (n.factorization 5) ys (by decide) five fits length rep
          (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
      · exact close2 (n.factorization 5) ys (by decide) five fits length rep
          (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
      · exact close3 (n.factorization 5) ys (by decide) five fits length rep
          (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
      · exact close4 (n.factorization 5) ys (by decide) five fits length rep
          (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
      · exact close5 (n.factorization 5) ys (by decide) five fits length rep
          (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
      · exact close6 (n.factorization 5) ys (by decide) five fits length rep
          (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
    simp only [exceptionCofactors, mem_insert, mem_singleton] at hm
    rcases hm with value | value | value | value | value | value | value | value | value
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
    (many : 5 < (b*q^(j+2)).primeFactors.card) (five : 2 ≤ (b*q^(j+2)).factorization 5) :
    b*q^(j+2) ∈ ({12111226364183591025, 19305268554378327525, 114523442909835964425, 136611674901776972925, 363569410866873723975, 617152959547708905675, 752770699350811879275, 773583772319623994175, 844405584670139343525} : Finset ℕ) := by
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1.H4 := by
  intro b q j h15 hb hq _ _ hmax
  dsimp only
  intro bound odd abundant primitive _ many five
  exact OddValuation15.factorizedClassification b q j h15 hb hq hmax
    bound odd abundant primitive many five
