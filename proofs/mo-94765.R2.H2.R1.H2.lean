import OMAReductions.R_mo_94765_R2_H2_R1
import Mathlib

-- Step mo-94765.R2.H2.R1.H2 of reduction mo-94765.R2.H2.R1.
-- The body below is the ACCEPTED step proof proofs/mo-94765.R2.H2.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_step_mo_94765_R2_H2); all credit for that proof goes to its author(s).
-- The step is proved in the tail from that proof's own lemmas.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Assembled from merged reductions mo-94765.R1, mo-94765.R1.H1.R1 and their accepted proofs.
-- All credit for the mathematics goes to the original authors.

section M94_R1

/-!
# Decimal digit sums of multiples

If a has fewer digits than b, put q = 10^k at the leading digit of b.
Multiplying by q + 1 creates disjoint decimal blocks for a, but a carry
for b when the leading and trailing digits add to at least ten.
The multiplier q − 1 instead detects a borrow when the trailing digit of b
is at most its leading digit. This leaves two cases below.
-/

namespace OMA.R_mo_94765_R1

open OMA.S_mo_94765

/-- Inputs of the same decimal length and equal digit sum. -/
def H1 : Prop :=
  ∀ k a b : ℕ, 10^k ≤ a → a < b → b < 10^k*10 →
    a%10 ≠ 0 → b%10 ≠ 0 → digitSum a = digitSum b →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

/-- Inputs of unequal length whose leading and trailing digits evade both
tests. The inequalities force the leading digit of b to be at most four. -/
def H2 : Prop :=
  ∀ k a b : ℕ, a < 10^k → 10^k ≤ b → b < 10^k*10 → a < b →
    a%10 ≠ 0 → b%10 ≠ 0 → digitSum a = digitSum b →
    b/10^k < b%10 → b%10 + b/10^k < 10 →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

lemma ds_split (m : ℕ) : digitSum m = digitSum (m / 10) + m % 10 := by
  by_cases h : m = 0
  · simp [h, digitSum]
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons, add_comm]

lemma ds_block (k u r : ℕ) (hr : r < 10^k) :
    digitSum (10^k*u+r) = digitSum u + digitSum r := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,digitSum]
  | succ k ih =>
    let p := 10^k*u
    have hd : r/10 < 10^k := by rw [pow_succ] at hr; omega
    have val : 10^(k+1)*u+r = 10*p+r := by dsimp [p]; ring
    rw [val,ds_split (10*p+r), show (10*p+r)/10 = p+r/10 by omega,
      show (10*p+r)%10 = r%10 by omega, ih (r/10) hd, ds_split r]
    omega

lemma ds_complement (k r : ℕ) (hr : r < 10^k) :
    digitSum (10^k-1-r) + digitSum r = 9*k := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    have hd : r/10 < 10^k := by omega
    have ih' := ih (r/10) hd
    have quot : (10^k * 10 - 1 - r)/10 = 10^k - 1 - r/10 := by omega
    have rem' : (10^k * 10 - 1 - r)%10 + r%10 = 9 := by omega
    rw [ds_split (10^k * 10 - 1 - r), quot, ds_split r]
    omega

lemma ds_small (d : ℕ) (hd : d < 10) : digitSum d = d := by
  by_cases h : d = 0
  · simp [h, digitSum]
  · simp [digitSum, Nat.digits_of_lt 10 d h hd]

lemma ds_succ_le (x : ℕ) : digitSum (x + 1) ≤ digitSum x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases zero : x = 0
    · subst x
      decide
    rw [ds_split (x+1), ds_split x]
    by_cases nine : x % 10 = 9
    · have smaller : x / 10 < x := by omega
      have inc := ih (x / 10) smaller
      rw [show (x+1)/10 = x/10 + 1 by omega]
      omega
    · rw [show (x+1)/10 = x/10 by omega]
      omega

lemma ds_carry (x d : ℕ) (hd : d < 10) (hc : 10 ≤ x % 10 + d) :
    digitSum (x+d) < digitSum x + d := by
  rw [ds_split (x+d), ds_split x, show (x+d)/10 = x/10 + 1 by omega]
  have inc := ds_succ_le (x/10)
  omega

lemma ds_plus_sep (k a b d r : ℕ) (ha : a < 10^k) (hb : b = 10^k*d+r)
    (hr : r < 10^k) (hd : d < 10) (hcarry : 10 ≤ b%10+d)
    (heq : digitSum a = digitSum b) :
    digitSum ((10^k+1)*a) ≠ digitSum ((10^k+1)*b) := by
  have leftProduct : (10^k+1)*a = 10^k*a+a := by ring
  have rightProduct : (10^k+1)*b = 10^k*(b+d)+r := by
    calc
      (10^k+1)*b = 10^k*b+b := by ring
      _ = 10^k*b+(10^k*d+r) := congrArg (10^k*b+·) hb
      _ = 10^k*(b+d)+r := by ring
  have base : digitSum b = d + digitSum r := by
    rw [hb, ds_block k d r hr, ds_small d hd]
  have dec := ds_carry b d hd hcarry
  rw [leftProduct, rightProduct, ds_block k a a ha, ds_block k (b+d) r hr]
  omega

lemma ds_minus_sep (k a b d r : ℕ) (ha0 : 0 < a) (ha : a < 10^k)
    (hb : b = 10^k*d+r) (hr0 : 0 < r) (hr : r < 10^k)
    (hd : d < 10) (hlast : 0 < b % 10) (hborrow : b%10 ≤ d) :
    digitSum ((10^k-1)*a) ≠ digitSum ((10^k-1)*b) := by
  let q := 10^k
  change a < q at ha
  change r < q at hr
  change b = q*d+r at hb
  have hq : 1 ≤ q := by omega
  have eqA : (q-1)*a = q*(a-1)+(q-1-(a-1)) := by
    have h₁ : q - 1 + 1 = q := by omega
    have h₂ : a - 1 + 1 = a := by omega
    have h₃ : q-1-(a-1) + a = q := by omega
    nlinarith only [congrArg (fun m : ℕ => m*a) h₁, congrArg (fun m : ℕ => q*m) h₂, h₃]
  have hA : digitSum ((q-1)*a) = 9*k := by
    rw [eqA, ds_block k _ _ (show q-1-(a-1) < q by omega)]
    have hc := ds_complement k (a-1) (by change a-1 < q; omega)
    exact (Nat.add_comm _ _).trans hc
  let j := b-1-d
  have db : d < b := by nlinarith [Nat.mul_le_mul_right d hq]
  have hj : j+d+1=b := by dsimp [j]; omega
  have eqB : (q-1)*b = q*j+(q-1-(r-1)) := by
    have h₁ : q-1+1=q := by omega
    have h₂ : q-1-(r-1)+r=q := by omega
    nlinarith only [congrArg (fun m : ℕ => m*b) h₁, congrArg (fun m : ℕ => q*m) hj, hb, h₂]
  have hT : digitSum (b-1) = d+digitSum (r-1) := by
    have h : b-1 = q*d+(r-1) := by omega
    rw [h, ds_block k d (r-1) (show r-1<q by omega), ds_small _ hd]
  have hjc : 10 ≤ j%10+d := by omega
  have hC := ds_carry j d hd hjc
  rw [show j+d=b-1 by omega, hT] at hC
  have hc := ds_complement k (r-1) (by change r-1<q; omega)
  change digitSum ((q-1)*a) ≠ digitSum ((q-1)*b)
  rw [hA,eqB,ds_block k j _ (show q-1-(r-1)<q by omega)]
  change digitSum (q-1-(r-1)) + digitSum (r-1) = 9*k at hc
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_94765.main := by
  intro sameLength separated a b hab ha10 hb10
  have ha0 : 0 < a := by omega
  by_cases hs : digitSum a = digitSum b
  · let k := Nat.log 10 b
    let q := 10^k
    have hq : q ≤ b := Nat.pow_log_le_self _ (by omega)
    have hbq : b < q*10 := by
      simpa only [q, k, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) b
    by_cases haq : q ≤ a
    · exact sameLength k a b haq hab hbq ha10 hb10 hs
    · have haq' : a < q := by omega
      have hk : 0 < k := by
        by_contra! h
        have hk0 : k=0 := by omega
        have : q = 1 := by simp [q,hk0]
        omega
      have hdiv : 10 ∣ q := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        exact ⟨10^j,by simp only [q,hj,pow_succ,Nat.mul_comm]⟩
      have hq10 : q % 10 = 0 := Nat.mod_eq_zero_of_dvd hdiv
      have hq0 : 0 < q := by omega
      let d := b/q
      let r := b%q
      have hb : b = q*d+r := (Nat.div_add_mod b q).symm
      have hr : r < q := Nat.mod_lt _ hq0
      have hd : d < 10 := (Nat.div_lt_iff_lt_mul hq0).mpr (by simpa [Nat.mul_comm] using hbq)
      have hr0 : 0 < r := by
        by_contra! h
        have hz : r=0 := by omega
        have : 10 ∣ b := by rw [hb,hz,add_zero]; exact dvd_mul_of_dvd_left hdiv d
        exact hb10 (Nat.mod_eq_zero_of_dvd this)
      by_cases borrow : b%10 ≤ d
      · exact ⟨q-1,by omega,by omega,ds_minus_sep k a b d r ha0 haq' hb hr0 hr hd
          (by omega) borrow⟩
      by_cases carry : 10 ≤ b%10+d
      · have hnb : q+1 < b := by
          by_contra! h
          have he : b = q ∨ b = q+1 := by omega
          rcases he with he | he
          · exact hb10 (he ▸ hq10)
          · have hlt : b < q*2 := by omega
            have hdl : d < 2 := (Nat.div_lt_iff_lt_mul hq0).mpr (by simpa [Nat.mul_comm] using hlt)
            omega
        exact ⟨q+1,by omega,hnb,ds_plus_sep k a b d r haq' hb hr hd carry hs⟩
      · exact separated k a b haq' hq hbq hab ha10 hb10 hs
          (Nat.lt_of_not_ge borrow) (Nat.lt_of_not_ge carry)
  · exact ⟨1,by decide,by omega,by simpa only [one_mul] using hs⟩

end OMA.R_mo_94765_R1

end M94_R1

section M94_R1H1R1

/-!
# Equal-length inputs: the doubling test

Target: step `mo-94765.R1.H1` (inputs `a < b` of the same decimal length with equal digit sums).

Doubling a number produces exactly one carry for each decimal digit `≥ 5`, and every carry
lowers the digit sum by `9`: `s(2m) = 2 s(m) - 9 c(m)`, where `c(m)` counts the digits of `m`
that are at least `5`. So when `s(a) = s(b)` but `c(a) ≠ c(b)`, the multiplier `n = 2 < b`
already separates `a` and `b`.

* `H1`: the inputs have different numbers of large digits (separated by `n = 2`);
* `H2`: they have the same number of large digits, so `s(2a) = s(2b)` and a larger multiplier
  is needed.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_94765_R1_H1_R1

open OMA.S_mo_94765

/-- Different numbers of digits `≥ 5`. -/
def H1 : Prop :=
  ∀ k a b : ℕ, 10^k ≤ a → a < b → b < 10^k*10 →
    a%10 ≠ 0 → b%10 ≠ 0 → digitSum a = digitSum b → ((Nat.digits 10 a).filter (fun d => 5 ≤ d)).length ≠ ((Nat.digits 10 b).filter (fun d => 5 ≤ d)).length →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

/-- The same number of digits `≥ 5`. -/
def H2 : Prop :=
  ∀ k a b : ℕ, 10^k ≤ a → a < b → b < 10^k*10 →
    a%10 ≠ 0 → b%10 ≠ 0 → digitSum a = digitSum b → ((Nat.digits 10 a).filter (fun d => 5 ≤ d)).length = ((Nat.digits 10 b).filter (fun d => 5 ≤ d)).length →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

theorem main : H1 → H2 → OMA.R_mo_94765_R1.H1 := by
  intro h1 h2 k a b ha hab hb ha0 hb0 hs
  by_cases h : ((Nat.digits 10 a).filter (fun d => 5 ≤ d)).length = ((Nat.digits 10 b).filter (fun d => 5 ≤ d)).length
  · exact h2 k a b ha hab hb ha0 hb0 hs h
  · exact h1 k a b ha hab hb ha0 hb0 hs h

end OMA.R_mo_94765_R1_H1_R1

end M94_R1H1R1

section M94_H11

/-! Doubling: `s(2m) + 9 c(m) = 2 s(m)`, by induction on the decimal digits (a digit `d ≥ 5`
becomes `2d - 10` with a carry into a digit that is even, hence at most `8`). With equal digit
sums and different counts `c`, the multiplier `2` separates `a` and `b`. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

open OMA.S_mo_94765 OMA.R_mo_94765_R1

lemma OMA.Mo94765.bigDigits_split (m : ℕ) :
    ((Nat.digits 10 m).filter (fun d => 5 ≤ d)).length =
      ((Nat.digits 10 (m / 10)).filter (fun d => 5 ≤ d)).length +
        (if 5 ≤ m % 10 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by norm_num) hm, List.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all

lemma OMA.Mo94765.double (m : ℕ) :
    digitSum (2 * m) + 9 * ((Nat.digits 10 m).filter (fun d => 5 ≤ d)).length = 2 * digitSum m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [digitSum]
    have hq := ih (m / 10) (Nat.div_lt_self hm (by norm_num))
    rw [OMA.Mo94765.bigDigits_split m, ds_split m, ds_split (2 * m)]
    by_cases hd : 5 ≤ m % 10
    · have e1 : 2 * m / 10 = 2 * (m / 10) + 1 := by omega
      have e2 : 2 * m % 10 = 2 * (m % 10) - 10 := by omega
      have e3 : digitSum (2 * (m / 10) + 1) = digitSum (2 * (m / 10)) + 1 := by
        rw [ds_split (2 * (m / 10) + 1), ds_split (2 * (m / 10))]
        have : (2 * (m / 10) + 1) / 10 = 2 * (m / 10) / 10 := by omega
        rw [this]; omega
      rw [e1, e2, e3, if_pos hd]; omega
    · have e1 : 2 * m / 10 = 2 * (m / 10) := by omega
      have e2 : 2 * m % 10 = 2 * (m % 10) := by omega
      rw [e1, e2, if_neg hd]; omega

private theorem m94_h11 : OMA.R_mo_94765_R1_H1_R1.H1 := by
  intro k a b ha hab hb ha0 hb0 hs hc
  have hb2 : 2 < b := by
    by_contra h
    have ha1 : 1 ≤ a := le_trans (Nat.one_le_pow _ _ (by norm_num)) ha
    have : a = 1 ∧ b = 2 := by omega
    obtain ⟨rfl, rfl⟩ := this
    simp [digitSum] at hs
  refine ⟨2, by norm_num, hb2, ?_⟩
  have h1 := OMA.Mo94765.double a
  have h2 := OMA.Mo94765.double b
  omega

end M94_H11

section M94_H12

/-!
A sharp multiplier distinguishing decimal digit sums. For large pairs, use
travel along short intervals of high decimal blocks, or test both endpoints
of the leading block for mixed final digits. Finite certificates record the
small initial range, the exceptional small differences, and the mixed digits.

MathOverflow user6976 posed the original conjecture in 2012.
[Original question](https://mathoverflow.net/questions/94765)
-/

namespace MO94765Work
open OMA.S_mo_94765

/-- A block shorter than its decimal place contributes independently. -/
theorem block (j h r : ℕ) (bound : r < 10^j) :
    digitSum (h*10^j+r) = digitSum h + digitSum r := by
  by_cases hh : h=0
  · simp [hh,digitSum]
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr bound
  have eqn := Nat.digits_append_zeroes_append_digits (b:=10) (n:=r) (m:=h)
    (k:=j-(Nat.digits 10 r).length) (by decide) (Nat.pos_of_ne_zero hh)
  rw [show (Nat.digits 10 r).length+(j-(Nat.digits 10 r).length)=j by omega] at eqn
  unfold digitSum
  rw [show h*10^j+r=r+10^j*h by ring,←eqn]
  simp [Nat.add_comm]

theorem complement (j r : ℕ) (bound : r < 10^j) :
    digitSum (10^j-1-r) + digitSum r = 9*j := by
  induction j generalizing r with
  | zero =>
    have hr : r=0 := by simpa using bound
    simp [hr,digitSum]
  | succ j ih =>
    rw [pow_succ] at bound ⊢
    have small : r/10 < 10^j := by omega
    have low : r%10 < 10 := Nat.mod_lt _ (by decide)
    have hi := ih (r/10) small
    have rep : 10^j*10-1-r = (10^j-1-r/10)*10+(9-r%10) := by omega
    have single (d : ℕ) (hd : d < 10) : digitSum d = d := by
      by_cases hz : d=0
      · simp [hz,digitSum]
      · simp [digitSum,Nat.digits_of_lt 10 d hz hd]
    have digit (h d : ℕ) (hd : d < 10) : digitSum (h*10+d) = digitSum h + d := by
      simpa only [pow_one,single d hd] using block 1 h d (by simpa using hd)
    have add : digitSum r = digitSum (r/10) + r%10 := by
      calc
        _ = digitSum ((r/10)*10+r%10) := congrArg digitSum (by omega)
        _ = _ := digit _ _ low
    rw [rep,digit _ _ (by omega),add]
    omega
end MO94765Work

namespace MO94765Work
open OMA.S_mo_94765

private theorem lone (d : ℕ) (small : d < 10) : digitSum d = d := by
  by_cases hz : d=0
  · simp [hz,digitSum]
  · simp [digitSum,Nat.digits_of_lt 10 d hz small]

private theorem beforeUnit (n : ℕ) (unit : ¬10 ∣ n) : digitSum (n-1)+1 = digitSum n := by
  have hr : n%10 ≠ 0 := fun h => unit (Nat.dvd_iff_mod_eq_zero.mpr h)
  have small := Nat.mod_lt n (by decide : 0 < 10)
  have eqn : digitSum n = digitSum (n/10)+digitSum (n%10) := by
    calc
      _ = digitSum ((n/10)*10^1+n%10) := congrArg digitSum (by simp; omega)
      _ = _ := block 1 _ _ (by simpa using small)
  have prev : n-1=(n/10)*10^1+(n%10-1) := by simp; omega
  rw [eqn,prev,block 1 (n/10) (n%10-1) (by simp; omega),lone (n%10) small,
    lone (n%10-1) (by omega)]
  omega

/-- The discrete derivative of the decimal digit sum, including all
decimal trailing zeros. -/
theorem predecessor (n : ℕ) (hn : 0 < n) :
    digitSum (n-1)+1 = digitSum n + 9*padicValNat 10 n := by
  let z := padicValNat 10 n
  let d := n.divMaxPow 10
  let D := 10^z
  have den : 0 < D := by dsimp [D]; positivity
  have split : d*D=n := Nat.divMaxPow_mul_pow_padicValNat 10 n
  have dp : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    rw [hz,zero_mul] at split
    omega
  have unit : ¬10∣d := Nat.not_dvd_divMaxPow (by decide) hn.ne'
  have rounded := beforeUnit d unit
  have top := complement z 0 den
  have full : digitSum (D-1)=9*z := by simpa [D,digitSum] using top
  have flat : digitSum n=digitSum d := by
    calc
      _ = digitSum (d*10^z+0) := congrArg digitSum (by simpa [D] using split.symm)
      _ = _ := by rw [block z _ 0 den]; simp [digitSum]
  have cut : n-1 = (d-1)*D+(D-1) := by
    rw [←split]
    zify [dp,den,Nat.mul_pos dp den]
    ring
  rw [flat,cut,block z (d-1) _ (by omega),full]
  omega
end MO94765Work

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765

/-- The equal digit-sum observations at x and tD+x determine the digit-sum
increment of adding t times each input to its propagated carry. -/
theorem grid {L : ℕ} (j a b t x : ℕ) (ht : t < L) (hx : x<10^j)
    (same : ∀ n < L*10^j, digitSum (n*a)=digitSum (n*b)) :
    digitSum (t*a+x*a/10^j)+digitSum (x*b/10^j) =
      digitSum (t*b+x*b/10^j)+digitSum (x*a/10^j) := by
  let D := 10^j
  have dp : 0 < D := by dsimp [D]; positivity
  change x < D at hx
  have span := Nat.mul_le_mul_right D (show 1≤L by omega)
  simp only [Nat.one_mul] at span
  have sx := same x (hx.trans_le span)
  have more := Nat.mul_le_mul_right D (show t+1≤L by omega)
  have st := same (t*D+x) (show t*D+x < L*D by nlinarith only [more,hx])
  have breakAt (u : ℕ) :
      digitSum ((t*D+x)*u)+digitSum (x*u/D) = digitSum (t*u+x*u/D)+digitSum (x*u) := by
    let c := x*u/D
    let r := x*u%D
    have split : c*D+r=x*u := by simpa only [Nat.mul_comm D] using Nat.div_add_mod (x*u) D
    have lo : r<10^j := Nat.mod_lt _ dp
    have high : (t*D+x)*u=(t*u+c)*D+r := by
      calc
        _ = t*u*D+(c*D+r) := by rw [split]; ring
        _ = _ := by ring
    rw [high]
    rw [show digitSum (x*u) = digitSum c+digitSum r by rw [←split, block j c r lo]]
    change digitSum ((t*u+c)*10^j+r)+digitSum c = _
    rw [block j _ r lo]
    dsimp only [c]
    omega
  have A := breakAt a
  have B := breakAt b
  change digitSum (t*a+x*a/D)+digitSum (x*b/D) = digitSum (t*b+x*b/D)+digitSum (x*a/D)
  omega
end MO94765Work.Breakpoint

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765 Finset

/-- The total number of trailing zeros in a consecutive interval (u,u+n]. -/
def jumpSum (u n : ℕ) : ℕ := ∑ i ∈ range n, padicValNat 10 (u+i+1)

theorem travel (u n : ℕ) : digitSum u+n = digitSum (u+n)+9*jumpSum u n := by
  induction n with
  | zero => simp [jumpSum]
  | succ n ih =>
    have diff := predecessor (u+n+1) (by omega)
    rw [Nat.add_sub_cancel] at diff
    simp only [jumpSum,sum_range_succ] at ih ⊢
    simp only [Nat.add_assoc] at *
    omega

theorem intervalUpper (u n M : ℕ) (small : n≤10)
    (bounded : ∀ i<n, padicValNat 10 (u+i+1)≤M) : jumpSum u n≤M := by
  by_cases hit : ∃ i<n, 10∣u+i+1
  · obtain ⟨i,ni,mul⟩ := hit
    unfold jumpSum
    rw [sum_eq_single i]
    · exact bounded _ ni
    · intro j hj ne
      have js := mem_range.mp hj
      exact padicValNat.eq_zero_of_not_dvd (by omega)
    · intro absent
      exact (absent (mem_range.mpr ni)).elim
  · have z : jumpSum u n=0 := by
      apply sum_eq_zero
      intro i mem
      exact padicValNat.eq_zero_of_not_dvd (fun yes => hit ⟨i,mem_range.mp mem,yes⟩)
    omega

theorem intervalLower {u n z : ℕ} (lo : u < z) (hi : z≤u+n) :
    padicValNat 10 z≤jumpSum u n := by
  have i : z-u-1<n := by omega
  simpa only [jumpSum,show u+(z-u-1)+1=z by omega] using
    (single_le_sum (f:=fun i => padicValNat 10 (u+i+1)) (fun i _ => Nat.zero_le _)
      (mem_range.mpr i))

end MO94765Work.Breakpoint

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765

/-- The negative cut works for every remainder, including zero. Using the
predecessor of the reflected product makes its low block a nines complement. -/
theorem reflectedAny {k t u y : ℕ} (up : 0<u) (small : y<t*10^k) :
    digitSum (y*u)+digitSum ((t*10^k-y)*u)+9*padicValNat 10 ((t*10^k-y)*u) =
      9*k+1+digitSum (y*u/10^k)+digitSum (t*u-y*u/10^k-1) := by
  let D := 10^k
  let c := y*u/D
  let r := y*u%D
  have dp : 0<D := by dsimp [D]; positivity
  have rs : r<D := Nat.mod_lt _ dp
  change y<t*D at small
  have cap : c<t*u := (Nat.div_lt_iff_lt_mul dp).mpr (by simpa only [Nat.mul_right_comm t D u] using (Nat.mul_lt_mul_of_pos_right small up))
  have repr : y*u=c*D+r := by simpa only [Nat.mul_comm D] using (Nat.div_add_mod (y*u) D).symm
  have rsub := congrArg (fun v : ℕ => v*D) (show t*u-c-1+1+c=t*u by omega)
  simp only [Nat.add_mul,one_mul] at rsub
  have mul : (t*D-y)*u+y*u=t*u*D := by
    have h := congrArg (fun v : ℕ => v*u) (show t*D-y+y=t*D by omega)
    simpa only [Nat.add_mul,Nat.mul_right_comm t D u] using h
  have low : (t*D-y)*u-1=(t*u-c-1)*D+(D-1-r) := by omega
  have short : D-1-r<D := by omega
  have pp : 0<(t*D-y)*u := Nat.mul_pos (by omega) up
  have pre := predecessor ((t*D-y)*u) pp
  have first : digitSum (y*u)=digitSum c+digitSum r := by
    conv_lhs => rw [repr]
    exact block k _ _ rs
  rw [low,block k _ _ short] at pre
  have compl := complement k r rs
  change digitSum (D-1-r)+digitSum r=9*k at compl
  change digitSum (y*u)+digitSum ((t*D-y)*u)+9*padicValNat 10 ((t*D-y)*u)=_
  change _=9*k+1+digitSum c+digitSum (t*u-c-1)
  omega

/-- Summing the predecessor formula over the reflected and untranslated
interval gives the four-observation valuation identity without unit hypotheses. -/
theorem reflectedTotalsAny {k t a b x A B p q : ℕ} (ap : 0<a) (bp : 0<b)
    (xs : x+1<t*10^k) (a0 : x*a/10^k=A) (a1 : (x+1)*a/10^k=A+p)
    (b0 : x*b/10^k=B) (b1 : (x+1)*b/10^k=B+q)
    (s1 : digitSum (x*a)=digitSum (x*b)) (s2 : digitSum ((x+1)*a)=digitSum ((x+1)*b))
    (s3 : digitSum ((t*10^k-x)*a)=digitSum ((t*10^k-x)*b))
    (s4 : digitSum ((t*10^k-(x+1))*a)=digitSum ((t*10^k-(x+1))*b)) :
    jumpSum B q + jumpSum (t*a-(A+p)-1) p +
      padicValNat 10 ((t*10^k-(x+1))*b) + padicValNat 10 ((t*10^k-x)*a) =
    jumpSum A p + jumpSum (t*b-(B+q)-1) q +
      padicValNat 10 ((t*10^k-(x+1))*a) + padicValNat 10 ((t*10^k-x)*b) := by
  let D := 10^k
  have dp : 0<D := by dsimp [D]; positivity
  have span (u : ℕ) (up : 0<u) : (x+1)*u/D<t*u := by
    change x+1<t*D at xs
    exact (Nat.div_lt_iff_lt_mul dp).mpr (by simpa only [Nat.mul_right_comm t D u] using (Nat.mul_lt_mul_of_pos_right xs up))
  have capA := span a ap
  have capB := span b bp
  change (x+1)*a/10^k<t*a at capA
  change (x+1)*b/10^k<t*b at capB
  rw [a1] at capA
  rw [b1] at capB
  have l1 := reflectedAny (k:=k) (t:=t) (y:=x) ap (show x<t*10^k by omega)
  have l2 := reflectedAny (k:=k) (t:=t) (y:=x+1) ap xs
  have r1 := reflectedAny (k:=k) (t:=t) (y:=x) bp (show x<t*10^k by omega)
  have r2 := reflectedAny (k:=k) (t:=t) (y:=x+1) bp xs
  rw [a0] at l1
  rw [a1] at l2
  rw [b0] at r1
  rw [b1] at r2
  have v1 := travel A p
  have v2 := travel B q
  have w1 := travel (t*a-(A+p)-1) p
  have w2 := travel (t*b-(B+q)-1) q
  rw [show t*a-(A+p)-1+p=t*a-A-1 by omega] at w1
  rw [show t*b-(B+q)-1+q=t*b-B-1 by omega] at w2
  rw [s1,s3] at l1
  rw [s2,s4] at l2
  omega

theorem unitProductVal {n u : ℕ} (np : 0<n) (unit : Nat.Coprime 10 u) :
    padicValNat 10 (n*u)=padicValNat 10 n := by
  have up : u≠0 := by intro z; simp [z] at unit
  have eqv (k : ℕ) : k≤padicValNat 10 (n*u) ↔ k≤padicValNat 10 n := by
    rw [←Nat.pow_dvd_iff_le_padicValNat (by decide : 10≠1) (Nat.mul_ne_zero np.ne' up),
      ←Nat.pow_dvd_iff_le_padicValNat (by decide : 10≠1) np.ne']
    exact (unit.pow_left k).dvd_mul_right
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)

end MO94765Work.Breakpoint

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765 Finset

def cellStart (D x u : ℕ) := x*u/D
def cellSize (D x u : ℕ) := (x+1)*u/D-cellStart D x u

theorem cellEnd {D x u : ℕ} : (x+1)*u/D=cellStart D x u+cellSize D x u := by
  have mono : x*u/D≤(x+1)*u/D := Nat.div_le_div_right (Nat.mul_le_mul_right u (Nat.le_succ x))
  simp only [cellSize,cellStart]
  omega

theorem cellSpan {D x u W : ℕ} (dp : 0<D) (bound : u≤W*D) : cellSize D x u≤W := by
  have edge := Nat.lt_mul_div_succ (x*u) dp
  have hi : (x+1)*u<(x*u/D+W+1)*D := by nlinarith only [edge,bound]
  have q := (Nat.div_lt_iff_lt_mul dp).mpr hi
  unfold cellSize cellStart
  omega

/-- Four positive observations of arbitrary two cells give the ten-adic
mass difference at their translated intervals. -/
theorem positiveTotals {k t a b x A B p q : ℕ} (xs : x+1<10^k)
    (a0 : x*a/10^k=A) (a1 : (x+1)*a/10^k=A+p)
    (b0 : x*b/10^k=B) (b1 : (x+1)*b/10^k=B+q)
    (same : ∀ n<(t+1)*10^k, digitSum (n*a)=digitSum (n*b)) :
    jumpSum B q+jumpSum (t*a+A) p=jumpSum A p+jumpSum (t*b+B) q := by
  have pre := grid (L:=t+1) k a b t x (by omega) (by omega) same
  have post := grid (L:=t+1) k a b t (x+1) (by omega) xs same
  rw [a0,b0] at pre
  rw [a1,b1] at post
  simp only [←Nat.add_assoc] at post
  have ma := travel A p
  have mb := travel B q
  have ta := travel (t*a+A) p
  have tb := travel (t*b+B) q
  omega

/-- A safe translation is specified solely by its timing and avoidance of
multiples of ten in the shifted anchor cell. -/
inductive SafeShift (k x u bound : ℕ) : Prop
  | pos (t : ℕ) (within : (t+1)*10^k≤bound)
      (quiet : ∀ i<cellSize (10^k) x u, ¬10∣t*u+cellStart (10^k) x u+i+1) :
      SafeShift k x u bound
  | neg (t : ℕ) (room : x+1<t*10^k) (within : t*10^k-x<bound)
      (quiet : ∀ i<cellSize (10^k) x u, ¬10∣t*u-(cellStart (10^k) x u+i+1)) :
      SafeShift k x u bound

/-- An isolated anchor jump has to occur in the partner cell too. -/
theorem matchedCell {k x u v budget : ℕ} (up : 0<u) (vp : 0<v)
    (uu : Nat.Coprime 10 u) (vu : Nat.Coprime 10 v)
    (xs : x+1<10^k) (xb : x+1<budget)
    (a0 : x*u<10^k*10^k) (a1 : 10^k*10^k≤(x+1)*u)
    (short : cellSize (10^k) x v≤10) (shift : SafeShift k x u budget)
    (same : ∀ n<budget, digitSum (n*v)=digitSum (n*u)) :
    ∃ z : ℕ, cellStart (10^k) x v <z ∧ z≤(x+1)*v/10^k ∧ 10^k∣z := by
  let D := 10^k
  let A := cellStart D x v
  let B := cellStart D x u
  let p := cellSize D x v
  let q := cellSize D x u
  have dp : 0<D := by dsimp [D]; positivity
  have ee : (x+1)*v/D=A+p := cellEnd
  have ff : (x+1)*u/D=B+q := cellEnd
  have bl : B<D := (Nat.div_lt_iff_lt_mul dp).mpr a0
  have bu : D≤B+q := by rw [←ff]; exact (Nat.le_div_iff_mul_le dp).mpr a1
  have mass := intervalLower bl bu
  have dv : k≤padicValNat 10 D := (Nat.pow_dvd_iff_le_padicValNat (by decide : 10≠1) dp.ne').mp dvd_rfl
  have full : k≤jumpSum A p := by
    cases shift with
    | pos t within quiet =>
      have V := positiveTotals (a:=v) (b:=u) (t:=t) xs (A:=A) (B:=B) rfl ee rfl ff
        (fun n hn => same n (hn.trans_le within))
      have zero : jumpSum (t*u+B) q=0 := by
        apply sum_eq_zero
        intro i hi
        exact padicValNat.eq_zero_of_not_dvd (quiet i (mem_range.mp hi))
      omega
    | neg t room within quiet =>
      have U := reflectedTotalsAny (k:=k) (t:=t) (x:=x) (A:=A) (B:=B) (p:=p) (q:=q)
        vp up room rfl ee rfl ff (same x (by omega)) (same (x+1) xb)
        (same (t*10^k-x) within) (same (t*10^k-(x+1)) (by omega))
      have w1 : 0<t*10^k-(x+1) := by omega
      have w0 : 0<t*10^k-x := by omega
      rw [unitProductVal w1 uu,unitProductVal w0 vu,unitProductVal w1 vu,unitProductVal w0 uu] at U
      have bs : B+q<t*u := by
        rw [←ff]
        apply (Nat.div_lt_iff_lt_mul dp).mpr
        change x+1<t*D at room
        simpa only [Nat.mul_right_comm t D u] using Nat.mul_lt_mul_of_pos_right room up
      have zero : jumpSum (t*u-(B+q)-1) q=0 := by
        apply sum_eq_zero
        intro j hj
        have js : j<q := mem_range.mp hj
        have i : q-1-j<q := by omega
        have spec := quiet (q-1-j) i
        change ¬10∣t*u-(B+(q-1-j)+1) at spec
        exact padicValNat.eq_zero_of_not_dvd (by
          rw [show t*u-(B+q)-1+j+1=t*u-(B+(q-1-j)+1) by omega]
          exact spec)
      omega
  have kp : 0<k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at xs
    omega
  by_contra! no
  have weak := intervalUpper A p (k-1) short (fun i si => by
    have nd := no (A+i+1) (show A<A+i+1 by omega) (show A+i+1≤(x+1)*v/D by omega)
    have neg := mt (Nat.pow_dvd_iff_le_padicValNat (p:=10) (k:=k)
        (by decide) (show A+i+1≠0 from Nat.succ_ne_zero _)).mpr nd
    omega)
  omega

end MO94765Work.Breakpoint

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765 Finset

private def allowed (L u B c : ℕ) : Prop :=
  if c<9 then c<L ∧ ∀ i : Fin 10, (i:ℕ)<L+1 → (c*u+B+i+1)%10≠0
  else (0<c-8 ∧ (c-8≤L ∨ (L=1 ∧ c-8=2))) ∧
    ∀ i : Fin 10, (i:ℕ)<L+1 → ((c-8)*u)%10≠(B+i+1)%10
private instance (L u B c : ℕ) : Decidable (allowed L u B c) := by unfold allowed; infer_instance

private def choices1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,9]
private theorem menu1 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 1 u B (choices1[(u:ℕ)*10+B]?.getD 0) := by decide +kernel
private def choices2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,10,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,10,9]
private theorem menu2 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 2 u B (choices2[(u:ℕ)*10+B]?.getD 0) := by decide +kernel
private def choices3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,10,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,10,9]
private theorem menu3 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 3 u B (choices3[(u:ℕ)*10+B]?.getD 0) := by decide +kernel
private def choices4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,10,3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,10,9]
private theorem menu4 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 4 u B (choices4[(u:ℕ)*10+B]?.getD 0) := by decide +kernel
private def choices5 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,10,4,3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,10,9]
private theorem menu5 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 5 u B (choices5[(u:ℕ)*10+B]?.getD 0) := by decide +kernel
private def choices6 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,9,10,5,4,3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,2,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,10,9]
private theorem menu6 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 6 u B (choices6[(u:ℕ)*10+B]?.getD 0) := by decide +kernel
private def choices7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,9,10,6,5,4,3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,3,6,2,2,5,1,1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,1,5,2,2,6,3,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,10,9]
private theorem menu7 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 7 u B (choices7[(u:ℕ)*10+B]?.getD 0) := by decide +kernel
private def choices8 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,9,10,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,0,0,0,3,6,9,2,5,10,1,4,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,4,1,10,5,2,9,6,3,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,10,9]
private theorem menu8 : ∀ u B : Fin 10, Nat.Coprime 10 (u:ℕ) →
    allowed 8 u B (choices8[(u:ℕ)*10+B]?.getD 0) := by decide +kernel

private theorem menu {L : ℕ} (lo : 1≤L) (hi : L≤8) (u B : Fin 10) (unit : Nat.Coprime 10 (u:ℕ)) :
    ∃ c : ℕ, allowed L u B c := by
  interval_cases L <;> first
    | exact ⟨_,menu1 u B unit⟩
    | exact ⟨_,menu2 u B unit⟩
    | exact ⟨_,menu3 u B unit⟩
    | exact ⟨_,menu4 u B unit⟩
    | exact ⟨_,menu5 u B unit⟩
    | exact ⟨_,menu6 u B unit⟩
    | exact ⟨_,menu7 u B unit⟩
    | exact ⟨_,menu8 u B unit⟩

/-- The integer shifts at the leading decimal place can miss every
multiple of ten in an anchor interval when the larger leading digit is ≤8. -/
theorem leadingShift {k x u budget L : ℕ} (unit : Nat.Coprime 10 u) (up : 0<u)
    (lo : 1≤L) (hi : L≤8) (xs : x+1<10^k)
    (width : cellSize (10^k) x u≤L+1) (avail : L*10^k<budget)
    (special : L=1 → 2*10^k-x<budget) : SafeShift k x u budget := by
  let D := 10^k
  let B := cellStart D x u
  let q := cellSize D x u
  let U : Fin 10 := ⟨u%10,Nat.mod_lt _ (by decide)⟩
  let J : Fin 10 := ⟨B%10,Nat.mod_lt _ (by decide)⟩
  have modUnit : Nat.Coprime 10 (u%10) := by
    change Nat.gcd 10 (u%10)=1
    rwa [Nat.gcd_comm 10 (u%10),←Nat.gcd_rec]
  obtain ⟨c,cc⟩ := menu lo hi U J modUnit
  unfold allowed at cc
  change q≤L+1 at width
  change x+1<D at xs
  change L*D<budget at avail
  have lift (t i : ℕ) : (t*(u%10)+B%10+i+1)%10=(t*u+B+i+1)%10 := by
    simp [Nat.add_mod,Nat.mul_mod]
  split at cc
  · obtain ⟨cs,quiet⟩ := cc
    have within := (Nat.mul_le_mul_right D (show c+1≤L by omega)).trans avail.le
    refine .pos c within ?_
    intro i si
    change i<q at si
    have val := quiet ⟨i,by omega⟩ (by dsimp; omega)
    change (c*(u%10)+B%10+i+1)%10≠0 at val
    rw [lift] at val
    exact mt Nat.mod_eq_zero_of_dvd val
  · obtain ⟨⟨tp,range⟩,quiet⟩ := cc
    let t := c-8
    change 0<t at tp
    change t≤L ∨ (L=1 ∧ t=2) at range
    have cap : t*D-x<budget := by
      rcases range with hl|⟨one,eqn⟩
      · have le := Nat.mul_le_mul_right D hl
        omega
      · rw [eqn]; exact special one
    have room : x+1<t*D := xs.trans_le (by simpa using Nat.mul_le_mul_right D tp)
    refine .neg t room cap ?_
    intro i si
    change i<q at si
    have val := quiet ⟨i,by omega⟩ (by dsimp; omega)
    change (t*(u%10))%10≠(B%10+i+1)%10 at val
    have mod : (t*(u%10))%10=(t*u)%10 := by simp [Nat.mul_mod]
    have plus : (B%10+i+1)%10=(B+i+1)%10 := by simp [Nat.add_mod]
    rw [mod,plus] at val
    have e := cellEnd (D:=D) (x:=x) (u:=u)
    change (x+1)*u/D=B+q at e
    have bound : B+q<t*u := by
      rw [←e]
      apply (Nat.div_lt_iff_lt_mul (show 0<D by dsimp [D]; positivity)).mpr
      simpa only [Nat.mul_right_comm t D u] using (Nat.mul_lt_mul_of_pos_right room up)
    change ¬10∣t*u-(B+i+1)
    omega

end MO94765Work.Breakpoint

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765 Finset

private theorem spansTen (D u x : ℕ) (dp : 0<D) (bound : u≤10*D) :
    x*u/D≤(x+1)*u/D ∧ (x+1)*u/D≤x*u/D+10 := by
  have upper := Nat.lt_mul_div_succ (x*u) dp
  have prod : (x+1)*u < (x*u/D+11)*D := by nlinarith only [upper,bound]
  have div := (Nat.div_lt_iff_lt_mul dp).mpr prod
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right u (by omega)),by omega⟩

/-- One high-digit spike reflected at multiplier 10D. The ten-shift
preserves all multiples of ten and the reflected b spike has valuation one. -/
theorem leadNineSpike {a b k m : ℕ} (ab : a<b) (ap : 0<a) (big : 2≤k)
    (low : 9*10^k<b) (up : b<10*10^k) (mu : 10 ≤ m) (mv : m ≤ 11)
    (au : Nat.Coprime 10 a) (bu : Nat.Coprime 10 b)
    (same : ∀ n<b, digitSum (n*a)=digitSum (n*b)) :
    ∃ h : ℕ, 0<h ∧ h*b < m*a+100 ∧ m*a<h*b+100 := by
  let D := 10^k
  let x := (m*D*D-1)/b
  have dp : 0<D := by dsimp [D]; positivity
  have hundred : 100≤D := Nat.pow_le_pow_right (by decide : 0<10) big
  change 9*D<b at low
  change b<10*D at up
  have bp : 0<b := by omega
  have rem := Nat.div_add_mod (m*D*D-1) b
  have bd := Nat.mod_lt (m*D*D-1) bp
  change b*x+_= _ at rem
  have pos : 0 < m*D*D := by positivity
  have left : b*x < m*D*D := by omega
  have right : m*D*D≤b*(x+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have xlo : D≤x := by
    apply (Nat.le_div_iff_mul_le bp).mpr
    have c := Nat.mul_lt_mul_of_pos_right up dp
    have d := Nat.mul_le_mul_right (D*D) mu
    have prod : D*b < m*D*D := by nlinarith only [c,d]
    omega
  have xhi : x<2*D := by
    by_contra! h
    have c := Nat.mul_le_mul low.le h
    have d := Nat.mul_le_mul_right (D*D) mv
    nlinarith only [c,d,left,dp]
  let A := x*a/D
  let B := x*b/D
  let p := (x+1)*a/D-A
  let q := (x+1)*b/D-B
  obtain ⟨a0,a1⟩ := spansTen D a x dp (ab.le.trans up.le)
  obtain ⟨b0,b1⟩ := spansTen D b x dp up.le
  have aEnd : (x+1)*a/D=A+p := by dsimp [A,p]; omega
  have bEnd : (x+1)*b/D=B+q := by dsimp [B,q]; omega
  have plen : p≤10 := by dsimp [A,p]; omega
  have qlen : q≤10 := by dsimp [B,q]; omega
  have asp : A+p<10*a := by
    rw [←aEnd]
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    have z := Nat.mul_lt_mul_of_pos_right (show x+1<10*D by omega) ap
    nlinarith only [z]
  have bsp : B+q<10*b := by
    rw [←bEnd]
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    have z := Nat.mul_lt_mul_of_pos_right (show x+1<10*D by omega) bp
    nlinarith only [z]
  have spL : B < m*D := (Nat.div_lt_iff_lt_mul dp).mpr (by simpa only [Nat.mul_comm x b] using left)
  have spR : m*D≤B+q := by
    rw [←bEnd]
    exact (Nat.le_div_iff_mul_le dp).mpr (by simpa only [Nat.mul_comm b (x+1)] using right)
  let aR := 10*a-(A+p)-1
  let bR := 10*b-(B+q)-1
  have rA : aR+A+p+1=10*a := by dsimp [aR]; omega
  have rB : bR+B+q+1=10*b := by dsimp [bR]; omega
  have V := reflectedTotalsAny (k:=k) (t:=10) (x:=x) (A:=A) (B:=B) (p:=p) (q:=q)
    ap bp (show x+1<10*D by omega) rfl aEnd rfl bEnd (same x (by omega)) (same (x+1) (by omega))
    (same (10*D-x) (by omega)) (same (10*D-(x+1)) (by omega))
  change jumpSum B q+jumpSum aR p+_+_ = jumpSum A p+jumpSum bR q+_+_ at V
  have c1 : 0<10*D-(x+1) := by omega
  have c0 : 0<10*D-x := by omega
  change 0<10*10^k-(x+1) at c1
  change 0<10*10^k-x at c0
  rw [unitProductVal c1 bu,unitProductVal c0 au,unitProductVal c1 au,unitProductVal c0 bu] at V
  have hD : 100∣D := pow_dvd_pow 10 big
  have mh : 100∣m*D := dvd_mul_of_dvd_right hD _
  have nth : ¬10∣b := fun d => by
    have h : 10∣Nat.gcd 10 b := Nat.dvd_gcd (dvd_refl 10) d
    rw [show Nat.gcd 10 b=1 from bu] at h
    omega
  have quiet : jumpSum bR q≤1 := by
    apply intervalUpper _ _ _ qlen
    intro i si
    have no : ¬100∣bR+i+1 := by
      intro bad
      have oh : 100 ∣ 10*b-(bR+i+1) + (bR+i+1) - m*D := by
        have sameAt : 10*b-(bR+i+1)=m*D := by omega
        rw [sameAt]
        simpa using bad
      omega
    have h := mt (Nat.pow_dvd_iff_le_padicValNat (k:=2) (by decide : 10≠1)
      (show bR+i+1≠0 from Nat.succ_ne_zero _)).mpr no
    omega
  have dval : k≤padicValNat 10 (m*D) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 10≠1) (Nat.mul_pos (by omega) dp).ne').mp
      (dvd_mul_left D m)
  have mass := intervalLower spL spR
  have tenHit : ∃ i<p, 10∣A+i+1 := by
    by_contra! missing
    have weak : jumpSum A p≤0 := intervalUpper _ _ _ plen
      (fun i si => by rw [padicValNat.eq_zero_of_not_dvd (missing i si)])
    omega
  obtain ⟨i,si,ten⟩ := tenHit
  have hitR : 10∣10*a-(A+i+1) := by omega
  have posR : 0<10*a-(A+i+1) := by omega
  have va : 1≤padicValNat 10 (10*a-(A+i+1)) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 10≠1) posR.ne').mp (by simpa using hitR)
  have ma := intervalLower (u:=aR) (n:=p) (z:=10*a-(A+i+1)) (by omega) (by omega)
  have full : ∃ i<p, D∣A+i+1 := by
    by_contra! miss
    have weak := intervalUpper A p (k-1) plen (fun j sj => by
      have neg := mt (Nat.pow_dvd_iff_le_padicValNat (p:=10) (k:=k)
        (by decide) (show A+j+1≠0 from Nat.succ_ne_zero _)).mpr (miss j sj)
      omega)
    omega
  obtain ⟨j,sj,h,defn⟩ := full
  have hpos : 0<h := by
    cases h with
    | zero => simp at defn
    | succ h => exact Nat.zero_lt_succ _
  have lowA : x*a < (A+j+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (by change A<A+j+1; omega)
  have upA : (A+j+1)*D ≤ (x+1)*a := (Nat.le_div_iff_mul_le dp).mp (by rw [aEnd]; omega)
  have product := Nat.mul_lt_mul_of_pos_right (ab.trans up) bp
  have p2 := Nat.mul_lt_mul_of_pos_left up (show 0<10*D by omega)
  have two : a*b < 100*(D*D) := by nlinarith only [product,p2]
  have l := Nat.mul_lt_mul_of_pos_right left ap
  have r := Nat.mul_le_mul_right a right
  have l' := Nat.mul_lt_mul_of_pos_right lowA bp
  have r' := Nat.mul_le_mul_right b upA
  have eqn := congrArg (fun v : ℕ => v*D*b) defn
  refine ⟨h,hpos,?_,?_⟩ <;> apply Nat.lt_of_mul_lt_mul_left (a:=D*D) <;>
    nlinarith only [eqn,l,r,l',r',two]

end MO94765Work.Breakpoint

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765

/-- The full sharp range for two decimal units with larger leading digit nine,
above the explicitly stated finite threshold. -/
theorem leadingNineUnits {a b k : ℕ} (ab : a<b) (ap : 0<a) (big : 2≤k)
    (low : 9*10^k<b) (up : b<10*10^k) (large : 2100≤b)
    (au : Nat.Coprime 10 a) (bu : Nat.Coprime 10 b) (mass : digitSum a=digitSum b) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_contra! none
  have same (n : ℕ) (nb : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact none n (Nat.pos_of_ne_zero z) nb
  obtain ⟨h,hp,h1,h2⟩ := leadNineSpike (m:=10) ab ap big low up (by decide) (by decide) au bu same
  obtain ⟨l,lp,l1,l2⟩ := leadNineSpike (m:=11) ab ap big low up (by decide) (by decide) au bu same
  have exactSlope : 11*h=10*l := by
    by_contra! ne
    rcases lt_or_gt_of_ne ne with early|late
    · have bound := Nat.mul_le_mul_right b (show 11*h+1≤10*l by omega)
      nlinarith only [h2,l1,bound,large]
    · have bound := Nat.mul_le_mul_right b (show 10*l+1≤11*h by omega)
      nlinarith only [h1,l2,bound,large]
  have hl : 10≤h := by omega
  have close := Nat.mul_le_mul_right b hl
  have m1 := Nat.modEq_digits_sum 9 10 (by decide) a
  have m2 := Nat.modEq_digits_sum 9 10 (by decide) b
  change a%9=digitSum a%9 at m1
  change b%9=digitSum b%9 at m2
  have odd (z : ℕ) (unit : Nat.Coprime 10 z) : ¬2∣z := by
    intro yes
    have two := Nat.dvd_gcd (by decide : 2∣10) yes
    rw [show Nat.gcd 10 z=1 from unit] at two
    omega
  have oa := odd a au
  have ob := odd b bu
  omega

end MO94765Work.Breakpoint

namespace MO94765Work.GapMenu
open OMA.S_mo_94765

private def fast (r : ℕ) := r%10+r/10%10+r/100%10+r/1000

private theorem fast_eq (r : ℕ) (small : r<10000) : digitSum r=fast r := by
  have single (x : ℕ) (s : x<10) : digitSum x=x := by
    by_cases z : x=0
    · simp [z,digitSum]
    · simp [digitSum,Nat.digits_of_lt 10 x z s]
  have step (x : ℕ) : digitSum x=digitSum (x/10)+x%10 := by
    have h : x%10<10 := Nat.mod_lt _ (by decide)
    calc
      _ = digitSum ((x/10)*10^1+x%10) := congrArg digitSum (by simp only [pow_one]; omega)
      _ = _ := by rw [block 1 _ _ (by simpa using h),single _ h]
  rw [step r,step (r/10),step (r/10/10),single (r/10/10/10) (by omega)]
  unfold fast
  omega

def check (P d r n : ℕ) : Prop :=
  let x := n*r%P
  let y := (x+n*d)%P
  let c := (x+n*d)/P
  r%10≠0 → (r+d)%10≠0 →
  0<n ∧ n<r+d ∧ n≤99 ∧ ((c=0 ∧ fast x≠fast y) ∨ fast y+c<fast x)

instance (P d r n : ℕ) : Decidable (check P d r n) := by unfold check; infer_instance

theorem lift {j d a n : ℕ} (cap : 10^j≤10000) (da : a%10≠0) (db : (a+d)%10≠0)
    (ten : 10∣10^j) (test : check (10^j) d (a%10^j) n) :
    0<n ∧ n<a+d ∧ n≤99 ∧ digitSum (n*a)≠digitSum (n*(a+d)) := by
  let P := 10^j
  let r := a%P
  let x := n*r%P
  let y := (x+n*d)%P
  let c := (x+n*d)/P
  let H := n*(a/P)+n*r/P
  have pp : 0<P := by dsimp [P]; positivity
  have lo : x<P := Nat.mod_lt _ pp
  have ls : y<P := Nat.mod_lt _ pp
  have rmod : r%10=a%10 := Nat.mod_mod_of_dvd _ ten
  have lmod : (r+d)%10=(a+d)%10 := by
    rw [Nat.add_mod r d, rmod,←Nat.add_mod]
  obtain ⟨np,below,ns,sep⟩ := test (rmod ▸ da) (lmod ▸ db)
  change (c=0 ∧ fast x≠fast y) ∨ fast y+c<fast x at sep
  have repr : a=a/P*P+r := by simpa only [Nat.mul_comm P] using (Nat.div_add_mod a P).symm
  have nx : n*r=n*r/P*P+x := by simpa only [Nat.mul_comm P] using (Nat.div_add_mod (n*r) P).symm
  have ny : x+n*d=c*P+y := by simpa only [Nat.mul_comm P] using (Nat.div_add_mod (x+n*d) P).symm
  have first : n*a=H*P+x := by
    conv_lhs => rw [repr,Nat.mul_add,nx]
    dsimp [H]
    ring
  have next : n*(a+d)=(H+c)*P+y := by
    rw [Nat.mul_add,first,Nat.add_assoc,ny]
    ring
  have ra : r≤a := Nat.mod_le _ _
  refine ⟨np,below.trans_le (Nat.add_le_add_right ra d),ns,?_⟩
  rw [first,next,block j _ _ lo,block j _ _ ls,fast_eq x (lo.trans_le cap),fast_eq y (ls.trans_le cap)]
  rcases sep with ⟨cz,ne⟩|lt
  · rw [cz,Nat.add_zero]; omega
  · have inc := MO94765Work.Breakpoint.travel H c
    omega


end MO94765Work.GapMenu

namespace MO94765Work.GapMenu.G18
open OMA.S_mo_94765
private def tab0 : Array ℕ := #[1,1,1,4,3,2,2,3,3,7,1,1,1,8,3,2,2,4,8,3,1,1,1,3,9,2,2,7,4,3,1,1]
private def tab1 : Array ℕ := #[1,2,2,3,7,2,2,2,1,1,1,2,2,3,7,2,2,2,1,1,1,3,4,2,2,4,9,3,1,1,1,3]
private def tab2 : Array ℕ := #[8,2,2,3,3,8,1,1,1,7,3,2,2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,11,1,1,1,1]
private def tab3 : Array ℕ := #[1,1,1,1,1,1,1,4,3,2,2,3,3,7,1,1,1,9,3,2,2,4,13,3,1,1,1,3,8,2,2,7]
private def tab4 : Array ℕ := #[4,3,1,1,1,2,2,3,8,2,2,2,1,1,1,2,2,3,7,2,2,2,1,1,1,3,4,2,2,4,6,3]
private def tab5 : Array ℕ := #[1,1,1,3,6,2,2,3,3,8,1,1,1,7,3,2,2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,5]
private def tab6 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,4,3,2,2,3,3,7,1,1,1,8,3,2,2,4,8,3,1,1,1,3]
private def tab7 : Array ℕ := #[9,2,2,7,4,3,1,1,1,2,2,3,4,2,2,2,1,1,1,2,2,3,4,2,2,2,1,1,1,3,4,2]
private def tab8 : Array ℕ := #[2,4,9,3,1,1,1,3,8,2,2,3,3,7,1,1,1,17,3,2,2,3,3,4,1,1,1,1,1,1,1,1]
private def tab9 : Array ℕ := #[1,1,1,11,1,1,1,1,1,1,1,1,1,1,1,4,3,2,2,3,3,7,1,1,1,8,3,2,2,3,3,3]
private def tab10 : Array ℕ := #[1,1,1,3,3,2,2,3,3,3,1,1,1,2,2,3,7,2,2,2,1,1,1,2,2,3,7,2,2,2,1,1]
private def tab11 : Array ℕ := #[1,3,4,2,2,4,8,3,1,1,1,3,13,2,2,3,3,9,1,1,1,7,3,2,2,3,3,4,1,1,1,1]
private def tab12 : Array ℕ := #[1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,4,3,2,2,3,3,7,1,1,1,7,3,2]
private def tab13 : Array ℕ := #[2,4,7,3,1,1,1,3,7,2,2,7,4,3,1,1,1,2,2,3,7,2,2,2,1,1,1,2,2,3,7,2]
private def tab14 : Array ℕ := #[2,2,1,1,1,3,4,2,2,4,9,3,1,1,1,3,8,2,2,3,3,8,1,1,1,7,3,2,2,3,3,4]
private def tab15 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,4,3,2,2,3,3,7,1,1]
private def tab16 : Array ℕ := #[1,8,3,2,2,4,8,3,1,1,1,3,9,2,2,7,4,3,1,1,1,2,2,3,7,2,2,2,1,1,1,2]
private def tab17 : Array ℕ := #[2,3,7,2,2,2,1,1,1,3,4,2,2,4,7,3,1,1,1,3,7,2,2,3,3,7,1,1,1,7,3,2]
private def tab18 : Array ℕ := #[2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,4,3,2,2,3]
private def tab19 : Array ℕ := #[3,7,1,1,1,9,3,2,2,4,13,3,1,1,1,3,8,2,2,7,4,3,1,1,1,2,2,3,7,2,2,2]
private def tab20 : Array ℕ := #[1,1,1,2,2,3,7,2,2,2,1,1,1,3,3,2,2,3,3,3,1,1,1,3,3,2,2,3,3,8,1,1]
private def tab21 : Array ℕ := #[1,7,3,2,2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,11,1,1,1,1,1,1,1,1,1,1,1,4]
private def tab22 : Array ℕ := #[3,2,2,3,3,17,1,1,1,7,3,2,2,4,8,3,1,1,1,3,9,2,2,7,4,3,1,1,1,2,2,3]
private def tab23 : Array ℕ := #[4,2,2,2,1,1,1,2,2,3,4,2,2,2,1,1,1,3,4,2,2,4,9,3,1,1,1,3,8,2,2,3]
private def tab24 : Array ℕ := #[3,8,1,1,1,7,3,2,2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1]
private def tab25 : Array ℕ := #[1,1,1,4,3,2,2,3,3,7,1,1,1,8,3,2,2,4,6,3,1,1,1,3,6,2,2,6,4,3,1,1]
private def tab26 : Array ℕ := #[1,2,2,3,7,2,2,2,1,1,1,2,2,3,8,2,2,2,1,1,1,3,4,2,2,4,8,3,1,1,1,3]
private def tab27 : Array ℕ := #[13,2,2,3,3,9,1,1,1,7,3,2,2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,11,1,1,1,1]
private def tab28 : Array ℕ := #[1,1,1,1,1,1,1,4,3,2,2,3,3,7,1,1,1,8,3,2,2,4,8,3,1,1,1,3,9,2,2,7]
private def tab29 : Array ℕ := #[4,3,1,1,1,2,2,3,7,2,2,2,1,1,1,2,2,3,7,2,2,2,1,1,1,3,4,2,2,4,9,3]
private def tab30 : Array ℕ := #[1,1,1,3,8,2,2,3,3,8,1,1,1,7,3,2,2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab31 : Array ℕ := #[1,1,1,1,1,1,1,1]
private def second (r j : ℕ) : ℕ :=
  let tab : Array ℕ := match r with
    | _ => #[]
  tab[j]?.getD 0

private def tested (r n : ℕ) : Prop :=
  if n=0 then ∀ j : Fin 10, check 10000 18 ((j:ℕ)*1000+r) (second r j)
  else check 1000 18 r n

private instance (r n : ℕ) : Decidable (tested r n) := by unfold tested; infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row0 : ∀ l : Fin 32, tested (0*32+l) (tab0[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row1 : ∀ l : Fin 32, tested (1*32+l) (tab1[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row2 : ∀ l : Fin 32, tested (2*32+l) (tab2[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row3 : ∀ l : Fin 32, tested (3*32+l) (tab3[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row4 : ∀ l : Fin 32, tested (4*32+l) (tab4[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row5 : ∀ l : Fin 32, tested (5*32+l) (tab5[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row6 : ∀ l : Fin 32, tested (6*32+l) (tab6[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row7 : ∀ l : Fin 32, tested (7*32+l) (tab7[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row8 : ∀ l : Fin 32, tested (8*32+l) (tab8[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row9 : ∀ l : Fin 32, tested (9*32+l) (tab9[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row10 : ∀ l : Fin 32, tested (10*32+l) (tab10[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row11 : ∀ l : Fin 32, tested (11*32+l) (tab11[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row12 : ∀ l : Fin 32, tested (12*32+l) (tab12[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row13 : ∀ l : Fin 32, tested (13*32+l) (tab13[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row14 : ∀ l : Fin 32, tested (14*32+l) (tab14[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row15 : ∀ l : Fin 32, tested (15*32+l) (tab15[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row16 : ∀ l : Fin 32, tested (16*32+l) (tab16[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row17 : ∀ l : Fin 32, tested (17*32+l) (tab17[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row18 : ∀ l : Fin 32, tested (18*32+l) (tab18[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row19 : ∀ l : Fin 32, tested (19*32+l) (tab19[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row20 : ∀ l : Fin 32, tested (20*32+l) (tab20[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row21 : ∀ l : Fin 32, tested (21*32+l) (tab21[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row22 : ∀ l : Fin 32, tested (22*32+l) (tab22[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row23 : ∀ l : Fin 32, tested (23*32+l) (tab23[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row24 : ∀ l : Fin 32, tested (24*32+l) (tab24[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row25 : ∀ l : Fin 32, tested (25*32+l) (tab25[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row26 : ∀ l : Fin 32, tested (26*32+l) (tab26[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row27 : ∀ l : Fin 32, tested (27*32+l) (tab27[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row28 : ∀ l : Fin 32, tested (28*32+l) (tab28[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row29 : ∀ l : Fin 32, tested (29*32+l) (tab29[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row30 : ∀ l : Fin 32, tested (30*32+l) (tab30[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row31 : ∀ l : Fin 32, 31*32+(l:ℕ)<1000 → tested (31*32+l) (tab31[l.val]?.getD 1) := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem cover (r : ℕ) (small : r<1000) : ∃ n, tested r n := by
  let h : Fin 32 := ⟨r/32,by omega⟩
  let l : Fin 32 := ⟨r%32,Nat.mod_lt _ (by decide)⟩
  have rows (s : Fin 32) (a : Fin 32) (small : (s:ℕ)*32+a<1000) :
      ∃ n, tested ((s:ℕ)*32+a) n := by
    fin_cases s
    · exact ⟨_,row0 a⟩
    · exact ⟨_,row1 a⟩
    · exact ⟨_,row2 a⟩
    · exact ⟨_,row3 a⟩
    · exact ⟨_,row4 a⟩
    · exact ⟨_,row5 a⟩
    · exact ⟨_,row6 a⟩
    · exact ⟨_,row7 a⟩
    · exact ⟨_,row8 a⟩
    · exact ⟨_,row9 a⟩
    · exact ⟨_,row10 a⟩
    · exact ⟨_,row11 a⟩
    · exact ⟨_,row12 a⟩
    · exact ⟨_,row13 a⟩
    · exact ⟨_,row14 a⟩
    · exact ⟨_,row15 a⟩
    · exact ⟨_,row16 a⟩
    · exact ⟨_,row17 a⟩
    · exact ⟨_,row18 a⟩
    · exact ⟨_,row19 a⟩
    · exact ⟨_,row20 a⟩
    · exact ⟨_,row21 a⟩
    · exact ⟨_,row22 a⟩
    · exact ⟨_,row23 a⟩
    · exact ⟨_,row24 a⟩
    · exact ⟨_,row25 a⟩
    · exact ⟨_,row26 a⟩
    · exact ⟨_,row27 a⟩
    · exact ⟨_,row28 a⟩
    · exact ⟨_,row29 a⟩
    · exact ⟨_,row30 a⟩
    · exact ⟨_,row31 a small⟩
  have rep : (h:ℕ)*32+l=r := by dsimp [h,l]; omega
  have yes := rows h l (by rw [rep]; exact small)
  rwa [rep] at yes

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
theorem gap (a : ℕ) (da : a%10≠0) (db : (a+18)%10≠0) :
    ∃ n : ℕ, 0<n ∧ n<a+18 ∧ n≤99 ∧ digitSum (n*a)≠digitSum (n*(a+18)) := by
  obtain ⟨n,cert⟩ := cover (a%1000) (Nat.mod_lt _ (by decide))
  unfold tested at cert
  split at cert
  · let j : Fin 10 := ⟨a/1000%10,Nat.mod_lt _ (by decide)⟩
    have test := cert j
    have rep : (j:ℕ)*1000+a%1000=a%10000 := by dsimp [j]; omega
    rw [rep] at test
    exact ⟨_,lift (j:=4) (by decide) da db (by decide) test⟩
  · exact ⟨n,lift (j:=3) (by decide) da db (by decide) cert⟩

end MO94765Work.GapMenu.G18

namespace MO94765Work.GapMenu.G36
open OMA.S_mo_94765
private def tab0 : Array ℕ := #[1,1,1,1,1,2,2,2,2,13,1,1,1,1,1,7,6,3,7,2,1,1,1,1,1,4,4,3,4,2,1,1]
private def tab1 : Array ℕ := #[1,1,1,4,4,3,4,2,1,1,1,1,1,6,7,3,6,2,1,1,1,1,1,2,2,2,2,7,1,1,1,1]
private def tab2 : Array ℕ := #[1,1,1,1,1,1,1,17,4,7,1,1,1,1,1,1,1,4,5,4,1,1,1,1,1,1,1,7,4,8,1,1]
private def tab3 : Array ℕ := #[1,1,1,1,1,1,1,1,1,2,2,2,2,7,1,1,1,1,1,9,6,3,8,2,1,1,1,1,1,4,4,3]
private def tab4 : Array ℕ := #[4,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,7,6,3,6,2,1,1,1,1,1,2,2,2,2,6]
private def tab5 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,5,4,5,1,1,1,1,1,1,1,4,11,4,1,1,1,1,1,1,1,5]
private def tab6 : Array ℕ := #[4,5,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,9,1,1,1,1,1,4,4,3,4,2,1,1,1,1]
private def tab7 : Array ℕ := #[1,6,9,3,8,2,1,1,1,1,1,6,8,3,9,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,2]
private def tab8 : Array ℕ := #[2,2,2,9,1,1,1,1,1,1,1,1,1,1,1,7,4,11,1,1,1,1,1,1,1,4,5,4,1,1,1,1]
private def tab9 : Array ℕ := #[1,1,1,7,4,11,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,1,1,1,1,1,3,3,4,3,2]
private def tab10 : Array ℕ := #[1,1,1,1,1,3,3,7,3,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,6,7,3,6,2,1,1]
private def tab11 : Array ℕ := #[1,1,1,2,2,2,2,7,1,1,1,1,1,1,1,1,1,1,1,5,4,5,1,1,1,1,1,1,1,4,11,4]
private def tab12 : Array ℕ := #[1,1,1,1,1,1,1,5,4,5,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,7,1,1,1,1,1,8]
private def tab13 : Array ℕ := #[6,3,12,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,6,7,3]
private def tab14 : Array ℕ := #[6,2,1,1,1,1,1,2,2,2,2,7,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1]
private def tab15 : Array ℕ := #[1,2,2,2,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,21,1,1]
private def tab16 : Array ℕ := #[1,1,1,7,6,3,7,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1]
private def tab17 : Array ℕ := #[1,6,12,3,6,2,1,1,1,1,1,2,2,2,2,9,1,1,1,1,1,1,1,1,1,1,1,5,4,5,1,1]
private def tab18 : Array ℕ := #[1,1,1,1,1,4,11,4,1,1,1,1,1,1,1,5,4,5,1,1,1,1,1,1,1,1,1,1,1,2,2,2]
private def tab19 : Array ℕ := #[2,8,1,1,1,1,1,7,6,3,7,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,3,3,7,3,2]
private def tab20 : Array ℕ := #[1,1,1,1,1,3,3,4,3,2,1,1,1,1,1,2,2,2,2,3,1,1,1,1,1,1,1,1,1,1,1,11]
private def tab21 : Array ℕ := #[4,7,1,1,1,1,1,1,1,4,5,4,1,1,1,1,1,1,1,11,4,7,1,1,1,1,1,1,1,1,1,1]
private def tab22 : Array ℕ := #[1,2,2,2,2,7,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,6,9,3,8,2,1,1,1,1,1,6]
private def tab23 : Array ℕ := #[8,3,9,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,2,2,2,2,7,1,1,1,1,1,1,1,1]
private def tab24 : Array ℕ := #[1,1,1,5,4,5,1,1,1,1,1,1,1,4,11,4,1,1,1,1,1,1,1,5,4,5,1,1,1,1,1,1]
private def tab25 : Array ℕ := #[1,1,1,1,1,2,2,2,2,6,1,1,1,1,1,6,6,3,6,2,1,1,1,1,1,4,4,3,4,2,1,1]
private def tab26 : Array ℕ := #[1,1,1,4,4,3,4,2,1,1,1,1,1,6,8,3,6,2,1,1,1,1,1,2,2,2,2,7,1,1,1,1]
private def tab27 : Array ℕ := #[1,1,1,1,1,1,1,8,4,7,1,1,1,1,1,1,1,4,5,4,1,1,1,1,1,1,1,7,4,17,1,1]
private def tab28 : Array ℕ := #[1,1,1,1,1,1,1,1,1,2,2,2,2,11,1,1,1,1,1,7,6,3,7,2,1,1,1,1,1,4,4,3]
private def tab29 : Array ℕ := #[4,2,1,1,1,1,1,4,4,3,4,2,1,1,1,1,1,6,7,3,6,2,1,1,1,1,1,2,2,2,2,7]
private def tab30 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab31 : Array ℕ := #[1,1,1,1,1,1,1,1]
private def second (r j : ℕ) : ℕ :=
  let tab : Array ℕ := match r with
    | _ => #[]
  tab[j]?.getD 0

private def tested (r n : ℕ) : Prop :=
  if n=0 then ∀ j : Fin 10, check 10000 36 ((j:ℕ)*1000+r) (second r j)
  else check 1000 36 r n

private instance (r n : ℕ) : Decidable (tested r n) := by unfold tested; infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row0 : ∀ l : Fin 32, tested (0*32+l) (tab0[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row1 : ∀ l : Fin 32, tested (1*32+l) (tab1[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row2 : ∀ l : Fin 32, tested (2*32+l) (tab2[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row3 : ∀ l : Fin 32, tested (3*32+l) (tab3[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row4 : ∀ l : Fin 32, tested (4*32+l) (tab4[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row5 : ∀ l : Fin 32, tested (5*32+l) (tab5[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row6 : ∀ l : Fin 32, tested (6*32+l) (tab6[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row7 : ∀ l : Fin 32, tested (7*32+l) (tab7[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row8 : ∀ l : Fin 32, tested (8*32+l) (tab8[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row9 : ∀ l : Fin 32, tested (9*32+l) (tab9[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row10 : ∀ l : Fin 32, tested (10*32+l) (tab10[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row11 : ∀ l : Fin 32, tested (11*32+l) (tab11[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row12 : ∀ l : Fin 32, tested (12*32+l) (tab12[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row13 : ∀ l : Fin 32, tested (13*32+l) (tab13[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row14 : ∀ l : Fin 32, tested (14*32+l) (tab14[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row15 : ∀ l : Fin 32, tested (15*32+l) (tab15[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row16 : ∀ l : Fin 32, tested (16*32+l) (tab16[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row17 : ∀ l : Fin 32, tested (17*32+l) (tab17[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row18 : ∀ l : Fin 32, tested (18*32+l) (tab18[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row19 : ∀ l : Fin 32, tested (19*32+l) (tab19[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row20 : ∀ l : Fin 32, tested (20*32+l) (tab20[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row21 : ∀ l : Fin 32, tested (21*32+l) (tab21[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row22 : ∀ l : Fin 32, tested (22*32+l) (tab22[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row23 : ∀ l : Fin 32, tested (23*32+l) (tab23[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row24 : ∀ l : Fin 32, tested (24*32+l) (tab24[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row25 : ∀ l : Fin 32, tested (25*32+l) (tab25[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row26 : ∀ l : Fin 32, tested (26*32+l) (tab26[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row27 : ∀ l : Fin 32, tested (27*32+l) (tab27[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row28 : ∀ l : Fin 32, tested (28*32+l) (tab28[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row29 : ∀ l : Fin 32, tested (29*32+l) (tab29[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row30 : ∀ l : Fin 32, tested (30*32+l) (tab30[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row31 : ∀ l : Fin 32, 31*32+(l:ℕ)<1000 → tested (31*32+l) (tab31[l.val]?.getD 1) := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem cover (r : ℕ) (small : r<1000) : ∃ n, tested r n := by
  let h : Fin 32 := ⟨r/32,by omega⟩
  let l : Fin 32 := ⟨r%32,Nat.mod_lt _ (by decide)⟩
  have rows (s : Fin 32) (a : Fin 32) (small : (s:ℕ)*32+a<1000) :
      ∃ n, tested ((s:ℕ)*32+a) n := by
    fin_cases s
    · exact ⟨_,row0 a⟩
    · exact ⟨_,row1 a⟩
    · exact ⟨_,row2 a⟩
    · exact ⟨_,row3 a⟩
    · exact ⟨_,row4 a⟩
    · exact ⟨_,row5 a⟩
    · exact ⟨_,row6 a⟩
    · exact ⟨_,row7 a⟩
    · exact ⟨_,row8 a⟩
    · exact ⟨_,row9 a⟩
    · exact ⟨_,row10 a⟩
    · exact ⟨_,row11 a⟩
    · exact ⟨_,row12 a⟩
    · exact ⟨_,row13 a⟩
    · exact ⟨_,row14 a⟩
    · exact ⟨_,row15 a⟩
    · exact ⟨_,row16 a⟩
    · exact ⟨_,row17 a⟩
    · exact ⟨_,row18 a⟩
    · exact ⟨_,row19 a⟩
    · exact ⟨_,row20 a⟩
    · exact ⟨_,row21 a⟩
    · exact ⟨_,row22 a⟩
    · exact ⟨_,row23 a⟩
    · exact ⟨_,row24 a⟩
    · exact ⟨_,row25 a⟩
    · exact ⟨_,row26 a⟩
    · exact ⟨_,row27 a⟩
    · exact ⟨_,row28 a⟩
    · exact ⟨_,row29 a⟩
    · exact ⟨_,row30 a⟩
    · exact ⟨_,row31 a small⟩
  have rep : (h:ℕ)*32+l=r := by dsimp [h,l]; omega
  have yes := rows h l (by rw [rep]; exact small)
  rwa [rep] at yes

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
theorem gap (a : ℕ) (da : a%10≠0) (db : (a+36)%10≠0) :
    ∃ n : ℕ, 0<n ∧ n<a+36 ∧ n≤99 ∧ digitSum (n*a)≠digitSum (n*(a+36)) := by
  obtain ⟨n,cert⟩ := cover (a%1000) (Nat.mod_lt _ (by decide))
  unfold tested at cert
  split at cert
  · let j : Fin 10 := ⟨a/1000%10,Nat.mod_lt _ (by decide)⟩
    have test := cert j
    have rep : (j:ℕ)*1000+a%1000=a%10000 := by dsimp [j]; omega
    rw [rep] at test
    exact ⟨_,lift (j:=4) (by decide) da db (by decide) test⟩
  · exact ⟨n,lift (j:=3) (by decide) da db (by decide) cert⟩

end MO94765Work.GapMenu.G36

namespace MO94765Work.GapMenu.G54
open OMA.S_mo_94765
private def tab0 : Array ℕ := #[1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,6,4,6,1,1,1,1,1,1,1,6,4,6,1,1]
private def tab1 : Array ℕ := #[1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,29,6,3,6,2,1,1,1,1,1,5,5,3]
private def tab2 : Array ℕ := #[5,2,1,1,1,1,1,3,3,7,3,2,1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,7,6,3,6,2]
private def tab3 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,9,4,7,1,1,1,1,1,1,1,7]
private def tab4 : Array ℕ := #[4,8,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,5,5,3,5,2,1,1,1,1]
private def tab5 : Array ℕ := #[1,6,13,3,6,2,1,1,1,1,1,3,3,5,3,2,1,1,1,1,1,6,8,3,6,2,1,1,1,1,1,5]
private def tab6 : Array ℕ := #[5,3,5,2,1,1,1,1,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,4,14,4,1,1,1,1]
private def tab7 : Array ℕ := #[1,1,1,4,9,4,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,7,6,3,6,2]
private def tab8 : Array ℕ := #[1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,3,3,11,3,2,1,1,1,1,1,3,3,3,3,2,1,1]
private def tab9 : Array ℕ := #[1,1,1,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,8,4,13,1,1,1,1,1,1,1,3,3,3]
private def tab10 : Array ℕ := #[1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,5]
private def tab11 : Array ℕ := #[5,3,5,2,1,1,1,1,1,8,6,3,11,2,1,1,1,1,1,3,3,5,3,2,1,1,1,1,1,6,7,3]
private def tab12 : Array ℕ := #[6,2,1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1]
private def tab13 : Array ℕ := #[1,6,4,6,1,1,1,1,1,1,1,6,4,6,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,1]
private def tab14 : Array ℕ := #[1,1,1,2,2,2,2,11,1,1,1,1,1,2,2,2,2,5,1,1,1,1,1,2,2,2,2,3,1,1,1,1]
private def tab15 : Array ℕ := #[1,2,2,2,2,5,1,1,1,1,1,2,2,2,2,0,1,1,1,1,1,1,1,1,1,1,1,3,3,3,1,1]
private def tab16 : Array ℕ := #[1,1,1,1,1,6,4,6,1,1,1,1,1,1,1,6,4,6,1,1,1,1,1,1,1,3,3,3,1,1,1,1]
private def tab17 : Array ℕ := #[1,1,1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,7,6,3,7,2,1,1,1,1,1,3,3,5,3,2]
private def tab18 : Array ℕ := #[1,1,1,1,1,6,11,3,6,2,1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,1,1,1,1,1,1,3]
private def tab19 : Array ℕ := #[3,3,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,13,4,8]
private def tab20 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,2,1,1,1,1,1,3,3,3,3,2,1,1,1,1,1,3]
private def tab21 : Array ℕ := #[3,11,3,2,1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,7,6,3,6,2,1,1,1,1,1,1,1,1]
private def tab22 : Array ℕ := #[1,1,1,3,3,3,1,1,1,1,1,1,1,4,9,4,1,1,1,1,1,1,1,4,14,4,1,1,1,1,1,1]
private def tab23 : Array ℕ := #[1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,8,6,3,8,2,1,1]
private def tab24 : Array ℕ := #[1,1,1,3,3,5,3,2,1,1,1,1,1,6,6,3,13,2,1,1,1,1,1,5,5,3,5,2,1,1,1,1]
private def tab25 : Array ℕ := #[1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,8,4,7,1,1,1,1,1,1,1,7,4,9,1,1]
private def tab26 : Array ℕ := #[1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,7,6,3,6,2,1,1,1,1,1,5,5,3]
private def tab27 : Array ℕ := #[5,2,1,1,1,1,1,3,3,7,3,2,1,1,1,1,1,5,5,3,5,2,1,1,1,1,1,12,6,3,6,2]
private def tab28 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,6,4,6,1,1,1,1,1,1,1,6]
private def tab29 : Array ℕ := #[4,6,1,1,1,1,1,1,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab30 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab31 : Array ℕ := #[1,1,1,1,1,1,1,1]
private def second (r j : ℕ) : ℕ :=
  let tab : Array ℕ := match r with
    | 495 => #[12,12,4,12,11,12,12,4,12,12]
    | _ => #[]
  tab[j]?.getD 0

private def tested (r n : ℕ) : Prop :=
  if n=0 then ∀ j : Fin 10, check 10000 54 ((j:ℕ)*1000+r) (second r j)
  else check 1000 54 r n

private instance (r n : ℕ) : Decidable (tested r n) := by unfold tested; infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row0 : ∀ l : Fin 32, tested (0*32+l) (tab0[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row1 : ∀ l : Fin 32, tested (1*32+l) (tab1[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row2 : ∀ l : Fin 32, tested (2*32+l) (tab2[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row3 : ∀ l : Fin 32, tested (3*32+l) (tab3[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row4 : ∀ l : Fin 32, tested (4*32+l) (tab4[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row5 : ∀ l : Fin 32, tested (5*32+l) (tab5[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row6 : ∀ l : Fin 32, tested (6*32+l) (tab6[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row7 : ∀ l : Fin 32, tested (7*32+l) (tab7[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row8 : ∀ l : Fin 32, tested (8*32+l) (tab8[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row9 : ∀ l : Fin 32, tested (9*32+l) (tab9[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row10 : ∀ l : Fin 32, tested (10*32+l) (tab10[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row11 : ∀ l : Fin 32, tested (11*32+l) (tab11[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row12 : ∀ l : Fin 32, tested (12*32+l) (tab12[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row13 : ∀ l : Fin 32, tested (13*32+l) (tab13[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row14 : ∀ l : Fin 32, tested (14*32+l) (tab14[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row15 : ∀ l : Fin 32, tested (15*32+l) (tab15[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row16 : ∀ l : Fin 32, tested (16*32+l) (tab16[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row17 : ∀ l : Fin 32, tested (17*32+l) (tab17[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row18 : ∀ l : Fin 32, tested (18*32+l) (tab18[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row19 : ∀ l : Fin 32, tested (19*32+l) (tab19[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row20 : ∀ l : Fin 32, tested (20*32+l) (tab20[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row21 : ∀ l : Fin 32, tested (21*32+l) (tab21[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row22 : ∀ l : Fin 32, tested (22*32+l) (tab22[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row23 : ∀ l : Fin 32, tested (23*32+l) (tab23[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row24 : ∀ l : Fin 32, tested (24*32+l) (tab24[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row25 : ∀ l : Fin 32, tested (25*32+l) (tab25[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row26 : ∀ l : Fin 32, tested (26*32+l) (tab26[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row27 : ∀ l : Fin 32, tested (27*32+l) (tab27[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row28 : ∀ l : Fin 32, tested (28*32+l) (tab28[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row29 : ∀ l : Fin 32, tested (29*32+l) (tab29[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row30 : ∀ l : Fin 32, tested (30*32+l) (tab30[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row31 : ∀ l : Fin 32, 31*32+(l:ℕ)<1000 → tested (31*32+l) (tab31[l.val]?.getD 1) := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem cover (r : ℕ) (small : r<1000) : ∃ n, tested r n := by
  let h : Fin 32 := ⟨r/32,by omega⟩
  let l : Fin 32 := ⟨r%32,Nat.mod_lt _ (by decide)⟩
  have rows (s : Fin 32) (a : Fin 32) (small : (s:ℕ)*32+a<1000) :
      ∃ n, tested ((s:ℕ)*32+a) n := by
    fin_cases s
    · exact ⟨_,row0 a⟩
    · exact ⟨_,row1 a⟩
    · exact ⟨_,row2 a⟩
    · exact ⟨_,row3 a⟩
    · exact ⟨_,row4 a⟩
    · exact ⟨_,row5 a⟩
    · exact ⟨_,row6 a⟩
    · exact ⟨_,row7 a⟩
    · exact ⟨_,row8 a⟩
    · exact ⟨_,row9 a⟩
    · exact ⟨_,row10 a⟩
    · exact ⟨_,row11 a⟩
    · exact ⟨_,row12 a⟩
    · exact ⟨_,row13 a⟩
    · exact ⟨_,row14 a⟩
    · exact ⟨_,row15 a⟩
    · exact ⟨_,row16 a⟩
    · exact ⟨_,row17 a⟩
    · exact ⟨_,row18 a⟩
    · exact ⟨_,row19 a⟩
    · exact ⟨_,row20 a⟩
    · exact ⟨_,row21 a⟩
    · exact ⟨_,row22 a⟩
    · exact ⟨_,row23 a⟩
    · exact ⟨_,row24 a⟩
    · exact ⟨_,row25 a⟩
    · exact ⟨_,row26 a⟩
    · exact ⟨_,row27 a⟩
    · exact ⟨_,row28 a⟩
    · exact ⟨_,row29 a⟩
    · exact ⟨_,row30 a⟩
    · exact ⟨_,row31 a small⟩
  have rep : (h:ℕ)*32+l=r := by dsimp [h,l]; omega
  have yes := rows h l (by rw [rep]; exact small)
  rwa [rep] at yes

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
theorem gap (a : ℕ) (da : a%10≠0) (db : (a+54)%10≠0) :
    ∃ n : ℕ, 0<n ∧ n<a+54 ∧ n≤99 ∧ digitSum (n*a)≠digitSum (n*(a+54)) := by
  obtain ⟨n,cert⟩ := cover (a%1000) (Nat.mod_lt _ (by decide))
  unfold tested at cert
  split at cert
  · let j : Fin 10 := ⟨a/1000%10,Nat.mod_lt _ (by decide)⟩
    have test := cert j
    have rep : (j:ℕ)*1000+a%1000=a%10000 := by dsimp [j]; omega
    rw [rep] at test
    exact ⟨_,lift (j:=4) (by decide) da db (by decide) test⟩
  · exact ⟨n,lift (j:=3) (by decide) da db (by decide) cert⟩

end MO94765Work.GapMenu.G54

namespace MO94765Work.GapMenu.G72
open OMA.S_mo_94765
private def tab0 : Array ℕ := #[1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,1,1,1,1,0]
private def tab1 : Array ℕ := #[3,2,2,4,6,3,1,1,1,3,5,2,2,4,5,3,1,1,1,2,2,7,3,2,2,2,1,1,1,2,2,3]
private def tab2 : Array ℕ := #[5,2,2,2,1,1,1,2,2,8,3,2,2,2,1,1,1,3,5,2,2,4,5,3,1,1,1,3,6,2,2,3]
private def tab3 : Array ℕ := #[3,6,1,1,1,1,1,1,1,1,1,1,1,21,1,1,1,1,1,1,1,1,1,9,1,1,1,1,1,1,1,1]
private def tab4 : Array ℕ := #[1,1,1,5,3,2,2,4,5,3,1,1,1,3,19,2,2,4,6,3,1,1,1,2,2,5,3,2,2,2,1,1]
private def tab5 : Array ℕ := #[1,2,2,3,6,2,2,2,1,1,1,2,2,5,3,2,2,2,1,1,1,3,4,2,2,6,4,3,1,1,1,3]
private def tab6 : Array ℕ := #[4,2,2,3,3,4,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,4,1,1,1,1]
private def tab7 : Array ℕ := #[1,1,1,1,1,1,1,4,3,2,2,6,4,3,1,1,1,3,4,2,2,5,4,3,1,1,1,2,2,13,3,2]
private def tab8 : Array ℕ := #[2,2,1,1,1,2,2,3,3,2,2,2,1,1,1,2,2,3,7,2,2,2,1,1,1,5,3,2,2,3,3,5]
private def tab9 : Array ℕ := #[1,1,1,11,3,2,2,3,3,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3]
private def tab10 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,3,3,2,2,4,5,3,1,1,1,3,6,2,2,4,7,3,1,1,1,2]
private def tab11 : Array ℕ := #[2,5,3,2,2,2,1,1,1,2,2,3,7,2,2,2,1,1,1,2,2,5,3,2,2,2,1,1,1,3,11,2]
private def tab12 : Array ℕ := #[2,4,6,3,1,1,1,3,5,2,2,3,3,5,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1]
private def tab13 : Array ℕ := #[1,1,1,6,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2]
private def tab14 : Array ℕ := #[1,1,1,3,7,2,2,7,4,3,1,1,1,3,3,2,2,3,3,3,1,1,1,3,4,2,2,7,7,3,1,1]
private def tab15 : Array ℕ := #[1,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,6,1,1]
private def tab16 : Array ℕ := #[1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,1,1,1,1,5,3,2,2,4,5,3,1,1,1,3,6,2]
private def tab17 : Array ℕ := #[2,4,11,3,1,1,1,2,2,5,3,2,2,2,1,1,1,2,2,3,7,2,2,2,1,1,1,2,2,5,3,2]
private def tab18 : Array ℕ := #[2,2,1,1,1,3,7,2,2,4,6,3,1,1,1,3,5,2,2,3,3,3,1,1,1,1,1,1,1,1,1,1]
private def tab19 : Array ℕ := #[1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,3,2,2,3,3,11,1,1]
private def tab20 : Array ℕ := #[1,5,3,2,2,3,3,5,1,1,1,2,2,3,7,2,2,2,1,1,1,2,2,3,3,2,2,2,1,1,1,2]
private def tab21 : Array ℕ := #[2,16,3,2,2,2,1,1,1,3,4,2,2,5,4,3,1,1,1,3,4,2,2,3,3,4,1,1,1,1,1,1]
private def tab22 : Array ℕ := #[1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,4,3,2,2,5]
private def tab23 : Array ℕ := #[4,3,1,1,1,3,4,2,2,7,4,3,1,1,1,2,2,5,3,2,2,2,1,1,1,2,2,3,6,2,2,2]
private def tab24 : Array ℕ := #[1,1,1,2,2,5,3,2,2,2,1,1,1,3,6,2,2,4,19,3,1,1,1,3,5,2,2,3,3,5,1,1]
private def tab25 : Array ℕ := #[1,1,1,1,1,1,1,1,1,9,1,1,1,1,1,1,1,1,1,21,1,1,1,1,1,1,1,1,1,1,1,6]
private def tab26 : Array ℕ := #[3,2,2,4,6,3,1,1,1,3,5,2,2,4,5,3,1,1,1,2,2,8,3,2,2,2,1,1,1,2,2,3]
private def tab27 : Array ℕ := #[5,2,2,2,1,1,1,2,2,7,3,2,2,2,1,1,1,3,5,2,2,4,5,3,1,1,1,3,6,2,2,3]
private def tab28 : Array ℕ := #[3,0,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,1]
private def tab29 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab30 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab31 : Array ℕ := #[1,1,1,1,1,1,1,1]
private def second (r j : ℕ) : ℕ :=
  let tab : Array ℕ := match r with
    | 31 => #[13,13,13,33,13,13,13,13,13,11]
    | 897 => #[11,13,13,13,13,13,33,13,13,13]
    | _ => #[]
  tab[j]?.getD 0

private def tested (r n : ℕ) : Prop :=
  if n=0 then ∀ j : Fin 10, check 10000 72 ((j:ℕ)*1000+r) (second r j)
  else check 1000 72 r n

private instance (r n : ℕ) : Decidable (tested r n) := by unfold tested; infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row0 : ∀ l : Fin 32, tested (0*32+l) (tab0[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row1 : ∀ l : Fin 32, tested (1*32+l) (tab1[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row2 : ∀ l : Fin 32, tested (2*32+l) (tab2[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row3 : ∀ l : Fin 32, tested (3*32+l) (tab3[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row4 : ∀ l : Fin 32, tested (4*32+l) (tab4[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row5 : ∀ l : Fin 32, tested (5*32+l) (tab5[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row6 : ∀ l : Fin 32, tested (6*32+l) (tab6[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row7 : ∀ l : Fin 32, tested (7*32+l) (tab7[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row8 : ∀ l : Fin 32, tested (8*32+l) (tab8[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row9 : ∀ l : Fin 32, tested (9*32+l) (tab9[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row10 : ∀ l : Fin 32, tested (10*32+l) (tab10[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row11 : ∀ l : Fin 32, tested (11*32+l) (tab11[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row12 : ∀ l : Fin 32, tested (12*32+l) (tab12[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row13 : ∀ l : Fin 32, tested (13*32+l) (tab13[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row14 : ∀ l : Fin 32, tested (14*32+l) (tab14[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row15 : ∀ l : Fin 32, tested (15*32+l) (tab15[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row16 : ∀ l : Fin 32, tested (16*32+l) (tab16[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row17 : ∀ l : Fin 32, tested (17*32+l) (tab17[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row18 : ∀ l : Fin 32, tested (18*32+l) (tab18[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row19 : ∀ l : Fin 32, tested (19*32+l) (tab19[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row20 : ∀ l : Fin 32, tested (20*32+l) (tab20[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row21 : ∀ l : Fin 32, tested (21*32+l) (tab21[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row22 : ∀ l : Fin 32, tested (22*32+l) (tab22[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row23 : ∀ l : Fin 32, tested (23*32+l) (tab23[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row24 : ∀ l : Fin 32, tested (24*32+l) (tab24[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row25 : ∀ l : Fin 32, tested (25*32+l) (tab25[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row26 : ∀ l : Fin 32, tested (26*32+l) (tab26[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row27 : ∀ l : Fin 32, tested (27*32+l) (tab27[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row28 : ∀ l : Fin 32, tested (28*32+l) (tab28[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row29 : ∀ l : Fin 32, tested (29*32+l) (tab29[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row30 : ∀ l : Fin 32, tested (30*32+l) (tab30[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row31 : ∀ l : Fin 32, 31*32+(l:ℕ)<1000 → tested (31*32+l) (tab31[l.val]?.getD 1) := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem cover (r : ℕ) (small : r<1000) : ∃ n, tested r n := by
  let h : Fin 32 := ⟨r/32,by omega⟩
  let l : Fin 32 := ⟨r%32,Nat.mod_lt _ (by decide)⟩
  have rows (s : Fin 32) (a : Fin 32) (small : (s:ℕ)*32+a<1000) :
      ∃ n, tested ((s:ℕ)*32+a) n := by
    fin_cases s
    · exact ⟨_,row0 a⟩
    · exact ⟨_,row1 a⟩
    · exact ⟨_,row2 a⟩
    · exact ⟨_,row3 a⟩
    · exact ⟨_,row4 a⟩
    · exact ⟨_,row5 a⟩
    · exact ⟨_,row6 a⟩
    · exact ⟨_,row7 a⟩
    · exact ⟨_,row8 a⟩
    · exact ⟨_,row9 a⟩
    · exact ⟨_,row10 a⟩
    · exact ⟨_,row11 a⟩
    · exact ⟨_,row12 a⟩
    · exact ⟨_,row13 a⟩
    · exact ⟨_,row14 a⟩
    · exact ⟨_,row15 a⟩
    · exact ⟨_,row16 a⟩
    · exact ⟨_,row17 a⟩
    · exact ⟨_,row18 a⟩
    · exact ⟨_,row19 a⟩
    · exact ⟨_,row20 a⟩
    · exact ⟨_,row21 a⟩
    · exact ⟨_,row22 a⟩
    · exact ⟨_,row23 a⟩
    · exact ⟨_,row24 a⟩
    · exact ⟨_,row25 a⟩
    · exact ⟨_,row26 a⟩
    · exact ⟨_,row27 a⟩
    · exact ⟨_,row28 a⟩
    · exact ⟨_,row29 a⟩
    · exact ⟨_,row30 a⟩
    · exact ⟨_,row31 a small⟩
  have rep : (h:ℕ)*32+l=r := by dsimp [h,l]; omega
  have yes := rows h l (by rw [rep]; exact small)
  rwa [rep] at yes

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
theorem gap (a : ℕ) (da : a%10≠0) (db : (a+72)%10≠0) :
    ∃ n : ℕ, 0<n ∧ n<a+72 ∧ n≤99 ∧ digitSum (n*a)≠digitSum (n*(a+72)) := by
  obtain ⟨n,cert⟩ := cover (a%1000) (Nat.mod_lt _ (by decide))
  unfold tested at cert
  split at cert
  · let j : Fin 10 := ⟨a/1000%10,Nat.mod_lt _ (by decide)⟩
    have test := cert j
    have rep : (j:ℕ)*1000+a%1000=a%10000 := by dsimp [j]; omega
    rw [rep] at test
    exact ⟨_,lift (j:=4) (by decide) da db (by decide) test⟩
  · exact ⟨n,lift (j:=3) (by decide) da db (by decide) cert⟩

end MO94765Work.GapMenu.G72

namespace MO94765Work.GapMenu.G90
open OMA.S_mo_94765
private def tab0 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,0,9,8,8,7,7,6,6,6,1,5,5,5,5,4,4,4,4,4,1,4]
private def tab1 : Array ℕ := #[4,4,3,3,3,3,3,3,1,3,3,3,5,5,5,5,5,5,1,2,2,2,2,2,2,2,2,2,1,5,5,5]
private def tab2 : Array ℕ := #[5,5,5,3,3,3,1,3,3,3,3,3,3,4,4,4,1,4,4,4,4,5,5,5,5,5,1,11,0,17,6,6]
private def tab3 : Array ℕ := #[6,6,6,6,1,1,1,1,1,1,1,1,1,1,1,5,5,5,5,5,5,5,5,5,1,9,0,8,8,4,4,4]
private def tab4 : Array ℕ := #[4,4,1,4,4,4,3,3,3,3,3,3,1,3,3,3,6,6,6,6,6,6,1,2,2,2,2,2,2,2,2,2]
private def tab5 : Array ℕ := #[1,4,4,4,4,4,4,3,3,3,1,3,3,3,3,3,3,5,5,5,1,7,11,37,6,4,4,4,4,4,1,4]
private def tab6 : Array ℕ := #[4,4,4,4,4,4,4,4,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,1,4,4,4]
private def tab7 : Array ℕ := #[4,5,5,5,5,5,1,9,9,0,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,1,2,2,2,2,2]
private def tab8 : Array ℕ := #[2,2,2,2,1,3,3,3,3,3,3,5,5,5,1,7,8,11,25,4,4,3,3,3,1,3,3,3,3,3,3,3]
private def tab9 : Array ℕ := #[3,3,1,3,3,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3]
private def tab10 : Array ℕ := #[1,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,1,3,3,3,0,9,9,9,8,8,1,2]
private def tab11 : Array ℕ := #[2,2,2,2,2,2,2,2,1,8,8,19,11,0,9,3,3,3,1,3,3,3,3,3,3,4,4,4,1,4,4,4]
private def tab12 : Array ℕ := #[4,6,6,6,6,6,1,5,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2]
private def tab13 : Array ℕ := #[2,2,2,2,1,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]
private def tab14 : Array ℕ := #[2,2,1,7,7,9,9,11,9,9,7,7,1,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2]
private def tab15 : Array ℕ := #[1,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,5]
private def tab16 : Array ℕ := #[5,5,5,5,5,5,5,5,1,6,6,6,6,4,4,4,4,4,1,4,4,4,3,3,3,3,3,3,1,3,3,3]
private def tab17 : Array ℕ := #[9,0,11,19,8,8,1,2,2,2,2,2,2,2,2,2,1,8,8,9,9,9,0,3,3,3,1,3,3,3,3,3]
private def tab18 : Array ℕ := #[3,3,3,3,1,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1]
private def tab19 : Array ℕ := #[1,1,1,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,1,3,3,3,4,14,36,11,8,7]
private def tab20 : Array ℕ := #[1,5,5,5,3,3,3,3,3,3,1,2,2,2,2,2,2,2,2,2,1,3,3,3,3,3,3,3,3,3,1,3]
private def tab21 : Array ℕ := #[3,3,3,3,3,0,9,9,1,5,5,5,5,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,1,1,1,1]
private def tab22 : Array ℕ := #[1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,1,4,4,4,4,6,6,37,11,7,1,5,5,5,3,3]
private def tab23 : Array ℕ := #[3,3,3,3,1,3,3,3,4,4,4,4,4,4,1,2,2,2,2,2,2,2,2,2,1,6,6,6,6,6,6,3]
private def tab24 : Array ℕ := #[3,3,1,3,3,3,3,3,3,4,4,4,1,4,4,4,4,7,8,8,0,9,1,5,5,5,5,5,5,5,5,5]
private def tab25 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,6,6,6,6,6,6,17,0,11,1,5,5,5,5,4,4,4,4,4,1,4]
private def tab26 : Array ℕ := #[4,4,3,3,3,3,3,3,1,3,3,3,5,5,5,5,5,5,1,2,2,2,2,2,2,2,2,2,1,5,5,5]
private def tab27 : Array ℕ := #[5,5,5,3,3,3,1,3,3,3,3,3,3,4,4,4,1,4,4,4,4,5,5,5,5,5,1,6,6,6,7,7]
private def tab28 : Array ℕ := #[8,8,9,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab29 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab30 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab31 : Array ℕ := #[1,1,1,1,1,1,1,1]
private def second (r j : ℕ) : ℕ :=
  let tab : Array ℕ := match r with
    | 11 => #[19,99,19,13,19,19,19,17,19,11]
    | 92 => #[12,9,12,12,17,12,12,7,11,25]
    | 122 => #[14,14,33,14,12,14,13,7,11,12]
    | 233 => #[13,8,22,13,7,13,8,11,13,13]
    | 344 => #[16,7,16,16,34,13,11,16,16,17]
    | 365 => #[14,7,14,14,9,11,17,14,14,14]
    | 545 => #[14,14,14,17,11,9,14,14,7,14]
    | 566 => #[17,16,16,11,13,25,16,16,7,16]
    | 677 => #[13,13,11,8,13,7,13,22,8,13]
    | 788 => #[12,11,7,13,14,12,14,25,14,14]
    | 818 => #[37,11,7,12,12,17,12,12,9,12]
    | 899 => #[11,19,17,19,19,19,13,19,99,19]
    | _ => #[]
  tab[j]?.getD 0

private def tested (r n : ℕ) : Prop :=
  if n=0 then ∀ j : Fin 10, check 10000 90 ((j:ℕ)*1000+r) (second r j)
  else check 1000 90 r n

private instance (r n : ℕ) : Decidable (tested r n) := by unfold tested; infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row0 : ∀ l : Fin 32, tested (0*32+l) (tab0[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row1 : ∀ l : Fin 32, tested (1*32+l) (tab1[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row2 : ∀ l : Fin 32, tested (2*32+l) (tab2[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row3 : ∀ l : Fin 32, tested (3*32+l) (tab3[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row4 : ∀ l : Fin 32, tested (4*32+l) (tab4[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row5 : ∀ l : Fin 32, tested (5*32+l) (tab5[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row6 : ∀ l : Fin 32, tested (6*32+l) (tab6[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row7 : ∀ l : Fin 32, tested (7*32+l) (tab7[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row8 : ∀ l : Fin 32, tested (8*32+l) (tab8[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row9 : ∀ l : Fin 32, tested (9*32+l) (tab9[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row10 : ∀ l : Fin 32, tested (10*32+l) (tab10[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row11 : ∀ l : Fin 32, tested (11*32+l) (tab11[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row12 : ∀ l : Fin 32, tested (12*32+l) (tab12[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row13 : ∀ l : Fin 32, tested (13*32+l) (tab13[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row14 : ∀ l : Fin 32, tested (14*32+l) (tab14[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row15 : ∀ l : Fin 32, tested (15*32+l) (tab15[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row16 : ∀ l : Fin 32, tested (16*32+l) (tab16[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row17 : ∀ l : Fin 32, tested (17*32+l) (tab17[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row18 : ∀ l : Fin 32, tested (18*32+l) (tab18[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row19 : ∀ l : Fin 32, tested (19*32+l) (tab19[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row20 : ∀ l : Fin 32, tested (20*32+l) (tab20[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row21 : ∀ l : Fin 32, tested (21*32+l) (tab21[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row22 : ∀ l : Fin 32, tested (22*32+l) (tab22[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row23 : ∀ l : Fin 32, tested (23*32+l) (tab23[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row24 : ∀ l : Fin 32, tested (24*32+l) (tab24[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row25 : ∀ l : Fin 32, tested (25*32+l) (tab25[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row26 : ∀ l : Fin 32, tested (26*32+l) (tab26[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row27 : ∀ l : Fin 32, tested (27*32+l) (tab27[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row28 : ∀ l : Fin 32, tested (28*32+l) (tab28[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row29 : ∀ l : Fin 32, tested (29*32+l) (tab29[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row30 : ∀ l : Fin 32, tested (30*32+l) (tab30[l.val]?.getD 1) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem row31 : ∀ l : Fin 32, 31*32+(l:ℕ)<1000 → tested (31*32+l) (tab31[l.val]?.getD 1) := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
private theorem cover (r : ℕ) (small : r<1000) : ∃ n, tested r n := by
  let h : Fin 32 := ⟨r/32,by omega⟩
  let l : Fin 32 := ⟨r%32,Nat.mod_lt _ (by decide)⟩
  have rows (s : Fin 32) (a : Fin 32) (small : (s:ℕ)*32+a<1000) :
      ∃ n, tested ((s:ℕ)*32+a) n := by
    fin_cases s
    · exact ⟨_,row0 a⟩
    · exact ⟨_,row1 a⟩
    · exact ⟨_,row2 a⟩
    · exact ⟨_,row3 a⟩
    · exact ⟨_,row4 a⟩
    · exact ⟨_,row5 a⟩
    · exact ⟨_,row6 a⟩
    · exact ⟨_,row7 a⟩
    · exact ⟨_,row8 a⟩
    · exact ⟨_,row9 a⟩
    · exact ⟨_,row10 a⟩
    · exact ⟨_,row11 a⟩
    · exact ⟨_,row12 a⟩
    · exact ⟨_,row13 a⟩
    · exact ⟨_,row14 a⟩
    · exact ⟨_,row15 a⟩
    · exact ⟨_,row16 a⟩
    · exact ⟨_,row17 a⟩
    · exact ⟨_,row18 a⟩
    · exact ⟨_,row19 a⟩
    · exact ⟨_,row20 a⟩
    · exact ⟨_,row21 a⟩
    · exact ⟨_,row22 a⟩
    · exact ⟨_,row23 a⟩
    · exact ⟨_,row24 a⟩
    · exact ⟨_,row25 a⟩
    · exact ⟨_,row26 a⟩
    · exact ⟨_,row27 a⟩
    · exact ⟨_,row28 a⟩
    · exact ⟨_,row29 a⟩
    · exact ⟨_,row30 a⟩
    · exact ⟨_,row31 a small⟩
  have rep : (h:ℕ)*32+l=r := by dsimp [h,l]; omega
  have yes := rows h l (by rw [rep]; exact small)
  rwa [rep] at yes

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
theorem gap (a : ℕ) (da : a%10≠0) (db : (a+90)%10≠0) :
    ∃ n : ℕ, 0<n ∧ n<a+90 ∧ n≤99 ∧ digitSum (n*a)≠digitSum (n*(a+90)) := by
  obtain ⟨n,cert⟩ := cover (a%1000) (Nat.mod_lt _ (by decide))
  unfold tested at cert
  split at cert
  · let j : Fin 10 := ⟨a/1000%10,Nat.mod_lt _ (by decide)⟩
    have test := cert j
    have rep : (j:ℕ)*1000+a%1000=a%10000 := by dsimp [j]; omega
    rw [rep] at test
    exact ⟨_,lift (j:=4) (by decide) da db (by decide) test⟩
  · exact ⟨n,lift (j:=3) (by decide) da db (by decide) cert⟩

end MO94765Work.GapMenu.G90

namespace MO94765Work.Breakpoint
open OMA.S_mo_94765

private def cutX (D u : ℕ) := (D*D-1)/u

private theorem brackets {D u : ℕ} (dp : 2≤D) (low : D+2≤u) :
    let x := cutX D u
    x+1<D ∧ x*u<D*D ∧ D*D≤(x+1)*u := by
  let x := cutX D u
  have rem := Nat.div_add_mod (D*D-1) u
  have rr := Nat.mod_lt (D*D-1) (show 0<u by omega)
  change u*x+_= _ at rem
  have sq : 0<D*D := Nat.mul_pos (by omega) (by omega)
  have l : u*x<D*D := by omega
  have r : D*D≤(x+1)*u := by rw [Nat.add_mul,one_mul,Nat.mul_comm x u]; omega
  refine ⟨?_,by rwa [Nat.mul_comm],r⟩
  change x+1<D
  by_contra! bad
  have gt := Nat.mul_le_mul low (show D-1≤x by omega)
  have d := congrArg (fun v : ℕ => (D+2)*v) (show D-1+1=D by omega)
  nlinarith only [gt,l,d,dp]

/-- A full-height spike in a partner cell gives a short integer-slope window. -/
private theorem shortRatio {k u v L budget : ℕ} (up : 0<u) (vp : 0<v)
    (uu : Nat.Coprime 10 u) (vu : Nat.Coprime 10 v) (dp : 2≤10^k) (low : 10^k+2≤u)
    (lmin : 1≤L) (lmax : L≤8) (us : u<(L+1)*10^k) (vs : v<(L+1)*10^k)
    (avail : L*10^k<budget) (special : L=1 → 2*10^k-cutX (10^k) u<budget)
    (same : ∀ n<budget, digitSum (n*v)=digitSum (n*u)) :
    ∃ h : ℕ, 0<h ∧ h*u<v+(L+1)^2 ∧ v<h*u+(L+1)^2 := by
  let D := 10^k
  let x := cutX D u
  have dz : 0<D := by dsimp [D]; positivity
  obtain ⟨xs,l,r⟩ := brackets dp low
  change x+1<D at xs
  change x*u<D*D at l
  change D*D≤(x+1)*u at r
  have vb : D≤L*D := by simpa using Nat.mul_le_mul_right D lmin
  have uw := cellSpan (x:=x) dz us.le
  have vw := cellSpan (x:=x) dz vs.le
  have saf := leadingShift (k:=k) (u:=u) (x:=x) (budget:=budget) uu up lmin lmax xs uw avail special
  obtain ⟨z,below,above,h,eqn⟩ := matchedCell (k:=k) up vp uu vu xs
    (xs.trans_le (vb.trans avail.le)) l r (vw.trans (by omega)) saf same
  change x*v/D<z at below
  change z≤(x+1)*v/D at above
  have hp : 0<h := by cases h with
    | zero =>
      simp only [Nat.mul_zero] at eqn
      rw [eqn] at below
      exact (Nat.not_lt_zero _ below).elim
    | succ h => exact Nat.zero_lt_succ _
  have loA := (Nat.div_lt_iff_lt_mul dz).mp below
  have hiA := (Nat.le_div_iff_mul_le dz).mp above
  change u<(L+1)*D at us
  change v<(L+1)*D at vs
  have prod := (Nat.mul_lt_mul_of_pos_left vs up).trans (Nat.mul_lt_mul_of_pos_right us
      (show 0<(L+1)*D by positivity))
  have L1 := Nat.mul_lt_mul_of_pos_right l vp
  have R1 := Nat.mul_le_mul_right v r
  have L2 := Nat.mul_lt_mul_of_pos_right loA up
  have R2 := Nat.mul_le_mul_right u hiA
  change z=D*h at eqn
  have replace := congrArg (fun y : ℕ => y*D*u) eqn
  refine ⟨h,hp,?_,?_⟩ <;> apply Nat.lt_of_mul_lt_mul_left (a:=D*D) <;>
    nlinarith only [replace,L1,R1,L2,R2,prod]

private theorem digitPositive (n : ℕ) (np : 0<n) : 0<digitSum n := by
  have zero (xs : List ℕ) : xs.sum=0 → Nat.ofDigits 10 xs=0 := by
    induction xs with
    | nil => simp
    | cons d ds ih =>
      intro h
      simp only [List.sum_cons,Nat.add_eq_zero_iff] at h
      simp [Nat.ofDigits,h.1,ih h.2]
  by_contra! neg
  have h := zero (Nat.digits 10 n) (by change digitSum n=0; omega)
  rw [Nat.ofDigits_digits] at h
  omega

private theorem twoDigitsSeparate {k b : ℕ} (dp : 10≤10^k) (lt : 10^k+1<b)
    (small : b<2*10^k) (term : b%10≠0) : digitSum (10^k+1)≠digitSum b := by
  let D := 10^k
  let r := b-D
  have de : b=1*D+r := by dsimp [r]; omega
  have rpos : 1<r := by dsimp [r]; omega
  have rs : r<D := by change b<2*D at small; omega
  have kpos : 0<k := by by_contra! h; rw [show k=0 by omega,pow_zero] at dp; omega
  have dt : 10∣D := by simpa only [pow_one] using pow_dvd_pow 10 kpos
  have md : r%10≠0 := by
    have dd := Nat.mod_eq_zero_of_dvd dt
    rw [de,one_mul,Nat.add_mod,dd,zero_add,Nat.mod_mod] at term
    exact term
  have sl (x : ℕ) (sm : x<10) : digitSum x=x := by
    by_cases z : x=0
    · simp [z,digitSum]
    · simp [digitSum,Nat.digits_of_lt 10 x z sm]
  have hL : digitSum (D+1)=2 := by
    have h := block k 1 1 (by omega)
    simpa only [one_mul,sl 1 (by decide),Nat.reduceAdd] using h
  have hB : digitSum b=1+digitSum r := by rw [de,block k _ _ rs,sl 1 (by decide)]
  have non : 1<digitSum r := by
    by_cases sm : r<10
    · simpa only [sl r sm] using rpos
    have pos := digitPositive (r/10) (by omega)
    have decomp : r=r/10*10^1+r%10 := by simp only [pow_one]; omega
    have s := block 1 (r/10) (r%10) (by simp only [pow_one]; omega)
    rw [←decomp,sl (r%10) (Nat.mod_lt _ (by decide))] at s
    omega
  change digitSum (D+1)≠digitSum b
  omega

private theorem gapList {a b : ℕ} (ab : a<b) (da : a%10≠0) (db : b%10≠0)
    (short : b<a+81) (even9 : 18∣b-a) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  have d : b=a+18 ∨ b=a+36 ∨ b=a+54 ∨ b=a+72 := by omega
  rcases d with rfl|rfl|rfl|rfl
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G18.gap a da db
    exact ⟨n,np,ns,sep⟩
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G36.gap a da db
    exact ⟨n,np,ns,sep⟩
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G54.gap a da db
    exact ⟨n,np,ns,sep⟩
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G72.gap a da db
    exact ⟨n,np,ns,sep⟩

private theorem twiceAffordable {u D : ℕ} (dp : 0<D) (low : D<u) (hi : u<2*D) :
    2*D-cutX D u≤u := by
  let h := u-D
  let y := 2*D-u
  have small : 0<h := by dsimp [h]; omega
  have a : u=D+h := by dsimp [h]; omega
  have rep : y+h=D := by dsimp [y,h]; omega
  have prod := congrArg (fun z : ℕ => z*(D+h)) rep
  have prod' := congrArg (fun z : ℕ => z*D) rep
  have hs := Nat.mul_pos small small
  have lt : y*u<D*D := by nlinarith only [a,prod,prod',hs]
  have bound : y≤cutX D u := (Nat.le_div_iff_mul_le (show 0<u by omega)).mpr (by omega)
  dsimp [y] at bound
  omega

/-- Complete unit branch of the native step above the independent finite
verification threshold. -/
theorem unitBranch {k a b : ℕ} (lo : 10^k≤a) (ab : a<b) (hi : b<10^k*10)
    (large : 10000<b) (au : Nat.Coprime 10 a) (bu : Nat.Coprime 10 b)
    (mass : digitSum a=digitSum b) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  let D := 10^k
  let L := b/D
  change D≤a at lo
  change b<D*10 at hi
  have dp : 10≤D := by omega
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have kt : 2≤k := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<10) (show k≤1 by omega)
    change D≤10 at small
    omega
  have dten : 10∣D := by simpa only [pow_one] using pow_dvd_pow 10 (show 1≤k by omega)
  have unitFacts (u : ℕ) (unit : Nat.Coprime 10 u) : u%10≠0 ∧ ¬2∣u := by
    have bad : ¬2∣u := by
      intro h
      have t := Nat.dvd_gcd (by decide : 2∣10) h
      rw [show Nat.gcd 10 u=1 from unit] at t
      omega
    exact ⟨by omega,bad⟩
  obtain ⟨da,oa⟩ := unitFacts a au
  obtain ⟨db,ob⟩ := unitFacts b bu
  have m1 := Nat.modEq_digits_sum 9 10 (by decide) a
  have m2 := Nat.modEq_digits_sum 9 10 (by decide) b
  change a%9=digitSum a%9 at m1
  change b%9=digitSum b%9 at m2
  have even9 : 18∣b-a := by omega
  have dz : 0<D := by omega
  have lr : 1≤L := (Nat.le_div_iff_mul_le dz).mpr (by omega)
  have hr : L<10 := (Nat.div_lt_iff_lt_mul dz).mpr (by omega)
  have lb : L*D<b := by
    have e : L*D≤b := Nat.div_mul_le_self _ _
    have d : 10∣L*D := dvd_mul_of_dvd_right dten _
    omega
  have ub : b<(L+1)*D := by simpa only [Nat.mul_comm D] using Nat.lt_mul_div_succ b dz
  by_cases nine : L=9
  · rw [nine] at lb
    exact leadingNineUnits ab ap kt lb (by omega) (by omega) au bu mass
  have l8 : L≤8 := by omega
  by_contra! none
  have same (n : ℕ) (hn : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact none n (Nat.pos_of_ne_zero z) hn
  by_cases one : L=1
  · rw [one] at ub
    change b<2*D at ub
    have anew : D+2≤a := by
      by_contra! bad
      have dd := Nat.mod_eq_zero_of_dvd dten
      have ar : a=D+1 := by omega
      have contra := twoDigitsSeparate (k:=k) dp (ar ▸ ab) ub db
      exact contra (ar ▸ mass)
    have extra := twiceAffordable dz (show D<a by omega) (ab.trans ub)
    obtain ⟨h,hp,low,high⟩ := shortRatio (k:=k) (u:=a) (v:=b) (L:=1)
      ap bp au bu (by omega) anew (by decide) (by decide) (ab.trans ub) ub
      (show 1*D<b by omega) (fun _ => extra.trans_lt ab) (fun n hn => (same n hn).symm)
    norm_num at low high
    by_cases h1 : h=1
    · rw [h1,one_mul] at high
      omega
    · have prod := Nat.mul_le_mul_right a (show 2≤h by omega)
      omega
  · have lower : D+2≤b := by
      have prod := Nat.mul_le_mul_right D (show 2≤L by omega)
      omega
    obtain ⟨h,hp,low,_⟩ := shortRatio (k:=k) (u:=b) (v:=a) (L:=L)
      bp ap bu au (by omega) lower lr l8 ub (ab.trans ub) lb (fun fail => (one fail).elim) same
    have mul : b≤h*b := by simpa using Nat.mul_le_mul_right b hp
    have sq := Nat.pow_le_pow_left (show L+1≤9 by omega) 2
    have close : b<a+81 := by norm_num at sq; omega
    obtain ⟨n,np,ns,sep⟩ := gapList ab da db close even9
    exact sep (same n ns)

end MO94765Work.Breakpoint

namespace MO94765Work.Common
open OMA.S_mo_94765 MO94765Work.Breakpoint

theorem floorSpread (x u D : ℕ) (dp : 0<D) (cap : u≤10*D) :
    x*u/D ≤ (x+1)*u/D ∧ (x+1)*u/D≤x*u/D+10 := by
  have lo : x*u/D≤(x+1)*u/D := Nat.div_le_div_right (Nat.mul_le_mul_right u (Nat.le_succ x))
  have edge := Nat.lt_mul_div_succ (x*u) dp
  have upper : (x+1)*u<(x*u/D+11)*D := by nlinarith only [edge,cap]
  exact ⟨lo,by have := (Nat.div_lt_iff_lt_mul dp).mpr upper; omega⟩

private theorem splitDigit (k v : ℕ) :
    digitSum v = digitSum (v/10^k) + digitSum (v%10^k) := by
  have dp : 0<10^k := by positivity
  have e : v/10^k*10^k+v%10^k=v := by simpa [Nat.mul_comm] using Nat.div_add_mod v (10^k)
  have split := block k (v/10^k) (v%10^k) (Nat.mod_lt _ dp)
  rwa [e] at split

/-- Changing multipliers by a common period of both low blocks changes only
the two high blocks, even if the translated multiplier is smaller. -/
theorem highTotals {k a b x z : ℕ} (ax : x*a%10^k=z*a%10^k) (bx : x*b%10^k=z*b%10^k)
    (xobs : digitSum (x*a)=digitSum (x*b)) (zobs : digitSum (z*a)=digitSum (z*b)) :
    digitSum (x*a/10^k)+digitSum (z*b/10^k)=
    digitSum (z*a/10^k)+digitSum (x*b/10^k) := by
  rw [splitDigit k (x*a),splitDigit k (x*b),ax,bx] at xobs
  rw [splitDigit k (z*a),splitDigit k (z*b)] at zobs
  omega

theorem jumpMatch {A A' B B' p q : ℕ}
    (start : digitSum A+digitSum B'=digitSum A'+digitSum B)
    (finish : digitSum (A+p)+digitSum (B'+q)=digitSum (A'+p)+digitSum (B+q)) :
    jumpSum B q + jumpSum A' p = jumpSum A p + jumpSum B' q := by
  have h1 := travel A p
  have h2 := travel A' p
  have h3 := travel B q
  have h4 := travel B' q
  omega

/-- Shifted windows of width ten each contain at most one multiple of ten.
A shift preserving their residues transports all but one unit of the large
valuation. That first unit in the other window then transports the last unit. -/
theorem recoverSpike {k A A' B B' p q i : ℕ} (large : 2≤k)
    (widthA : p≤10) (widthB : q≤10) (align : A%10=A'%10)
    (index : i<q) (hit : B+i+1=10^k)
    (near : 10∣B'+i+1) (miss : ¬100∣B'+i+1)
    (matchWindows : jumpSum B q + jumpSum A' p = jumpSum A p + jumpSum B' q) :
    ∃ j<p, 10^k∣A+j+1 := by
  have dp : 0<10^k := by positivity
  have atSpike := (Nat.pow_dvd_iff_le_padicValNat (k:=k) (by decide : 10≠1) dp.ne').mp dvd_rfl
  have lo := intervalLower (u:=B) (n:=q) (z:=B+i+1) (by omega) (by omega)
  rw [hit] at lo
  have weak : jumpSum B' q≤1 := by
    apply intervalUpper _ _ _ widthB
    intro j hj
    by_contra! high
    have hi := (Nat.pow_dvd_iff_le_padicValNat (k:=2) (n:=B'+j+1) (by decide : 10≠1) (by omega)).mpr (by omega : 2≤_)
    change 100∣B'+j+1 at hi
    have eq : i=j := by omega
    exact miss (eq ▸ hi)
  have found : ∃ j<p, 10∣A+j+1 := by
    by_contra! absent
    have z : jumpSum A p≤0 := by
      apply intervalUpper _ _ _ widthA
      intro j hj
      rw [padicValNat.eq_zero_of_not_dvd (absent j hj)]
    omega
  obtain ⟨j,jb,jd⟩ := found
  have jd' : 10∣A'+j+1 := by omega
  have unit := (Nat.pow_dvd_iff_le_padicValNat (k:=1) (n:=A'+j+1)
    (by decide : 10≠1) (by omega)).mp (by simpa only [pow_one] using jd')
  have lower := intervalLower (u:=A') (n:=p) (z:=A'+j+1) (by omega) (by omega)
  by_contra! none
  have cap : jumpSum A p≤k-1 := by
    apply intervalUpper _ _ _ widthA
    intro z hz
    have neg := mt (Nat.pow_dvd_iff_le_padicValNat (k:=k) (n:=A+z+1) (by decide : 10≠1) (by omega)).mpr (none z hz)
    omega
  omega

end MO94765Work.Common

namespace MO94765Work.Common
open OMA.S_mo_94765 MO94765Work.Breakpoint

private theorem period (x M u D s : ℕ) (dp : 0<D) (eqn : M*u=s*D) :
    (x+M)*u/D=x*u/D+s ∧ (x+M)*u%D=x*u%D := by
  rw [Nat.add_mul,eqn]
  simp [Nat.add_mul_div_right,dp]

/-- A forward or backward period whose high displacements are multiples of
ten. The low digits agree along each pair of samples by modular periodicity. -/
theorem aligned {k a b x y M A' B' : ℕ} (large : 2≤k) (dp : 0<10^k)
    (div100 : 100∣10^k) (moreA : M*a=(10*A')*10^k) (moreB : M*b=(10*B')*10^k)
    (bLast : ¬10∣B') (side : x+M=y ∨ y+M=x)
    (aWidth : a≤10*10^k) (bWidth : b≤10*10^k)
    (lo : x*b<10^k*10^k) (hi : 10^k*10^k≤(x+1)*b)
    (x0 : digitSum (x*a)=digitSum (x*b))
    (x1 : digitSum ((x+1)*a)=digitSum ((x+1)*b))
    (y0 : digitSum (y*a)=digitSum (y*b))
    (y1 : digitSum ((y+1)*a)=digitSum ((y+1)*b)) :
    10^k*10^k≤(x+1)*a := by
  let D := 10^k
  let A := x*a/D
  let B := x*b/D
  let C := y*a/D
  let E := y*b/D
  let p := (x+1)*a/D-A
  let q := (x+1)*b/D-B
  obtain ⟨amin,amax⟩ := floorSpread x a D dp aWidth
  obtain ⟨bmin,bmax⟩ := floorSpread x b D dp bWidth
  have ar : (x+1)*a/D=A+p := by dsimp [A,p]; omega
  have br : (x+1)*b/D=B+q := by dsimp [B,q]; omega
  have plen : p≤10 := by dsimp [p,A]; omega
  have qlen : q≤10 := by dsimp [q,B]; omega
  have nudge (u s : ℕ) (pos : M*u=s*D) :
      x*u%D=y*u%D ∧ (x+1)*u%D=(y+1)*u%D ∧
      ((x+M=y ∧ y*u/D=x*u/D+s ∧ (y+1)*u/D=(x+1)*u/D+s) ∨
       (y+M=x ∧ x*u/D=y*u/D+s ∧ (x+1)*u/D=(y+1)*u/D+s)) := by
    rcases side with dir|dir
    · have e := period x M u D s dp pos
      have f := period (x+1) M u D s dp pos
      rw [dir] at e
      rw [show x+1+M=y+1 by omega] at f
      exact ⟨e.2.symm,f.2.symm,Or.inl ⟨dir,e.1,f.1⟩⟩
    · have e := period y M u D s dp pos
      have f := period (y+1) M u D s dp pos
      rw [dir] at e
      rw [show y+1+M=x+1 by omega] at f
      exact ⟨e.2,f.2,Or.inr ⟨dir,e.1,f.1⟩⟩
  obtain ⟨a0,a1,ah⟩ := nudge a (10*A') moreA
  obtain ⟨b0,b1,bh⟩ := nudge b (10*B') moreB
  change _ ∨ _ at ah
  have aΔ : (y+1)*a/D=C+p ∧ A%10=C%10 := by
    change (y+1)*a/D=y*a/D+p ∧ (x*a/D)%10=(y*a/D)%10
    change (x+1)*a/D=x*a/D+p at ar
    rcases ah with ⟨_,e,f⟩|⟨_,e,f⟩ <;> omega
  have bΔ : (y+1)*b/D=E+q ∧ (E=B+10*B' ∨ B=E+10*B') := by
    change (y+1)*b/D=y*b/D+q ∧ (y*b/D=x*b/D+10*B' ∨ x*b/D=y*b/D+10*B')
    change (x+1)*b/D=x*b/D+q at br
    rcases bh with ⟨_,e,f⟩|⟨_,e,f⟩ <;> omega
  have first := highTotals a0 b0 x0 y0
  have last := highTotals a1 b1 x1 y1
  change digitSum A+digitSum E=digitSum C+digitSum B at first
  change digitSum ((x+1)*a/D)+digitSum ((y+1)*b/D)=
    digitSum ((y+1)*a/D)+digitSum ((x+1)*b/D) at last
  rw [ar,br,aΔ.1,bΔ.1] at last
  have balance := jumpMatch first last
  have bl : B<D := (Nat.div_lt_iff_lt_mul dp).mpr lo
  have bu : D≤B+q := br ▸ (Nat.le_div_iff_mul_le dp).mpr hi
  let i := D-B-1
  have hit : B+i+1=D := by dsimp [i]; omega
  have ind : i<q := by omega
  change 100∣D at div100
  have nd : 10∣E+i+1 ∧ ¬100∣E+i+1 := by rcases bΔ.2 with h|h <;> omega
  obtain ⟨j,jp,⟨v,hv⟩⟩ := recoverSpike large plen qlen aΔ.2 ind hit nd.1 nd.2 balance
  change A+j+1=D*v at hv
  have vpos : 0<v := by by_contra! zero; simp [show v=0 by omega] at hv
  have positive := Nat.le_mul_of_pos_right D vpos
  have floor : D≤(x+1)*a/D := by omega
  exact (Nat.le_div_iff_mul_le dp).mp floor

end MO94765Work.Common

namespace MO94765Work.Common

/-- At least one of the consecutive period translates has an interval
containing no multiple of ten. All quantities in the finite test are digits. -/
def Menu (g L d : ℕ) : Prop :=
  ∀ f : Fin 10, ∃ s : Fin (g*L), ∀ i : Fin (L+1),
    ((f:ℕ)+(s:ℕ)*d+i.val+1)%10≠0

instance (g L d : ℕ) : Decidable (Menu g L d) := by unfold Menu; infer_instance

private theorem twoTable : ∀ d : Fin 10, d.val%5≠0 →
    (d.val%2=0 → Menu 2 1 d.val) ∧ Menu 2 2 d.val ∧ Menu 2 3 d.val ∧
    Menu 2 4 d.val ∧ Menu 2 5 d.val := by decide +kernel
private theorem fiveTable : ∀ d : Fin 10, d.val%2=1 → Menu 5 1 d.val ∧ Menu 5 2 d.val := by
  decide +kernel

theorem allMenus {g L d : ℕ} (scope :
    (g=2 ∧ d%5≠0 ∧ ((L=1 ∧ d%2=0) ∨ (2≤L ∧ L≤5))) ∨
    (g=5 ∧ d%2=1 ∧ 1≤L ∧ L≤2)) :
    ∀ f : ℕ, ∃ s<g*L, ∀ i<L+1, ¬10∣f+s*d+i+1 := by
  have menu : Menu g L (d%10) := by
    rcases scope with ⟨rfl,h,extra⟩|⟨rfl,h,low,high⟩
    · obtain ⟨one,two,three,four,five⟩ := twoTable ⟨d%10,Nat.mod_lt _ (by decide)⟩ (by change d%10%5≠0; omega)
      rcases extra with ⟨rfl,even⟩|⟨low,high⟩
      · exact one (by change d%10%2=0; omega)
      · have cases : L=2 ∨ L=3 ∨ L=4 ∨ L=5 := by omega
        rcases cases with rfl|rfl|rfl|rfl <;> assumption
    · obtain ⟨one,two⟩ := fiveTable ⟨d%10,Nat.mod_lt _ (by decide)⟩ (by change d%10%2=1; omega)
      have cases : L=1 ∨ L=2 := by omega
      rcases cases with rfl|rfl <;> assumption
  intro f
  obtain ⟨s,h⟩ := menu ⟨f%10,Nat.mod_lt _ (by decide)⟩
  refine ⟨s,s.isLt,?_⟩
  intro i hi bad
  apply h ⟨i,hi⟩
  have eq := Nat.mod_eq_zero_of_dvd bad
  change (f%10+s.val*(d%10)+i+1)%10=0
  simpa only [Nat.add_mod_mod,Nat.mul_mod_mod,Nat.mod_add_mod,
    Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using eq

end MO94765Work.Common

namespace MO94765Work.Common
open OMA.S_mo_94765 MO94765Work.Breakpoint

private theorem actualPeriod {u J D U : ℕ} (dp : 0<D) (eq : J*u=U*D) (w s : ℕ) :
    (w+s*J)*u/D=w*u/D+s*U ∧ (w+s*J)*u%D=w*u%D := by
  have split : (w+s*J)*u=w*u+(s*U)*D := by nlinarith only [congrArg (fun z => s*z) eq]
  rw [split]; simp [Nat.add_mul_div_right,dp]

theorem activeMenu {k g J U V L cap x : ℕ}
    (kp : 0<k) (dp : 0<10^k) (div : 10^k=g*J) (room : L*10^k<cap) (xx : x+1<cap)
    (shortU : g*U≤(L+1)*10^k) (shortV : g*V≤10*10^k)
    (left : x*(g*U)<10^k*10^k) (right : 10^k*10^k≤(x+1)*(g*U))
    (menu : ∀ f : ℕ, ∃ s<g*L, ∀ i<L+1, ¬10∣f+s*U+i+1)
    (same : ∀ n<cap, digitSum (n*(g*U))=digitSum (n*(g*V))) :
    ∃ z : ℕ, x*(g*V)/10^k<z ∧ z≤(x+1)*(g*V)/10^k ∧ 10^k∣z := by
  let D := 10^k
  change 0<D at dp
  let u := g*U
  let v := g*V
  have jp : 0<J := by by_contra! false; rw [show J=0 by omega,Nat.mul_zero] at div; omega
  let w := x%J
  let t := x/J
  have wj : w<J := Nat.mod_lt _ jp
  have base : w+t*J=x := by simpa [w,t,Nat.add_comm,Nat.mul_comm] using Nat.div_add_mod x J
  have allFits (s : ℕ) (hs : s<g*L) : w+s*J+1<cap := by
    have h := Nat.mul_le_mul_right J (show s+1≤g*L by omega)
    have e : g*L*J=L*10^k := by rw [div]; ring
    rw [e,Nat.add_mul,Nat.one_mul] at h; omega
  let BU := w*u/D
  let AV := w*v/D
  let q := (w+1)*u/D-BU
  let p := (w+1)*v/D-AV
  have pi := actualPeriod (u:=u) (J:=J) (D:=D) (U:=U) dp
    (by change J*(g*U)=U*10^k; rw [div]; ring)
  have pj := actualPeriod (u:=v) (J:=J) (D:=D) (U:=V) dp
    (by change J*(g*V)=V*10^k; rw [div]; ring)
  have pp : (w+1)*v/D=AV+p ∧ p≤10 := by
    obtain ⟨o,h⟩ := floorSpread w v D dp shortV
    dsimp [AV,p]; omega
  have qq : (w+1)*u/D=BU+q ∧ q≤L+1 := by
    have o : w*u/D≤(w+1)*u/D := Nat.div_le_div_right (Nat.mul_le_mul_right u (Nat.le_succ w))
    have e := Nat.lt_mul_div_succ (w*u) dp
    have hi : (w+1)*u<(w*u/D+(L+2))*D := by
      change u≤(L+1)*D at shortU; nlinarith only [e,shortU]
    have h := (Nat.div_lt_iff_lt_mul dp).mpr hi
    dsimp [BU,q]; omega
  obtain ⟨s,hs,calm⟩ := menu BU
  let y := w+s*J
  have yy : y+1<cap := allFits s hs
  have get (z : ℕ) : w+1+z*J=w+z*J+1 := by omega
  have u0 := pi w t
  have u1 := pi (w+1) t
  have v0 := pj w t
  have v1 := pj (w+1) t
  rw [base] at u0 v0
  rw [get,base] at u1 v1
  have u0' := pi w s
  have u1' := pi (w+1) s
  have v0' := pj w s
  have v1' := pj (w+1) s
  rw [get] at u1' v1'
  have h0 := highTotals (k:=k) (v0.2.trans v0'.2.symm) (u0.2.trans u0'.2.symm)
    (same x (by omega)).symm (same y (by omega)).symm
  have h1 := highTotals (k:=k) (v1.2.trans v1'.2.symm) (u1.2.trans u1'.2.symm)
    (same (x+1) xx).symm (same (y+1) yy).symm
  change digitSum (x*v/D)+digitSum (y*u/D)=digitSum (y*v/D)+digitSum (x*u/D) at h0
  change digitSum ((x+1)*v/D)+digitSum ((y+1)*u/D)=digitSum ((y+1)*v/D)+digitSum ((x+1)*u/D) at h1
  change y*u/D=BU+s*U ∧ _ at u0'
  change y*v/D=AV+s*V ∧ _ at v0'
  rw [u0.1,u0'.1,v0.1,v0'.1] at h0
  change digitSum (AV+t*V)+digitSum (BU+s*U)=digitSum (AV+s*V)+digitSum (BU+t*U) at h0
  change (y+1)*u/D=(w+1)*u/D+s*U ∧ _ at u1'
  change (y+1)*v/D=(w+1)*v/D+s*V ∧ _ at v1'
  rw [u1.1,u1'.1,v1.1,v1'.1,pp.1,qq.1] at h1
  rw [show AV+p+t*V=AV+t*V+p by omega,show BU+q+s*U=BU+s*U+q by omega,
      show AV+p+s*V=AV+s*V+p by omega,show BU+q+t*U=BU+t*U+q by omega] at h1
  have balance := jumpMatch h0 h1
  have quiet : jumpSum (BU+s*U) q=0 := by
    unfold jumpSum; apply Finset.sum_eq_zero
    intro i hi
    exact padicValNat.eq_zero_of_not_dvd (calm i (by have h := Finset.mem_range.mp hi; omega))
  rw [quiet] at balance
  have low : BU+t*U<D := by
    have : x*u/D<D := (Nat.div_lt_iff_lt_mul dp).mpr left
    rwa [u0.1] at this
  have high : D≤BU+t*U+q := by
    have : D≤(x+1)*u/D := (Nat.le_div_iff_mul_le dp).mpr right
    rw [u1.1,qq.1] at this; omega
  have point := intervalLower low high
  have atD := (Nat.pow_dvd_iff_le_padicValNat (k:=k) (by decide : 10≠1) dp.ne').mp dvd_rfl
  change k≤padicValNat 10 D at atD
  by_contra! absent
  have capped : jumpSum (AV+t*V) p≤k-1 := by
    apply intervalUpper _ _ _ pp.2
    intro j hj
    have inside : x*v/D<AV+t*V+j+1 ∧ AV+t*V+j+1≤(x+1)*v/D := by
      rw [v0.1,v1.1,pp.1]; dsimp [AV]; omega
    have neg := mt (Nat.pow_dvd_iff_le_padicValNat (k:=k) (n:=AV+t*V+j+1)
      (by decide : 10≠1) (Nat.succ_ne_zero _)).mpr (absent _ inside.1 inside.2)
    omega
  have enough : k≤jumpSum (BU+t*U) q := atD.trans point
  omega

end MO94765Work.Common

namespace MO94765Work.Common
open OMA.S_mo_94765 MO94765Work.Breakpoint

def crossing (D u : ℕ) := (D*D-1)/u

theorem crossingSpec {D u : ℕ} (dp : 2≤D) (low : D+2≤u) :
    let x:=crossing D u
    x+1<D ∧ x*u<D*D ∧ D*D≤(x+1)*u := by
  let x:=crossing D u
  have rem := Nat.div_add_mod (D*D-1) u
  have rr := Nat.mod_lt (D*D-1) (show 0<u by omega)
  change u*x+_= _ at rem
  have sq : 0<D*D := Nat.mul_pos (by omega) (by omega)
  have l : u*x<D*D := by omega
  have r : D*D≤(x+1)*u := by rw [Nat.add_mul,one_mul,Nat.mul_comm x u]; omega
  refine ⟨?_,by rwa [Nat.mul_comm],r⟩
  change x+1<D
  by_contra! bad
  have gt := Nat.mul_le_mul low (show D-1≤x by omega)
  have d := congrArg (fun v : ℕ => (D+2)*v) (show D-1+1=D by omega)
  nlinarith only [gt,l,d,dp]

/-- Two simultaneous crossings in one multiplier cell bound the slope error. -/
theorem sharedSlope {D x u v L : ℕ} (dp : 0<D) (up : 0<u) (vp : 0<v)
    (us : u<(L+1)*D) (vs : v<(L+1)*D)
    (l : x*u<D*D) (r : D*D≤(x+1)*u)
    (point : ∃ z : ℕ, x*v/D<z ∧ z≤(x+1)*v/D ∧ D∣z) :
    ∃ h : ℕ, 0<h ∧ h*u<v+(L+1)^2 ∧ v<h*u+(L+1)^2 := by
  obtain ⟨z,below,above,h,eqn⟩ := point
  have hp : 0<h := by
    by_contra! hz
    rw [show h=0 by omega,Nat.mul_zero] at eqn
    rw [eqn] at below
    exact Nat.not_lt_zero _ below
  have loA := (Nat.div_lt_iff_lt_mul dp).mp below
  have hiA := (Nat.le_div_iff_mul_le dp).mp above
  have prod := (Nat.mul_lt_mul_of_pos_left vs up).trans (Nat.mul_lt_mul_of_pos_right us
      (show 0<(L+1)*D by positivity))
  have L1 := Nat.mul_lt_mul_of_pos_right l vp
  have R1 := Nat.mul_le_mul_right v r
  have L2 := Nat.mul_lt_mul_of_pos_right loA up
  have R2 := Nat.mul_le_mul_right u hiA
  have replace := congrArg (fun y : ℕ => y*D*u) eqn
  refine ⟨h,hp,?_,?_⟩ <;> apply Nat.lt_of_mul_lt_mul_left (a:=D*D) <;>
    nlinarith only [replace,L1,R1,L2,R2,prod]

theorem menuSlope {k g J U V L budget : ℕ}
    (kp : 0<k) (dp : 2≤10^k) (div : 10^k=g*J)
    (floor : 10^k+2≤g*U) (vp : 0<g*V) (room : L*10^k<budget)
    (large : 10^k<budget) (shortU : g*U<(L+1)*10^k) (shortV : g*V<(L+1)*10^k)
    (width : g*V≤10*10^k)
    (menu : ∀ f : ℕ, ∃ s<g*L, ∀ i<L+1, ¬10∣f+s*U+i+1)
    (same : ∀ n<budget, digitSum (n*(g*U))=digitSum (n*(g*V))) :
    ∃ h : ℕ, 0<h ∧ h*(g*U)<g*V+(L+1)^2 ∧ g*V<h*(g*U)+(L+1)^2 := by
  obtain ⟨xs,lo,hi⟩ := crossingSpec dp floor
  let x:=crossing (10^k) (g*U)
  have dz : 0<10^k := by positivity
  exact sharedSlope dz (by omega) vp shortU shortV lo hi
    (activeMenu kp dz div room (xs.trans large) shortU.le width lo hi menu same)

/-- A ten-period forward translation isolates the anchor when the leading
digit allows this observation. -/
theorem largeShared {k g J A B a b : ℕ} (kp : 2≤k) (dp : 2≤10^k)
    (div : 10^k=g*J) (ea : a=g*A) (eb : b=g*B) (clean : ¬10∣B)
    (floor : 10^k+2≤b) (ab : a<b) (upper : b<10*10^k) (room : 10^k+10*J≤b)
    (same : ∀ n<b, digitSum (n*a)=digitSum (n*b)) : b<a+100 := by
  let D:=10^k
  let x:=crossing D b
  obtain ⟨xs,lo,hi⟩ := crossingSpec dp floor
  change x+1<D at xs
  change x*b<D*D at lo
  change D*D≤(x+1)*b at hi
  let M:=10*J
  have fit : x+M+1<b := by change D+M≤b at room; omega
  have shiftA : M*a=10*A*D := by change 10*J*a=10*A*10^k; rw [ea,div]; ring
  have shiftB : M*b=10*B*D := by change 10*J*b=10*B*10^k; rw [eb,div]; ring
  have div100 : 100∣10^k := pow_dvd_pow 10 kp
  have other := aligned kp (by positivity) div100 shiftA shiftB clean (Or.inl rfl)
    (show a≤10*D by omega) upper.le lo hi (same x (by omega)) (same (x+1) (by omega))
    (same (x+M) (by omega)) (same (x+M+1) fit)
  change D*D≤(x+1)*a at other
  change b<10*D at upper
  have wide : D<10*(x+1) := by
    have e := Nat.mul_lt_mul_of_pos_right upper (Nat.zero_lt_succ x)
    have z : D*D<(10*(x+1))*D := by nlinarith only [hi,e]
    exact lt_of_mul_lt_mul_right' z
  by_contra! far
  have debt:= Nat.mul_le_mul_left (x+1) (show a+100≤b by omega)
  nlinarith only [lo,other,wide,upper,debt]

end MO94765Work.Common

namespace MO94765Work.Common
open OMA.S_mo_94765 MO94765Work.Breakpoint

/-- When both halves are decimal units, the predecessor corrections for
reflected products coincide. In a width-two anchor cell each entry is within
one of the decimal power, whereas the raw even anchor has final digit
2, 4, 6 or 8. The reflected cell therefore has zero valuation mass. -/
theorem reflectedHalves {k a b A B : ℕ} (kp : 0<k) (dp : 2≤10^k)
    (floor : 10^k+2≤b) (ab : a<b) (ap : 0<a) (width : b<2*10^k)
    (ea : a=2*A) (eb : b=2*B) (au : Nat.Coprime 10 A) (bu : Nat.Coprime 10 B)
    (last : b%10≠0) (same : ∀ n<b, digitSum (n*a)=digitSum (n*b)) :
    b<a+4 := by
  let D:=10^k
  let x:=crossing D b
  let F:=cellStart D x a
  let G:=cellStart D x b
  let p:=cellSize D x a
  let q:=cellSize D x b
  have dz : 0<D := by dsimp [D]; positivity
  have de : 10∣D := by simpa only [pow_one] using pow_dvd_pow 10 kp
  obtain ⟨xs,lo,hi⟩ := crossingSpec dp floor
  change x+1<D at xs
  change x*b<D*D at lo
  change D*D≤(x+1)*b at hi
  change b<2*D at width
  change D+2≤b at floor
  have apEnd : (x+1)*a/D=F+p := cellEnd
  have bpEnd : (x+1)*b/D=G+q := cellEnd
  have qsz : q≤2 := cellSpan dz width.le
  have psz : p≤2 := cellSpan dz (ab.trans width).le
  have below : G<D := (Nat.div_lt_iff_lt_mul dz).mpr lo
  have above : D≤G+q := bpEnd ▸ (Nat.le_div_iff_mul_le dz).mpr hi
  have after : G+q<b := by
    rw [←bpEnd]
    apply (Nat.div_lt_iff_lt_mul dz).mpr
    simpa only [Nat.mul_comm b D] using Nat.mul_lt_mul_of_pos_right xs (show 0<b by omega)
  have matchVal (n : ℕ) (pos : 0<n) : padicValNat 10 (n*a)=padicValNat 10 (n*b) := by
    rw [ea,eb,←Nat.mul_assoc,←Nat.mul_assoc,unitProductVal (Nat.mul_pos pos (by decide)) au,
      unitProductVal (Nat.mul_pos pos (by decide)) bu]
  have V := reflectedTotalsAny (k:=k) (t:=1) (x:=x) (A:=F) (B:=G) (p:=p) (q:=q) ap
    (show 0<b by omega) (by simpa only [one_mul] using xs) rfl apEnd rfl bpEnd
    (same x (by omega)) (same (x+1) (by omega))
    (same _ (by change 1*D-x<b; omega)) (same _ (by change 1*D-(x+1)<b; omega))
  simp only [one_mul] at V
  change jumpSum G q + jumpSum (a-(F+p)-1) p + padicValNat 10 ((D-(x+1))*b) + padicValNat 10 ((D-x)*a) =
    jumpSum F p + jumpSum (b-(G+q)-1) q + padicValNat 10 ((D-(x+1))*a) + padicValNat 10 ((D-x)*b) at V
  rw [matchVal _ (show 0<D-x by omega), matchVal _ (show 0<D-(x+1) by omega)] at V
  have calm : jumpSum (b-(G+q)-1) q=0 := by
    apply Finset.sum_eq_zero
    intro i ih
    have il:= Finset.mem_range.mp ih
    apply padicValNat.eq_zero_of_not_dvd
    intro dv
    omega
  have dmass : k≤padicValNat 10 D := (Nat.pow_dvd_iff_le_padicValNat (by decide : 10≠1) dz.ne').mp dvd_rfl
  have lb := dmass.trans (intervalLower below above)
  have full : k≤jumpSum F p := by omega
  have point : ∃ z, x*a/D<z ∧ z≤(x+1)*a/D ∧ D∣z := by
    by_contra! absent
    have weak := intervalUpper F p (k-1) (by omega) (fun i si => by
      have nd := absent (F+i+1) (show F<F+i+1 by omega) (show F+i+1≤(x+1)*a/D by omega)
      have neg := mt (Nat.pow_dvd_iff_le_padicValNat (p:=10) (k:=k)
        (by decide) (show F+i+1≠0 from Nat.succ_ne_zero _)).mpr nd
      omega)
    omega
  obtain ⟨h,hp,hb,_⟩ := sharedSlope (L:=1) dz (show 0<b by omega) ap width (ab.trans width) lo hi point
  have bb:=Nat.mul_le_mul_right b hp
  norm_num at hb bb
  omega

end MO94765Work.Common

namespace MO94765Work.Common
open OMA.S_mo_94765

private theorem smallGaps {a b : ℕ} (ab : a<b) (da : a%10≠0) (db : b%10≠0)
    (short : b<a+100) (even9 : 18∣b-a) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  have d : b=a+18 ∨ b=a+36 ∨ b=a+54 ∨ b=a+72 ∨ b=a+90 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G18.gap a da db
    exact ⟨n,np,ns,sep⟩
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G36.gap a da db
    exact ⟨n,np,ns,sep⟩
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G54.gap a da db
    exact ⟨n,np,ns,sep⟩
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G72.gap a da db
    exact ⟨n,np,ns,sep⟩
  · obtain ⟨n,np,ns,_,sep⟩ := MO94765Work.GapMenu.G90.gap a da db
    exact ⟨n,np,ns,sep⟩

private theorem decimalUnit (u : ℕ) (odd : u%2=1) (five : u%5≠0) : Nat.Coprime 10 u := by
  change Nat.gcd 10 u=1
  rw [Nat.gcd_rec]
  have cases : u%10=1 ∨ u%10=3 ∨ u%10=7 ∨ u%10=9 := by omega
  rcases cases with h|h|h|h <;> rw [h] <;> decide

/-- All eligible pairs with the same nontrivial decimal factor are separated
within the original multiplier range. -/
theorem sharedBranch {k a b : ℕ} (lo : 10^k≤a) (ab : a<b) (hi : b<10^k*10)
    (large : 10000<b) (da : a%10≠0) (db : b%10≠0) (mass : digitSum a=digitSum b)
    (common : (2∣a ∧ 2∣b) ∨ (5∣a ∧ 5∣b)) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  let D:=10^k
  let L:=b/D
  change D≤a at lo
  change b<D*10 at hi
  have dp : 2≤D := by omega
  have dz : 0<D := by omega
  have kt : 2≤k := by
    by_contra! h
    have small:=Nat.pow_le_pow_right (by decide : 0<10) (show k≤1 by omega)
    change D≤10 at small
    omega
  have dten : 10∣D := by simpa only [pow_one] using pow_dvd_pow 10 (show 1≤k by omega)
  have m1:= Nat.modEq_nine_digits_sum a
  have m2:= Nat.modEq_nine_digits_sum b
  change a%9=digitSum a%9 at m1
  change b%9=digitSum b%9 at m2
  have even9 : 18∣b-a := by rcases common with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have lr : 1≤L := (Nat.le_div_iff_mul_le dz).mpr (by omega)
  have hr : L<10 := (Nat.div_lt_iff_lt_mul dz).mpr (by omega)
  have lb : L*D<b := by
    have e : L*D≤b := Nat.div_mul_le_self _ _
    have d : 10∣L*D := dvd_mul_of_dvd_right dten _
    omega
  have ub : b<(L+1)*D := by simpa only [Nat.mul_comm D] using Nat.lt_mul_div_succ b dz
  by_contra! none
  have same (n : ℕ) (hn : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact none n (Nat.pos_of_ne_zero z) hn
  have doneGap (short : b<a+100) : False := by
    obtain ⟨n,np,ns,sep⟩ := smallGaps ab da db short even9
    exact sep (same n ns)
  have upper : b<10*D := by omega
  have anchor (g J A B : ℕ) (div : D=g*J) (ea : a=g*A) (eb : b=g*B)
      (menu : ∀ f : ℕ, ∃ s<g*L, ∀ i<L+1, ¬10∣f+s*B+i+1) : False := by
    have flat (n : ℕ) (hn : n<b) : digitSum (n*(g*B))=digitSum (n*(g*A)) := by rw [←ea,←eb]; exact (same n hn).symm
    have ap : 0<g*A := by rw [←ea]; omega
    have floor : D+2≤g*B := by rw [←eb]; omega
    obtain ⟨h,hp,le,_⟩ := menuSlope (k:=k) (by omega) dp div floor ap lb
      (by omega : D<b) (eb ▸ ub) (ea ▸ (ab.trans ub)) (ea ▸ (ab.trans upper).le) menu flat
    rw [←eb,←ea] at le
    have hb : b≤h*b := by simpa using Nat.mul_le_mul_right b hp
    have sq:=Nat.pow_le_pow_left (show L+1≤10 by omega) 2
    norm_num at sq
    exact doneGap (by omega)
  rcases common with ⟨⟨A,ea⟩,⟨B,eb⟩⟩|⟨⟨A,ea⟩,⟨B,eb⟩⟩
  · obtain ⟨J,jd⟩ := (Dvd.dvd.trans (by decide : 2∣10) dten)
    have sn : B%5≠0 := by omega
    have an : A%5≠0 := by omega
    by_cases big : 6≤L
    · have sz:=Nat.mul_le_mul_right D big
      exact doneGap (largeShared kt dp jd ea eb (by omega) (by omega) ab upper (by omega) same)
    by_cases ordinary : 2≤L ∨ B%2=0
    · apply anchor 2 J A B jd ea eb
      exact allMenus (Or.inl ⟨rfl,sn,by omega⟩)
    have one : L=1 := by omega
    rw [one] at ub lb
    change b<2*D at ub
    change 1*D<b at lb
    by_cases alternate : A%2=0
    · have floor : D+2≤2*A := by omega
      have flat (n : ℕ) (hn : n<b) : digitSum (n*(2*A))=digitSum (n*(2*B)) := by rw [←ea,←eb]; exact same n hn
      obtain ⟨h,hp,short,short'⟩ := menuSlope (k:=k) (g:=2) (L:=1) (by omega) dp jd floor
        (show 0<2*B by omega) lb (by omega : D<b) (ea ▸ (ab.trans ub)) (eb ▸ ub)
        (eb ▸ upper.le) (allMenus (Or.inl ⟨rfl,an,Or.inl ⟨rfl,alternate⟩⟩)) flat
      norm_num at short short'
      by_cases h1 : h=1
      · rw [h1,one_mul] at short'
        exact doneGap (by omega)
      · have prod:=Nat.mul_le_mul_right (2*A) (show 2≤h by omega)
        omega
    · exact doneGap ((reflectedHalves (by omega) dp (by omega) ab (by omega) ub ea eb
        (decimalUnit A (by omega) an) (decimalUnit B (by omega) sn) db same).trans_le (by omega))
  · obtain ⟨J,jd⟩ := (Dvd.dvd.trans (by decide : 5∣10) dten)
    have odd : B%2=1 := by omega
    by_cases big : 3≤L
    · have sz:=Nat.mul_le_mul_right D big
      exact doneGap (largeShared kt dp jd ea eb (by omega) (by omega) ab upper (by omega) same)
    · apply anchor 5 J A B jd ea eb
      exact allMenus (Or.inr ⟨rfl,odd,lr,by omega⟩)

end MO94765Work.Common

namespace MO94765Work.Bounded
open OMA.S_mo_94765

/-- A bounded fast path with the original digit sum as its fallback. -/
def digits : ℕ → ℕ → ℕ
  | 0,x => if x<10 then x else digitSum x
  | k+1,x => if x<10 then x else digits k (x/10)+x%10

theorem digitsCorrect (k x : ℕ) : digits k x = digitSum x := by
  have one (d : ℕ) (h : d<10) : digitSum d=d := by
    by_cases z : d=0
    · simp [z,digitSum]
    · simp [digitSum,Nat.digits_of_lt 10 d z h]
  induction k generalizing x with
  | zero => unfold digits; split <;> simp_all
  | succ k ih =>
    rw [digits]
    split
    · first | exact (one _ (by assumption)).symm
    · rw [ih]
      have sm : x%10<10 := Nat.mod_lt _ (by decide)
      have d := block 1 (x/10) (x%10) (by simpa only [pow_one] using sm)
      rw [pow_one,show x/10*10+x%10=x by omega,one _ sm] at d
      exact d.symm

structure Program where
  leafCut : ℕ
  test : ℕ → ℕ
  exempt : ℕ → ℕ
  child : ℕ → ℕ → ℕ

def accepts (p : Program) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | fuel+1,id,x =>
    if id≤p.leafCut then id==x
    else
      let n := p.test id
      decide (0<n ∧ (n<x ∨ x=p.exempt id)) &&
        accepts p fuel (p.child id (digits 8 (n*x))) x

/-- If two distinct numbers reach their own validated leaves, the first test
where their paths diverge uses an admissible multiplier. -/
theorem separates (p : Program) (fuel id a b : ℕ) (ab : a<b)
    (aOK : accepts p fuel id a = true) (bOK : accepts p fuel id b = true) :
    ∃ n, 0<n ∧ n<b ∧ digitSum (n*a) ≠ digitSum (n*b) := by
  induction fuel generalizing id with
  | zero => simp [accepts] at aOK
  | succ fuel ih =>
    by_cases leaf : id≤p.leafCut
    · simp [accepts,leaf] at aOK bOK
      omega
    · simp only [accepts,if_neg leaf,Bool.and_eq_true,decide_eq_true_eq] at aOK bOK
      let n := p.test id
      have bound : n<b := by
        change (0<n ∧ (n<a ∨ a=p.exempt id)) ∧ _ at aOK
        change (0<n ∧ (n<b ∨ b=p.exempt id)) ∧ _ at bOK
        rcases aOK.1.2 with h|h <;> rcases bOK.1.2 with l|l <;> omega
      by_cases equal : digitSum (n*a)=digitSum (n*b)
      · have same : digits 8 (p.test id*a)=digits 8 (p.test id*b) := by
          simpa only [digitsCorrect] using equal
        exact ih _ (same ▸ aOK.2) bOK.2
      · exact ⟨n,bOK.1.1,bound,equal⟩

def getWord (pages : Array ℕ) (width pos : ℕ) : ℕ :=
  (pages[pos/64]?.getD 0 >>> (width*(pos%64))) % (2^width)

end MO94765Work.Bounded

namespace MO94765Work.Bounded
open OMA.S_mo_94765

private def tests (pos : ℕ) : ℕ := ((if pos < 4096 then (if pos < 2048 then (if pos < 1024 then 0x740905c09018130cc1909c0b0b00d048550842b0241b124cf00c070200901009018060400d0180d024110440d04c040200d034090240d0201705c080240401807010070340602406018070101701c0d01c0b04c0b04c1501c0e0181302c0c0740c09c0602c0b0600d02c1707407038060301905c0b0180e02c0e03c0d04006060060102101c0c0340f0300402c060240d01c1104409034210181704004018070240e0240d03833044070240d0940b0241705c2702c130240d0403f0a471010070180401c1104c08074200241305811074080541d010070200c06c090e408020070340f0543e0a80900c1f034090200d02407024040180204405034060080c0340d038050140405c0d008090080d024170241008817014040400602411038020081301c0602407034070400d05c1105c0401c0d01809034220342b0140d04c110100900810014070d0050441d01c1b081010140201402010070300c0200904408018090240d014070340801c10084170200502c231940904c1d0cc2b15593018070240803004020040240d014380341302c0b0340b0401302c0b0341607415074180140d0541d0100904c160140d04417048250542701011010080140d04c1707405024110d40b03447214040140703811024090381d0740501c0804c090340902c3b03425030090342a09c150a80b038090e40d0b00802407048080ec08034190c418040650cce001c110840c034520100901c080240201409044030380604c0900c1d00c1d01403030090340f0240d0240802408030090340c0d0090d00202403014030341f03031014030580d00c050341703811024090382203422018130600e0e4020340202c6500c0d0442b00c1305c08014080340904007034070240d13c0801c0d04c170080d08407084060240d0441709c070442c01c0e0641701c090240d04c1205c0d0fc0604c020140901c0802c0d094355441d194fe0182504c1301c08024130581d0741604427024250a80b0240d020170740d0447d040150ec020840c05c2523c0d0743304c651dc0800807024190ec1000c02008050341105c0402413010090441d05c0402413088442b404024130342206007024030141d030040340c03811034030100907c0d0300d0ac21024210140900c21024310201c0240204c1100813018040240305c0d04c02058030d81d0140305c04044090142700c0300807030050380d19c15204c9010090382705c2c0080c0ec110ec020141d0cc07044340341709c2a1f59200c11124070240200c13018090645401404074394840d00c05010020100900c0303808034080140c0200d03831030360140c00c0d038100200d0440c1500500c020140802413040030342b0241c08435024070341d034110840f10c210201d0201609c070d003014090180e024180642c074190742b0b019218090701305c171140d0886753806044131ac9500c0501c080c4330441729ccb014030100e08409024050400d03840034350140d04410034350141308408034270342b010080301319809060310141d0740d014110d8160c40500807084433f4060642c3ed9401c130741d0bc130cc45014172a4cb008050240200c0904c1d0581d0584f0100e0440902408034130d409060100ec27034270340e114310342b01c1d0ccd17d4020240e1780c0d8667e00200c090101309c0d09c180140e0ec310100e014131a0050344f03435115f70140402016074ca40c0301005024130ec3106059038680200d09c6754c040241318c180eccc7f40504c6d else 0x1c0201802024070680b0341502c090640201c020240602c0601c0b034100440d0140600805024070401c02c0d01c1b05c0501c050240b02c180640c0140b03825074070242c0942701c170241705c090340203c0507402014070140e01c1502c1004c1d02c0b0140e014100442101c0502c0d0080201c1302c2b0343004024054172ac0b0140f008070141301c070cc020180501c0d0440905c0501c1b014090441301c0b0940f06c0602c1107c7f04c1500c070180902c0202c050080b01413030050240d02c10024060140c03c0b0340b01c090381506c020140b084070240c0240b07c0501c0b0340e0a82002c0702c0d0240d0241005c0b0400d0540e054120e40c0cc0501c02014060180304c04014040240202c13014090100801c0d01c0d02409014050100d0100d0100402009048150181803c0603c0605404024040180601c090200d0100804c0902010010090140d0100501009014080140802407058080200d0a40409806024060240c034050441901405034110381801408018080301c0440e018080140d01c0702406010060200e034080440602c070200b044170201705c040180d01c0801c0602c080440b0200d0480805c0b0202109804034220140402004008100600902c200300706c0602c1104413008050080401c0802c0602c0b03c09018070240901c0b01c04020090200d0080705c09010060303301c060301802c090741b020200241b020090242502c0d0bc2c0181c090fd01c0c010060240f0100802404020020441704c0402c0204c0c02c0e0180602c0c0341a02c150580b058130101b0541d018330340b0a825008020180b0100c0340c04413010110340b05c0802c0b030150201b010270402f04c1b0080401806024040200b0240805c0d044020840d020080240f080170440805c1d0080904c17020100fc130540b084020240c0200b010080340b0200c054040cc1f010040342c044080240e0e80f0ac0c0380b0641d0401d0a413194150e4c902c02040080240b02c0601009010020181001007044090240301c0c034100100901c0800c040200b0141501c050240702c1102c1705c1114c150ac06020050380b02c190880d088090142c09c080141301c130240d0140903417034260140704809024130441d010330180501c0406c1f02c0f19407044130101110c2129c290fd910100401c0901809014030340904004010130200901003020090340b02c090300f0240b0100c0381004c1506c1b020090341300c090100508005014040100306c16014040300d0441500c0c0240d0340f0302a06c0500c1f0340601004018080200b0240d018040100b0380c02409018090240b030170440b030110101a02c1504c130240904c040240d07c0b04c0d02c0f02004018090100902c21034090240b0240f0740602c0302009034100240901009020200740d0340900c15074040200c0240d0240d020170441d0400d0ac09010030301c02c120341802c08038180300b0801d0342a010030200c03c030bc0d02c03038350943602c2c0540306c3307ce302c0604c0800c09014080340d05c0805c05034040340805c030140902c3302c090100d03429020050240402c050140304c0d01c070200402009008070240b02c07024090240b010080100d03c0d02c0200c0703409024070bc080980600c09010090200e030220941d02c1d0302201c0d0940d0b0080240b1280c0d40706c333f00201c1600c1f034090180d020090180c00c0d02403030080400400c0b0546500c0804c17) else (if pos < 3072 then 0x140d03c0b0381300c0200c050240d0200c0300c02c0d0240c05c0b0240e0200c0200b0380b0401502c10020180200c014090300b0200b044080340803411074090701b024030140c00c0f0380f0340b0541b00c0502c0d0140302c0c07c08014030140b0380b0080500c0b034080300802c0500c0b0200903c03024080240b00c050340b00c0201c110200901c0d02009084050200902c090242b02047014070240b020080240b0240d02c110300b05c0d04c2002c0b04c150300b038080240b0300b05c090200b034070340b0300e034090240702c070300d0300d02c1102c130541703c0b054070200502c090301b0140202c110140d07c05024050302502005070090140f0340502c290b80b03c240241b05c0204005054250741a20c0b0241302c1a024130140d05405020050100701c0b04c0b10c0700c090200b0440b0200c0300900c0e02c020240b05c0c04c0c008090200f054090200802c0d0080b02c0b0441d0540202009044020241b06c0702c090240d00c0d0300e02c0f02c10024110540d07c0302c0702c090300d0540d02404008070340800c0d01c1800c0d0a81b0200f01c020340b0100d02c0e06c0b0740201c030100500c1902c020180703008008070200701006020090100902c040180b044080300802406018070100d02c080080b034090100b0300b02c0202c070300801c080200402c090240802c070180b0240d020090100900c1b0080900c0802c040181b00c0802c0c0182a00c040240b020040200b0741c038210800802c1c034240100b088060680200c0900c0d098060600400c09024070200b0180202c1102c080180201c0602c07030070200601c08044090340b0180d008080080902009018090300d02c020340d02c0902c0c02c0d018020200902c1001c0902c030240701c0d01c07008070240b00c0304c110540b040130200902c0902c0800c090240902c0b030080240e034090340b03011030030440b0341005c0905c0802c130480b0340c02c0d0541f04817024070300d00c0d01c0d0440f02c160440e03c0b04c0d05407040080200b0340c02c0302c0d0340b03017020030380200c0d0080b038080241001c1202013054150242201c0e0302c0540b01c090200701c08038070600903802064080240201c0802408024100440d0300f0340b02c150601b02c0b07c080241702c090240706c110202a04c080740b01c0c01c1b0340702c0806c210401105c130200b02c1b01c11038110401f0547502c100440b01c0c00c0207c0b02c0d01c1705c030240801c0b018070341101807034080380b02c100540e07c2902c070180903408008090982b0181300c0301c17054070f4030240d02c0b040020240b1340601c0b0241001c0b04c1501c090341b03c29010070240900c03008090140701c0d0180501c0e014060180501c0801805018080400702c06034060180801c080240202c11040170140b0300702c1b080020140702c1101c220140705806020060200706c0201406024020180501c070180c0080701c0802c0801405034080080d01407020020300b0080e034110080c02c07070020440d03c11058180380b0481501c1801c0d008050180202c05020020180b0300c0080c0340b0180c0340f0181102c150600806c0b0200d018080140b02c0d0080b020080142c014050180601c070200b00c050340b02009008070441702c5b0180503c070340b0fc0504c290140804c02014060540202406098050181505c030300b0140b05c0205c0d0440902411 else 0x6802024050200d01c080700707c0501c0d01c1c0202401407020090300d020090240b02c0c0300902c1501c0901c1002c0d0200701c0b0541203c130341a0340f0440e00c05008070242901c0c008070240b0341106c08034070440901c090080501c080ac090700901c0801c0802c0d0300e04c0b040080541d02c0b02035034070540e01c0702c070140702c0802c070300d0200d00c020240502406018100200702c07020090180f0400601c0702c0601811020080400700805020060080901c0b0341b0241101c0b0440900810080020441502c0901c060180d0081f04c0b0180201c0b04409008020180c0240d008100200b02c0d03408038080180c0240c02c0902c0b0440e0400d0540f034020240203c02040110080b054050200701809018070240d02c0b0600701c0902c0b0300b03818054190340e0340e02c020400c0440b02c0d04407038090300601c09040150380c048060240c0081504406038130380705c070300d038060300e03c0701809030100580903009054170681903018064060180d024090240d0080c0540f02c0e00806018100200201c0604c0d05411034120180d01c0c0440d01c02020060540601c0c0200e0240c0340e0440c01c1301809020070200f01c0c0340201c0d0300c03402030100341302011008070540d05c0801c150080805c16060330dc0c01c15024070340c020110380c034190381102007020070180200c0800c0201c0402c05020030300902405020090240302c040100d0240c0100802c080240303c0b014080240504011024070440d02009034080840400c090141001c050140c020070340802409014030200b068070200302c0e034030200b0240b034030240e020050140b01c0e02c0701c080300b014070200c0200b0380b0200d01c0c02c0f02c1c05c0c03c0b0340b04c070440e0380b0ac0b01407020130340702c0b03009030080240b0240e01c0902c0d020100200902c0b02425024110300d0540803824070070680706c0302402064080101b0140401c0b0440b01c0401008008040140201c0502c040440b0ec0502c040140701c0b020070240d0200c0200502c6a01c040080501c02008040200b020080080302403010070381102c0c02c030100b0100703403024070080b0382a01c0b02c1001002024070081102c0c0080b0400707c0300807010030340e01405008070240b038090440802c0c01c0b038080540d0d8090200f0400e02c07034080240702c0c02c100080902c0b01c050240502c020140700c080241002c090241101c0301c090d4030080b054070340c0200500c0702002014110140701c090340d0140b0380200c0502c02034170080801c050140d01c1202c0d0200300c0301c0d0380702c1d0141101c0d0200301c0802c070140b024100200d05407008050200c02c030240b04c05020030140209413030050200902c0c02c0901002014090200302403024070200502c1800c020340b008070200b024050242500c050240901c0701405008070201801c0802c090440b0240d0242302c150301519c030080802c0502c0702c0c034030540301406008040140304c0802c0b0200705c070240b0240d02c03024070240c01c1101c050200d02c050240801c0e00c0302005014030740402c040240502c0401c090240401c0d0240b0200402007024070340901c080240400c0902c0702c0901c0701c0b0081100c080340502016008080080c0200502008020030140900c0b0140b0300b034130080502c030300302009)) else (if pos < 6144 then (if pos < 5120 then 0x100c02403020040100903009024100440f010080200e0300e04c050180200c030100b0200c00c0202c0400c03008070300702c020300400c04034070540e090040241c0701a0540c00c0404c0e06c0c01c020100c040070240d04412020100340e0600c0440400c070100805c0e0200401c0f0341200c0402407020070100300809034080240c0340d0201a00c1600c0402009030090200900c04020090240802417024020300900809024020080800804008030100702009020090201001c070240402c0d04411010070200b02010044110300d0540902008044070680901c2901c0b01c080100d02c0902c0402c0c04c150100c0300d03815034080100c0240902c0c0240d02c1b0240b0240d0100400c0900c090340900c090200402c0f00808024040380700c080300b02c060240903408030090340600c0800c090240c0240b0a40e0480d02c1102c0900c0d03c110541b020030240302c060340602c0900c090440d018060340d02c060180e02c1102409030090380900c0601c060300302c0c018070200701c060300b0200b02006020060380c02c100540d0341f0441303407018030200803403038030201502c0300c0d0200b0180301c0b0340403811030060100705c090381500c040440902006018110100e0340c01c0e040080240d010070180401c090200702009034070300402004030080300f01c130200f01c0401c0301009024080180c01c0401806020100641701c0d0341301c090440c024060241302004018070540c0240e040040240e04011024040340c0100f0100703407018070300c0340e024070241100c020200501c090100703c0b01c050400902c13010050100b034020100b0300402c39010020180201c0d0141a0100801007010050201a024080300202c11020090140503c1102c0d054160240502c05008040240202409010040200b0340c0400b0240d0240b024080240b024040241f0a40b044150380c054020241803009024090300d038130140c0380f03405014020240d024020201104009044080240903408008020140b044210140f0200206c0e02c0b0540906808024080140b0540506c0c06c170081102408008020240e0080702009014090240b04405020040100402009010050200d0201b02c0402c080140b0301005407014080340901011010050100b0341002008010080240c02c0d02c0e0200d0440b020090200d034090100502c080140800809020050700702c070100b0180d02c0f024090140b0300401806010060240b02c0c0240b034130381102c100541702c050240b0300602404014070240607007018090240d02c0d010090400e054090300d044170ac0c0240e0180d0100902c0d05409038090100c0140401c0802405020050240b04c0d034090340e07411014050200b04009020060340902c070240702c190200d01006014070340501c0d01404020080100701c0402410020090380f0540404413034040100d0200e024060200501c07024050100e0100b01c09024040140b0340b01c0702c0d0140e02405054040140901c080240b038090341501c1d034070241a0401802419038190340b01c0b0240b02c0801c0702c0d0140704c11054090140d0440704c07024050340d0140903c0400c070080202c0e02409014060300600809014080240d02c0c01402024070240b0180901c070200600c0702c060140b00c070340e020030200300c0500c0b0080d00c0201407020080240d01c0f02c0b04013024050140802c1102405020070341b else 0x240d02409040030240501c0d01c080200d030070140903009008030140500c0b00c0201c0b034020301201c07020030400201c0700c0e014020140f030050340802c0c00c0b01c05008030140501c03014080080301c0c00c0501c0b0140200c030140d024080140b008030140e0200905c0501c1107c0800c070180701c11014020240902407014050340201402014070140603c0d0140600c020240200c0500c050340501c150340d0401905c020340503402018030081d0340705410014080440d0080700c0800807038020140300c02024050200d0200201c050180903c110141001c07024060340802c080240d02c1502c06038150380b03c10040110180801c0b02c070080501c06018080240d0440d01c0803408020050180d02407018070200901c060440d034150340b0180803811018080180d0340e01c0802c0d038110382a0340f05403014080380402402040080440b0300d010060140b01c0902c080240701c04018040142902c0401c2202c180140802402020090080b0200902c0503805008050240c02c0b0080c024090140c01c09030070240d0200901c05024070300d0200701c0d03c0e0340f02c110642300808068070340b01c0c0200b02c0c0440d02c150300e0342b02408044110300203409020070300d03c0e0080801c0c01c0d024080200501c04030070240402c09024020140b01c020100b0140c01c0d0140702c0c0080b0400701c0d01409008040100200802024070140801c0402406018090080600809008070180b030090100602c0c01c060341505c040240d030090300b038100240b0341504c1d01809008100100d01c0b0100e01c0402c0c02c0201c0d0300701c020100901c0901c0702c040240d02c0e010090480b0400c0340d0380b0540b0180401c020640403813034060400e080070440400802020060200d018040080900809008090340403004024100440f020080380c04c0e018040240e0240800802074080400403c110340c0340903811010090100d0100d008060240401c0906c04010110340c0180d04408010060301503c0603c150100c038060100c030080400d0380403809024080080306408040110100901810010050200800c0c034070140801c0802c030100400c03010080240b030070300b0140902c0b01c0901c0c03808068070140d02c07010050680b02411044090340702004014040140e0100b010080600502c1502c090141a0100403c090140501c050100701c040201a01009044090100701404014070300803c1105c1101c070200c01c1001c0b01c290300b0141005c040140702c15044050381607c110580c0380704807014030140801c0403407024070240b0200401c0402c07038110340c0201803825030090300d01c0702009034080300901c0802c070300702c0b0300702007024040140b0100e034050100902c0b0380901c0c01c0701c090100b038090340d02c090340c04c0b034040340e0340e02c100541b0400b01c0902c0c0140402c0e0140902c0c02c0902c0b054050240b018030140e0400504c0e01006080070101100c080180301009014050100400c0d00c0d014090140803004024030140e02008014100140c0140d038050240600c04014080100c02405034080140d034030141500c050340c0100300c05024040140e03804030050300e00c0f010050440d034080140401c0301807018060200900c0401c0401c0601003030090240c00c060341104c0d0181603003034030200901803010080240902403) else (if pos < 7168 then 0x240701c070181502c0b0080c0100301c09010070240301c030340b02c1500c03018040140e0240c0200903408014090340b0341902c080240c0301301c04018040340503c07020020140b0340601404024090340b0540b014020300801c0201c0702c0c02c060140702c090600401c020240d02c0d008040140801c0901c0d0200c01c050300b0300b0240b0300b01409008080140b01c0b014070300b04c0404406010050300601c030240903411020110200900c0701c11014080080501c060200c02c0300c090380602c020140f02407030050080901c0501c09008050240b0180d0240c020070180c0240c0180301408030090300d0200c01c090340b020030380502c0b0080c00c0501c070300202c0d0080902c0d0300d0080702c020080501c070300b00c1d02c0504407034070200601c090180b020070240702c0702c0b020050200602c0b01c0b0340702c1a018070180805c0c00c040140702c0b0080301413030030100700c0401c0900c090340e0380500807024070340201c0b024070080700c05020070380901c07008080240b0300b00c040080501c080240702408030090340c01c080340703c05008070080703c0702c020140801c090200b023ee01c0400c0400c0501c09044070200b014020140800c050300d02405014090100b0240500c0e008080300301c0d00807020090240b02c0901c0b7dc0b01c0c03c050200701c0200c070240d0208f00c15030073f80b0540b01c05024030140902d511dc020300400c0201c085440303005fac0b0180401c03024050140800c1001c0d00c050100201c03008100200501c090340802412038051000600c050340e0240201c080140801c0d00807030050200401c0800802020070100700803024020300700c0202405030090240d0300500c090081002005014070200901c070340c02005014110380903008030080340d03805064110241300c0701405060040240200c05014050080301007020160400401c0201c0705c020540401c0e0200201c0800c1100c0801c070080705c070340c00c020201505c0c0080802403008050080400c02010020140d01c0d01c0500c070300803c070340c0140701c0c04003014070140c04003034070100503c040140803c070300201c160140d01c0c014080100701c06030150681a03009008030300c0200e010050180302c0d01c02024030240405c1002004010070300200c150240200c040200200c020400701c080100b01c020200402c040300b030040100c020040340e04c0203c040200d0380b0542a01c03020040200c0080b0300c010020200b020030380d02c1500c080340e030030240400c0d0080404407020070200201c040200301c110100c03c070340202c0301c0302c06008030100301002020090540401c0d008090340701c130642b010030080d00807024060200d01809024060180201c090340300c0c0200303c0700c030340d01c0201c0804408024070300d024090400e03c15030080240c0200d038060200300c0802409008070340e020070080700809030070380301c070080900c09034150200c0080c00c0204408040020441d00c0901c020401103c1103407068100300c0440706007024040080800c0601c0d0300c07c11044070200c018030200701c0c00c090200d064070380301c0d01002034030380702c0b0240e0080c008050300902c0702c0600803024070200b0540c06420030050bc0301c0f024020400c014080140503002044080240e034070140903008 else 0x40b04c06014380180b0240b02c180100404c05018060180b0240502c050300c02c27034030200303405018090300402c0e0300402022024090380402c0b0180b0300b0200502c0802c1601c0204c050300e0100600c0600c040200301808024030980d02c1903003014080240b0100c02c090200c0380b02c080140b0140702c0b00c050340e0300b05407014080400304c0700c040840d00811018080300302402008190300400c0801c02018030340e0100b0200c02c0c0340b00c080240c02c040300c02c08))) >>> (10*(pos%1024))) % 1024

private def exceptions (pos : ℕ) : ℕ := ((if pos < 4096 then (if pos < 2048 then (if pos < 1024 then 0x4f1423108c409c08a028b0a2c228201c2284ef0204099c5e2081064500e41fb07ed38f009c27913bd7eb32f546753294705fd17f414b88cd27909e4233452e14b8279195c660195c90c195c2792fdccea2fdc05d1351c3538952033895bd224e49390b4d52d11e84cb0b706ba1ae833f10ec43b10ec33f3024c090b7147954903991110885321c3991c7482b20ac71d0e642dc2064c0020642d3237ca98237c390240c49e21188460e404b912e455212e471412e42d30b4cbdc02044e613989d2017432d123058817d086a40e05f4162048c0cb4fd50cb4bee0cb40b7036c4f8213c5ac13e0606036c76e02dc12311a01472a3c1232f950d12f94405044413504f81350e1c70b0e1cbc1017405d009c08a024c2ca402c57f3f9c57f075c2e50b941d7105c08a05f440e009c0ae03b41a11aa00ed1fd40ae009c15905882163534db03534159007491d328491d041d7ea611026f13294665324a3d32a8a3d51bd4c0235491425dc9142354a34235426f195887222a08c321c826f30b090209bcbf63218bf60518215122c52417f05fc3140524122c599311c48b17cc869122c215278c2152fb421533a414609e04ee21388b109e080f0518a2b041c4e514b44e5009802f012815806c81b2353004a05cc40d0128197065cfa700bc089009801d06ec4dc168859025b859040b907613708ba137098906ec53f30f853f06ecbe43f2cbe400e0041026c2031784038089d3bb089c1fa07e938e0074053119ca9713dd3fa0200e1b0cb045e0cd438f2ffcc236ddc443467c38f115433510e83352084fdd3f7482120843350cb049d0cb04b804642660a0428109982c90b2451b099857e04644040200587014c0a407342db10c41cd10581a011e41a0191005304d03232f0001d0b4849413046b013044940b4889f206005c01dc4d315204d324bc07702fc3fb04f46a7017020c2018fd4201820c25940b6034421e1fac21e41b40da03680d103441101fd00d103441c41ff40d10e1870a0e187d900741612f6c0fe03f89c8004c8b002b058640481a80b2045d0b2083b500945c20ec4b7205c81712dc4b706a04d214b058f311852c242852c25b452c30d04d214f84d224941a825901a83f280d903d0cfa06e85a125fc91c06e87fc03d047822e48b9036426e12285f2130064c130048a09b880e09b889e03642d10b440d91a980ac166001c00dc1f900700fd03f49c7004c53530f4c3d028c481148c48117ec5fb120448103881061fa80a328ccbf53088bf504f01b12f8c1b133a013c082c2142014bec20142140850c85082c8cb082c90104f04660994277109c265146813c190c0a31390025004c46f00b804001480d0065825c3e980d00c887d8004c32b1150439012407f043c21d3f4d0093f4c21d043c40301fc20215f405b01b407601b4169103009a067c5e001b40b50fe87092f6806d04cc2bf2efc06d070c1c301b43850fc4049012401303ac1601fcc00930cd0d703cc132084c41d2fad3ef4fe041d084c45c084cc2104c825b12d883a12d825b2ef8132099026d09b480d09b40f31320975354cfc925d501a25d44da213084c30a81a713444d1246c91b069c900258c900069cbe203cc477165cbd903cc7fb00482c7244842f10bc2c7114c453009014d14ac855215452b014410506e4414321041406e41b904144021200480100840201b0051028814416380a212fc0a219080510c8432100900750828804082889d02ac1561fc80ab0fe4075009015f057c012067857c00d8201080419507e0fa50048099177c00911944e3006c53401f80e103f07e9006c01b033c2be1f5c00900b403f00b404800200e032541a614a885414a852a069858d217496b06987fa069889c03c847612f84d013404d012f84d912f80f21fa00e0119001100b046d11b453311b408603a48ff050c7f12f607f103a408f06bc41304e819d2f8451815ec51804e8c200218155102802c065001100f845b01d009808002091070803107020920e420012d40981778074098c42510940a10fe003e033825a1f58011011c06b0af43ef002001a00d407d03ec0fb00d413107dcbbd002000702144c621284c6037c14214a490705087f0050889b03a046c12f446c03a07e7037c0852f5c139052c40904e4517004007c02380d615e807c06947f9160c83810480f1067019c12d00f1100007c004002b04c01932ef001000d00cd07d87d500401ff106c1ff07fc03d025c3f700f403d0964259001c006116400f0084072066c411066c45002343f6008446212f0840118807b02100d5145807b05044081fbc4080504837039c3ff12cc3ff008412f003c03300cc1f507d400600600de1f9802a03301921f5000500380170374137101c137113c0dd0ff83fe1f943fe008007a03500d412c8020020c3f500800cb032c7d3005c071003802901a01910fb0004003401601c00d311383fd01e43f400580ca003401f019c12d0fac003003006f0fcc01501980c90fa8002002c065 else 0x336ccff564caad3150c542ab4cc933d8e312ab4ced1ca472960243a52340a652994a0228e0a0251a83a52dccc150e94060078c330121862d0cc0648078d0d42fa0ff32fa01e302e8354128473b12843540d5006008f4246516151e516080a3f613da3f6080a08f53d12fc54bb2fc416e0be881c440481c20702fa2c64b190be8e43525d1c74f8d43d552d3e3471ce43072016e282ca2f2a48a2f282c222093cd2335f4d2336f042308891fd098519a098470e09842615de416e0b58600018034b01803b7111c3b70edc05705703423444d1a3738d1135ac15c0570d50015c1650c0c435086421936cc21939e40570aa42c40c9db600aa42a9011429713c88d929704f233004f20a5c50d14c45311434297186c67519d542b0a5c09f159c5942bf856731080c31af42071b60207081c09f04981892f7c12627c09f014101262d6009f07442340a38fe14f20fe1074409f155461217dd42213a54070e4c5af17945e5468c609179471717940453b700a802a0045054c180054c03b2924cfe2924a4962cc10a049490524eca40429893b410c93b2438917326c90e3248905373497a25e89055ffc9ef3224c893224c8938c0c8927bc9ef2654aa32a8c995265490532d81490d045b716dc5302bf590d14c207830e0341302d205647cc0b0d04c5c05248c6645991613348b423605271b1452713341492d5c1251e088908e887820e6c3a41ca08871ca0aac31b83a40e90b6920b482d0e6c4a912a439b0e6c71f23848e104945030428611530c61108cd5920a3467419f467450a8674518028d27e028d296ca5b0a353c72fe54ba2fe4233123861a123848e08cc4f1233c4f1501823317d85f617d82332fc010a09c97ae28b810a0a58812011053914e404d029cd1035a815b05d8d4f06d42de39e00a70a7c2c30a7c42b013403b11cc485125c54b377cddf152c49717fc49712145ed4ff4485593c62311cc55d157447315bcc41015898c425098c03e011c06b0af403e03380d288240ce096841c09680ce0fe00ce0ff203e01d003e113607888003f3880001582600c9977800ec59354995267ec8a9a2a68593040554108a92cb5edd7b75edd2cb71243530eb44462ad500d11183ad1cc43ad38e4e393fed1bd3fec3ad0eb43534f654574f653d90d4c35308a8fd74ef8fd708a820f0e484a024c89e624c8dc43710392269ce1e269c4fa0e48566253455416045811c58581083c809083c9cb083ca9104044d6137c05f11f017f218c1eb16b8608434c60844fc5ae191c5ae40c45ae1064c023fa4c021064be72f9c41905fc2450be42f9091432f1790245091417f2f7805f03086ce21f86ce41300ef0308188260c1a31dc07f71fdc770030805f09a53d01aa805f059021836c8218385405f05b41c70bc081b07f42061c341fd46641fd07f539105b403b35cc09507641d9025403b027803b02c003116909282608982358098224a05a4262ccac424ccac262c98b169103000e80a6040010909c45f5274c109040022927dc2292fbd3bd2fbc20e272820e28b40a608c828c184086b184028c204423251588084f193c620200a657ad7ad09a029518654290a544844ff029509a0646029848d17b048d00e82ef4f3d3cf0bbc2ef013005502bc1630814205058c21736c404c08ec42107f025f178c25f5ddc1fc07f1390013003a00c5bca06adfb10cb847214bca9953095252a6452f30dc4723b8c32e13317ec6185fba14088501648a361330b0542957fe23a432e3fc4ff13fc458006ac4d5250c34921648b310f0967259c43c0d24dd50d2506f41bc34906ac54a162454a36e8dba06ac8ce25e49ee25e48ce06acfd62a4005e022c9e532d54cb32d49e553518a90e45c3f72403a3370ce1d127c4a8130c4a81de04a8127c931127cb5f33acceb2d7c49f11147273244aab304cc2531b4c252aac72711143a30e44c520e444f9147451d0e44553022cd2111ec91f12585382f74bdd125849611ec18715045fe103c05e046c658235d84f2458a3f24588d719609043220fdf3220904196097005201e11060148137866a137899d0cdc340208cbf8208c8230d001482bcc05e08802e60e6871e22188a122848a11c788aa0e6882c0b9881a3fa081a088113503b80f722f005e04489943f3416c05f88e03538e1435387f605b07ff06641c6066470c0e20fa90178031198466102501cf0a0c2dd181c2dd300428343481cf16b41cf16d81cf2f9803103040e504907ed03046bb04fc6c404fc76f00c415a05681b400c41bd009c45f17f4c5131445fd530447114dc471117c483120c60f120c45f6f24495117c777318c4a714945491524525129c03006f08c425e108023101bc3f30042097803000c08b203900f60a083363f7906e3f788220cd88a00a08810073827025981ce1ff80e4039011a1fb01aa28b003006603243ea00271500d56166898132ac981249cc4831209271500cfc42250da2478540328854035c4039012c0ff08349c900e409c08c53c5) else (if pos < 3072 then 0x5fe555f638dbb36f15bc50f2c1ee0a1c3c212b07a95c863c01ea44ac5c603c251f96be5f3147e20c093e6170830393922c39398266105841393984a20c08300f083c20a1c5b159b5a4b730566d6e85c8b182c28747fd26270a11ff5ee91ff07b954415143b02ae0c7a2ae0ab8443110c44e51390ec0b7e0ec01ee3d4c5cc17309863f445cc36681ee256495907b8d8807042ea1898638194c86f18e062618981c1167c797167cd913a7c1c125f41c135d81c104589e02b049e001881282c6c236509142456314240a402905ec4236185061d19dc61408d93ca08d95e604a025132e54cf32e43b913ac50f0ee55a7287c3b94f954994f94b87472554d4724b8752f4b870ee4e45634425117e45f90944a0d2fcc25104a0b2d30382752954a0429790a92978a4304a035f5288128428146c0e78722239072227c8a3128c4a3104a05062d680620cec4f413f54120ced52029e4a790ceca947d6c33b2bdcaf707281dc0188fda0890dfd386027e09f860208902d80b612c546702ab2ff0ede2ff0fec2ff02ab08903170ca433220783297d2431710dc437089071001883710dc4eb10dc4062158005902cdc0408fc9fb521c2f34f4c0c5155c935155ce5739ec2cf0b3c6c80b3c6d103147a01e802e1344cd2e35b50f134b80c51dcc77350d94fc1dcc0c51d3c0c5128c0c51a6cd401a6c0c51ab46bf1c640c502ccd1c374016708b55834f0416727a4dc727a4de20e9c73d0e9caaf3494aaf35fcdb536f8db536d4e3336d40b31e140b3062c21b1b6821b3d0418b01643560da07343c090580da07460da08270d583564f70ff502f011f06088ed0794248047c2b41a488783f8c2b4205411f016410d05c004f121c78d31e478d1e35ca58eb6461126453b14ec4991ad46c71534df337cc54d5044499157cd1b373c55f12646011264499121c4ab17bc6d917bc5ef12ac613508c4ab1e7cde11e7d44712ac48715c457115c4571121d6513154c55315639b121d6636fc405823b097c2c2097c25f202025f08ec2c68ff404301e40d30a544b5914a0d3113807909a026c90960790fd004308da2368a6623682740a617c261017c23f897b03f882740ce8a300ce8af604302aa205010c0ca0058070098e01601d247f81d2209804f1386407169c6d03a7904e3a78e9e6905ba03a786d01b405c21a205c2251898526145c240cc5a713863a48eda3a490645d46071bfa70c086549cd27317509a913847841e588923d488921e5878425604e14ce5c9c26ec9bb01845cb19fdfb4317981331799d5172cc4c4865921486602931305cb07b439457b960965c987f6ea5bc46ea55ee5fbc3c1393503c48ace4d393444854a1600196c4485ad044811203c1187104550b055660298a364cd8a30f055f755557cb60958d90f043945ee439416e4394481c60a46903940e5064919246641c6064907b55430ebccca2adcb742adcb7d415cb7d3ff4ffd2df4ab72add0c343550d546fc1ed3b98ee6143894f253c50e2d881ed23d491923d41ed2fa4be902a40bb1cf00bb01840c4094025051654625189462516545951654595164772220080b0940e4447213e447200c41af826b56988d11b8959409ac0c40ee03b824f43b80ee00c412880610574568358c18a0e98dd84408dd80e98aae3490d363490d5135f8d510e9818a3d0015d3448d6c0574d750184304547c36710fd3d210fc36720741c9124006108f8fd9088c2a10acce17466ce1710b4e7a2fec42d0a842a109f52610b14a930b142c50e2c70f0e2db61088c3311ab00611a4404f0d0c2472c44cd3091d4bc2fc93db2fc80b2040c3552b0109f0d543550d54355049c1271c848e327a08e31c849cd27349f127c49cd14140b204540b205e004f059822c56093c0059830d10d830d2854c040c3416636d004f280ca5d3304a5d523c21108d428f4f242110bed40813a85f808449fa0844b59013c21a0bc8feb0868edd01148c726a08c773f80f919f87836481ca4648078c2da9917726c891324cc78224478c48618b41e3078323d099f32b8cae1e0c78319f997a21d8876612067e06fc2e868ddb9f35d10f80ba0e9d444c2e83fa91373fa81da0a802cd1a1c6ab0a80813076855e3a0859d1b1855e15781da3f3c1bf06fc54303e515b5509929741d5420eb8732222143419b190e7f390444b55221724866c49ed1400eb86cf3198e94319904d3199bf01e54f511e543ae3bb947c5ee147c60fc82e2ad8e3a3ff0e3a41c505642c11be38e882e07b097b420d08325ec5c1189039c12a8ca55f94570162c57012a84aa255cf48405c39c1c808e2253872024f0969265899625a439c25c897207b05b817285d3172886407b01ec2610801361880107b00f911f40f913800f903e40f901389de27e49f9277810208ac2f10bc4c0308ad3bf045011d279c114084033927302100840af501380450d74de910f843e5f7035d0d75dbb385835d0d757c10d740570e95fc51ca48eb5ebc9182fe891823acb0723ac729 else 0x3b8012a0a482fe5a05d5c5a042fe5ef02fe65b029218a14260a495e80a496ae04a831913fcae7333431937fd2911bdc6f70c64c0704a83a00cf4b5c2d7012a0dcc3732d04c1004a850804a87242be4b023310b022c08af927d0a7b1c90aa8048417b061023808e13cc061031005ec2410bd53d54f55ba34f5417b34c0d3037494da05ec17b048422f09283614f783585f1422f56c95b20eec6e550e14380eece47472d54f561558e56155a9391c3bb4f9d3e7094d3c34f0c25352246dc094c22f04849eb2ddc9eb27ac1212c98b262860a18031c6824d147ab23e19f32e492372e48b9223e08f81eacc7c94f0c7c5cb0c7c9190c7c1eac7ab1a0961e668868260599d80a6c18d07541e70bb0d780bb124949912c74b1d264079dab96eb034f3fde0983fdc34f5eccd9c0d3c1e707550ab0ad82b63c10fe53c10a7207545bc0635627592dbe2592d6270b8c2e31b286ee1b28d6f1b28e983964ea13a182e337d818d0ea52a373543a953f8ab13c7cab139f4e8f4414e8f3a3cab138d43a90634559063456b350818d3ba418d3d0c0c707c12fd80b202c0a246700df07481d6837c20a437c0a243c46640a570f10e50642593664259ea48b960c3940e500f102892e0028945c517107c12014871276617985e814121c487148077220117721dc8869920a853120183ed32a673d7a16011201551954648043b20f5956a55a83b20ec8aba2ae81f020c89b54bd12f420c9000400083220c97ce7e723f820c883296105ce07c08ef25488ef07c110e443899a07c09ac031c77554ad5f154ad7fb220c93759509377235c967235e2b78ac7752a7d03f40fdc9f1dd4c6131854771dd4e231dd43970f343df55cd5730f343cd55858e571a43971c6c71b031c44b78d1e3412b851115d05d7175c5111444f4c4ccc5115c684ae12b84ae12b844b92447bd2e6cb9b2e6c7bd3064c1930647bd3de51293de53574d5d3578b3cf79112c44b031c7a21e88f70418cf703dc00c71a747001df877e1c0069d1e1c0c7018d2e167a5fe34b8428816a509842612d84cc934d91b134d42605d6264117026405d626f4cb126f49bd26f53441758d9b17585d617585a92dfd0c516a45a945e429a18795f019e142e587542e187861e65d029a5ec828819bc9a267c923648d99e048da3ca268866f49b066f600c66f0c3c33c291033c2be030f13f8add528d4d080f430f285ca17285c30f30182880f0d98f663e1b71440a56484985418e4639144065d14411d30f0d6655cae3c129a10aa42a8a680f0cb913060b91609cb915f357cd2e443c3393d22d393d55762958ae393d60b393d881636ce4f0a21e2178843d56abc44a6f6060c3ba05b211295695fe95697eb55690f551e54a65c8c47952cf0f55a9d76f83d57f21ff56eadbab0f55c710f5428848012c64801f6e7e4828864200bd05c418334e0d380a8d3cb060c6c93744e9737446c9060c345060c68a05c417105c40bd0924357378d4eb53ac3574f742491b6c0bd1a706b71a7069c1a700bd1cf873e5100f0c1cb07351e3c0630ec43b10ec434e1bb4ebb1bfc6ff1bfd4fd1bb469324b55ba24d9ba27471d1c34992633768d26349892d3450ea024b492d1a4c6f61bd87594f993e671593e61bd8dec1bda3311a4cdc81a4ceb253d196b53d1d641a4c693467519d46746930d3a0e803182eb1ea88941ea84ad1b4895a261d1282568f543d990623d506d2477166e70a5c3270a5c6871a181e607966e59b9a4c51fc6d26c2520912b47b3705c7b312b44ad0bacd774458d920bada3a48fda55695411708b862708b89fc281549128149fc08b93d44f50117045c9ea031871131c87114ca47111c4418c0e583a80e58a200894e7c570ce7c09fcf4b0894e4651d8e463918e4655382d9089546d0895b756dd418c3594d8035947230ad4c7b0d802b51b0056a2520e3415a82b5234c2b529c4a710ad418c0c6031818c063018c03180c603180c6018c15cc18c126c38d1c6838d06300c60a4439f29e839f47299866df8a832a9c2910a440c607502e203182520dec37b0decf15094888203180c6018c5bb1e609b41e60da445545bb20c483120c483120c48310480a5f2c94a5f04802400bd02f45ab41203bc406304a48ee23b81dd0c181dd3b7c129180c1e620a082804a44f523948e504a45072d6c507459c1291734774207c5cd018c54f07bc1ef2cdcc0f07bc1ef018c4412ff4f423d080631e8405916a05ba18bc65c7e44a673308a6719717c35f0cb005fc17f02c018a418bcc565804c565ad5dbd18bc5ba19b99f11a0123548d52358e7066e16e9046644104616e980216e85a82dd4cdd2dd4b7591ac5d526cccb032c116f32c09b326cc9b326cc5d531345d5175527d4d0c5d591885d516a103440d0062232498f4a189aa26a88c94ce89bc070565259483cb6639a396f38f653ff8ffe3d94f651124572452c57242c8572112503d40f4449476d5f81125aa51125aff6bfc4490f2cef03bc108e0f2d97c6e6155f)) else (if pos < 6144 then (if pos < 5120 then 0x3388ce233881f33659cb4365917d23ee2db07cd0c944b173843250c907ccda807cd18f463c18f07a5953681d953654e05b0a742af0d8c2af39902af0abc29d0dd43750a7468407c91615ac1dca5ef987267459da67459ec67b17be5ef9db85ef96b04b252d24cb132c4b495484b492c94b243b40f183c658819a439491d647591d639492393948e5263783b46529d3a2af0b0d2c34b942e98abc4a70abc489cabc47111c40ed0b709078b8290301f2400a03742d95fc66015fc40092db7a410027e79f9e40090021740cd8432121543210c8174116a07c88fa2988a6227008fa5f417d0296589623e933e23e88fa07c9ddc4c4531107c81f207a424c1d28a1a2ca0b282868a1a1d296e65b9874a0a983006865a346a5da3409302b858c82b85ed57c76eb97c75ed58185ed42b869a824c0c4835a7e5424c0db13e0093149407a43d82a18ae02a183d88580b1f0f620d983660d94bd92f60f6156c55b03d80f6035126dd2e482689b7846037e2550f182550ff90df835183f473847a035126951730d44d8c0d452ed07a48f107a4d9e2ce90bf063d5b456f424368f425518cc63c18f171c18cd6566fd9656702063318cd6715a303bd7f765591d04def1d043bd39255ab6e94e495545605581564d39243bd4fa5a734fa5b276c9d3e909556ef5bbc6211eb47ad1a346211a7c62109547a451317405d0144c94b07a41e907a40955443095565f5c4d65f571962973142437609de57609e4879203092e2d4af566568352bcb8b0f3cf0f527549d5274f0f54246f00f3dd703ad43cf4a4dd557555dd375e5d7954012934a4c2f70c6d5cf5a546f938046f90c6ca234f5d3d7284543a28442f70bdc2f7090c243090c18f8e163df8e163853d15bed6fb50533d151bb3d14f450eace9a3a8d2813a68e9a0f847651e247c81e243e11efcb9d1efc7bf63e47bf0f843e10eacec774c64ff750d2a58ec92b70eace913b40eeb3b407921eda3d61e48ab338dce371e48b7939b43ab1e6c18f34a5cb334a511934ecd9534ec513333c897144cc1b31f8ce16c54ce1306e2e34d653594d64c1b924c513144c513063d36b17646d53510da79204da73828d443e10f843511347257506592290651b546d51764f8d3e345d9063c57615d818f1c08f4e3da4702063cf7204aca6a2e4cce05cb4ce086e4ce02e4d8956254a6a587d61f29a987a29a829c34c4e990a942ff34a0e5a443c2ff683da330a9468306145c61719e864ab52c84ab5d39171818e15d4ef342b1f943bcd0b57a84ef358c564c15d602d845cf834005b1d6ed9d036c750013e0c57515d41df18a4ebd18a41df35e42420bd81df0bb4ea24a002ed173c6d41b505cf173c2ed0bb41df3608d94077c18e4f59d544f581f149952d1551d2774cadb896e25d1e4995c4649943b30f395626399c6a71a83b32aecabb470cabb07c49a446101f145a41f13698f683698da692001f14c1c1f10638e6346e8e635ed1a696e917b4158cab238d8e905abce363b18e363b84eea3b84ab22ac85630c6818e3d10fef3fe0fef3fbdee03d117bd0ea818e377018e0638f2906142390d64a070d64de50d65ac36eb424b1bbd65537dc24b092c2393aad3df50e54394f7d3df3aac2b758a03110adc2b74f354304f3418529f0b153c38b15828a0a229f03471e44d43374cd433d7c7910d1c69e1cdd05b1cdc7371a783471be0d9d4b8c34782420990d1ce000d1c34706146cb1d486cb061418504ad18d09516e55f196e52b342932984b27529559829855fb61c4a610f147a3512d58f512c7a30f149fe27f949c2b103c539451d5394522f39458dd637596d65b59913944293185c63b18ec2930a4c29309515c5575c36267402540ef19b51d016dc0ef15e957c95f257a560457a4dee4fa14f64fa17cf4fa03bc3920e4809516b85ae16b8095165e5c4965e60802545a0812b83a8671479e024809205a55ad8ef63bd56b81d60756ac5ca055ad56b7fddff7479c67148e186848e194019c533452054814cd19494cd06710df6384428e0ab0e843e01d903e01e6879a0e847880df50be84387013824e090df640b902ca22900a4142a14b6f3d58b6f41922d98fe4a85288837d2d98b662e0412b0f5d361980d36199505122960a581448adf144929b14483d7176117245c85d88ee85d80f5cba57becc1a3068ba52e9412b12bc9b64bf87ac884c7be20cc89623e495c225889620ccf7a3de8f7a60c88334d613581ef87be1eb18f812bc7b512bc7c712bc12b2ce450904acb5d3044b5d2d74e2d2d747251d6cb301c94aa92aa412b239cb8a3dc4b8a04ac12b31d00c71b4c7b4934089526f89be4cf09be225586722548951ed09911ed194871387b470607b41b4c9a3457c9a3268c6d349b526d701926d1b4dccc0c1ca0f2b0c1215b2588b62e1f937e4d8b8811d88b5b25dd15b242ad1a2c73f1a2cd3904a8a062884a452cbca452884b89337cb8952b4a21281987929814922980a0628195fa61c01de15881de3b80fee else 0x63a956671b9566559831e28994b262421b452c9dcd2898a26289831e7a4c31e7b24315873e232873c3783b04f872cf4ba95ba4ba92cf5a6d7680f244c2cb3d54303780dbcb3457486fc2b8cae37bfd2b1572562c4ac4ae32b8c6fc3810eca1bf036f1d58ad13b4c7561d5836f0dbdea50c546f337ec3150c542bb82be3d08f421908f89377680561159ad674584599566543818e2244e913a388925a3888e223888816205885c3c90f6ce670f907c20f911f40f903e484b43e40f6ce7084251eb39c16d739c03db84903db858e1630f6c3db87cc3c993564d51d34e551d34f1b0f2523c49147681e9c7cb1e9c7680f247b02e5da252e5c3c90f252570e061008bbe301962659296243811a887051c146a26c61b181a886a21a883812a2438183dc3810aee5bf6949a767345a76694863f2e14bb22ec8b852e1531d18fd3026558f7e957123348cd93b48ccf7e4d715785d797d355e183655e0f7e4d9574c626574c3df995f18fc63f5d5575518fe3c70aecd4746212f03684daa3db112e3db12ba3684f093c24da1351c2bb6511ad03dd55155454f75702c2bb55bdb2a6d15bba6d15b455bc9ec06b656f25bc9c775bc956f63cd94d55bd56f0aed2f90aedafd6ec5bb16bf5afd55758e16a8c2573950e5d6944e5448ecb9658899a65888bb1338cbb191c4bb12e5974b670655b2e5989862618982e5a4320ac517e7995e804a302ba36a5b3b6ee5b3b3a95175461d1873a952833a94ea536a4f6b3e1912d3e18f6b4958da94bbdd3c4bbcda94d25349920d3490c2c3140db8a760c2c6f21bc8ec00c2c30b3ab82ba0c75e5c0f4568e5595e385595a757341a755595c6d5595e1d78bde2f0c74d463b48f623518d460c751e159a91e10c75ba76e9d2950ae9a996a89aa27191aa26a65bb07e5dbb06a643c83c203c869b03c80f2155c6381a480ae8da03681ea40ae9aab0ae9ae10ac4e033998e666b60e038294e03704ce030d94df10ddd50b0dddac60d946a11ebc7af1a846a10d946fb39bd4f96c5c3651d30b330d94a7f0ac468f1d547551ba4ec91ba468f0ac42b1095c380287187d6219dcc61f59ee2cf0a1c2870a1c0f689c299811904d489c24dd93764dd89c20f692f85f49fa05f492f84be20ae4be11ea0f6956e55b9ffa0f683da86861a186f21bc0e00b84432929e653194c4a790ca4c4d3644c4cb845b11e9248a4b8448c92322e10b841d7838026e4b212ea09b94c70380817605d2a219558444a880e003803c696e860b188f60b13014c043805f242578e1e4a794063878faa3878e1e3875c558235c558d75c543bf586599d667561990a474359856f10f8cf8f3e3e56d1f055d10f8d5b61f287ca1f283e30f8cb8d3dd15da2e343e33df43e34d6d35b0efd2b95a5d36d751536d4ae43bf572167c5a1479d2decf351e743bf1e98e4b392d5531e983bf1ee07b80efc3bf095c5db257c5db095ca254fae52e7ab544e52c544e51393eb5451742545151454522f795253eb4fad3eb289549f289425718f863e095c70438307045c782575d50a13095c25707cd5b556f95be58855be56d55c7093523a65099b767919b766dde88650994248ea3ce96406851a5c74b1d2c6971a142561eb8a24298cb95625cb95298ca6328915d92cc8a242e30a2452c217328907ae5d298345d287ae1eb87ae0c29a7d6a61a7d6e99e1c6e99a7d0958eb658cd98a58cd1e04780eb673198e869aceb671b1c6c71b1db90c7182278b9f9678b83be48c560f664d60f0ef831c18ac62b0c718856215f9f0c7031c7ad42567799de677983d05d4d7d166b97d15f45b316cc57d15d4cad80f4129d5a1129d652d94b0f413ea0f415645f21dc25f2025664e4ac609596b15ae987c63597145ae96b15efce4a39296065548256095824d0a9c6f159a4df97024df937e46f13ab46f10ac03640ac02a70ae5a3568f9a356a85a47691dbaf691da4768d43c70f1d55b68442b96941a5969d02b96b5c2a70db43010c4c3130c046e829d46e80a9c2a70934e0282916cc60ad82b38096f0704835b1e94de7922ce0b382c7a5513544d1e943760d6cb291a80a1b86eca1b529ca1b1a803d93c403d94bdd56d5b792f74bdd2f70f660ad0f6613d84f61610d6c6fa0934a093dcd5133dcca872a1ca870dfc7031edc7b71c0c37f3c6437f4f8424d09341f38e1a3868fa63868e1a3864cb55494cb532d4cb43b58170b4d2d352790f892dc91c265f99a265f4b707c02c5cec81f00e6e49312e539b8f611f003e2907e60e2ba8aea2ba83e28488f7c3df03e23e38f8e55d83e20f883b52e9d22848a1d3b2e9d95d93dd95d2e9c7391d987931d987393a6c3b54a992b84c012b84a092821e707c91e70b9e2e78f852e7879c1e7079c0ed4abd3904abd0ed4b7a0ed51f22e0c3b507cc9b843009b845d09b880e09b826e09b815dcd333514c7f07ce4d325790b77a689c12579003838e0e34199f068bb5003400d003257933f25785d1174516b07cc95534f0d8d367cd8d25545da) else (if pos < 7168 then 0x863629b5c0532384ce51a84cd3233e7d6a795f661f987e6435d6d76d5d6ddaf76bd75b5d6df173e7e4b79b4cbb76885a2a69eda846a11e086a11a7b7965dff68a9a8d6d05b416a35a2a6ce1a216b55ae76b54f3b8afa69c5a996f75c257515c256f75bdd6a67c35f0d5a98f953e78f9e95a93853e79f3a92d8f9e3e553197b3a2524c64f955a74f95833cf958bacf3b4afd32284c93224afd37394652bf5d69dae7ca175a3ced6435c01da57acdda588de25b5c0218c590d7636d2a1f85d8e195590db53590e2fd3cee1292edd76c671d9c796ed76c95f257c2ede321914e6a5914cbb71f3d6935a7224889456f669e96f67691ec45bd9e6a5a716937985e4f766cb535c217083e516425a956425bb4f94896a4ac2eb5a1769c4f317c312b55d417506a312b57aa611f3cc56ff6b2d6ff3cc60c52eb57625dad76b5d899c667197625d8a1d32eb606b8c5cbad2d4d6396881a836b75a83781da836881ad458e5b496d25b4958e4bb64af8bb67ce4bb6914a4522d4ced74c60f3a7cc20ce833a6383ce9b2e6d00f3a3ce8ed77c0df153e2ced72d4d5df95c95df2d4e2e11f3da2968a4f9d496db254c861318bcd3694c853218c39321496d37b4ded25b6d48f9d739cf9d92d47cf4e119638c8196396c538494626da1f3e3ef9afe6f50f9da0d687dad368359627cbe06a7cbd96296c1962658876b7b3225089416e35c1c7c579a5ec32d25a1669e5a7969c0ecd3cc1a826a08f308310ecd5a6e2355a6cecd2d262981f14f93494531787d93174944f9383360cd3e4cf931f162d71dace733c9d62f58e16ec5bb162f5a256f55a2562f6cfda8b3c9ce733ce4f813ce4e734c1530539cd6415904e7339cc76b57556fe57557615d8576157543e79b666d96c90ba34d7d3687915f0b4d7e5a7969e65b4d7cba35d1a1d22e8dea87aa0ba37be5ef92e8e27d1f39d495a48aef2d492b42d499bc2d48aef3b58ed62bbd5de5a919b35a91dac577a5562bbcaef1f3957b8e2e38b945cf9c4c8250e65653204c813208c5a6883e70f9c8fba3ee9900f9c3e71f3892d0f9c1f391f747dc7ce49692bd49687ce5da87ce1f383e72eb0bac5d61f140f9cbb54dc43e70f9c3838e2a3e4959e3ed93ee5ca8fb63e4911e44792aa50d8f923e48e2a51696be38a914255e957a4508e2a4f28e2a38a969a38a8e2a38a8b343dd1d85a0c6855a6f39a4f2f6b6dadb3cbdae43cbe0c33c756376b256eb58dda273c75ab739a47615bf56fd0f993554e099614e093554d54aee2e88ba266c8ba22e89e952e88aee2bb8aee0f99d362ed174e671174e2ed17692ed0bb42ed03e647d92bc4d7994f4d792bc4af11f64dc1c820f9957a63f957a55e9f2e7cba0060f983dd79a1ed499b1ed47b51ed4572d6a35b65ac05a8c76a6b487bb3b0ced53b547bb57757455d5cf7759fcf771eed7331eec76a6975a5d74b4b3f57516f4575076a2d44e726c68e722d456402d44b511daa12f2e64b992e6476a3ce131f4c7cf380f75e5f88f62a0797cae547b4ae51f10b485a45a7886016915a447cd6d407cd1f347c42eacf924de57602ead3162eacbab86487c43e2530d1f107c41f103dd3b316883c992b34964ecc3e012503e00ecc7a783dd5a683dd5c183dd6bb43dd0e0c707383c7070e0ca8b7e8e3158c55fa32a2ca8b0e0c383626c3838b5a2d60e0c31f0de5a0b464a4fa93e93546809366653994e7a5136665819f965820684d511926269fa20e0a1d988f229f88f11890f70baa5ba99ba5ba8baa2ea8baa0f713786cd1b466d19b344de212e4c31c784c303dc55c195755c15707b283dc0f721be0f721eb0f703dc89a62720e08b3e2d40b3e47b12b22a28a8a6c40a8a0e092584bc52f1496125869712580e09f992e60b985b61ea62e603820de62962cd4e686850f1c493d3036898e686a00b3558d8b351d81ada830a0c28621ada2d1cf2e4c556fc5bf0b470de4a810c7e38994563e38f8e3898fb244f955255d8fb238990f64a08e263898e265c98e263897b95ee50f4cadb3b09a772b6d5ca59f96905bcd69057296995728adb0f953819af13811da5b071ec47b11da47c339c5b191da43e574d47cc1f303e53db4f9a3db534b3db43e559d51f55ced1f55d59b3d7205ce472057560f943e555e557955e43d35d7d75f1d5ce5f3ae4e5f3b2d62d58b5a651d5d5d35b84f133e455c13e447570f4dec17b047ba2bb4aed98687ba2e84f884dbcf882e847ba8f69567586d567559c7ba57707ba0f4dcd22e3cbb35d34bb32e3d7050f4ced43b517325cc83d33dd9e310f4d2bb0f4c31f1a8cdab1a8c6a36eedc1e7c91bbb8c2e30b6eec6a370546a30c7df1b1bf4e051bf431f1c18a271c18e0e1c19eee7bb831f0c7d5160aecada5a3c9c3696d1914a351914d4d36e75193534645b3c70749c34e01380270c3153cb563558d4f2d3cb431e7a05e8a7a29e8a7a05e817e603d22bb25382e38ba05a18ba05bed6fb2e80b8e2e38aec5869de86678aec2bb03d26ab11e20f49566 else 0x63279aae7057cfe2c38b0e3269aaa2c37cfe6479bedb577b6e2b998f62b97cd5f3e7cd625f897df357b6db578c965e39aa66f19aa576f6bcde777b45eda7cd225e897a63c7b69ed187ee1fb8c6ded179dde777cf5e776d35b566d36309976576f8c926a85dbe57f9b9d3875c2de6d7b422548aba2b79a31e6d98c9e6d98ee63b5d95ae987c576e79d976e7cf257e95f97656a3db4c6d31b4c6a3dec76d55a8f784de1389763116a3d765865e1975d957658c8d7655c2daf26d0db435c2d387946e6dd3e7dae887c21f04c8e6a65c29adf6bc570a7b61ed84df5a857b3e2536a153864df5e6c79b224a973a63a4df53235c057646a39b425d91b545d91f327cc9764897225c5c05a2b7825b4b87e5a2b7af5a2b8c1d701))) >>> (14*(pos%1024))) % 16384

private def offset (pos : ℕ) : ℕ := ((if pos < 4096 then (if pos < 2048 then (if pos < 1024 then 0x8ee104760823a8211ce108e508471842384211be108dd1046d842364211ae208d5084698423444119e208cd084658823242118e208c4084610422f801178208ba0845b8822d441166208b1104578822b441154108a810453042290211421089f1044e84226c21132108970844a88224c411222088f0844688222c4110e00883084408821fc410fa2087b1043c8821dc410ea20871084378821b0210d4208670843288218c210c21085f1042e84216c410b2108571042a882148210a02084e1042504211c0108a20843084200420f441076108380041a8020cc210622082f084168820ac2105010826104120820884103e1081d0840d0020602102c1081300408842038210182080a104040820184100820802083ff881ff020ff4107f8083fb081fcc20fe2107ef083f6881fac40fd0107e6103f2041f8820fc0207dd083ed881f6440fae107d5083e9841f4420f9c107cc103e5001f2040f8a107c3083e0881ef800f76107b8083db041ec800f5e007ad103d5881ea420f4e107a4003d0841e7c40f381079a103cc081e5820f2810792083c7841e3420f1610788083c2841e0c40f021077f083be841dec40ef210777083ba041dc820ee00076d083b5801da420ece10765083b1841d8440ebe1075d083ad841d6000eac10754083a9041d4040e9c1074c083a5041d1800e8800742083a00c1cf000e74207381839b041cc820e601072e10396041ca820e501072608392081c8820e402071e1038e001c6840e30107160838a041c4840e201070e08385881c2420e0c1070310380881bfc40dfa206fb0837c881bdc20dea006f308378881bbc40dda106ea08374041b9820dc8206e10036f881b7440db6106d80036b041b5020da4206d010367041b3040d94006c808363041b1020d82106bf0835e841aec20d72106b70835a841acc40d62006af00356841aac20d52106a708352841a8c40d421069f0834e841a6c20d32206970834a081a4820d201068e08345801a2420d0c1068408341081a0020cfc2067c0833d0419e020cea10672103380419b820cd81066a0833404199800cc8206620833004197800cb81065a0832c04195820ca61064f0832688192c20c92106470032284190820c7c0063a0831b8418d420c661062f003168418a820c50106260831104188020c3c2061b0030c00185820c26006111030704183020c14106080830304181040c0410600102ff0817f020bf4105f8082fb0417d000be4205ee082f60017a820bce005e3002f004177820bb8105da082ec04175800ba8105d2002e780173420b96105c9102e384171420b86105c1082df8416f420b76105b9002db8416d020b62005af082d68416ac40b50105a6102d208168420b3e1059d102cd84166000b2c10594102c884163c20b1a1058a002c404161800b0810581002bf8815f420af620579082bb8015d400ae40056f082b68815ac20ad210567082b284158c20ac21055f102ae84156c20ab210557082aa80154800aa01054e082a604152820a9010545002a10014fc20a7a0053b0029c8414d400a621052d0029480149c40a4a105230829004147000a34105181028b04144c20a222050f0828688142c20a12105070028284140c40a02204fe0827e0413e8409ee104f5102798413c4409de104ed0827484139c209ca204e30827088137c209ba104da1026c081358009a6104d10826784133420994104c80026284130c20982204bf0825e8012e82096e104b5082598412c44095e204ad102558412a44094e104a5002518812842093e1049d1024d8412644092e00495082498412442091e1048d0024584121c0090a20483102408411f8008f6004791023b8811d4208e610471102378411b4208d61046908233001190208c4204601022f041170208b4204570822a80114c208a21044e08226081128208902044610222041108208800043e0821e0410e82087010435002198410c44085e1042d102158410a02084c10424102110410804083c1041b0020c041058008280041208208041038208180040a082040410182080810401001fe840fec207f2203f6001fa000fc8407dc103ec081f5080fa0407cc103e4081f1040f80207bc203dc081ec800f5c207aa103d2001e8040f3820796003c9081e3840f1420786103c1081df840ef000774103b8081db040ed000764103b0081d6800eac20752103a7081d2800e8c207420039f081ce840e6c2072e10395101c9840e442071e1038d101c5080e204070c10384101c1040e00206fa1037b101bc080dd8406e810372101b7840db4206d610369101b3840d94406c620361101af880d74406b410356081aa040d48206a02034e101a6080d284069020346101a1840d044067e2033d1019d880ce42066e1033510199880cc42065e2032d10195080ca02064c2032410190880c7c40638103190818b080c50606241031010187080c30206141030708182840c0c40602202ff1817e880be4205ee102f510179840bc4405de202ed08175840ba0205cc102e410171080b80205bc102dc0816d040b60205aa102d310168840b3c2059a102cb10164840b1820588102c20815f840af440576202b90815b880ad420566102b108157880ab420556102a908153840a94405441029f0814e880a682052e1029408149040a402051c1028c08145040a204050a10283081408409f8204f82027a0813c0409d8204e810272081380409b8204d61026910133840994204c6102610812f84096c004ae10255081298409444049e2024c081250809200048c10244101210409004047a1023b0811c8808dc0046a10233081180408b8204582022a1011404089420446102210810f80087420436002180010a84084c404222020f101060008242040e3020510101880800203fc201fc100fc8007dc203ea101f3080f80407b4203d6101e9080f3840794203c4101e0080ef040770203b4101d8080eb00074c0039e101cd080e50007204038c101c4080e10807002037c101bc080dd0406e02036c101b4080d88406bc20358001aa080d404069820348101a2080d0040678203380019a080cc0006584032810192000c8000638203180018a080c40406182030810182080c00405f8002f600178080bb0405cc202e23016d080b58005a0202cc10164080b1040580402bc2015c000ac84055c202a810151080a78405340029410147000a284050c202822013f1009e8804e80026e10135080998404c42025c1012a0009384049400246101210808f84047400236101191008b84045440226001110008780043000214101080808300041000204101000807f0403ec001f2200f71007a8403cc201e0000ee080760403a8001d0000e608072000388001be000db0806c80035c201a8100d21006808033820198100ca0006404031400186200c10805f8802f040174100b80805b0402d040162100af100568402ac40152200a708052880288001401009e1004e04026820130100960004a040248201201008e080460002242010e1008510041840204200fe1007d0803d8001e4000ea10073080388801bc200da1006b0803484019c000ca100630803088017c200ba1005b0002c84015c200aa000530802884013c2009a1004b0802484011c0008a10043000208400fc2007a1003b0801c8000dc0006800031080170400b040054100280801308009020044100200000f00007020034000180800b00004c200221000e10006040028200101000608002000008200001 else 0x11f8088fb0447d0423e4111ef108f68447ac423d0111e5088f18c4780223bc311dc108ed044760223ac111d3088e888473c4239a211cb088e488471c4238a211c3108e08446fc22378111ba088dc0446d422366111b1088d78446b022354111a7088d284468c223421119e008ce0446684232e11194088c90446400231a1118b088c40446184230401180088bf0445f0422f411178088bb0845c8022e02116e108b60445a8222cc11163088b084457c422ba1115b088ac84455c222aa21153088a80445384229821149088a388451442286211400889e8444ec22270111360889a0444c8222602112e108960444a42224e21125088918444842223e0111c0888d08445c2222a2111208888084438422181110a1088384441422206111010887f8443f4221f6110f90887b8443d4421e6110f1088778443b4221d6110e910873844394421c6110e10886f884374221b4110d80886b044350221a4210d01086708432822190110c61086204430822180210be0885e0442e42216e110b5108598842c44215e110ad108558442a42214e110a5088518442844213e1109d1084d8442644212c010941084884423c2211a2108b0884484421c4210811082088400841f8220f6110790883b8441d4220e611070108360041a8420d01106610832044184220be1105d0882d044160220ac210541082904414022098010490882380411442086110400881f0040f022072110370881a0440c8420601102e108160840a84204e11025108118440842203e1101d0880d8440642202a0101208808044038220181100a188038440102200210fff007fe883fec41ff010ff6087f9883fc001fda10feb107f4083f9821fc600fe1087ef883f7441fb210fd7107ea043f4841fa020fce187e6083f2841f9020fc6107e2083f0841f8020fbe107de043ee841f7010fb6107d9843ec001f5c20fac087d4843e9c21f4a10fa2087d00c3e7821f3810f9a087cb883e5421f2620f91087c7843e3021f1010f86007c2083e0401efe10f7d107bd803de441eee10f75087b9883dc421edc10f6c107b5043da061ecc10f63107b0843d7c41eba00f5b087ac043d5821ea810f51087a7883d3421e9610f48007a3043d1041e8410f400879f043cf041e7410f381079b043ccc01e5e10f2d08795843c9c21e4810f2208790083c7841e3400f171078a843c4c41e2210f0f10786843c2c21e1220f0600782043c0821e0010efe1077d803be441dec10ef400779083bc021ddc10eec10774803b9c21dca20ee300770883b7c41dba10edb1076c883b5821da610ed118767843b3441d9610ec800763043b1041d8410ebf0875e843aec21d7210eb60875a043ac821d6010eac08755003aa041d4c10ea408751043a8021d3a00e9b0874c843a5c21d2a10e9310748843a3c41d1a20e8b08744883a1c21d0800e821073f8439f021cf420e780873b0439d041ce210e6f087368839a821cd010e66087320c398821cc010e5e0872e04396401cae10e550072984394441c9e20e4d0872588392421c8e10e451072184390421c7e20e3c0871d0438e021c6c20e34107190438c021c5c10e2c1071504389801c4610e211070f88387441c3610e191070b04384821c2020e0d0870584382421c0e10e050870188380441bfe10dfc086fc8437d821be820df2086f80437b421bd610de9106f388379021bc420de0086ee84376c21bb010dd6086ea08374821ba020dce086e604372821b9020dc6086e204370821b8010dbe086dd8436e021b6c00db4086d90436c061b5a10dab106d404369821b4810da0006cf04367041b3210d97086ca88364c21b2220d8f086c684362c01b1220d86006c208360821b0020d7e086bd0035e021aea10d73106b80435b841ad610d69106b304359041ac410d60086ae84356c21ab210d56086aa04354821aa010d4e106a608352821a9010d46086a208350821a8010d3e0869e0034e841a7000d360069a0434c421a5e10d2c086950434a041a4c20d241069084347821a3610d191068b84345441a2620d111068788343441a1400d070868284340c21a0210cff0867e8433ec219f210cf70867a8033c8019de10ced086758833a4219ce10ce508671043380419bc10cdc0866d04335c219a810cd2106680433384199610cc9106638433142198610cc10865f0032e80197020cb60865a0832c84196020cae106560432a82195020ca6106520832882194030c9d0864d8432600192c00c94006490432402191c10c8c1064504321c2190a20c83086408431fc218fa10c7b1063c8431d8218e810c72086380431b8218d810c6a08634043198218c810c620862f843174418b420c580862b043150418a210c4f086268431282188e10c45106218831042187e10c3d1061d8430e42186e10c35086198430c44185e20c2c0861484309c4184a10c230061084307c0183a10c1b0860c80305c4182a10c130860884303c2181810c0a106040430180180600c01085ff002ff0217f410bf8085fb042fd0017e400bee085f6082fa4217cc20be4085f1042f7c217b820bd9085eb842f54217a610bd1085e6842f2c2179210bc5005e1082f002177c10bbb005dc882edc2176a10bb1085d7002eb02175420ba8105d2842e8c4174220b9f105ce882e682173010b96085c9042e402171810b8a085c4042e184170810b82085c0042df8216f810b7a105bc042dd8216e810b72085b8042db8416d820b6a085b4042d98416c810b62085b0042d74216b620b59105ab842d4c016a210b4e085a6082d280169000b46105a2042d042167e10b3d1859c802cdc2166a10b3308598802cbc4165a10b2b10594882c9c2164a20b2310590002c784163820b1a1058b802c542162410b1008587042c2c0161220b0610582082c086160020afe1057e042be4215ea00af200577802bb0215d410ae700572842b84015be10adc0056d042b60215aa10ad308568002b382159820aca08563802b142158600ac10055f002aec0157220ab60855a082ac82155e10aad10555882aa42154e20aa508551842a842153c00a9b0054c882a5c2152a00a9308548002a342151620a8808543082a104150410a800853f0829f0214f410a780853b0429d0214e010a6e085360429a8214d010a65005318c2984414be10a5c0052d082960414ac10a54105290429402149c10a4c085250429202148c10a44105208428f80147810a3a0851c0428d40146610a31105178428b42145610a280051308288c2144210a1e0850e0428682143010a15005090428402141c10a0c085050828202140c10a03085008827fc613fa109fb184fc8427dc413ea109f2084f80427b8413d8109ea084f4042798013c8109e1004ef882774213b6109d9084eb882754213a6109d1084e784273421396109c8004e204270841380209be084de0426e821370109b6084d98426c40135c109ac104d50426a02134a109a2104d00826702133200997084ca84264c213222098f104c68426280130e00985084c1882604212fe2097c104bd0425e0412ec10974084b90425bc212d610969084b3042590212c21095f104ae84256c412b220957084aa84254c412a22094f084a684252c4129010946084a20025082127e0093d0849d8424e42126e10935084998424c42125c0092a0049408249421246109211048f8c247441236209190848b88245021224309101048708243021214109081048304241041204009000847f0423f0211f4108f80847a8023c8211e01) else (if pos < 3072 then 0x1b2908d93846c944364411b2010d8f046c702363411b1808d8b046c504362211b0f10d86846c2c2361211b0708d82046c04435fc11afc08d7d086bdc235e811af218d78046bb8435d611ae910d73046b90435c411adf08d6e086b68635b011ad510d69846b442359a11acb10d64046b186358611ac108d5f886af00357421ab810d5a846acc2356221aaf08d56886aa42354e11aa508d51846a842353e21a9c08d4c846a5c4352811a9210d48086a382351811a8908d43046a102350411a7f08d3e8869ec234f221a7708d3a8469cc234e211a6f10d368469ac234d211a6708d32846988234c021a5d08d2d886960234ac11a5408d2904693c2349a21a4a08d240469184348821a4108d1f8868f42347611a3910d1b8468d42346401a3010d168468a82345021a2610d120868882344021a1d08d0d8468642342e21a1508d0884683c4341a21a0b10d048c681c2340811a0110cff0467f0233f4119f808cfb0467cc433e2219ef08cf58467a4233ce119e508cf104677c233ba319da08ceb846754033a6219d108ce704672c23392119c710ce284670c23382119bf10cde8866e823370119b608cd98466c42335c119ac08cd50866a02334c219a308cd0046674233341199808ccb08664c033201198d08cc58466202330a1198310cc00465f8232f81197a08cbb8465d4232e61197108cb78865b0232d42196808cb3046590432c42196008cae84656c432b21195608caa0465442329e1194c08ca50465200328c2194408ca10464f8032781193908c9b8864d4232661193108c978864b4432561192910c93846490232441192010c8e84646c232321191710c8a84644c432220190e08c860864242320e1190508c81886404231fe118fd08c7d8463dc031ea118f208c780463b8431d8118ea08c73846394031c4118e010c6f046370431b2118d710c6a84634c231a2218ce00c658463242318e118c508c618463044317e118bd08c5d0062e02316c218b410c590462bc23158118aa10c5408629423146118a108c4f846270231321189710c4a046248431201188d08c450462202310a0188108c3f8c61f4430f41187708c3a8861cc430e21186f08c368461ac030d01186608c32046184230be2185d10c2d886160230ac2185410c2880613c230981184a08c24086118030881184208c1f8460ec230701183608c1a0860c8430602182e08c160460a8230502182608c118060842303e2181c08c0c806058230281181208c08046038230182180a08c03846014430061180100bff845ff022ff4017f808bfa805fc402fde217ed08bf5845fa442fce117e510bf1885f8422fbe117dd08bed045f6042fac017d410be8885f3c42f9a117cb10be4045f1802f88217c210be0005ef822f78217ba10bdc005ed822f66117b108bd7885eb422f56117a900bd3845e9442f46217a108bcf885e7422f341179808bcb045e5022f241179010bc7045e2802f102178508bc1845e0422efe2177c08bbd085de042ee80177208bb8045db842ed82176908bb3885d9442ec42176008baf085d7022eb01175608ba9845d4022e9c2174c08ba5085d2022e8c2174408ba1085d0022e7c1173b08b9c045cd842e682173210b98045cb422e562172808b93085c9042e420171f00b8e845c6c42e321171710b8a845c4c22e221170f08b86845c2c22e101170608b82045c0822dfc116fc10b7d045be022dea116f208b77885bac22dd0116e610b72085b8822dc0116de10b6e045b6822db0216d608b6a045b4422d9e116cc08b64845b1c42d88116c210b60045af422d76216b910b5b085ad022d62116af08b56885aac22d52216a708b52085a8842d402169e08b4d845a6422d2e2169508b49845a4442d1e1168d08b45045a2022d0c3168408b410859f802cf81167908b3b8859d442ce41167008b370c59ac22cd22166718b3284598c22cc22165e08b2e04596822cae1165410b2884593c22c9a1164b08b2488591c42c8a2164308b200458f842c782163908b1b0858cc22c601162e10b160c58a842c502162610b1184588422c3a1161b10b0c84585c42c2a2161108b0788583442c161160808b0308580c22c00115fe10afe0857e802bee115f510af90457c022bd8015ea10af384579462bc6215e008aef04577042bb4215d818aeb04574822ba0115cd08ae588572022b8c215c308ae00456f822b78115b908adb8856d462b64015b008ad68456a822b50215a610ad100568022b3c1159b08acc84565c62b2a2159308ac804563822b182158a18ac384561442b061158108abf0055f022af41157808aba0455c822ade1156b00ab488559c42ac81156210ab00c557842ab82155a10aab84555442aa61155108aa784553422a961154910aa304551022a801153e10a9e0854e422a6e2153408a990454c022a5c2152c00a950454a022a4c2152410a9104547c22a381151a10a8c04545422a262151110a8788543422a160150910a8304540c22a00114fe10a7e0853e4229ee114f508a790453c0229dc214ec10a74845398229c6114e118a6f885374429b6014d908a6b885354229a6114d110a6704532c22992214c608a620453042297e214bd10a5d8452e02296c114b408a590052c04295c114ab08a5488529822948214a208a50045278229382149a10a4c085254229261149110a47845234429120148708a4284520c429021147e08a3e0851e8228f01147608a3a0451c4228de1146d10a358851a4228ce2146508a31845184228bc1145c10a2d045160228aa1145208a28045138428981144910a23845110228841144000a1f0450f0428741143800a1a8450cc228621142f08a160450a42284c1142408a110850802283c1141c10a0c84505c4282a2141310a0888503c2281a0140b10a0484501c2280a1140208a00084ff8227f8113f9089fb884fd0027e4113f0089f7084fb0427d4113e8089f3044f88027c0113de109ed044f60427aa113d3089e7844f3422796113c9089e2804f0c42782113bf089de044ee822770213b6109da044ec822760213ae109d6044ea842750213a6109d2044e88227402139d089cd884e644272e21395089c9884e402271a1138b109c4844e1c2270a21383089c0844dfc426fa1137b109bc8c4ddc426ea11373089b8844dbc426da2136b089b4884d9c226c811361089af844d74426b611359109ab844d54426a611351089a7844d2c2269221347109a2844d08226802133d0899d844ce42266e1133300998044cb4226541132808993044c90426421131f0898e884c6c22630013161098a044c48426202130e08986004c28226102130608981844c00225fa112fb0897c844bdc225ea112f308978044bb8225d6112e910973044b8c425c2312df0896e884b64025ae112d508969844b444259e112cd10965844b202258c112c410961044b004257c212bc0895d084ae02256c112b410959084abc22558112aa10953844a9022544212a01894f084a7042532112971094a844a4c425201128e08946044a28225102128608941844a04424fe2127d0893d8849e4224ee11275109398849c0024dc1126c1093508499c224ca1126208930084978024b6112590092b844954224a6212510892784493422496112491092384491422486212411091f8448f002474112380891a8448c8224601122e089160848a84245011225109118848844243e1121d1090d8848644242a11212109080848382241611209109038448144240611201108ff8847f4423f41 else 0x244b1122484911424886124410921e8490ec24872124371121a8490cc248621242e012160890a8248502242609212089088248401241e0120e0890684482e12414012090c90404481c2240c1120508901c2480a2240311200888ff8247f6123f8091fb048fd0447e4123f0011f7048fac247d0123e6191f2088f88247c0223de111ee048f64247ae123d5091e9888f442479e123cd091e5848f242478e223c5091e1848f042477e123bd111dd888ee02476c123b4111d8808ebc4475a123ab091d4888e9c24748123a2091d0048e740473612398091cb088e50447201238e111c6048e242470e02385111c1888e04246fc1237c111bc848dd8246e812372111b8088db4246d412368091b3048d8c246c21235f091ae048d68446b012356111a9848d442469e1234d111a5008d2044688023410119f048cf0246742233601199848cc46465e1232c11195088ca04464c1232309190848c7c4463a1231b0918c088c58446282231211188088c38246181230a11184088c18446081230209180048bf8445f8122fa0917c048bd8245e8122f211178048bb8245d8222ea09173048b90445c2122de0916e088b68245ae122d511169848b444459c122cc01165048b202458c222c309160848afc04578122ba1115c048ad844568222b209158088ab424556222a809153088a9024544122a00914f088a6c245301229509149848a402451c2228b09144888a1c4450a12283091408489f8044f82227a1913b8489d4444e412270111368489a8244d02226609132088988644c01225e1112e088964244ae12255091298889442449c1224c091250889204448c12243091208488fc2447a2223a0911c0488d42446612231091178888b42445612227011120888884443e1221d1110d0488604442c22214111090488402441c2220b091048888182440822202091000887f8443f8221f9090fb0487cc243e2121ef090f68887ac443d2221e7090f288878c243c2221df090ee88876c443b2121d7190ea0487484439e121cc010e50887202438c221c3090e08486fc2437a121bb110dc8886dc4436a121b2090d80486b824356021a8090d308869024344221a0090ce88866c4433022196110ca048648243200218e110c60486280431012185090c1848604442fe2217c090bd0885e0442ec22173090b88485b4042d202167090b284858c242c21215f090ae84856c042b212156110a98885444429e1214d110a58885242428c12144090a10885002427c2213c0909d0484e02426c12133110988484b8042582212a09094088498442482212211090048478242381211a0108c088454242221210f110860484240420e1210509081888404241fe120fc0907d0883e0441ec220f4190790883c0441dc220ec11074888398241c6020e00906f048370441b4120d80906b048350441a0120ce1106604832824190120c6090618483044417e120bc0105d0882dc2416a120b3090588482bc2415a220ab1105404829424146120a10904f04827024134120980904a8082442411e2208d190458882246410c12082090400881f8440f81207a1103c0881d8440e832072110378481b4440d42206809033088190440c4220601102e888168440b0220561102a088148440a02204e110260881284409022046090220881044407e1203c1101d0880e04406c22034110190880c02405a2202b1901488809844046120211100f08807024034220181100b0480502402422010190060480244400c2200411001087ffc23ffa21ffb08ffc887fdc43fea21ff308ff8887fbc43fda21feb10ff4887f9c23fca21fe310ff0887f7c23fba21fda10fec087f5843fa821fd108fe7887f3443f9621fc910fe3847f1023f8411fbf10fde887ee823f6e11fb510fd9887ec023f5c21fac18fd5087ea043f4a21fa310fd0087e7843f3821f9a10fcc087e5843f2821f9218fc8087e3843f1621f8808fc3087e1043f0421f8010fbe887dec63ef021f7508fb9887dc443eda11f6b10fb3847d9463ec621f6118faf847d7043eb421f5810faa887d4c43ea221f4e10fa6087d2843e9021f4610fa1847d0443e7c21f3c18f9c887cdc43e6a31f3210f98047cb843e5821f2a08f94087c9843e4821f2210f90087c7823e3821f1a10f8c047c5823e2611f1110f87887c3423e1621f0808f82847c0c43e0221eff10f7e887bec43df221ef710f7a887bc823de021eee10f76047ba843dd021ee610f72047b8843dc021edd08f6d887b6443dac11ed410f69047b4023d9c21ecc10f64847b1c43d8811ec210f60047af843d7821eba10f5b047ad043d6211eaf10f56047aa423d4e11ea408f51047a8043d3c21e9c10f4c047a5423d2621e9008f47047a3043d1421e8608f41887a0443cfe21e7c10f3d0479e043cec21e7410f390879b823cd821e6910f3388799423cc421e6010f2f08797043cb221e5610f2a08794823ca011e4d10f2588792423c8e11e4510f2188790443c7c21e3c10f1d0878e063c6c21e3410f190c78bc23c5811e2910f1308789023c4421e2010f0f08787043c3421e1810f0b08785043c2421e1010f0688782823c0e21e0508f018c780443bfe21dfd20efd0877e063bec21df410ef90877bc43bd811de910ef38c779443bc411de010eef04777043bb421dd810eea84774c43ba221dce10ee608772843b9021dc610ee204770843b8011dbe10ede0476e843b7011db610eda0476c423b5e21dad10ed58876a443b4e21da410ed108768023b3c31d9b08ecc88765c43b2811d9210ec808763843b1821d8908ec384761443b0421d8010ebf0875ec23af021d7610eb98875c443adc21d6c18eb50475a043acc21d6410eb104758043ab811d5a10eac08755823aa821d5108ea788753443a9211d4610ea184750443a7e11d3d10e9d8874e443a6e21d3408e990874c043a5a21d2a08e9388749043a4421d2010e8f08747043a3421d1810e8a84744c43a2021d0d08e8508742043a0c21d0410e800473f8239f611cf910e7b0473d0439e411cf010e768873ac439d221ce710e7284738c239c221cde08e6e087368439b021cd610e6a087348439a021ccd10e658873202398c21cc408e610873004397c11cbc10e5c8472d82396821cb210e580472b84395821ca908e538472944394621ca108e4f0472702393421c9810e4b0472504392011c8d08e458472244390e21c8510e41887204238fc11c7c08e3c0471d8438e811c7110e378471b4438d621c6810e33087190438c421c6010e2f087170438b221c5710e2a887148438a021c4d08e258871244388e11c4510e218871044387e21c3d18e1d8470e44386c11c3410e178070b42385611c2908e130470902384411c2010e0f08706c2383221c1710e0a88704c4382221c0f10e068470282380e11c0518e01847000437fc21bfc08dfd086fdc237ea11bf208df7846fb4237d611be910df3886f90237c421be010def086f70437b411bd808dea846f4c437a211bcf08de6846f2c6379211bc708de2846f082377e21bbd10ddd846ee42376e21bb510dd9846ec44375e11bad10dd5846ea46374c11ba408dd1086e7c2373a21b9b10dcb806e542372211b8e08dc5846e242370a11b8310dc0886df4236f621b7908dba846dcc236e221b6e08db6046da8436d021b6608db2086d88236be11b5d10dad846d64436ae11b5410da9046d402369a21b4b08da4886d1c2368a11b4308da0046cf84367811b3a08d9c046cd82366811b3108d97846cb4436562)) else (if pos < 6144 then (if pos < 5120 then 0x2d73096b88cb5bc65ad812d69096b388b59425ac422d60116af08b56c25ab012d56096aa04b54425a9e22d4d116a588b52025a8c22d44116a104b4f825a7812d3a1969c08b4d825a6812d320969804b4b825a5812d2a0969408b49825a4812d220969008b47825a3822d180168a84b44845a2012d0e1168604b42845a1022d061968204b40865a0012cfe1167e04b3e8459f012cf61167a0cb3c8459e022cee0967608b3a8459d032ce61167204b388259be22cdd0966d88b364459ae22cd51166988b3442599e12ccd1166584b3244598c22cc30966088b2fc4597812cb90965b84b2d44596412cb00965684b2ac2595012ca61165208b2884593e12c9c1164c84b25c2592812c910964788b2342591622c891164384b2104590432c800963e84b1ec458f212c771163a88b1cc458e212c6f0963688b1ac458d232c660963204b188458be12c5d0962d88b164458ac12c541962904b1404589c12c4b1162488b11c2588822c400961f08b0f04587412c381161b08b0d02586212c2f0961604b0a82585022c260961208b0884584032c1d0960d84b0642582e12c151160988b0442581e12c0d0960588b0242580e22c051160188b004257fe12bfd115fd88afe4457ee22bf5115f984afc4257dc12bec015f484af9c257ca12be2095f008af70257b412bd8095eb08af4c257a022bce115e608af242578e12bc5115e18caf044577e22bbd115dd88aee44576e22bb5115d904aec04575c12bac115d488ae9c4574a22ba3115d084ae7c4573a12b9b115cc04ae584572412b90115c708ae2c2571012b86095c204ae00256fc22b7c115bd04addc256ea22b73095b888adb8056d812b69115b280ad8c256be12b5d115ad84ad60456ac22b54115a908ad404569c22b4c115a508ad204568c22b44115a084acfc4567a22b3b0959c84acdc4566a22b320959784acb44565422b281159308ac8c2564222b1e0958d88ac642562e22b151158984ac446561e22b0c0958508ac204560a12b030958088abfc255fa12afb1157c84abd8255e822af20957808abb8455d822aea1157408ab98255c822ae20957004ab74255b002ad61156a08ab48655a022ace0156504ab204558c22ac41156108ab002557a12abb0955c04aad84556812ab20955808aab42555612aa91155388aa942554412aa00954f04aa6c0553222a970954a04aa442551e12a8c1154484aa1c4550a22a830954084a9fc454f812a790953b88a9d4254e612a711153784a9b0054d422a680953308a98c254c222a5f1152e88a96c254b212a571152a88a94c2549e02a4d1152588a9242548e22a441152108a9004547c12a3b0951c88a8dc4546a32a320951808a8b84545822a2a0951404a8944544612a211150f88a8744543622a180950b00a84c4542012a0e1150608a8242540e12a040950084a7f8253f8329fa114fb84a7d4253e6229f0094f704a7b0453d4229e7094f288a78c453c2229df114ee88a76c253b2229d7094ea88a74c453a2229cf114e584a7202538c229c3094e084a6fc2537a229bb114dc04a6d865368229b1094d704a6b045352129a6094d184a6802533a2299b094cc88a65c2532a22993194c888a63c4531a22989014c388a614453041297f114be04a5e8452f012976114ba08a5c8452e01296e114b608a5a8452d022966094b204a588452c02295e114ad84a564252ac22954114a884a53c6529a2294b094a484a51c4528a22942094a008a4f005274129370949a88a4cc252623292f0949684a4ac45252229270949284a48c252423291f1148e88a46c25230129160948a04a448252201290e0948604a42825210129061148208a40825200128fc0147d08a3dc251ea128f30947884a3bc251da228eb0947404a398251c6128e10946f84a374451b6128d90946b84a354451a6228d00946708a33045192128c70946288a30c45182128bf1145e84a2ec45172228b71145a04a2c825160128ae1145584a2a02514a128a20144f84a27025132128971144a88a2482511e1288d1144584a2244510e128851144184a204250fe2287c0943c00a1d4450e6128700943684a1a8250cc128631143004a174250b6128591142b8ca154450a6228511142788a13445094128481142308a11045084128401141e84a0ec25072128370941a88a0cc450600282d0941588a0a42504e228251141188a0844503e2281d1940d08a05805028128120940804a038250182280a0940384a0144500612800013ff049ff064ff4227f7093fa049fc444fde227ed113f5849fa044fcc027e4093f0849f7c44fba127db113ec049f5824fa8327d2093e8009f3844f96027c9093e3849f1024f84227c0093de849eec24f72127b7113da049ec844f60227ae093d5849ea004f4c127a4013d1009e8024f3a1279b013cc889e5c24f2a12793093c8889e3824f1602789113c3809e1444f0622781093bf049df024ef212777093ba849dc404ede2276d093b5849da424ecc12764093b1089d8024ebc1275c093ad049d6024eaa12752093a8049d3824e9402748113a3089d1024e84127401139e849cec44e72227370939a889cc824e602272e09396089ca824e501272611391809c7c04e38227180138b049c5044e221270e09385849c2404e0c1270409381049bfc24dfa226fb1137c089bd844de8126f209378009bb824dd8126ea01374049b9424dc6226e00936e849b6844db0126d60936a089b4424d9e126cc09365049b2044d8c226c309360889af824d78226ba0935b849ad444d66026b009356849aac44d52226a711351809a8024d3a2269b1134c849a5824d261269109347889a3444d142268811342889a0c24d022267f0933e8899ec24cf012675093398899c024cdc1266c093350899a044ccc226640933108997c24cba2265b0932b80995424ca6126500932704993044c94126480932308991044c821263f1131e8498e824c70226361131a0898c844c601262e113158498a024c4c22624093110c988024c3c2261b0930c88985824c28126121130804983004c12126070930204980824bfe125fd112fd8497e444bee225f4092f88497b824bd8125ea112f404979824bc8125e1092ef84977044bb2125d7112ea88974c44ba2225cf092e684972804b90325c6092e204970824b7e125bd092dd8496e444b6c125b3092d88896bc44b5a225ab192d484969c04b48225a2012d004967424b3632599112cb84965024b2412590112c704962c24b1012586092c180960444afe1257d192bd8495e424aec12573092b80895b824ad612569192b384959444ac412560092af04956c24ab222555092a984954444a9e0254d092a588952444a8e12544112a104950024a7c1253c0929d0494e044a6c12534092988094b804a58125290929304949044a441251f0928e84946c44a32225170928a84944c24a221250f1128604942424a0e2250509281849404249fe224fd1127c8093d8249e6124f1112778893b4449d6224e911273089390249c4124e00926f049370449b4124d80926b08934c449a2224cf1126684932c24992224c5092618493002497c224bc0925d0892e02496c124b4112590492c02495c124ab0925380929424946224a11124f88927424936224990924b88925424926224911124784923424916124890924304920c249021247f0923e8091ec248f202476112398491c4248de2246d112358891a0048cc224631123084917c248ba0245b1122c84915c448aa124530122884913c2489a1 else 0x369511b4884da3c46d1a2368a09b4408da1446d041368009b3f04d9f026cf41367809b3b04d9d046ce42367009b3708d9b046cd01366609b3208d98846cbe1365c09b2c84d95c46caa1365209b2784d92c06c921364709b228cd90826c801363e09b1e08d8e426c6e1363409b1880d8b826c561362911b1384d89446c461362111b0f88d87026c341361811b0b08d85046c242360f09b0688d82c26c122360711b0284d80c26c02235ff11afe84d7ec26bf0135f509af884d7b826bd8235ea11af404d79846bc6135e119aef88d77446bb6235d911aeb84d75426ba2135cf11ae688d72c46b92135c711ae288d70c46b82235bf09ade08d6e846b6e235b409ad908d6c046b5a135aa09ad384d69426b46235a119acf8cd67046b321359711aca84d64426b1e2358d11ac588d62426b0c1358411ac108d5fc26afa1357b11abc04d5d846ae82357109ab784d5b426ad61356809ab304d59026ac42356009aae8cd56c46ab22355709aaa84d54c46aa22354f11aa688d52426a8e2354409aa108d50046a7a2353b09a9c88d4dc46a660353009a9708d4b046a521352711a9284d48c46a422351f11a8e04d46866a302351609a8a08d44026a1c2350c11a8508d42046a0c2350411a8108d400269fc234fc19a7d08d3e0469ec234f309a7888d3bc269d8134ea19a7408d398469c8234e211a7008d378469b6134d911a6b88d350269a4334d011a6708d33046994234c811a6304d31026984134c011a5f08d2f026974134b811a5b04d2cc26960134ae09a5608d2a846950234a509a5184d2844693e1349c09a4d04d2602692c1349409a4884d23c4691a2348b11a4404d218469061348111a3f04d1ec268f22347711a3a84d1cc268e22346e09a3608d1a8468d02346609a3208d188468c02345e11a2e04d168268b02345509a2988d1404689c2344c11a2504d1204688c3344411a2108d100468780343a09a1b84d0d4268662343109a1704d0b0268541342809a1284d08c468402341e11a0e0cd068268302341609a0a0cd048468201340e19a0604d028268102340509a0104d000267fc133fc119fc84cfd8267e8133f2119f808cfb8267d8233e9119f388cf94467c6233e1119ef88cf74467b6233d9119eb84cf54267a6133d1119e784cf3446796233c9119e304cf1046784133c0119df08cef026774133b8099db04ced026764133af099d688ceac2674e133a5099d184ce7c2673a1339a099cc08ce542672613391099c684ce2c2671213385099c184ce00466fc1337c099bd08cde0466ec13374119b904cdc0266dc2336c099b508cda0466ca23362119b008cd78266b823359119ab88cd54466a613351119a788cd344669623349119a388cd1446686233400999e84ccec26672133370999a08ccc8266602332e1199584cca42664e133251199188cc844663e2331b0198c84cc5c2662a233130998804cc38466182330a1998408cc1426606133010997f88cbf0265f4232f70997a08cbc8265e0032ee0997584cba4265cc132e41197104cb80465bc232dc1196c84cb5c265a8232d20996784cb3426596132c90996384cb1446586232c00995f04caf026572132b60195a04cac846560232ae119560ccaa846550132a61195208ca884653e1329d1194d88ca642652e232951194988ca442651c2328b0194488ca1c4650a132830994088c9fc464fa2327b0993c88c9d8264e8232720993804c9b4464d4232680993308c990464c42325f0992e08c968464b0132550992908c9402649a1324b1192488c91826486132411191f88c8f446476232390991b88c8d446466132300191708c8b046452232260991184c8842643a0321b1190c84c85846426132101190708c83026412232061190208c80826400131fe118fe08c7e8263f0331f6118f904c7bc263da231eb098f488c79c263ca131e3018f088c77c463ba231db098ec84c75c663a6031d0118e704c73026392131c7118e284c70c46382231be098de08c6e846370331b6098da08c6c42635a131aa098d408c69826348131a1118cf04c6704633423198098cb04c650263221318f098c684c6282630e13185118c184c604662fe2317d118bd04c5e0462ec13174018b908c5c0462dc2316c118b400c598462c613161098af04c570462b423158098aa88c54c262a22314f118a688c52c4629223145018a188c4fc2627a2313b0989c88c4dc4626a131331189888c4bc2625a1312b1189488c49c26246131211188f88c47026234131180988b04c450462221310e0988608c4282620e131051188188c404261fc130fc0987c84c3dc461ea130f20187808c3b4261d6130e90987384c394061c4230de0186e08c368261b0130d60986a04c348461a0330ce1186608c32826190230c61186204c30826180030be0985e04c2e82616e130b50985984c2c44615e130ac0985508c2a04614c230a30985008c27426136130991184b08c24c261221308f1184688c22c26112230870984288c20c261022307f0183e04c1e8460f0230761183a04c1c8260e02306d0983504c1a0260cc030640983104c180460ba1305b0982c84c15c260a8130510982788c13026092230460982208c108260801303e0981e04c0e846070230361181a08c0c8460602302e0981584c09c2604a030230981084c07c060382301a1180b04c05006024230101180680c02c46012230071980288c00c2600212fff097fe84bfec45ff222ff7097fa88bfcc45fe212fef117f604bfa425fce12fe5097f104bf8025fbc22fdc097ec80bf5c45faa22fd2097e808bf3425f9612fc9097e388bf1445f8412fc0117df08beec25f7222fb6097da08bec845f6012fad097d480be9c45f4a12fa3017d088be7c45f3a22f9b117cc84be5c25f2a12f93117c884be3825f1822f8a097c384be1425f0622f81117bf88bdf445ef632f79117bb84bdd025ee212f6f117b688bdac45ed222f67117b288bd8c25ec012f5e117ae04bd6825eb022f56097aa08bd4825ea012f4e097a608bd2005e8a12f43117a084bcfc25e7a22f3b0979c84bcdc25e6812f320979784bcb425e5622f290979388bc9445e4612f200978f04bc6825e2e22f150978904bc4025e1c22f0c0978484bc1c45e0822f010977f84bbf025df412ef70977a84bbcc25de222eef0977684bba825dd022ee61977208bb8845dc012edd0976d04bb6025dac22ed41176900bb4045d9c22ecc1176508bb2025d8c02ec41176088bafc25d7a22ebb1175c88bad825d6402eaf0975688baac45d5012ea50975188ba8425d3e32e9d1174d88ba6465d2a12e930974888ba3c45d1a22e8a0974408ba1825d0832e821174008b9f825cf812e7a0973c08b9d825ce402e700973708b9b045cd422e680973284b98845cc022e5e0972e08b96825cae12e550972984b94445c9e22e4c0972504b92045c8c12e441172084b8fc45c7a12e3b0971c88b8dc25c6a22e331971888b8bc45c5a12e2a0971404b89825c4812e221170f04b87025c3412e180970b08b85045c2212e0f1170688b82c45c1012e061170204b80825c0012dfe116fe04b7e025bec22df4096f884b7b825bd822de9096f304b79025bc422ddf096ee84b76425bae12dd5096e904b73c25b9a22dcb116e408b71425b8612dc1116df84b6ec25b7222db6096da04b6c825b6022dad116d504b6a025b4c12da4096d084b67845b3812d9a116cc08b65025b2412d8f016c688b62825b0e12d84096c104b60025afc22d7c116bc84b5dc25aea2) else (if pos < 7168 then 0x3f6911fb304fd9027ec423f6019faf0cfd7047eb423f5811faa88fd4c47ea223f4f11fa68cfd2827e9033f4611fa208fd0847e8023f3e11f9e08fce847e7033f3619f9984fcc027e5c13f2c11f9484fc9c47e4a13f2309f8f84fc7007e3413f1811f8b08fc4c07e2223f0f09f8684fc2c47e1013f0611f8204fc0827dfc13efc11f7d08fbe047dec13ef411f7908fbc047ddc13eec09f7508fba047dcc23ee409f7084fb7c47db813ed911f6b8cfb5427da623ed111f6788fb3447d9623ec909f6384fb1027d8423ebe09f5e08fae847d7023eb611f5a08fac847d6023eae11f5608faa447d4e23ea511f5188fa8447d3e23e9d11f4d84fa6447d2e13e9511f4984fa4027d1c23e8c09f4504fa2027d0c13e8411f4108fa0027cfc23e7c09f3d08f9e047cec23e7411f3908f9c047cdc23e6c11f3508f9a047ccc23e6411f3108f98047cbc23e5c11f2d08f96067cac23e5411f290cf93c27c9a23e4a09f2404f91827c8813e4109f1f88f8f027c7423e3809f1b04f8d027c6013e2e09f1604f8a827c4c03e2411f1104f88047c3c23e1c11f0d04f86047c2c23e1411f0908f83c27c1a13e0b11f0404f81847c0823e0211f0004f7f847bf813dfa11efc04f7d847be823df209ef804f7b827bd623de911ef304f79047bc423de011eef08f77067bb413dd709eea84f74c47ba233dcf19ee688f72827b9013dc609ee204f70827b8023dbe09ede04f6e827b7013db509ed988f6c427b5e23dad09ed588f6a447b4e23da511ed188f68447b3e23d9d11ecd04f66027b2a13d9311ec888f63c47b1a23d8b11ec488f61c47b0a13d8311ec004f5f847af823d7a11ebc08f5d847ae823d7109eb788f5b447ad623d6809eb304f59047ac423d5f09eae84f56827ab023d5611eaa08f54827aa023d4e11ea608f52847a9023d4619ea208f50847a8023d3e11e9e08f4e847a7023d3611e9a08f4c847a6023d2e11e9608f4a847a5023d2611e9208f48847a4023d1c09e8d08f45c47a2a13d1309e8888f43c47a1a33d0b11e8488f41c47a0a33d0311e7f84f3f4479f623cf911e7b04f3d0479e213cef11e768cf3a8279ce13ce511e718cf384479be23cdd11e6d08f360479ac23cd411e6908f33c4799a23ccb11e6488f31c4798823cc211e6008f2f84797623cb911e5b8cf2d44796633cb111e578cf2b44795623ca911e5388f2944794623ca111e4f88f2744793623c9911e4b88f2544792623c9111e4704f22c2791223c8711e4208f2084790023c7e11e3e08f1e8478f023c7611e3a0cf1c8478e023c6e11e3608f1a8478d033c6611e3208f188478c023c5e11e2c88f15c678aa33c5311e2888f13c4789a23c4b11e2488f1142788623c4011e1e88f0ec4787223c3711e1a88f0cc4786223c2f11e1688f0ac4785223c2711e128cf0842783e23c1b09e0c88f05c4782a23c1311e0888f0384781823c0a11e0384f0144780623c0111dff88eff4477f623bf911dfb08efd0477e423bee11df608efa8477d023be611df208ef84477be23bdd11ded88ef64477ae23bd519de988ef404779623bc911de388ef144778423bc019ddf08eef04777423bb811ddb08eed04776423bb011dd688eeac4775023ba619dd208ee886774023b9e11dce08ee684773023b9619dca08ee486772023b8e19dc504ee204770a13b8311dc084edfc476fa23b7b11dbc88eddc276ea23b7211db804edb8276d823b6909db388ed94476c623b6109daf88ed74476b623b5911dab08ed4c276a223b4f19da688ed2c4769223b4711da204ed040767e13b3d11d9d88ece02766c13b3411d9904ecc02765c23b2c11d9504eca02764a23b2309d9084ec7c4763a13b1b11d8c88ec5c2762a13b1311d8888ec382761623b0911d8388ec146760623b0111d7f88ebf4275f613af811d7a84ebcc475e223aef11d7684ebac475d213ae609d7208eb88275c023ade11d6e04eb68475b023ad611d6a0ceb484759e23acc09d6508eb204758c13ac411d6104eb002757c23abc11d5d08eae04756c23ab409d5908eac04755c23aac11d5508eaa06754803aa209d4f84ea744753613a9911d4b88ea542752613a9109d4704ea304751213a8709d4284ea082750023a7e11d3d84e9e4474ee13a7511d3984e9c4274de23a6c09d3504e9a0474ca13a6311d3088e97c674ba13a5a09d2c08e958274a823a5209d2808e9384749823a4a09d2408e9144748623a3f01d1e84e8ec2747213a3711d1a04e8c44745e23a2d09d1584e89c2744a13a2309d1084e87c2743a13a1b09d0c84e8582742813a1211d0704e8302741413a0811d0308e8102740423a0009cff08e7ec273f2239f609cfa04e7c8273e0139ed09cf584e7a4473ce139e511cf188e784473be139dd09ced84e75c073aa239d209ce804e73827396139c909ce388e71427386239c109cdf84e6f027374239b811cdb08e6d027364239b011cd708e6b047354239a811cd308e69047344239a011ccf08e670273342399811ccb08e650473241399011cc704e630473141398601cc200e604272fe2397d11cbd04e5e0672ec2397411cb904e5c0272dc2396c11cb508e5a0472cc2396411cb108e580472bc2395a09cab84e554472a62395109ca788e534472961394911ca304e510272842394011c9f04e4ec272722393711c9a88e4cc272622392f11c9684e4ac472522392711c9204e4842723e2391b09c8c84e45c472281391209c8808e438472182390a09c8388e414672062390009c7f08e3f0271f4138f811c7b08e3d0271e4238f009c7708e3ac271d2238e711c7288e38c471c2138df09c6e88e368471b0338d609c6a08e348471a0138ce11c6608e3202718c238c409c6004e2f827178238ba19c5c08e2d847168238b211c5804e2b847158238a909c5384e29447144138a011c4f08e270271341389811c4b04e250471241388f09c4684e2242710c1388411c4104e200470fc2387c11c3d04e1e0470ec3387409c3908e1c0470dc2386c11c3508e19c270ca2386311c3084e17c470ba2385a09c2c04e158270a83385209c2784e134470961384909c238ce114270842383e09c1e08e0e42706e2383511c198ce0c04705c1382c09c1504e09c4704a1382309c1088e07c270381381a09c0b88e054470262381111c0788e034470162380911c0304e01067004237ff11bfe88dfec46ff2137f709bfa88dfcc46fe2337ee11bf608dfa846fd0237e611bf184df8446fbe237dd09bed04df6046faa137d309be888df3c46f9a237ca09be388df1426f84137c009bde84deec26f72137b501bd988dec426f5c137ac09bd488de9c46f48237a211bd008de7826f382379a09bcb84de5446f261379109bc784de3026f141378809bc308de0c26f022377f09bbe84ddec26ef22377711bba84ddc826ede1376d19bb504dda046ecc2376311bb084dd7c26eba1375b11bac88dd5c46eaa2375311ba884dd3c46e9a2374b11ba488dd1c46e882374211ba004dcf846e781373909b9b88dcd026e621372f09b9688dcac46e522372711b9288dc8c46e422371f01b8e88dc6c46e321371501b8984dc4026e1a1370b11b8484dc1c46e081370111b7f88dbf446df6236f911b7b88dbd446de4236f009b7708dbb046dd2136e709b7284db8c46dc2236df09b6d84db6466dae336d509b6988db4466d9e136cd11b6588db2026d8c236c411b6104db0026d7c236bc09b5d08dae046d6c236b419b5904dabc26d5a136ab11b5404da9426d44136a009b4e04da6846d301 else 0x40be0a05e0d02e848170340b61205a0902c848160340ae1a0560d02a868150240a61a0520902842813e2409d1a04d8902646812e34095120498902446811e2408d1a0458d02246810e34085120418d0204680fe2407c1203c8501dc480ea24073120388901bc680da1406b1203489019c480ca240631a030050174280b6240591a02b8d0154480a634051120278d013448096240491a0238d011468086240411201f8900f028074240381201b0500d02806414030120170900b0480521402712012890088280401401e1200e09006828030240161200a090048480202400e1200609002848010240050a00189000447ffe23ffd11ffd88ffe447fee23ff511ff988ffc447fde23fed11ff588ffa447fce23fe511ff188ff8427fbe23fdd11fed88ff6467fae33fd409fe904ff4047f9c23fca09fe40cff1847f8823fc111fdf88fef447f7613fb811fda84fecc47f6223fad09fd588fea447f4c13fa411fd104fe8047f3c23f9c11fcd08fe6047f2c23f9309fc804fe3847f1823f8a11fc408fe1847f0823f8211fc008fdf847ef613f7911fbb88fdd447ee623f7111fb788fdb447ed61))) >>> (21*(pos%1024))) % 2097152

private def edges (pos : ℕ) : ℕ := ((if pos < 8192 then (if pos < 4096 then (if pos < 2048 then (if pos < 1024 then 0x51bc00001959f4b08a87e9421ca8db519ea2dd46d28d251b2a35146c000051aa107946b28d7276240247e993f02a320875469810f151a100d468807f51a008089cb057d519c000002da8cc519a022003b28cb518ca32546501691c22103146400000134a31c0cf8faf0bc0a315460a8c4016aa30c1fd28c20e12352c0000bda5180a2f545f8133517c0afcdad8bbf5178a2e945d8415232a00000e1a8b900daa2e01c2a32907e2a2d804881570092a2d0009a8b301d6a2c80b00dae0fe6a2c14572878506a30cd45790d72fbea255456a8ac5144a2ad453145b5154a29d4548beb51504fbca0093f8296a1075452a8a40c96122422e28a304264e9c0000c215142a26d450289d513ea278bc2800010745df025b289c04b65dcc5df289a0264a2641322898084ca25d44b17d6101a60e4136a8945112a1f883ea893511a132144828921aa6a2447e49008511ea23880d102320e825d544604da51162305445084c12d840446152888510822bd443a88609a2a21464f8cf01236a20d44028815104258c5e80fb71200a1fc0d3906b00002f8943ea87a50f811dd43d859719ce00005eca87901e6433800007fb50eea1c1420a87550e6a1d864b091219f2a1d0dde842f50e40b1c45c287136c6114d437a86a50a0a1b80a6a86d50d6a1b06228c8d10aa14ac48485f150d2a16d42e286850c4a19d432286650ca3f006421131082814f5431885e0372a184000010550c0a17942f85e810ce12004e7a85d1452100806c006c50b4a14d42ca85750b005100d808a60b1ca15942a8843097ea15005107e00c84a148028846e50a20fc0fa08321509ea111427284a508aa13542614521008a12c105139e113aa125423a84802ac35283f9284601561a941fc80ea00eaa10c0122842081636b40afa840507ca0e141f819e0b0a3eb82be283d507600d941e00000a324e5400002015074065541c81f827183e9541b8012506c02642ef8bc75068a0c9413a83308ca1488271a8315060a0b061e053400fca0bd41700e1505a03f04e307e9010ea0ad415001b5052033d4140000057c6d683eba8260012a095412013b007ea08c0168090009022b9410a8054f90a08140fa812500e3254839a81e5034a07540e0c8c10a8229540d8911186414a940ca8165030163540b885d203225ad40aa81420d400003fd2813034c3ed844e28115012a04023b280f5018212c000280e501a22dc48404d05016a02880804d9108412f82c2280801e425883f4280601c0131c23228044fcea00d3ffa7e919dea008290a801500030ec2998c2908da9ff93fba7ec4ffa9ff13fc0bcf11fe9fec0a1a7fa4ff2320c0000bd80fe233980a600e94fe89fd8047a7f5035e4334209a7f34fdc9fc93f8819d200e00005f0a7ef4fe02f182bd8fad0a309fb409d0fbf000030813f580864fd405546a4840a4fd000b07d201944fcc9f353f2a7e44fa24fdc2f3847f08b69f5d3f1a7e24fb2035d3f0a7db4fc09f753efa7de27dc200ca28841c4fb808249ce88394fb408009ca04b54fb002602ef07df4fac9f4c03a27d504c65f553ea04522ef610953e900a10c820fe13e8003e4f9e03393e7025a2ee41f593e600114f96011d3e5006b4f920af4dac83ef4f8e9ef93e3001a4f8a9f093e2007d4f8610044e280fb4f8200d53e001314f7e07dc9c58bbd004600213de27a24ef49eed3dc27a94f749ee44520000109422b42630c8b4f6e9ec13d527b64f689ed442985291862241d3d9a7b219041fc13d8814211362f393d7a7ac4f5c9eb42678841097a30a0290046c4f56000007407e711fc118c06fa7a84f4e021460f800017ae9e993d227a502963394204a7a302722f1428ba7a14f200064807a79d4f409e7c047279e01ac1f782bd279c4f2e9e453cda79a4f30069480300000ff2160d3cc8fb5107041a420927964f2611d53caa79403383eb025a279201e22584200045a00f89e3d3c5a78e00569e3400001304f18064c7d18bbc4f0c9e293c480344f1003353c381f627141f553c2a78100209e113c193ed08369e08228939303fe9e013bf006a4efe025c2ee83f700e69df53be003d4ef60fb8bb882590044001d3bc27774ea6309c28f846b08b29dd93ac276e4eea9dd13b800724ee69dc880284114ee2066c7d584504ede02342bc83f64eda9da53ad276c4ed49dac25e08491080228c26284624eca9da13b380844ecc03543ee85164ec89d7803da7634ec09d893b087ef183c3204204275f02822f3441ba75d0270039d3ae275b178812cc47e83ff4eb200845dd812f4eae003d3ab00694eaa00cd3aa03ed271207d53a900064ea29d3c00c275001bc22683f3274e00549d34066274c03243e883ea274a000a9d25398083f4e909cf939927434e8e9d193a28c1d080e9d1009b8bc3089e9d0806e84bb4e829d0139f87e5106c22641ff273d4e729cf003d04614e769ce806a07dc09649ce139b2737010614541faa73500409cd0097273301961f4c5dd2731002e1160038a72f001c9cb8014a72d00d09cb00c88fa107d89ca800227294e40115d39427224e4e9c9003827254e4c034c3ed844e106a0ff5391807909620fd139080160fa4032938f800d4e3c007d38e80674e3804b45dc83eb4e34000d38ca71700189c60037844d00000fcd38b00154e2a019938a00c90fa20fa938900024e22002c1f48065 else 0x17b8aa9400000815548164555184e6203a2749550aa9354f0aa8154c2a9f5532aa6954f2a9d5536aa70000086a28bc40e02fa096f0c9c1620334848c552eaa5828e0fd52970aa5154a951b17dc7d34196aa925514aa455462a90551caa3ca0b084f0b58218554684f820ee00003032a8b01b61f8c3b72a89550002dd5442a87550a27b42808468550c051c5e9800000002a3d5422a810246aa0d54113b321a2465c5f28b55080aa9fc000011102d6a9f553f021f027c071553e013554f6a9e83858bca54f20e1d1958bc10180a9dc84d800000baa9d55332a7454d2a9cd537009354e4a9c41651b812016a9c15378fe737806d982bfaa6d54d6a9b02191ce905caa9a800001d724ba105d534008a54ce00000be8ed9081ca99552f2a6454bea985531aa6203423ec43542a6001da1fd473b0174015c054152e802754b8a95d52d816254b4085952caa581b603f0c9d50d4d0366056552aaa5253fea841529aa5419f63284682091d54a2a93d5192a142fd4a940c269844549ca8fd526aa4b548c1328a332a4c314e53255252a49211032a95240a3d548e51bcbf994c0548aa909521aa4420fe25dc64c09145482a900bf08a342806235551f2a39547a195951e2a3a547622a08710000118626004392a37546ca8e08758c5918585e1c4812a3504dea8cd51a1790190c60ec5fb2a31543aa8c1511aa2a545ea8ad5172a2d1216a8b02fe140c18a0323c67905245452a89d5140599204a4364623aa24544ca8942f9945d10d21934245865f5444a8844f18cb35440a87ca5b8bed543c08549d48ce95438a85950daa18543413b84272a1913b42330458aa1704f06278407aa15028c28ac5e92a13020ea8455090c350a5a2744272aa0f5400a8395012a0d5412a8300ac0d0d5416a8280d90fc21a98a8215032a0702e639d4206aa050094a8101602a03032e3e9c0001b5c540200bc29b0089029e00994ff29de53d4a7f54f929fb53eca7f043005a253f4a7e480e096e53f016414fb902e212241d94fa29f51abc249845d114553e6137089e098953e2a7b94f829ef1aaa30f86b3853f53da06ed4f629eb1f9643408998be453caa7a54f4004153ce026d4f30203272e17854f229e10070a78c00029e2083e4eec9f8957d044ea78012ea9df03f44e38bba9faf53baa6854ee29d853600248a91a9db53b4119cde88a97282aa76427b9bc827f4a75d4eb29be536470ac70da9d45384a754238045e53a6a72cddfa9d2539ea7345ffa9d153a0308cdbb8000471aa7380000443233e8ccd4e60000071e1c4c22aa9c9539420f0805043a5390a70d4e3a9c5538c5e647ee97d83eaaa710fd3082140120cd54e0a9c00aa212754df832c3e9812e14dea9b45378a6e881b8605537610a0c8082815372a6d94dc00000904404c00029b705926d94000051b536a0998bbf057e536604645788404536202002f50587535ea6954d729a90148a6b54d5a9ac05b67214218a9aa039a47e420b29a8534e16ac23ca9a603403ec032229a400a6a68c09a29a206467d0c0000bc05340a65d4b8299f5334a6794cda99d5338211400006b010f6130435c84945332a6601691b6e113e708840c29965318a6554c880ad5326a6502a408571b82a6482698db8125ea64003ba98e531e02fc3b683fb531a04f45e486a75316a61402e298a530ea6254c414541fa85468403298604184e804b2a984000002d94c1a97d52fea6054c107eb151ca60010f13b220da03b14bf00da01ea038d4be297b52f2a5e80880e120fe805a94bc297752eaa5d80e2119600001ff54ba00d152e6a5c83f1070a52e20e1919507d952daa5bc00ea96e000005846d7800017b6a5b00d4a96b01fc27207dca96952d0a479492907e12ec2308458296752caa5154939bc70000a5982c3102d2024a5614b2296352c41abc249845d28caa5854ae82c852c0a5794af940230865170db680001076a5714ad17e952b66ef840b97e052b26d9025ba9575292a5594a6a95352aaa5502c79075188c421d4a8a952191c242880da950529e40904b6a94e0a5832a461a294b5298215829f113b1abaa5282690d54124aa5214a38fb812c8a5180d4106c1f94a51149c29435284a4f067d10e15282a4f949fa9400b4243604bf891c1940a4f40dd113200001ff149d80f45274136c23c29391226325c45ca9375258a4d949829355268a4c443408a70be4a4cd49908440c9821c426006550914a4bd497183a101ca4b41371786113ca4ad494a92a08607084168a92801b21f8435329260158217c2cc29225248a48c01b938d03f2a48400e2920028aa47c07e89c717a2a47548d28ec51daa47029a8cf15236340c61ea919521ea448a5fa917523017a4291a9165228a454627940b0bf6a44c61593f90902a4440712910020c28a83f5290e5214a3bc519a90d5216a430bc78c222fae2fd5484a9055210a41c867800017c6a4180d88fc119d0a3e1482290351f8132548128ff5202a400a298bec296c20144eca8fe51fa08509d40c8551f6a3e84e808cb51f2082c9cf890151eea3d947884ed08cca3d5479a8f404ee6274213a8f204ca5df4000051a51e004f03218bc80146a3b8272084d029c0095475a8e051d436dc2a3846f51d200b9474004051ce014947328e351ca0659472025c2ee83e9947100d051c20c88fa107d851bea37145aa8dd) else (if pos < 3072 then 0x97cbbb9b5e58c80c9563181fc27207d14165804c013a00e962fac5e583eae4cdf29bca58bab17161f20773f867ec562dac5158b4b14cde9ac5958aa8fed62c2c5658ae5308dee23a12a4a8e6054cac540a5e331c61b9cf358a4159423912671dc6b141621ac4f5890b130278201d589c5fb162698613f7480516252c4b0a0429444282c490b24407851b1915588eb1102662c4632182c1562290a5308c5ff857e08e95884b0fc1972c4120187da56201fa81fe27d382c02c3d5876b0b961e04d51d00250ca3d2c345870b0e961c88592a5c000000008b3586eb0d480aac3636e0259ca6e843c5866b0c88258dd55862b0bca342c3020de6e090688349585ab0a16162c2b0d641625615054a5852409c6dd140e584eb089611ac26584ab09084e09ee210225e44ee08ce5842b0800d5951c1fac3eec5482c1e57beb07560b2bee02a2b06560e2c1b583433f4bfa94cb28e232d560c09e5582e5350c5d98a9582ab04d5fb1c3f58287264e482c125820b0095fbac111b8670b470eac0f5814b03960688470986b031605888f0ef01e042542c0858123730498ac075806b0180002c04580a46ccdbc8ceb16be8e3c6200000093eb0055fc2c0057feafe46488ca357fcafe95fe80001826afed5fe0e2f000031b51a38c252a6e2aac3938c2e48aa111448683a357eaafd02349039000000006292bf357e0142d5f9000009f246855f88526466a14755f7800007221c542a9abed57d8af8c0458e891a42af915f52beb1a30247d5f32be921feafa029c0d7b57ce39dc0000bdd0ab8af9436684960b7e11ed5f12be0030eaf842a08d570bfc3cf4207abde577a02e15eeabce0236af715eb2bdb57b4af5cc2c184f57b2af6051f8c9a316432f848b0a4811aeaf415eaabd457a2af495e998a01fbe7d806441f570000241083c2bcf0cb041084b82bcb579aaf300f092c10830af295e32bbf579000015e488740cd448355e384de240826755e283375788af015e12bc332062fe1005abc140dc208c6050340577c05205798bd4386caef15d3abaa5776aeb15dd2bb05772aec95dc2bb4576e00004430aa2576c46a95daa33e1142aecc000071e1c4c22a95d8839a47e420b15d782e6575caeb4e120fe839d420695d58220276844d55d480ee575003dc45e08c505a8ae995ca2ba5574604484ca2ba423303f355d12b9c5742ae740bf08e05740ae795cf8fc41c285e486a70eda0fecae695cd816c24bc1ffd5cc2b9904f424e80e32b97572c06647d9070c572a0e211960fa90344000002f2b925720ae0462dab9119e819855c78094571cae1d5c6ab895716ae30a0b90db0c0eae2816e9c871802ae20141979b21a4ae195c285ad1892ae115c18862000016d95c101cf23f62f995c02b7656f8adfd5bf00e556fa04903f68b5656f6ade80608c640d76ade55bc087d0d88addc09f8bcb0edeadd55b9017556e8adcc0ad01d80368adc4018859b037aadbd596ab551a0aadb95b32b6956daadad5b60cf3281a31455b505fd29a653055b3ab681a2e14dc73f855b08e2ad855b2958756c817ad5b1ab62283e183c9fd848356c0ad795afa39737b66f243618495391ead755ad845f56b800003bb8c631b96ad595ad2b5756b2ad6061f8db90a921ac42928c2d0000129d5aa2b4b569aad4d5a7ab5256a0ad444bc1092210045184c508c4569c06f089a0fcc56980108bbb025e569401515a4ab485662613851f08d61164ad1d59bab46567803d95a2ab3e5688ad055a02b4256865e68837183c1fbc80284112b3f066c7d584502b3d050464084082b3b5672ace8138178812ccace000001ce23f41ff959b0108566a0391599ab3402342bc83f62b3203543ee85162b300060acbc0cc2b2e06487d107d42b2c55f8ac65595ab225654168c8130d565652ac982cd2b275650438c65590ec1302ac95591902f5648453c6240d68124eac8558eab1e19f8ac80844ab1f227a4368687091e5638ac6c6510d5f5634150087a8d715628ac6158b804b562c03fd58a820d27422725589ab005624ac34052ab11561e1080bd1ab10278a5f649f92b0e2bc208c55862b050138ac2d584ab0a08526594145ab08560e55f8403ab0604504ef0a2aab045604ac0c133977f0bc4ac0410213980c8aabfc01caafe0582abf40fd938f36baabed570aa7655f4abad57caaf855e413bcc2b97eb55ee32f557b2af528ce62c4a652af428e0611557997f43150abb5578aaee55e024555778c99196827904ed88cd146aabb05238c360a5caba9572aae855d221cc3302ae655ce31684860c900caeab9013caae355c45e44675189f17eeab8156c2aa2554cab7d56f2ada09a870d5009aadd55b87ee4901aadb1c4a6f48e160e1c55b27ec049caad755a8aae556b190b2a5a11e956a88bb09961375569aaca55a221f156908a90d74ab415668afb559e7e9d567206d0876ab3019faacb18487d7c604aac9558eaaf556414792ffa54908d4aac3558c20f556280000888ab104429b78190e41055612abe471cab0555faac01b848cf4000082b1542000038ea3f10732aaf016e2abb5574708c6001c861032aae155aaaa9556eaad8bf10a982808237d55a2ab355606dbc481aab2000012795588930108c264d55780000720aab826111a05558aab442c05525556aaa880a0714466812e42daaaa805a6aa9c7098000 else 0x5c5eb8b85201862214c389d715ae2c3154410c8d5947b1276b8a571390dc2a5eb8a048b94cc193654e1713090e19ea32497122e215c466f746e690825c4461404bd2e205c2cb87d7089c372ffe710170f2e181948b87570e0cad1990b86d70cae1a3f8838c11a40c8921cab85cfb089ef5c26b854fddae14467e2a8d709109d23682654482ae1019d832d97072dfe1156b82d702ae0d0cd6b83062505b75c14b821013ae0915fa8054c86ae075c0c14c1040a07819a230e17022e005c06b8057011217240a728cc8fa06f1816b7fc1a09c9118b8b7f56fd2df35bf848384cf08c63934b7ed00f19165beeb7d16fc88b45bf0294846c2df55bec31943628c2f0a4e1334428adf202922f545abadf05bd8b7616f7aded5bdc2241202a3a247f81e0922fadeb5bc0b7a96f2ade95bd0221c5832de70e5031dd6f30aac475631b83c5ade45bc6b7881d20b6947e630516f0a456105ab77d6ee88ea5bbc1de51cc84a95bb814316ed839b5bb41c7c479add916c023856eb8125161e140d6eaadd25b5e50856ea2dd318a65624a61959b0c22b7456e82dbf09d0674ccbc95925b9eb7256e72dcd302219f4afaadcc5b9621d4c0419702854b72833a1460308eb71d6e4148413f0b7196e2148d5b8a61ac52dadc35b840a349e398a15b82b700bd294ba32ce2fe56df2dba13bab6f16de95ec10d818696dd86502fc812396dcadb55b6eb6e0a3488cf1402b6d827894062fdab6d16d8adb30cb2b6c84ea05f6146eb6c011995e317e0b6b96d5adad5b5809c8c1f00002f5c5e285172daa0214b6a414b19ca1024b69d6d280445b4c341c69585395b48b6596d1ada15b36b6886880d6a21dcb6800adad9f5b3c05d8dbd0d4f5b3a06d56ce02de1f8a00000000e785b34029d6ccad9836be0b0d6cb829f345a10ac0a9004d5b28b5796bf2d845b26b6296c92d915b1ab6416c714e75b1e755c6ef940f0a96b6316c58dbb0bfe1b5c24bad875b12b6202f686b328664ff56c32d85090a593c0001bef3796188d6c0ad835b043464749855d1e8eb600239ad7f0ade3a04620ad7d5af4b5896be2d7b212845208ad098c5aecb5e56bc011c5aee06b07de0af45aeab5a80df2d725ae8b5cc1a520d21048b5c56b72d705ade7da88381f5812d0b5b16b699041fc0b5ac19c200c1fe4b5a16b4828403a0b59d6b300f82f3844d96b281e25ac8b58c8fe0fce258420016b080565ac009816af83263e8c5de16aead565a26b3256ae2d595aae6f516adad5a2a4c7f34fd9101f5ab06f9854d20db215e164d6aaad545a62b458e7e95415aa6b53569b2d4f5aa45f6d6a8ad50372a5edcde12d4e25967124e7a2d4c5a7ab51d6a59079385cb5296a42d4900002ad4c62900d088c53796a2ad461bac0000398ad445a7e3bb56a18e395a84b5040002d4046a246f51c80ffb20aa000169f24b9075ab4f169c043d5a76b4e8a2b9b8c3ee6b4e49ec9fa927e8b4dd09a83535a6ab4c969a2d33277c5474ac00fd7207408a96982d1c5a52b4bd6970000094025c56962d2d13cc358569589325a54422ca390dc45a50b491692ad265a4e468870f102824d0269c42d04fa1dc8b48d69083925a44159880b094d5a4000002aa2d1f0b14b47568f17f60e2c8cd82c0ad1b5a345918404ad185a32272cdb8ad170000083c9d18a915a2a040568a04d609be22f56892d1159e202e42e4847c5a20b43d67e127110c6b43968201eb5a1ab424884ad0c5a166e0c869ad0a00001820a0c113f5a0eb420db406475a0cb4143311163206235602d72d035a0015096812d0139103fa4e758c0259feb3f46c2acfe24be2f9c992841959e6b3ed67d2cf859f210d0ed882f959eab3dd67b032f3e9e179167a04222d520915679017f1db600005ef2cf059c2b3bd6752ceb59dcb3b4745087e59d81b388261100124024a40778d7c59d2b3896742ce7031034884c1ace60346b38d672894459c81fdc79f0fb30ee01af00612ce059ba044d66facde04d24f40e1297810d54b37166bacdb02c8b36966c8db22f26b36010c13ac1c2ab35802f827b59aab3296692cd4038eb34c1781d4e1036b345667acd0040c4e68386acce599a08849da919959980e2566581fd27228cb416a800002dab321663acc321ee35cd6632cc405ceb3142ce05c003b2169404aacc259820b3004f2cc0007608f00582cbe58c0b2b8876acb7597a341965e2cb85976343d65d2cb92114358087b09821ae424a165b2cb0596ab2c9659acb4228e424c8720cac596235a48a8098b227cb2bc2d211592060b2b563e00435936b2b16532cab5954b29d6548271595017d4a0289d309ce0425652ac9f0200b291651948313eeb288114aca159404ef4a5c957f17deb27564f09ca00005e2564e020e274428b5646ac9a5926b26564c2c95592cb25ca2f886b2840184164a028c32cc20456492c9104645e90a2b15915920b238ac42c8f278c60f4af108085918b22964015eb59165eb4bed196f5912b2096442c860854b21c30c98072852b215641ac8409085f8c9fe19c9052ab20413417800c8cb1fc0532c7d58fc17b03278673091ab1ed63b2c6158f4b1e02199b8b58f24f3cde093f358ee7534177ac6d58eab1d002aac73015eb1c96382c710d524e64102ac6f02c6b1b810b93ab1b62b1b16352c6258d608ecb22842158d2b1956342c670584178cdb3ac66)) else (if pos < 6144 then (if pos < 5120 then 0x5fea13a82fc0aff5fe600017f9148613f4bfc40000211274a2d657f7804f5fdcbfb17f682f23aa03fad7f5821a275c3b757f4afe55e56bd097f3afe824e426a17f31c4a3870231d2031cfe5fc8be997e32fe35f98bf897efafd3116abf857f0246939488208c902fde5fb6bf5d207afdd16d4bf70c8ba3fd3936bf657ed2fd81926618d1d60c78388222457ea2fd65faa486101418b448c01e317e72fd25fa223d17e8099f241ebf3d00f8cae121ebf351d187835f96bf297e399d432f4bf24afb2fc810ec6774c2418120cfcbf157dcafa95f84bf017e22fc3346e6f0cdcfafc11ae843e08a92fbf5f7abef874e9cad2226bef01742fbb5f7444dcdc21cec1fd4bec97dc2fb75f68bed8166afb50d0e6da4355afb3054068b8409afb15f56bec17d6afaf37bc3a08814859d5f5c34b03632fac1ab2363c2af2faa03b43f3c9302fa8091ebe9c0df85431242be957d02f765e92456d7d22fa35f42be88c94a4c30000741d07295425f38be497cfaf9e0e6422217ce94612868be6d7ccaf9537ce80c57cd190e3f9c80591daaf985f2e411099792d55f2c4884e7a9c925f28be4c336127b37f260008a02f915f0ebe297c806cf5f1ebe3874a16595f18be3486e904d18ccbe2cdf81c2f5f12be207a8905f0f2a606d7c32f81075cbe140000eee2a60be0d7c21c262f7051f17c1183f372cbe017bbaf7f156cbdf97bea0dc47e83ff17bc2f7b5ef841c483d2f7a000041588582f79318c8d488df0e3a221492e84172f755edebd597b8af745ee4bdccb28239a21067ef04bd85c15ee01ad03122f6e5ec6bdb57b42f6b194abdb0de617e55ed4bda442d858b0ef415c17b3886d5ecc12a97b289575ec83d2093490175ec4bd649032f615ebe46b17b008e225982538c2d2f5e0e40bd744d8893c5eb4bd717ad8aa41c5026591a009695eb000001ce108c5eae42544b92f555ea045b57aa05b85ea6bd4862585d35ea2172881908645e9e19457a72f4d5e9426108b22f4c5e963a2c6c31326100225140f62f485e8e11f426baf465e8a138000005a6117cbd104952f43131a03e57a0af3d5e58bd0179f14855e7e32dca6689f913bc290579e2f360204bced79c0abf5e74bce41789d4f1806bcdc1159581277ebccd79aaf34023a37144f3af320228bcbd798af3006727d644e604fb5e5cbcb4000021027482bd40bb804e5e54bc757412f295e4abca10458de92d66bc9d793043e2fb87ea86842f245e46bc857911dbb427e5e5070b14f15e40bc7d78f1f7d2f8286641ae98bd5e38bbd574eaf1b5e34bc04fe2a0795e22bc6578c2f175e285ebcc512f155e2c672c5fd0c9c1230bc4d7890cd2160e2c40475af105e1abc117878cdb19febc38aff95935e14bc30ace14c45e1657b462a2f095e0cbc200000cc9236abc1c67b23491c62bc140000aad2a7233b4637af030e52bc08cc198095df2bc0177faefd11a0bbf8a47187514cabbf177d97ee1470bbe8501146a30a2bbe177b0b735dee915c60a83a521ccbbd1770aee85ddcbbcd7792ef03faebbc42431fb30c5abbbc1981f500c90bbb57762ee93ed6435085caeeb5dd481c07f992c317d03bdc0f1aee7000002e97732ee35dcabb90a740de00e7651cc49984a15dc4209509b03545dc0bb457522ed65dbebb7976d82465dbabb70bd3000000005478fba14585db4bb5d76caed827b48034af20fd82d542028ad2aed45daa08f49e89c895da6bb48dc694bb2c8e2fc4eb0aed05d7abaf9767aecb1818bb39766910129be75617661db21038bb297640dd75d922c65069aec705f4bb19762aebf292e633d7602ec45d860001760943d5d848d6caa593e347224fd400011c738a60000721854c0390baf175baea75d70baed75d2eb92f162a48db90a2f14165fdd75b2eb05d6abac4127aeb45d6635f4a080d235d644ff86de170d0846bab97578222276c47f5756aeac04d44668bceaeab5d5409f0bc1070e5d520e2975402612ef28cb9753000002dcba9416b0e1f0c00ba8d7510d620696ba840302e9f5d40111c24c2e9e0dc294741dbae9c5d24ba5574dae9a0684ba6574bae981a3453586e72e961a2243bc6b58d355d28ba4c0ae1f621aa0ba45744ae905d1c059574783033c2a10d574682df5d18ba2c6d99b7b5d1408649d68000000039e574400575d0eba1174302c45d0a0c9cfa39b605d0610b0d4882a95d02b9bd720ae805cf4b9f573fae7e11b261b052e2e7c5cf6429c660197109e4b9e573aae785cecb9dc5298c390a622d84286ae745ce0b9cc30dae7218bab9c433a942b000062ac14b865a5cdcb98d734ae6b5cdab9b02ca102015fcb9a82b38ee51884b9a173380c313aa1af57332e650db021fd73200000ee24e6c103ae625cb2b98572fae6003123cfc0000bdf5cb8b97972d81ad5cba29284f81149213c141172d01261f7a00005ac2e515cb0b95d72902735cac08d172a828e5ca8b94c9e4190532d03f8414281d15c98b941725009f5c9cb93c2aa903b0c24b9342fb95272844562972584e9280e6f5572483935c9000002d785ee5c8eb9197222e452346506433186095c84b90c54d8717466e17957202e3d5c7e3f1876e00b15c7c042c0542e3c008ab8e971d81b6030014e80a9ae385c66b6556d40cbf5c6eb8d8c2c8cfe29aab8d571a0a49317862cc8a8ae325bacb8c5707adf15c60b8957152e2d else 0x23e236d8d88059021ac6c00e98170635cc4f58bab1ad6324c698684b1ac635633dc63cb1aa2b3ac6a43c6b1a8394a8eb58d3a47348c2c6958d1b1a41a5a34fc29db1a06336c68835ab1a11d061b1d8cfb19d3c3e53ed8cf1bcd1be6c6702a69bdf2822700d8cb319a632ec6658cc0d1b29ae373c753855f632ac650e5b86010dd6c64c24c8dbd6306c644ad7b18c6320c6398c786d918cec6343bd94350bdec6258c5b18a0c26562ca11b1886308c6198c394e91bc2c6143cf94c50000511c9ff84ab6304c5f8621b18163003a547a4b17f1eb615c58beb17c62f0189529396512e2ec5eceacb17a3ad631558bca3bf4736c5dc31b84872cc6c5d8df89c9362e8c5a98a2811e62e6c5b58b8b17221742c20842317062dec5b88542032404064604be20e662d823b058d316b41a83fd18b4b15c3254c5a18b108c862cec5918b3316514a8619000012d6244445298b1834c3ed844e18b0b15e62c026818af89b2242042598ae81e425883f418adb157629467798ad0a4262b2c560c3b0a6630a423698ab314f62aac54814c315462a67df80001840401c5f098a8b150320c0000bd819cc1fc4c53813a314d62987d68518314b06745e3057b3149628ec5201551a921028c5180861f48065045718a23142628607008b7098e628201618a00286627e0d78bcf11fe03a4c4f90cd08266278c42981ab13b624cc4e92352410480e744589cb12f624e73d989c3131626cc4dc8a0904e250ac4d5899313462666904e139ba0395c3a7888a313037d01b41896b12e347021dc3443129625871098958946211ac4a86c80e8c130a49a989405c222ee40cc2d3892b624ac461890b12362488ff91db24cd62448e9126224196240c47588d311f3038c478dfd1c4b3860c470432b11b2cb4742000012736232175093e09a9621ec45d88b3111117ec4558893114622641ec7a90892309241803cb31100f0825cc4ac310e621813858869339393873fc657b10b266026ed884b0fa6138c2818813108620ec41833f9fe13f68c4158821813000062b18818c5e33ce6754fe7b10161f6c40187e30ff61fc8230c90b0fd2432820d014a07a259a313096f85cb6184c3e587c30ef61a2663587bb0f161eac3d8b049972353661fd87a30f261e67eacde21f873752c3c0af717ef37acc3b9870b0e961d6c3b5876103c3fb000009159dc561d44744e2e80001c9ac39587430e661ce54a0cc216000cec196d871b0e42fcc5ad0bee800061c48e4822421a361b0c37587030df0c38c378822990f2858c3702ab197b61b60000c0530d961b4805cc9998a3372ec35d86b30d22bee5af4aaab0d52ff0c350ede17cb61a660951b298d94b020f0586830cf0b605ee4e450e20619ac33833685b96198c32d864886e2834481d86500000c1460048d2062e6190c31c0000394618c1949861b0c56188199054e071846701925860b0c0615e15110779543617ec2f81d78ef81994c2f585e111d19b82dd106eb0bb616ac2e985c8c162162415d85c30b621ce000185ba4581ffa2df525d98c7616838ed8598ab761640000861910b6162437985810d546a646fd85730ac614e165481530ad3f8c3b986ccb0ab615232998550eef129ec2a0287102116c4c299851859e614ac29064e891916d623d48b2b0a203dac2846c3932717d2c27c054b09e613a05bc39e08890e5402ed84db0773ac4c2698438a390e66c26584c308f6118634184a3097387251d184b309528fa51880001c5428d6c24ca4c309229e4c245848154c28b28d71847308d0ee42200bc1970e1016c22c128308a1c88c22184493e447ea4720a1f3086610ac1fcc2d86be6108c20984030834292569846889346102000037121402b2837a81358a0c60fcc1e583e882f60f6c1f04cb893d18e0c1e928f03b860f003103a284a260ecc17983ab07360c6825583a05681e02358d839306560e2c1b8491307060de54e888114e01bb0c1b5833306c155cc1ad83511b6000034d983480001a48c19d83418be1afc38c91a50d511ab400001d3306403143f1c7a0306260c006dd8308d1221e035b182f815d22a643e46bab05d60a6c15582e305b0608547cdc7305a60aec16182c93d239da87f421f836760ac785840eb054039213cc248305260a0c0dd8288000047c3f64b24304f6088c0e98273046609ac128159b04b6098466cdc29b7c1c2ec12582430472f2a39e8d178bfb35ea10b4170304505d20a85821304304fa4edc930b04160800b38db98a93607e0b5d81f02c5607ac0f0db5070f60760e2d1979b6160720000111b03806627d44356303600c229bc348b0336022c0ad81a039d0686c0c98180b1160623400669b02f605c091cfba94bc605ac0b09eda0712d562fc981530156052c088081b0266050c09c5601531213e2b258128b236048c08c606a13706aa13f1810b0166040049d80fb01c603cc0746e309e8235a0000471b01b00001c844eb301a602ec064525b01813e22a9471489cd4682277c00005056028c04c08a8181602402c80bc01db6020c00d806300f601cc03411615822f4e4f00af2b00b600a80ed804b00a299c528421b0cb86010c01850ab0073b663010f3c830d600805986da1f636004bff57f830011406bffd80018b51982bff852e948f30dabfe57fe2ffb046abfe814799692792bfe17fa2ff75fec0becfde9408) else (if pos < 7168 then 0x40f676f4b63862f66d4cd899b4b36866c6962ccf8b36730281a00c9eb3663fc480619b2b364246a8f251ce12080cdc67599b0b35e66c0cd7ccf4191033be41199aeb35c39286008dfd85ba66b4cd559a1335966b0904466e8d0166aecd585baa47448d6cd2d9aa3353669ecd48874208466a0cd44c95800022de80cc658334e2176cd3491192d766984b804d9b34a66927424626b3481df2cd1d9a2b34624fa935c9a1b3442662cd0d262a462476e175496733410b5046059a01fd02068ccf999b32a66554cce599e9d126678ccec4c79c4c3a004a1884bb33a22f049d04d524ce6670ccdc464a41a267490204de33356666cc2595f1bd766688378b29332f6654cc61999198e6662ccc0d1c9be0379c7881996332e4054ccb525e0ffe66567ed523e8f656652cc907a53327665083e48a5b325664c4ba485923ae0ae4881d990b3232c14cc8881e99074a62cc79990331f23b6614cafc331c663a803cd52b31b66327fac000331a35fe8e4d2f28449662ecc50815b316662a3bc1073908e6626cc45985197c66246ea8dcc330f66205fe4d4e330e2abe638d986b30c00006ecd9859c6746de6f1529403cb65b4cc21983b2ea660ccbfd982b3016608cc08c56972166068f011ff982f0f52cc0025617e72e30cbf997d32ec3b8ccbf597d96be3268cbf11fb17cc387451f997bb2f91330474997c093e30b8619597b32ee65e8cbd4c4000002458cbcd97832f20000609997898da30828d9997780001c9c61280001c5e4348cbb52c10830435acbac4d095560784cba59709e2965d0cb882d8b2e565ce70359731a4b3982746cdf932e42cdacb8cdd09c8b39ee506c332860b65c00a1d96eb2df2f3ecb789311f883850cb7196d9cee2f7447fcdc332d965aecb2d96c20f02a88151449632d6659ccb5596a0f5c18f463219698e3c224ecb4855c111e65a2cb40c91110c659e47011aa1139659acb308308b7e228400001d832ca6592cb0c7a9908511eccb208b332c7658acb184c30fd12650cb102e60da31b34cb0996032c116d8329c4acb2bf03dc48686c432b5657acaf017532bb656ecae995c165b6572194cc0e886f2cc81df031c0e84656c6fa493586266568cabd959b2b221be1e5d95880000b3ecac06c891151d3e72bd95732ad218825f595632ab22a843e86bb115d0382caa408b32a8654e2b0466589e01612ca9592bb2a46524ca8c66a0b1b6544ca6d94f15b9654250b5950329f2c265630af79424653a0a6594e029032d40000bd8b29a652cca5d94cb2980c3a65cc33b99973016000030a329565284f28ce6b293046c5ea0af3329164e4ca41946b27942a6ca3d94714cf4282908c65ca3a56514ca3194584eb2812143d944b287651075b0ad38deb143e52ad943328364f8ca159421d6329324f9522cb28264fe305ca1fb28065028d74aa694f30000472593f1c9d64fa52f4a63251f170ec9ec1dcb27a00003914c68800038aac9d993c06e364ee17e45b1b27564e6c9d0506970f17e631a0128b27164d0c9bd9380b2d43363039936b26e04ea2954908b26964d82811935326b323242a4a480a5e30dc290d933b26511a4c998565035f2a6480f0a51326464c4c96993190a028d8808450b3261073cc98192f8a3a235c0000472325e0e44c97400009f21c54c970526325b154c8d080000a3164b204a192c05062f1a2d6992b32466490c94992ab25409e8c94c27e9d5a2824c94592732503eec5480569b24f1ac829e5926b24b64982a50fe39f5b2a0ac92819d9b74649275d457b8305648e07282e181dc648ac91191316ac1fb4c90d91f32411bfac908fb20e1805f8c90191f827e1dce180991cb23d646430142a7323c6474c8ec16c13b8258a4670fb6b2386466c8dd91b17961dbcc8d591a1db41fd86a4c5fe0d370556c8a1918830e6456c8c1916b22f645c0e301991e7a103cc8b01949f494660c8a818b9e1764527b7421bb22700000890fa90710644ac88424d32240880c88d9110eb1251e89841b8b22000c41bd42b0321e639cc87590bb1f0643870c4e02321b643208fd90d09fb290e565590c02f33aa24f4d90b320c6422c85590a152928ea24d590985576424395cdbe8e7b0d6cc840344b20f641c37d036402cf641a1bb0368b20b6406c824a24320a1126518c3d0320805c2c81c689b2066408c8146b69ca621e23a58697320263fa0e54491b2016400c7f98ff943629f872e0db59c430ee6c7f18fd84910e9e22058fd31f91c420000251b1f863eac7dd8fb0d5b1a804694000069b63e8317d8f8b1f30d5a2a758f906bf46721c643c700c563dec7b58eba09f63dc3470a6c0dd01a14c7a58f615b063d6c7a81169583371e4f04b24b1e863c8059d8f3b1e61e1653a86e3b1e513d256786f131e363c41cf4638b1e1074e62fd8efb1e01d1a34958ef0aaf63ba440c6bfb1dc63b654ec6df31da1bb2c7618ec94e1236e38cc6daa34b63acc7540bc89d70f0a15a58ea00b363a6c73d8e931d10db4413d8e8021b275e3d047540947031685298e6b1c0636469098e631c46396c7218e507341e04c72504b1058638ec7184450746638a0da10ff08271648c70d8e131c106ac4f7106aa1381fea0d118df80bc637cc6e815131bd637806084a808ed637607941a682486372c6cd8dab1b8636e1a498db0a7010f03f8cd1831b405686bd840a8b12 else 0x6a5ad4b1a958b0a1488d4a819e1f5c15f0d4a1a91b52709fcd49856eb52529465341a92203d410ad489a8fb521159632e9a900ccc142ed4781879e7b180cd471a78351b6a1cd460ee8351a6a32663d29da1b76a28d449a8bb51614acd45490918544044315da8997190c728e99a88351116c81974b5fb50f0a205fc48e9b50d6a0cd429294b50c2cca5cada85a3c148c68119a84b5076a106228c8d10aa30f029a1a82b4fd3b8ed40da82242d18305b21a813501393c609da8034fe434ad3fd22d17cd4b062e45a7e03c369f6d3e8c9a922d69ecd3e5a7c00002aae629400034f7316e62b9a7ab4f43126582da79b4f169e40000c40a36731b6717c0000e4f69ded3b5a67b4ee3c667b9cf10b4ec69c0d3ac3331aaf3d1ad3a9a7334e969ce7efcdec34e80c1840f877405c40b645ad9a72844a69c6d390c7697fa69c40001a709fad3f6c55a51ca204f69b4d37da6f34dc69ba4a64fc49c8c23cad36ca0e12cf3fa2d35da6c9dd969b06a74fed1dbe69acd351a6934d53f908de4ffaa26b69a67a110399bab69a2d340e389f9b4c920f55a6734c9699ad330bd012c669964801a651f6e40207e49a6402883f006421a59b4c6698ad2d9a6234c069843be9a61a08e1a70d30415193cb3462d2fda5d02ac6976d2f8697b4bc697a729c74b94d91ba23a14364b4b96970411c1a2b4b7030639603450d0b696a08dc49fb4b41a3a05c5a54b4b26962d2ada5834ad695e378cac6b4ae2b3e53ada560357427200009eeb4aa049250dc36db4a869462c4da53b4a60efa1adda52875010f2d290445869c6944d27805eb4a112a2d281a4f873e4140510078610590e58d275a4e07351b7e1e3da4bb462678cd2681dd34990798d2605b68b760762d259a47b464692ad251a480ebb2b623505a499d5b69243aa5a4886ff397253f46fa86ed4152d239a3f06e46906d231a4695ba3720d22da44093669146e89a44a10347ee7471a43b486690a7134dc3800024c653886ed0dfe69088d307470d266900d209a408d1439603a81a3fa097482424b4ea9347268fa27cc3a3b47c2b50d1eda3b347a0eb2d1e4ac234780000d1dd1af1c5627cc92f5a3ab474468600006f6347300001bd919d233168e0d1c46e415963aecd1bda35346e1d64d1b1a36996b3732d1aca7a1d6441be43c9a34b4680000d1948d33467235ed1988cea35548121a4da31834e41d083e9a30b4246866d181a2eb43c2e44d17da2f1830309622503d521ae6884d171a2db45368b0d169a2c8987228644a1a2b895a68acd151a2a8f6648fc41888478f542cb8d149a22b44668a24771a28344b6892d139a279c44386470a5a26b44c3fd88dc0e341e2a6894690ce61181e31c8d120b37344734987038e1d947f3600d111a2186d236126ed110422112412d105a1f343f68807014e4a9c170f668f4cde7b43d473a12b5a1db4386874d0e46bb9d0a222c43ec6c93437686c0bacdf09a3a686a48fce65b43439de6955a13b4326862d0c0b3b8627685ed0a9a15b42e685ad0b0a48997d2bf22814a4409fc68524f0811734282f767ddc9ea09e1684cd09408b8ac213d4d08da0eb3df6844d0846391614683ed080d7b93b926525485a0f15450e22d061a02b41c6836d06924383a868320e592120a20682ed049a0a3415682c570caf3a02b3eca39f1a09827f28263d2da08b40a68166661a07b41028ec5808a83149a681c543da06b40c00003918c69154e05b2594da04b408298e51b5a038225680c6fccdba9ede6808d0019f8b4016804d00c6c00d891e0635951d7872367fecff59ff144918f683581b00ad467f6cfdd9fe18c900001b019fd33f842bacfe44a40e341cc285502b533f667ea852c469b3f467e463019f98e3d3a0229c463002b52da2cfc19f3856167de0dc8a5633ee67d654cc526b3ed1572cfb10ff86301476cfa854ab3e92a78cfa1162831867cccf941b485732a54cf8d9f233e018d2441024d8e2267c4cf8470c871a23820e34252018c4284cf799e981cb67bacf547b7b3db67b85f1053d33da67ae0e7d9ec91ca330ccf60f0c1b7e67ac2c045418e2b154e50959ea164a0522cf419e933d103a835b817133cf67900ccd9e733ca141ccf34703b3cc67960dec78a91b867920948b880882153c41419e3910d018ccf159d6b3b86788cefd9e133c325d426d19e087981b48cf008aa927e4a64cef82ddb3bd30ba26659de1560677664459dd1aa64032cee52f30831676eced00bd33b6676a2c9466a986f14becebd9d99d7f676409019d882fd67600bd0eda96ad675c04808598ef125e6ceb19c90ab06756ce959d488f767542cb847733a8674e3fb418333a603ba3b7cd4a33a46740ce8c3018615217823719d101e64338ce8513108282142ce7d9ce339e09ea330d9cea52011ca486d9cdb3976734ce64c918b5b6730141c9481167672c04a59cab3933ea6ce503ba081f24ea26ac2e6b3916720ce283c3054f1638ce3cbd4b38e6718ce3459b8c0f1fec3f6d9c58fff03dece259c2b38808822ff59c3b3861fc85e5c7a1338400c615603d08b88411ace0999fb21f0e56cd6d9c0b36b6700cdc99bfb37d66f4cdf8fc89fac66f8cdecc5b0cc230ee299d9bcb3770cb881159bc17c340e4cdd99ba188966ea7ef8bf8337316007dfcc521fd966e2cdb19b8336f3d066614b00b36e18ac773d9b696b5))) else (if pos < 12288 then (if pos < 10240 then (if pos < 9216 then 0x2d71b7636e811cc54d056636eb6dd40dcdb748b4144c63041b7336e7149c1420585b6e50254db91b6f36dc6dbedb8db7136e12144331071636e023602c091a20af96dba4b644fa0ef214f6db6c3920ade1550db11b6cb6d26db0db51b6bb6d60548db5411c13cc352adb4c0c20310068cdb2db68b6d00482db3c17ab6ce34bedb3400036cc3aa66e8c9ea9e191a3cdb29b6336c91b26db2069836c71ba475b8a6d0eaa6d8a445c000017b6d44db0db5eb6c26d7edb0412536c006c24f78000219d6d7c0d6109d17c56d78dae9b5536a36d7676010b395b22b2edad9b5cb6b80dcadadcb3c1438303edad5b5698d36d68dab88e5b6b36d640000aa7b6b16d60661cad0158e2b0adabd1af95a938ae53d4723a1436d580eecb6db6ab4a424f9db54b6a70c6253b1b5413c32e22da99b52b6a42912580c6f686dc2cba094c4fe8de4045eda85b4eb69f6d4037245bba0a11e1ada784f58f556d38da6800001216d3642f507494a400002c9858a3699163a2861b4bb62d6cf6d9f1b4b36956d0493649a2b68c6d28da4db49368e33e686e1b48b690246e64fd0d7b68f312890b85c918556d1a902847c368b6d08da29b4497234b3e94f1b44368730625cb1b4336854b1a91912998c7c315eda0d1e587ab6cfeda04b0f3680334467f1b3f0682302cd9f4d0299d81a4e0a6db2d367a6cf2d991b3c36706ceed9d887e0d786cea0bb1b3a12496ce6d9c5b391b88000073c0fc512c73ede0000932366f6cdad995b371ab941ae6eb1b3636691280d9adb3520f2413088007fbb6676cccd9a0bd99a321b384b881a78e6206d4079db31b6626cb86a78855b6610d28d981b2e82b66cbcd97c7f29af822403c108240a726cb607548ab05bc6cb2d91db2a36586caa6e45b2b36573c446f88fe4964b4166589c2e2b6536c92d949b28b6501a2a742c75e06ee6c9ed938d1d90f31aded935b2606ca39503a61b25364b1cb23a8493f9cb11d0cd92017196661becd919b1b36456c861cb5b2212a33c7a7355b2136416c6e72e8a7f36406c7e3604a9e8f1f6c7c376db1c94e36c7a39f5b1e363b220a63048dcb63a469a3a3db1c0ab11cd638d523b03a920a2d8d1b1a85590c3ed8c5b19b6320ad63d786a136306c5e2524774942f6c5c0634dbf8f436b9cd8b1b15b60c6c50d8a897eb6294154843501636276c40d898ff206706c4ad88c46eb6240e9022303ad36226c428b184148a8406f8646db0fb611229ad879b0e361d332077689098a5723a8d86db09361a6c2cd851b0c3619326c7180c84b61733d48da1b0a922e31045830c7736132ab06370728191200000f11b08360f218c2e00144b60e244ad834c9691716c16d7a5af8b5fb6c14d7f5011b6056c12d82093b3607406ad818c2f205041c04b41b0236032438d808a4036006c0280451bd35ff40347721aff226c434c4829afe215e4298d7e5afab5fa41f68411afc35f7265470f0ce79b9a6bec5e84c021fd26be4d7d0c6535f332487408aa323562402d7c1af6b5ef07ac71c9af7156a3fecd7b039b11e66bd60ec9af50e3e23842ae9af435d86bb26545af235e76bcc26d5af296d230504bd1af0b5e34382d788d539ab0200089d5af016c06bbed771aef17ce6bba7e7125f23f83d1cd76daed08324c9496102e70b382306d751aebb5d56bac3c584a9105a11ded74dae835d16ba44a68975910e133445a1ae7800003e036284d635cd6b4cd6cd1c1b5cc6b7ed720dfeb5ca6b966034af8b5c92a565fecdecb5c71106d715ae31bf42ca8d71049b9cc36b84d70ce8e8000392c7235ae09fed6b808dc4f15b5be6b74d6f454f941d6b7881f5add903f393e8825adcb5b6234ed6e1adb8c6128ee65d5adab5b43f6e388d19d80000eead6c9ad4b5b16b5c4775ad803df6b5e63dcab99fff6b5a47bdad603cd6b565584c72b5aa38f671a5ad403976b4e1d443b1871b4ca6d695abf35a46b26d6882d9a21b6b4695140001e346b2ed684333b59d6b4015d1acf860d6b3c175c31d359c0cf28e9daccb59b6b343d30999a3b96b301444d80971a1b4ad658f743595473cd6511d804ae6b24d645ac0249149d6931dac6b590381e3d9dac799ab6b1c6934dda8b9b6b12d630d89b58b6b148f0921b8c194a54916dac407bd6b0ed61923f91296b0ad605ac217356b067bc52f3b58226ae9ab51678f7947bad5fc000166f472a112dabeb577094ad5f0639b57b0f44d5e5abd248820c65129abc15101ee05711ab7b5761c10d5d5ab8b5746ae4d5cc3cc8b6500001df83c807006ae01a75209878712b6031c360b56d6ad2d26da63b56a6ad867a5ab5a07c3fc691d4970b5686a7ad52526335676abed53dab3114c6ac0d595ab212d86ac64cc9ab1356148d8933d270934d406842607aeb55b6abcd571aae992c244845c08c109906ab4d551aacb558196283c5aab8cde26760001aab24d86aaa26f49a2241b6aa4d54c6cd911f206ad5448c5b55047701759aa7354c6a9a2dfc87490c56a964579aa505a93a264a1c8bcb5486a7ed51daa335422be06031aa286786a88d50cb0e99a1285c6055aa0868133f6d50030f19d732e8d4f814d19ce00005ec9a9e351d6a5cd4eda99b53a6a72d4d12ca99f26a7064f9a9bb5364b186781a9a923647949000c3309a24bde651da98b53237d400009361d256a60d4bce7c180337f819bceb6b529 else 0x1d20e2a8b579b927150e29cc6100001d8ce2980000e3671480001c52953e1dd48d3877094e4714475e0ee90ab21d9e158c18d0350713ce255c4b389d7130e26dc4e22641ff0e268000105271323fbcfb39ee01e88e25cbde9e1a15ac0ea9c4a38930ad83770b45b8920c40e2440c7094a25243ca5c38b88f711ce205c43b88c711a524c503b88b71145684a768de571120d65c441ac342766eb5c433883055ce215c4206ef2caa599ce038df771040dac125868c7100e1e411cb87f70f4e1f9c3e1cbb70fa7574a1cb87b34c04f7d1009d6f29fe3aadc3c387670ee605cb14031114e61b75c3ab874056ee1c9c399430000069149e69af970e0e1a5c28386f70d4e1b5c37150800000000787386c162a8385c35a15641446ae853e386870c40dd1c31b86770cce194a6d8dd370c8350d23b8f5f0f223d35c30b85b4168e181c2e385f70bc2504e08105b12a6e174736000000001cdc824869e70b4e15dc2c86f870b03674b6512e370ace150397209070aa83cd04cb85370a43bf07000f050000e1448908347709ee131c26b84e1e401d4874386cb1a3ee12c69d0000030ae125bfbb8482b66938c9a7918d708ee071c21b844708ae1190cf17c642e20000b729dc931062b35c21383a7046e0f9c20a14d70802c9dc1f94a52b3080fdc1eb83b2b78e0f0afd997f30e26668b0b0a617072e0d1c1c3835706ee0d8ac79d814a56512d1e187a3705ee0cdc190a197062e0c04ff1d6629385228b608ac43fcae0b81e29de47058e0b4b0691d57054e0ac917955933d6e0a5c1219377050e09c00018dd32ece098cb6b82546d26644e3080001ca2e089c0f96797042185ca13b8202e3618ec33d381e0e921b99c0e82931420e06dc0bb8194a9ee068ae2973f2baee0601b11f8233a085a1c0b38020c64e055c0938143bda66d4fee38130e805b70c14b8117016e014cc4380e70206765c07a1442be4e031c0698d42c087160af4a3604396e0286f73809701053d8ec53806700e9488be793e84b0a5739c0203bc2b54e00c8e615501c90e005bff144270006038dff37ff3b805ae1bfeb7f96ff8dfecbd597126ff45978c100000434edfe012a19ac2d04dfd5bd8b7d66fec934507537e36fe8dfcdbf837e46fe48121bf8a024410e8169bf6b7ef3dd2dfb8c779fc16fd8dfa9bf437eb40fc8ded03a9ab16fd27a60e501e8f38e6df9cab5b7e640a2df950319ff73c6a479ce4bb7de6fc4df84ca937e030d080d891c37df33e86501beeb7d76fb4df70e1eb7db30be806ca4098056fb0df64cad99493a4e4cd11e606716fa8df29be937d547ce8f791c237d321468415055a15f6fa2df3127ab7cf6fa01dfc3b203e06f9c47c1be6a3d50f349105be583a1163c2ba03c437c76f88df25be410be421c8709be3070148cadf152448e096f86df05bdab7c2484c9518000240b6f80def9bdb37bf4804924920a37bd6f6edef1bdd8f56267adee85b7b7b920c85cd916cb7b847f290e120e8a8549d82888b69b7b406fa2de1bd98b666f64431c5c0b7b06f2a2235bd7b7a36f56deb9bd6a6b74c06deb09b0a65d4ca8dea1bd537a91618647090a0a586f4cde9c6670adf4750de91bd29ddb253689b428937a26f3897c5bcfb7a16f404898c9711726f3ade792d480004774963926405d86f360f5dbcbb7996f347bed22e37983f3a89fc60d379625b4992c5d2a5fa6f28ddddbbe37916f2689d9bc909b643604bf9bc8378f6efc8871109b78e6f00de21bc6b78a6f18266c47cb78b137e257129a378917387bc844b1b0b0000de0dbc3b7862416de14b9237841ef460c8d8a37821066de0516826ae26b055d1bbf9c7c0f7c8001bbe87ac322663e1bbd377b38321ed5bbcb77818fa1f1c257a39f6eecddd1bba92f519ae2ce452785096ee6dd9dbb691b16ee2ddc86358c11198addc1bb7b76e2a6a38b5163a34516baddb1bb5075b6ed62d0859837690e4a2c0dbb40b4b15526231bb337626eca27d4473b7646ec63dc4a8894ae1714dd84478376002563c5c63a375e6d30dcedb9f25966ebadd29bae375b6ea493412f8375a6eac4265bacb7586eae4d3899e24e2483826f9baa375530ce6c29ba9a4014bf22255ba8b75023182645ba6b74f6e9c65211091d26389cdd31ba59c3338301ed11ea37456e92dd21ba39d14251045e88afb74624806958d2209a36e88dd00df5b7436e84dd04e7c9c06388a49b5b9f86d33a5e7331b9e83076e78283ceb2949b1586dce9b9536da6e5edcc9b9cb7386e66dcd5b9b9fc06e6c7e4d03a18b86e688219023988b40b2dcc1b989dd13d0a5b24f4bb72e055adcb5b9614410e7edcac3458efb411e34e5b94b70f6e2adca1b8f37246e4edc95b930cd6165e2db8522a1556e46dc7db90b72248da909466fb72017125344a568cbb1442dc71b8cb71d33c261e4cccb71b6e345854a4915bb14c0dc60534b717140c57e9b8b197e30e0dc51b898ec50ac4dc480ef37106e2279f07f71f661dc0dbf9b871de36e1adc1430b370c6e12dc29b859dbf3ab80000fed9d892d02dc21b839db62f78dc1817f196c3f02dc11b8115cd6e0618a0b5b94266e02dc00fbc15e86dfe0a48bd516ae6dfadbc9b7e36f96df613fdb7d0ae72a0e3335b7c36f66de837fdb7b8eb33aee4a4456ab6f53dbe1bddb798319180e31a9b7836ed6de242d01d036ef067a7d75b77203e) else (if pos < 11264 then 0x4404e999d339a4630305ed4d7d3a6405706b34d353a6274bee9841893a6000000d6909e1f9574bce9705043a5d06d84f81132ba5b14e80930a4a1aa941d6e965d23ba3074aae961d2b3a57162c2b808568a8631e0e951d293a5342c08a24d860b1f74a2e939d263a5041c4e93d08320d946f86c79d2692f63d44e92dd249c74749455b0ffc20ac749082f81ec3a467476e905d21ba4525c8e91107a209a444ce9084dba2144230e901d1e3a3f747c3ca878c3a3d12a88b207fc905c06fce8e9d1bba39437483f47833a3824841ce092a11e8746ce8d116d09a5746a696000011737464e8cc8880d8c3576e8c48c283512da84bb5d17ba2e169823c5d16ba2c03d24c206cf3a2b1674448885fb9ad744ee8a4ada3a283336585cadeba26744ae78c56b9a3d37fe85edd0bba007448e88dd103a220cf666b5d10863c301e5c71d0fba1b743ce874f121bf674385958e04220b2cd0e869d0c8633743059c4eca168c742ce845d0a3a153fba95652d9ba12742653dc6f7a1450e82e841d03ba0f741a4735d0719892b56786cdd298d57418e820aa8ba0b2c76e829d0480002c0a8d84b269c59000039252a83a06077ae811d029df734e6e805d01ba02376e948cd9393e94bd2e7fdcfb39fd2e92e7f8b779cbc73f8e7e5cfd197773f68f343d686e70d1ae7ddcfc14310d3e6c0c310b9f573d8693dcfa39ef73e2e7cdcf91833337e5d01cf8144c4b1e94b0aec39ee2be6e7b51e207a473d4e7aca219c1173d20955cf316b973ce0001cf41b9330425c4cee0965f2b8ce795cf216293a3e7315cf139dd7382e6c1cf0b9e03bca85a4ec139df3ca2e778f24222f73b8e758184b9db73aee769cec253573b25664ec596832dba52bd2138b8b73aae739ce7b9d473a25689ce99d6773a47aaca4ea15773a03c3d05195090de01d4dce6b9cb73987674eb818e71d6a59e9ce503cf7392e711ce19d5e73907555ce339c73ba60000f16b9c53fde75e51b9950034c2e708ab19c6b25262b15ce039b3737ee6e9cde95cf737c5a54f43b9bc73765b2c70086f91cb6e6d9cdc831b1446e6e0a7739b727ae7b85cdab9b41d58522ca1d17251422e6c836f0df873620bdc8ef862a735e27fdcd70de60486e6a1cb9b9a07358e6adcd523e847be90e5cd4a44b470ae69dcd239a5734c711cdf69fcb20a6441dcd139a329ca54fc8dd98c373428d3c7a2b99a7318e67dccf399c1d46e674e67128173363af874d0efd4ccee655cccb9980ecae65dccb07c848062d9c3c4b994731c9ae1cc93993173a71f4aba8baf73229811cc7b99031f28ea43dfa0014d82e63457483e123e2e62dcc2072f7314e61c763b989731074c5306a4ff3a868eedcc33985254a92951d91cd7256ee60dcbfb97573043a45cc0b98039c03bad05a80001da0e5f9cbe07b672fa92711eb397b72f0e5e8559b9791e423ccc71bb9770f24e5d85bca0c71cdae5d01d5a4150f369685cb5b95872e4e5c5cb80d323a1a72cdcb7b96e1a5278d888cb96d72d872a86caa0911a76e5a5cb4396a3d32333d2fd8897443ae59dcadb96272cc81fc63f396572c8e58d237a655362a72852768ce13df8e581caeb96145c69175233395f2e6ee578f79a6af26b2306dcae25474926e56863a8f7b72b28b44289b95772ace5002b6936b48f0e511caab94a72a8e518e7db953729e3775ca8b95249b692046d3b9501ec03829ca7394c729a4cd47c21c1a729635109a3972e72922575ca3b9484a7c9228832a4c9728a360c93786d57282e50dca100003c7e3e34f82a5f200001765c9fb93d727c00002e39eea0aece4e1c9e393b72723d39c9d112b1ed23d5c3813937031e252ca890f72726ae129c8c39257268e4ad2cbb933725ce4c9c98a53d2e5ae4c1c97a5a0437291b8670392d172662e5c96242f312ae4a9c943929334667f4b0fb927724c6788c3d1a0614d4e491c91029c724634c4e548e997242e469c90391d723e34a1c8f0e5a349c443dc8e02ff7236683cd199b9b72320a946c58683722ee43dc48069522c0e459c8ab91472207f28f43391272267dc09643911255a74e4fe99bec0b8ce439c6fb8f77208e434ec9b90a7218e42c85620d83f28e425c83b908216a7a8505e8ef3720ce414b189f792c98e40dc80b8f9720480b524da11771f4e400d5438fb71fee3f1c7f38fd376c740d10524bf363a97a08008f834762e3e0d811be30aeae3d9c7981e871eae3d0e668ebd3c4618a5c7938ef71e2455c87e8d790610e3c01211a3c00000bd8e9838ee71c6e3b5c7585bd3a18e3b07511cb22500e395c7538e971ce745493738e82482695c36a128971cc4a902e7b8e423bc59c0176b8e271c0e3846c111061b2844608bd81df389ee36dc5b38de3c8ee375c6e1d543f164f580001e7d71b4e311c67b8d971aee3491ab800071b04b44c6595473fdce35893ba0fc39e2e354995b8d437eae34cdc49d1e46e4e345c681e2c388c73e8932b8ce7192e3341e71cd671985588c7338cb3988e328e6f9c6a71900ecdc638e3f243ae319c62925323862aec92538c17186e3084d212ec2308e301c5f89ad324a00008b4b8be7172e2f1c5e912a1ed04d19c5db8ba1b4c920126d38b8716e88949839e3e000007c5c5ab8ae713ee281c59b8b423746a7c731b8b27162e2bdc581a693b6e6e90d4b00002f68e285c56b8ac7146e2adc548eb4 else 0x36625f452f517534be6814c56c3c22784ef099e129d8c2d084a75e121dcb784689bc000194b7842f080b4693ea4c9af07c1e83c1e2df25591e0ebc1c3b847fc113317c87834f061e0c9bf7327252785633c177816f03de08bc167824f055e09bc1430f86358e2d17143dc48d88b5d16b10000f040fbd97bf781c4a51e06bc0c1c945818b4b15522d3e5980b61bc0a3dd60959ded3c08780eefeddff3c06780af00475f9cbd2cd2f011e019c093c4a75c5e011e371bf2f001dff95011d5a1bc4e67bbfd77f868681b20a6c0560efe9df2bbf977d6efbddfbbbf8347c7001dfb3bf577e06a84ff39afb77e8efcddf92203375eefc4e319a4746d66e74d1abbee23ae58a9df683c777d8637caad9a233422ef9ddf51a5077d2efa0d2c9df834e8ef9815c9ad743beef91df1bbdc34c40db5df13be077c23970a7c03130602ef7ddef3bdd14ea2b3c374124377b61a386f802a777b2ef45dd60b3b77b0ef5ddea21584148ef58b663bd5359c86a4c15bbd31c045bc1de91c1242f8ef41de33bc77796ef3dde73bcd1bce94fd24594ef77985cbc705bbca7790ef24e0d944d4a5a1e94b8e965714fc0dd9de2bbbd7788eeb90b5214f1652eef9de1bbc2778247a50dda2157780eefca53950a2daa000050d98190d408a4ddddbbbc2c7857407883bba77687ab1ddbbbb9777055b4d6280002dbc6ca1ddb1c75776a4bdcffcbbb37764841d056bbb100000f650a33bb0427aeebd1bea161775a0d6c37d07427756ee91dcdbbaa774e2825dd4bba82b46544c7b998f1774c2b84a4abba5361a2a1ddd1bb9f7744ee80eafbba10f6e8f5ca1d87034460ee79dce94441e32ee701bf93e145921b7ddcd075400000935dc93b3c771aee61221bb9747c0ee59dcaa3e9489890e9dca249d4928ee4d25324af470cee41dc898cd2a927145dc79fd5771c8d64996bb8c7710ed9ddc5a67140b82dc5dc50b4d77124c2493cbb8776eeee05dc33b82770a91c1dc23b834d9699a135ca65f4a124b71dbf3b80162eedfc77f0ec876f0edf4e6c3b7c76f43c1ddbd924c416c4b95dbc8e6e48f23d843e020c876ecedc5dba3b750000907d361260e76e62c807ac3b72417e2ba9db83b6d76de84ad0913b6e31f48ecc7be3b6c76d23e5ddb599541f1ceda8abb200276d084401f1241676cced5ddaebb6276caed90957bb63245074ed1de3b6176bced7ddb025ab49ee9814cae8ba740caed65dae3b5b76b42d107a787931e681d9839cbb581d363c89da93b4676a0ed59daa92a676a6ed50989130026364ae0945bb5148ce00009413b4f769c1f245d83b4d76927511da60f2b7696ed287c29ce1173c71f9da40ef525a6ed1c3ce12ee3a64ed15da124827686ed107208ea4243e471455ea5007680ed047688b7a767eecf9d9ea40d23e449547b50b8342320ed5d993b2e7676ece5d9d20ec000000008603b37767045d0d5e3b36766a461901c2278451464c1d9a20fe7666871000009b8765e15ddd98bb301a663514e558c7f3dfaecb5d963b1876369959269bb297650ecac85bbb2a3d3482492fe09c14a90ec9dd8f3b217648ec99d92a0f54994838c8333b23764493b8f8322ed49829689d90135a26eaec7d3581003405eec71d8ea09b267e6c59169095e3de83365d8d222776321744e82800022d6ec45d86bb177624ec59d8a8d3c7628ec4d10f0d9f224644446c6905d12aaec402ed1363761e8225d87228119c4ec21d833b0c7616ec2888d1d173968ec246cb1e403a1c45f447dbb0745c88b6dd82bb00135eec09d8219272258ec0cb9c1b1f26d8ec04f51a4dc2192ebfdd7f0da8269007cdd7ea4e5266cebf09a8918f7454ebe9d7cbae87504ebd1d7bbaf8340e7f99d7b1fd432a6ebd5044205b75e6ebb5d78baf20d2c0d8dd783aef35643990d083aee35880abdd763aea0eb8ebac53e8375053aeba4535868475ceeab5d67a44222c2eb61d733ad975c8eb950d41dca75c6eb75d71187275c0eb84cf199da33a2eb7dd6f1c6233d88da8d503adc75b6eb68fc61db83cfc5ef8fbd16b075a2eb5dd6b3ad430d2eb54e28132c75a4eb4cc66154846b04b48fb8bad044dc4b25d60bace759a2b39d663aca078c5881d6599a4336ceb19d64bac824605839d6391d63270eb11d6292393282eb0caad3ac21ca46378cc93ac0757ceac8e943abf329474e90293abd75729979d5e0b4332b8eaec586baba17282e990323ab8756e3900957129c756cead477a122725144879d5a0abc2496eacc8e2127875620ed1d583aaf16e096a927b241e755c00005c1240c4860eab1d4b3a9e7556ea99d552598406e42d9d54baa8754e6601024a0402bf867f9d51baa575484b6d0171e903a08ea81d51212175429300fcf24d2753e99308013a9d7530ea7066c3a9a7536647490a92ff7532870c8641d16752e17408be116a752aea21d493a9175285b09d49988414c44d884e03a907518ea390eaba8f4b0c5f41d468a59312c67d5012ba8a7516843c99f3a893bdc8a0113b88fa750eea19d4209ae49c877709a83a85262264988c73a83325e07c9d2d3a817500e9c1d3b3a7a74fee9f90d8ba7c74fa62350a70b2874f62cc4a530a1a74f2e9dcc153a7842e40000b7321cc0e94e9d41533a740600e9ccd0cba7274e26a5cdce1f833468e9bdd31ba6e74da58c8c3dba6c74cae9add343a6974d4867cdd717c7)) else (if pos < 14336 then (if pos < 13312 then 0x3f1c7a00e8c128c7bd4f70dee73de97bbcf799ef43de73772971d2f59b3b7bc4f795ef2117544504c29ef1918734b4f781ef09d0f2506f77cb399cb51d4af75deeebddc7bb2f76deed112d36403e18e710f6b7bb04958ca1bdd37bacf755eea1d3c423483fc9778da97ba49279ee89d217b9ef74126ea4834c0c4d25ee53dcd0628f731ee5836e15a029d9ee33dc915b2f721ee380000de43b009538dfa7b8a7928eb93dc4061654087573dc27b48f705ee03db21b2e890cf2e3dbf7b7c0f44ecb168e7b7af6f0c749ebf3c70f6e1eddbdba7b727904f131df939a069d4e999e0b3baaf6ddedb1c6d3af6f6d400015657b687875ed99ff146ea78bded8bdac7b5cf6c07693daf1ec4446ded69efe1a8c91e9ed43dab7b54f6a4e5f166a381400008f0bda7063af695ed31e893dc66e9cd4392957b46f641eccbd9e7b446bf1ed0bd9f7b407190ff4236c3544f675ecd3d9c7b367e5d102226737607e14d4cbd987b2e4b989580f087b2cf6548ec1e0234d8f6509223d930790686dec9155c31c0f644d3f1a487b1ef63104e3d8e2248f6346d01ea441ecf62dec51aab4096f62415d21e935c2f61debf3d681e46f60dec31ab47b0af6107331ad843c0f608b66bd8142b28295ec03d7f441a704d10f8e037af8f5e1ebe8df12b7ef5edebd150b39b2f5e5141037741806b19ebbbd723d367005eba3d767aea68903d7a3cf7ae668fcd8280000d42f5c5eb68f117ae01bedeb78e6f29f2f5b90499b177ad4f5b03a63d6b2c684934599bd6906ca6af40000a7f7acef581eb33d647ac2f594d318755416ef589eb18ec92c563bfc3748d3d0d1e3cb034c3d5f14da0ac5e83bd5d7aa4f4d1eae3d5b7aaaf559eac3d5a7ab26218ee622797aae61f4ef819ee21822cf1eaa0b45169cf54ca540a1c7aa2f521ea83d4d7a9e998133911907a9c4d492733d4c7a92f52d091bd4a42584dd9285203913849081ea3bd3e7a7ef519ea1bd447a8a9620fd0264e2fa46cc9ea13d417a8082b90b112f8421071d88f51d2a7a7af4e8f5b3d3c2adcf4ecffd2186453af4e4b6b3d3800000f69e9ba1aa4342f4d910b3d3546fc86f1e99bd1f7a4096b1e993d297a5af4c5e973d3033eef4bd02a1dde329889c0cca129e2194f4b127c3d2b7a544d90caf24d440cc4c4de933d257a50f49cb6220423d2464c4914bd227a485841e91993a24644b75e90934017088a50000075e7a3cf465e8dbd1d4516f470590a444175083b51773d1a13728b7098e3d187a2cf44859521507a2e85d102ea1ce7a2af44ccdc19557a2886cc0002111361c2a21e888ae24474f441e848f1a7a16f43de8716e87a18f434c47a1c5359e60b0b7d3d0a31e44c05e8403802f928b29e7f3cc079f2f419e82bd0347c2f411253a5134a02f409e80a3ea4960f40121dbcff492a93bd1c3bcfc79fa7f7cc11bcfa79f6635ce2da3632e2af3e1e783cda79e69b55e7abcf779ec85ad2a9199d4d74f3d0b0ca67b4852f3c83a1bcf12cc25bc50bebcef79d4f3b09bfbcee1f1ef3b5310a56d0f82f3acb6f95d179d0f395e749de73b1a7610adb0f9879ce905de7320c90f94932de720aeb4c30f37de71a48c79c4f381e708f742c7a57685c6960779baf378c7d8f7d2b5af3701f1bcdb2aee4d6d001bcd979a61d9de6bbcd479b0767cb4bbcd579ac983cea2936d477a4ae51e33ccf7996f349e6895c82cf8f340b4299af7998f339e668b7b1eb23cd499b879d2d76f329e62a3d87992f318e3fbcc8239ef31c72596a02aa65c0d2b207a67988f309e618b9f3b501ee10c7bcc1158e47cc1dfbcbf7978f2f5e5f106712be176cf83a5377976f29431abcba7950f2e5e59bcb77970964529721473d5af2d5e5b14b13e20f2d12d1a657289cf2ade593cb079625d08cc59835795e7c65e571514795a949517b8000795897f52a4975d7954f2a4d94a54027d69ac5e533ca7293e7bd4b938a257948f288a22a5f47946794cf76063e793af285e503c9f44625cc07063c9e0e085c78b9cbc9c7934f26cbaa1c1c3ad200005099dc37932095d169bb997920f25de4b3c9233fef254b0c3c9379285884cd295be333856d5e489d832cf6571de47bc7d7812f20de433c8e7910f235e45bc8c40946791e451def336ef224fef1e8833ecf21cd041942790a48e9e4223ce4b7a9641e413c7e78fef205e400e530e96399434b9ab30eba1a15e3e3c5c78c8f1ade3dbc7478f4f1e5e3b3c7878ee6604c4ba59948622e54afebc7530e6298de39bc7178e49544ba095d9436462385993c6f78e090a05c621cd78dcf1b1e3694b02dce85cd29b17261448f1a9e33bc6978d09568c1a174a43ac6701e3319db78ca96d03d73c630614796de30bc623f086a61e303c5d78bef178fc69e1c3cfe6e98f009a7d78b6f0dde263c5a78aaf15de2c3c59331475a0b199aaa2ce4f158eca91e078a6f145e2a1cc63bbaf148c741b0434d67481e280eb63b3cf13cebd1da7789cf1340001c6c3b728dd0eea3c4b7882f11de2518227890f1250d01f96441878b9e233c422462f115e223c434ac6664d1e2960f2b580ef9e203c3e0c7af0fcf8780000c568105e1ebc3a0c68f0f0f48bc3b310a9490fcfbc3914247949e1c031c430a7ad5e1b3c3378364739e1a9e49786888e530b9de67864f0a1e14bc2a7862f0bde1819ae3a52f0b8cf6bc2b785af0b0ddc2587 else 0x2e76feb88fabfa97f5a6cf5fd63faa7f56751ce721c814c229820bab268f7f4e4d75fd303e57f4a63f4da7bfa42af28015fd13f907f40fe85311975f4c6afe61fcf9e9d7f3afe787928eb94172fe7072f8ecb7f36fe68b43bf992c5a6994ec7bf977f2afe450b6bf962ba699acb70bf942d9e3c4dfc93f93365658fcae08f9141963cdc3ab92a97f1afde9fc7a1917f1c9238f60bf8c7f124a5dfc59de97f149b14576a67d4c347979fc43f837f0efe11fc2bf8626de775cebe8f88174266c5fc0bf7d7f0490ad1ed3f7f7f00586cccfbf7e31d6559c0001e8b7ef6fdf0aee17443ce01ee9fbc3f727ef278e8e693f777ee8fdd5fbb174d338694e45d9bf73171e5ca4b82bf717eda78352a13f7023c63b51fb79a897edc76a8e3797327ed8fda8b510f767ed67b4cf18bf687ed24aed122a25707a6fd99fac3f657ec836ac89798377ec6fd89fadbf5f7ec27079fb01f244becfd71faf25ed7eba99652ffa30b4d666eedfacbf5a441e7054351a2d57eaefd4dfab1f1b3e5a829dfaabf5442b68b9c702950d0dfafd2dfa93f517ea08be4513bf4f7e9c3838f803f4d0e0c7bddfa61eee3e1252cdfa53f49063e5458f893f457d96fcd5fa38ada7e8c765cb479e4b7e72fd0dfa21a5b3a56fd05fa11d19251afcf1fa025024c20fcfdf9e936e7e7c75192e4135349ce4645f9dbf3a367870752faa6d67e70fcd9f9ba5144d884e004e1a4217e5efbf5f9a3f317e66fcc8d099ac72c6a8305f9822831e5afcb9f85bf274878fca9f969ee47e58fcacff923763d147e3df949e817e5089a0fcc3f267e2afc95f8dbf244cc294e1f91bf1d7e42fc88b4319b07e40fc79f8fa05e430e5beced48ba02d42fc70b628b8e7e2efc68b0d3f187e3277a0ef89d8e333c5ca1f8b20674c322bb12153f147e24fc4d02a9aac3cba4aa094b11e27e220f49f87bf103ca87758c751e0334fefc39f869d7c38dc78c1f8615663cde7999f853f014476fc25f821f117e0cfc21f83989044f486d0a593f053d6e7735f8198877e047bd90218a267e00fbfcf49a04c7dfc0c78f64a24d7df8fbe5f753ed07df6fbe914aa2324aa6873df7c3ef67dd65d0df7b8ec13ae63e1d24fbef57de4fbcdf7a217533725ba50a88ba9488afbc5f77beed3d5cfbc0d369da041703c91f77215a00004c2df760b3d423654305a303787dd2fb9df6c8b347dd085b0b7015d27dccfb7459595db7dca3ae1f71bedf7dc87bfd0533ee07dc45725f70962c34c85a6095895037dbc5b38f4e0ae37db8fb687023edb1e243b28a5486fc7da6fb60ec2bed77daafb585688ed32cfa2d3df6a0eaf0eacfb485403ed106de8b74f52becf7d9afb383798dfb2b6e2875f660e5e2b8029dc18abec57cd4faf5f653ec77d9282bd1ecbec848668f410c83ec647d68f889bbbec37d886828d00bec07d8459adf609d222ce8fafcb08bebe33de6654cfc3eb47d00fac5f5e3ebb7d72fae925424b1489cfaddf5c249649f2fad9278254a7d6a95dd1c43eb3441c89c5f59220546fe885d342beb07d2efab9f533eaf356a399df563ead4cf800003e126df7d54faad0e311f42e74faa50893ea87d4e99cd096a62207c898adf4fbea57d48fa89f51a48d421247ac9271abe0000fa81f50a4842dae5cc47383e9e7d3a99a90923e9c7d3487852a0be9b4ba2858d0debe9943d4fa601eda60743e6fa59f483e947d2a937926aa5ad0ebefa49f498e552c461d35f488f1b3438fa35f443e8f7d1c48f094f92457d18fa25f45be8a4a5e00003e5971f0f4e5c103b43e877d06fa183d83e857d0891ecd129a88172e1ee5f411e0c00000f25f40a0ca24aef9fdf3c86997cfc8401177be7d4602f9f12ff3e7a7cf6966d2c925894b488881f3c3e6f3642f9ddf3aa29e1c1af9d8f768705360cf9d1f39209d7ce66c61114a1ab7ce28a9df3822e60d44f9b9f36a244361e2a25f363e6b41ee8a3117c03817cd2f98df1f3e684d9a96fdf33be647cccf994f1c9cd13bf469d8e641a527cc4f971f30be5f1f32f9812858bb22196f979f2e8b8526824c75f223e597cb64c09f2d21d832acf961f29be574b6c9571f2b182d7caaf950e40193b45a848cdf293e4b7ca24d71f283e4e3e34f93cbaf17d34d64f935f26256e4cb060d8abc20047c8cf929f2493657c90f91cc4c9b332e9863f07bf3e453384657df21944f7c84f900bb3be412eaa959431fbe3f4d768f1df1ebe2f334ef8c1f1d3e3c7c76462097813147c72f8d06d53e387c6ef8d88bf912e3e10f8d47b6134a25743e41f19be317c643cd89738f091b4244946a38f637c58f89df1719447c5a6b88d683e2b7c52f8a8e719e273e4654547ba80007c5072fce05be267c284765f12be197c40f890d953e227c466ee92f63e213f42993cda2be1e7c3af87cf60217e3a686b65f0e1c147c34f86ce3b9cda3c845bc9f0b3e187c2e63cceef994d3a7af854ab79ffb7c26f848d2492f92c7cf84415dbe0c7c1cf841f079fe945966ec5f069c6546da6bf5f05955d31c2f828d519aeb7c06f579ef83e087c0ef815f030e5d1d6e6944e63be041ca8684891dbdff7bf4f809f003e01334c6824b111a007bfcf7f52268ce345ca9b0defdbdfc4d9891c53348bb17bf2f7d8ba5bdf87bee67052daa55b7beaf7c9efa19e543aef7cd2cd18987be22e592df24327bdef7adec43dec22fcf7b8f32bded) else (if pos < 15360 then 0x336705f4b521dac4ad0577a0bda6254c38955a0bc9ed515de90fe0bbc17382c088b0abdc17682ea93cd1c5c1744bba945e0b5417282e305be0b826764a1c8c10cacc16e366d05b4ea0416c264105ad18b269a4d109a460b498ff36a20000e9bc16582d1059d282a3ee82cc9a8d32025b982c8720e0b1c1613e71058925a257a1f3891460aec15f82bc872518691f782b305720adc15a4c5c739895e925a49f905620aba54d463e5daa0ab19c5400e1f3a0a8415482a63e285d6415282a25d60f8a1f1d829f05345dac14e3e4c4dc60a6137a27060f9e09640748257052a09e4149828f050e0a4261b4acf05120a3414549f698252e523ed4bb9050a09f41414930911e0a02555827e92a92b8250d827a9285259a3e4827704e521f2516827496bd3094138826904d609ba5b8826c95792e0a57948a104ca099a62d4a0893c92e9c1314a9904be09826244b4d04b93002636825a98fd1c52381459b044a070c12a822b049a094c1283419049cd0a9a6f3be7049608f411682450490f02c12343c66b6e090412143d86b9208f8f2f450a830e08c411d8239046a08d9ac942ee5bacd0f16378232689cd40c1171e3a82c4d5b8e692c4a1d8608a218982268a5cb7ec1118201042d379c110821b043a087a6ea32c29b609c1410c3a904d55274c10382150424955410782107958ef519b23ce30419030410582087b2cf4aa24f17450408f7c205782022bb913e40fe81eb03fcf221d3681f503f607dc0fc3388680cba721da81f303e1370976981ee9675343c0f64d8c2ed1331c0ea81e903b6079a1c881e503be07840f1329e6560f92935e81dc5cf095e1f0a81d847da075937039047786074c0e281cf03a0c7f1f1c368f0398abd40e53e6f0390f9740e3400c81a534c83e681c102aa06ac0da81be79a206f40dd45529b3d33640dc4565036d15da6903da90364ae5c0d881ac5b6606b9cd300006b00b5196e281a7031606a212635a5033e0691ce581a23b0e0681e3b3e023b56065c0c8819c5776066974581987c4cbabc0c98194761cb3fa5431eef031e06323db2e6676acf7787bb818902f60609b3e818669760611d3f3a5a2cfe060216e817d02fced116f42ba8699a05e40b4817102ee05cc0ba363473707392222816d02dcb2019bb437e6c4605aa43516a302ca057c0b3423a8595097c0b1254302c0cd4a10b17321daa05712fb365902ae056957181584c7cd9a8f3831eb02a60514087814b02a205340a7447a99f915022463cbf029205191ed248e2b94b17409b812f02845a440a0813b027cefe1a78813c7ae511a21803b330270f26969181330268da8222b813097dc3e6a6bd812d023604ac0923d8502507c9409326f28744bb026758121024514713164199023d10c8bab811c87d50c9408a81183e260459e0e261a3e6e044c08844b01f11139c07b810d0216040c0843d4e7640b44408281063c98959a11424b26c8c9b3c08080fb01fa03f930424a03e00d45407c1d987a7905d407980f47ac0000169a80f101dd247970680ed01d4d769c793ffa0f76039c07080e501c4e0f8e0f2a2e1c1e037c06880dd01aa035c06d4ca301b132d23154d687e8e034a2df45f42a2c8c9c06780cd0194c4da30380c50191174406345ac8bc518603837fdd018202f404c8015017cd0e9a0b809f016e02ea5ae80b8970127d405080b30168ef91a0280ab0160ef04057329d015902b1e9426cd0152029405333f29670cb040514cc481a09aa24e823250138c4d404d4ca07e8a025c0468049011d33a404a43b301260242686453e8ac511e1189248d011601f40418089010a021a176000066e90e816ea808086d5181403f1754911a01ec033806d00e201e403b807300e90b21b464ba46cd113d9378806e84b92864035806874f8e3c222a261900ca016a11c806300c0c7a195740be6b8c000402f3d7055c20171eca3ff88bc20161a6e805700a90e3a1be805300a10f5a218449d009e013000007b889a6012a38044e5007a00d4023804500845a8189180402cfa00f91ec25f44aca00e99a880370070d882434409a2a2a00cc01215c9006200b4017263c8404978c015328b004e00a1a5c3a586c8892c401180170040fcca2cc801e4a82007400c801a5b60f53210a355a2e6116f03828012fff20043ff045508a59fffc007800d0006002a113356c68520020f1c249f000e0011303357e689a0000e6841606a01ffebffe359058d8d760b357ff6ffd83b03ffa7fee8495ffcbff841848a110fa218835b48789ffabff17fe83cb9ff993157fe46b4514696fc168e7810b123fef06f22a0491ebfda7eceff61ff6bfec7fd2ffad28aa56f7fd4925d1f1a4a97fd0ff8dff23fe7489eff992aa3fe54b6e95751f625787fc0ff8921ebfe14940940d2593fdf7fbc93c5feebfdc4a96976d2e4bfdb4acc8e252d2bfd93fe68ddcf72bfca7f46ff5dfea3fd61d84ff54efd9a777f96ff4cf57bfce7fa4ff44b3f3fcf7fa085fcb799d982d20ff31fe6a2333b425a64f2a9e4c3b0c5728f338adb7f92fef5fe33fc77f909ba535e26d72702ff15fe23fc2360e7325fe19a530f628f45110bfc17f7c1f0dfe00e717f7e6c64e6d87691efefeedfdcbfbc3a6a790cbb43fba4b269b803e63fb87f66feddfdb26ce1f34fed5fda24852696937c7b6bfa87f62fec8b3a9d237f5efec13160000 else (if pos < 16384 then 0x86a07cce1a99e1386a50d4512ea3114c526a3d2e7c34e86990d3518d21974d070d2d160434a86928c8d35397654aeb0d121a3c34635e50d14f6c9b433e425c2d17f93878684946e1a0a70a4dbb0c2219e433f867c6ba1152433d456c87c219dc334864f0ce938026a6866f0ce619c1adf36720000d78970a866c8bd619aa2fe3db10cbe19743334d170cca1981ecf86629a75129a2ad00000000d4293864ddd0ca21969ec6865898a0f36432b8654892a194a5ce4c749a51191137d861b0c9a192c31a86450c90d4743233c246d080001f2086430c80daa25e0863f0c7618f21963e649a08bb2431c46210c6d12e257486230c6618bc31586308904f049b4b862c87e52ebc31386287af50f39a2b86248c1d2e2c310861d0c3d0c6a31900008a6d15f970186190c26185c30a4a349b71099a6792646944617d43072d4f0c0a183257d860b0c11318c3034c3e9bdd321c3018600798d372976d85ff0bf617f1f293e7676be17e1e752eb70becf8ba56b1f3f0be525bc2f84e129b4e14e42e185ec798a17ac2e585d90bd2177c2f335bd0bc8f5e42f185e0782112021e63508892617742ed34f679640001ec53cd677fe175c2e785d50ba1313c2e93c226d052e69a8d3e3e68aa1731b384b8887be1721a2185c70b88d73a2a335aa877617042d3857f0b7a16fa2be4db69a7216bc2dd85b90b6616dc2da2ea26bc0b849b2f3daf0b610c196f785ad0b5216aa2f43e1a941cb531f1685a50b2915ac2d126f90b3e16742d04c6000012b526f6270b0b2e1669f3a859892d93210f9e4da50b16164c2c685907b3a163a25245588c60000131985870b11340a6394d265a7616142c1419e99bc7cac2c045d692b615f42b285750af615e42bb426499e128813223a970ae615bc2b826e6946530a92bf856d0ad61599dae85687ca130f175a3ce90a7a158c2a885610abe15542ae855a7cc40001eb385587696155a237461e896e15497004534863215142a785490a98da542a543f09758bb1c2a3432a95ce150c2a036a6977cb21c29f45fa958479dc29d452284a614a429b852f0a6a14ca306338f0a61376a5bb2ed90a5a14aa68a4dc895f2147c29346430a4a148c2904e109a95364a4534dfe2ede112427d851b0a06146428285130a2d124428a44a28aae143c2883cb077f8d3d4286850876921429ecd446c7b1214196f6430479a8f59169c850109fe13f16934c5e7984f939e4f3ce6766e13d425284e509f0ba3c27b2e1066f613ac27984f109dd30e96a52c8509d90c596ed1f2909d112d42734d9092b2130426f84e309c0d0b9a713beb09ba136c2663e18941a134c26c2eb309acba8426a3c206a3213412b53d53099d08fa29084c50996131c26435de6b2cb7f9ae684c23cc515a2287418b095a12fc25e84b88a8a12ea5572ed695ee12dc25984b47c7931319c684b08650bb14257460a8bf10e9c25584a681ae12a269b462e2eb515ec243847909461244250849f092a126c24e35ba88fe126424b3c0e8794d419ebb84926880d6a21dc848f09110f7424642f3091514c9b494baa87dcb1cc24184844dc895f4240847e7ce53208bb6847d08f52dd266548a508aa11dc22f847308e90941318847108d09879f30846f08d92b020ce846a99b931c4231846708c8d971b404b9908c0f6b0f3a45d508ae116422e3e0708b4f8aa5691f16928c76b9dad844d08a6113c2284d009a252b926e32bbe2d4e112a2e148930836110c22384446cdcd14a5c38423088210b421e843e6c94ea0c21b84350875098c21c4a1e8bccea51369843288b610c42174c288c38990a4fd842b084d33bc2144d244dee109125b36a4977a107c21039ce982c7cec20e4da292d6102420c840f082e104c20a46409a90cb1c2084dd896c49c24206840a946137f26da0f9f080e10123ef84029afd383a6f583f7069e0f9c1ff83fd07f10f6c1fd343e6b4d0ed9ae5341b07de0fd41f883f299910351f2f4c6f07d60fb25b04b849bae0fa26fd32c507ca0f6c1ca83de7b320f8a2bc83e097511281ac183dc5b8cb839aca83b107aa0f61e6983d6891cf61c1da83cb07a60f441e6342c77f60f39a793cae69c0efa41df83c907860f1a178000107890f21a8283c03cc114320c483b70778f58c1dd83b888d52e5a1812d367a7c7668b4983b299fd14c22a18399075e0e8c1d683ab0748da441d483a68a3d0fb22aa262e6bb8928c1d0839d073d2afa66d419b07351748f9349561f160e5a2d747cb06be0e4c1bb839106f20e3c1c3838c58e20e2c1c435b87818b7641bf838507060e01da32dea5a24d33c1be837a58bcd9f80003c1e7644d45a0bb1e4e849e0dbc1ba837306e07c09cdd1e726c6e0da41b6836a68a108a9305836306ce0d9174f2c826cb60d822231ce692643b5c1ae835906b50c516fe835706a20d5216f83528becbb0a571432657560d241a3831d05560d326e2834a9bd136ca2f23649068a0ccc19e834306809b4419f3c8a9828f85a6c7833b0668b9ec19c4c029b420cda5a74d6a9af932d935f4261065a0cc1746832e874911f4193832a7c0a0ca1ea8423d06420c9225983227be51700ba3831e8acd13ec18d82f1062e0c61d494c267980f271d9a2d2506160c5418883124c3895a4186830e7ae8cde206116a491220c1418483064aac76b24a23ce505ea0c0c17c830105fa0bf9deb else 0x1387c3af87590e8e1c8c37386810bde147420082970185fa43e097930ebedc9b375f6adcce0d8d7afea5c72b2fd5b82a5652d4a2c541127bd4ef29d2d395a71b4e260005193c3ae875a9aad3872705874d0eae1d5231d87530e9d19343a84e089aa9161a6a13e7f0e961d226474e1a9bee1cbc3a287430e7a1cc43a0873e9be931ea6a045730e761ce1f3e4c8d0e6e1ccc39a4638897d34b9f3545847b6d1899b57872c8c961cac3944bc70e4e1c9270c4de29c0d354c37987206bce1bf438f87050e3915c438d870f0e321c41f348716978a1c5225e87129a5931e1eda46250e1a1c1c385458287ee1c2269f46368abd12a9ed14df30e04f95c38086fe7cf53229e774c670df61be1b564de06d361bda30986f49a352ecc37686f08c921bba7024d505dbe1bac3744afe9c2d373c34386e50dc61b3434886d70dc0f68436f86dc89521b6a2ae86d88add34f268c86d50da537c26324ddf0da0f36c3674d2a9c0531dc36386bb0d961b21ae9454a87c61b0c3623cec7ca8bb743603e790d7e1af26444dcc95fa1a7c35c86b10d6d0fd435a86b28c20da625d886ad0d561ab9ec744966d552f0c354))))) >>> (15*(pos%1024))) % 32768

def compiled : Program where
  leafCut := 10000
  test id := tests (id-10001)
  exempt id := exceptions (id-10001)
  child id d :=
    let key := if id=17328 then d else d/9
    let row := offset (id-10001)
    edges (row/32 + (key-row%32))

def verified (x : ℕ) : Bool := (x%10==0) || accepts compiled 18 17328 x
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem lower500 : ∀ i : Fin 500, verified i = true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval1 : ∀ i : Fin 500, verified (500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval2 : ∀ i : Fin 500, verified (1000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval3 : ∀ i : Fin 500, verified (1500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval4 : ∀ i : Fin 500, verified (2000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval5 : ∀ i : Fin 500, verified (2500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval6 : ∀ i : Fin 500, verified (3000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval7 : ∀ i : Fin 500, verified (3500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval8 : ∀ i : Fin 500, verified (4000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval9 : ∀ i : Fin 500, verified (4500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval10 : ∀ i : Fin 500, verified (5000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval11 : ∀ i : Fin 500, verified (5500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval12 : ∀ i : Fin 500, verified (6000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval13 : ∀ i : Fin 500, verified (6500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval14 : ∀ i : Fin 500, verified (7000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval15 : ∀ i : Fin 500, verified (7500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval16 : ∀ i : Fin 500, verified (8000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval17 : ∀ i : Fin 500, verified (8500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval18 : ∀ i : Fin 500, verified (9000+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem interval19 : ∀ i : Fin 500, verified (9500+i.val)=true := by decide +kernel
end MO94765Work.Bounded

namespace MO94765Work.Bounded
open OMA.S_mo_94765
private theorem allChecked {x : ℕ} (lt : x<10000) : verified x=true := by
  let h : Fin 20 := ⟨x/500, by omega⟩
  let l : Fin 500 := ⟨x%500, Nat.mod_lt _ (by decide)⟩
  have grid (j : Fin 20) : verified (j.val*500+l.val) = true := by
    fin_cases j
    · change verified (0*500+l.val)=true
      simpa only [Nat.zero_mul,Nat.zero_add] using lower500 l
    · exact interval1 l
    · exact interval2 l
    · exact interval3 l
    · exact interval4 l
    · exact interval5 l
    · exact interval6 l
    · exact interval7 l
    · exact interval8 l
    · exact interval9 l
    · exact interval10 l
    · exact interval11 l
    · exact interval12 l
    · exact interval13 l
    · exact interval14 l
    · exact interval15 l
    · exact interval16 l
    · exact interval17 l
    · exact interval18 l
    · exact interval19 l
  have z := grid h
  have e : h.val*500+l.val=x := by dsimp [h,l]; omega
  rwa [e] at z

theorem belowTenThousand {a b : ℕ} (ab : a<b) (upper : b≤10000) (an : a%10≠0) (bn : b%10≠0) :
    ∃ n, 0<n ∧ n<b ∧ digitSum (n*a) ≠ digitSum (n*b) := by
  have sa := allChecked (show a<10000 by omega)
  have sb := allChecked (show b<10000 by omega)
  simp [verified,an] at sa
  simp [verified,bn] at sb
  exact separates _ _ _ _ _ ab sa sb
end MO94765Work.Bounded

namespace MO94765Work.Endpoints
open OMA.S_mo_94765

theorem digitParts (x : ℕ) : digitSum x=digitSum (x/10)+x%10 := by
  have r : x%10<10 := Nat.mod_lt _ (by decide)
  have e : digitSum (x%10)=x%10 := by
    by_cases h : x%10=0
    · simp [h,digitSum]
    · simp [digitSum,Nat.digits_of_lt 10 _ h r]
  calc
    _ = digitSum ((x/10)*10^1+x%10) := congrArg digitSum (by simp only [pow_one]; omega)
    _ = _ := by rw [block 1 _ _ (by simpa using r),e]

/-- No carries occur when adding the bottom r digits of x and q with
an initial carry c. On a carry the test immediately returns false. -/
def freeLow : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r+1, x, q, c =>
    decide (x%10+q%10+c<10) && freeLow r (x/10) (q/10) 0

private theorem sumBound (x q c : ℕ) (unit : c≤1) :
    digitSum (x+q+c)≤digitSum x+digitSum q+c := by
  induction h : x+q using Nat.strong_induction_on generalizing x q c with
  | h m ih =>
    rw [←h]
    by_cases zero : x+q=0
    · have hx : x=0 := by omega
      have hq : q=0 := by omega
      interval_cases c <;> simp [hx,hq,digitSum]
    let d := (x%10+q%10+c)/10
    have du : d≤1 := by dsimp [d]; omega
    have smaller : x/10+q/10 < m := by omega
    have top := ih (x/10+q/10) smaller (x/10) (q/10) d du rfl
    have e : (x+q+c)/10=x/10+q/10+d := by dsimp [d]; omega
    have base := digitParts (x+q+c)
    rw [e] at base
    have hx := digitParts x
    have hq := digitParts q
    dsimp [d] at top base
    omega

theorem freeIff (r x q c : ℕ) (unit : c≤1) (fits : q<10^r) (init : 0<r ∨ c=0) :
    freeLow r x q c=true ↔ digitSum (x+q+c)=digitSum x+digitSum q+c := by
  induction r generalizing x q c with
  | zero =>
    have qz : q=0 := by simpa using fits
    have cz : c=0 := by omega
    simp [qz,cz,freeLow,digitSum]
  | succ r ih =>
    have small : q/10<10^r := by rw [pow_succ] at fits; omega
    have recurse := ih (x/10) (q/10) 0 (by decide) small (Or.inr rfl)
    simp only [Nat.add_zero] at recurse
    simp only [freeLow,Bool.and_eq_true,decide_eq_true_eq,recurse]
    have base := digitParts (x+q+c)
    have hx := digitParts x
    have hq := digitParts q
    by_cases clean : x%10+q%10+c<10
    · have e : (x+q+c)/10=x/10+q/10 := by omega
      rw [e] at base
      omega
    · have e : (x+q+c)/10=x/10+q/10+1 := by omega
      rw [e] at base
      have cap := sumBound (x/10) (q/10) 1 (by decide)
      omega

theorem freeLocal (r x q c : ℕ) : freeLow r (x%10^r) q c=freeLow r x q c := by
  induction r generalizing x q c with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ]
    have last : x%(10^r*10)%10=x%10 := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
    have top : x%(10^r*10)/10=x/10%10^r := by
      exact Nat.mod_mul_left_div_self _ _ _
    simp only [freeLow,last,top,ih]

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints
open OMA.S_mo_94765

/-- A true observation means the indicated elementary sum is carry free. -/
def observed (r t q z : ℕ) (plus : Bool) : Bool :=
  let m := 10^r
  if plus then freeLow r (t*z%m) q 0
  else freeLow r ((t*z+(m-(q+1)))%m) q 1

private theorem plain (r t q u : ℕ) (rp : 0<r) (fit : q<10^r) (large : q<t*u) :
    (observed r t q (u%10^r) true=true ↔ digitSum (t*u+q)=digitSum (t*u)+digitSum q) ∧
    (observed r t q (u%10^r) false=true ↔ digitSum (t*u-q-1)+digitSum q+1=digitSum (t*u)) := by
  let m := 10^r
  have plus : (t*(u%m))%m=(t*u)%m := Nat.mul_mod_mod _ _ _
  have minus : (t*(u%m)+(m-(q+1)))%m=(t*u-q-1)%m := by
    have e : t*u+(m-(q+1))=(t*u-q-1)+m := by change q < m at fit; omega
    calc
      _ = (t*u+(m-(q+1)))%m := by
        rw [Nat.add_mod (t*(u%m)),Nat.add_mod (t*u),plus]
      _ = _ := by rw [e,Nat.add_mod_right]
  constructor
  · change freeLow r ((t*(u%m))%m) q 0=true ↔ _
    rw [plus,freeLocal]
    simpa using freeIff r (t*u) q 0 (by decide) fit (Or.inl rp)
  · change freeLow r ((t*(u%m)+(m-(q+1)))%m) q 1=true ↔ _
    rw [minus,freeLocal,freeIff r _ q 1 (by decide) fit (Or.inl rp)]
    rw [show t*u-q-1+q+1=t*u by omega,eq_comm]

private theorem pairPlus (k t u : ℕ) :
    digitSum ((t*10^k+1)*u)+digitSum (u/10^k)=digitSum (t*u+u/10^k)+digitSum u := by
  let D := 10^k
  have dp : 0<D := by dsimp [D]; positivity
  have eq := Nat.div_add_mod u D
  have rep : u/D*D+u%D=u := by simpa only [Nat.mul_comm D] using eq
  have first := block k (u/D) (u%D) (Nat.mod_lt _ dp)
  have both := block k (t*u+u/D) (u%D) (Nat.mod_lt _ dp)
  change digitSum (u/D*D+u%D)=_ at first
  change digitSum ((t*u+u/D)*D+u%D)=_ at both
  have e : (t*u+u/D)*D+u%D=(t*D+1)*u := by
    rw [Nat.add_mul,Nat.add_assoc,rep]; ring
  rw [rep] at first
  rw [e] at both
  change digitSum ((t*D+1)*u)+digitSum (u/D)=digitSum (t*u+u/D)+digitSum u
  omega

private theorem pairMinus {k t u : ℕ} (kp : 0<k) (tp : 0<t) (up : 0<u) (last : u%10≠0) :
    digitSum u+digitSum ((t*10^k-1)*u)=9*k+1+digitSum (u/10^k)+digitSum (t*u-u/10^k-1) := by
  have ten : 10∣10^k := by simpa only [pow_one] using pow_dvd_pow 10 (show 1≤k by omega)
  have Dp : 0<10^k := by positivity
  have blockD : 10≤10^k := Nat.le_of_dvd Dp ten
  have bound : 10^k≤t*10^k := by simpa using Nat.mul_le_mul_right (10^k) (show 1≤t by omega)
  have endD := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right ten t)
  have tail : (t*10^k-1)%10=9 := by omega
  have keep : ¬10∣(t*10^k-1)*u := by
    intro bad
    have z := Nat.mod_eq_zero_of_dvd bad
    rw [Nat.mul_mod,tail] at z
    omega
  have eq := Breakpoint.reflectedAny (k:=k) (t:=t) (y:=1) up (by omega)
  simpa only [one_mul,padicValNat.eq_zero_of_not_dvd keep,Nat.mul_zero,Nat.add_zero] using eq

/-- Under agreement below b, the signed endpoint tests at each cut agree. -/
theorem matchTests {a b k r t : ℕ} (kp : 0<k) (rp : 0<r) (ab : a<b)
    (al : a%10≠0) (bl : b%10≠0) (fit : b/10^k<10^r) (tp : 0<t)
    (rangeT : t≤b/10^k) (same : ∀ n<b, digitSum (n*a)=digitSum (n*b)) :
    (observed r t (a/10^k) (a%10^r) false=observed r t (b/10^k) (b%10^r) false) ∧
    (t<b/10^k → observed r t (a/10^k) (a%10^r) true=observed r t (b/10^k) (b%10^r) true) := by
  let D := 10^k
  have ten : 10∣D := by dsimp [D]; simpa only [pow_one] using pow_dvd_pow 10 (show 1≤k by omega)
  have dp : 0<D := by dsimp [D]; positivity
  have d10 : 10≤D := Nat.le_of_dvd dp ten
  have ap : 0<a := by by_contra! h; simp [show a=0 by omega] at al
  have bp : 0<b := by omega
  have shrinks (u : ℕ) (up : 0<u) : u/D<t*u := by
    have z := Nat.div_lt_self up (show 1<D by omega)
    have ge : u≤t*u := by simpa using Nat.mul_le_mul_right u (show 1≤t by omega)
    omega
  have qle : a/D≤b/D := Nat.div_le_div_right ab.le
  have eA := plain r t (a/D) a rp (lt_of_le_of_lt qle fit) (shrinks _ ap)
  have eB := plain r t (b/D) b rp fit (shrinks _ bp)
  have cap : t*D≤b := (Nat.le_div_iff_mul_le dp).mp rangeT
  have tn : t<b := by
    have x := Nat.mul_le_mul_left t d10
    omega
  have st := same t tn
  have so := same 1 (by omega)
  simp only [one_mul] at so
  have sm := same (t*D-1) (by have pos := Nat.mul_pos tp dp; omega)
  have ma := pairMinus (k:=k) (t:=t) kp tp ap al
  have mb := pairMinus (k:=k) (t:=t) kp tp bp bl
  change digitSum a+digitSum ((t*D-1)*a)=9*k+1+digitSum (a/D)+digitSum (t*a-a/D-1) at ma
  change digitSum b+digitSum ((t*D-1)*b)=9*k+1+digitSum (b/D)+digitSum (t*b-b/D-1) at mb
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [eA.2,eB.2]; omega
  · intro strict
    change t<b/D at strict
    have bound := (Nat.le_div_iff_mul_le dp).mp (show t+1≤b/D by omega)
    rw [Nat.add_mul,one_mul] at bound
    have sp := same (t*D+1) (by omega)
    have pa := pairPlus k t a
    have pb := pairPlus k t b
    change digitSum ((t*D+1)*a)+digitSum (a/D)=digitSum (t*a+a/D)+digitSum a at pa
    change digitSum ((t*D+1)*b)+digitSum (b/D)=digitSum (t*b+b/D)+digitSum b at pb
    apply Bool.eq_iff_iff.mpr
    rw [eA.1,eB.1]; omega

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

structure Ends where
  a : ℕ
  x : ℕ
  b : ℕ
  y : ℕ
  deriving DecidableEq, BEq, Repr

def Ends.more (p : Ends) (place : ℕ) (i x j y : Fin 10) : Ends :=
  ⟨10*p.a+i,place*x+p.x,10*p.b+j,place*y+p.y⟩

def Consistent (r : ℕ) (p : Ends) : Prop :=
  ∀ (t : ℕ) (s : Bool), 0<t → t≤p.b → (s=true → t<p.b) →
    observed r t p.a p.x s=observed r t p.b p.y s

inductive Tests where
  | leaf (mask : ℕ)
  | branch (t : ℕ) (s : Bool) (no yes : Tests)

def Tests.read (r q z : ℕ) : Tests → ℕ
  | .leaf m => m
  | .branch t s no yes =>
    if observed r t q z s then yes.read r q z else no.read r q z

def Tests.valid (b : ℕ) : Tests → Bool
  | .leaf _ => true
  | .branch t s no yes =>
    decide (0<t ∧ t≤b ∧ (s=true → t<b)) && no.valid b && yes.valid b

theorem sameLeaf {p : Ends} {r : ℕ} (agree : Consistent r p)
    (tree : Tests) (valid : tree.valid p.b=true) :
    tree.read r p.a p.x=tree.read r p.b p.y := by
  induction tree with
  | leaf m => rfl
  | branch t s no yes ih0 ih1 =>
    simp only [Tests.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    have eq := agree t s valid.1.1.1 valid.1.1.2.1 valid.1.1.2.2
    simp only [Tests.read,eq]
    split
    · exact ih1 valid.2
    · exact ih0 valid.1.2

/-- Each reached leaf records a ten-bit set of possible new suffix digits for
the larger number. The two finite audits inspect left and right endpoints individually. -/
def auditL (r place : ℕ) (p : Ends) (keep : Ends → Bool) (trees : Fin 10 → Tests)
    (i x j : Fin 10) : Bool :=
  let left := p.more place i x j 0
  let mask := (trees j).read r left.a left.x
  if left.a>left.b ∨ mask=0 then true
  else decide (∀ y : Fin 10, mask.testBit y.val=true → keep (p.more place i x j y)=true)

def auditR (r place : ℕ) (p : Ends) (trees : Fin 10 → Tests) (j y : Fin 10) : Bool :=
  let right := p.more place 0 0 j y
  ((trees j).read r right.b right.y).testBit y.val

def Refines (r place : ℕ) (p : Ends) (keep : Ends → Bool) : Prop :=
  ∀ i x j y, let e := p.more place i x j y
    e.a≤e.b → Consistent r e → keep e=true

theorem certify {r place : ℕ} (p : Ends) (keep : Ends → Bool) (trees : Fin 10 → Tests)
    (v : ∀ j : Fin 10, (trees j).valid (10*p.b+j)=true)
    (l : ∀ i x j, auditL r place p keep trees i x j=true)
    (h : ∀ j y, auditR r place p trees j y=true) : Refines r place p keep := by
  intro i x j y
  dsimp only
  intro order agree
  let e := p.more place i x j y
  let tree := trees j
  let mask := tree.read r e.a e.x
  have eq : mask=tree.read r e.b e.y := sameLeaf agree tree (v j)
  have bit : mask.testBit y.val=true := eq ▸ h j y
  have ne : mask≠0 := by intro z; simp [z] at bit
  have left := l i x j
  change (if e.a>e.b ∨ mask=0 then true else
    decide (∀ y : Fin 10, mask.testBit y.val=true → keep (p.more place i x j y)=true))=true at left
  rw [if_neg (by change ¬(e.a>e.b ∨ mask=0); exact not_or.mpr ⟨not_lt_of_ge order,ne⟩),decide_eq_true_eq] at left
  exact left y bit

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def rows1 : List Ends := [
  ⟨1,1,2,2⟩,
  ⟨1,1,3,2⟩,
  ⟨1,2,1,3⟩,
  ⟨1,2,1,5⟩,
  ⟨1,2,1,7⟩,
  ⟨1,2,1,9⟩,
  ⟨1,2,2,3⟩,
  ⟨1,2,2,7⟩,
  ⟨1,3,1,2⟩,
  ⟨1,3,1,4⟩,
  ⟨1,3,1,5⟩,
  ⟨1,3,1,6⟩,
  ⟨1,3,1,8⟩,
  ⟨1,3,2,4⟩,
  ⟨1,4,1,3⟩,
  ⟨1,4,1,5⟩,
  ⟨1,4,1,7⟩,
  ⟨1,4,1,9⟩,
  ⟨1,4,2,3⟩,
  ⟨1,4,2,7⟩,
  ⟨1,5,1,2⟩,
  ⟨1,5,1,3⟩,
  ⟨1,5,1,4⟩,
  ⟨1,5,1,6⟩,
  ⟨1,5,1,7⟩,
  ⟨1,5,1,8⟩,
  ⟨1,5,1,9⟩,
  ⟨1,5,2,6⟩,
  ⟨1,5,3,6⟩,
  ⟨1,6,1,3⟩,
  ⟨1,6,1,5⟩,
  ⟨1,6,1,7⟩,
  ⟨1,6,1,9⟩,
  ⟨1,6,2,3⟩,
  ⟨1,6,2,7⟩,
  ⟨1,7,1,2⟩,
  ⟨1,7,1,4⟩,
  ⟨1,7,1,5⟩,
  ⟨1,7,1,6⟩,
  ⟨1,7,1,8⟩,
  ⟨1,7,2,4⟩,
  ⟨1,8,1,3⟩,
  ⟨1,8,1,5⟩,
  ⟨1,8,1,7⟩,
  ⟨1,8,1,9⟩,
  ⟨1,8,2,3⟩,
  ⟨1,8,2,7⟩,
  ⟨1,9,1,2⟩,
  ⟨1,9,1,4⟩,
  ⟨1,9,1,5⟩,
  ⟨1,9,1,6⟩,
  ⟨1,9,1,8⟩,
  ⟨1,9,2,8⟩,
  ⟨1,9,3,8⟩,
  ⟨2,2,3,3⟩,
  ⟨2,3,2,4⟩,
  ⟨2,4,2,3⟩,
  ⟨2,4,2,7⟩,
  ⟨2,5,2,6⟩,
  ⟨2,5,3,6⟩,
  ⟨2,6,2,5⟩,
  ⟨2,6,3,5⟩,
  ⟨2,7,2,4⟩,
  ⟨2,8,2,9⟩,
  ⟨2,9,2,8⟩,
  ⟨3,2,3,3⟩,
  ⟨3,3,3,2⟩,
  ⟨3,5,3,6⟩,
  ⟨3,6,3,5⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def keep1 (p : Ends) : Bool := rows1.contains p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def rows2 : List Ends := [
  ]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def keep2 (p : Ends) : Bool := rows2.contains p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def keep3 (_ : Ends) : Bool := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem initialCases : ∀ i x j y : Fin 10,
    0 < i.val → i.val≤j.val → 0 < x.val → 0 < y.val → Nat.gcd x.val 10≠Nat.gcd y.val 10 →
    (∀ t : Fin 10, ∀ s : Bool, 0 < t.val → t.val≤j.val → (s=true → t.val < j.val) →
      observed 1 t.val i.val x.val s=observed 1 t.val j.val y.val s) →
    keep1 ⟨i.val,x.val,j.val,y.val⟩=true := by decide +kernel

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_0 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 1 false (.branch 9 true (.leaf 0) (.branch 15 false (.leaf 3) (.leaf 0))) (.branch 15 false (.leaf 1020) (.leaf 0)))
  | 1 => (.branch 1 false (.branch 9 true (.leaf 0) (.branch 15 false (.leaf 3) (.leaf 0))) (.branch 15 false (.leaf 1020) (.leaf 0)))
  | 2 => (.branch 2 false (.branch 8 true (.leaf 0) (.branch 4 true (.leaf 33) (.leaf 0))) (.branch 4 true (.leaf 990) (.leaf 0)))
  | 3 => (.branch 2 false (.branch 8 true (.leaf 0) (.branch 4 true (.leaf 33) (.leaf 0))) (.branch 4 true (.leaf 990) (.leaf 0)))
  | 4 => (.branch 3 false (.branch 7 true (.leaf 0) (.branch 3 true (.leaf 129) (.leaf 0))) (.branch 4 true (.leaf 894) (.leaf 0)))
  | 5 => (.branch 3 false (.branch 7 true (.leaf 0) (.branch 3 true (.leaf 129) (.leaf 0))) (.branch 4 true (.leaf 894) (.leaf 0)))
  | 6 => (.branch 2 true (.branch 5 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 7 => (.branch 2 true (.branch 5 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 8 => (.branch 1 true (.branch 5 true (.leaf 0) (.branch 2 true (.leaf 1023) (.leaf 0))) (.leaf 0))
  | _ => (.branch 1 true (.branch 5 true (.leaf 0) (.branch 2 true (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_0 : Refines 2 10 ⟨1,1,2,2⟩ keep2 :=
  certify _ _ epTrees2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_1 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 1 false (.branch 19 true (.leaf 0) (.branch 15 false (.leaf 7) (.leaf 0))) (.branch 15 false (.leaf 1016) (.leaf 0)))
  | 1 => (.branch 1 false (.branch 19 true (.leaf 0) (.branch 15 false (.leaf 7) (.leaf 0))) (.branch 15 false (.leaf 1016) (.leaf 0)))
  | 2 => (.branch 4 true (.branch 5 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 3 => (.branch 4 true (.branch 5 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 4 => (.branch 3 true (.branch 5 true (.leaf 0) (.branch 4 true (.leaf 1023) (.leaf 0))) (.leaf 0))
  | 5 => (.branch 3 true (.branch 5 true (.leaf 0) (.branch 4 true (.leaf 1023) (.leaf 0))) (.leaf 0))
  | 6 => (.branch 2 true (.branch 5 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 7 => (.branch 2 true (.branch 5 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 8 => (.branch 1 true (.branch 5 true (.leaf 0) (.branch 2 true (.leaf 1023) (.leaf 0))) (.leaf 0))
  | _ => (.branch 1 true (.branch 5 true (.leaf 0) (.branch 2 true (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_1 : Refines 2 10 ⟨1,1,3,2⟩ keep2 :=
  certify _ _ epTrees2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_2 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_2 : Refines 2 10 ⟨1,2,1,3⟩ keep2 :=
  certify _ _ epTrees2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_3 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_3 : Refines 2 10 ⟨1,2,1,5⟩ keep2 :=
  certify _ _ epTrees2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_4 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_4 : Refines 2 10 ⟨1,2,1,7⟩ keep2 :=
  certify _ _ epTrees2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_5 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_5 : Refines 2 10 ⟨1,2,1,9⟩ keep2 :=
  certify _ _ epTrees2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_6 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_6 : Refines 2 10 ⟨1,2,2,3⟩ keep2 :=
  certify _ _ epTrees2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_7 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_7 : Refines 2 10 ⟨1,2,2,7⟩ keep2 :=
  certify _ _ epTrees2_7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_8 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 false (.branch 7 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 false (.branch 5 true (.leaf 0) (.branch 1 true (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_8 : Refines 2 10 ⟨1,3,1,2⟩ keep2 :=
  certify _ _ epTrees2_8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_9 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 2 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 false (.branch 7 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 false (.branch 5 true (.leaf 0) (.branch 1 true (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_9 : Refines 2 10 ⟨1,3,1,4⟩ keep2 :=
  certify _ _ epTrees2_9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_10 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 false (.branch 7 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 false (.branch 16 true (.leaf 0) (.branch 1 true (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_10 : Refines 2 10 ⟨1,3,1,5⟩ keep2 :=
  certify _ _ epTrees2_10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_11 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 6 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 false (.branch 7 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 false (.branch 5 true (.leaf 0) (.branch 1 true (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_11 : Refines 2 10 ⟨1,3,1,6⟩ keep2 :=
  certify _ _ epTrees2_11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_12 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 1 true (.branch 3 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 6 => (.branch 1 true (.branch 3 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 7 => (.branch 3 false (.branch 7 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 8 => (.branch 3 false (.branch 7 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 false (.branch 15 true (.leaf 0) (.branch 1 true (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_12 : Refines 2 10 ⟨1,3,1,8⟩ keep2 :=
  certify _ _ epTrees2_12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_13 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 true (.leaf 0) (.branch 5 false (.leaf 1023) (.leaf 0)))
  | 1 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 2 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 20 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_13 : Refines 2 10 ⟨1,3,2,4⟩ keep2 :=
  certify _ _ epTrees2_13 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_14 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_14 : Refines 2 10 ⟨1,4,1,3⟩ keep2 :=
  certify _ _ epTrees2_14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_15 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_15 : Refines 2 10 ⟨1,4,1,5⟩ keep2 :=
  certify _ _ epTrees2_15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_16 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_16 : Refines 2 10 ⟨1,4,1,7⟩ keep2 :=
  certify _ _ epTrees2_16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_17 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_17 : Refines 2 10 ⟨1,4,1,9⟩ keep2 :=
  certify _ _ epTrees2_17 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_18 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_18 : Refines 2 10 ⟨1,4,2,3⟩ keep2 :=
  certify _ _ epTrees2_18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_19 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_19 : Refines 2 10 ⟨1,4,2,7⟩ keep2 :=
  certify _ _ epTrees2_19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_20 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_20 : Refines 2 10 ⟨1,5,1,2⟩ keep2 :=
  certify _ _ epTrees2_20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_21 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 6 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 6 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 6 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 6 false (.leaf 0) (.leaf 1023))
  | 6 => (.branch 6 false (.leaf 0) (.leaf 1023))
  | 7 => (.branch 6 false (.leaf 0) (.leaf 1023))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_21 : Refines 2 10 ⟨1,5,1,3⟩ keep2 :=
  certify _ _ epTrees2_21 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_22 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 4 false (.leaf 0) (.leaf 1023))
  | 6 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_22 : Refines 2 10 ⟨1,5,1,4⟩ keep2 :=
  certify _ _ epTrees2_22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_23 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 6 false (.leaf 0) (.leaf 1023))
  | 6 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_23 : Refines 2 10 ⟨1,5,1,6⟩ keep2 :=
  certify _ _ epTrees2_23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_24 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_24 : Refines 2 10 ⟨1,5,1,7⟩ keep2 :=
  certify _ _ epTrees2_24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_25 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 6 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_25 : Refines 2 10 ⟨1,5,1,8⟩ keep2 :=
  certify _ _ epTrees2_25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_26 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 6 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 7 => (.branch 2 false (.leaf 0) (.leaf 1023))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_26 : Refines 2 10 ⟨1,5,1,9⟩ keep2 :=
  certify _ _ epTrees2_26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_27 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.branch 4 false (.leaf 0) (.leaf 33)) (.leaf 990))
  | 1 => (.branch 2 false (.branch 4 false (.leaf 0) (.leaf 33)) (.leaf 990))
  | 2 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_27 : Refines 2 10 ⟨1,5,2,6⟩ keep2 :=
  certify _ _ epTrees2_27 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_28 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.branch 6 false (.leaf 0) (.leaf 33)) (.leaf 990))
  | 1 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 2 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 8 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 4 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_28 : Refines 2 10 ⟨1,5,3,6⟩ keep2 :=
  certify _ _ epTrees2_28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_29 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_29 : Refines 2 10 ⟨1,6,1,3⟩ keep2 :=
  certify _ _ epTrees2_29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_30 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_30 : Refines 2 10 ⟨1,6,1,5⟩ keep2 :=
  certify _ _ epTrees2_30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_31 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_31 : Refines 2 10 ⟨1,6,1,7⟩ keep2 :=
  certify _ _ epTrees2_31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_32 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 4 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_32 : Refines 2 10 ⟨1,6,1,9⟩ keep2 :=
  certify _ _ epTrees2_32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_33 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_33 : Refines 2 10 ⟨1,6,2,3⟩ keep2 :=
  certify _ _ epTrees2_33 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_34 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_34 : Refines 2 10 ⟨1,6,2,7⟩ keep2 :=
  certify _ _ epTrees2_34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_35 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 1 false (.branch 3 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 6 => (.branch 1 false (.branch 3 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 7 => (.branch 3 true (.branch 7 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 8 => (.branch 3 true (.branch 7 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 true (.branch 5 true (.leaf 0) (.branch 1 false (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_35 : Refines 2 10 ⟨1,7,1,2⟩ keep2 :=
  certify _ _ epTrees2_35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_36 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 8 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 true (.branch 7 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 true (.branch 5 true (.leaf 0) (.branch 1 false (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_36 : Refines 2 10 ⟨1,7,1,4⟩ keep2 :=
  certify _ _ epTrees2_36 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_37 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 8 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 8 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 14 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 14 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 true (.branch 7 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 true (.branch 4 true (.leaf 0) (.branch 1 false (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_37 : Refines 2 10 ⟨1,7,1,5⟩ keep2 :=
  certify _ _ epTrees2_37 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_38 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 true (.branch 7 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 true (.branch 5 true (.leaf 0) (.branch 1 false (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_38 : Refines 2 10 ⟨1,7,1,6⟩ keep2 :=
  certify _ _ epTrees2_38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_39 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 6 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 3 true (.branch 7 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 3 true (.branch 15 true (.leaf 0) (.branch 1 false (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_39 : Refines 2 10 ⟨1,7,1,8⟩ keep2 :=
  certify _ _ epTrees2_39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_40 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 3 false (.branch 7 true (.leaf 0) (.branch 5 false (.leaf 9) (.leaf 0))) (.branch 5 false (.leaf 1014) (.leaf 0)))
  | 1 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 2 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 20 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_40 : Refines 2 10 ⟨1,7,2,4⟩ keep2 :=
  certify _ _ epTrees2_40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_41 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 1 false (.branch 3 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 6 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 15 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_41 : Refines 2 10 ⟨1,8,1,3⟩ keep2 :=
  certify _ _ epTrees2_41 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_42 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 15 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_42 : Refines 2 10 ⟨1,8,1,5⟩ keep2 :=
  certify _ _ epTrees2_42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_43 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 15 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_43 : Refines 2 10 ⟨1,8,1,7⟩ keep2 :=
  certify _ _ epTrees2_43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_44 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 10 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 10 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 10 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 10 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 10 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_44 : Refines 2 10 ⟨1,8,1,9⟩ keep2 :=
  certify _ _ epTrees2_44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_45 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 15 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_45 : Refines 2 10 ⟨1,8,2,3⟩ keep2 :=
  certify _ _ epTrees2_45 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_46 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 15 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_46 : Refines 2 10 ⟨1,8,2,7⟩ keep2 :=
  certify _ _ epTrees2_46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_47 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | _ => (.branch 10 true (.leaf 0) (.leaf 1023))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_47 : Refines 2 10 ⟨1,9,1,2⟩ keep2 :=
  certify _ _ epTrees2_47 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_48 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | 6 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | 7 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | 8 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | _ => (.branch 10 true (.leaf 0) (.leaf 1023))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_48 : Refines 2 10 ⟨1,9,1,4⟩ keep2 :=
  certify _ _ epTrees2_48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_49 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | _ => (.branch 10 true (.leaf 0) (.leaf 1023))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_49 : Refines 2 10 ⟨1,9,1,5⟩ keep2 :=
  certify _ _ epTrees2_49 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_50 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | _ => (.branch 10 true (.leaf 0) (.leaf 1023))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_50 : Refines 2 10 ⟨1,9,1,6⟩ keep2 :=
  certify _ _ epTrees2_50 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_51 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 4 false (.leaf 1023) (.leaf 0))
  | 6 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 7 => (.branch 2 false (.leaf 1023) (.leaf 0))
  | 8 => (.branch 10 true (.leaf 0) (.leaf 1023))
  | _ => (.branch 10 true (.leaf 0) (.leaf 1023))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_51 : Refines 2 10 ⟨1,9,1,8⟩ keep2 :=
  certify _ _ epTrees2_51 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_52 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 1 true (.branch 9 false (.leaf 0) (.branch 5 false (.leaf 768) (.leaf 0))) (.branch 5 false (.leaf 255) (.leaf 0)))
  | 1 => (.branch 1 true (.branch 9 false (.leaf 0) (.branch 5 false (.leaf 768) (.leaf 0))) (.branch 5 false (.leaf 255) (.leaf 0)))
  | 2 => (.branch 2 true (.branch 8 false (.leaf 0) (.branch 4 false (.leaf 528) (.leaf 0))) (.branch 4 false (.leaf 495) (.leaf 0)))
  | 3 => (.branch 2 true (.branch 8 false (.leaf 0) (.branch 4 false (.leaf 528) (.leaf 0))) (.branch 4 false (.leaf 495) (.leaf 0)))
  | 4 => (.branch 3 true (.branch 7 false (.leaf 0) (.branch 3 false (.leaf 516) (.leaf 0))) (.branch 4 false (.leaf 507) (.leaf 0)))
  | 5 => (.branch 3 true (.branch 7 false (.leaf 0) (.branch 3 false (.leaf 516) (.leaf 0))) (.branch 4 false (.leaf 507) (.leaf 0)))
  | 6 => (.branch 2 false (.branch 15 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 7 => (.branch 2 false (.branch 15 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 8 => (.branch 1 false (.branch 15 true (.leaf 0) (.branch 2 false (.leaf 1023) (.leaf 0))) (.leaf 0))
  | _ => (.branch 1 false (.branch 15 true (.leaf 0) (.branch 2 false (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_52 : Refines 2 10 ⟨1,9,2,8⟩ keep2 :=
  certify _ _ epTrees2_52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_53 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 1 true (.branch 19 false (.leaf 0) (.branch 5 false (.leaf 896) (.leaf 0))) (.branch 5 false (.leaf 127) (.leaf 0)))
  | 1 => (.branch 1 true (.branch 19 false (.leaf 0) (.branch 5 false (.leaf 896) (.leaf 0))) (.branch 5 false (.leaf 127) (.leaf 0)))
  | 2 => (.branch 4 false (.branch 25 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 3 => (.branch 4 false (.branch 25 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 4 => (.branch 3 false (.branch 25 true (.leaf 0) (.branch 4 false (.leaf 1023) (.leaf 0))) (.leaf 0))
  | 5 => (.branch 3 false (.branch 25 true (.leaf 0) (.branch 4 false (.leaf 1023) (.leaf 0))) (.leaf 0))
  | 6 => (.branch 2 false (.branch 25 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 7 => (.branch 2 false (.branch 25 true (.leaf 0) (.leaf 1023)) (.leaf 0))
  | 8 => (.branch 1 false (.branch 25 true (.leaf 0) (.branch 2 false (.leaf 1023) (.leaf 0))) (.leaf 0))
  | _ => (.branch 1 false (.branch 25 true (.leaf 0) (.branch 2 false (.leaf 1023) (.leaf 0))) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_53 : Refines 2 10 ⟨1,9,3,8⟩ keep2 :=
  certify _ _ epTrees2_53 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_54 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_54 : Refines 2 10 ⟨2,2,3,3⟩ keep2 :=
  certify _ _ epTrees2_54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_55 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 20 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_55 : Refines 2 10 ⟨2,3,2,4⟩ keep2 :=
  certify _ _ epTrees2_55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_56 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_56 : Refines 2 10 ⟨2,4,2,3⟩ keep2 :=
  certify _ _ epTrees2_56 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_57 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_57 : Refines 2 10 ⟨2,4,2,7⟩ keep2 :=
  certify _ _ epTrees2_57 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_58 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 5 false (.branch 1 false (.branch 6 false (.leaf 0) (.leaf 3)) (.leaf 1020)) (.leaf 0))
  | 6 => (.branch 4 true (.branch 6 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 7 => (.branch 4 true (.branch 6 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 8 => (.branch 2 true (.branch 6 true (.leaf 1023) (.leaf 0)) (.leaf 0))
  | _ => (.branch 2 true (.branch 6 true (.leaf 1023) (.leaf 0)) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_58 : Refines 2 10 ⟨2,5,2,6⟩ keep2 :=
  certify _ _ epTrees2_58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_59 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.branch 6 false (.leaf 0) (.leaf 33)) (.leaf 990))
  | 1 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 2 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 30 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_59 : Refines 2 10 ⟨2,5,3,6⟩ keep2 :=
  certify _ _ epTrees2_59 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_60 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 1 false (.branch 6 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 6 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 25 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_60 : Refines 2 10 ⟨2,6,2,5⟩ keep2 :=
  certify _ _ epTrees2_60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_61 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 8 true (.branch 7 false (.leaf 0) (.branch 2 false (.leaf 264) (.leaf 0))) (.branch 6 false (.leaf 759) (.leaf 0)))
  | 1 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 2 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 3 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 4 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 5 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 25 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_61 : Refines 2 10 ⟨2,6,3,5⟩ keep2 :=
  certify _ _ epTrees2_61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_62 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 20 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 20 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_62 : Refines 2 10 ⟨2,7,2,4⟩ keep2 :=
  certify _ _ epTrees2_62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_63 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 5 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 15 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 15 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_63 : Refines 2 10 ⟨2,8,2,9⟩ keep2 :=
  certify _ _ epTrees2_63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_64 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 5 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 20 true (.leaf 0) (.leaf 1023))
  | 6 => (.branch 20 true (.leaf 0) (.leaf 1023))
  | 7 => (.branch 20 true (.leaf 0) (.leaf 1023))
  | 8 => (.branch 20 true (.leaf 0) (.leaf 1023))
  | _ => (.branch 20 true (.leaf 0) (.leaf 1023))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_64 : Refines 2 10 ⟨2,9,2,8⟩ keep2 :=
  certify _ _ epTrees2_64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_65 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 1 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 2 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 3 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 4 => (.branch 15 false (.leaf 0) (.leaf 1023))
  | 5 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 5 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 5 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_65 : Refines 2 10 ⟨3,2,3,3⟩ keep2 :=
  certify _ _ epTrees2_65 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_66 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 1 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 2 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 3 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 4 => (.branch 15 false (.leaf 1023) (.leaf 0))
  | 5 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 6 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 7 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 8 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | _ => (.branch 30 true (.leaf 0) (.leaf 1023))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_66 : Refines 2 10 ⟨3,3,3,2⟩ keep2 :=
  certify _ _ epTrees2_66 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_67 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.branch 6 false (.leaf 0) (.leaf 33)) (.leaf 990))
  | 1 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 2 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 3 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 4 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 5 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 30 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 30 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_67 : Refines 2 10 ⟨3,5,3,6⟩ keep2 :=
  certify _ _ epTrees2_67 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private def epTrees2_68 (j : Fin 10) : Tests :=
  match j.val with
  | 0 => (.branch 2 false (.branch 6 false (.leaf 1023) (.leaf 0)) (.leaf 0))
  | 1 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 2 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 3 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 4 => (.branch 30 true (.leaf 0) (.leaf 1023))
  | 5 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 6 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 7 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | 8 => (.branch 25 true (.leaf 1023) (.leaf 0))
  | _ => (.branch 25 true (.leaf 1023) (.leaf 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem epCheck2_68 : Refines 2 10 ⟨3,6,3,5⟩ keep2 :=
  certify _ _ epTrees2_68 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints

deriving instance ReflBEq for Ends
deriving instance LawfulBEq for Ends

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem bank2 (p : Ends) (mem : keep1 p=true) : Refines 2 10 p keep2 := by
  change (rows1.contains p)=true at mem
  have m : p∈rows1 := List.contains_iff_mem.mp mem
  simp only [rows1,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst p; exact epCheck2_0
  · subst p; exact epCheck2_1
  · subst p; exact epCheck2_2
  · subst p; exact epCheck2_3
  · subst p; exact epCheck2_4
  · subst p; exact epCheck2_5
  · subst p; exact epCheck2_6
  · subst p; exact epCheck2_7
  · subst p; exact epCheck2_8
  · subst p; exact epCheck2_9
  · subst p; exact epCheck2_10
  · subst p; exact epCheck2_11
  · subst p; exact epCheck2_12
  · subst p; exact epCheck2_13
  · subst p; exact epCheck2_14
  · subst p; exact epCheck2_15
  · subst p; exact epCheck2_16
  · subst p; exact epCheck2_17
  · subst p; exact epCheck2_18
  · subst p; exact epCheck2_19
  · subst p; exact epCheck2_20
  · subst p; exact epCheck2_21
  · subst p; exact epCheck2_22
  · subst p; exact epCheck2_23
  · subst p; exact epCheck2_24
  · subst p; exact epCheck2_25
  · subst p; exact epCheck2_26
  · subst p; exact epCheck2_27
  · subst p; exact epCheck2_28
  · subst p; exact epCheck2_29
  · subst p; exact epCheck2_30
  · subst p; exact epCheck2_31
  · subst p; exact epCheck2_32
  · subst p; exact epCheck2_33
  · subst p; exact epCheck2_34
  · subst p; exact epCheck2_35
  · subst p; exact epCheck2_36
  · subst p; exact epCheck2_37
  · subst p; exact epCheck2_38
  · subst p; exact epCheck2_39
  · subst p; exact epCheck2_40
  · subst p; exact epCheck2_41
  · subst p; exact epCheck2_42
  · subst p; exact epCheck2_43
  · subst p; exact epCheck2_44
  · subst p; exact epCheck2_45
  · subst p; exact epCheck2_46
  · subst p; exact epCheck2_47
  · subst p; exact epCheck2_48
  · subst p; exact epCheck2_49
  · subst p; exact epCheck2_50
  · subst p; exact epCheck2_51
  · subst p; exact epCheck2_52
  · subst p; exact epCheck2_53
  · subst p; exact epCheck2_54
  · subst p; exact epCheck2_55
  · subst p; exact epCheck2_56
  · subst p; exact epCheck2_57
  · subst p; exact epCheck2_58
  · subst p; exact epCheck2_59
  · subst p; exact epCheck2_60
  · subst p; exact epCheck2_61
  · subst p; exact epCheck2_62
  · subst p; exact epCheck2_63
  · subst p; exact epCheck2_64
  · subst p; exact epCheck2_65
  · subst p; exact epCheck2_66
  · subst p; exact epCheck2_67
  · subst p; exact epCheck2_68

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints
open OMA.S_mo_94765

/-- The finite audits only need one-digit and two-digit prefix/suffix pairs. -/
theorem mixedOfAudits (accept : Ends → Bool)
    (first : ∀ i x j y : Fin 10,
      0 < i.val → i.val≤j.val → 0 < x.val → 0 < y.val → Nat.gcd x.val 10≠Nat.gcd y.val 10 →
      (∀ t : Fin 10, ∀ s : Bool, 0 < t.val → t.val≤j.val → (s=true → t.val < j.val) →
        observed 1 t.val i.val x.val s=observed 1 t.val j.val y.val s) →
      accept ⟨i.val,x.val,j.val,y.val⟩=true)
    (second : ∀ p : Ends, accept p=true → Refines 2 10 p (fun _ => false))
    {k a b : ℕ} (lo : 10^k≤a) (ab : a<b) (hi : b<10^k*10) (large : 10000<b)
    (da : a%10≠0) (db : b%10≠0) (mixed : Nat.gcd a 10≠Nat.gcd b 10) :
    ∃ n, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  obtain _|k := k
  · norm_num at hi; omega
  have kp : 0<k := by
    by_contra! z
    rw [show k=0 by omega] at hi
    norm_num at hi; omega
  let D := 10^k
  let C := 10^(k+1)
  have dp : 0<D := by dsimp [D]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  have rel : C=D*10 := pow_succ _ _
  change C≤a at lo
  change b<C*10 at hi
  have e1 (u : ℕ) : u/D/10=u/C := by rw [Nat.div_div_eq_div_mul,←rel]
  have jrange : b/C<10 := (Nat.div_lt_iff_lt_mul cp).mpr (by simpa only [Nat.mul_comm C] using hi)
  have irange : a/C≤b/C := Nat.div_le_div_right ab.le
  have ipos : 1≤a/C := (Nat.le_div_iff_mul_le cp).mpr (by simpa using lo)
  have b2 : b/D<10^2 := by
    have m := e1 b
    norm_num
    omega
  let i : Fin 10 := ⟨a/C,by omega⟩
  let j : Fin 10 := ⟨b/C,jrange⟩
  let x : Fin 10 := ⟨a%10,Nat.mod_lt _ (by decide)⟩
  let y : Fin 10 := ⟨b%10,Nat.mod_lt _ (by decide)⟩
  let p : Ends := ⟨i.val,x.val,j.val,y.val⟩
  have gcdEnd (u : ℕ) : Nat.gcd (u%10) 10=Nat.gcd u 10 :=
    (Nat.gcd_rec 10 u).symm.trans (Nat.gcd_comm _ _)
  have mixed' : Nat.gcd x.val 10≠Nat.gcd y.val 10 := by
    change Nat.gcd (a%10) 10≠Nat.gcd (b%10) 10
    rwa [gcdEnd,gcdEnd]
  by_contra! none
  have same (n : ℕ) (nb : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact none n (by omega) nb
  have pass : accept p=true := by
    apply first i x j y ipos irange (Nat.pos_of_ne_zero da) (Nat.pos_of_ne_zero db) mixed'
    intro t s tp top strict
    have checks := matchTests (k:=k+1) (r:=1) (by omega) (by decide) ab da db
      (by simpa only [pow_one] using jrange) tp top same
    cases s with
    | false => exact checks.1
    | true => exact checks.2 (strict rfl)
  let newQ (u : ℕ) : Fin 10 := ⟨u/D%10,Nat.mod_lt _ (by decide)⟩
  let newZ (u : ℕ) : Fin 10 := ⟨u%100/10,by omega⟩
  have qe (u : ℕ) : 10*(u/C)+(newQ u).val=u/D := by
    rw [←e1]; dsimp [newQ]; omega
  have ze (u : ℕ) : 10*(newZ u).val+u%10=u%100 := by dsimp [newZ]; omega
  have rep : p.more 10 (newQ a) (newZ a) (newQ b) (newZ b)=⟨a/D,a%100,b/D,b%100⟩ := by
    change Ends.mk (10*(a/C)+(newQ a).val) (10*(newZ a).val+a%10) (10*(b/C)+(newQ b).val)
        (10*(newZ b).val+b%10)=_
    rw [qe,qe,ze,ze]
  have c := second p pass (newQ a) (newZ a) (newQ b) (newZ b)
  dsimp only at c
  rw [rep] at c
  have clash : false=true := c (Nat.div_le_div_right ab.le) (by
    intro t s tp top strict
    have checks := matchTests (k:=k) (r:=2) kp (by decide) ab da db b2 tp top same
    cases s with
    | false => exact checks.1
    | true => exact checks.2 (strict rfl))
  contradiction

end MO94765Work.Endpoints

namespace MO94765Work.Endpoints
open OMA.S_mo_94765

theorem mixedBranch {k a b : ℕ} (lo : 10^k≤a) (ab : a<b) (hi : b<10^k*10)
    (large : 10000<b) (da : a%10≠0) (db : b%10≠0) (mixed : Nat.gcd a 10≠Nat.gcd b 10) :
    ∃ n, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) :=
  mixedOfAudits keep1 initialCases (fun p h => bank2 p h) lo ab hi large da db mixed

end MO94765Work.Endpoints

namespace MO94765Work.Integration
open OMA.S_mo_94765

/-- Classify the last digits after the finite interval has been discharged. -/
theorem finish
    (mixedCase : ∀ {k a b : ℕ}, 10^k≤a → a<b → b<10^k*10 → 10000<b →
      a%10≠0 → b%10≠0 → Nat.gcd a 10≠Nat.gcd b 10 →
      ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b)) :
    OMA.R_mo_94765_R1_H1_R1.H2 := by
  intro k a b lo ab hi da db mass _
  by_cases small : b≤10000
  · exact Bounded.belowTenThousand ab small da db
  have large : 10000<b := by omega
  by_cases types : Nat.gcd a 10=Nat.gcd b 10
  · have transfer (d : ℕ) (left : d∣a) (ten : d∣10) : d∣b :=
      (types ▸ Nat.dvd_gcd left ten : d∣Nat.gcd b 10).trans (Nat.gcd_dvd_left b 10)
    by_cases even : 2∣a
    · exact Common.sharedBranch lo ab hi large da db mass (Or.inl ⟨even,transfer 2 even (by decide)⟩)
    by_cases five : 5∣a
    · exact Common.sharedBranch lo ab hi large da db mass (Or.inr ⟨five,transfer 5 five (by decide)⟩)
    have au : Nat.Coprime 10 a := by
      change Nat.gcd 10 a=1
      rw [Nat.gcd_rec]
      have cases : a%10=1 ∨ a%10=3 ∨ a%10=7 ∨ a%10=9 := by omega
      rcases cases with h|h|h|h <;> rw [h] <;> decide
    have bu : Nat.Coprime 10 b := by
      change Nat.gcd 10 b=1
      rw [Nat.gcd_comm,←types,Nat.gcd_comm]
      exact au
    exact Breakpoint.unitBranch lo ab hi large au bu mass
  · exact mixedCase lo ab hi large da db types

end MO94765Work.Integration

private theorem m94_h12 : OMA.R_mo_94765_R1_H1_R1.H2 := by
  exact MO94765Work.Integration.finish MO94765Work.Endpoints.mixedBranch

end M94_H12

section M94_H2

/- For Q = 10^k the multipliers t and Q ± t for 1 ≤ t ≤ 7 suffice.
Splitting the products at Q makes the discrepancies depend on decimal
carries and borrows in additions of a number smaller than 35. The leading
quotients have eighteen profiles. The remaining carry chain beyond the two
low digits is represented by a nonnegative integer, without a length bound.
The final finite certificate checks consistency of the resulting equalities.
The decimal block and complement lemmas are from the imported reduction. -/

namespace DigitSeparation
open OMA.S_mo_94765 OMA.R_mo_94765_R1
private abbrev sd (x : ℕ) : ℤ := (digitSum x : ℤ)
private def up (x : ℕ) : ℤ := sd x + 1 - sd (x+1)
private def down (x : ℕ) : ℤ := sd (x-1) + 1 - sd x
private def zbit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private lemma sd_split (x : ℕ) : sd x = sd (x/10) + (x%10 : ℕ) := by
  exact_mod_cast ds_split x
private lemma sd_pair (x : ℕ) : sd x = sd (x/100) + (x/10%10 : ℕ) + (x%10 : ℕ) := by
  have a := sd_split x
  have b := sd_split (x/10)
  rw [Nat.div_div_eq_div_mul, show (10*10 : ℕ)=100 by decide] at b
  omega
private lemma sd_zero : sd 0 = 0 := by simp [sd,digitSum]
private lemma up_nonneg (x : ℕ) : 0 ≤ up x := by
  have h := ds_succ_le x
  unfold up sd
  omega
private lemma down_nonneg {x : ℕ} (h : 0 < x) : 0 ≤ down x := by
  have e := up_nonneg (x-1)
  simpa [up,down,Nat.sub_add_cancel h] using e
private lemma down_unit (x : ℕ) (h : x%10 ≠ 0) : down x = 0 := by
  have a := sd_split x
  have b := sd_split (x-1)
  rw [show (x-1)/10=x/10 by omega] at b
  unfold down
  omega
private lemma down_ten {x : ℕ} (hx : 0 < x) (h : x%10=0) :
    down x = 9+down (x/10) := by
  have a := sd_split x
  have b := sd_split (x-1)
  rw [show (x-1)/10=x/10-1 by omega] at b
  unfold down
  omega

private def plus0 (u q : ℕ) : ℤ :=
  zbit (10 ≤ u%10+q%10) + zbit (100 ≤ u+q)
private def minus0 (u q : ℕ) : ℤ :=
  zbit (u%10 ≤ q%10) + zbit (u ≤ q)
private def trail (t u : ℕ) : ℤ :=
  if t*u%10 ≠ 0 then 0 else if t*u%100 ≠ 0 then 1 else 2

private lemma plus_digits (x q : ℕ) (hq : q < 100) :
    sd x+sd q-sd (x+q) = 9*plus0 (x%100) q +
    (if 100 ≤ x%100+q then up (x/100) else 0) := by
  have a := sd_pair x
  have b := sd_pair q
  have c := sd_pair (x+q)
  rw [show q/100=0 by omega,sd_zero] at b
  unfold plus0 zbit up
  rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
  split_ifs <;> first
    | (rw [show (x+q)/100 = x/100+1 by omega] at c; omega)
    | (rw [show (x+q)/100 = x/100 by omega] at c; omega)

private lemma minus_digits (x q : ℕ) (hx : x%10 ≠ 0) (hq : q < 100) (hqx : q < x) :
    sd (x-1-q)+sd q-sd (x-1) = 9*minus0 (x%100) q +
    (if x%100 ≤ q then down (x/100) else 0) := by
  have a := sd_pair (x-1)
  have b := sd_pair q
  have c := sd_pair (x-1-q)
  rw [show q/100=0 by omega,sd_zero] at b
  rw [show (x-1)/100=x/100 by omega] at a
  unfold minus0 zbit down
  rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
  split_ifs <;> first
    | (rw [show (x-1-q)/100 = x/100-1 by omega] at c; omega)
    | (rw [show (x-1-q)/100 = x/100 by omega] at c; omega)

private lemma trail_digits (t x : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 7) (hx : x%10 ≠ 0) :
    down (t*x) = 9*trail t (x%100) ∧ t*x%1000 ≠ 0 := by
  have hz : t*x%1000 ≠ 0 := by interval_cases t <;> omega
  refine ⟨?_,hz⟩
  have c100 : t*(x%100)%100 = t*x%100 := Nat.mul_mod_mod ..
  have c10 : t*(x%100)%10 = t*x%10 := by
    rw [Nat.mul_mod t (x%100), Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100), ← Nat.mul_mod]
  unfold trail
  rw [c100,c10]
  by_cases h10 : t*x%10=0
  · rw [if_neg (not_not_intro h10),down_ten (by omega) h10]
    by_cases h100 : t*x%100=0
    · rw [if_neg (not_not_intro h100),down_ten (by omega) (show t*x/10%10=0 by omega)]
      rw [down_unit _ (by omega)]
      norm_num
    · rw [if_pos h100,down_unit _ (by omega)]
      norm_num
  · rw [if_pos h10,down_unit _ h10]
    norm_num

private lemma split_block (k q r : ℕ) (h : r < 10^k) : sd (10^k*q+r)=sd q+sd r := by
  exact_mod_cast ds_block k q r h

private lemma two_tests (k x t q r : ℕ) (hx : x%10 ≠ 0) (ht : t < 10^k)
    (he : t*x=10^k*q+r) (hr : r < 10^k) (hr0 : 0 < r) (hqx : q < x) :
    sd ((10^k+t)*x)-sd (t*x)-sd x = -(sd x+sd q-sd (x+q)) ∧
    sd ((10^k-t)*x)+sd (t*x)-sd x-9*k =
      sd (x-1-q)+sd q-sd (x-1)-down (t*x) := by
  let Q := 10^k
  have de := split_block k q r hr
  have pe : (10^k+t)*x = 10^k*(x+q)+r := by rw [Nat.add_mul,he]; ring
  have te : t*x-1=10^k*q+(r-1) := by omega
  have mr : 10^k-r < 10^k := by omega
  have mo : (10^k-t)*x = 10^k*(x-1-q)+(10^k-r) := by
    have e1 : 10^k = 10^k-t+t := by omega
    have e2 : x = x-1-q+q+1 := by omega
    have e3 := congrArg (· * x) e1
    rw [Nat.add_mul,he] at e3
    have e4 := congrArg (10^k * ·) e2
    simp only [Nat.mul_add,Nat.mul_one] at e4
    omega
  have cm := ds_complement k (r-1) (by omega)
  have eqc : sd (10^k-r) + sd (r-1) = 9*k := by
    rw [show 10^k-1-(r-1)=10^k-r by omega] at cm
    exact_mod_cast cm
  have du := down_unit x hx
  unfold down at du ⊢
  rw [pe, split_block _ _ _ hr, mo, split_block _ _ _ mr, te,
      split_block k q (r-1) (by omega), he, de]
  omega
private def starts : List ℕ := [0,60,70,84,105,120,140,168,180,210,240,252,280,300,315,336,350,360]
private def ts : List ℕ := [7,4,6,5,3,2,1]
private def key (x : ℕ) : ℕ := (starts.filter (· ≤ x)).getLastD 0
private def nextKey (s : ℕ) : ℕ := (starts.find? (s < ·)).getD 420
private def qnum (s t : ℕ) : ℕ := t*s/420

private structure Conditions where
  x : ℤ
  y : ℤ
  z : ℤ
private def emptyC : Conditions := ⟨50,50,50⟩
private def consistent (s : Conditions) (x y : ℤ) : Prop :=
  (s.x = 50 ∨ s.x=x) ∧ (s.y=50 ∨ s.y=y) ∧ (s.z=50 ∨ s.z=x-y)
private def impose (s : Conditions) (aa bb : Bool) (a b : ℤ) : Option Conditions :=
  if aa then
    if bb then
      if s.z=50 ∨ s.z=b-a then some {s with z:=b-a} else none
    else if 0 ≤ b-a ∧ (s.x=50 ∨ s.x=b-a) then some {s with x:=b-a} else none
  else if bb then
    if 0 ≤ a-b ∧ (s.y=50 ∨ s.y=a-b) then some {s with y:=a-b} else none
  else if a=b then some s else none
private def possible (s : Conditions) : Bool :=
  decide ((s.x ≠ 50 → s.y ≠ 50 → s.z ≠ 50 → s.x-s.y=s.z) ∧
    (s.x ≠ 50 → s.z ≠ 50 → s.z ≤ s.x) ∧ (s.y ≠ 50 → s.z ≠ 50 → 0 ≤ s.y+s.z))
private lemma impose_spec {s : Conditions} {x y a b : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : consistent s x y) (aa bb : Bool)
    (e : a + (if aa then x else 0) = b + (if bb then y else 0)) :
    ∃ s', impose s aa bb a b = some s' ∧ consistent s' x y := by
  obtain ⟨h1,h2,h3⟩ := h
  cases aa <;> cases bb <;> simp at e <;> simp [impose,consistent] <;> omega
private lemma possible_spec {s : Conditions} {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : consistent s x y) : possible s = true := by
  obtain ⟨h1,h2,h3⟩ := h
  unfold possible
  apply decide_eq_true
  omega

private def qa (s t : ℕ) := qnum s t
private def qb (l s t : ℕ) := l*t+qnum s t
private def pA (u q : ℕ) := decide (10 ≤ u%10+q)
private def mA (u q : ℕ) := decide (u%10 ≤ q)
private def pB (u q : ℕ) := decide (100 ≤ u+q)
private def mB (u q : ℕ) := decide (u ≤ q)
private def bInt (b : Bool) : ℤ := if b then 1 else 0
private def usable (near : Bool) (u t : ℕ) : Bool := !near || decide (t < u)

private def scan (sa sb l u v : ℕ) (near : Bool) :
    List ℕ → Conditions → Conditions → Bool
  | [], p, m => possible p && possible m
  | t::tl, p, m =>
    let a := qa sa t
    let b := qb l sb t
    let ps := if usable near v t then
      impose p (pA u a) (pB v b) (bInt (pA u a)) (plus0 v b) else some p
    match ps with
    | none => false
    | some p' =>
      match impose m (mA u a) (mB v b) (bInt (mA u a)-trail t u) (minus0 v b-trail t v) with
      | none => false
      | some m' => scan sa sb l u v near tl p' m'

private def compat (sa sb l u v : ℕ) (near : Bool) (xp yp xm ym : ℤ) (t : ℕ) : Prop :=
  let a := qa sa t
  let b := qb l sb t
  (usable near v t = true → bInt (pA u a) + (if pA u a then xp else 0) =
    plus0 v b + (if pB v b then yp else 0)) ∧
  bInt (mA u a)-trail t u + (if mA u a then xm else 0) =
    minus0 v b-trail t v + (if mB v b then ym else 0)

private lemma scan_spec (sa sb l u v : ℕ) (near : Bool) (xp yp xm ym : ℤ)
    (hxp : 0 ≤ xp) (hyp : 0 ≤ yp) (hxm : 0 ≤ xm) (hym : 0 ≤ ym)
    (tl : List ℕ) (p m : Conditions) (hp : consistent p xp yp) (hm : consistent m xm ym)
    (h : ∀ t ∈ tl, compat sa sb l u v near xp yp xm ym t) :
    scan sa sb l u v near tl p m = true := by
  induction tl generalizing p m with
  | nil => simp [scan,possible_spec hxp hyp hp,possible_spec hxm hym hm]
  | cons t tl ih =>
    obtain ⟨plus,minus⟩ := h t (by simp)
    obtain ⟨m',em,hm'⟩ := impose_spec hxm hym hm _ _ minus
    have ht : ∀ t ∈ tl, compat sa sb l u v near xp yp xm ym t := fun r hr => h r (by simp [hr])
    by_cases hu : usable near v t = true
    · obtain ⟨p',ep,hp'⟩ := impose_spec hxp hyp hp _ _ (plus hu)
      simp only [scan,hu,if_true,ep,em]
      exact ih p' m' hp' hm' ht
    · simp only [scan,hu,em]
      exact ih p m' hp hm' ht

private def uaList : List ℕ := [1,2,3,4,5,6,7,8,9,25]
private def dsTwo (x : ℕ) := x/10+x%10
private def lowerHead (s d : ℕ) : Bool :=
  ((List.range 100).any fun h => decide (100*s/420 ≤ h ∧ h ≤ (100*nextKey s-1)/420 ∧ dsTwo h ≤ d))
private def badNear (sa u v : ℕ) : Bool :=
  lowerHead sa (1+v-u%10) && decide (u%10 ≤ 1+v) && scan sa 0 1 u v true ts emptyC emptyC
private def representatives : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,5),(0,25),(60,1),(60,9),(70,1),(70,9),
   (84,1),(84,9),(105,1),(105,9),(120,2),(120,8),(140,1),(140,2),
   (140,8),(140,9),(168,2),(168,8),(210,1),(210,2),(210,8),(210,9),
   (280,2),(280,8),(300,5),(300,25),(350,5),(350,25),(360,4),(360,6)]

private def equivalentAt (s u s' u' t : ℕ) : Prop :=
  pA u (qa s t) = pA u' (qa s' t) ∧ mA u (qa s t) = mA u' (qa s' t) ∧ trail t u = trail t u'
private instance (s u s' u' t : ℕ) : Decidable (equivalentAt s u s' u' t) :=
  by unfold equivalentAt; infer_instance
private lemma representative_exists (s u : ℕ) (hs : s∈starts) (hu : u∈uaList) :
    ∃ p ∈ representatives, ∀ t∈ts, equivalentAt s u p.1 p.2 t := by
  have tab : (starts.all fun s => uaList.all fun u => representatives.any fun p =>
      ts.all fun t => decide (equivalentAt s u p.1 p.2 t)) = true := by decide +kernel
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tab s hs) u hu)
  exact ⟨p,hp,fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)⟩

private lemma scan_equivalent (sa u sa' u' sb l v : ℕ) (near : Bool) (tl : List ℕ) (p m : Conditions)
    (h : ∀ t∈tl, equivalentAt sa u sa' u' t) :
    scan sa sb l u v near tl p m = scan sa' sb l u' v near tl p m := by
  induction tl generalizing p m with
  | nil => rfl
  | cons t tl ih =>
    obtain ⟨hp,hm,ht⟩ := h t (by simp)
    have rest := fun p m => ih p m (fun x hx => h x (by simp [hx]))
    simp only [scan,hp,hm,ht,rest]

private def certFar (l : ℕ) : Bool :=
  starts.any fun sb => (List.range 100).any fun v =>
    decide (l < v%10 ∧ v%10+l < 10) && representatives.any fun p =>
      scan p.1 sb l p.2 v false ts emptyC emptyC
private def certNear : Bool := starts.any fun sa => uaList.any fun u =>
  (List.range 7).any fun a => badNear sa u (a+2)
private lemma plus_one (x q : ℕ) (hq : q < 10) :
    sd x+sd q-sd (x+q) = if 10 ≤ x%10+q then 9+up (x/10) else 0 := by
  have a := sd_split x
  have b := ds_small q hq
  have b' : sd q = q := by exact_mod_cast b
  have c := sd_split (x+q)
  unfold up
  split_ifs <;> first
    | (rw [show (x+q)/10 = x/10+1 by omega] at c; omega)
    | (rw [show (x+q)/10 = x/10 by omega] at c; omega)

private lemma minus_one (x q : ℕ) (hx : x%10 ≠ 0) (hq : q < 10) (hqx : q < x) :
    sd (x-1-q)+sd q-sd (x-1) = if x%10 ≤ q then 9+down (x/10) else 0 := by
  have a := sd_split (x-1)
  rw [show (x-1)/10=x/10 by omega] at a
  have b' : sd q = q := by exact_mod_cast ds_small q hq
  have c := sd_split (x-1-q)
  unfold down
  split_ifs <;> first
    | (rw [show (x-1-q)/10 = x/10-1 by omega] at c; omega)
    | (rw [show (x-1-q)/10 = x/10 by omega] at c; omega)

private lemma down_all (x : ℕ) : 0 ≤ down x := by
  by_cases h : x=0
  · simp [h,down]
  · exact down_nonneg (by omega)

private lemma base_quotient (x Q t : ℕ) (ht : 0 < t) (hd : t∣420) :
    qnum (420*x/Q) t = t*x/Q := by
  obtain ⟨d,hd⟩ := hd
  have hdp : 0 < d := by
    by_contra! h
    have z : d=0 := by omega
    simp [z] at hd
  unfold qnum
  rw [hd]
  calc
    t*((t*d*x)/Q)/(t*d) = (t*d*x/Q)/d := Nat.mul_div_mul_left _ _ ht
    _ = (t*d*x)/(Q*d) := Nat.div_div_eq_div_mul ..
    _ = d*(t*x)/(d*Q) := by congr 1 <;> ring
    _ = t*x/Q := Nat.mul_div_mul_left _ _ hdp

private lemma keyFacts (x : Fin 420) : key x.val ∈ starts ∧ key x.val ≤ x.val ∧
    x.val < nextKey (key x.val) ∧ ∀ t ∈ ts, qnum (key x.val) t = qnum x.val t := by
  revert x
  decide +kernel

private lemma tFacts (t : ℕ) (ht : t∈ts) : 1 ≤ t ∧ t ≤ 7 ∧ t∣420 := by
  simp [ts] at ht
  rcases ht with h|h|h|h|h|h|h <;> subst t <;> decide

private def tailKey (i : ℕ) : ℕ := if i%10=5 ∧ 25∣i then 25 else i%10

private lemma tailFacts (x : ℕ) (hx : x%10 ≠ 0) :
    tailKey (x%100) ∈ uaList ∧ (tailKey (x%100))%10=x%10 ∧
      ∀ t ∈ ts, trail t (tailKey (x%100))=trail t (x%100) := by
  have tab : ∀ i : Fin 100, i.val%10 ≠ 0 →
      tailKey i.val ∈ uaList ∧ (tailKey i.val)%10=i.val%10 ∧
        ∀ t ∈ ts, trail t (tailKey i.val)=trail t i.val := by decide +kernel
  have e : (x%100)%10=x%10 := Nat.mod_mod_of_dvd _ (by decide)
  simpa only [e] using tab ⟨x%100,Nat.mod_lt _ (by decide)⟩ (by simpa only [e])

private lemma product_test (k x t : ℕ) (hk : 3 ≤ k) (hx : x%10 ≠ 0) (ht : t∈ts) :
    let Q := 10^k
    let q := t*x/Q
    let r := t*x%Q
    (t*x=Q*q+r) ∧ r < Q ∧ 0 < r ∧ q < x ∧ t < Q := by
  have ht' := tFacts t ht
  have H : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 1 ≤ 10) hk
  have D : 1000 ∣ 10^k := pow_dvd_pow 10 hk
  have tr := (trail_digits t x ht'.1 ht'.2.1 hx).2
  have xp : 0 < x := by by_contra! h; simp [show x=0 by omega] at hx
  dsimp only
  refine ⟨(Nat.div_add_mod _ _).symm,Nat.mod_lt _ (by omega),?_,?_,by omega⟩
  · by_contra! h
    have : 10^k∣t*x := Nat.dvd_of_mod_eq_zero (by omega)
    exact tr (Nat.mod_eq_zero_of_dvd (dvd_trans D this))
  · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 10^k)).2
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right (by omega : t < 10^k) xp

private lemma apply_tests (k a b t : ℕ) (hk : 3 ≤ k) (ha : a%10 ≠ 0) (hb : b%10 ≠ 0)
    (ht : t∈ts) (hQ : 10^k ≤ b) (_hpos : 0 < b%10)
    (ds : sd a=sd b) (same : ∀ m, 0 < m → m < b → sd (m*a)=sd (m*b)) :
    let Q := 10^k
    let f := fun x => t*x/Q
    (Q+t < b → sd a+sd (f a)-sd (a+f a)=sd b+sd (f b)-sd (b+f b)) ∧
      sd (a-1-f a)+sd (f a)-sd (a-1)-down (t*a) =
        sd (b-1-f b)+sd (f b)-sd (b-1)-down (t*b) := by
  dsimp only
  obtain ⟨ae,ar,az,aq,tq⟩ := product_test k a t hk ha ht
  obtain ⟨be,br,bz,bq,_⟩ := product_test k b t hk hb ht
  obtain ⟨ap,am⟩ := two_tests k a t _ _ ha tq ae ar az aq
  obtain ⟨bp,bm⟩ := two_tests k b t _ _ hb tq be br bz bq
  have tpos := (tFacts t ht).1
  have eqt := same t tpos (by omega)
  have eqm := same (10^k-t) (by omega) (by omega)
  refine ⟨fun h => ?_,by omega⟩
  have eqp := same (10^k+t) (by omega) h
  omega
private lemma leadIndex (x Q : ℕ) (hx : x < Q) : 420*x/Q < 420 := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < Q)).2
  exact Nat.mul_lt_mul_of_pos_left hx (by decide)

private lemma qLead (x Q t : ℕ) (hx : x < Q) (ht : t∈ts) :
    qa (key (420*x/Q)) t = t*x/Q := by
  have e := (keyFacts ⟨420*x/Q,leadIndex x Q hx⟩).2.2.2 t ht
  exact e.trans (base_quotient x Q t (tFacts t ht).1 (tFacts t ht).2.2)

private lemma qLeadB (x Q t : ℕ) (hQ : 0 < Q) (ht : t∈ts) :
    qb (x/Q) (key (420*(x%Q)/Q)) t = t*x/Q := by
  have e := qLead (x%Q) Q t (Nat.mod_lt _ hQ) ht
  have h : t*x = t*(x%Q) + (x/Q*t)*Q := by
    calc
      t*x = t*(Q*(x/Q)+x%Q) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  unfold qb
  change qnum _ _ = _ at e
  rw [e,h,Nat.add_mul_div_right _ _ hQ,Nat.add_comm]

private lemma blockCompat (k a b t : ℕ) (hk : 3 ≤ k) (ha : a%10 ≠ 0) (hb : b%10 ≠ 0)
    (ht : t∈ts) (haQ : a < 10^k) (hQb : 10^k ≤ b) (hb5 : b < 5*10^k)
    (ds : sd a=sd b) (same : ∀ m, 0 < m → m < b → sd (m*a)=sd (m*b))
    (sa sb l u v : ℕ) (near : Bool)
    (eu : u%10=a%10) (et : trail t u=trail t (a%100)) (ev : v=b%100)
    (ea : qa sa t=t*a/10^k) (eb : qb l sb t=t*b/10^k)
    (huse : usable near v t = true → 10^k+t < b) :
    compat sa sb l u v near (up (a/10)/9) (up (b/100)/9)
      (down (a/10)/9) (down (b/100)/9) t := by
  obtain ⟨hp,hm⟩ := apply_tests k a b t hk ha hb ht hQb (by omega) ds same
  obtain ⟨_,_,_,hqa,_⟩ := product_test k a t hk ha ht
  obtain ⟨_,_,_,hqb,_⟩ := product_test k b t hk hb ht
  obtain ⟨ht1,ht7,-⟩ := tFacts t ht
  have qpos : 0 < 10^k := by positivity
  have qa10 : t*a/10^k < 10 := by
    apply (Nat.div_lt_iff_lt_mul qpos).2
    have h1 := Nat.mul_le_mul_right a ht7
    omega
  have qb100 : t*b/10^k < 100 := by
    apply (Nat.div_lt_iff_lt_mul qpos).2
    have h1 := Nat.mul_le_mul_right b ht7
    omega
  have pa := plus_one a (t*a/10^k) qa10
  have pb := plus_digits b (t*b/10^k) qb100
  have ma := minus_one a (t*a/10^k) ha qa10 hqa
  have mb := minus_digits b (t*b/10^k) hb qb100 hqb
  have atz := (trail_digits t a ht1 ht7 ha).1
  have btz := (trail_digits t b ht1 ht7 hb).1
  unfold compat
  dsimp only
  rw [ea,eb]
  subst v
  unfold pA pB mA mB bInt
  rw [eu,et]
  simp only [decide_eq_true_eq]
  constructor
  · intro hu
    specialize hp (huse hu)
    rw [pa,pb] at hp
    split_ifs at hp ⊢ <;> omega
  · rw [ma,mb,atz,btz] at hm
    split_ifs at hm ⊢ <;> omega

private lemma true_scan (k a b : ℕ) (hk : 3 ≤ k) (ha : a%10 ≠ 0) (hb : b%10 ≠ 0)
    (haQ : a < 10^k) (hQb : 10^k ≤ b) (hb5 : b < 5*10^k)
    (ds : sd a=sd b) (same : ∀ m, 0 < m → m < b → sd (m*a)=sd (m*b))
    (sa sb l u v : ℕ) (near : Bool)
    (eu : u%10=a%10) (et : ∀ t∈ts, trail t u=trail t (a%100)) (ev : v=b%100)
    (ea : ∀ t∈ts, qa sa t=t*a/10^k) (eb : ∀ t∈ts, qb l sb t=t*b/10^k)
    (huse : ∀ t∈ts, usable near v t = true → 10^k+t < b) :
    scan sa sb l u v near ts emptyC emptyC = true := by
  apply scan_spec sa sb l u v near (up (a/10)/9) (up (b/100)/9)
    (down (a/10)/9) (down (b/100)/9)
    (by have := up_nonneg (a/10); omega) (by have := up_nonneg (b/100); omega)
    (by have := down_all (a/10); omega) (by have := down_all (b/100); omega)
  · simp [consistent,emptyC]
  · simp [consistent,emptyC]
  · intro t ht
    exact blockCompat k a b t hk ha hb ht haQ hQb hb5 ds same sa sb l u v near
      eu (et t ht) ev (ea t ht) (eb t ht) (huse t ht)
private lemma upperHead (k a : ℕ) (hk : 3 ≤ k) (ha : a < 10^k) :
    let s := key (420*a/10^k)
    ∃ h < 100, 100*s/420 ≤ h ∧ h ≤ (100*nextKey s-1)/420 ∧
      (dsTwo h : ℤ)+(a%10 : ℕ) ≤ sd a := by
  let H := 10^(k-2)
  have pos : 0 < H := by dsimp [H]; positivity
  have form : 10^k=100*H := by
    calc
      10^k = 10^(k-2+2) := congrArg (10^·) (by omega)
      _ = 100*H := by rw [pow_add]; dsimp [H]; ring
  let h := a/H
  let s := key (420*a/10^k)
  have kf := keyFacts ⟨420*a/10^k,leadIndex a _ ha⟩
  have h1 : s ≤ 420*a/10^k := kf.2.1
  have h2 : 420*a/10^k < nextKey s := kf.2.2.1
  have qp : 0 < 10^k := by positivity
  have lower := (Nat.le_div_iff_mul_le qp).1 h1
  have upper := (Nat.div_lt_iff_lt_mul qp).1 h2
  have al : h*H ≤ a := Nat.div_mul_le_self ..
  have au : a < (h+1)*H := by simpa only [h,Nat.mul_comm H] using Nat.lt_mul_div_succ a pos
  have hl : 100*s < (h+1)*420 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    calc
      100*s*H = s*10^k := by rw [form]; ring
      _ ≤ 420*a := lower
      _ < 420*((h+1)*H) := Nat.mul_lt_mul_of_pos_left au (by decide)
      _ = _ := by ring
  have hu : 420*h < 100*nextKey s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    calc
      420*h*H = 420*(h*H) := by ring
      _ ≤ 420*a := Nat.mul_le_mul_left _ al
      _ < nextKey s*10^k := upper
      _ = _ := by rw [form]; ring
  have h100 : h < 100 := (Nat.div_lt_iff_lt_mul pos).2 (by simpa only [← form] using ha)
  have bound1 : 100*s/420 ≤ h := by omega
  have bound2 : h ≤ (100*nextKey s-1)/420 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<420)).2
    omega
  refine ⟨h,h100,bound1,bound2,?_⟩
  have eq := split_block (k-2) h (a%H) (Nat.mod_lt a pos)
  change sd (H*(a/H)+a%H)=_ at eq
  rw [Nat.div_add_mod] at eq
  have low := sd_split (a%H)
  have dvdH : 10∣H := dvd_pow_self _ (by omega : k-2 ≠ 0)
  rw [Nat.mod_mod_of_dvd _ dvdH] at low
  have small := sd_pair h
  rw [show h/100=0 by omega,sd_zero] at small
  have hh : h/10%10=h/10 := by omega
  rw [hh] at small
  unfold dsTwo
  push_cast
  have nonneg : 0 ≤ sd (a%H/10) := by exact_mod_cast Nat.zero_le _
  omega

private def smallOK (Q : ℕ) : Bool :=
  (List.range Q).all fun a => (List.range (5*Q)).all fun b =>
    !(decide (Q ≤ b ∧ a%10 ≠ 0 ∧ b%10 ≠ 0 ∧ digitSum a=digitSum b ∧ b/Q < b%10 ∧ b%10+b/Q < 10)) ||
    ts.any fun t => ([t,Q+t,Q-t].any fun n => decide (0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)))

private lemma smallSolution (Q a b : ℕ) (hc : smallOK Q=true) (ha : a < Q) (hb : b < 5*Q)
    (he : Q ≤ b ∧ a%10 ≠ 0 ∧ b%10 ≠ 0 ∧ digitSum a=digitSum b ∧ b/Q < b%10 ∧ b%10+b/Q < 10) :
    ∃ n, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 hc a (List.mem_range.mpr ha)) b
    (List.mem_range.mpr hb)
  have hy := decide_eq_true he
  simp only [hy,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨t,_,n,_,good⟩ := h
  exact ⟨n,good⟩

set_option maxRecDepth 50000 in
private lemma small10 : smallOK 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
private lemma small100 : smallOK 100 = true := by decide +kernel
set_option maxRecDepth 50000 in
private lemma nearCert : certNear = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farOne : certFar 1 = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farTwo : certFar 2 = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farThree : certFar 3 = false := by decide +kernel
set_option maxRecDepth 50000 in
private lemma farFour : certFar 4 = false := by decide +kernel

private theorem solve (k a b : ℕ) (ha : a < 10^k) (hb : 10^k ≤ b)
    (ha0 : a%10 ≠ 0) (hb0 : b%10 ≠ 0) (ds : digitSum a=digitSum b)
    (lt : b/10^k < b%10) (lt' : b%10+b/10^k < 10) :
    ∃ n, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b) := by
  have qpos : 0 < 10^k := by positivity
  have lpos : 0 < b/10^k := Nat.div_pos hb qpos
  have lmax : b/10^k < 5 := by omega
  have hb5 := (Nat.div_lt_iff_lt_mul qpos).1 lmax
  by_cases hk : 3 ≤ k
  swap
  · interval_cases k
    · simp at ha
      omega
    · exact smallSolution 10 a b small10 ha hb5 ⟨hb,ha0,hb0,ds,lt,lt'⟩
    · exact smallSolution 100 a b small100 ha hb5 ⟨hb,ha0,hb0,ds,lt,lt'⟩
  have Q1000 : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 1 ≤ 10) hk
  have dvdQ : 100∣10^k := pow_dvd_pow 10 (by omega : 2 ≤ k)
  let sa := key (420*a/10^k)
  let v := b%100
  let u := tailKey (a%100)
  have saM : sa∈starts := (keyFacts ⟨_,leadIndex _ _ ha⟩).1
  obtain ⟨uM,eu,et⟩ := tailFacts a ha0
  have ve : v%10=b%10 := Nat.mod_mod_of_dvd _ (by decide)
  by_contra fail
  have same (n : ℕ) (hn : 0 < n) (hnb : n < b) : sd (n*a)=sd (n*b) :=
    congrArg (Nat.cast (R:=ℤ)) (by by_contra h; exact fail ⟨n,hn,hnb,h⟩ : digitSum (n*a)=digitSum (n*b))
  have ds' : sd a=sd b := congrArg (Nat.cast (R:=ℤ)) ds
  by_cases far : 10^k+7 < b
  · let l := b/10^k
    let sb := key (420*(b%10^k)/10^k)
    have sbM : sb∈starts := (keyFacts ⟨_,leadIndex _ _ (Nat.mod_lt _ qpos)⟩).1
    have yes := true_scan k a b hk ha0 hb0 ha hb hb5 ds' same sa sb l u v false
      eu et rfl (qLead _ _ · ha ·) (qLeadB _ _ · qpos ·) (by
        intro t ht _; have hh := (tFacts t ht).2.1; omega)
    obtain ⟨r,hr,he⟩ := representative_exists sa u saM uM
    have yes' := (scan_equivalent sa u r.1 r.2 sb l v false ts emptyC emptyC he).symm.trans yes
    have claim : certFar l = true := by
      unfold certFar
      apply List.any_eq_true.mpr
      refine ⟨sb,sbM,List.any_eq_true.mpr ⟨v,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩⟩
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.any_eq_true.mpr ⟨r,hr,yes'⟩⟩
      simpa only [ve,l] using And.intro lt lt'
    change l < 5 at lmax
    change 0 < l at lpos
    have casesL : l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
    rcases casesL with h|h|h|h
    · exact Bool.noConfusion (farOne.symm.trans (h ▸ claim))
    · exact Bool.noConfusion (farTwo.symm.trans (h ▸ claim))
    · exact Bool.noConfusion (farThree.symm.trans (h ▸ claim))
    · exact Bool.noConfusion (farFour.symm.trans (h ▸ claim))
  · have ev : b=10^k+v := by
      obtain ⟨j,hj⟩ := dvdQ
      dsimp [v]
      omega
    have vr : 2 ≤ v ∧ v ≤ 7 := by omega
    have dsv : sd b=1+(v:ℕ) := by
      have p1 : sd 1=1 := by exact_mod_cast ds_small 1 (by decide)
      have pv : sd v=v := by exact_mod_cast ds_small v (by omega)
      have be := split_block k 1 v (by omega)
      rw [ev]
      simpa only [Nat.mul_one,p1,pv] using be
    have yes := true_scan k a b hk ha0 hb0 ha hb hb5 ds' same sa 0 1 u v true
      eu et rfl (qLead _ _ · ha ·) (by
        intro t ht
        have h7 := (tFacts t ht).2.1
        have tv : t*v < 10^k := lt_of_le_of_lt (Nat.mul_le_mul h7 vr.2)
          (by omega : 7*7 < 10^k)
        rw [ev,Nat.mul_add,Nat.mul_comm t (10^k),Nat.mul_add_div qpos,Nat.div_eq_of_lt tv]
        simp [qb,qnum]) (by
          intro t ht hu
          simp [usable] at hu
          omega)
    obtain ⟨h,h100,hl,hu,hs⟩ := upperHead k a hk ha
    have low : lowerHead sa (1+v-u%10)=true := by
      apply List.any_eq_true.mpr
      refine ⟨h,List.mem_range.mpr h100,decide_eq_true ?_⟩
      refine ⟨hl,hu,?_⟩
      omega
    have bad : badNear sa u v = true := by
      have e : u%10 ≤ 1+v := by omega
      simp [badNear,low,yes,e]
    have claim : certNear=true := by
      unfold certNear
      apply List.any_eq_true.mpr
      refine ⟨sa,saM,List.any_eq_true.mpr ⟨u,uM,List.any_eq_true.mpr ?_⟩⟩
      refine ⟨v-2,List.mem_range.mpr (by omega),?_⟩
      simpa [Nat.sub_add_cancel vr.1] using bad
    exact Bool.noConfusion (nearCert.symm.trans claim)
end DigitSeparation

private theorem m94_h2 : OMA.R_mo_94765_R1.H2 := by
  intro k a b ha hb _ _ ha0 hb0 ds l l'
  exact DigitSeparation.solve k a b ha hb ha0 hb0 ds l l'

end M94_H2

private theorem m94_root : type_of% @OMA.S_mo_94765.main :=
  OMA.R_mo_94765_R1.main (OMA.R_mo_94765_R1_H1_R1.main m94_h11 m94_h12) m94_h2

theorem oma_step_mo_94765_R2_H2 : OMA.R_mo_94765_R2.H2 :=
  fun a b hab _ ha hb => m94_root a b hab ha hb

theorem OMA.solution : OMA.R_mo_94765_R2_H2_R1.H2 := by
  have hp : ∀ a b : ℕ, a < b → 60 < b → a % 10 ≠ 0 → b % 10 ≠ 0 →
      ∃ n : ℕ, 0 < n ∧ n < b ∧
        OMA.S_mo_94765.digitSum (n * a) ≠ OMA.S_mo_94765.digitSum (n * b) :=
    oma_step_mo_94765_R2_H2
  first
  | (intro a b hab hb ha hb' _heq _hsa _hsb; exact hp a b hab hb ha hb')
  | (intro sparse a b hab hb ha hb' _heq _hsa _hsb; exact hp a b hab hb ha hb')
  | (unfold OMA.R_mo_94765_R2_H2_R1.H2; intro sparse a b hab hb ha hb' _heq _hsa _hsb; exact hp a b hab hb ha hb')
  | (simp only [OMA.R_mo_94765_R2_H2_R1.H2]; intro a b hab hb ha hb' _heq _hsa _hsb; exact hp a b hab hb ha hb')
