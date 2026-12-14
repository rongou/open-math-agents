import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1

/-! Classify the first three ordinary primes under the two permitted charge profiles. -/

/-
# Two certified partitions in the exponent-eleven branch of Erdős problem 1052

This file is self-contained over the accepted parent reduction. It covers the
normalized balance with five factors of three remaining, at exponent a ≥ 262.
If 37 is present, its removal leaves at least two primes with successors divisible
by three. If 37 is absent, removing the forced 23 and 31 still leaves at least
two such primes. The exact partitions [5] and [4], respectively, are excluded.

The proof classifies the remaining three-adic valuations, enumerates all possible
least primes in a finite interval, and bounds the weight of every possible
completion. The recursive Boolean checker has a proved soundness theorem.
Two closed kernel computations finish the single-part jobs. The theorem
`OMA.ElevenVerifiedCensus.normalized_from_remaining` identifies the six present
jobs and four absent jobs still required for this route to the full bound.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

Verified with Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1

end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^131 * 2^131

theorem threshold_le {a : ℕ} (ha : 262≤a) : threshold≤2^a := by
  have floor : 131≤a-131 := by omega
  have powers : (2:ℕ)^131≤2^(a-131) := Nat.pow_le_pow_right (by decide) floor
  calc
    threshold = (2:ℕ)^131*2^131 := rfl
    _ ≤ 2^(a-131)*2^131 := Nat.mul_le_mul_right _ powers
    _ = 2^a := by rw [←pow_add]; congr 1; omega

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := threshold_le ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := threshold_le ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact threshold_le ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head

theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

end OMA.ElevenReplaySound

/- The q = 47 starting profiles and their least residual primes. The census and forest lemmas are by @kaleidoKurt. -/

/- Restore the H4 balance after the first two residual primes 31 and 47.
The forest and the census of @kaleidoKurt supply the verified transition. -/

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
theorem raise_floor {side a s S} (r : Realizes side a s S) {k : ℕ}
    (hs : ∀ p∈S,k≤p) : Realizes side a {s with first:=max s.first k} S :=
  {r with lower := fun p hp => max_le (r.lower p hp) (hs p hp),
          first_two := r.first_two.trans (le_max_left _ _)}

def raised (s : Node) (W : ℕ) : Node := {s with first:=max s.first (W+1)}

def may_take (s : Node) (p : ℕ) : Bool :=
  s.denominator % ((p+1)/2^(valuation 2 128 (p+1))) == 0

theorem may_take_true {side a s S p} (r : Realizes side a s S) (hp : p∈S)
    (least : ∀ q∈S,p≤q) (limit : p+1<2^128) : may_take s p=true := by
  obtain ⟨_,_,shape,dvd,_,_⟩ := advance r.state hp least
  have v := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have eq : (p+1)/2^((p+1).factorization 2)=oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  simpa only [may_take,v,eq,r.den,beq_iff_eq] using Nat.mod_eq_zero_of_dvd dvd

def hasWindow (s : Node) : Bool :=
  decide (2^s.twos<2*s.denominator ∧ 2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128)

theorem window_data {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (safe : hasWindow s=true) :
    (∀ p∈S,floor s≤p) ∧ ∃ p∈S,p≤ceiling s := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,_⟩ := next_live r ha up gap limit
  obtain ⟨lo,hi⟩ := choice_bounds hp
  exact ⟨fun q hq => lo.trans (least q hq),p,hs,hi⟩

def binaryRoot (p : ℕ) : Bool := p+1 == 2^(p+1).log2
end OMA.SixtyOneWindow

namespace Core243Event

def windowDoubles (H L fuel z : ℕ) : List ℕ :=
  if z=0 then [] else
    let k := if z≤L then (L/z).log2+1 else 0
    if fuel≤k then [] else doubles H (fuel-k) (z <<< k)

def fastCandidates (K b lo hi : ℕ) (slots : List ℕ) : List ℕ :=
  let js := List.range (b+1)
  (products (hi+1) slots).flatMap fun d =>
    js.flatMap fun j =>
      (windowDoubles (hi+1) (lo+1) K (2*(3^j*d))).map (fun z => z-1)

private theorem doubles_empty {H z : ℕ} (fuel : ℕ) (above : H<z) :
    doubles H fuel z=[] := by cases fuel <;> simp [doubles,Nat.not_le.mpr above]

private theorem doubles_bounds {H fuel z x : ℕ} (mem : x∈doubles H fuel z) :
    z≤x ∧ x≤H := by
  induction fuel generalizing z with
  | zero => simp [doubles] at mem
  | succ f ih =>
    rw [doubles] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · omega
      · have := ih rest
        omega
    · contradiction

private theorem filter_skip {H L : ℕ} (fuel z k : ℕ)
    (skip : ∀ t<k, z*2^t≤L) :
    (doubles H fuel z).filter (fun x => decide (L<x)) =
      (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) := by
  induction k generalizing fuel z with
  | zero => simp
  | succ k ih =>
    have drop : z≤L := by simpa using skip 0 (Nat.succ_pos _)
    have tail : ∀ t<k, (2*z)*2^t≤L := by
      intro t ht
      have h := skip (t+1) (by omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
    cases fuel with
    | zero => simp [doubles]
    | succ f =>
      have head : (doubles H (f+1) z).filter (fun x => decide (L<x)) =
          (doubles H f (2*z)).filter (fun x => decide (L<x)) := by
        by_cases hz : z≤H
        · simp [doubles,hz,show ¬L<z by omega]
        · rw [doubles_empty _ (by omega),doubles_empty _ (by omega)]
      rw [head,ih f (2*z) tail]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,mul_comm]

theorem windowDoubles_eq (H L fuel z : ℕ) :
    windowDoubles H L fuel z = (doubles H fuel z).filter (fun x => decide (L<x)) := by
  by_cases zero : z=0
  · subst z
    simp only [windowDoubles]
    induction fuel with
    | zero => rfl
    | succ n ih => simpa [doubles] using ih
  let k := if z≤L then (L/z).log2+1 else 0
  have pos : 0<z := Nat.pos_of_ne_zero zero
  have dropped : ∀ t<k, z*2^t ≤ L := by
    intro t ht
    by_cases low : z≤L
    · simp only [k,low,if_true] at ht
      have dp : L/z ≠ 0 := (Nat.div_pos low pos).ne'
      have le : 2^t ≤ L/z := (Nat.le_log2 dp).mp (by omega)
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le pos).mp le
    · simp [k,low] at ht
  have first : L<z*2^k := by
    by_cases low : z≤L
    · simp only [k,low,if_true]
      have lt : L/z < 2^((L/z).log2+1) := Nat.lt_log2_self
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp lt
    · simpa [k,low] using (Nat.lt_of_not_ge low)
  rw [filter_skip fuel z k dropped]
  have all : (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) =
      doubles H (fuel-k) (z*2^k) :=
    List.filter_eq_self.mpr fun x hx => by simpa using first.trans_le (doubles_bounds hx).1
  rw [all]
  unfold windowDoubles
  rw [if_neg zero]
  change (if fuel≤k then [] else doubles H (fuel-k) (z <<< k)) = _
  rw [Nat.shiftLeft_eq]
  split
  · rename_i short
    rw [Nat.sub_eq_zero_of_le short]
    rfl
  · rfl

private theorem window_pred (lo hi : ℕ) (xs : List ℕ) (upper : ∀ x∈xs, x≤hi+1) :
    (xs.filter (fun z => decide (lo+1<z))).map (fun z => z-1) =
      (xs.map (fun z => z-1)).filter (fun p => decide (lo<p ∧ p≤hi)) := by
  rw [List.filter_map]
  apply congrArg (List.map (fun z : ℕ => z-1))
  apply List.filter_congr
  intro x hx
  have ub := upper x hx
  have same : (lo+1<x) ↔ (lo<x-1 ∧ x-1≤hi) := by omega
  simp only [Function.comp_apply,same]

theorem fastCandidates_eq (K b lo hi : ℕ) (slots : List ℕ) :
    fastCandidates K b lo hi slots = candidates K b lo hi slots := by
  unfold fastCandidates candidates shifts
  simp only [List.map_flatMap,List.filter_flatMap]
  congr 1
  funext d
  congr 1
  funext j
  rw [windowDoubles_eq]
  exact window_pred lo hi _ (fun _ hx => (doubles_bounds hx).2)
end Core243Event

namespace OMA.FortySevenCatalog
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap
open SixtyOneWindow (hasWindow window_data)

private def row (s : Node) (ps : List ℕ) (p w : ℕ) :=
  ps.contains p || !validShape s.parts p || (excluded true).contains p ||
    decide (1<w ∧ w<p ∧ w∣p) || excludesComposite p

def rows (s : Node) (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::xs,w::ws => row s ps p w && rows s ps xs ws

private theorem rows_sound {a s S p ps xs ws} (r : Realizes true a s S) (hp : p∈S)
    (shape : validShape s.parts p=true) (mem : p∈xs) (ok : rows s ps xs ws=true) : p∈ps := by
  have pp := (r.state.future p hp).1
  induction xs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at ok
    | cons w ws =>
      simp only [rows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|next
      · have exc : p∉excluded true := fun h => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr h) hp
        have pr : excludesComposite p=false := Bool.eq_false_iff.mpr fun h => excludesComposite_sound h pp
        have nodiv : ¬(1<w ∧ w<p ∧ w∣p) := by
          rintro ⟨one,lt,dv⟩
          rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
        simpa [row,shape,exc,nodiv,pr] using ok.1
      · exact ih next ok.2

def raw (s : Node) (h : ℕ) := Core243Event.fastCandidates 128 s.parts.sum (floor s-1) h s.openPrimes

private theorem named {a s S p h ps ws} (r : Realizes true a s S) (hp : p∈S) (_lim : p+1<2^128)
    (mem : p∈choices true s (floor s) h) (ok : rows s ps (raw s h) ws=true) : p∈ps := by
  simp only [choices,List.mem_insertionSort,List.mem_filter] at mem
  have shape := mem.2
  simp only [Bool.and_eq_true] at shape
  apply rows_sound r hp shape.1.2 _ ok
  simpa only [raw,Core243Event.fastCandidates_eq] using mem.1

private theorem custom_cap {a s S h q qs ws} (r : Realizes true a s S)
    (lo : ∀p∈S,floor s≤p) (bound : h+1<2^128)
    (order : (q::qs).Pairwise (·≤·)) (range : ∀p∈q::qs,2≤p ∧ p≤h)
    (ok : rows s (q::qs) (raw s h) ws=true) (within : ∃p∈S,p≤h) :
    (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h) := by
  have original := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
    lo bound (fun p hp next lim => choice_mem r hp next lim)
  apply cap_sound r.state _ r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  constructor
  · exact List.pairwise_map.mpr order
  · rintro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact range p hp
  · intro p hp ph old
    obtain ⟨v,hv,tagEq⟩ := List.mem_map.mp (original.cover p hp ph old)
    have key : v=p := congrArg ElevenRemainingWeight.Entry.p tagEq
    subst v
    exact List.mem_map.mpr ⟨p,named r hp (by omega) hv ok,tagEq⟩

def capCut (s : Node) (h q : ℕ) (qs : List ℕ) :=
  let v := cap (q::qs) s q h
  decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

private theorem cut_sound {a s S h q qs} (r : Realizes true a s S) (ha : 262≤a)
    (wt : (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h))
    (ok : capCut s h q qs=true) : False := by
  let v := cap (q::qs) s q h
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have bound : (v.denominator:ℚ)*W ≤ v.numerator := by
    change W ≤ (v.numerator:ℚ)/v.denominator at wt
    by_cases zero : v.denominator=0
    · simp [zero]
    · simpa only [mul_comm] using (le_div_iff₀ (show (0:ℚ)<v.denominator by exact_mod_cast Nat.pos_of_ne_zero zero)).mp wt
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have relate : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*W*((threshold:ℚ)+1)) := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring
  have no : s.denominator*v.denominator*(2*threshold)≤2^s.twos*v.numerator*(threshold+1) := by exact_mod_cast relate
  exact (not_lt_of_ge no) (of_decide_eq_true ok)

inductive ProofTree where
  | above
  | split (ws : List ℕ) (next : List (ℕ×ProofTree))
  | bound (H : ℕ) (ps ws : List ℕ)
  | exit

def sameNode (s t : Node) :=
  s.first==t.first && s.twos==t.twos && s.denominator==t.denominator && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem sameNode_sound {s t} (h : sameNode s t=true) : s=t := by
  cases s;cases t
  simp only [sameNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def validate (exits : List Node) : ℕ → Node → ProofTree → Bool
  | 0,_,_ => false
  | _fuel+1,s,.above => decide (2*s.denominator≤2^s.twos)
  | _fuel+1,s,.exit => exits.any (sameNode s)
  | fuel+1,s,.split ws next =>
    hasWindow s && rows s (next.map Prod.fst) (raw s (ceiling s)) ws &&
      next.all (fun z => validate exits fuel (after s z.1) z.2)
  | _fuel+1,s,.bound H ps ws => hasWindow s && decide (ceiling s≤H ∧ H+1<2^128) &&
    rows s ps (raw s H) ws && match ps with
      | [] => decide (H=ceiling s)
      | q::qs => decide ((q::qs).Pairwise (·≤·) ∧ ∀p∈q::qs,2≤p ∧ p≤H) && capCut s H q qs

theorem validate_sound {a : ℕ} (ha : 262≤a) (ends : List Node)
    (closed : ∀s∈ends,∀S,¬Realizes true a s S) (fuel : ℕ) {s t S}
    (ok : validate ends fuel s t=true) (r : Realizes true a s S) : False := by
  induction fuel generalizing s t S with
  | zero => simp [validate] at ok
  | succ f ih =>
    cases t with
    | above => exact (not_le_of_gt (below_two r ha)) (of_decide_eq_true ok)
    | exit =>
      obtain ⟨u,hu,ss⟩ := List.any_eq_true.mp ok
      exact closed u hu _ ((sameNode_sound ss) ▸ r)
    | split ws next =>
      simp only [validate,Bool.and_eq_true] at ok
      obtain ⟨⟨win,tab⟩,children⟩ := ok
      simp only [hasWindow,decide_eq_true_eq] at win
      obtain ⟨p,choice,mem,least,short⟩ := next_live r ha win.1 win.2.1 win.2.2
      obtain ⟨⟨q,k⟩,hq,eq⟩ := List.mem_map.mp (named r mem short choice tab)
      dsimp only at eq
      subst q
      exact ih (List.all_eq_true.mp children (p,k) hq) (after_realizes r mem least short)
    | bound H ps ws =>
      simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨win,bounds⟩,tab⟩,numeric⟩ := ok
      have info := window_data r ha win
      obtain ⟨p,hp,ph⟩ := info.2
      have inside : p≤H := ph.trans bounds.1
      cases ps with
      | nil =>
        have eq : H=ceiling s := of_decide_eq_true numeric
        subst H
        have code := win
        simp only [hasWindow,decide_eq_true_eq] at code
        obtain ⟨t,choice,member,_,short⟩ := next_live r ha code.1 code.2.1 code.2.2
        exact List.not_mem_nil (named r member short choice tab)
      | cons q qs =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at numeric
        exact cut_sound r ha (custom_cap r info.1 bounds.2 numeric.1.1 numeric.1.2 tab ⟨p,hp,inside⟩) numeric.2
end OMA.FortySevenCatalog

namespace OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

theorem window_budget {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈S.filter (fun p => p≤W),AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.length) *
        (((W:ℚ)+1)/(W-3))) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := geometric_far_weight O far W (far.filter (fun p => 3∣p+1)).card hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) le_rfl tail
  let roots := small.filter (fun p => binaryRoot p=true ∨ 3∣p+1)
  have rootsK : roots ⊆ (K.filter (fun p => binaryRoot p=true))∪small.filter (fun p => 3∣p+1) := by
    intro p hp
    obtain ⟨hs,h|h⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨sk hs,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have no3 : ¬3∣p+1 := fun hd => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs,Or.inr hd⟩)
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd no3
    have shape := candidate_shape (square p (ss hs))
    rw [em,prod_empty,mul_one,zero,pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,Or.inl ?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card+(far.filter (fun p => 3∣p+1)).card ≤
      s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.length := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    have c4 := (card_le_card rootsK).trans (card_union_le _ _)
    have small3 : small.filter (fun p => 3∣p+1) ⊆ S.filter (fun p => 3∣p+1) := by
      intro p hp
      exact mem_filter.mpr ⟨ss (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    have split3 : far.filter (fun p => 3∣p+1) =
        S.filter (fun p => 3∣p+1) \ small.filter (fun p => 3∣p+1) := by
      ext p
      simp only [far,mem_filter,mem_sdiff]
      tauto
    have counted := (length_eq r).trans (recipient_count S (bounded_cost (r.state.total.le.trans r.small)))
    have c5 := card_sdiff_add_card_eq_card small3
    rw [←split3,←counted] at c5
    change (pool\spent).card+_ ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    (by simpa only [Nat.add_zero] using cardO)) tailpos)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul_of_nonneg_left farCap (Finset.prod_nonneg (fun p _ => by unfold AW;positivity))
end OMA.FortySevenWindow

namespace OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow
def chosen (S : Finset ℕ) : List ℕ → ℚ
  | [] => 1
  | p::xs => if p∈S then AW p*chosen S xs else chosen S xs

private theorem chosen_ge (S : Finset ℕ) (xs : List ℕ) : 1≤chosen S xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [chosen]
    split
    · have h : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le h ih
    · exact ih

private theorem aw_times {p : ℕ} (pos : 0<p) : AW p*(p:ℚ)=(p:ℚ)+1 := by
  have nz : (p:ℚ)≠0 := by exact_mod_cast pos.ne'
  unfold AW
  field_simp

def numerator (xs : List ℕ) := (xs.map (·+1)).prod

private theorem chosen_bound (S : Finset ℕ) (xs : List ℕ) (pos : ∀p∈xs,0<p) :
    chosen S xs*(xs.prod:ℚ) ≤ (numerator xs:ℚ) := by
  induction xs with
  | nil => simp [chosen,numerator]
  | cons p ps ih =>
    have pp := pos p List.mem_cons_self
    have bound := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
    change _≤(((p+1)*numerator ps:ℕ):ℚ)
    rw [List.prod_cons]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    simp only [chosen]
    split
    · calc
        _ = (AW p*(p:ℚ))*(chosen S ps*(ps.prod:ℚ)) := by ring
        _ ≤ _ := by rw [aw_times pp];exact mul_le_mul_of_nonneg_left bound (by positivity)
    · calc
        _ = (p:ℚ)*(chosen S ps*(ps.prod:ℚ)) := by ring
        _ ≤ (p:ℚ)*(numerator ps:ℚ) := mul_le_mul_of_nonneg_left bound (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem chosen_erase (S : Finset ℕ) (p : ℕ) (xs : List ℕ) (absent : p∉xs) :
    chosen (S.erase p) xs=chosen S xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have ne : q≠p := fun eq => absent (eq ▸ List.mem_cons_self)
    have rest := ih (fun h => absent (List.mem_cons_of_mem _ h))
    simp [chosen,ne,rest]

theorem chosen_eq (S : Finset ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    chosen S xs = ∏p∈xs.toFinset.filter (·∈S),AW p := by
  induction xs with
  | nil => simp [chosen]
  | cons p ps ih =>
    obtain ⟨off,nd⟩:=List.nodup_cons.mp nd
    by_cases hp : p∈S <;> simp [chosen,hp,Finset.filter_insert,ih nd,off]

def enough (n d P Q u v : ℕ) := decide (d≤n ∨ n*P*u<d*Q*v)

private theorem enough_sound {n d u v : ℕ} {S : Finset ℕ} {xs : List ℕ}
    (pos : ∀p∈xs,0<p) (upper : (n:ℚ)*chosen S xs<d)
    (lower : (d:ℚ)*v≤(n:ℚ)*chosen S xs*u) (test : enough n d (numerator xs) xs.prod u v=true) : False := by
  obtain h|h := of_decide_eq_true test
  · have first : (n:ℚ) ≤ (n:ℚ)*chosen S xs := le_mul_of_one_le_right (by positivity) (chosen_ge ..)
    exact (not_le_of_gt (first.trans_lt upper)) (by exact_mod_cast h)
  · have num := chosen_bound S xs pos
    have qpos : 0≤(xs.prod:ℚ) := by positivity
    have cross : (d:ℚ)*xs.prod*v ≤ (n:ℚ)*numerator xs*u := calc
      _ = (d:ℚ)*v*xs.prod := by ring
      _ ≤ (n:ℚ)*chosen S xs*u*xs.prod := mul_le_mul_of_nonneg_right lower qpos
      _ = ((n:ℚ)*u)*(chosen S xs*xs.prod) := by ring
      _ ≤ ((n:ℚ)*u)*(numerator xs:ℚ) := mul_le_mul_of_nonneg_left num (by positivity)
      _ = _ := by ring
    have nat : d*xs.prod*v≤n*numerator xs*u := by exact_mod_cast cross
    exact (not_lt_of_ge nat) h

theorem actual_shape {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

def runWindow (W u v : ℕ) (finish : Node→Bool) : List ℕ→Node→ℕ→ℕ→ℕ→ℕ→Bool
  | [],s,n,d,P,Q => enough n d P Q u v || finish (raised s W)
  | p::ps,s,n,d,P,Q => enough n d P Q u v ||
    (let f := P/(p+1); let g := Q/p
     runWindow W u v finish ps s n d f g &&
       (!(may_take s p && validShape s.parts p) || runWindow W u v finish ps (after s p) (n*(p+1)) (d*p) f g))

theorem window_run_sound {a W u v : ℕ} {finish : Node→Bool}
    (limit : W+1<2^128) (hend : ∀ s S,Realizes true a s S → finish s=true → False)
    (ps : List ℕ) (s : Node) (S : Finset ℕ) (r : Realizes true a s S)
    (sorted : ps.Pairwise (·<·)) (below : ∀p∈ps,p≤W) (positive : ∀p∈ps,0<p)
    (covered : ∀p∈S,p≤W → p∈ps) (n d : ℕ) (upper : (n:ℚ)*chosen S ps<d)
    (lower : (d:ℚ)*v≤(n:ℚ)*chosen S ps*u)
    (ok : runWindow W u v finish ps s n d (numerator ps) ps.prod=true) : False := by
  induction ps generalizing s S n d with
  | nil =>
    simp only [runWindow,Bool.or_eq_true] at ok
    rcases ok with cut|done
    · exact enough_sound positive upper lower cut
    · have far (p : ℕ) (hp : p∈S) : W+1≤p := by
        by_contra! h
        exact List.not_mem_nil (covered p hp (by omega))
      exact hend _ _ (raise_floor r far) done
  | cons p qs ih =>
    have pp := positive p List.mem_cons_self
    have chN : numerator (p::qs)/(p+1)=numerator qs := by
      change ((p+1)*numerator qs)/(p+1)=_
      exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)
    have chD : (p::qs).prod/p=qs.prod := by
      rw [List.prod_cons,Nat.mul_div_cancel_left _ pp]
    simp only [runWindow,Bool.or_eq_true,Bool.and_eq_true,chN,chD] at ok
    rcases ok with cut|⟨no,more⟩
    · exact enough_sound positive upper lower cut
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp sorted
    have bd := fun q (hq : q∈qs) => below q (List.mem_cons_of_mem _ hq)
    have po := fun q (hq : q∈qs) => positive q (List.mem_cons_of_mem _ hq)
    by_cases mem : p∈S
    · have least (q : ℕ) (hq : q∈S) : p≤q := by
        by_cases short : q≤W
        · rcases List.mem_cons.mp (covered q hq short) with rfl|rest
          · rfl
          · exact (head q rest).le
        · have := below p List.mem_cons_self;omega
      have short : p+1<2^128 := (Nat.succ_le_succ (below p List.mem_cons_self)).trans_lt limit
      have allow := may_take_true r mem least short
      have fits := actual_shape r mem short
      rcases more with missing|yes
      · simp [allow,fits] at missing
      have covered' (q : ℕ) (hq : q∈S.erase p) (le : q≤W) : q∈qs :=
        (List.mem_cons.mp (covered q (mem_of_mem_erase hq) le)).resolve_left (mem_erase.mp hq).1
      have different : p∉qs := fun h => (lt_irrefl _) (head p h)
      have target := chosen_erase S p qs different
      have weight := aw_times pp
      simp only [chosen,if_pos mem] at upper lower
      have A : ((n*(p+1):ℕ):ℚ)*chosen (S.erase p) qs = (p:ℚ)*((n:ℚ)*(AW p*chosen S qs)) := by
        push_cast
        rw [target,←weight];ring
      have primePositive : 0<(p:ℚ) := by exact_mod_cast pp
      apply ih (after s p) (S.erase p) (after_realizes r mem least short) tail bd po covered' _ _ _ _ yes
      · rw [A];push_cast;simpa only [mul_comm] using mul_lt_mul_of_pos_left upper primePositive
      · rw [A];push_cast;nlinarith only [mul_le_mul_of_nonneg_left lower primePositive.le]
    · simp only [chosen,if_neg mem] at upper lower
      exact ih s S r tail bd po (fun q hq le => (List.mem_cons.mp (covered q hq le)).resolve_left
        (fun eq => mem (eq ▸ hq))) n d upper lower no

def windowExponent (s : Node) (K : List ℕ) :=
  s.openPrimes.toFinset.card+(K.toFinset.filter (fun p => binaryRoot p=true)).card+s.parts.length

def tailNum (W k : ℕ) := (W+2)^k*(W+1)
def tailDen (W k : ℕ) := W^k*(W-3)
end OMA.FortySevenWindow

namespace OMA.FortySevenLeaf
structure Leaf where
  denominator : ℕ
  ceiling : ℕ
  primes : List ℕ
  divisors : List ℕ

abbrev Table := Array (List Leaf)
end OMA.FortySevenLeaf

namespace OMA.FortySevenHint
open OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

private theorem from_slots {side a s S} (r : Realizes side a s S)
    {slots : List ℕ} {p L H : ℕ} (hp : p∈S)
    (incl : used p ⊆ slots.toFinset) (nd : slots.Nodup) (pos : ∀ x∈slots, 0<x)
    (low : L≤p) (high : p≤H) (limit : H+1<2^128) :
    p∈Core243Event.candidates 128 s.parts.sum (L-1) H slots := by
  let choose := fun c => decide (c∈used p)
  have selected : (slots.filter choose).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (incl hc),hc⟩⟩
  have prodEq : (slots.filter choose).prod = ∏ c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := r.state.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans r.state.total.le
  apply Core243Event.candidate_of_form choose pos twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph r.state).2.2 p hp)

/-- Every actual prime up to H belongs to K provided the eligible generated
successors of the old primes together with K up to H already belong to K.
The certificate may use any independently proved primality rejection. -/
private theorem flexible_complete {side a s S} (r : Realizes side a s S)
    (K : List ℕ) {L H : ℕ} (lower : ∀ p∈S,L≤p) (limit : H+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (positive : ∀ p∈K,0<p)
    (closure : ∀ p∈Core243Event.candidates 128 s.parts.sum (L-1) H (s.openPrimes++K),
      p≤H → p∈S → p.Prime → p∉excluded side → p∈K) :
    ∀ p∈S,p≤H → p∈K := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    have inc : used p ⊆ (s.openPrimes++K).toFinset := by
      intro c hc
      obtain ⟨pc,c2,c3,dvd⟩ := used_iff.mp hc
      rcases mem_union.mp ((graph r.state).1 p hp c pc c2 c3 dvd) with old | future
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp old))
      · have pp := (r.state.future p hp).1
        have five := (r.state.future p hp).2
        have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have coprime : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr c2.symm
        have grow := Nat.le_of_dvd (Nat.succ_pos p) (coprime.mul_dvd_of_dvd_of_dvd even dvd)
        have less : c<p := by omega
        exact List.mem_toFinset.mpr (List.mem_append_right _ (ih c less future (less.le.trans bound)))
    have pos (c : ℕ) (hc : c∈s.openPrimes++K) : 0<c := by
      rcases List.mem_append.mp hc with h|h
      · exact (r.state.old c (List.mem_toFinset.mpr h)).1.pos
      · exact positive c h
    exact closure p (from_slots r hp inc nd pos (lower p hp) bound limit)
      bound hp (r.state.future p hp).1 (fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp)

private def row (s : Node) (ps : List ℕ) (p w : ℕ) :=
  decide (1<w ∧ w<p ∧ w∣p) || ps.contains p || !validShape s.parts p ||
    (excluded true).contains p || excludesComposite p

def rows (s : Node) (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::xs,w::ws => row s ps p w && rows s ps xs ws

private theorem rows_sound {a s S p ps xs ws} (r : Realizes true a s S) (hp : p∈S)
    (shape : validShape s.parts p=true) (mem : p∈xs) (ok : rows s ps xs ws=true) : p∈ps := by
  have pp := (r.state.future p hp).1
  induction xs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at ok
    | cons w ws =>
      simp only [rows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|next
      · have exc : p∉excluded true := fun h => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr h) hp
        have pr : excludesComposite p=false := Bool.eq_false_iff.mpr fun h => excludesComposite_sound h pp
        have nodiv : ¬(1<w ∧ w<p ∧ w∣p) := by
          rintro ⟨one,lt,dv⟩
          rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
        simpa [row,shape,exc,nodiv,pr] using ok.1
      · exact ih next ok.2

private theorem catalogue_sound {a s S W ws} (r : Realizes true a s S) (K : List ℕ)
    (bound : ∀p∈S,floor s≤p) (lim : W+1<2^128) (nd : (s.openPrimes++K).Nodup)
    (pos : ∀p∈K,0<p) (hc : rows s K (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)) ws=true) : ∀p∈S,p≤W → p∈K := by
  apply flexible_complete r K bound lim nd pos
  intro p mem le hp pr exc
  apply rows_sound r hp (actual_shape r hp (by omega)) _ hc
  simpa only [Core243Event.fastCandidates_eq] using mem

private theorem window_initial {a s S W} (r : Realizes true a s S) (ha : 262≤a)
    (K : List ℕ) (hw : 4≤W) (nd : K.Nodup) (below : ∀p∈K,p≤W)
    (complete : ∀p∈S,p≤W → p∈K) :
    let k := windowExponent s K
    (((2^s.twos:ℕ):ℚ)*chosen S K < ((2*s.denominator:ℕ):ℚ)) ∧
    (((2*s.denominator:ℕ):ℚ)*((tailDen W k*threshold:ℕ):ℚ) ≤
      ((2^s.twos:ℕ):ℚ)*chosen S K*((tailNum W k*(threshold+1):ℕ):ℚ)) := by
  let k := windowExponent s K
  let P := 2^s.twos
  let D := 2*s.denominator
  let H := tailNum W k
  let J := tailDen W k
  have castD : (D:ℚ)=2*(s.denominator:ℚ) := by simp [D]
  have equal : K.toFinset.filter (·∈S)=S.filter (fun p=>p≤W) := by
    ext p
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨fun ⟨hk,hs⟩=>⟨hs,below p hk⟩,fun ⟨hs,bd⟩=>⟨complete p hs bd,hs⟩⟩
  have exactW : chosen S K=∏p∈S.filter (fun p=>p≤W),AW p := (chosen_eq S K nd).trans (by rw [equal])
  have near := window_budget r hw K.toFinset (fun p hp bd => List.mem_toFinset.mpr (complete p hp bd))
  have qw : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have qw3 : 0<(W:ℚ)-3 := by
    have l : (3:ℚ)<W := by exact_mod_cast (by omega : 3<W)
    linarith
  have jd : 0<J := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.sub_pos_of_lt (by omega))
  have jp : 0<(J:ℚ) := by exact_mod_cast jd
  have ratio : (((W:ℚ)+2)/W)^k*(((W:ℚ)+1)/(W-3))=(H:ℚ)/(J:ℚ) := by
    dsimp only [H,J,tailNum,tailDen]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : 3≤W)]
    push_cast
    rw [div_pow]
    field_simp
  change _ ≤ _ * ((((W:ℚ)+2)/W)^k*(((W:ℚ)+1)/(W-3))) at near
  rw [ratio,←exactW] at near
  obtain ⟨wlo,whi⟩ := weight_bounds r ha
  rw [←castD] at wlo whi
  change (D:ℚ)*threshold/((threshold:ℚ)+1) ≤ (P:ℚ)*(∏p∈S,AW p) at wlo
  change (P:ℚ)*(∏p∈S,AW p)<D at whi
  have small : chosen S K≤∏p∈S,AW p := by
    rw [exactW]
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro p hp;unfold AW;positivity
    · intro p hp off;unfold AW;exact le_add_of_nonneg_right (by positivity)
  change (P:ℚ)*chosen S K<D ∧ (D:ℚ)*((J*threshold:ℕ):ℚ) ≤ (P:ℚ)*chosen S K*((H*(threshold+1):ℕ):ℚ)
  refine ⟨(mul_le_mul_of_nonneg_left small (by positivity)).trans_lt whi,?_⟩
  have l : (D:ℚ)*threshold ≤ ((P:ℚ)*(chosen S K*((H:ℚ)/J)))*((threshold:ℚ)+1) :=
    (div_le_iff₀ (by positivity)).mp (wlo.trans (mul_le_mul_of_nonneg_left near (by positivity)))
  have last := mul_le_mul_of_nonneg_right l jp.le
  push_cast
  calc
    _ = (D:ℚ)*threshold*J := by ring
    _ ≤ _ := last
    _ = _ := by field_simp

def windowCore (s : Node) (W : ℕ) (K ws : List ℕ) (done : Node→Bool) :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·<·) ∧ ∀p∈K,p≤W) && rows s K (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)) ws &&
  let k := windowExponent s K
  runWindow W (tailNum W k*(threshold+1)) (tailDen W k*threshold) done K s
    (2^s.twos) (2*s.denominator) (numerator K) K.prod

theorem windowCore_sound {a s S} (r : Realizes true a s S) (ha : 262≤a)
    (W : ℕ) (K ws : List ℕ) (done : Node→Bool) (closed : ∀u V,Realizes true a u V → done u=true → False)
    (h : windowCore s W K ws done=true) : False := by
  simp only [windowCore,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨win,hw,lim,nd,pos,ord,below⟩,ok⟩,yes⟩:=h
  have complete := catalogue_sound r K (window_data r ha win).1 lim nd pos ok
  have near := window_initial r ha K hw (ord.imp (fun h => ne_of_lt h)) below complete
  exact window_run_sound lim closed K s S r ord below pos complete _ _ near.1 near.2 yes
end OMA.FortySevenHint

namespace OMA.FortySevenLeafHint
open ElevenCensusReplay ElevenReplaySound FortySevenHint
open FortySevenLeaf (Leaf Table)

private def stateMatches (s t : Node) := s.denominator==t.denominator && s.twos==t.twos &&
  s.first==t.first && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem stateMatches_sound {s t : Node} (h : stateMatches s t=true) : s=t := by
  cases s;cases t
  simp only [stateMatches,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩:=h
  rfl

private def checkLeaf (s : Node) (l : Leaf) := s.denominator==l.denominator &&
  FortySevenCatalog.validate [] 1 s (.bound l.ceiling l.primes l.divisors)

private def finish (cs : List Node) (rows : Table) (s : Node) :=
  cs.any (stateMatches s) || (rows[s.denominator % rows.size]?.getD []).any (checkLeaf s)

private theorem finish_sound {a s S} (ha : 262≤a) (r : Realizes true a s S)
    (cs : List Node) (closed : ∀t∈cs,∀V,¬Realizes true a t V) (rs : Table) (h : finish cs rs s=true) : False := by
  simp only [finish,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨t,ht,eq⟩|⟨l,_,check⟩
  · exact closed t ht S (stateMatches_sound eq ▸ r)
  · simp only [checkLeaf,Bool.and_eq_true] at check
    exact FortySevenCatalog.validate_sound ha [] (fun _ hn => (List.not_mem_nil hn).elim) 1 check.2 r

inductive Plan where
  | exit
  | wnd (W : ℕ) (K ws : List ℕ) (rows : Table) (children : List (Node×Plan))

def replay (ends : List Node) : ℕ→Node→Plan→Bool
  | 0,_,_ => false
  | _+1,s,.exit => ends.any (stateMatches s)
  | fuel+1,s,.wnd W K ws rows children => windowCore s W K ws (finish (children.map Prod.fst) rows) &&
    children.all (fun e => replay ends fuel e.1 e.2)

theorem replay_sound {a : ℕ} (ha : 262≤a) (ends : List Node) (close : ∀t∈ends,∀V,¬Realizes true a t V)
    (fuel : ℕ) {s S plan} (ok : replay ends fuel s plan=true) (r : Realizes true a s S) : False := by
  induction fuel generalizing s S plan with
  | zero => simp [replay] at ok
  | succ n ih =>
    cases plan with
    | exit =>
      obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp ok
      exact close t ht S (stateMatches_sound eq ▸ r)
    | wnd W K ws rows cs =>
      simp only [replay,Bool.and_eq_true] at ok
      apply windowCore_sound r ha W K ws _ _ ok.1
      intro u U current checked
      apply finish_sound ha current _ _ rows checked
      intro t ht V real
      obtain ⟨⟨j,z⟩,hz,rfl⟩ := List.mem_map.mp ht
      exact ih (List.all_eq_true.mp ok.2 (j,z) hz) real

def Dead (s : Node) : Prop := ∀ {a}, 262 ≤ a → ∀ U, ¬Realizes true a s U
def AllDead : List Node → Prop
  | [] => True
  | s :: ss => Dead s ∧ AllDead ss
private theorem allDead_mem : ∀ {ks}, AllDead ks → ∀ t ∈ ks, Dead t
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, _, .tail _ hm => allDead_mem hs _ hm
def cl (s : Node) (k : List Node) (m : ℕ) (ps ds : List ℕ) (t : Table)
    (hk : AllDead k)
    (ok : replay k 2 s (.wnd m ps ds t (k.map fun u => (u, .exit))) = true := by decide +kernel) :
    PLift (Dead s) :=
  ⟨fun ha _ r => replay_sound ha k (fun t ht V => allDead_mem hk t ht ha V) 2 ok r⟩
def cl0 (s : Node) (m : ℕ) (ps ds : List ℕ) (t : Table)
    (ok : replay [] 2 s (.wnd m ps ds t []) = true := by decide +kernel) :
    PLift (Dead s) :=
  cl s [] m ps ds t trivial ok
end OMA.FortySevenLeafHint

namespace OMA.FortySeven
open Finset OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenCensusReplay

def along (parts ps : List ℕ) : Node := ps.foldl after (start true parts)
theorem restore {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let T := insert 37 (insert 31 (insert 47 R))
    InitialPrime T ∧ ElevenPartitionStart.balance a T ∧
    (∀ p∈T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧
    (∃! p, p∈T ∧ 19∣p+1) ∧ (∑ p∈T,cost p) = 5 := by
  dsimp only
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pp,p2,off⟩ := pr p hp
      refine ⟨pp,p2,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at off ⊢
      tauto
  · unfold ElevenPartitionStart.balance
    simp only [prod_insert h37,prod_insert h31,prod_insert h47]
    calc
      _ = 19*((2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · exact ⟨(unused p hp).1,(unused p hp).2.2⟩
  · refine ⟨37,⟨by simp,by decide⟩,?_⟩
    rintro p ⟨hp,hd⟩
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · rfl
    · exact ((by decide : ¬19∣31+1) hd).elim
    · exact ((by decide : ¬19∣47+1) hd).elim
    · exact ((unused p hp).2.1 hd).elim
  · simp only [sum_insert h37,sum_insert h31,sum_insert h47,cost,
      show (37+1 : ℕ).factorization 3=0 by decide +kernel,
      show (31+1 : ℕ).factorization 3=0 by decide +kernel,
      show (47+1 : ℕ).factorization 3=1 by decide +kernel,zero_add]
    simpa only [show (47+1 : ℕ).factorization 3=1 by decide +kernel,Nat.add_comm] using budget

theorem live_from_h4 {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let profile := encode (partition (insert 31 (insert 47 R)))
    profile∈jobs true ∧ Realizes true a (along profile [31,47]) R := by
  let T := insert 37 (insert 31 (insert 47 R))
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  obtain ⟨prT,balT,noT,_,sumT⟩ := restore pr bal unused budget
  obtain ⟨hj,r⟩ := present_start (T:=T) prT balT (fun p hp => (noT p hp).2) sumT (by simp [T])
  have e37 : T.erase 37 = insert 31 (insert 47 R) := erase_insert h37
  rw [e37] at hj r
  have l31 (p : ℕ) (hp : p∈insert 31 (insert 47 R)) : 31≤p := by
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hr
    · decide
    · decide
    · have := (pr p hr).1; omega
  have r31 := after_realizes r (mem_insert_self 31 _) l31 (by decide)
  rw [erase_insert h31] at r31
  have l47 (p : ℕ) (hp : p∈insert 47 R) : 47≤p := by
    rcases mem_insert.mp hp with rfl|hr
    · exact le_rfl
    · exact (pr p hr).1.le
  have r47 := after_realizes r31 (mem_insert_self 47 _) l47 (by decide)
  rw [erase_insert h47] at r47
  exact ⟨hj,r47⟩

end OMA.FortySeven

/- Possible ordered pairs immediately after 31 and 47. Numerical search
only selects cut points; all omitted branches are evaluated by the kernel
against the original census of @kaleidoKurt (d2b15779). -/
namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

def splitPrimes (present : Bool) (s : Node) : Option (List ℕ) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else some ps

theorem run_split (present : Bool) (fuel : ℕ) (s : Node) :
    run present (fuel+1) s =
      match splitPrimes present s with
      | none => false
      | some ps => ps.all (fun p => run present fuel (after s p)) := by
  cases h : choices present s (floor s) (ceiling s) with
  | nil =>
    simp only [run,splitPrimes,h]
    split_ifs <;> rfl
  | cons c cs =>
    simp only [run,splitPrimes,h]
    split_ifs <;> rfl

theorem join_verified {present : Bool} {fuel : ℕ} {s : Node} {ps : List ℕ}
    (cut : splitPrimes present s=some ps)
    (children : ∀ p∈ps, run present fuel (after s p)=true) :
    run present (fuel+1) s=true := by
  rw [run_split,cut]
  exact List.all_eq_true.mpr children

def safeWindow (s : Node) : Prop := 2^s.twos < 2*s.denominator ∧
  2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128

instance (s : Node) : Decidable (safeWindow s) := by unfold safeWindow; infer_instance

def Begins (S : Finset ℕ) : List ℕ → Prop
  | [] => True
  | p::ps => p∈S ∧ (∀ q∈S,p≤q) ∧ Begins (S.erase p) ps

theorem next_kept {a : ℕ} {s : Node} {S : Finset ℕ} (r : Realizes true a s S) (ha : 262≤a)
    {ps good : List ℕ} (window : safeWindow s)
    (tab : choices true s (floor s) (ceiling s)=ps)
    (rest : ∀ q∈ps, q∈good ∨ ∃ fuel, run true fuel (after s q)=true) :
    ∃ p∈good, p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after s p) (S.erase p) := by
  obtain ⟨upper,gap,lim⟩:=window
  obtain ⟨p,choice,hp,least,short⟩:=next_live r ha upper gap lim
  have child:=after_realizes r hp least short
  rcases rest p (tab ▸ choice) with hk|⟨fuel,dead⟩
  · exact ⟨p,hk,hp,least,child⟩
  · exact (ElevenReplayCap.closed_of_replay ha fuel _ _ dead child).elim

private def AllRun (f : ℕ) (s : Node) : List ℕ → Prop
  | [] => True
  | p :: ps => run true f (after s p) = true ∧ AllRun f s ps

private theorem allRun_mem {f s} : ∀ {ps}, AllRun f s ps → ∀ p ∈ ps, run true f (after s p) = true
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, _, .tail _ hm => allRun_mem hs _ hm

private abbrev dl {f s} (h : run true f s = true := by decide +kernel) := h

private theorem jv {f s} (ps : List ℕ)
    (hc : splitPrimes true s = some ps := by decide +kernel)
    (h : AllRun f s ps := by repeat' first | refine ⟨by decide +kernel, ?_⟩ | exact trivial) :
    run true (f + 1) s = true :=
  join_verified hc (allRun_mem h)

private def AllBad (s : Node) : List ℕ → Prop
  | [] => True
  | p :: ps => (∃ f, run true f (after s p) = true) ∧ AllBad s ps

private theorem allBad_mem {s} : ∀ {ps}, AllBad s ps → ∀ p ∈ ps, ∃ f, run true f (after s p) = true
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, _, .tail _ hm => allBad_mem hs _ hm

private def nk (s : Node) (good bad : List ℕ)
    (hb : AllBad s bad)
    (hw : safeWindow s := by decide +kernel)
    (ht : (choices true s (floor s) (ceiling s)).all (fun q => q ∈ good || q ∈ bad) = true := by decide +kernel) :
    PLift (∀ {a : ℕ} {R : Finset ℕ}, 262 ≤ a → Realizes true a s R →
      ∃ q ∈ good, q ∈ R ∧ (∀ p ∈ R, q ≤ p) ∧ Realizes true a (after s q) (R.erase q)) :=
  ⟨fun ha r => by
    refine next_kept r ha hw rfl fun q hq => ?_
    have h := List.all_eq_true.mp ht q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.imp id (allBad_mem hb q)⟩

private def kept_p2_1_1_1_nroot := nk (along [2,1,1,1] [31,47]) [61,71] [73,127,191,281] ⟨⟨4,jv [127,191,281,383] (h := ⟨jv [191,281,383,557,563,743,751,761],dl,dl,dl,trivial⟩)⟩,⟨2,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
private def kept_p2_1_1_1_n61 := nk (along [2,1,1,1] [31,47,61]) [71,73] [127,191,281,383,443,487,563] ⟨⟨5,jv [191,281,383,443,487,563,751,761,887] (h := ⟨jv [281,383,443,487,563,751,761,887,1097,1151],dl,dl,dl,dl,dl,dl,dl,dl,trivial⟩)⟩,⟨2,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
private def kept_p2_1_1_1_n71 := nk (along [2,1,1,1] [31,47,71]) [73] [127,191,281,283,383,443] ⟨⟨5,jv [191,281,283,383,443,563,743,751,761] (h := ⟨jv [281,283,383,443,563,743,751,761,887,991],dl,dl,dl,dl,dl,dl,dl,dl,trivial⟩)⟩,⟨3,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
private def kept_p1_1_1_1_1_nroot := nk (along [1,1,1,1,1] [31,47]) [61] [73,127,191,281,383] ⟨⟨6,jv [127,191,281,383,563] (h := ⟨jv [191,281,383,563,743,751,761] (h := ⟨jv [281,383,563,743,751,761,991],dl,dl,dl,dl,dl,dl,trivial⟩),dl,dl,dl,dl,trivial⟩)⟩,⟨3,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
private def kept_p1_1_1_1_1_n61 := nk (along [1,1,1,1,1] [31,47,61]) [73] [127,191,281,383,443,487,563] ⟨⟨8,jv [191,281,383,443,487,563,751,761,887] (h := ⟨jv [281,383,443,487,563,751,761,887] (h := ⟨jv [383,443,487,761,887,1123,1523] (h := ⟨jv [443,487,761,887,1123,1523,1531,1951],dl,dl,dl,dl,dl,dl,trivial⟩),jv [443,487,563,751,761,887,1523,1531] (h := ⟨jv [487,563,751,761,1523,1531],jv [563,751,761,887,1523,1531],dl,dl,dl,dl,dl,dl,trivial⟩),dl,dl,dl,dl,dl,dl,trivial⟩),jv [383,443,487,761,887],jv [443,487,563,751,761,887],dl,dl,dl,dl,dl,dl,trivial⟩)⟩,⟨4,jv [281,383,443,487,563,751]⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
def stems : List ℕ → List (ℕ×ℕ)
  | [3,1,1] => [(53,61),(53,73),(61,73)]
  | [2,2,1] => [(61,71)]
  | [2,1,1,1] => [(61,71),(61,73),(71,73)]
  | [1,1,1,1,1] => [(61,73)]
  | _ => []
/- The first two members of R, in increasing order. -/
def FirstTwo (R : Finset ℕ) (i j : ℕ) := i∈R ∧ (∀p∈R,i≤p) ∧ j∈R.erase i ∧ (∀p∈R.erase i,j≤p)

theorem stems_of_residual_shape {a : ℕ} {R : Finset ℕ} {parts : List ℕ}
    (ha : 262≤a) (shape : parts=[2,1,1,1] ∨ parts=[1,1,1,1,1])
    (real : Realizes true a (along parts [31,47]) R) :
    ∃ij∈stems parts, FirstTwo R ij.1 ij.2 := by
  rcases shape with rfl|rfl
  · obtain ⟨p,hp,pm,pl,next⟩ := kept_p2_1_1_1_nroot.1 ha real
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p2_1_1_1_n61.1 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact ⟨(61,71),by decide,pm,pl,qm,ql⟩
      · exact ⟨(61,73),by decide,pm,pl,qm,ql⟩
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p2_1_1_1_n71.1 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl
      · exact ⟨(71,73),by decide,pm,pl,qm,ql⟩
  · obtain ⟨p,hp,pm,pl,next⟩ := kept_p1_1_1_1_1_nroot.1 ha real
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p1_1_1_1_1_n61.1 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl
      · exact ⟨(61,73),by decide,pm,pl,qm,ql⟩

end OMA.FortySeven

namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound
private def kept_p2_1_1_1_n61_71 := nk (along [2,1,1,1] [31,47,61,71]) [73,127,191,281] [283,383,443,487,563,751,887] ⟨⟨10,jv [383,443,487,563,751,887] (h := ⟨jv [443,487,563,751,887,1531,1697,1951] (h := ⟨jv [487,751,1531,1951] (h := ⟨jv [751,1531],dl,dl,dl,trivial⟩),jv [563,751,887,1531,1697,2297],dl,dl,dl,dl,dl,dl,trivial⟩),dl,dl,dl,dl,dl,trivial⟩)⟩,⟨4,dl⟩,⟨2,dl⟩,⟨2,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
private def kept_p2_1_1_1_n61_73 := nk (along [2,1,1,1] [31,47,61,73]) [127] [191,281,383,487,563,751,1097] ⟨⟨16,jv [281,383,487,563,751,1097,1151] (h := ⟨dl,jv [487,751,1097,1151,1531,1951] (h := ⟨jv [751,1151,1531] (h := ⟨jv [1151,1531] (h := ⟨jv [1531,4603,6007] (h := ⟨jv [3061,4603,6007,8191,9343] (h := ⟨jv [4603,6007,6121,8191,9343] (h := ⟨jv [6007,6121,8191,9343,15583] (h := ⟨jv [6121,8191,9343,15583] (h := ⟨jv [8191,9343,12241,15583] (h := ⟨jv [9343,12241,15583,16381],dl,dl,dl,trivial⟩),dl,dl,dl,trivial⟩),jv [8191,9343,12241,15583],dl,dl,dl,trivial⟩),jv [6121,8191,9343],dl,dl,dl,trivial⟩),dl,dl,dl,dl,trivial⟩),dl,dl,trivial⟩),dl,trivial⟩),dl,dl,trivial⟩),dl,dl,dl,dl,dl,trivial⟩),dl,dl,dl,dl,dl,trivial⟩)⟩,⟨5,jv [383,487,1097,1123,1151]⟩,⟨3,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
private def kept_p2_1_1_1_n71_73 := nk (along [2,1,1,1] [31,47,71,73]) [127] [191,281,283,383,563,743,751] ⟨⟨7,jv [281,283,383,563,743,751,991] (h := ⟨dl,jv [383,563,743,751,991,1487,1697],dl,dl,dl,dl,dl,trivial⟩)⟩,⟨4,dl⟩,⟨3,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
private def kept_p1_1_1_1_1_n61_73 := nk (along [1,1,1,1,1] [31,47,61,73]) [127,191] [281,383,487,563,751] ⟨⟨4,dl⟩,⟨3,dl⟩,⟨1,dl⟩,⟨1,dl⟩,⟨1,dl⟩,trivial⟩
def thirdChoices : List ℕ → ℕ → ℕ → List ℕ
  | [2,1,1,1],61,71 => [73,127,191,281]
  | [2,1,1,1],61,73 => [127]
  | [2,1,1,1],71,73 => [127]
  | [1,1,1,1,1],61,73 => [127,191]
  | _,_,_ => []

private theorem get_third {a i j : ℕ} {R : Finset ℕ} {s : Node} {L : List ℕ}
    (real : Realizes true a s R) (two : FirstTwo R i j)
    (hi : i+1<2^128) (hj : j+1<2^128)
    (step : ∀ S, Realizes true a (after (after s i) j) S →
      ∃p∈L,p∈S ∧ (∀t∈S,p≤t) ∧ Realizes true a (after (after (after s i) j) p) (S.erase p)) :
    ∃p∈L,Begins R [i,j,p] := by
  obtain ⟨im,il,jm,jl⟩ := two
  have mid := after_realizes real im il hi
  have rest := after_realizes mid jm jl hj
  obtain ⟨p,hp,pm,pl,_⟩:=step _ rest
  exact ⟨p,hp,im,il,jm,jl,pm,pl,trivial⟩

theorem three_for_remaining {a : ℕ} {R : Finset ℕ} {parts : List ℕ} (ha : 262≤a)
    (shape : parts=[2,1,1,1] ∨ parts=[1,1,1,1,1])
    (r : Realizes true a (along parts [31,47]) R)
    (order : ∃ij∈stems parts, FirstTwo R ij.1 ij.2) :
    ∃i j p, p∈thirdChoices parts i j ∧ Begins R [i,j,p] := by
  obtain ⟨⟨i,j⟩,mem,two⟩:=order
  rcases shape with rfl|rfl
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have low := get_third r two (by decide) (by decide) (L:=[73,127,191,281]) (fun _ next => kept_p2_1_1_1_n61_71.1 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨61,71,p,hp,st⟩
    · have low := get_third r two (by decide) (by decide) (L:=[127]) (fun _ next => kept_p2_1_1_1_n61_73.1 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨61,73,p,hp,st⟩
    · have low := get_third r two (by decide) (by decide) (L:=[127]) (fun _ next => kept_p2_1_1_1_n71_73.1 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨71,73,p,hp,st⟩
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩
    · have low := get_third r two (by decide) (by decide) (L:=[127,191]) (fun _ next => kept_p1_1_1_1_1_n61_73.1 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨61,73,p,hp,st⟩
end OMA.FortySeven

namespace OMA.FortySeven191
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
private def s40 : Node := ⟨[47,61,191,283,443],[],17643483891301,45,563⟩
private def x40 := cl0 s40 15606 [751,1951,6007,8191,11467] [3,23,3,0,41,47,3,19,3,0,3,3,7,3,19,3,5,3,31,3,5,7,3,5,3,17,3,0,3,37,0,3,31,3,53,3,0] #[[⟨590756460276030336161,20521,[15607,16381],[3,0,0,3]⟩,⟨72122629749240671,15527,[],[]⟩,⟨73856850618827831273,16913,[15607,16381],[3,0,0]⟩]]
private def s39 : Node := ⟨[15607,83101,216211,262111],[],18889559761756958364479,75,499423⟩
private def x39 := cl0 s39 8182546302 [499423,524221,524287,1048573,1729687,3459373,16777183,27675007,55350013,63926143,2147477503,2147483647] [0,3,7,3,47,3,31,3,7,3,233,3,0,3,9241,5,5,3,7,3,5,3,5,3,83,3,5,3,17,0,3,5,3,4951,3,5,3,5,3,19,3,5,3,17,3,5,3,7,3,5,3,10007,3,5,3,29,0,3,5,3,13,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,0,3,0,3,5,3,0,3,5,3,7,3,5,3,59,17,3,41,3,1447,3,29,3,17,3,43,3,37,5,3,7,3,5,3,0,3,5,3,13,3,5,0,3,13,3,137,3,761,3,41,3,5197,3,71,3,3,0,3,7,3,0,3,13,3,7,3,4153,3,25717,11,3,89,3,7,3,53,3,19,3,7,3,13,3,0,3,5,3,59,3,5,3,7,3,5,3,89,3,19,3061,419,3] #[[]]
private def s38 : Node := ⟨[8191,15607,83101,216211],[],590300994649409013599,70,499423⟩
private def x38 := cl0 s38 2096892 [499423,524287,1048447,1048573,1729687] [0,3,0,5,3,3,0,11,3,0,3,5,3,0] #[[],[],[],[],[],[⟨20282458022394510444429342983567,23458228,[2096893,3459373],[7,3,47,3,0,3,5,5,3,7,3,0,3,5,3,7,3,5,89,3,7,3]⟩,⟨2535308718560028200304744543851,4721182,[2096893],[7,3,5,3,0,3,7,3,89]⟩,⟨10141238682654570256318374538373,4190493,[2096893,3459373],[7,0,0,3,7,89]⟩,⟨1267655568212877410588651054969,3572311,[2096893],[7,0,3,3,89]⟩,⟨158456854434638503472584449551,4190350,[3459373],[7,0,5,7,89,3]⟩,⟨19807118255596316255086010603,3572206,[],[7,5,3,89,3]⟩,⟨79228502775651592278392523269,3259845,[],[7,3,89,3]⟩,⟨9903568572595161100305156857,2873081,[],[7,3,89,3]⟩,⟨19342914630068207406093179,2286483,[2096893],[7,0]⟩,⟨2417865726620872557566087,2059601,[],[]⟩,⟨151116664681084200596987,1934854,[],[]⟩,⟨633828082318017240908425835303,3189413,[2096893],[7,5,0,89]⟩,⟨79228556094866195834305084259,2818229,[2096893],[7,5,0,89]⟩,⟨316914343392654879711909286157,2620156,[2096893],[7,0,3]⟩,⟨39614315826660721967264377121,2364334,[2096893],[7,0,3]⟩,⟨4951786616077759982412955559,2620100,[],[7,5,3]⟩,⟨618973684862514757616544227,2364289,[],[7,5,3]⟩,⟨2475895669241493484859271821,2223289,[],[7,3,3]⟩]]
private def s37 : Node := ⟨[8191,15607,83101,131071,216211],[],77371341669692688821434529,87,499423⟩
private def x37 := cl0 s37 67108350 [1048447,1729687,2096893,3459373,4194271,27675007,33554167,55350013] [3,7,3,47,3,31,17,0,7,3,0,3,5,3,7,3,5,3,7,3,5,0,3,5,3,13,0,3,5,3,29,3,0,3,7,3,0,3,13,3,0,3,71,3,3,89,3,7,3,53,3,5,3,59,3,5,3,0,3,7,3,1531,3,11] #[[],[⟨2535301568268191697786713602319,96501061,[67108351],[3,0,3]⟩,⟨1267650807036543661039233783941,85814304,[67108351],[3,0,3]⟩,⟨9903522287823744416648341793,70254094,[67108351],[3,0]⟩,⟨316912655646155863798861639319,793826979,[],[3,7,3,233,3,5,3,5,3,0,3,19,3,7,7,3,5,3,7,3,7,3]⟩,⟨39614083136370448445688286847,295118066,[],[3,7,3,229,3,5,3,3,19,7,3,3,7,7]⟩]]
private def s36 : Node := ⟨[191,283,15607,83101,262111],[],4722411782019642249817,73,499423⟩
private def x36 := cl0 s36 4636662 [499423,524221,524287,579583,1048573] [0,3,7,3,5,3,5,3,0,3,5,17,3,41,5,3,7,0,3,13,3,11,3,89,0,3,5,3,0,3,5,5,3,7,47,3,13] #[[],[⟨649037818739084788521484899570139,58387864,[4636663],[47,3,31,7,3,5,0,3,5,3,3,1447,3,3,5,3,3,7,3,53,3,5,3,11,3]⟩,⟨324519218855776895380258459392841,7805666,[4636663],[0,3,3]⟩,⟨316913544226040092879846763239,5670760,[],[3,3]⟩,⟨324519528419350336984124879604649,5326756,[4636663],[0,3]⟩,⟨20282472447326006800757704045651,5163919,[4636663],[0]⟩]]
private def s35 : Node := ⟨[191,283,15607,83101,131071,262111],[],618971234681096529325764007,90,499423⟩
private def x35 := cl0 s35 3204439086 [524221,524287,579583,1048573,4194271,4636663,16777183,33554167,47694991,55350271,67108351,188140663,400504843,442802167,536866807,593492863,1073733343,1186985983,1312175911,1526239711,2147477503,2147483647,2261391871,3052479487] [0,3,7,3,47,3,31,3,7,3,233,3,0,17,7,5,5,5,3,29,3,1619,3,5,3,3313,5,3,11,3,31,3,0,3,7,7,3,0,3,19,2017,3,7,3,0,3,17,3,5,3,0,3,5,3,19,3,5,3,17,5,3,13,3,5,3,0,3,5,7,3,0,3,229,3,7,3,31,5,3,7,3,5,3,13,3,5,3,0,5,3,0,3,5,3,7,3,5,3,0,3,0,3,5,3,0,3,5,3,7,3,5,3,17,3,41,3,1447,3,29,3,17,3,43,3,0,3,13,3,137,3,761,3,41,3,5197,3,71,3,13,3,0,3,71,3,0,3,11,3,8941,3,11,3,89,3,7,3,53,3,19,3,7,3,13,3,5,3,59,3,5,3,7,3,5,3,89,419,0,3,5,3,167,3,5,3,14401,3,5,3,31,11,5,11,3,73,53,3,0,3,17,3,11,3,5,3,7,3,5,3,167,3,5,5,3,2459,3,5,3,5,3,0,3,5,3,59,11,3,13,3,19,3,191,3,0,5,3,7,3,5,3,11,3,5,3,17,3,3,3,23,3,7,3,3,13,3,43,3,7,3,11,3,0,3,5,3,3,1487,3,5,3,109,3,37,3,5,3,17,3,3,113,3,5,3,7,3,3,11,3,0,3,7,3,47,3,0,47,3,13,3,19,3,0,3,53,3,23,3,3] #[[],[⟨5192296860235133391677175612950981,171009609264,[10892214271,68718952447],[3,7,3,31,3,223,3,11,3,0,3,3,17,3,5,3,13,3,13,3,131,3,0,13,3,61,3,0,3,151,3,3,0,3,7,3,0,3,1117,3,19]⟩,⟨162259276988661019710449904395861,14246869039,[10892214271],[3,7,13,3,3,17,3,13,13,3,3,0]⟩],[⟨348449143907192944254535844702824911985067,30947131383,[10892214271],[3,7,3,0,3,5,13,3,7,3,17,3,3,13,3,13,3,61,3,0,3,1117]⟩,⟨680564737268803742582167799360222498237,2780306333,[],[]⟩,⟨664614001456795382553756546610812187,2983394302,[],[]⟩],[⟨11692013130298621781828903846902909402788609490523,5910393201,[],[3,0,11,5,3,3]⟩,⟨11417981576297807474327412948369214723709122573,5931397018,[],[3,0,11,5,3,3,3,3,5,5]⟩,⟨91343852734366914479307143407876809834968550323,3642957459,[],[]⟩,⟨89202981215128312161922940433783191506512373,3813851467,[],[5,11]⟩],[⟨5444517888009147564805136719582623859109,4412566131,[],[3,5,3]⟩,⟨5316912001750766987017439648223414259,4570959056,[],[3,5,3,3,5,5]⟩,⟨42535296071740896697644162972234642509,2882024017,[],[]⟩,⟨41538375083667546159397105962587659,3085646123,[],[]⟩,⟨1461501644009607480447602902936054877245443830339,3501281738,[],[]⟩,⟨1427247699695702261059301282265912444970805989,3675451427,[],[5]⟩]]
private def s34 : Node := ⟨[191,283,8191,15607,83101,131071],[],19342924880195267164320967,85,499423⟩
private def x34 := cl0 s34 68718952446 [499423,524287,579583,1048447,1048573,2096893,4194271,4636663,16777183,33554167,47694991,55350271,63926143,67108351,188140663,442802167,536866807,593421001,593492863,1073733343,1186985983,1312175911,1526239711,1770992491,2147205121,2147477503,2147483647,2261391871,3052479487,3204439087,4747365751,6104946751,6408105007,8182546303,8588877823,10497405031,10892214271,16253225983,20994814591,21781769311,25632420031,48164009983] [0,3,7,3,47,3,31,3,7,3,233,3,0,3,7,3,31,139,34961,163,5,3,17,3,139,3,5,3,7,5,3,7,151,3,5,13,3,7,367,3,11,97,3,5,3,157,3,5,3,7,3,43,3,9241,3,5,3,5,3,29,3,11,3,67,3,373,23,3,17,3,7,17,3,11,3,4111,7,3,1259,3,271,5,3,7,3,5,5,3,17,3,5,3,5,3,11,3,5,3,2251,3,6089,3,147163,3,29,3,5,3,59,3,5,1619,3,5,3,571,3,5,5,3,11,3,5,3,7,3,31,3,0,3,7,3,761,3,11,3,5,3,7,3,5,3,0,3,5,3,7,3,0,3,19,3,7,3,246839,3,2017,3,7,3,0,3,13,3,7,3,17,3,5,3,0,3,5,3,17,3,5,5,3,19,3,5,3,17,3,5,3,33773,5,3,13,3,5,3,0,3,5,3,17,3,5,7,3,0,3,229,3,7,3,31,3,43,3,7,3,5,3,7,3,5,3,13,3,5,3,21407,3,5,3,7,5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,17,3,0,3,5,3,0,3,5,3,7,3,5,3,59,3,5,3,5,3,7,3,5,3,0,3,5,3,13,3,5,3,7,3,5,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,3,61,3,11,3,89,3,7,3,53,3,19,3,7,3,13,3,0,3,7,1117,3,0,3,5,3,59,3,5,3,7,3,5,3,89,3,5,3,16661,3,7,7,3,7,3,109,3,7,3,13,7,3,149,83,3,5,3,11,419,3,5,3,7,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,3,7,3,11,7,5,3,5,3,7,11,3,5,5,3,1117,1447,3,5,3,5,3,7,3,0,3,13,3,53,3,7,3,13,3,0,3,7,3,5,3,281,3,5,3,977,0,3,5,3,167,3,5,3,14401,3,5,3,31,3,5,3,11,5,439,5,3,5,3,11,3,10739,3,11,11,3,0,3,7,5,3,619,3,5,61,3,0,3,67,3,11,3,73,3,701,3,821,0,3,17,3,11,3,29,53,3,0,3,11,3,0,3,17,3,11,3,9257,3,109,3,13,3,88177,3,19,3,11,3,5,3,2459,3,5,3,4691,3,5,3,5,3,0,3,5,3,59,3,5,3,0,11,3,13,3,19,3,191,3,0,3,11,3,89,5,3,41,3,5,3,19,3,5,3,773,3,5,3,5,3,7,3,5,3,11,3,5,3,17,3,5,3,7,3,5,3,1181,3,7,3,11,3,7,3,11,3,3,31,3,11,3,11,3,449,3,37,3,23,3,5,3,7,3,7,3,0,3,0,3,3,7,3,0,3,43,3,7,3,7,3,23,3,11,3,7,3,13,3,43,3,7,3,31,3,3,7,3,11,3,13,3,7,3,3,7,3,47,3,0,3,7,3,3,37,3,5,3,17,3,5,3,19,3,3,113,3,5,3,7,3,5,3,0,3,5,3,11,3,0,3,7,3,47,3,0,3,7,3,17,3,7,3,5,3,11369,3,5,3,61,3,5,3,7,3,3,47,3,13,3,19,3,0,3,53,3,23,3,37,3,13,3,509,3,3,3,3,103,3,3,23,3,3,37,3,5,3,1619,3,0,3,3041,3,13,3] #[[],[⟨47890485652326484628841371007337535542055778180415529,2864929554132,[1099503239167],[3,7,3,0,461,3,1063,3,5,3,13,3,1511,3,5,3,41,3,17,3,3,5,3,17,11,3,0,3,5,3]⟩,⟨5846006550036908800682429838835770935434548032681,131132036212,[68718952447],[3,7,5,3,3,0]⟩,⟨50216813883373962848599005943873778762610099059376229369733,12889108245404,[1099500093463,1099503239167,8796067856383],[3,7,3,0,3,431,461,3,1063,3,7,3,5,3,13,3,5,3,5,3,7,3,5,3,41,3,17,3,0,3,11,3,5,3,17,3,5,3,13,3,5,3,0,211,11,3,0,3,311,3,5,3,17,3,5,3,0,3,5,3]⟩,⟨6129982164211509849384555855363531548785226040408402437,147521929952,[68718952447,137422045183],[3,223,7,17,3,3,3,3,5,0,0,3]⟩,⟨24519928660889902905640515182550345463336073685392672693,62731483295,[],[]⟩],[],[⟨365375409368310910924912961811927665950006100699,164282050118,[68718952447],[3,223,3,5,3,3,3,13,0,3,3,19]⟩,⟨44601490406598076209063827554324045899550811,74828203088,[68718952447],[3,5,0]⟩,⟨383123885253786492159012540320035620143159947384147823,184814778252,[68718952447],[3,223,3,17,3,3,3,13,3,5,0,3,3,23,5,19,3]⟩,⟨46768052404589046666735920672429896530411458078447,84181203965,[68718952447],[3,17,3,3,0]⟩,⟨3213876089145099577485493385966077941682161334582515658602503,92246873672,[68718952447],[3,7,17,5,3,0]⟩]]
private def s33 : Node := ⟨[37,15607,143743,216211,262111],[],1208937962080679260765289,81,499423⟩
private def x33 := cl0 s33 1729686 [499423,524221,524287,1048573,1149943] [0,3,0,17,5,0,3,3,3,0,0,3,3,5,223] #[[],[⟨309487229469864694594502921,1952032,[1729687],[0]⟩,⟨38685937325316785958171521,1740944,[1729687],[0]⟩,⟨9671495286232669077187889,1526001,[],[]⟩],[],[⟨618973278191002819664283131,2659353,[1729687],[7,5,3,3,0,3]⟩,⟨77371727056914402111237731,2282346,[1729687],[7,3,3,0]⟩,⟨19342953673993750801425779,1926588,[1729687],[0]⟩,⟨2417871311848399200177179,1720677,[],[]⟩],[],[⟨324519643102926295313328009902597,4766022,[1729687],[7,3,5,3,3,5,3,41,3,7,0,3,3]⟩,⟨40564990663488481139694496272797,3785458,[1729687],[7,3,3,3,0,3,3,3]⟩,⟨324519952666904432405041711381733,3711430,[1729687],[7,5,5,3,13,0,3,3]⟩,⟨40565029359019398202517786289533,3088439,[1729687],[7,5,3,13,0,3,3]⟩,⟨10141259152877161626427117394573,2985411,[1729687],[7,5,3,3,0,5,3,3]⟩,⟨1267658496475061671463292646373,2568631,[1729687],[7,3,3,0,3,5,3,3]⟩,⟨10141268826770848512274136332397,2534331,[1729687],[7,5,5,13,0,5,3,3]⟩,⟨1267659705712824094498441382597,2227511,[1729687],[7,5,13,0,5]⟩],[],[⟨649038667232574399623836355522063,26628672,[1729687,9199543],[7,3,47,3,5,3,0,3,5,3,7,3,3,41,3,1447,3,7,3,5,0,3,7,3,3,7,3,5,7]⟩,⟨81129903955249905364986881307863,4888438,[1729687],[7,3,5,3,3,41,3,7,0,3,3,5,3,7]⟩,⟨162260131077066951134868152942327,3039122,[1729687],[7,5,3,3,13,0,3]⟩,⟨20282534022478361759651872230527,2608293,[1729687],[7,3,3,13,0,3,3]⟩,⟨20282498962800649259103433363367,3631638,[1729687],[7,5,5,3,0,3,5,3,3]⟩,⟨2535314575078811494527385115567,3032987,[1729687],[7,5,3,0,3,5,3,3]⟩,⟨5070639249133067372471606760143,2201742,[1729687],[7,3,13,0,5]⟩,⟨633830457325393087588851073943,1966430,[1729687],[0]⟩]]
private def s32 : Node := ⟨[37,15607,131071,143743,216211,262111],[],158456707627876711387767194519,98,499423⟩
private def x32 := cl0 s32 147829206 [499423,524221,524287,1048573,1149943,1729687,3459373,4194271,9199543,16777183,19396213,27675007,33554167,55350013,63926143,67108351,127996837] [0,3,7,3,47,3,31,3,7,31,5,5,17,3,0,3,5,3,5,3,19,5,3,23,3,7,3,0,3,229,5,3,7,3,5,0,3,5,3,13,3,5,3,0,3,5,3,7,5,3,7,3,5,3,13,0,3,5,3,0,3,5,3,17,3,41,3,1447,3,29,3,5,3,7,3,5,3,0,3,0,3,13,3,137,3,761,3,41,3,0,3,7,3,0,3,13,3,0,3,5,3,23,3,5,3,3,13,3,0,3,71,3,0,3,0,3,5,3,59,3,5,3,7,3,5,3,7,3,5,3,61,0,761,29,73,3,151,3,31,3,0,3,5,7,3,5,3,191,3,61,3,19,3,5,3,223,3,7,3,311,3,3637] #[[],[⟨21778074128380303818248027225742923369891,131716901,[],[]⟩],[⟨85070593653404146090501322372284094039,619284101,[],[3,233,3,7,3,83,5,3,13,3,11,3]⟩,⟨664614023313811672525846615259319479,366014983,[],[3,3,5,13,3,5,11]⟩,⟨41538379296678108426113611148966129,131319977,[],[]⟩],[⟨5316912357855158745112196749207559573,198648774,[],[13]⟩,⟨41538378445530445125715916210985653,162565380,[],[13]⟩,⟨42535299019671227730346821207207044921,215740420,[],[3,3,0]⟩,⟨332307028789477625245949853219941081,178161318,[147829207],[3,0,3,0]⟩,⟨348449169374031709334645880055150845876113,217381712,[],[13]⟩],[⟨42535297595180606676346159668692741021,344203689,[],[3,3,5,5,13,3,11]⟩,⟨332307017660644474172653089679093181,248594367,[],[5,13]⟩,⟨5316912535916491683545280445542680273,153896830,[],[]⟩,⟨41538379836634630468339605534378353,133769417,[],[]⟩,⟨43556147469838525615692814248221319083369,154730196,[],[]⟩],[⟨10633824523590678356794048020555014207,267128139,[],[3,3,13]⟩,⟨83076755390126186042307508597376927,205723959,[],[13]⟩,⟨332307024469825577644821536201516633,182274405,[],[13]⟩,⟨2596148669282201171813380107640313,151432677,[],[]⟩],[⟨21267649894074900490735971269549718419,173479267,[],[3,3,0]⟩,⟨166153517396608286343582952898508659,148322438,[147829207],[0]⟩,⟨174224587834704088941375498376982495842907,174538938,[],[13]⟩]]
private def s31 : Node := ⟨[37,8191,15607,131071,143743,216211],[],4951791005260893831152454839,93,499423⟩
private def x31 := cl0 s31 8182546302 [499423,524287,1048447,1048573,1149943,1729687,2096893,3459373,4194271,9199543,16777183,27675007,33554167,55350013,63926143,67108351,77585077,127996837,147829207,155170303,255993601,310377607,536866807,1073733343,1361532511,2147205121,2147477503,2147483647,4486794001,4730534623,4730544127,4966041727] [0,3,7,3,47,3,31,3,7,3,233,3,0,3,9241,5,11,1741,3,5,3,29,3,5,13,3,5,3,11,3,131,3,5,3,7,3,5,71,3,5,3,0,13,3,5,3,102559,61,3,5,3,13,3,31,3,0,3,7,3,5,3,7,3,5,3,5,3,83,3,5,3,17,17,3,5,3,0,3,5,0,3,5,3,4951,3,5,3,5,3,19,3,5,3,17,3,5,3,23,3,5,3,163,3,5,7,3,0,3,229,3,7,3,31,3,5,3,7,3,5,3,10007,3,5,3,29,5,3,7,3,5,3,13,3,5,3,21407,0,3,5,3,13,3,5,3,7,3,5,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,7,3,5,3,13,3,5,3,0,3,0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,59,5,3,7,3,5,3,0,3,5,3,13,3,5,3,0,3,7,3,0,3,13,3,7,3,4153,3,25717,3,0,3,5,3,23,3,5,3,11,3,5,3,19,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,0,3,5,3,59,3,5,3,7,3,5,3,89,3,3061,0,83,3,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,5,67,3,5,3,0,3,7,3,5,3,281,3,3,5,3,7,3,5,3,61,3,5,3,29,3,5,31,7,131,7297,15601,3,8233,3,67,3,677,19,3,18143,3,13,3,5,3,17,0,3,367,3,7,11,3,79,3,7,3,0,3,17,3,7,3,761,3,7,3,0,3,17,29,3,0,3,7,3,0,0,3,23,3,7,3,13,73,3,67,3,7,3,13,3,31,3,0,3,7,3,41,3,7,3,5,3,9181,3,5,3,11,191,3,61,3,6203,3,47,3,11,3,19,3,5,3,157,3,5,3,11,3,223,3,7,3,311,3,3637,3,7,3,347,3,0,11,3,5,3,7,3,5,3,0,3,5,3,17,3] #[[],[],[⟨47890485737803634452205873282169413965226014292627009,10053445543,[],[7,3,3,3,3,3]⟩,⟨22300745248843161250021790402099119670374847,7091908647,[],[]⟩,⟨187072209978423740434565843896047298613670138172931,8416815080,[8182546303,8191795231],[0,0]⟩,⟨2993155353319951399017147709406436784387224743190047,813084655145,[],[3,223,3,7,17,3,5,3,7,3,5,3,3,7,3,0,3,7,3,5,7,3,5,3,0,3,5,3,29,3,5,3,0,13,3,29]⟩,⟨44601490409389392890729272762075255004510489,57885736541,[37844276983],[7,3,31,5,3,0,761,3,11,3,5,3,3,5,3,3,5,3,3,5,3]⟩,⟨1393796575588056805825421826556259119391201,32800381559,[],[7,3,3,5,761,3,3,5,3,5,3,5,3,5]⟩,⟨5986310712599610701581742781381819565713443440068347,17687045843,[8191795231],[7,3,3,5,3,59,0,3,3,5,3,5,3,7,3]⟩,⟨2787593153951318867287161596430922468260101,10786357393,[8191795231],[7,3,0,3,3,3,3]⟩]]
private def s30 : Node := ⟨[37,1123,15607,131071,216211,262111],[],1237951640539751827139148059,91,499423⟩
private def x30 := cl0 s30 1729686 [499423,524221,524287,1048573,1329631] [0,3,0,17,5,0,3,3,3,13,0,3,5,3,3,5,223,3,0] #[[],[⟨2535313140200124312976789472441,2972794,[1729687],[7,11,3,3,0,3]⟩,⟨79228595218113420436571183561,2929621,[1729687],[7,3,3,0,3,29,3,3]⟩,⟨79228694271395871140553705569,2085919,[1729687],[0,5]⟩,⟨2475898558074209943782257649,2143694,[1729687],[7,3,0,3,5]⟩],[],[⟨1267658988272111921877718110131,2115778,[1729687],[7,3,13,0,3]⟩,⟨39614373176990099107151582051,2171248,[1729687],[7,3,13,0,3]⟩,⟨39614422703725801103965068779,1624273,[],[]⟩,⟨1237951640539751827139148059,1707336,[],[]⟩],[],[⟨2658460905359064951231011067485876693,138501280,[1729687,4194271,27675007,63926143,67108351],[7,3,47,3,31,3,7,11,3,53,3,7,3,5,3,7,3,5,3,13,3,41,3,1447,3,29,3,3,7,3,5,3,0,3,0,3,7,3,0,3,13,3,0,3,71,3,0,3]⟩,⟨83076965773642843607436755660108453,27687576,[1729687,4194271,27675007],[7,3,47,3,5,3,7,3,3,41,3,1447,3,7,3,5,0,3,7,3,0,3,0,3,71,29,3,5,3,3,7,3,5,7,19,3,3,67,3,1061]⟩,⟨664617127984220743185503194806251597,3397306,[1729687],[7,11,3,3,13,0,3]⟩,⟨20769300869844608090591181498772637,3295678,[1729687],[7,3,3,13,0,3,29,3,3]⟩,⟨83077069638240382789463820709603037,4155132,[1729687],[7,11,5,3,0,3,3,5,3]⟩,⟨2596160378735548543381593249784877,3910710,[1729687],[7,5,3,0,3,3,5,29,3,3,3]⟩,⟨20769326836068289083394534014935573,2383822,[1729687],[7,3,13,0,3,5]⟩,⟨649041951763664866195302518408933,2411578,[1729687],[7,3,13,0,3,5,29,3]⟩],[],[⟨1329231720336102575677662022137674567,22840564,[1729687,4194271,16777183],[7,3,47,3,11,3,53,3,3,5,3,0,3,41,3,1447,3,7,3,5,0,3,7,3,3,0,3,71]⟩,⟨41538522501119030860428596115646007,20258192,[1729687,4194271,16777183],[7,3,47,3,3,5,3,0,3,41,3,1447,3,7,3,5,0,3,7,3,3,0,3,71,29,3,5,3,3,7,3,5,7,19,3,3,67,3]⟩,⟨1329232988309453214259084511894393063,4259916,[1729687,4194271],[7,3,11,5,3,3,7,13,3,0,3,3,0]⟩,⟨41538562125316039191083255845963223,3992877,[1729687],[7,5,3,13,0,3,3,29,3,3]⟩,⟨41538574433467327092667480631654303,3330328,[1729687],[7,11,3,3,0,3,5]⟩,⟨1298081427317053308795768516021263,3239498,[1729687],[7,3,3,0,3,5,29,3,3,3]⟩,⟨41538614057713874440987964064802367,2778627,[1729687],[7,11,5,13,0,3,5]⟩,⟨1298082665575689192638777897669807,2764840,[1729687],[7,5,13,0,3,5,29,3,3,3]⟩]]
private def s29 : Node := ⟨[37,1123,8191,15607,131071,216211],[],38686136360782673051099579,86,499423⟩
private def x29 := cl0 s29 1729686 [499423,524287,1048447,1048573,1329631] [0,3,0,5,3,3,13,0,3,3,0,5,3,3,5,223,11,3,3,0] #[[],[],[],[],[],[⟨5316947167017337288897811916486300551,2417903,[1729687,2096893],[7,5,0,3,0,3]⟩,⟨166154723932231861088522291479306871,2442537,[1729687,2096893],[7,5,0,3,0,3,29,3]⟩,⟨2658476118833899704822045881649492269,2113335,[1729687,2096893],[7,0,3,3,0,3]⟩,⟨83077441195088988324626026640788349,2162668,[1729687,2096893],[7,0,3,3,0,3]⟩,⟨41538689361540459110820077131165703,2113303,[1729687],[7,5,3,0,3,3]⟩,⟨1298085018822039811431656621180663,2162638,[1729687],[7,5,3,0,3,3]⟩,⟨20769364488017489183713986321283757,1876887,[1729687],[0]⟩,⟨649043128387962294104529636895997,1940317,[1729687],[0]⟩,⟨5070650462120746279846812683987,1477058,[],[]⟩,⟨158457946115560729761802269827,1563969,[],[]⟩,⟨166154931662417596041488178519214559,1856236,[1729687],[0]⟩,⟨5192345519550246296242999227343439,1920681,[1729687],[0]⟩,⟨83077545060280909555942898254392821,1671322,[],[]⟩,⟨2596175235685488735565719636025541,1743284,[1729687],[0]⟩,⟨1298086641715663766671877233900127,1671302,[],[]⟩,⟨40565238062234969829210638850767,1743264,[1729687],[0]⟩]]
private def s28 : Node := ⟨[37,191,283,15607,143743,262111],[],302235888388412042320447,79,499423⟩
private def x28 := cl0 s28 1149942 [499423,524221,524287,579583,1048573] [0,3,0,17,5,0,3,3,0,3,0,5,47,3,3,3] #[[],[⟨20282569797527059838276664440449,2279029,[1149943],[7,5,3,3,0,3,3,3,5,13,71]⟩,⟨39614439123911713115881995313,1771138,[1149943],[5,0,3,5]⟩,⟨5070656957865339359211430730521,1672966,[1149943],[0,3,3,5,13]⟩,⟨633831575297903426345971054441,1818111,[1149943],[0,3,3,3,5,223,13,71]⟩,⟨1237953701385178709429822617,1449798,[1149943],[5,0,5,223]⟩,⟨158458347215495384432060196289,1410480,[1149943],[0,3,5,223,13]⟩],[],[⟨10141294570274143642293438386731,2033492,[1149943],[3,0,3,3,3,5,13,71]⟩,⟨10141304244201615695041852182859,1835672,[1149943],[0,3,3,3,5,13,71]⟩,⟨19807257346057527333923947483,1462348,[1149943],[5,0,5]⟩,⟨316916089884263559798554918179,1658367,[1149943],[0,3,3,5,223,13]⟩,⟨316916392195102380452078072131,1524396,[1149943],[0,3,5,223,13]⟩,⟨618978031448130801145624147,1236133,[1149943],[5,0,5,223]⟩],[],[⟨41538631275477476757059731471338349,2916048,[1149943],[7,5,5,3,3,3,0,3,3,5,3,71]⟩,⟨19343021227446310212333013,1487114,[1149943],[0,3,5,13]⟩,⟨10384687532192462833320984654019621,1992477,[1149943],[5,0,3,5,71]⟩,⟨1298084826522560994882957390975541,2201827,[1149943],[7,5,5,3,0,5,3,5,223,71]⟩,⟨604470623693251138781917,1253783,[1149943],[0,3,5,223]⟩,⟨324522135173846153340235847158189,1630987,[1149943],[5,0,3,5,223]⟩],[],[⟨20769335444958300334386423676666831,2525817,[1149943],[7,5,3,3,3,3,0,3,3,5,3,71]⟩,⟨20769355257127579609114635384091759,2227637,[1149943],[7,5,5,3,13,0,3,5,71]⟩,⟨9671529063023381009278183,1263159,[1149943],[0,3,5]⟩,⟨649043032238131190030833410399079,1971804,[1149943],[5,0,3,5,223,71]⟩,⟨649043651369660858549670548692231,1785254,[1149943],[5,0,3,5,223]⟩,⟨302235888388412042320447,1090740,[],[]⟩]]
private def s27 : Node := ⟨[283,524221,1149943,16777183,33554167,63926143,115785727],[],182687704789536489919086774220448262424199690753,158,1757114431⟩
private def x27 := cl0 s27 274842779646 [2147483647,8182546303,10413883807,37681332223,41655535231] [0,3,7,3,31,3,223,37,3,5,3,86837,3,5,3,5,3,7,3,5,9241,3,5,3,17,3,3,1613,3,5,3,7,3,5,5,3,0,3,5,3,11,3,3,5,3,17,3,5,3,17,3,5,3,33773,3,5,13,3,5,3,0,3,5,3,37,3,73,3,17,3,31,3,5,3,11,3,5,41,3,617,439,3,17,11,3,43,3,10739,3,11,3,7,103,3,0,3,0,3,11,3,5,3,127,3,5,3] #[[⟨1645504557419639369316441862685648333201769080732595443798985671,334338908351,[274842779647],[3,11,5,79,3,0,3,7,3,41]⟩,⟨6427752177436740881922203174155549365374924021204948441822789,288686069106,[274842779647],[3,5,79,3,0]⟩]]
private def s26 : Node := ⟨[191,1149943,4194271,16777183,63926143,310339423,593492863],[],46768052429550148902506389273027070262262925183191,166,1757114431⟩
private def x26 := cl0 s26 820332299262 [2147483647,8182546303,37681332223,137437872127,781433172031] [0,3,7,3,31,3,223,3,7,11,3,5,3,11,3,5,3,7,3,5,3,9241,3,5,3,17,3,5,3,3,11,3,5,3,37,3,5,3,31,3,5,3,10837,3,5,3,7,5,3,0,3,5,3,11,3,5,17,3,5,3,33773,3,5,3,17,31,3,43,3,7,3,0,3,19,13,3,5,3,0,3,5,3,7,5,3,7,3,5,3,17,3,3,89,3,11,3,3,7,3,852211,3,0,3,31,3,11,3,73,3,23,3,5,3,7,3,5,3,19,3,7,3,433,3,11,3] #[[]]
private def s25 : Node := ⟨[37,191,283,143743,499423,524221,1048573,33554167],[],680564734175379152832528190837787300983,130,1757114431⟩
private def x25 := cl0 s25 9199372606470 [2147477503,2147483647,3204439087,4063327123,4966041727,5206946431,6104946751,7410286591,9461069311,28113830911,29641061563,32767361023,41835665863,102529240063,112455323647,224910647293,226714714111,237098867647,237128492437,274842779647,301450057477,334685326903,449821294591,574308482311,602900114953,635655159511,1149921576091,1405389809023,1640672812291,1813717712887,2424784715701,2810428462591,3793581882367,3794036771023,3995306090011,4823200919623,4861864581631,6562658198527,6562691249167,8388444422143,8773754222647,8796067856383] [0,3,7,3,31,3,223,3,7,3,13367,3,431,2399,5,7,67,10979,3089,3,62141,3,5,3,5701,3,31,3,7,5,3,0,7,3,13,3,7,3,107,3,5,3,13,3,0,3,5,3,13,3,5,3,7,7,3,5,3,23,17,3,5,3,439,7,3,0,3,73,5,3,47,3,5,0,3,5,3,7,3,5,3,97,3,5,3,5,3,0,3,5,3,48197,5,3,17,3,5,3,53,3,5,3,7,3,5,3,5843,3,233,3,47,3,17,3,1229,3,313,3,7,3,29,3,229,3,7,23,3,7,3,73,3,13,3,7,3,13,3,7,3,577,3,80177,3,7,3,17,3,7,3,13,3,337,3,7,3,53,3,5,3,109,3,5,3,41,3,5,3,29,3,5,3,941,3,5,3,7,97,3,5,3,168409,3,5,3,101749,3,5,9241,3,5,3,17,3,5,3,7,3,5,3,5,3,29,3,5,3,1511,3,5,3,11,3,3,5,3,17,3,5,3,79,3,5,3,17,3,0,3,5,3,7,3,5,3,13,3,5,3,0,3,37,3,73,3,17,3,0,3,1423,3,41,3,5,3,17,3,3,5,3,7,3,5,3,41,3,5,3,13,3,269,3,7,3,5,3,13,3,5,3,19,3,5,3,29,3,5,3,13,3,5,0,3,37,3,11,5,3,13,3,5,3,11,3,0,3,263,3,23,31,3,5,3,11,3,5,3,149,3,5,3,5,5,3,5,3,5,3,11,3,11,3,1237,3,349,23,3,31,13,3,2339,11,3,43,3,7,3,18289,3,0,73,3,701,3,821,3,13,3,11,3,368399,3,3,5,3,127,3,5,3,41,3,5,3,7,3,19,3,11,3,9679,3,1129,3,13,3,53,3,0,3,7,3,28351,3,13,3,7,3,47,5,3,7,3,5,3,17,3,5,3,3209,3,3,7,3,7,3,7,3,7,3,3,11,3,3,11,3,3,6397,3,3,7,3,59,3,0,3,0,3,11,3,293,3,13,3,2143,3,0,0,3,43,3,7,3,56957,3,11,3,7,3,3,19,3,5,3,0,3,5,3,11,3,5,3,0,3,7,3,34061,3,2237,3,7,3,59,3,733,3,0,3,0,3,0,3,2207,3,97,37,3,13,3,509,3,0,3,2083,3,19,3,3,41,3,5,3,59,3,5,3,3,7,3,83,3,129461,3,7,3,5,3,47,3,5,3,37,3,5,3,67,3,5,3,7,3,5,3,5,3,7,3,5,3,1439,3,5,3,73,7,13,29,3,0,3,2609,3,0,8501,3,5,23,3,5,3,47,3,5,3,7,149,3,5,3,7,254911,3,5,3,7,31,3,29,3,128467,7,3,23,3,491,0,3,139,3,4079,3,198571,3,0,3,7,3,367,3,25469,3,31,3,15601,3,1759,3,47,3,13,3,16451,3,1021,3,3,0,3,19,3,7,3,245899,3,971,3,7,5,3,13,3,5,3,31,3,5,3,642701,3,41,3,0,3,7,3,17,3,96323,3,7,3,11,3,401,3,523,3,46993,3,157,3,11,3,1051,5,3,13,3,80449,3,197033,3,11,3,29,3,43,7,3,5,3,5,3,29,3,5,3,0,3,5,11,3,661,3,7,3,269,3,0,3,5,3,0,3,5,3,40771,3,5,3,5,3,139,3,5,3,47,3,5,3,7,3,3,0,3,7,3,23,3,11,3,7,3,5861,3,5,3,0,3,3,0,3,5,3,344479,3,5,3,7,3,11,3,352853,3,0,3,61,3,0,3,3,23,3,5,3,11,3,5,3,7,3,0,3,5,3,19,3,5,3,1301,3,5,3,17,3,5,3,0,3,5,3,17,3,5,3,0,3,31,3,3169,3,3,0,3,3,0,3,7] #[[],[⟨11150372599270572413286883981375865579501443,33912051338386,[19292858875903],[3,3,5,5,5,17,3,0,13,3,7,3,5,3,3,13,3,17,3,11,3,479,3,41,3]⟩,⟨98079714615452142059408710570436888817442951179754950781,50075978723464,[19292858875903],[3,7,5,3,3,5,3,17,3,5,3,17,3,0,3,0,3,13,3,7,7,3,5,5,3,3,13,3,13,3,11,3,479,3,41,3]⟩,⟨11692013098652755315769856492002358284391991669111,38043631913274,[19292858875903],[3,7,3,5,17,3,5,3,3,5,17,3,0,5,3,3,0,13,3,3,17,7,3,5,3,3,13,3,13,3,11,17,3,3,479,3,41,3]⟩],[⟨11417981541651326310245559793970092307065227413,43827877256189,[19292858875903],[3,7,7,3,3,5,3,5,3,17,3,3,0,3,7,3,5]⟩,⟨178405961588301973734494446761038878066636397,43827771965514,[19292858875903],[3,7,7,3,3,5,3,5,3,17,3,0,3,0,3,13,3,7,7,3,5]⟩,⟨100433627766207689665904671747640134482395208287206696529771,309064518341888,[19292858875903,70359751589887],[3,7,3,2351,3,5,3,19,3,5,7,3,5,3,89,3,5,3,23,3,17,3,5,3,19,17,3,0,3,0,3,0,3,5,3,11,7,3,5,3,53,3]⟩,⟨11972621413018597087873640510462957758599319054388801,49880961099578,[19292858875903],[3,7,7,3,3,5,3,17,3,3,5,17,3,5,3,3,0,3,3,17,3,7,3,5]⟩]]
private def s24 : Node := ⟨[37,191,283,15607,131071,143743,262111],[],39614360126957554798983308737,96,499423⟩
private def x24 := cl s24 [s25,s26,s27] 1757114430 [499423,524221,524287,579583,1048573,1149943,4194271,4636663,9199543,16777183,19396213,21444607,33554167,47694991,55350271,63926143,67108351,109819651,115785727,147829207,310339423,310377607,400504843,442802167,536866807,593492863,620677663,1073733343,1186985983,1312175911,1361532511,1526239711] [0,3,7,3,47,3,31,3,7,3,233,3,5,5,29,1619,5,3,13,3,5,3,71,3,5,709,3,5,7,3,11,3,31,3,0,3,5,3,7,3,7,3,0,3,2017,3,7,3,0,17,3,5,3,0,19,3,5,3,7,3,5,3,13,3,5,3,5,3,19,3,5,3,5,3,23,3,5,3,163,5,3,13,3,5,3,0,3,7,3,0,3,229,3,7,3,5,3,0,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,5,3,0,3,5,3,7,3,5,3,0,0,3,5,3,0,3,5,3,7,3,5,17,3,41,3,1447,3,29,3,17,3,43,5,3,7,3,5,3,0,3,5,3,13,0,3,13,3,137,3,761,3,41,3,5197,3,3,0,3,5,3,23,3,5,3,11,3,5,3,13,3,0,3,71,3,0,3,11,3,8941,0,3,5,3,59,3,5,3,7,3,5,3,0,3,5,3,167,3,5,3,14401,3,5,3,13,3,11,3,53,3,0,17,3,11,5,3,7,13,3,88177,5,3,167,3,13,3,7,3,19,5,3,2459,3,5,11,3,13,3,19,3,191,3,5,3,7,3,5,3,11,3,5,3,17,3,3,3,97,3,3,7,3,3,13,3,3,7,3,11,3,0,3,5,3,7,3,47,3,1487,3,5,3,3,0,3,557,3,3,37,3,5,3,17,3,11,3,0,3,7,3,47,3,47,3,13,3,19,3,0,3,53,3,23,3,3,5,3,7,3,5,3,61,3,5,3,29,7,23,67,19,3,5953,3,6271,13,3,5,761,3,7,3,0,29,3,0,3,7,3539,3,7,3,61,3,73,3,67,3,7,3,151,3,5,3,0,3,31,3,0,3,7,3,0,3,5,3,0,3,5,191,3,61,3,6203,3,47,3,19,3,5,3,157,3,5,3,223,3,7,3,311,3,3637,3,7,3,347,3,13,3,1051,3,0,3,23,3,11,3,19,293,3,5,3,71,3,7,3,1129,3,0,3,7,3,3,5,3,3,17,3,5,3,29,3,5,3] #[[],[⟨11417981618929161642580576878859916107094530963,2659416750,[2147483647],[0,5,3,5,17,13,31,103,3]⟩,⟨356811925923845927289177036900123902237279947,2337743915,[2147483647],[0,5,3,17,3]⟩,⟨356811926166411066223763244891373658179086877,2386764834,[2147483647],[0,5,5,17,13,3,31,3,3,61,17]⟩,⟨11150372703085021647427979041111931443431013,2148026170,[2147483647],[0,5,3,17,3,3,61,17]⟩,⟨365375410221496264329537493369724843150194379791,29599349340,[2147483647,8182546303],[0,3,7,3,31,3,5,3,5,3,0,3,17,3,5,3,5,3,17,3,31,3,43,3,13,3,5,3,5,3,7,3,3,3,31,3,3,11,3,449,3,23,3,5,3,19,3,7,3]⟩,⟨1461501643132807222891690210281369058612781884819,20152026876,[2147483647,7410286591,8182546303,19864184671],[0,3,7,3,3,11,3,5,5,3,0,3,17,3,5,3,31,3,43,3,13,3,5,3,71,3,13,3,5,3,7,3,31,23,3,5,19,3,7,109,3,5,3,5,3,7,131,3,97,3,677,3,0,3,17,3,5,3,17,3,3,2683,3,5,61,3,0,3,3,3,0,3]⟩,⟨365375411130481539164139444271735474654470399799,3658315199,[2147483647],[0,1741,5,17,5,31,71,5,3,11,23,109]⟩,⟨1427247700846554177494859169109093049079980679,3155845592,[2147483647,3052479487],[0,3,17,3,5,31,89,3,0]⟩,⟨44601490723314163581845710845426221000360041,2734166555,[2147483647],[0,17,3,5,31,3,89,3,3,3,0,3,5,3,61,283]⟩],[],[],[],[⟨5575186317489576832257748332720394462038617,19981715968,[2147477503,2147483647,4730534623],[0,3,7,3,3,5,3,571,3,0,3,5,31,3,43,3,0,3,5,3,3,37,3,73,3,19,3,5]⟩,⟨696898293728922237351476777952601791809771,1776997061,[],[19]⟩,⟨22300745384883433206694381032052678366975739,1914711811,[],[3]⟩,⟨696898294400409564674025975707033657065781,1805870677,[],[3]⟩,⟨1393796580389355327223720041956233004008307,16274378136,[2147477503,2147483647,4965421303,8182546303],[0,3,7,3,0,3,17,3,7,5,3,0,31,3,43,0,3,5,31,3,5,5,3,619,73,3,701]⟩,⟨43556143207342495975603028157033132347453,12987706028,[2147477503,2147483647,4966041727,8182546303],[0,3,7,17,3,5,3,0,31,3,43,0,3,5,3,37,3,31,3,5,5,3,619,73,3,701,3,5,3,3,5,3,11,131,3,3,17,3,3,0,3,5,3,13,3,13,3,11]⟩,⟨348449146838974783277515709047261809528449,1791550437,[],[]⟩,⟨10889035775915848527304219434426168416213,22760689932,[2147483647,9461069311,20827765351],[0,3,7,3,3313,3,5,3,5,3,13,31,3,43,3,3,59,3,5,3,5,3,7,31,3,5,3,13,3,0,5,3,619,3,3,0,3,109,3,19,3,11,3,5,3,7,0,3,0,3,3,17,3,5,13,3,19,3,41,3,0,3,3,13,3,0,11,3,5,3]⟩,⟨89202981296144792313769472311616932032881789,2842996620,[2147483647],[0,5,17,31,13,3]⟩,⟨730750820190053456222214454035985172087745663377,30675581292,[2147483647,4965421303],[0,3,7,3,5,3,17,3,3,0,3,5,3,5,3,571,3,17,3,5,3,13,3,5,3,3,5,3,7]⟩,⟨22835963152206986468713371137751163673936459513,21208345772,[2147483647,4965421303],[0,3,7,3,3,0,3,5,3,5,3,571,3,5,3,17,17,3,5,3,13,3,5,3,3,5,3,7]⟩,⟨22835963167731155287841932346839317088795209983,19472657372,[2147483647,9461069311],[0,3,7,3,5,3,17,3,3,5,3,571,17,3,5,3,13,3,5,3,3,37,3,73,3,5,3,7,3,5,3,3,677,3,3,17,3,5,3,13,41,3,0,3]⟩,⟨713623849656217852621143076087326430137122327,3888678212,[2147483647],[0,3,5,3,17,13,3,3,3,0,3,3,5,41]⟩,⟨91343852810121543105646184867244480923449115459,3064329489,[2147483647],[0,1741,5,19,17,3,3]⟩,⟨2854495402974775225606969653310276444245362171,2600484105,[2147483647],[0,19,3,17,3,3]⟩,⟨45671926401720226612143139573895347259190614921,3107865199,[2147483647],[0,1741,5,5,17,31]⟩,⟨1427247701382995583310012878278283402863344049,2631770114,[2147483647],[0,5,3,17,31]⟩,⟨22835963154841673578306181275138434273754251833,22980768980,[2147483647,4730544127,19864184671],[0,3,7,3,3,11,3,5,3313,3,5,17,3,5,3,3,5,3,13,31,3,43,3,89,3,5,3,3,5,3,7,3,677,3,0,0,3,0,3,3,17,3,5,3,0,3,7]⟩,⟨748288846745041260668062072575336117623538205422569,1419967103,[],[]⟩],[],[⟨87112286284482703515228042852795290539219,17781925968,[2147483647,4965421303,6104946751],[0,3,7,3,3,0,3,3,5,3,31,3,43,3,3,59,3,5,3,5,3,7,31,3,5,13,3,5,3,619,3,0,3,3,19,3,5,3,7,3,31,3,23,3,5,3,13,3,3,0,3,3,37,3,13]⟩,⟨2722258950776030860353170651376256148701,3533445646,[2147483647],[0,3,31,3,3,3,31,5,3,3,3,5,3,23,3,3,3,3,3,0,3,13,5,41,3,61,17]⟩,⟨22300745379717785239764654706139507750963653,2215462798,[2147483647],[0,17,31,3,3]⟩,⟨11417981628939029265958861713885181736970884017,2354456300,[2147483647],[0,5,5,17,3,3]⟩,⟨356811926236654290811076229265993471926363673,2098780982,[],[5,3]⟩,⟨46768052545900263885292449701878535669153780062399,22254109344,[2147483647,8182546303],[0,3,7,3,1741,3,0,3,3,11,3,5,5,3,0,3,17,3,5,3,31,3,43,3,71,3,13,3,5,3,7,3,31,23,3,5,109,3,5]⟩,⟨182687705400541070698050329742825129415676155279,17915970112,[2147483647,3052479487,4965421303],[0,3,7,3,3,0,3,3,11,3,17,3,5,3,3,5,3,31,3,43,3,89,3,5,3,5,3,7,3,31,3,31,3,23,3,5,0,3,7]⟩,⟨5708990802964904672312813278412116290697513441,3552458999,[2147483647,3052479487],[0,3,17,3,31,3,89,5,3,23,3,0,3,3,0,3,5,3,61,283,3]⟩],[],[],[],[⟨696898291260033777885255724292496519559121,2929719880,[2147477503,2147483647],[0,3,19,31,0,3,3]⟩,⟨2787593179405775878691517343684037196430307,1507344474,[],[]⟩,⟨713623846440473064117239433078145285104276107,522005893716,[37681332223,274842779647],[7,3,31,3,223,3,3,5,3,7,3,5,3,0,3,13,3,7,3,17,3,5,3,79,5,3,0,3,5,3,5,3,0,3,5,3,3,73,3,17,3,0]⟩,⟨91343852730042602312707756579269005761298269001,3682652159,[2147483647],[0,5,3,19,3,17,13,3]⟩,⟨2854495400472308323497021444789147203784435569,3032586194,[2147483647],[0,3,19,3,17,13,3]⟩,⟨2854495402412829430270457462691735639856852679,3022245178,[2147483647],[0,5,19,17,13,3,3,3,3,3,5,41]⟩,⟨89202981408478326118079565747037406828120351,2613556474,[2147483647],[0,19,3,17,13,3,3,3,0,3,5,41]⟩,⟨1427247701102022685662307757400209212184718101,3059822113,[2147483647],[0,5,5,17,13,31,103,3,3,3,3]⟩,⟨44601490700976912134972770513285723437373469,2641610563,[2147483647],[0,5,3,17,13,31,103,3,0,3]⟩,⟨187072211631703773962000606730570381892530900677879,1639906866,[],[]⟩,⟨178405962447803957397563302104489162281717633,3735994189,[2147483647],[0,3313,17,3,5,31,89,3,3,0,3,3,3]⟩],[],[⟨11417981606213672929230579484616049213408514219,3536840657,[2147483647],[0,5,17,5,31,13,71,5,3,23,19,109,3,3,3,3,3,3,61]⟩],[],[],[],[⟨5575186337240684463382704267655525963033667,2371913248,[2147483647],[0,3,31,3,3,3]⟩,⟨348449144536077969395647852568889282443771,27564556044,[2147483647,8182546303],[0,3,7,3,5,3,59,3,17,3,7,5,3,0,3,31,3,43,3,3,37,3,73,31,3,5,3,5,3,619,3,3,5,3,127]⟩,⟨178405962660982110071320688488143009229325459,2993564085,[2147477503,2147483647],[0,3,5,31,0,3,3,31,5,73,3,3]⟩,⟨730750820830684981118954965812154080902213278043,21599542068,[2147483647],[0,3,7,3,1741,3,0,5,3,17,3,3,5,3,571,17,3,5,3,3,37,3,73,3,5,3,7]⟩,⟨22835963172226721640381490684824815634252288467,4108510163,[2147483647],[0,1741,3,5,3,17,3,3,5]⟩]] ⟨x25.1,x26.1,x27.1,trivial⟩
private def s23 : Node := ⟨[37,191,283,8191,15607,131071,143743],[],1237953476961704512052040097,91,499423⟩
private def x23 := cl0 s23 4636662 [499423,524287,579583,1048447,1048573,1149943,2096893,4194271] [0,3,7,3,5,5,3,5,3,0,3,5,3,0,3,5,5,3,7,3,0,3,5,3,13,3,0,0,3,5,3,3,0,3,7,0,3,5,5,5,3,7,3,47,3,13,3,5,3,223,3,7,11,3,5,3,13,3,3,71,3,3] #[[],[⟨10889080514502126658598206490337817189171,4864126,[4636663],[0,7,3]⟩],[],[⟨2787599294451604938844324508789284077731353,9073280,[4636663],[47,7,7,5,0,3,3,7,7]⟩,⟨87112498721009279309626025045000729173753,8187680,[4636663],[0,3,3,7,7]⟩,⟨348450214821392928801079477736633955931153,6506435,[4636663],[0,3,7]⟩,⟨10889071809345364801388915553243543213553,6038101,[4636663],[0,7]⟩,⟨2787600623525321435176165181558287937889433,7459753,[4636663],[0,3,7,7]⟩,⟨87112540254572822268750671216053125395833,6850550,[4636663],[0,3,7]⟩,⟨348450380955751962537732315160606206617233,5632758,[4636663],[0,7]⟩,⟨10889077001045322412830051343944112363633,5278329,[4636663],[0,7]⟩,⟨1361134816462532886045560059538266985053,5089518,[],[3,7]⟩,⟨42535473155778596067559202198365387453,4798390,[],[3]⟩,⟨174225221668391945528880649371960299200963,5362387,[4636663],[0,7]⟩,⟨5444539475226517478821925334302959531363,5040194,[4636663],[0,7]⟩],[],[],[],[⟨5575195930114263510724044374402032966479307,11578230,[4636663,9199543],[47,7,3,0,7,0,3,3,3,7,3,7]⟩,⟨174224914354844174974414199797115842764907,10173977,[4636663,9199543],[47,3,0,7,0,3,3,3,3,7,3,19,7]⟩,⟨696900097293878548608066930717149828035507,7701237,[4636663],[0,3,7,7]⟩,⟨21778133232784899984909878421310293281107,7053666,[4636663],[0,3,7]⟩,⟨1393800976460531215825578537440509512701107,6333226,[4636663],[0,3,7]⟩,⟨43556290899099816628318581341278382426707,5888644,[4636663],[0,7]⟩,⟨174225273565182046898338557395724100137307,4965795,[4636663],[0,7]⟩,⟨5444541097001594810877058982696862822907,4688263,[4636663],[0]⟩,⟨2722268334686035604106581038359950739607,5792482,[],[3,7,1051]⟩,⟨85070905741577826674970139811871265207,5418335,[],[3,7,1051]⟩,⟨87112652377856442896188947262489626230977,4754461,[4636663],[0]⟩],[],[⟨21778140259691807076632258999732963021209,6332996,[4636663],[0,3,7,7,3]⟩,⟨680567045376434866831749026077237068409,5888445,[4636663],[0,7,3]⟩,⟨2722269899767970607774777363224625310609,4965654,[4636663],[0,7,3]⟩,⟨85070954650399956400444283112658877809,4688138,[4636663],[0]⟩]]
private def s22 : Node := ⟨[37,191,283,1123,15607,131071,262111],[],309489341551055244702408157,89,499423⟩
private def x22 := cl0 s22 1048572 [499423,524221,524287,579583,635617] [0,17,5,0,3,3,13,0,3,5,0,0,5,83,47,3,3,3,3] #[[],[⟨20769324634862003957295266578242193,2724826,[1048573],[3,7,19,3,0,3,3,3,3,3,5,3,71]⟩,⟨10384678655355125202227208170902561,9780924,[1048573,1329631,2542471,4194271],[3,7,3,47,0,3,5,3,3,41,3,3,7,3,3,0,3,3,29,3,5,3,5,3,167,3,0,3,3,7,3,3,263,3,3,13,3,5,3,7,3,19,0,3,67,13,3,1051,71,3,7,3,17]⟩,⟨20282617880526594154167294714673,1752895,[1329631],[3,5,3,3,3,5,0]⟩,⟨649042694421945516649227659692537,2091025,[1048573],[3,19,0,5,3,5,223,71]⟩,⟨324521857772123909053367662128649,1964352,[1048573,1329631],[3,0,3,3,3,3,3,3,5,223,0,13,71]⟩,⟨633833077894647533181469352857,1466872,[1329631],[3,5,3,5,223,0]⟩],[],[⟨40565158379265012586620681324403,2152812,[1329631],[3,7,5,3,3,3,3,3,3,5,0,71]⟩,⟨10384682127134004015960100068653563,2114289,[1048573],[3,7,19,0,3,3,13,3,3,5,71]⟩,⟨5192349232544646669784262288011051,1982798,[1048573,1329631],[3,0,3,3,3,3,3,3,5,0,13,71]⟩,⟨1267663737603572625688822848427,1736874,[1329631],[3,5,3,3,3,5,223,0]⟩,⟨324521966265431108853795843946867,1711712,[1048573],[3,19,0,3,5,223]⟩,⟨162261238413778101079291465409059,1654391,[1048573,1329631],[3,0,3,3,3,3,5,223,0,13]⟩],[],[⟨21267785191189715654001597149527275661,12395748,[1048573,1329631,4194271,4636663],[3,7,3,47,5,3,0,3,0,3,5,3,3,41,3,3,7,3,3,0,3,3,29,3,5,3,7,3,3,263,3,5,3,7,3,19,0,3,67,3,71,3,7]⟩,⟨19807247036707002111362860549,1535386,[],[3,19,5]⟩,⟨9903639099471561701480796373,1500740,[1329631],[3,3,3,3,5,0,13]⟩,⟨664619617996964281204515864733246549,9460608,[1048573,1329631,4194271,4636663],[3,7,3,47,5,3,0,3,0,3,5,3,3,41,3,3,0,3,5,3,59,3,29,3,5,3,7,3,3,3,263,3,5,3,7,223,3,7,3,0,3,67,71,3,7]⟩,⟨618977709280281809111795341,1287922,[],[3,19,5,223]⟩,⟨309489341551055244702408157,1286049,[],[3,3,3,3,5,223]⟩],[],[⟨39614418505249994673328285039,1879421,[],[3,19,3,5,71]⟩,⟨19807240414801673896600923103,1784561,[1329631],[3,3,3,3,3,3,3,5,0,13]⟩,⟨10633912880727646469305908444071763151,9567776,[1048573,1329631,4194271,4636663],[3,7,3,47,5,3,0,3,0,3,5,3,3,7,3,13,3,137,3,0,3,3,29,3,5,3,7,3,3,263,3,5,3,7,0,3,67,71,3,7]⟩,⟨1237953057050709852903519751,1521557,[],[3,19,5,223]⟩,⟨618977502345325955160756727,1488982,[1329631],[3,3,3,3,5,223,0,13]⟩,⟨332310442910151071229113022601337959,1929815,[1048573,1329631],[3,5,0,3,3,3,5,223,0,71]⟩]]
private def s21 : Node := ⟨[37,191,283,1123,8191,15607,131071],[],9671578822119993092077117,84,499423⟩
private def x21 := cl0 s21 1048572 [499423,524287,579583,635617,1048447] [0,5,3,13,0,3,3,0,5,0,0,5,83,47,3,11,3,3,3] #[[],[⟨81130703667470903781810903173521,1370899,[1329631],[3,5,3,5,0]⟩,⟨633834226947336558621287588113,1278060,[],[3,5,3,5,3]⟩,⟨2535339566135757454748224983289,1189505,[],[3,5,3,223]⟩,⟨19807359252511561682987037817,1118977,[],[3]⟩],[],[⟨41538847366754028287715200951809051,1582439,[1048573],[3,19,0,3,5]⟩,⟨324522554579375252830782300866203,1460017,[1048573],[3,19,0,5,3]⟩,⟨20769456359381091091160998367402827,1544628,[1048573,1329631],[3,0,3,3,3,5,0,13]⟩,⟨162261532571212962722674334160331,1438655,[1048573,1329631],[3,0,3,3,3,5,3,0,13]⟩,⟨1298091579388474538590275460391059,1345580,[1048573],[3,19,0,5,223]⟩,⟨10141350136698369059754996004627,1256027,[1048573],[3,0,5,223,3]⟩,⟨649046810821409283632811667704643,1337759,[1048573,1329631],[3,0,3,3,3,5,223,0]⟩,⟨5070683045912824818265835440579,1257533,[1048573],[3,0,3,3,5,223,3]⟩],[],[⟨79229214851320037093643750373,1204623,[],[3]⟩,⟨618978831402219114398759269,1123916,[],[3]⟩,⟨39614669750310595325005194421,1211679,[],[3,3,3]⟩,⟨309489902612906600245045813,1138578,[],[3]⟩,⟨2475917921650688532407394157,1046816,[],[]⟩,⟨19343127212191736700995821,985330,[],[]⟩,⟨1237960908474574581541811389,1067762,[],[3]⟩,⟨9671578822119993092077117,1010585,[],[]⟩],[],[⟨42535773233707317731054292992135804527,1782095,[1048573,1329631],[3,5,0,3,3,3,5,0]⟩,⟨332311045343538242309879005709000431,1642505,[1048573,1329631],[3,5,0,3,3,5,3,0]⟩,⟨1329245575110617868677582631813639943,1512284,[1048573,1329631],[3,5,0,3,5,223,0]⟩,⟨10384740960421529140088225095961479,1410556,[1048573,1329631],[3,5,0,3,5,223,3,0]⟩]]
private def s20 : Node := ⟨[37,191,283,1123,8191,15607],[],73788853538311244227,67,16381⟩
private def x20 := cl s20 [s21,s22,s23,s24,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39] 499422 [83101,131071,143743,216211,262111] [3,0,3,11,5,11,7,3,3,5,3,7,3,0,3,0,3,3,5,3,5,3,131,3,3,3,0,3,5,3,47,0,3,491,3,211,3,11,3,7,3,11] #[[],[⟨147575931214343883577,66828352,[499423,524287,579583,1048447,47694991,55350271],[0,3,7,3,47,3,31,11,3,89,3,7,3,53,0,3,5,3,59,3,5,3,3,0,3,7,3,1531,3,0,3,5,3,167,3,5,5,11,3,13,5,3,41,3,5,3,7,3,5,3,11,3,113,3,11,3,0,3,7,3,5,3,47,3,13,3,19,3,0]⟩,⟨9444907545999530880607,3462448,[499423,524287,579583,1048447,1149943],[0,3,7,3,0,3,0,3,5,3,0,3,0,3,5,5,3,7,3,47,3,13,3,5,3,223,3,11,3,5,3,13,3,3,71]⟩,⟨2361234304697875538467,2959452,[499423,524221,524287,579583,635617,1329631,2542471],[0,3,7,0,3,13,0,3,5,5,3,29,0,3,5,0,3,0,5,3,83,3,47,3,3,5,3,223,3,3,0,3,3,13,3,3,71]⟩,⟨73788853538311244227,628914,[499423,524287,579583],[0,0,3,5,0,3,11]⟩],[⟨37779455449801205691209,4040692,[499423,524287,1048447,1149943,1729687],[0,3,7,3,0,3,3,0,3,0,3,5,3,3,0,3,3,5,3,223,3,11,3,5]⟩,⟨9444893535105033357029,3293996,[499423,524221,524287,1329631,1729687],[0,3,7,0,3,13,3,0,0,3,5,5,3,29,3,5,3,223,3,3,0,3]⟩,⟨295154049032834670149,672569,[499423,524287],[0,0,3,5,3,11,3]⟩]] ⟨x21.1,x22.1,x23.1,x24.1,x28.1,x29.1,x30.1,x31.1,x32.1,x33.1,x34.1,x35.1,x36.1,x37.1,x38.1,x39.1,trivial⟩
private def s19 : Node := ⟨[37,191,283,1123,1951,8191],[],9224197683939593611,64,16381⟩
private def x19 := cl0 s19 40857840 [16381,83101,131071,143743,216211,249727,262111,524221,524287,579583,635617,1048447,1048573,1149943,1329631,1729687,2096893,2542471,3459373,3995647,4194271,4636663,9199543,16777183,19396213,20339743,21444607,27675007,31744963,33548287,33554167,36959743] [3,7,3,0,3,0,3,7,3,47,3,31,5,5,5,5,3,5,3,13,7,3,0,2647,3,5,5,3,7,1949,3,7,3,5,3,7,3,0,3,5,3,11,3,53,3,5,3,0,3,5,5,3,7,3,5,0,3,5,3,29,19,3,5,3,0,3,5,3,0,3,5,3,0,3,5,3,0,3,17,3,41,3,1447,3,0,3,13,3,137,3,761,19,3,5,3,7,3,5,11,3,0,3,7,3,0,5,3,0,3,5,3,23,3,11,3,13,3,0,3,71,3,7,3,11,3,89,3,7,3,181,3,7,3,19,3,233,3,7,3,0,0,3,7,3,0,3,0,3,7,3,1531,3,3,149,3,0,3,967,3,0,3,19,3,11,3,5,3,0,3,5,3,29,3,5,3,13,5,5,3,5,3,7,3,3,11,3,5,3,0,3,5,3,167,3,5,5,3,1093,5,3,41,3,5,3,7,3,5,3,0,3,0,3,7,3,11,3,5,3,131,3,5,3,7,3,5,3,3,3,7,3,3,7,3,5,3,739,3,5,3,11,3,83,3,263,3,17,3,3,0,3,47,3,13,3,19,3,19,3,5,3,47,3,5,3,7,3,5,3,73,151,0,3,7,3,7,3,191,3,19,3,5,11,3,5,31,3,5,3,7,3,11,3,5,3,7,3,5,59,3,5,3,13,3,5,3,0,0,3,491,3,0,3,67,3,1061,43,3,211,3,11,3,13,3,1051,3,0,5,23,3,7,3,11,3,71,3,7,3,1129,3,3,0,3,17,3,5] #[[],[⟨649037178744118371327433815000221,508854460,[55350013,67108351,127860223],[3,7,3,397,3,5,0,3,5,3,3,0,3,0,3,11,53,3,19,3]⟩,⟨664614132044259930310823121831699041,79267115,[67108351],[3,3,3,3,0,53,3]⟩,⟨21267651843536915272176040687621792331,87006987,[],[3,397,3,3,3,53,3,3109]⟩,⟨83076765014250025667573396293479881,87004516,[63918661],[3,17,3,3,53,3,3,3109,0]⟩,⟨664614278568129484632582355543377131,37886536,[],[]⟩,⟨174224605469369503443874229132225827364441,82949660,[],[3,17,397,3,13,3,53]⟩,⟨1329228281156239261058271064241366341,83842025,[67108351],[3,3,7,3,0,53,3,11,3,113,5]⟩,⟨5444519545840053758854468742308521006671,58504602,[],[3]⟩,⟨680565017208131853899523525129072995471,43230874,[],[]⟩],[],[⟨316912694380115534385248740823,100100895,[55350013,67108351],[3,0,3,0,53,3,3]⟩,⟨5070603142157997545694416358233,95769196,[67108351],[3,397,3,3,0,53,3]⟩,⟨10384595936268764156975160088022753,74870947,[63918661],[3,3,3,3,53,3,3109,0]⟩,⟨324518700380276617037595140585153,35388727,[],[]⟩,⟨21778076332713546325827185842421597090033,71848557,[],[3,397,3,3,13,3,53]⟩,⟨85070610675106655547393634357992444683,71846872,[],[3,17,3,13,3,53,3]⟩,⟨680565047657887921517826357799017076433,34698807,[],[]⟩,⟨85070629430162349481572977051519463353,36104317,[],[]⟩],[],[],[],[⟨1361129701854387939971155197939430140107,93000882,[67108351],[3,397,3,3,3,0,53,3]⟩,⟨170141209677652093941341730811208062787,103834932,[],[3,17,397,3,3,53,3,3109]⟩,⟨2722259438663464170114816029971600957207,97359556,[67108351],[3,397,3,7,3,0,53,3,11,3,3,113]⟩,⟨11150375697512470520571302643275459695826117,64780748,[],[3,3]⟩,⟨43556155068635602972144759572211733428967,64779530,[],[3,3]⟩,⟨1393797113696254573497544984084112868323717,46564409,[],[]⟩,⟨5444519975404433805961563662102332406567,46563779,[],[]⟩],[],[⟨2475880514307337295523322379,79548814,[67108351],[3,3,3,0,53,3]⟩,⟨10633826651303555450189606738630445779,63366739,[],[13,53]⟩,⟨10633828995685587060540843467544689489,33829296,[],[]⟩,⟨41538394514613799710776497681712939,33828922,[],[]⟩,⟨89203002921622117509771405877208745366124109,72563738,[],[3,17,397,3,3,3]⟩,⟨11150376577260294633715942171111658076119309,50454258,[],[]⟩]]
private def s18 : Node := ⟨[37,61,191,281,283],[],8810302195757,44,563⟩
private def x18 := cl s18 [s19,s20] 16380 [1123,1951,4513,8191,15607] [3,23,3,0,5,47,3,0,5,3,13,3,31,3,5,0,3,5,3,7,3,5,3,17,3,0,3,37,3,7,3,5,3,3,0,3] #[[],[⟨9008528084276797,94912,[83101],[3,7,3,7,3,3,5,3,3,11,3,3,5,19,3,5,0,43,3,211,23,3]⟩,⟨1126138161877621,66174,[],[3,7,3,3,149,3,5,3,11,3,5,19,3,43,3,23,3]⟩,⟨576680069093041489,36814,[16381],[3,7,0,3,3,79,3,5,3,11,3]⟩,⟨70404110498479,23890,[],[3,3,3,3]⟩,⟨288403925535784321,26590,[16381],[3,0,3,3,3,3,19,43,5]⟩,⟨35209855394431,19345,[],[3,3,3,19,5]⟩],[⟨18463640110654906169,17486,[16381],[3,0]⟩]] ⟨x19.1,x20.1,trivial⟩
private def s17 : Node := ⟨[191,283,487,751,887],[],4506562973443499,53,3547⟩
private def x17 := cl0 s17 5421342 [3547,6007,8191,15583,16381,56767,131071,216211,262111,275641,372067,524221,524287,551281,573763,579583,908287,1048447,1048573,1102567,1729687,1816063,1816543,1994623,2096893,2664547,2709907,3399961,3459373,3633151,4194271,4636663] [3,0,3,7,3,0,3,0,3,7,3,7,7,5,5,5,5,0,7,3,5,3,0,3,11,3,5,3,0,5,3,7,331,3,41,0,3,5,17,3,41,13,3,5,0,3,79,3,0,3,13,3,11,3,0,3,11,3,13,3,0,7,3,5,3,0,3,181,3,7,3,19,3,233,3,5,3,7,3,5,3,0,3,0,3,7,3,0,3,0,3,7,41,3,5,3,19,3,5,3,7,41,3,5,3,13,3,5,3,0,3,0,3,23,3,0,3,13,3,0,3,0,0,3,7,3,97,3,29,3,7,3,37,3,0,3,5,3,0,3,5,3,23,3,5,3,7,1543,3,5,3,43,3,5,3,5,3,11,3,5,3,0,3,5,3,5,0,23,3,3,821,3,5,5,3,43,3,0,3,0,3,223,3,17,3,5,3,131,3,5,3,7,3,3,7,3,0,3,11,3,5,3,3,0,3,5,3,3,0,3,67,3,3,0,3,47,3,13] #[[],[],[⟨21267679358785188792430354795026157361,12181490,[],[47,5,7,3,3,5,3,5]⟩,⟨21778105365285912677341332253144362970883,11569622,[],[47,7,3,7,3,7,5,3]⟩,⟨10633849820641395760158742809913929659,7403367,[],[5,3,5]⟩,⟨10889063067282540462004319263422097106177,7172822,[],[7,3]⟩,⟨1361133393044995878140107333810557108731,6241567,[],[3]⟩,⟨1393800703399181227281673888555978680620993,6076898,[],[]⟩],[],[],[⟨44601498748390729248687993444740847772882589,384526556,[33554167,49209343,255311743],[47,3,31,3,7,3,7,3,0,3,229,3,5,3,7,3,5,3,3,7,3,5,3,0,3,11,3,5,3,7,7,3,5,3,13,3,3,1447,3,29,3,17,3,5,3,0,3,5]⟩,⟨696898785550724703116303978875308759510791,25184227,[],[47,3,3,7,3,11,3,5,7,3,3,1447,3,71,3,5,3]⟩,⟨43556187696079535053705451238910466247779,17527564,[],[47,3,7,3,3,7,3,5,7,3,3,1447,3,5,5,3]⟩,⟨1329231112644489175928747620041955727,7676369,[],[7,3,5]⟩,⟨22300770641908126821505877053064350175239391,15776754,[],[47,7,5,3,3,3,11,3,3,3,5]⟩,⟨348449725083549550124538457668277748518829,10788726,[],[47,3,3,3,3,3,3,3]⟩,⟨21778114617307952040250960032057521620001,9088023,[],[47,7,3,3,3,3,3,5]⟩,⟨664616190150844334710273203171297413,5456973,[],[]⟩,⟨42535425524394323760661387852577596193,5248888,[],[]⟩,⟨664616374397132772936461246737526867,4474582,[],[]⟩,⟨87112537272957781128187694465435647828301,6238635,[],[3]⟩],[],[],[⟨22300755820666842026568221847558347354197991,37790291,[33554167],[47,3,31,7,3,0,3,7,3,3,11,3,3,5,3,7,3,5,3,1447,3,3,5,3]⟩,⟨680565954925990681224891228952989637283,10032224,[],[47,3,7,3,7,3,5,3]⟩,⟨42535385463317700028319339968879414127,8545228,[],[47,7,7,3,7,5,3,5]⟩,⟨11150388544192876037799345708682965572535629,12587515,[],[47,7,3,3,3,3,3,3,5]⟩,⟨340283301983059716669563824124859287777,6550475,[],[3]⟩,⟨21267713014169206144681831207044127013,5882137,[],[]⟩,⟨21267718910049030469569807583790873267,4794247,[],[]⟩,⟨43556282365930595004718645563655920575393,5624197,[],[]⟩,⟨2722268497820227499358831319567689215717,5124297,[],[]⟩],[],[],[⟨174224742196119968184470248789120413642311,18411306,[],[47,3,7,3,3,11,3,5,7,3,3,1447,5,3,3,5]⟩,⟨170141497118416796095650796645764349487,9763972,[],[47,3,7,3,7,3,3,5]⟩,⟨87112454175128626962101211195502434553709,9319978,[],[47,7,3,3,3,3,5,3]⟩,⟨85070829689228491268228792102235946853,6435039,[],[3]⟩,⟨11150399180709675175976970012047144207035181,7550652,[],[3,3,3]⟩,⟨5575204907294707635031073350836003878484239,5393139,[],[]⟩],[],[],[⟨10889045835735411985888764426309441335069,19417247,[],[47,3,5,3,3,11,7,3,3,1447,3,71,5,3,3,5]⟩,⟨680565577220371497750193838732359988561,14525129,[],[47,7,5,3,7,3,5,3,5,5]⟩,⟨10633842753313700733286778585120601059,10188367,[],[47,3,7,3,3,5,3,5]⟩,⟨5444528110184233185334414136904629500511,9570976,[],[47,5,3,3,3,3,5,3]⟩,⟨340283113130070020342842965752000882459,8208285,[],[5,5,3,5]⟩,⟨5316926447282716812613642811761436321,6616686,[],[3]⟩,⟨696899913496891556087611430775867430096799,7714558,[],[5,3,3]⟩,⟨43556258192736973905765471592411282243931,6804081,[],[3]⟩,⟨680566893253725396328331126448862581089,5672937,[],[]⟩,⟨348450289057170824793796458813251158787381,5476244,[],[]⟩,⟨21778149865670286988251711425690470700489,5001189,[],[]⟩],[],[],[⟨348449383666072603134680088342206337159869,26140346,[],[47,3,7,3,5,3,3,11,7,3,3,1447,5,3,3,5,3]⟩,⟨5444524491714445811895964752644452811111,14801655,[],[47,3,11,3,5,7,3,3,5,3,5]⟩,⟨340282886975637699325582852827798433859,11777786,[],[47,7,3,7,3,5,3,5]⟩,⟨174224857987125557190269079479130526811711,10960465,[],[47,7,5,3,3,3,5,3]⟩,⟨2722264842016236972896974909967834600909,8295868,[],[3,3,5,3]⟩,⟨170141605747807889833432538469451299521,7252288,[],[3,3]⟩,⟨332308178511245858070616054716463553,4507537,[],[]⟩,⟨22300791914935575709677518927693603176137599,8592577,[],[47,7,5,3,3,7,137,3]⟩,⟨348450057474778772041786865095038264899981,6864151,[],[3]⟩,⟨21778135391766264633545374049650931989889,6133840,[],[]⟩,⟨11150406591344454017125843757224052239002581,5904533,[],[]⟩,⟨174225194891799939591685376354419126555439,5033567,[],[]⟩],[],[],[⟨1393797168196886007927190205114459141633789,42286915,[],[47,3,31,5,3,7,3,7,3,3,11,3,7,3,5,3,1447,3,3,71,3,3,5,3]⟩,⟨87112350210615995505164915946470902744241,24394062,[],[47,3,7,3,5,3,3,7,7,3,3,1447,3,5,5,3]⟩,⟨1361131190023925668852639040094269950979,14225044,[],[47,3,3,5,7,3,3,3,5,5]⟩,⟨696899248714625280679669199062768581672191,13049727,[],[47,5,3,3,3,3,3,3,5]⟩,⟨43556216643832359249586245580257540664379,10641067,[],[47,7,5,3,3,3,3,5]⟩,⟨680566244051748344794061609839185740801,8111584,[],[3,3,3,5]⟩,⟨1329232364553432148193011078021710593,4868128,[],[]⟩,⟨83077048722994007575214044178584517,4445798,[],[]⟩,⟨174225024182735823403171816152851650810079,6933270,[],[5,3]⟩,⟨2722267438824017172531934465197674589101,5762460,[],[]⟩,⟨170141768048344825956853783304268763169,5238824,[],[]⟩,⟨87112595168571016652706813903591007443701,5070636,[],[]⟩],[],[],[⟨87112398556911012677715216438933392112323,13922497,[],[47,3,3,7,3,7,3,3,3,5]⟩,⟨5444526609702826206993929721282561999887,11214310,[],[47,7,3,7,3,7,3,5]⟩,⟨43556240817002921211743271742758082985537,8012299,[],[3,3,7,3]⟩,⟨2722265901011437108895829314489378024453,7034640,[],[7,3]⟩,⟨10633859964424440492793521674406597851,5317205,[],[]⟩,⟨10889073454517189997673908405431911584353,5197230,[],[]⟩],[],[],[⟨2722261593124442637792710747116695057041,18436868,[],[47,3,5,3,3,7,7,3,3,1447,3,71,3,5,5,3]⟩,⟨2787596089201224603877084012241774286213923,17070488,[],[47,3,7,3,3,7,3,11,7,3,3,1447,7,3,3,5]⟩,⟨1361132094641417104236354492699669647579,9326523,[],[47,5,3,3,3,3,3,5]⟩,⟨1393799373833812661486520009123068317795937,8963580,[],[47,7,3,3,3,3,7,3]⟩,⟨5444533303798292268019194066136980353279,6350108,[],[3]⟩,⟨340283437731050060273817831151322837051,5720065,[],[]⟩,⟨5316931519175705309216019239451578369,4898885,[],[]⟩]]
private def s16 : Node := ⟨[37,191,283,487,751],[1],563955456654147,50,3547⟩
private def x16 := cl0 s16 7102 [4583,5843,6007,6143,6791] [3,0,0,5,5,0,3,0,3,0,5,53] #[[],[⟨36079269297901009,10009,[8191],[0,3,3,5,3]⟩,⟨4510659437776537,8946,[8191],[0,3]⟩,⟨18040483317715277,9684,[8191],[0,5,3]⟩,⟨2255435820143861,8686,[8191],[0]⟩,⟨36081828527605661,9527,[8191],[0,3,3]⟩,⟨4510979394744773,8559,[8191],[0,3]⟩],[],[⟨9236804647115017799,11004,[8191],[0,3,5,3]⟩,⟨4510892713876779,9898,[7103,8191],[0,3,5,89,3,0]⟩,⟨1154792790075475007,9875,[8191],[0,3,5,3]⟩,⟨563955456654147,8975,[7103,8191],[0,3,0]⟩]]
private def s15 : Node := ⟨[37,47,191,283,487],[1],35294149750659,46,563⟩
private def x15 := cl s15 [s16,s17] 3546 [563,751,887,1697,2251] [3,23,13,5,37,3,3,19,3,3,0,11,7,3,23,5,3,31,0,5,7,3,5,5,29,0,3,31,0,7,5,3,7,3,0,5,3] #[[],[⟨563454830416549,62504,[8191,15583,36037],[3,0,3,7,7,3,11,3,5,3,0,3,5,3,5,3,11,3,17,3,5,5,3,19,3,0,43,3,3,23,3]⟩,⟨140926285883837,10452,[8191,9007],[3,0,3,0,5,3,3,5,3,5,3]⟩,⟨1127246654819891,46880,[6007,8191,15583,36037],[3,0,3,7,11,3,19,0,3,7,5,3,0,3,3,17,3,5,3,19,3,0,3,23]⟩,⟨282035232692203,7049,[3547],[3,0,5,3,3,3]⟩,⟨70546728064627,5551,[],[3,5,5]⟩,⟨35294149750659,5146,[4583],[3,5,3,0,13,5,53]⟩]] ⟨x16.1,x17.1,trivial⟩
private def s14 : Node := ⟨[37,47,191,283,383,487],[],4505886451500799,53,563⟩
private def x14 := cl0 s14 72072 [8191,15583,16381,27823,36037] [23,3,0,3,7,3,5,181,3,5,3,0,3,7,5,3,0,3,5,3,11,3,127,3,31,3,5,3,11,5,3,17,3,5,31,3,53,3,17,3,7,3,3,83,13,3,5,3,5,3,19,3,0,3,11,43,3,3,23,3,3,5,3,0,3] #[[⟨37787410957191321234047,71306,[],[]⟩]]
private def s13 : Node := ⟨[37,47,71,191,487],[1],8854716015183,44,563⟩
private def x13 := cl0 s13 3546 [563,751,887,2251,3407] [3,23,13,5,37,3,19,3,3,0,11,7,3,23,7,3,5,5,29,3,5,3,23,13,0,0,3,31,0,7,5,3,7,3,0,5,3] #[[⟨141361459221113,3173,[],[]⟩,⟨1130621806058263,3354,[],[]⟩]]
private def s12 : Node := ⟨[37,47,71,191,383,487],[],1130452077938363,51,563⟩
private def x12 := cl0 s12 6672 [751,1531,3061,6007,6121] [3,23,3,0,0,3,19,3,0,7,3,5,3,0,3,11,7,3,5,3,3,5,3,7,0,3,31,3,3,7,3,5,3,3] #[[],[⟨2309061690714279461,11480,[8191],[0,3,3,3,7]⟩,⟨1154719463368144001,10277,[8191],[0,3,3,3]⟩,⟨288680760733548173,10257,[8191],[0,3,3,3]⟩,⟨144363961543112393,9286,[8191],[0,3,3]⟩,⟨577548349695076271,8498,[8191],[0,3]⟩,⟨72205561947894503,7809,[],[3]⟩]]
private def s11 : Node := ⟨[191,283,1531,4513,6007,16381],[],9444772309259489979421,74,249727⟩
private def x11 := cl0 s11 55350270 [524287,579583,1048573,1169683,3135487,3399961,3447931,4636663,6799921,13599841,16777183,33548287,49209343,54219181,54399391,55166911,55275223] [3,0,3,7,3,47,3,31,5,83,3,0,3,11,5,3,13,7,3,41,3,0,3,41,3,23,3,5,3,5,3,17,3,5,5,3,7,3,5,5,3,0,3,5,3,0,3,5,3,0,3,3,19,3,233,3,7,3,0,3,5,3,7,3,5,3,0,3,239,3,5,3,13,3,5,0,3,11,3,0,3,563,3,23,41,3911,3,5,3,0,3,0,3,5,3,167,3,5,5,3,1093,0,3,17,3,0,13,3,7,3,113,5,3,7,3,5,3,3,5,3,7,3,5,3,11,3,7,3,5,3,7,3,13,3,3,0,3,47,3,0,3,0,3,5,3,13,3,3,47,3,13,3,19,3] #[[],[⟨2722259224295305843507961904124274810227,150750978,[100335583],[3,7,67,397,3,3,19,0,7,3,3]⟩,⟨42535301660974370919709377243781004987,117422640,[100335583],[3,13,3,0,7,3,3]⟩,⟨85070605829841220351191187628316605203,96536716,[],[3,397,7,5]⟩,⟨1329228256133778239551995723418538843,81689055,[],[3,7,5,3]⟩,⟨42535304786684751541296408817639398361,76283108,[],[3,397,3,3,241]⟩,⟨170141220760772926840918606726801147507,72982237,[],[3,3,3]⟩,⟨5192298100534629807153232330832293,66889521,[],[]⟩,⟨1329228353812233456077320625862739129,59402323,[],[]⟩,⟨5316913465687496851804304308117423123,57381365,[],[]⟩,⟨162259325313135075042272991779077,53546602,[],[]⟩,⟨158456326376657966470704997019,1645531023,[],[7,3,233,3,7,3,37,7,3,5,3,13,3,5,3,1381,3,7,3,401,3,5,3,5,3,0,3]⟩],[],[⟨1298074452554443341479891088424451,87294584,[],[3,3,7,3,5]⟩,⟨40564829060183192623843207711139,65872850,[],[]⟩,⟨43556152004432534714769890665973443600429,86740743,[],[3,397,3,3,3,5]⟩,⟨1361129831268331538614233490067505303181,67385525,[],[3,397,5]⟩],[],[⟨713623907817982920317933611877752890088040801,185763964,[100335583],[3,7,13,5,397,3,3,19,0,7,3]⟩,⟨1361129637251861193502920165179003778697,144486685,[100335583],[3,7,397,3,3,19,0,7,3,3,3,3,241,3]⟩,⟨5444518600656525836886304067168106574339,134262841,[100335583],[3,7,5,3,19,0,7,3,1381,3,3,3,3]⟩,⟨22300748448542691067071775969216729023316289,109787894,[100335583],[3,5,397,0,7,5]⟩,⟨42535303699427165428073682252926749033,97728516,[],[3,397,7,5,3,241]⟩,⟨170141216411742541131226243432128331171,92941536,[],[3,7,5,3,3]⟩,⟨340282438281391334860774864934291123957,76296028,[],[3,397,3,3,5]⟩,⟨1361129766037836704390325224159229777959,72994063,[],[3,3,3]⟩,⟨2596149098149798600025570338601023,69863829,[],[3,3,3]⟩,⟨10633826830120158955180441890143577173,59410157,[],[]⟩,⟨42535307723989140026349503417753153351,57388675,[],[]⟩,⟨81129664152895242223417733246047,56737805,[],[]⟩],[],[⟨87112295205051272526638431375717851196649,150302275,[100335583],[3,7,13,397,3,3,19,0,7,3,3]⟩,⟨348449184125746218211620476961147676259363,138004101,[100335583],[3,7,13,5,3,19,0,7,3,1381]⟩,⟨664614100500056477124192219584781211,116590332,[100335583],[3,3,0,7,3,3,3,3,3,3,241,3]⟩,⟨2722259387417465525599481347415772066761,96352516,[],[3,397,7,5]⟩,⟨10889037652968028512743519874852007738307,91145586,[],[3,7,5,3]⟩,⟨20769191878569430292440117404062779,84115500,[],[3,7,5,3,3,241]⟩,⟨348449209731565135919000107570408124564689,84466747,[],[3,397,3,3]⟩,⟨10633826192924156901845509505673689911,76411478,[],[3,397,3,3,5]⟩,⟨166153539269753816531805426085946591,66801035,[],[]⟩,⟨10889038453149917385747345629940769222321,64249700,[],[]⟩,⟨332307088335963638806221321076437079,59480136,[],[]⟩,⟨5192298411665499458878804113081599,53489882,[],[]⟩],[],[⟨649037224760850526809458193295757,77368972,[],[3,3,3]⟩],[],[],[],[⟨11150373761776663036369996655553563067121153,172649264,[100335583],[3,7,5,397,3,3,19,0,7,3,3,401,3,3]⟩,⟨348449200824751171477912378767651930587617,109848288,[100335583],[3,5,397,0,7,5,3,3]⟩,⟨2787593677753507027533165902169170031738893,84482589,[],[3,397,3,3]⟩,⟨5316913194525402138200112389846425621,79004099,[],[3,397,3,3,3,5,241,5]⟩,⟨21267652979855852287261211846652885127,75846091,[],[3,3,3,3,3,5]⟩,⟨87112307622105149532211751600406793466477,64258865,[],[]⟩,⟨166153547232460867288061549101265269,62621542,[],[]⟩,⟨664614195234663961651447622371771303,60620868,[],[]⟩],[],[⟨324518562491784925473740118318779,2351222216,[294294943,593492863,2147483647],[3,7,3,233,3,0,3,5,3,0,3,17,3,7,3,61,5,3,7,3,5,3,3,1381,3,7,3,0,3,5,3,53,3,17,3,5,3,3,67,3,11,3,241,3,2027,3,31,3,5,3,0,3,5]⟩,⟨21778074382871810498914033770731427487673,120157723,[],[3,5,397,3,17,7,3]⟩,⟨680564865029648476209870395021349407897,83003453,[],[3,397,7,5]⟩,⟨162259297235043900709852386563633,111322604,[],[3,397,163,3,3,3]⟩,⟨324518636242366912606750164741917,55013856,[],[]⟩],[],[⟨2658456009909302327262646075446875171,9277322592,[593492863,2147483647,3210739711],[3,233,3,0,3,7,3,7,3,5,3,607,5,3,0,3,5,3,3,7,3,61,3,23,7,3,5,3,59,3,3,7,3,0,3,11,67,3,11,3,0,3,241,3,5,2027,3,31,3,79,3]⟩,⟨664614147213694325342480475188273759,62312626,[],[]⟩],[],[⟨1329228176484283833106111318037184601,117696323,[100335583],[3,67,3,0,7,3,3,3]⟩,⟨41538382991019154884804188200114489,81821417,[],[3,7,5,3]⟩,⟨20769192409456939336365414807669643,66791130,[],[]⟩,⟨649037301481240942168003665053227,53483531,[],[]⟩,⟨1329228196688878568921610266967067439,92627317,[],[3,397,3]⟩],[],[⟨2658456399588813158244697574214386177,104248344,[],[3,397,3,7,3,3,5]⟩,⟨10633825699232366999325801260682893099,98179933,[],[3,3,7,3]⟩,⟨83076767438921068232768144514614753,75087616,[],[3,397,7,5,5]⟩,⟨332307072908094284778054001411300811,71887225,[],[3,5,3]⟩,⟨79228174839664813214698322579,89992570,[],[3,3,3,3,3]⟩]]
private def s10 : Node := ⟨[7246663,15990781,16777183,49217527,55350271],[],1361129496707856287607425290432069431581,131,63963007⟩
private def x10 := cl0 s10 86055495663616 [98435053,442802167,2147483647,1813717680127,7254870720511] [3,7,3,233,3,0,3,7,3,31,3,223,3,7,3,13367,3,431,3,7,3,17,3,7,89,3,5,3,4547,9241,3,5,3,17,3,5,3,7,3,5,3,17,3,5,1619,3,5,3,571,3,5,3,199,3,5,3,37,3,5,3,83,5,3,103,3,5,3,281,3,5,3,13,3,5,3,373,3,5,3,11,7,3,0,3,19,3,7,3,246839,3,13,3,7,3,0,3,0,3,7,3,0,3,5,3,7,3,5,3,13,3,5,3,11,3,5,3,7,3,5,3,3,19,3,5,3,17,3,5,3,33773,3,5,3,17,3,5,3,47,3,5,3,3,43,3,7,3,47,3,71,3,7,3,48121,3,223,3,7,3,23,3,281,3,3,5,3,7,3,5,3,11,3,5,3,71,3,5,3,7,3,5,3,41] #[[]]
private def s9 : Node := ⟨[1566847,3448693,4636663,6152191],[],39614081536565387413703409251,96,63963007⟩
private def x9 := cl0 s9 12599687166 [196870111,441432703,593492863,2147483647,3531461623] [3,233,3,0,3,7,5,9241,3,5,3,11,3,5,3,0,3,7,3,7607,3,89,3,0,3,13,3,1123,3,5,3,0,3,5,3,17,3,0,3,5,3,11,5,3,71,3,5,3] #[[⟨162259276876180070450705723969771,41457267169,[],[3,31,5,3,7,3,5,11,3]⟩]]
private def s8 : Node := ⟨[12241,579583,7995391,42458461],[],618970020809851170018935021,90,63963007⟩
private def x8 := cl0 s8 151934205822 [1186985983,1604452351,2147483647,6417809407,16374560767] [233,3,0,3,7,3,31,3,223,2389,3,5,131,3,5,3,9241,3,5,3,17,3,89,3,11,3,263,3,5,3,7,3,5,3,3,41,3,13,3,17,3,23,11,3,101,3,0,3,53,3,3,0,3,5,3,17,3,5,3,0,3,0,3,13,3,29,5,3,269,3] #[[]]
private def s7 : Node := ⟨[283,524287,1566847,3448693,49217527],[],10141205009058569374733046126449,104,63963007⟩
private def x7 := cl0 s7 7995229114470 [98435053,441432703,1951960237,2147483647,3531461623] [3,7,3,233,3,0,3,7,3,31,3,223,3,7,3,13367,3,5,3,53,3,5,3,7,3,5,3,29,9241,3,5,3,17,3,5,3,7,3,5,739,3,5,3,5843,3,5,3,631,3,5,5,3,0,3,5,3,11,3,5,3,89,3,5,3,5,3,103,3,5,3,281,3,5,3,13,3,5,3,373,3,0,3,5,3,7,3,5,3,13,3,5,3,11,3,5,3,7,5,3,0,3,5,3,11,3,5,3,47,3,5,3,1163,3,5,3,5,3,71,3,5,3,11,3,5,3,7,3,5,3,17,3,5,3,7,3,5,3,59,3,5,3,20897,3,5,3,7,3,5,59,3,21101,3,19,3,14401,3,5,3,31,3,5,3,11,3,5,3,149,3,5,3,37,3,23,3,31,17,3,547,23,3,7,3,17,13,3,367,3,7,3,43,3,521,3,37,3,8713,3,17,3,59,0,3,233,3,7,3,3671,3,131,3,7,3,97,3,41,3,22751,3,137,3,109,3,19,3,79,3,17,3,11,3,9257,3,109,3,17,3,53,3,11,3,71] #[[]]
private def s6 : Node := ⟨[283,391711,3448693,49217527],[],4835703341855157599330351,83,63963007⟩
private def x6 := cl0 s6 3531461622 [98435053,441432703,802224127,1951960237,2147483647] [7,3,233,3,0,17,3,5,3,5,3,103,3,5,0,3,5,3,7,3,5,3,0,3,5,3,13,3,0,3,44699,14401,3,5,3,31,0,5,3,7,3] #[[],[⟨2658455992155019276736886443552010593,63600780816,[51342344191],[7,3,31,3,5,3,3,5,3,11,3,281,3,5,3,37,3,0,3,5,3,11,13,3,11,3,5]⟩,⟨85070591792049808194035184604310863913,16514501745,[],[3,7,0,3,739,3,5,5,3,3,281]⟩,⟨19807040662329183681595725173,7039771024,[],[3,5,3,3,3,3]⟩,⟨41538374950240835149419179955104009,6081588996,[],[3,0,739]⟩,⟨9671406585458663061503189,4066231692,[],[3,3,5]⟩],[],[⟨1237940040134340206566837919,69992846204,[3531461623,51342344191],[3,7,3,31,3,0,3,5,3,11,3,281,3,5,3,37,3,0,3,5,3,11,13,5,3,11,3,5]⟩,⟨39614081304363854927196651479,8387183384,[],[3,739,3,5,3]⟩,⟨42535295917815970887086074674123745931,11299985797,[],[3,7,0,3,5,3,3,11,3,5,3,233]⟩,⟨19342813161007896210265847,4100327111,[],[739]⟩,⟨20769187485760586919061053615850283,5632728308,[],[3,0,3,3,3,5]⟩]]
private def s5 : Node := ⟨[283,12241,1048573,1724347,6152191],[],9903520465462120808432459291,94,63963007⟩
private def x5 := cl0 s5 6417809406 [100278271,196870111,1604452351,2147477503,2147483647] [3,7,3,233,3,0,3,9241,5,89,3,7,3,7607,3,89,331,3,191,3,7,3,3,0,3,13,3,1123,3,3,5,3,241,3,5,3,13,3,5,3,0,3,0,3,47,3,0,3,3,14401,3,5,3,31,3,5,11,3,12401,11,3,73,3,5,3,18973,3,5,3] #[[⟨2596148429821547424140792238900341,65590820283,[51342474751],[7,3,31,3,7,3,0,3,0,3,59,3,5,5,3,7,5,3,11,5,3,0,3,19,701,3,821]⟩]]
private def s4 : Node := ⟨[37,12241,573763,579583,7995391],[],309485017694050134411424991,89,63963007⟩
private def x4 := cl0 s4 16374560766 [73441663,100278271,169833847,255852511,511705021,1023410041,1186985983,1604452351,2147483647,2744905087,5489810173,6417809407] [3,7,3,233,3,0,3,7,131,5,0,3,9241,3,89,3,11,5,3,7,41,3,31,3,0,3,3833,3,7,0,3,13,3,14303,3,19,3,5,3,79,3,331,3,191,3,7,3,74713,5,3,7,3,5,3,3797,619,3,0,3,11,3,101,3,7,3,5,3,0,3,5,3,0,3,5,3,101,3,5,3,0,3,47,3,0,3,0,3,5,5,61,3,5,3,29,3,5,3,11,7,3,1187,3,3917,3,5,3,11,3,7,3,61,3,0,3,7,3,0,3,7,3,601,3,19,3,107,3,5,3,157,3,5] #[[⟨1427247693478744718869954958685141151944157787,29550221458,[16374560767],[3,5,3,3,3,0,7,0,3]⟩,⟨178405961737651780630880498398494649531309181,16717335087,[16374560767],[0]⟩]]
private def s3 : Node := ⟨[37,61,191,283,751,12241],[],288231419191723627,59,249727⟩
private def x3 := cl s3 [s4,s5,s6,s7,s8,s9,s10] 63963006 [391711,499711,524287,573763,579583,783421,905833,1048573,1277461,1566847,1724347,2209663,2554921,3448693,4636663,5109847,5863807,6152191,6267367,7246663,7995391,15990781,16777183,21444607,27204223,27589567,31981567,42458461,49217527,54240223,55350271,60964741] [0,3,7,3,47,3,31,6803,5,19,5,467,0,3,5,3,41,449,3,5,19,3,0,67,3,5,11,3,5,5,3,13,5,3,163,3,11,3,13,3,5,3,7,3,0,3,5,3,7,79,3,5,3,7,0,3,29,3,23,5,3,7,3,5,5,3,0,3,5,3,29,3,0,3,7,3,5,3,0,3,5,3,5,3,7,3,5,3,0,3,5,3,0,3,53,3,317,3,7,3,0,3,577,3,113,3,53,0,3,0,3,13,3,1307,3,29,3,7,3,0,3,89,3,131,3,3,0,3,5,3,167,3,5,5,3,7,3,5,3,43,3,5,3,0,3,3,5,3,7,3,5,3,11,3,11,3,5,3,0,3,5,3,13,3,5,3,47,3,13,3,19,3,0,0,3,991,3,0,3,0,0,7,7,3,31,3,11,3,11,3,23,3,0,3,2381,3,5,3,0,3,5,3,229,5,3,3,43,3,5,3,67,3,5,3,113,3,7,3,29,47,3,5,3,7,3,5,3,7,3539,0,73,7,977,3,0,3,5,3,47,3,5,3,139,3,5,3,17,3,5,11,3,13,3,1051,3,0,3,683,3,83,11,3,71,3,7,3,1129,3,3,41,3,3,17,3,5,5,3,11,3,5,3,109,3,3853,11,3,5,3,0,0,3,0,3,7,3,3,0,3,47,3,0,3] #[[],[⟨41538378980372799544963024676335087,161624234,[98435053],[3,7,0,3,43,3,5,3,3,0,3,3]⟩,⟨680564790913747351754102548230318084191,166945767,[98435053],[3,7,7,0,3,19,619,3,3]⟩,⟨20769190789009108318511863981499557,99052147,[98435053],[3,0,619,5,3]⟩,⟨41538376596873814071068645901347443,384482168,[],[3,7,3,13,3,5,3,5,3,3,5,3,13,3,7,3,3,5,3,7,3]⟩,⟨1237940164413509998818157873,138507325,[],[3,7,5,3,3,13,3,3,3]⟩,⟨154742526737087776746417281,85076286,[],[3,3]⟩,⟨1267650651888402458337824933417,343535613,[196870111],[3,7,3,3,0,5,3,3,5,5,3,7,3,0,3,17]⟩,⟨154742536369269134559006137,68864978,[],[3,5]⟩,⟨1237940186899983987654636767,117408186,[73441663,100278271],[3,13,7,0,0,61,3,3,3]⟩,⟨1298074299393097935486261991204261,214407396,[98435053],[3,7,0,3,3,43,3,3,5,3,5]⟩,⟨649037190284757242032483575887671,109518505,[98435053],[3,0,619,3,3]⟩,⟨4835704098582213385067411,70755729,[],[3]⟩],[],[⟨10633826705407440863866631696161156679,54350717,[],[]⟩,⟨2596148562935795261769065701437649,19888444160,[115785727,217633783,310377607,2147477503,2147483647,3204439087,4966041727,7410286591],[3,7,3,233,3,0,3,7,3,13,3,5,3,7,3,5,3,11,3,0,3,5,3,7,3,5,3,5,3,71,3,5,3,11,3,13,3,5,3,0,3,5,3,3,5,3,17,3,5,3,7,3,3,3,31,3,7,3,37,3,7,3,0,3,43,61,3,5,3,29,3,5,3,7,7,3,19,3,131,3,7,3,7,3,41,3,107,3,7,3,29,3,0,3,7,3,0,3,19,0,3,7,3,61,3,0,3,3]⟩,⟨2475880284733863866963823137,168130590,[],[3,7,3,3,3,13,7,3,0,5]⟩,⟨2475880315486966110098800877,125405369,[100278271],[3,17,13,7,0]⟩,⟨2361183669704593548779,55133094,[],[]⟩,⟨590295847818254430917,157582211,[73441663],[3,7,17,3,0,3]⟩],[],[⟨309485075777835475748557123,65691657,[63963007],[0]⟩,⟨1237940157257353184706869209,146909151,[],[3,7,3,19,5,3,13,7,3,3,7]⟩,⟨38685630851149899265103857,2409755760,[84917071,93820927,103716103,115785727,310377607,327030271,487990483,511703623,867843583,1574961151,1765732351,2046820351,2147477503,2147483647],[3,7,3,233,3,0,3,5,3,71,3,3,13,3,5,3,0,7,3,19,3,0,7,5,3,0,3,5,3,31,97,3,11,3,73,5,3,29,3,5,3,5,3,17,3,3,31,3,3,7,3,3,7,3,5,3,41,3,53,3,23,3,3,17,3,0,3,3,11,3,29,3,0,19,3,5,3,5,3,0,3,5,0,3,11,3,53,3,5,3,7,3,5,0,3,5,3,19,3,47,3,5,3,3,5,3,0,3,5,3,11,3,7,3,61,3,5,3,29,7,3,41,3,107,29,3,0,3,7,3,7,3,5,3,23,3,11,3,19,3,53,3,11,3,0,3,7,3,61,0,3,7,3,11,3,29,3,5,3,17,5,3,89,3,5,3,3,5,3,0,3,41,3,0,3,7,7,3,17,3,31,3,0,3,0,3,0,3,5]⟩],[],[⟨2722259419013904654718749611006972547167,78800613,[],[3,13,3]⟩,⟨649037256108359550437255255333813,61068821,[],[]⟩,⟨83076770948972684550229565785990309,62662754,[],[]⟩,⟨316912664796542317139108644547,258011186,[217633783],[3,7,3,5,3,0,3,5,3,13]⟩,⟨316912690572638605285629767893,109507937,[],[3,3,3,3,5,3]⟩,⟨2596149004668278613866049785263927,63166549,[],[]⟩,⟨618970188759127116108691453,51240335,[],[]⟩],[],[⟨10141207045624781268104936516441,54235915,[],[]⟩,⟨20769191540266366409885848583293849,80929564,[],[3,3,3,3]⟩,⟨10384596419544601579891790450399539,61481993,[],[]⟩,⟨633825367890728850681387244523,112220190,[],[3,3,3,5,3]⟩,⟨9671409122048567197849921,45244040,[],[]⟩],[],[⟨2475880555917828872545155931,72614521,[63963007],[3,0]⟩,⟨309485015053875014279173111,828048815,[],[3,7,3,233,3,5,3,5,3,967,3,5,3,7,3,7,3,19,3,19,3,5,3,17,3,7,3,3,7,3,5]⟩,⟨2596148910834749225641801640842549,75474566,[],[3,3,3]⟩,⟨1298074536593800918538839976795239,56445020,[],[]⟩],[],[⟨9903522684417503608697347363,58498504,[],[]⟩,⟨162259320401738462331367622877629,52134471,[],[]⟩,⟨20769188891709009101312109943953953,227987056,[],[3,7,7,3,13,3,3,5,3,13,7,3,61,3,7,29,3,3,7]⟩,⟨316912695260561943788584217311,112172789,[100278271],[3,3,5,3,0,3,3,61,29]⟩],[],[⟨1208925940751483292316579,119758034,[98435053],[3,0,3,3,3]⟩,⟨316912739065281680286311048249,42725861,[],[]⟩,⟨21267651752995223076840856162475359643,77935368,[],[3,3,3]⟩,⟨649037274319033919218728310717561,62182402,[],[]⟩,⟨10633826541494891940022547353612686473,57810141,[],[]⟩,⟨19807043927179345718360017547,72055895,[],[3,5]⟩,⟨20282414138976700984246115849683,62609362,[],[]⟩],[],[⟨340282434290584593809818987615745046311,70713659,[],[3,13,3]⟩,⟨10384596579615453030294703400324797,58043979,[],[]⟩,⟨5316913147133279902204145382669568019,63949479,[],[]⟩,⟨324518632177092962710604835843391,57862177,[],[]⟩,⟨39614089275349712964146697827,59286129,[],[]⟩],[],[],[],[⟨316912711870917976358325432761,61522652,[],[]⟩,⟨38685632220140051470524601,90379875,[],[3,5,5,3]⟩,⟨166153509393852164369108448413954839,267969606,[196870111],[3,7,3,19,3,43,3,3,5,3,0,3,0,3,5,3,53]⟩,⟨83076759892216712262352312027342429,130885461,[],[3,3,619,3,3,3,3,3,3]⟩,⟨20282414111457686447186123571079,71990372,[],[3,3,3]⟩,⟨39614085275879369987719448099,157717154,[93820927],[3,7,7,3,3,13,7,3,11,5,0,61,3,7,29,3,3,5,3,3]⟩,⟨2535301510572327729029727134167,130805382,[98435053,100278271,115785727],[3,0,5,3,0,3,3,61,29,3,0]⟩],[],[⟨9444734469461694592853,62809031,[],[]⟩,⟨5192297943369947568167742570944861,67007577,[],[3]⟩,⟨20282411393497008694920815813179,815899340,[84917071,115785727,310377607],[3,7,3,233,13,3,5,3,3,5,3,71,3,13,3,5,7,3,19,3,3,0,3,5,11,5,3,29,3,5,3,17,3,3,7,3,7,3,5,3,53,3,3,17,3,0,61,3,5,3,7,3,41,29,3,0,3,3,7,3,23,3,11,3,3,53,3,0,3,7,0,3,7,3,3,29,3,5]⟩,⟨2535301473068941782998581450621,130200278,[98435053],[3,0,3,3,5,3]⟩,⟨4951761409463301014794835941,55356908,[],[]⟩,⟨158456368873526964666080585813,43368151,[],[]⟩],[],[⟨664614156895267013615316823739463227,58518453,[],[]⟩,⟨79228168288605203689212207769,878126684,[93820927,511703623],[3,7,3,233,3,5,3,7,3,5,3,71,3,13,3,5,7,3,19,3,3,5,3,17,3,3,7,3,7,3,5,3,11,3,29,19,3,5,5,3,0,0,3,11,3,3,47,3,5,3,5,3,0]⟩,⟨2361183596816848381661,93017003,[73441663],[3,7,0,3,5,5,61,3,3,5]⟩,⟨162259322418978882170848772845501,49827643,[],[]⟩,⟨4951761260028424954195822091,53877815,[],[]⟩],[],[⟨42535299307426750334715558818471395709,172992639,[98435053],[3,7,7,0,3,43,3,5,3]⟩,⟨21267650983707804689804191961429327999,97585239,[],[3,619,5]⟩,⟨2658456511910458185498542052734662981,81745116,[],[3,13,3,3]⟩,⟨633825456869491366714084531159,64694480,[],[3]⟩,⟨1267650705457094601516931863011,144559277,[],[3,7,7,5,3,3,13]⟩,⟨10141205493860295360636021656437,205158682,[196870111],[3,7,3,19,3,0,3,5,3,19,3,5]⟩,⟨1237940324981633667718972357,60662906,[],[]⟩,⟨20282415102473491558466649784487,51639029,[],[]⟩],[],[⟨5070603551931584506644438817423,70485094,[],[3,3,3]⟩,⟨81129642302493115239770373359389,1168568080,[98435053,654060031],[3,7,3,233,3,0,3,5,3,3,19,3,5,3,3,5,3,71,3,19,3,0,3,5,3,17,3,3,11]⟩,⟨162259317523008768349861767030239,55822527,[],[]⟩],[],[⟨151115745664299808229707,99568530,[],[3,3,3]⟩,⟨2535301643455173289678627282817,68676543,[63963007],[3,0]⟩,⟨1329228048143608111946627311431314383,1624765472,[98435053],[3,7,3,233,3,0,3,5,3,7,3,19,3,5,3,3,43,3,7,3,3,5,3,7,3,0,3,5,3,3,5,3,17,3,3,53,3,23]⟩,⟨664614065634128252133842398702860613,156976129,[98435053],[3,7,0,3,19,619,3,3,3,0,3,3]⟩,⟨81129658299299600371770592051861,57120080,[],[]⟩,⟨4951760868668084172882543833,97430872,[],[3,3,3]⟩],[],[⟨5316912521457185091166487266273462997,138276711,[],[3,7,7,3,43,3,3,5,3]⟩,⟨2658456426977899613736609349498154567,85479332,[],[3,619,5]⟩,⟨332307070740610629516197775031559773,74057511,[],[3,13,3]⟩,⟨170141210567038592048822592289437600371,87874528,[],[3,3,3]⟩,⟨5192298089055339558388804823908417,67513520,[],[3,3,5]⟩,⟨85070610603497431146097724369287452881,63104540,[],[]⟩,⟨649037278526356870823098947508517,53072534,[],[]⟩,⟨1208926034572407249243851,78736229,[],[3,3,19,3]⟩,⟨162259309815034600366448275334251,68866874,[],[3,3]⟩,⟨81129659981044034588335444189561,52665874,[],[]⟩],[],[⟨170141190545404751480337754576099763573,336203014,[196870111],[3,7,3,7,3,3,19,3,3,43,3,3,5,3,0]⟩,⟨5192297478043517180481774627695671,134101042,[],[3,3,43,3,3,5,3,3,3]⟩,⟨85070600592679884825083225134404433703,134385983,[],[3,7,7,3,19,619,3,3,3]⟩,⟨2596148901374600457174002728341181,87985068,[],[3,619,5,3]⟩,⟨166153528946229315047346517617248353,90199374,[],[3,3,3,3]⟩,⟨83076769668405898965517626739950283,66688663,[],[619]⟩,⟨20769191674900692836378723236429253,68565209,[],[3,3,3]⟩,⟨10384596486861769002886532956460183,52489266,[],[]⟩,⟨162259290720915794505830446254013,163524241,[],[3,7,3,43,3,3,3,5,3]⟩,⟨81129650433984034622809617460543,94498666,[],[3,619,3]⟩,⟨19807045543840846565699710093,56415696,[],[]⟩],[],[⟨604462930013351217060983,358979612,[196870111],[3,7,3,3,0,5,3,3,13,3,0,3,5]⟩,⟨73786990755005292263,61233311,[],[]⟩,⟨85070611914797795893895243158879092863,59004923,[],[]⟩,⟨4951760566925426479819234867,193341341,[115785727],[3,7,3,3,3,13,3,3,11,19,5,3,47,61,3,7,29,3,0,5,3,17]⟩,⟨4722367082410468902791,94519678,[],[3,17,7,3,5]⟩]] ⟨x4.1,x5.1,x6.1,x7.1,x8.1,x9.1,x10.1,trivial⟩
private def s2 : Node := ⟨[37,47,61,191,283,383],[],564392348134597,50,563⟩
private def x2 := cl s2 [s3,s11] 249726 [751,1531,1951,3061,4513,6007,6121,8191,11467,12241,15607,16381,24481,27823,31231,48991,72223,91621,97927,98047,131071,183487,195967,216211] [3,23,3,0,3,7,3,0,157,7,23,5,13,3,7,3,5,3,103,11,3,151,181,3,7,7,3,5,3,0,3,0,3,17,3,5,3,0,3,7,3,0,3,23,3,13,41,3,5,3,19,5,3,79,3,5,0,3,47,3,7,3,47,3,0,3,149,3,0,3,37,3,0,3,0,19,3,0,3,7,3,97,3,3,0,3,11,3,127,3,0,3,5,3,31,3,5,3,11,3,5,3,7,3,5,3,17,3,5,3,131,5,3,0,3,0,3,37,3,0,3,11,7,7,0,3,3,113,3,5,3,7,3,29,3,5,0,3,31,3,53,3,17,3,11,3,3,3,59,7,3,17,3,83,3,5,13,3,5,3,3,0,3,7,3,0,3,7,3,5,3,19,3,5,3,7,59,277,3,7,3,5,3,11,3,5,43,3,211,3,3,23,3,7,3,0,3,5,3,0,3,3,5,3,0,3,5,3,3] #[[],[⟨147579537022469664209,369979,[249727],[3,0,47,3]⟩,⟨316919391190689040031574689009,846231,[524287],[3,0,11,11,3,13,3,3,19,13,3,29,3,47,3,3,3]⟩,⟨604483175107833581655817,536914,[524287],[3,0,13,3,3,19,13,29,3,5,3,3,3,47,3,3,11,11]⟩],[],[⟨316927815548412431832620744459,334369,[262111],[3,11,0,3]⟩,⟨604499243491928816811667,266200,[262111],[3,0]⟩],[⟨77374774495493711213745743,351501,[249727],[3,11,0,47,3]⟩,⟨147582478890180309559,276947,[249727],[3,0]⟩,⟨1153001945052994259,172005,[],[]⟩,⟨19807776849978342884517512461,484285,[262111],[3,11,349,0,3,3,3,3,3]⟩,⟨18890610384791177089097,231089,[],[]⟩],[⟨1180645414543875472163,307268,[],[3,13,47]⟩,⟨79232320343730601948322005357,343013,[262111],[3,11,0,3,3]⟩],[⟨75558986122155446860031,942472,[524287],[3,0,11,3,11,3,3,239,13,3,29,3]⟩,⟨144119094976953703,516438,[],[3,3,13,29,3,5,3,3,3]⟩,⟨18447977041628708891,179549,[],[]⟩,⟨37781454227643536830747,239659,[],[]⟩,⟨619005661393252698581296801,312615,[262111],[3,11,0,3,3]⟩],[⟨590327185231620352433,263415,[249727],[3,0]⟩,⟨4951978381999844413249396363,408459,[],[3,11,3,3,13,29,3,3,3]⟩,⟨154751467097374089150324517,345345,[],[3,11,3,3,3,3,3,47,11,5]⟩,⟨79230740948895852097097587307,491653,[262111],[3,11,11,349,0,3,3]⟩,⟨151122497348599941135091,357165,[262111],[3,0,3,3]⟩],[⟨151124076562540093767277,325813,[249727],[3,11,0,3,3,47,3]⟩,⟨295162268619732352199,287695,[],[3,13]⟩],[⟨604501495579765723943203,250664,[],[]⟩,⟨18890933297198001176077,231734,[],[]⟩],[⟨18889833897724298805913,3285496,[524287,573763,579583,2338603],[3,0,3,7,11,3,13,3,3,239,3,5,13,3,661,3,29,3,7,3,3,0,3,5,13,5,5,3,43,3,5,3,7,3,3,0,3,0,3,5,3,47,3]⟩,⟨2417994798823316503052261,236464,[],[]⟩,⟨4612015591395241693,195916,[],[]⟩,⟨75563383699710969461099,219027,[],[]⟩],[⟨2417985790513633311965429,252342,[],[]⟩],[⟨9671949212789181618924857,249528,[],[]⟩,⟨18448005177791988241,204800,[],[]⟩,⟨302252597832618181381463,228732,[],[]⟩,⟨9671848160734274995574767,394231,[],[3,11,13,3,29,3,3,3,47,11]⟩,⟨1237992498758856379586182469,377586,[],[3,11,3,3,47]⟩,⟨2361312236521235348797,292889,[],[3,3,3]⟩],[⟨4835871740610974352549097,2066836,[249727,524287,573763,579583],[3,0,3,11,3,13,349,3,29,0,3,967,3,29,3,7,3,0,3,5,5,3,43,3,5,3,3,739,3,0,3,3,47,3,47,3,5,3,5,3,3,139,3,11,3,13,11,3,71]⟩,⟨4611954668845319669,240341,[],[]⟩],[⟨604493510400224894335499,316070,[249727],[3,11,0,47,3]⟩,⟨1152993999912567187,254472,[249727],[0]⟩],[],[⟨154748375129680302011876573,421787,[],[3,11,13,3,13,47]⟩,⟨295162718790163779349,318803,[],[3,13,3,47]⟩],[⟨19343397497072121357537839,2118440,[249727,524287,1729687],[3,0,3,7,11,3,0,11,3,13,3,349,3,29,0,3,967,3,29,3,7,47,3,5,3,5,3,3,139,3]⟩,⟨36895054898573859607,376782,[249727],[3,0,3,3,47,3,11]⟩,⟨79230214244558855381209590007,3089308,[524287,573763,579583,2338603],[3,0,3,7,11,3,13,3,13,3,97,3,3,19,3,233,13,3,661,29,3,7,3,3,0,3,5,5,5,3,43,3,5,3,3,0,3,0,3,5,3,47,3,47,3,5,3,107,31,3,3,5,3,3,139,3,11,3,13,3,11,3,71]⟩],[⟨19807821914612849618579269181,405647,[],[3,11,3,3,13,29]⟩,⟨37780885031775483617653,309496,[],[3,3,3,3,3]⟩,⟨619003005431527374785503379,337785,[],[3,11,3,3,47,5]⟩,⟨1180669004565266833627,274633,[],[3,3,3]⟩,⟨604487193573680311412117,348499,[262111],[3,0,3]⟩],[⟨38687272714545556723052779,422945,[],[3,11,13,3,13,3,3,47,11]⟩,⟨2417921517274523273886479,553634,[524287],[3,0,11,13,3,3,19,13,29,47,3,3]⟩],[⟨2417998486658373690736111,263458,[],[3,11]⟩,⟨75563498946152187253249,241366,[],[]⟩,⟨151122841167099126569411,297416,[],[3,3,3]⟩,⟨309499556153074838402171587,382984,[],[3,11,3,3,3,47,11]⟩,⟨4722654175458548227949,262652,[],[3,3,3]⟩],[⟨73791679416416916167,188281,[],[]⟩,⟨2306021910511235753,180460,[],[]⟩,⟨38687213710256939135075129,389924,[],[3,11,13,29,47]⟩,⟨73790908444539791377,300258,[],[3,13,3,3]⟩,⟨9445205260956705751739,279981,[],[3,3]⟩],[⟨19343783090614823354207689,358967,[249727],[3,11,0,3,3,47,3,11]⟩,⟨576473713652565761,533718,[524287],[3,0,11,3,13,29]⟩,⟨151125117940041010521389,225309,[],[]⟩,⟨288251819453910757,188197,[],[]⟩,⟨2476011193744964372245032887,302149,[262111],[3,11,0,3]⟩,⟨4722674438993009121631,245370,[],[]⟩]] ⟨x3.1,x11.1,trivial⟩
private def s1 : Node := ⟨[37,47,61,191,283],[1],4420827792177,43,563⟩
private def x1 := cl0 s1 2250 [563,751,887,1697,1951] [3,23,13,5,3,19,3,5,3,0,7,3,5,3,0,17,7,0,3,0,7,3,7,0,5] #[[],[⟨564573272606501,4871,[2251],[3,47,0,3,31,3,5,3,5]⟩,⟨17651957780111,4136,[2251],[3,0,31,5,3,3]⟩,⟨2259295884871131,4824,[4583],[3,37,47,3,5,31,3,5,5,29,0,3,5,53]⟩,⟨70639184509041,4181,[2927],[3,37,3,31,5,5,29,3,0,3,53]⟩,⟨282621491692171,3453,[],[3,5,31,3]⟩,⟨8836448484481,3067,[],[5,31,3]⟩],[⟨18054013061988227,6382,[3547,6007],[3,47,0,3,0,31,3,5,3]⟩,⟨564477087022697,5176,[3547],[3,0,3,31,3,5,3]⟩,⟨141394016762907,3447,[],[37,31,5,5,29,31,5,3]⟩,⟨4420827792177,3106,[2927],[37,31,5,29,0,31,5,3]⟩],[⟨4515930643847243,5129,[],[3,47,3,3,5,3,5]⟩,⟨141195166209473,4321,[],[3,3,3,5,3,3]⟩],[⟨1129878314132419,3978,[3547],[47,0,31,5,31]⟩,⟨35326795060009,3474,[],[31,5,31]⟩]]
private def x0 := cl ⟨[37,47,61,71,191],[1],1109112272949,41,192⟩ [s1,s2,s12,s13,s14,s15,s18,s40] 562 [281,283,383,443,487] [3,7,0,3,3,0,5,3,0,5,3,0,5,13,0] #[[⟨1109112272949,7400,[563,751,887,1951,2927,3407,4513,4583,6143,6673,7103],[3,23,3,13,5,37,0,7,3,5,3,5,29,0,3,5,3,7,23,13,0,5,3,0,3,17,7,0,5,0,3,31,3,0,7,5,13,0,3,3,7,3,5,0,5,53,0,3,0,3,5]⟩],[⟨17646632626003,18156,[1123,8191,15583],[3,23,3,0,3,7,3,5,3,0,0,3,5,3,7,7,3,5,3,17,3,5,3,7,3,3,7,3,5,3,3,3,7]⟩,⟨2210358501409,10924,[1123,1951,4513,8191],[3,23,3,0,0,3,5,3,7,3,5,3,3,5,3,7,3,3,0,3,37,3,3,7,3,5,3,3,7,0,3]⟩,⟨140858633689567,65120,[8191,15583,28351,41641],[23,3,0,3,7,3,5,3,0,3,5,7,3,19,3,0,3,31,3,5,3,11,3,5,3,17,3,5,3,31,3,53,3,17,3,0,3,83,13,3]⟩],[⟨141596666846489,42208,[751,1531,1951,4513,6673,8191,11467,27823,31231],[3,23,3,0,3,7,3,0,3,11,3,127,7,3,5,3,17,3,3,5,3,7,3,5,3,37,3,0,3,37,3,0,3,3,17,3,0,3,31,3,53,3,7,13,3,0,3,5,3,0,3,3,7,3,5,3,19,3,3,3,23,3,7,3,11,0,3,5,3,3,5,3,0]⟩,⟨35339091844379,12796,[751,6673,8191],[3,23,3,0,7,3,5,3,3,7,3,19,7,3,5,3,17,3,5,3,7,3,0,3,31,3,53,0]⟩,⟨4426457089337,8732,[751,1951,6673,8191],[3,23,3,0,3,7,3,19,7,3,5,3,3,5,3,7,3,0,3,37,3,0,3,31,3,0,3]⟩]] ⟨x1.1,x2.1,x12.1,x13.1,x14.1,x15.1,x18.1,x40.1,trivial⟩
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,47,61,71,191],[1],1109112272949,41,192⟩ U) : False := x0.1 ha U r
end OMA.FortySeven191

namespace OMA.FortySeven281
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
private def s15 : Node := ⟨[37,283,1123,3061,8191,15583],[],1180734805213411121273,71,16381⟩
private def x15 := cl0 s15 524220 [16381,83101,131071,143743,262111] [3,7,3,0,3,5,11,7,3,181,3,7,3,19,5,3,7,3,5,0,3,7,3,0,47,3,7,3,13,3,5,3,0,3,3,11,3,5,3,19,3,5,3,47,7,3,0,3,491,43,3,211,3,11] #[[]]
private def s14 : Node := ⟨[72073,143743,391711,579583,16777183,67108351],[],680564737143802863681677747335263915767,130,85335541⟩
private def x14 := cl0 s14 51342344190 [536866807,802224127,1186985983,2147483647,37787009023] [3,233,3,0,3,7,3,31,9241,3,5,3,5,3,7,3,5,17,3,5,3,5059,3,29,3,5,3,59,3,3,0,3,7,3,761,3,11,3,5,3,17,3,5,3,33773,5,3,0,3,5,3,17,3,3,0,3,44699,3,37,3,11,3,5,3,19,3,5,3,3,5,3,7,3,5,3,0,11,3] #[[]]
private def s13 : Node := ⟨[487,24481,83101,4636663,67108351],[],79228163213101351093323744227,97,85335541⟩
private def x13 := cl0 s13 10892214270 [200548351,536866807,593492863,802193407,2147483647] [7,3,233,3,0,3,7,9241,3,103,3,5,5,3,11,3,29,3,5,3,23,3,29,3,2879,31,3,0,3,7,3,761,5,3,0,3,5,3,17,19,3,7,3,13,3,0,3,0,3,7,3,101,3,3,5,3,19,3,5,3,857,3,3,5,3,7,3,5,3,3,271,3,5,3,7] #[[⟨664613998082959459376665080279884669,195370532068,[10892214271],[3,31,3,223,5,3,37,3,59,3,5,3,3,461,3,3259,0,3,7,3,23,7,3,5,3,53,181,3,5,3]⟩]]
private def s12 : Node := ⟨[487,24481,83101,579583,4194271],[],618970020245404269578394347,90,85335541⟩
private def x12 := cl0 s12 137437872126 [1186985983,2147483647,4085219953,10892214271,32681759623] [3,0,3,7,3,31,3,5,3,17,3,7,5,3,0,3,5,9241,3,5,3,17,5,3,7,3,5,3,3,31,3,43,3,7,3,0,3,5,3,17,3,5,3,13,3,0,3,7,3,5,3,7,3,22147,3,11,3,5,3,7,101,3,7,3,23,3,3,5,3,7,3,5,3,0,3,5,3,7,3,3,9631,3,7,3,349,3,7,3,5,3,181,3,5,5,3,7,3,5,3,11] #[[⟨166153499479670663346854499617950937,1419210128184,[137437872127,151934205823,261456134143],[223,3,7,3,3,461,3,1063,0,3,5,3,0,3,19,3,7,3,233,2029,3,7,0,3,5,7,5,3,61,3,5,3]⟩]]
private def s11 : Node := ⟨[283,1123,1048573,9225343,50138623,67108351],[],2658456007293286242877913470503405011,122,85335541⟩
private def x11 := cl0 s11 10413965310 [536866807,588775423,1180843903,2147477503,2147483647] [3,233,3,0,3,7,9241,3,5,3,5,3,7,5,3,2447,3,29,3,5,3,3,0,3,7,3,761,3,11,3,5,3,163,5,3,0,3,5,3,3,5,3,0,3,5,3,0,3,5,3,733,67,3,107,3,5,3,31,3,5,43,11,3,73,3,701,3,7,3,29,3] #[[],[⟨6277101738997460917969067920270557830680524234473661850739,31291805783,[],[3,5,29,3,5,59,3,5,3,13]⟩,⟨2923003277704335840266851596784502932552726551437,15371435085,[],[3]⟩,⟨3064991084922105741443746084431907381052629047315682649,17292842337,[],[3,5,59,3,3]⟩,⟨1427247694856186134880377081833912275213068967,10620260580,[],[]⟩,⟨49039857377447163816502776959159646683092337127333209459,12657493979,[],[3]⟩]]
private def s10 : Node := ⟨[37,283,487,1123,12241],[],18015523991342627,55,16381⟩
private def x10 := cl s10 [s11,s12,s13,s14] 85335540 [24481,36037,72073,83101,97927,131071,143743,275641,391711,524287,551281,579583,635617,783421,905833,1048573,1102567,1149943,1153183,1329631,1566847,2542471,4194271,4636663,6267367,7246663,9199543,9225343,11922733,12534271,16777183,17500831,20339743,20396941,21333607,21444607,28985503,33554167,47035657,50138623,67108351,70003327] [3,7,3,0,3,0,3,7,3,47,3,31,3,17,5,19,107,3,23,3,5,3,79,3,5,3,89,3,5,3,5,3,7,5,3,23,5,3,41,449,3,5,5,3,13,3,7,3,0,3,1949,3,7,3,12329,79,3,5,3,7,11,3,53,3,7,3,5,3,13,3,5,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,7,3,5,3,5,3,0,3,5,3,29,3,0,3,7,3,19,3,5,3,0,3,5,5,3,0,3,5,3,7,331,3,41,3,157,3,19,0,3,5,3,0,3,5,0,3,577,3,113,3,53,0,3,79,3,7,3,53,3,5,3,0,3,5,3,23,3,5,11,3,13,3,0,3,71,3,0,7,3,5,3,13,3,5,3,0,7,3,11,3,89,3,7,3,53,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,0,3,5,3,7,3,5,11,3,151,3,7,3,37,3,0,3,7,0,3,0,3,0,3,0,3,13,3,1307,3,3,5,3,0,3,5,3,29,3,5,3,13,3,2621,5,5,3,3,5,3,23,3,5,3,7,3,5,3,47,1583,7,7,3,41,3,0,3,5,59,3,43,3,0,3,0,3,11,3,5,3,0,3,5,3,167,3,5,3,13,5,17,5,569,3,0,3,19,5,3,487,5,3,7,3,0,3,0,3,7,3,11,3,0,3,0,3,223,3,17,3,11,19,3,5,3,47,3,5,3,7,3,5,3,61,761,601,29,31,7,0,3539,13,3,73,3,977,3,7,3,5,191,3,61,3,19,3,5,3,277,3,7,3,11,3,5,3,23,3,0,3,7,61,3,877,3,7,7,3,5,3,0,3,0,3,5,3,47,3,5,0,3,491,3,0,3,67,3,1061,3,10331,0,3,7,3,29,3,31,3,7,3,41,3,79,3,43,3,211,3,11,3,13,3,1051,3,0,3,5,3,431,3,5,3] #[[],[⟨154742508581449232587357667,2360693992,[200548351,593492863,802193407,2042610463,2147483647],[7,3,233,3,0,5,3,0,3,3,11,3,0,3,19,3,7,3,3,0,3,0,3,3,5,3,19,3,349,3,5,3,0,3,5,3,7,5,3,271,3,5]⟩,⟨166153533448168411090480344513810287,78247310,[],[]⟩,⟨5316912939373075441323126193962883853,88964271,[],[]⟩,⟨5192296992803524777820592169553339,618735073,[536866807,588775423],[7,3,233,31,3,0,3,5,3,13,3,5,3,5,3,5,3,0,431,3,0,3,5,11,3,11,3,0,3]⟩,⟨10141205215186270873407734847419,392537045,[],[7,3,3,5,13,3,3,11,3,5,5,3,5,431,0,3,3,2459,3,11,0,3]⟩,⟨20769189808297536404114173051299221,139968363,[],[7,31,5,13]⟩,⟨40564824448798725422766665448341,123826723,[],[5]⟩,⟨1329228022041182104826583863176438007,810002771,[802224127],[7,3,233,19,3,5,3,5,3,3,13,3,0,3,11,3,3,11,3,173,3,5]⟩,⟨332307022440608026365078914363104379,226305721,[200555743],[7,19,3,0,229,3,173,0,3,2969]⟩,⟨680564860306419199542285392658950381309,86103486,[],[]⟩,⟨1329228262593170720335638834296513789,79711374,[],[]⟩,⟨10889036254844365263275764963026023319629,339371428,[],[7,3,31,3,3,5,3,5,13,3,3,5,173,3]⟩,⟨21267649252157988495691360222348242509,257867961,[],[7,3,3,5,13,3,3,173]⟩,⟨5444518620889808233941607060298224762877,116125765,[100278271],[0]⟩],[⟨42535299780825022298178712793294468039,173803780,[],[7,3,19,3,1777,3,0,3]⟩],[⟨324518585009120448639421441501193,144917375,[],[7,3,229]⟩],[⟨2535301308255863508123906250409,1505196480,[188140663,200548351,536866807,802193407,886799743],[7,3,233,3,31,3,0,3,3,7,3,5,19,3,7,3,3,0,3,0,3,5,3,19,7,3,3,5,3,7,5,3,271,3,0,3,5,3,17,3,11,3,0,3,5,3,3,5,3,0,3,19,3,271]⟩,⟨4951760441474776900319134889,278645448,[188140663,200548351],[7,3,3,7,3,11,19,3,0,3,5,349,3,3,5,3,0,3,3,0,3,5,3]⟩,⟨1329228255418465619135748389180200289,71674851,[],[]⟩],[⟨10633825726432519564958796682554234953,84579890,[],[]⟩,⟨5316912631060718840065507449082076207,131297791,[],[1777]⟩,⟨332307065558798391788428285772259329,79818467,[],[]⟩],[⟨79228166479199715972844171841,279750924,[],[7,3,3,3,7,3,3,5,173]⟩,⟨41538379768303372950381227728878413,118680487,[],[1777]⟩],[⟨1329228197379107593071210035335370471,105497342,[],[1777]⟩,⟨41538382099258759548834787909960991,80423034,[],[]⟩],[⟨21267651123669437772182855533627608101,106634475,[],[7]⟩,⟨2596148602701094911788501465811761,209567602,[200555743],[7,3,3,0,5,3,173]⟩,⟨1361129679811757380116286536067827970829,102664782,[],[3]⟩,⟨2658456445496728888022025642813757709,93705185,[],[]⟩],[⟨166153529624188464684531646579577423,88171205,[],[]⟩,⟨5192297917151098898436394940810183,68667160,[],[]⟩],[⟨170141203918712445572527738220113788077,133064177,[],[7]⟩,⟨332307065415611277278196040229751347,79990410,[],[]⟩,⟨174224580130473787192903350512779880064539,337197175,[],[7,3,31,3,3,5,3,5,7,3,13,3,3,5]⟩,⟨340282388137973018606298865174925422619,256610707,[],[7,3,3,5,7,13,3,3]⟩],[⟨664614137228835050631827332345305989,76317661,[],[]⟩,⟨40564824653384534462497875627629,119175087,[],[3,3]⟩,⟨79228174331742472952942310509,107269148,[],[3]⟩],[⟨21267649303396939283017642539701898263,248229419,[],[7,31,3,3,3,13,3,173]⟩,⟨41538378164671938202808849010777623,201618554,[],[7,3,3,3,13,3,3,173]⟩,⟨10384595070240281715879723596904731,122788302,[],[3]⟩],[],[⟨5192296966616544059326550826622931,768647597,[588775423],[7,3,233,5,3,11,3,5,3,13,3,5,3,11,3,5,3,0,5,3,0,3,5,11,3,2459,3,0,3,7]⟩,⟨2658456100296072737835552557457136883,391214645,[200555743],[7,3,3,5,19,3,3,0,3,11,173,3,0,3,3,7,2969,3]⟩,⟨43556147669033859299900209488043501122629,148176821,[100278271],[7,3,3,3,13,0]⟩],[⟨1329228024906354546718174585859335421,2921235956,[200555743,1180843903,2147483647],[7,3,233,3,0,3,5,3,0,3,3,0,3,5,3,229,3,7,3,31,3,7,3,5,3,3,11,3,5,3,0,3,5,3,31,5,17,3,11,3,3,7,3,19,3]⟩,⟨83076758086022372617714686887037587,159199197,[],[7,3,3,3,3,173,0]⟩,⟨5192297625781666890075632704803269,94744174,[],[]⟩],[⟨5070603134688092043778193086037,96744136,[],[]⟩,⟨9903521895012781826065902677,87712216,[],[]⟩,⟨40564820428296914036675402796809,465119146,[],[7,3,5,3,11,3,5,3,7,3,11,173,3]⟩]] ⟨x11.1,x12.1,x13.1,x14.1,trivial⟩
private def s9 : Node := ⟨[487,6121,131071,143743,524287,579583,19396213],[],85070591789780106691208621874108175691,127,686143687⟩
private def x9 := cl0 s9 102693339102 [1526234623,2042610463,2147483647,3209166847,6418333693,8170488607,12209876983,68718952447] [0,3,7,3,31,3,5,3,11,11,3,5,5,3,13,3,0,3,5,3,9241,3,5,3,17,5,3,15017,3,5,5,3,0,3,5,3,7,3,5,3,8627,3,3,5,3,17,3,5,3,59,3,5,3,20897,3,19,3,5,3,29,3,13,3,61,3,0,5,3,3,0,3,21227,3,19,5,3,13,3,271,3,5,3,19,5,3,7,3,5,3,619,3,29,3,7,3,11,3,5,3,7,3,5,47,3,192781,9631,3,7,3,349,3,19,3,0,3,7,3,23,3,199,3,3823,3,0,3,5,3,211,3,0,3,5,3,563,3,5] #[[],[⟨22835963083984880824753786710717522776774410763,529896107267,[],[223,3,31,3,7,3,5,3,3,7,3,5,3,5,521,3,13,3]⟩,⟨43556142967829113691397531177509226152459,357568872017,[],[223,3,7,5,3,3,7,3,5,3,5,521,3,13,3,3,11,5,3,89,3,7,3]⟩,⟨3064991082030151122060671619674364268046218287917672867,184902000275,[],[223,31,3,3,5,3,3,521,3,5,11]⟩,⟨5846006549977785020346998099843409258439825140131,160856626608,[],[223,3,3,5,3,3,3,5,7,3,5,11]⟩,⟨1496577676769916093257223797866846741107250252717313,167365561897,[],[223,31,3,5,3,3,521]⟩,⟨2854495385726345693392429143328461151966436609,145254960323,[],[223,3,3]⟩]]
private def s8 : Node := ⟨[37,131071,275641,1048447,1149943,12535807,16777183],[],87112286117089674034591364191194363114299,137,686143687⟩
private def x8 := cl0 s8 14842395486 [927649717,1361532511,2147483647,6418333183,8588877823] [3,0,3,7,5,9241,3,1741,3,56873,13,3,5,3,3,17,3,5,3,5,3,0,3,3,13,3,5,3,5,3,0,3,3947,3,19,8941,3,13,3,29,3,5,3,67,3,677,3,0,3,7,3,0,3,17,3,7,3,13,3,5,3,17,3,3,11,3,5] #[[],[⟨1427247694037660101000198174674406122572491733,17147975772,[],[]⟩,⟨174224572046366460452717837623716897060437,15245581821,[],[]⟩,⟨25108406957995651647166150448358963698349270117873847697273,27476034244,[],[3,5,3,5,3,3,3,61]⟩,⟨3064991084096559395488842889683122974450907753618709497,23329781355,[],[3,5,3,3,3,3,61]⟩,⟨49039857347475847903190250906236170638278419331558999417,22197008953,[],[3,5,5,3,3,3,61]⟩,⟨5986310712058781873599846291804748891139406991761913,19410153203,[],[3,5,3,3,3,61]⟩],[],[⟨3064991083164334469042293923872536697661103568660190251,38511451228,[37681332223],[3,31,5,3,5,3,211,3,0,3,0,3,7,61,3]⟩,⟨374144419375145299591483773002133375794870828173739,30831257251,[],[3,5,211,3,3,3,3,61]⟩,⟨11692013111751370485367961662694311403224049844359,14275801989,[],[]⟩,⟨1427247694471761160511804767975084363681260551,12932351664,[],[]⟩,⟨22835963112447322819213184400205200090298251911,12533474616,[],[]⟩]]
private def s7 : Node := ⟨[37,6121,131071,524221,1102567,1149943],[],5070602405026749379563863977319,103,686143687⟩
private def x7 := cl0 s7 5085202481076 [1361532511,1855299583,2147483647,3209166847,6418333693,29684793343,37681332223,68718952447,87138080767,102693339103,237447998833,274842779647,289029118513,334192467967,410770222591,474956693503,635650310143,635655159511,821546712703,1099503239167,2083485126487,2535778407361,3799653548023,5084552631133] [0,3,7,3,31,3,223,3,7,3,13367,3,47,11,7,3,5,3,31,3,5,3,5,3,0,19,3,7,11,3,5,5,3,13,3,13,3,5,3,5,3,53,3,5,3,41,3,5,431,3,5,3,67,31,3,5,3,26627,3,5,3,11,3,5,3,311,5,3,11,3,5,3,73973,5,3,13,3,5,3,0,3,5,0,3,5,3,0,3,5,3,277,3,9241,3,5,3,17,3,5,3,7,3,5,5,3,11933,3,5,3,7,3,5,3,2477,1741,3,56873,3,83,3,23,3,619,3,317,13,3,5,3,0,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,7355633,3,0,3,3,37,3,73,3,17,3,0,3,1423,3,41,5,3,13,929,3,5,3,13,3,61,3,0,3,11,3,0,3,311,5,3,11,3,5,0,3,5,3,31,17,3,7,3,6337,3,3,0,3,21227,3,19,3,23,3,29,3,13,5,3,1601,3,5,3,37,3,5,19,3,5,3,193,3,5,3,47,17,3,7,3,67,3,18047,3,7,3,619,3,29,3,7,3,11,3,0,3,7,3,29,3,5,3,7,3,5,3,1439,3,5,3,11,7,3,7,3,23,3,11,3,1321,3,101,198571,3,0,3,7,19,3,7,3,1789,3,269,3,5,3,13,3,0,3,17,3,7,3,0,3,19,3,7,3,19,3,16139,3,7,3,41,3,0,3,7,3,3,5,3,13,3,5,3,31,3,5,3,642701,3,3,11,3,5,3,107,3,5,3,0,3,5,0,0,3,5,3,0,3,5,3,0,3,5,3,107,3,0,3,166219,3,13,3,0,3,5,3,7,7,3,5,3,11,3,5] #[[],[],[⟨196159429230913213867200939621962168526195488815168527893,39508446287547,[],[431,3,7,5,3,37,7,3,5,3,5,3,5,3,11,3,17,3,73,3,5,7,7,3,17,3,3,727,3,3,13,3]⟩,⟨803469022130196203090962007883711922567908422693994895909121,18337099251227,[10694158974943],[431,3,3,0,7,3,3,5,3,3,17,3,13]⟩,⟨12855504354101382439620142064950107382823069813228948254279193,6981888219144,[],[0,5]⟩,⟨6582018229293921531702586471213186969624663947244184373788005121,11576133733617,[],[431,5,7,3,7,3,5,5]⟩,⟨784637716925133214960263036087354083973813738083599766273,6981851653870,[],[7,5]⟩,⟨822752278663034528913485506318305286008347658780028154747068829,6090682002611,[],[73,3,3,71]⟩,⟨2993155353261082989883752203035796694275428424149451,5667464495506,[],[7]⟩,⟨411376139331585469652259898681228864849562532324466817343340073,5126345660085,[],[]⟩]]
private def s6 : Node := ⟨[37,6121,131071,262111,524287,1102567,1149943],[],1329227997182529396957540083774730323,121,686143687⟩
private def x6 := cl0 s6 2535778407360 [1361532511,1855299583,2147483647,3209166847,6418333693,29684793343,37681332223,68718952447,87138080767,102693339103,158913486847,205360823167,237477893797,274842779713,289029118513,334192467967,410770222591,474956693503,549686607871,635650310143,635655159511,821546712703,1099503239167,2083485126487] [3,0,3,7,3,31,3,223,3,7,3,13367,7,5,31,5,23,3,5,3,19,3,11,3,5,3,13,5,3,11,7,3,5,131,3,5,29,3,5,5,3,41,3,431,3,5,3,31,3,5,3,26627,5,3,11,3,5,3,5,3,11,3,5,3,5,3,13,3,5,3,0,3,0,3,5,3,0,3,5,3,277,9241,3,5,3,17,3,5,3,7,3,5,3,11933,3,5,3,7,3,5,3,1741,3,56873,3,83,3,23,3,619,3,3,13,3,5,3,0,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,7355633,5,3,59,3,5,3,20897,3,5,3,7,3,7,3,7,3,3,71,3,13,3,131,3,28627,3,0,3,61,5,3,2153,163,3,5,0,3,5,3,8941,3,13,3,61,3,0,3,11,3,0,3,5,3,11,3,0,3,5,3,89,3,5,3,13,151,3,11,3,7,3,3,0,3,21227,3,19,3,23,3,29,3,5,3,1601,3,5,3,37,3,19,3,5,3,193,3,5,3,271,3,5,3,19,3,5,3,83,67,3,47,3,7,3,0,3,19,3,619,3,29,3,7,3,11,3,0,3,7,29,3,5,3,7,3,5,3,1439,3,5,7,7,3,23,11,3,1321,3,198571,3,0,3,19,3,7,3,1789,269,3,5,3,13,0,3,17,3,7,3,0,3,19,3,7,19,3,16139,3,7,3,41,3,0,3,7,3,13,3,19,3,7,3,0,3,257,3,5,3,2683,3,5,3,19,3,5,3,41,3,11,3,5,3,107,3,5,3,0,3,0,3,5,3,0,3,5,3,0,3,5,107,3,0,166219,3,13,0,3,126874793,3,7,3,5,3,19417,7,3,5,3,11,3] #[[],[⟨374144419157020101958761542618674137221315842295033,16954001673465,[],[3,431,3,5,3,5,3,5,3,317,3,29,3,5]⟩,⟨44601490397138641705733693602802302438753529,8067930170560,[],[3,3,3,5,317,3,3,311,31]⟩,⟨93536104789186638248998291573905137166703146754769,147941912633184,[],[3,7,3,2351,7,3,0,3,3,37,3,3,11,3,5,29,3,0,3,67,3,5,3]⟩,⟨44601490397146606852235889812084123384102129,7315097259452,[],[3,3,3,5,317,3,5,3,13]⟩,⟨392318858462705226846328485973565291773768713771817539257,6049174253901,[],[3,3,41,3,317,3,3,5,1301]⟩,⟨46768052394755129991982692355106437967279934445241,4501348052788,[],[3,41,3,317,5,311,3]⟩,⟨187072209579190702695150263574715933762120409509337,3584062775471,[],[3,317]⟩,⟨22300745198650460860335322062044051304312281,2977459240319,[],[317]⟩],[],[⟨803469022131151043900849115155235406559336444470616183428007,7763425789797,[],[3,3,3,311,5,2477,3,3]⟩,⟨842498333351726531339509801187054629769483983662865695128243132903,4638970587517,[],[3,41,3,5,2477,3,5,1301]⟩,⟨401734511067037210380024491406134521390596748358920126273223,3158232944534,[],[]⟩]]
private def s5 : Node := ⟨[37,487,783487,1149943,2096893,4636663,16777183,67108351],[],45671926194390120625110038447371318200411250841,156,686143687⟩
private def x5 := cl0 s5 289031024766 [2147483647,8169495127,19864184671,21959235967,37681332223,39723540991,59369510911,79456738687,87138080767,167096061193,261455619871,261456134143] [0,3,7,3,31,3,223,3,431,7,7,3,67,3,5,3,7,3,5,229,3,113,29,3,5,3,37,9241,3,5,3,17,3,5,7,3,761,3,11,3,7,3,17,3,5,3,33773,3,5,3,5,3,17,3,5,3,13,3,21407,3,5,3,7,3,5,13,3,5,3,0,3,5,3,17,3,5,3,43,3,3,5,3,7,3,5,3,0,11,3,5,59,3,1171,3,0,857,3,59,3,31,3,7,3,0,3,11,3,7,3,3,53,3,7,3,19,3,1033,13,3,31,3,41,3,167,3,5,3,7,3,5,3,198571,7,3,5,3,307,3,3,677,3,0,3,0,3,3,83,3,0,3,79,3,7,3,31,3,0,3,7,3,17,3,7,3,0,3,3,83,3,109,3,0,3,13,31,3,179,3,7,3,443,0,19,3,7,3,5,5,3,2693,3] #[[],[],[⟨1606938044265039505804493310363666483712209769019989807652711,19126324204216,[1899824349151,2199006445567],[7,3,0,3,431,3,11,3,0,3,7,3,3,5,3,11,3,5,3,7,3,5,3,17,0,3,0,3,7,3,17,3,5,3,47,3,3,5,3,17,3,5,3,7,3,5,3,13,23]⟩,⟨100433627766992635332459534850403388347248462606897188190343,2243649712833,[2199006445567],[7,3,0,3,5,3,3,5,3,3,7,3,0,3,0,3,5,3,3,7,3,5,3,17,1861]⟩,⟨1606938044273664944334671417910183881620168266722977767944303,1971075818169,[],[7,3,3,5,3,3,5,3,7,0,3,17,3,3,5,3,5,3,17]⟩,⟨784637716939504994021813845282415360236526229551678981219,970491824530,[635655159511],[7,3,3,0,17,3,5,3,7,5,3,1439,3,0,3,0,5,3,47,3,1249,3,19,3,3,59]⟩,⟨55213970777764879549354635630454432702999945429684745541157556716386683,320977004314,[],[11,3,3]⟩,⟨102844034839376915741073447529281549499518385159880555721369347,302414051737,[289031024767],[11,0]⟩,⟨13164036459453122195183957242969364559030026520782572937015956829,268205622771,[],[]⟩,⟨220855883112120274604513351289183904729627117824637389748115980544172131,298006214117,[],[]⟩,⟨411376139359483475740492150958455554981430506496565295264113579,281938612782,[],[]⟩]]
private def s4 : Node := ⟨[37,283,487,1123,6121,8191],[],73788606002541322517,67,16381⟩
private def x4 := cl s4 [s5,s6,s7,s8,s9] 686143686 [83101,131071,143743,262111,275641,452953,524221,524287,551281,579583,635617,783487,1048447,1048573,1102567,1149943,1329631,2096893,2542471,4194271,4636663,9199543,12535807,16777183,17500831,19396213,20339743,21444607,33554167,47035657,67108351,70003327,77585077,94071463,115956223,155170303,162717943,170192767,188140663,188142631,282255871,310339423,310377607,340385791,401096887,443453641,510591253,512743927,536866807,588775423,593421001,593492863,620677663,647530783,680771071] [3,0,3,0,3,7,3,47,3,31,3,7,3,233,7,13,5,17,11,5,23,3,5,3,5,3,5,3,5,3,61,3,5,433,3,5,31,3,0,7,3,5,17,3,5,3,19,3,5,3,5,3,0,3,5,5,3,13,3,5,79,3,11,3,743,5,3,19,3,5,7,3,5,3,13,5,3,23,3,5,3,5,3,13,3,5,3,0,7,3,0,3,229,3,7,1949,3,7,3,12329,3,11,3,5,3,7,3,5,3,13,3,11,3,53,3,7,3,0,3,0,5,3,0,3,5,3,7,3,5,7,3,5,3,13,3,5,3,241,5,3,7,3,5,3,13,3,5,0,3,5,3,29,3,5,3,7,373,3,5,3,17,3,5,3,97,19,3,5,3,0,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,331,3,41,3,157,3,19,3,0,3,0,3,5,3,0,3,5,3,7,3,17,3,41,3,1447,3,29,3,17,3,5,3,19,3,5,3,7,3,5,3,0,3,79,3,7,3,53,3,41,3,7,0,3,13,3,137,3,761,3,41,3,5197,5,3,0,3,5,3,23,3,5,3,11,3,11,3,13,3,0,3,71,3,0,3,11,3,7,3,11,3,89,3,7,3,53,3,19,3,7,7,3,0,3,0,3,7,3,1531,3,11,3,7,3,23,3,13,3,0,3,379,3,0,3,233,3,11813,3,2971,3,0,3,0,3,5,3,29,3,5,3,13,3,5,3,0,5,5,11,3,5,3,5,3,5,3,11,3,5,3,5,3,199,3,5,3,5,3,23,3,5,3,7,3,5,3,47,3,5,3,97,181,47,7,0,31,229,3,23,3,71,3,11,349,3,5,1583,3,5,3,7,3,5,3,11,3,5,23,3,5,3,37,3,5,59,3,43,3,0,3,0,3,1447,3,3,5,3,0,3,5,3,167,3,5,3,14401,3,5,13,4327,11,0,0,5417,53,3,5,3,17,3,5,3,29,3,5,3,8369,5,3,167,13,3,7,3,5,3,2459,3,5,3,0,3,5,3,41,3,5,3,19,3,5,3,11,3,5,3,13,3,0,3,0,3,7,3,11,3,5503,3,7,0,3,0,3,223,3,17,3,11,3,19,3,5,3,5,3,47,3,5,3,7,3,5,3,61,3,5,3,19,5953,13,3,113,3,11,3,79,7,3,5,761,3,7,3,601,3,7,3,29,3,0,3,0,3,23,3,13,3,23,3,0,3,0,3,3539,3,7,3,13,3,5,3,71,73,3,67,3,7,151,3,5,3,0,23,3,7,3,179,7,3,5,3,67,3,0,3,5,3,0,3,191,3,61,3,6203,3,47,19,3,5,3,157,3,5,11,3,5,3,1019,3,5,11,3,5,3,7,3,5,3,0,3,5,0,3,5,3,43,3,5,3,0,3,5,0,3,491,3,0,3,67,3,1061,3,10331,3,0,3,11,7,3,7,3,29,3,31,3,7,3,41,3,43,3,7,71,3,53,3,79,3,5,3,0,211,3,11,3,13,3,1051,3,0,3,23,3,11,113,3,7,3,0,5,3,0,3,5,431,3,5,3,31,3,5] #[[],[⟨340282375982111039055030879013465578851,600862414,[],[]⟩,⟨85070593262867610745981403914856263751,999111128,[],[13,3,3]⟩,⟨365375419928684519259455312542104832531696726151,551720411,[],[]⟩],[⟨85070593987373370830505052362552841877,527654012,[],[]⟩,⟨170141185429226908069956271469079628427,6222281956,[927649717,2147205121,2147483647],[3,0,3,3,17,3,3,5,3,1801,3,997,5,3,19,0,3,13,19,3,0,5,3,0,3,29,3,5,67,3,677,0,3,7,3,5,3,3,11,3,3,11,3,3,17,3]⟩,⟨2787593175678109921573805979419983270907327,1724610114,[],[3,127,3,163,3,5,3]⟩,⟨730750839806886547908781482440639038928278330127,622167563,[],[]⟩],[⟨158456325904253793108327472853,2533201936,[2147483647],[3,0,3,7,3,3947,5,3,0,3,13,3,5,619]⟩,⟨89202982806903297812330572802452907360376953,886365597,[763116337],[3,0,61]⟩,⟨713623865497056837472042943592137552390410403,596423737,[],[]⟩],[⟨85070593796883867865795218080086077629,658616600,[],[]⟩,⟨89202983353286879060161025275780120461231179,557700687,[],[]⟩],[],[⟨11150372919628781644035303260013529935625031,626496876,[],[]⟩,⟨174224576414183138925479897859980743144331,612568640,[],[]⟩,⟨11417981760572637659645975916851991654943004381,1043095483,[],[13,19,7,3,3,137]⟩,⟨89202982654775425410443545017926704508294981,958835269,[],[13,3,3,3,137]⟩],[⟨87112286631135391558792043142095446949957,8968126316,[927649717,2147205121,2147483647,6418333183],[3,0,3,7,3,11,3,3,17,3,5,3,5,3,0,5,3,19,0,3,13,3,19,3,0,3,5,3,0,3,13,29,3,5,67,3,677,0,3,7,3,3,11,3,3,11,3,3,17,3]⟩,⟨680564743910241642976904262077914303457,1081509880,[],[3,3,19,13,3]⟩,⟨680564744835280572531337037340497044607,1114319625,[],[3,29,3,19,13,3,3]⟩,⟨21778071646220388291417925404911403032357,2400811524,[2147477503,2147483647],[3,0,3,7,163,3,5,3,3,0,11,3,19,3,7,7,3,3,11,3,31,61,3,3,73,13,3,271,3]⟩,⟨11417981857831127062589656451427272085667855907,577790240,[],[]⟩],[⟨633825301238712427408410127733,31561700716,[2147483647,10892214271,12835084033,21781769311],[3,0,3,7,3,3,31,3,43,3,3,5,3,7,3,3,5,3,17,3,5,3,13,3,0,3,19,3,0,3,7,7,0,3,7,3,13,3,0]⟩,⟨43556143420532631257696885132558059049033,1341213340,[],[3,29,17,3,163,3]⟩,⟨348449148337178515838704322432175454547333,1058165413,[],[3]⟩,⟨21778072092338022799932326285599058397683,571792452,[],[]⟩],[⟨43556143469889251579155732817606775556859,1382709672,[],[3,7,3,163,3,3,13]⟩,⟨85070593315609312654945278481639860659,751234589,[],[]⟩],[],[⟨43556143664465958667749429386461594091861,1122282399,[],[3,29,3,5,13,3]⟩,⟨11417981699501397649777129746290416266672687761,5786613992,[763116337,1361532511,2042610463,2147483647],[3,0,3,5,3,11,3,17,3,5,3,0,3,13,3,3,5,3,0,3,13,19,3,5,7,3,701,3,53,0,3,13,3,0,3,29,3,5,67,3,677,3,7,3,0,3,17,29,3,83,3,11,3,3,31,3,11]⟩,⟨89202982177656362029426082147889553236766361,1289494739,[763116337],[3,3,3,5,3,3,0,19,701,0,3,29,67,3,3,29,3,3]⟩],[],[⟨44601490467705583063155683886229852006801313,40406570724,[2147483647,6418333183,19861798783,36128751487],[3,0,3,7,3,31,3,11,3,7,3,0,7,3,5,3,0,3,3,17,3,5,3,0,3,5,3,0,3,5,5,3,19,3,5,3,0,3,13,3,61,3,5]⟩,⟨348449147110071936336523095814612744318163,1647985620,[],[3,29,7,163,3,3,13,3]⟩,⟨680564745257214187017129424297190674763,834658340,[],[3]⟩,⟨23384026836145376166765235628594819221776013827713,585652166,[],[]⟩,⟨44601491691325671104443093595148216616464413,551374090,[],[]⟩],[⟨680564750631326642411466579759224758589,567493676,[],[]⟩,⟨10889035796049438270123831343999446475139,3192130164,[2147483647],[3,0,3,13,3,7,163,3,5,3,3,3947,13,3]⟩,⟨22300745363886186584890897274598717686349239,2157846514,[2147483647],[3,0,29,3,127,3,163,3,5,5,3,3]⟩,⟨85070593982287749757575194421578585339,604394935,[],[]⟩,⟨5846006707565973087120558836837347528759475688839,664980730,[],[]⟩,⟨11150372920026907741419749400389528954228939,625719274,[],[]⟩],[],[⟨187072214340711192418737148980554424475980841980041,628503135,[],[]⟩,⟨356811932865986271112138147629784164218631941,589193779,[],[]⟩],[⟨89202983190875478769154137858046230242461567,669928737,[],[]⟩,⟨2722259010997483152461612084452868412617,575911126,[],[]⟩,⟨5444518002376567791549524492541272952767,661738537,[],[]⟩,⟨680564744406181907117482075705129089767,1030738505,[],[17]⟩,⟨91343853790281990354896954351221165234192523867,1128398010,[1073733343],[3,0,5,13,19,3]⟩,⟨713623858938991595329272859432845752111878067,1020595708,[],[13,3]⟩],[⟨42535297076992650301585362390776716043,561579835,[],[]⟩,⟨87112286378366250304283408753204212514543,3120863964,[2147483647],[3,0,7,3,3,17,3,5,1801,3,5,3,0,3]⟩,⟨348449146350657648838563703996494135101093,2125000358,[],[3,29,127,3,163,3,3,19]⟩,⟨5575186406158968012774911477786224101700193,837379806,[],[]⟩,⟨10633824187523060177643022286196768893,769021499,[],[]⟩],[⟨21267648356074133359399647565313465219,803470926,[],[13]⟩,⟨5444517937707861356746337307239014600769,1138121729,[],[3,17,3,3]⟩,⟨5444517945108172774731615382168233100319,1171286662,[],[3,29,17,3,3]⟩,⟨43556143623277574302638585467616000512669,927575869,[],[3]⟩,⟨5846006610997555514070333342754977336924765288719,1706200585,[1073733343],[3,5,127,0,163,5,3,19,7]⟩,⟨45671926725372868961586643389877329466652058119,1471225732,[1073733343],[3,127,0,163,3,5,3,19,7]⟩],[],[],[⟨42535296817854345932959057520980399397,803616647,[],[]⟩],[⟨87112286206134988151101862542554524084123,20319604816,[2147483647,3209166847,13497588487],[3,0,3,7,3,29,3,5,3,59,3,13,3,5,3,163,3,5,3,13,5,3,59,3,5,3,3947,3,19,3,13,3,0,3,0,271,3,83,3,0]⟩,⟨5444517968199527339798493236547550804973,1005507765,[],[13,3]⟩,⟨696898295573031761831990097757364859925523,1545048271,[],[3,5,5,5,11,5,0,19,3,3,3,3]⟩,⟨5444517943337997929574429781538849985323,1349825031,[],[3,3,5,5,11,5,0,19,3,3,3,3]⟩],[⟨81129638907927550477164935020799,2302385764,[2147483647],[3,0,3,5,5,3,3,5,0,3,3]⟩,⟨43556143374962465465094539517055356316349,1703564840,[],[3,127,3,163,3,3,19]⟩,⟨5444517941140650668997135184061683132649,1237291402,[],[3,29,163,3,19,13,3]⟩,⟨10633824255543204986367481704283344449,514663431,[],[]⟩,⟨166153504024175459485290446493498599,584139849,[],[]⟩,⟨174224572845242069505086291193460662799949,3194431485,[2147477503,2147483647],[3,0,29,3,163,3,5,3,3,0,11,3,19,3,7,7,3,3,11,3,31,61,3,3,73,13,3,271,3]⟩,⟨5444517922439534801670491038019454295349,1684809914,[],[3,3,163,5,3,11,0]⟩,⟨696898302067955166390220216101396318922649,762999152,[],[]⟩,⟨1329228025916281583404708967755041749,705830883,[],[]⟩,⟨91343854692506527709253323931394323149927082299,619457523,[],[]⟩]] ⟨x5.1,x6.1,x7.1,x8.1,x9.1,trivial⟩
private def s3 : Node := ⟨[37,283,487,1123,6121],[],9008497863818987,54,16381⟩
private def x3 := cl0 s3 275640 [36037,72073,83101,131071,143743] [3,7,3,0,3,11,7,5,0,3,3,23,3,13,3,5,3,0,3,5,3,23,3,11,3,5,19,3,5,3,0,3,0,3,7,43,3,211,3] #[[]]
private def s2 : Node := ⟨[37,283,487,1123,3061,8191],[],36900330497268254897,66,16381⟩
private def x2 := cl0 s2 143742 [16381,36037,72073,83101,131071] [3,7,3,0,0,181,3,7,0,3,7,3,47,3,7,3,5,3,3,5,3,3,11,3,19,3,5,0,0,3,43,3,211] #[[],[],[⟨38688533467936827908552039,212924,[143743],[5,3,0,5]⟩,⟨295172337648578464409,169138,[143743],[5,0,5]⟩,⟨19344535132213720357699691,179740,[143743],[3,0,5]⟩,⟨147588216556017123221,144858,[143743],[3,0]⟩,⟨19344839141624254413937367,152772,[],[5]⟩,⟨147590535981447111977,124600,[],[]⟩,⟨9672535964352166582273517,154158,[143743],[0,5,3,7]⟩,⟨73796156009736452627,128626,[],[]⟩]]
private def s1 : Node := ⟨[37,283,487,1123,1531],[],2253228268176257,52,1951⟩
private def x1 := cl s1 [s2,s3,s4,s10,s15] 16380 [3061,6121,8191,12241,15583] [23,3,0,0,0,3,0,3,37,5,3,13,5,3,0,31,3,5,3,5,3] #[[],[],[⟨288253433699982083,700088,[83101,131071,143743,452953,524287,579583,635617],[3,7,3,0,3,0,5,3,7,3,5,3,23,3,13,3,3,5,3,0,3,5,3,11,3,5,3,0,0,19,3,5,3,47,3,0,0,3,491,3,43,3,211,3,11,3]⟩,⟨144150263119693703,57538,[],[3,7,5,47,3,3,5,3,11,19,3,43,3]⟩,⟨4504984800057167,45534,[36037],[3,7,47,3,5,3,3,11,19,3,0,43,3]⟩,⟨590560270101840060983,35731,[16381],[3,7,5,0,3,3,3,3,19,43]⟩,⟨18456192744631721087,31254,[16381],[3,0,3,3,3,3,19,43]⟩,⟨72098677829549513,24570,[],[3,3,3,3,19,43]⟩,⟨2253228268176257,22085,[],[3,3,3,19,43]⟩]] ⟨x2.1,x3.1,x4.1,x10.1,x15.1,trivial⟩
private def x0 := cl ⟨[37,61,71,281],[1],34717672797,36,282⟩ [s1] 1950 [283,383,443,487,887,1123,1531,1697] [7,3,0,13,5,3,7,3,3,7,3,0,5,3,0,3,0,5,0,3,5,5,23,13,0,3,5,17,7,5,3,7,0,0,5] #[[],[⟨141044234473847,6439,[],[23,3,5,3,11,31,3,3,5,3,5]⟩,⟨4409187486551,4751,[],[23,3,5,3,31,3,3,5]⟩,⟨35281894431697,4343,[3547],[23,3,5,0,5,31]⟩,⟨8825217290473,3638,[],[23,3,5,3]⟩,⟨1105806996977,2109,[1951],[23,0]⟩,⟨276600425993,1928,[],[]⟩],[⟨563675001117901,10886,[8191],[23,3,0,5,3,13,5,3,3,11,31,3,5,3,5,3]⟩,⟨17666731628141,3319,[1951],[23,3,31,3,0,3]⟩,⟨17621058887533,7325,[],[23,3,5,3,5,3,19,31,3]⟩,⟨552280157453,2627,[1951],[23,31,3,0]⟩,⟨4419292731691,2498,[1951],[23,5,31,0]⟩,⟨1105417360819,2248,[1951],[23,5,0]⟩,⟨35385655998739,2463,[],[23,3,3,3]⟩,⟨1106191913587,1989,[],[]⟩,⟨8851641359189,1914,[],[]⟩],[⟨70807290829927,2262,[1951],[23,5,0]⟩],[⟨70604055581503,4202,[1951],[23,3,5,3,31,0,3,3]⟩,⟨2207155219999,3259,[1951],[23,5,31,0]⟩,⟨1104785126427,2934,[],[23,23,31,3,3]⟩,⟨141416696393537,2916,[],[23,5,3,3]⟩,⟨4420831028321,2330,[],[23,5,3]⟩],[⟨553034377923,2363,[1951],[23,5,31,0]⟩],[⟨8828327992259,3288,[],[23,31,3]⟩,⟨2208268974731,2868,[],[23,3,3]⟩],[⟨282231877533371,20888,[1951,3061,4513,8191],[23,3,0,3,0,3,37,5,3,13,3,31,3,5,3,0,3,37,3,3,5,3,19,0,3,5]⟩,⟨565297551379909,3373,[3061],[23,0,5,3,3]⟩,⟨17717585684069,1980,[1951],[0]⟩],[⟨4415208886041,3603,[],[23,37,5,23,31,5,3,53]⟩,⟨138381709881,2056,[1951],[23,0]⟩,⟨17713384969211,2048,[1951],[23,0]⟩],[⟨70620799275937,3924,[1951,3061],[23,0,31,3,0,3,3]⟩,⟨141450233248223,2780,[],[23,3,3,3]⟩],[⟨563808676186579,36772,[3061,8191,15583,36037],[23,3,0,3,7,0,3,37,3,5,3,0,3,31,3,5,3,11,3,5,3,7,3,3,5,3,19,0,43,3]⟩]] ⟨x1.1,trivial⟩
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,61,71,281],[1],34717672797,36,282⟩ U) : False := x0.1 ha U r
end OMA.FortySeven281

/- The first three residual primes in the two remaining q = 47 profiles. -/
namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

def residualTriples : List ℕ → List (ℕ × ℕ × ℕ)
  | [2,1,1,1] => [(61,71,73),(61,71,127),(61,73,127),(71,73,127)]
  | [1,1,1,1,1] => [(61,73,127),(61,73,191)]
  | _ => []

private theorem agree_on_pair {i j k l p : ℕ} {R : Finset ℕ}
    (pair : FirstTwo R i j) (three : Begins R [k,l,p]) : k=i ∧ l=j := by
  obtain ⟨im,il,jm,jl⟩ := pair
  obtain ⟨km,kl,lm,ll,_,_,_⟩ := three
  have same : k=i := le_antisymm (kl _ im) (il _ km)
  subst k
  exact ⟨rfl,le_antisymm (ll _ jm) (jl _ lm)⟩

private theorem after_three_61_71 {a p : ℕ} {R : Finset ℕ}
    (run : Realizes true a (along [2,1,1,1] [31,47]) R)
    (pre : Begins R [61,71,p]) (hp : p+1<2^128) :
    Realizes true a (along [2,1,1,1] [31,47,61,71,p]) (((R.erase 61).erase 71).erase p) := by
  obtain ⟨m1,l1,m2,l2,m3,l3,_⟩ := pre
  exact after_realizes (after_realizes (after_realizes run m1 l1 (by decide))
    m2 l2 (by decide)) m3 l3 hp

theorem triples_of_remaining {a : ℕ} {R : Finset ℕ} {parts : List ℕ} (ha : 262≤a)
    (shape : parts=[2,1,1,1] ∨ parts=[1,1,1,1,1])
    (run : Realizes true a (along parts [31,47]) R)
    (pair : ∃ij∈stems parts, FirstTwo R ij.1 ij.2) :
    ∃i j p,(i,j,p)∈residualTriples parts ∧ Begins R [i,j,p] := by
  obtain ⟨k,l,p,choices,pre⟩ := three_for_remaining ha shape run pair
  obtain ⟨⟨i,j⟩,mem,two⟩ := pair
  obtain ⟨ei,ej⟩ := agree_on_pair two pre
  change k=i at ei
  change l=j at ej
  subst k
  subst l
  refine ⟨i,j,p,?_,pre⟩
  rcases shape with rfl|rfl
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change p∈[73,127,191,281] at choices
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
      rcases choices with rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact (FortySeven191.eliminated ha _ (after_three_61_71 run pre (by decide))).elim
      · exact (FortySeven281.eliminated ha _ (after_three_61_71 run pre (by decide))).elim
    · change p∈[127] at choices
      have eq : p=127 := by simpa using choices
      subst p
      decide
    · change p∈[127] at choices
      have eq : p=127 := by simpa using choices
      subst p
      decide
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩
    change p∈[127,191] at choices
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
    rcases choices with rfl|rfl <;> decide

end OMA.FortySeven

namespace OMA.FortySevenThirdPhysical
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound FortySeven
private def shape (v : List ℕ) := v=[2,1,1,1] ∨ v=[1,1,1,1,1]
private def physical (R : Finset ℕ) :=
  (∀r∈R,¬27∣r+1) ∧ (R.filter (fun r => 9∣r+1)).card≤1
private def counts (s : Node) := s.parts.sum=4 ∧ s.parts.count 2≤1 ∧
  s.parts.count 3=0 ∧ s.parts.count 4=0 ∧ s.parts.count 5=0

private theorem patterns {v : List ℕ} (job : v∈jobs true) :
    shape v ↔ counts (along v [31,47]) := by
  rw [job_names.1] at job
  simp only [List.mem_cons,List.not_mem_nil,or_false] at job
  rcases job with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold shape counts <;> decide +kernel

private theorem factor9 (r : ℕ) : 9∣r+1 ↔ 2≤cost r :=
  Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) (Nat.succ_ne_zero r)
private theorem factor27 (r : ℕ) : 27∣r+1 ↔ 3≤cost r :=
  Nat.prime_three.pow_dvd_iff_le_factorization (k:=3) (Nat.succ_ne_zero r)

private theorem cost_two {R : Finset ℕ} (nc : ∀r∈R,¬27∣r+1) :
    (R.filter (fun r => 9∣r+1)).card=count R 2 := by
  unfold count
  congr 1
  ext r
  simp only [mem_filter]
  constructor
  · rintro ⟨hr,d⟩
    have lo := (factor9 r).mp d
    have hi : ¬3≤cost r := fun h => nc r hr ((factor27 r).mpr h)
    exact ⟨hr,by omega⟩
  · rintro ⟨hr,h⟩
    exact ⟨hr,(factor9 r).mpr h.ge⟩

private theorem equivalent {a : ℕ} {R : Finset ℕ} {v : List ℕ}
    (job : v∈jobs true) (run : Realizes true a (along v [31,47]) R)
    (sum : ∑r∈R,cost r=4) : shape v ↔ physical R := by
  rw [patterns job]
  let s := along v [31,47]
  have same (j : ℕ) (hj : 0<j) : s.parts.count j=count R j := run.counts j hj
  have fixed : s.parts.sum=4 := run.state.total.symm.trans sum
  have lim (r : ℕ) (hr : r∈R) : cost r≤4 :=
    (single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hr).trans sum.le
  constructor
  · rintro ⟨_,two,three,four,_⟩
    change s.parts.count 2≤1 at two
    change s.parts.count 3=0 at three
    change s.parts.count 4=0 at four
    have nc (r : ℕ) (hr : r∈R) : ¬27∣r+1 := by
      intro h
      have small := lim r hr
      have lo := (factor27 r).mp h
      have occ := count_pos hr
      rcases (show cost r=3 ∨ cost r=4 by omega) with e|e
      · rw [e,←same 3 (by decide),three] at occ
        omega
      · rw [e,←same 4 (by decide),four] at occ
        omega
    exact ⟨nc,by rw [cost_two nc,←same 2 (by decide)];exact two⟩
  · rintro ⟨nc,cap⟩
    have no (j : ℕ) (high : 3≤j) : count R j=0 := by
      unfold count
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr,e⟩ := mem_filter.mp hr
      exact nc r hr ((factor27 r).mpr (by omega))
    rw [cost_two nc] at cap
    exact ⟨fixed,(same 2 (by decide)).le.trans cap,
      (same _ (by decide)).trans (no 3 (by decide)),(same _ (by decide)).trans (no 4 (by decide)),
      (same _ (by decide)).trans (no 5 (by decide))⟩

private theorem budget_sum {R : Finset ℕ}
    (h : (∑r∈R,(r+1).factorization 3)+(47+1:ℕ).factorization 3=5) : ∑r∈R,cost r=4 := by
  change (∑r∈R,cost r)+cost 47=5 at h
  rw [show cost 47=1 by decide +kernel] at h
  omega

private theorem prefix_filter {i j k : ℕ} {R : Finset ℕ}
    (hi : i≤k) (hj : j≤k) (ord : Begins R [i,j,k]) :
    R.filter (·≤k)=({i,j,k}:Finset ℕ) := by
  obtain ⟨im,_,jm,_,km,kl,_⟩ := ord
  ext x
  constructor
  · intro hx
    obtain ⟨m,b⟩ := mem_filter.mp hx
    by_cases ei : x=i
    · simp [ei]
    by_cases ej : x=j
    · simp [ej]
    have m' : x∈(R.erase i).erase j := mem_erase.mpr ⟨ej,mem_erase.mpr ⟨ei,m⟩⟩
    simp [le_antisymm b (kl x m')]
  · intro hit
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨im,hi⟩
    · exact mem_filter.mpr ⟨mem_of_mem_erase jm,hj⟩
    · exact mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase km),le_rfl⟩

private theorem cost_count {a R v} (run : Realizes true a (along v [31,47]) R)
    (free : ∀r∈R,¬27∣r+1) : (R.filter (fun r=>9∣r+1)).card=(along v [31,47]).parts.count 2 :=
  (cost_two free).trans (run.counts 2 (by decide)).symm

private theorem no_nine {R : Finset ℕ} (h : (R.filter (fun r=>9∣r+1)).card=0) :
    ∀r∈R,¬9∣r+1 := by
  intro r hr dv
  exact eq_empty_iff_forall_notMem.mp (card_eq_zero.mp h) r (mem_filter.mpr ⟨hr,dv⟩)

theorem classify : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro a R ha pr bal unused budget phys
  let parts := encode (partition (insert 31 (insert 47 R)))
  obtain ⟨job,run⟩ := live_from_h4 pr bal unused budget
  change parts∈jobs true at job
  change Realizes true a (along parts [31,47]) R at run
  have sum := budget_sum budget
  have sch := (equivalent job run sum).mpr phys
  have pair := stems_of_residual_shape ha sch run
  obtain ⟨i,j,p,mem,ord⟩ := triples_of_remaining ha sch run pair
  have cnt := cost_count run phys.1
  have out (i j : ℕ) (member : (i,j)∈({(61,71),(61,73),(71,73)}:Finset (ℕ×ℕ)))
      (hi : i≤127) (hj : j≤127) (ord : Begins R [i,j,127]) :
      ∃i j : ℕ,(i,j)∈({(61,71),(61,73),(71,73)}:Finset (ℕ×ℕ)) ∧
        R.filter (·≤127)=({i,j,127}:Finset ℕ) := ⟨i,j,member,prefix_filter hi hj ord⟩
  rcases sch with h|h <;> rw [h] at mem cnt
  · change (R.filter (fun r=>9∣r+1)).card=1 at cnt
    simp only [residualTriples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨cnt,prefix_filter (by decide) (by decide) ord⟩)
    · exact Or.inl (out 61 71 (by decide) (by decide) (by decide) ord)
    · exact Or.inl (out 61 73 (by decide) (by decide) (by decide) ord)
    · exact Or.inl (out 71 73 (by decide) (by decide) (by decide) ord)
  · change (R.filter (fun r=>9∣r+1)).card=0 at cnt
    simp only [residualTriples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Or.inl (out 61 73 (by decide) (by decide) (by decide) ord)
    · exact Or.inr (Or.inr ⟨no_nine cnt,prefix_filter (by decide) (by decide) ord⟩)

end OMA.FortySevenThirdPhysical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := OMA.FortySevenThirdPhysical.classify

