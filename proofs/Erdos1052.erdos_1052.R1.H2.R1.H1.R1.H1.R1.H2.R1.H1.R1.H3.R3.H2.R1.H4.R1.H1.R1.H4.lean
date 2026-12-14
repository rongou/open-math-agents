import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1

/-! The exponent-eleven case of Erdős #1052 with 37 present and first residual primes 23 and 47.

RGerhardt-Pressmind's reduction #50486 gives the exact residual equation. The finite
successor search here extends the 37-present census, credited under #43647. The
individual path and Mersenne bounds follow the earlier work of studer and MatriX-,
including #42675. The normalizations use #35627 and #41536 and the source rules by
adammcarter and Dugongue. All numerical exclusions are ordinary kernel deductions.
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
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

def threshold : ℕ := 2^262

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


section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, z =>
    if z ≤ hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo < p && accept p then p :: tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z => z-1)).filter
      (fun p => decide (lo < p ∧ p ≤ hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z ≤ hi+1
    · have hle : z-1 ≤ hi := by omega
      simp only [scan, doubles, h, if_true, List.map_cons, List.filter_cons, hle, and_true, ih]
    · simp only [scan, doubles, h, if_false, List.map_nil, List.filter_nil]

private theorem doubles_mono {H1 H2 : ℕ} (hle : H1 ≤ H2) :
    ∀ k z x, x ∈ doubles H1 k z → x ∈ doubles H2 k z := by
  intro k
  induction k with
  | zero => intro _ _ h; simp [doubles] at h
  | succ k ih =>
    intro z x hx
    by_cases h1 : z ≤ H1
    · have h2 : z ≤ H2 := h1.trans hle
      simp only [doubles, h1, h2, if_true, List.mem_cons] at hx ⊢
      rcases hx with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (ih (2*z) x htail)
    · simp only [doubles, h1, if_false, List.not_mem_nil] at hx

private theorem doubles_le {H k z x : ℕ} (hx : x ∈ doubles H k z) : z ≤ x ∧ x ≤ H := by
  induction k generalizing z with
  | zero => simp [doubles] at hx
  | succ k ih =>
    by_cases h : z ≤ H
    · simp only [doubles, h, if_true, List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact ⟨le_rfl, h⟩
      · obtain ⟨a, b⟩ := ih htail; omega
    · simp only [doubles, h, if_false, List.not_mem_nil] at hx

namespace RowCache

inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat × List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi, ps)

private def row (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def leaf (d k : Nat) (exps : List Nat) : Cache := row d k exps .nil .nil

def checkKeep : Nat → Nat → Nat → List Nat → List Nat → Bool
  | _, _, 0, ps, _ => ps.isEmpty
  | z, hi, fuel + 1, ps, ws =>
    if z ≤ hi + 1 then
      let p := z - 1
      match ps with
      | q :: qs =>
        if q == p then checkKeep (2*z) hi fuel qs ws
        else
          match ws with
          | [] => false
          | w :: ws' =>
            if 1 < w && w < p && p % w == 0 then checkKeep (2*z) hi fuel (q :: qs) ws'
            else false
      | [] =>
        match ws with
        | [] => false
        | w :: ws' =>
          if 1 < w && w < p && p % w == 0 then checkKeep (2*z) hi fuel [] ws'
          else false
    else ps.isEmpty

private theorem checkKeep_sound :
    ∀ (fuel z hi : Nat) (ps ws : List Nat),
      checkKeep z hi fuel ps ws = true →
      ∀ p, p ∈ (doubles (hi+1) fuel z).map (fun x => x - 1) → p.Prime → p ∈ ps := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ p hp _
    simp [doubles] at hp
  | succ fuel ih =>
    intro z hi ps ws hok p hp hpr
    by_cases hz : z ≤ hi + 1
    · simp only [doubles, hz, if_true, List.map_cons, List.mem_cons] at hp
      unfold checkKeep at hok
      simp only [hz, if_true] at hok
      cases ps with
      | nil =>
        cases ws with
        | nil => simp at hok
        | cons w ws' =>
          dsimp only at hok
          split at hok
          · rename_i hdiv
            rcases hp with rfl | htail
            · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
              exact absurd hpr (Core243Event.divisorReject_sound (a := w) (by simp [Core243Event.divisorReject, hdiv.1.1, hdiv.1.2, hdiv.2]))
            · exact ih (2*z) hi [] ws' hok p htail hpr
          · simp at hok
      | cons q qs =>
        dsimp only at hok
        by_cases hq : q = z - 1
        · subst hq
          simp only [beq_self_eq_true, if_true] at hok
          rcases hp with rfl | htail
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih (2*z) hi qs ws hok p htail hpr)
        · have hne : (q == z - 1) = false := by simp [hq]
          simp only [hne, Bool.false_eq_true, if_false] at hok
          cases ws with
          | nil => simp at hok
          | cons w ws' =>
            dsimp only at hok
            split at hok
            · rename_i hdiv
              rcases hp with rfl | htail
              · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
                exact absurd hpr (Core243Event.divisorReject_sound (a := w) (by simp [Core243Event.divisorReject, hdiv.1.1, hdiv.1.2, hdiv.2]))
              · exact ih (2*z) hi (q :: qs) ws' hok p htail hpr
            · simp at hok
    · simp only [doubles, hz, if_false, List.map_nil, List.not_mem_nil] at hp

def validateWith : Cache → List (List Nat) → Option (List (List Nat))
  | .nil, wss => some wss
  | .node d hi ps l r, ws :: wss =>
    if 0 < d && checkKeep (2*d) hi 128 ps ws then
      match validateWith l wss with
      | some wss1 => validateWith r wss1
      | none => none
    else none
  | .node _ _ _ _ _, [] => none

def Valid (t : Cache) : Prop :=
  ∀ d hi ps, lookup d t = some (hi, ps) →
    ∀ p, p ∈ (doubles (hi+1) 128 (2*d)).map (fun x => x - 1) → p.Prime → p ∈ ps

private theorem valid_of_validateWith :
    ∀ (t : Cache) (wss rem : List (List Nat)),
      validateWith t wss = some rem → Valid t := by
  intro t
  induction t with
  | nil =>
    intro _ _ _ d _ _ hl
    simp [lookup] at hl
  | node v hi ps l r ihl ihr =>
    intro wss rem hv
    cases wss with
    | nil => simp [validateWith] at hv
    | cons ws wss' =>
      unfold validateWith at hv
      split at hv
      · rename_i hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        cases hvl : validateWith l wss' with
        | none => simp [hvl] at hv
        | some wss1 =>
          simp only [hvl] at hv
          have vl := ihl wss' wss1 hvl
          have vr := ihr wss1 rem hv
          intro d hi' ps' hl
          unfold lookup at hl
          split at hl
          · exact vl d hi' ps' hl
          · split at hl
            · exact vr d hi' ps' hl
            · have hdv : d = v := by omega
              subst hdv
              simp only [Option.some.injEq, Prod.mk.injEq] at hl
              rcases hl with ⟨rfl, rfl⟩
              exact checkKeep_sound 128 (2*d) hi ps ws hchk.2
      · simp at hv

private theorem valid_node {d k : Nat} {exps ws : List Nat} {l r : Cache}
    (ok : (0 < d && checkKeep (2*d) (2^(k+1)*d-2) 128 (exps.map (fun j => 2^j*d-1)) ws) = true)
    (vl : Valid l) (vr : Valid r) : Valid (row d k exps l r) := by
  intro x hi' ps' hl
  unfold row lookup at hl
  split at hl
  · exact vl x hi' ps' hl
  · split at hl
    · exact vr x hi' ps' hl
    · have hxd : x = d := by omega
      subst hxd
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact checkKeep_sound 128 (2*x) (2^(k+1)*x-2) (exps.map (fun j => 2^j*x-1)) ws ok.2

private def rowTree128 : Cache := (row 333 3 [3] (row 111 6 [2,3,6] (row 53 38 [2,6,8] (row 9 12 [1,3,7] (row 3 45 [1,2,3,4,6,7,11,18,34,38,43] (leaf 1 61 [1,2,3,5,7,13,17,19,31,61]) .nil) (row 37 36 [1] (leaf 31 13 [1,5,7,11,13]) .nil)) (row 73 42 [7,11,19] (row 71 24 [2,14] (leaf 61 46 [3,5,9,13,17,19,25,39]) .nil) (leaf 93 5 [3,4]))) (row 211 42 [1,13,23,37] (row 183 20 [4,11] (row 159 8 [1,4,5] (leaf 127 43 [25]) .nil) (leaf 191 40 [])) (row 283 32 [11] (row 279 3 [1] (leaf 219 23 [7]) .nil) (leaf 317 16 [6])))) (row 657 6 [5] (row 477 4 [1,2] (row 421 38 [7,11,13,17,19] (row 383 36 [2,8,12,16] (leaf 381 32 [1,2,7,9,11,17,21,27]) .nil) (leaf 443 4 [])) (row 573 6 [3,6] (row 549 6 [1,3,4] (leaf 487 22 [5]) .nil) (leaf 633 27 [2,7,10]))) (row 1143 5 [4] (row 991 4 [3] (row 951 4 [1,2,3] (leaf 761 46 [22,30,38]) .nil) (leaf 1097 5 [4])) (row 1151 24 [2,10] (row 1149 5 [1,5] (leaf 1147 1 [1]) .nil) (leaf 1263 12 [2,3,6,12])))))
private def wsTree128 : List (List Nat) := [[5,11],[13,5,53],[3,3,7,3,3,3,7,3,13,3,11,3,7,3,163,3,29,3,7,3,11,3,47,3,7,3,11953,3,37,3,7,3,13,3,647],[5,11,7,5,7,17,5,7,191],[5,13,5,37,11,5,23,197,421,5,71,13,5,11,19,6563,5,1223,47,15683,5,431,101,11,5,53,23,5,577,144899,5,11,13,5],[3,3,3,7,3,23,3,3,7,3,3,3,7,3,47,3,31,3,7,3,233,3,3,7,3,31,3,223,3,7,3,13367,3,431,3,7,3,10610063,3,127,3,7,3,6361,3,23,3,7,3,179951,3],[3,5,3,7,3,5,3,19,3,5,3,47,3,5,3,7,3,5,3,61,3,5,3,29,3,5,3,7,3,5,3,1439,3,5,3],[3,13,3,3,3,59,3,3],[5,3,11,3,5,3,3,5,3,3,5,3,41,3,5,3,3,5,3,11,3,5,3,277,3,5,3,23,3,5,3,41,3,5,3,59,3,5,3],[3,3,5,3,7,3,5,3,23,3,5,3,3,5,3,7,3,5,3,821,3,5],[11,3,3,3,37,3,3,11,3,3,991,3,3,3,11,3,29,3,3,103,3,353,3,11,3,47,3,1187,3,2157709,3,3,11,3,37,3,485423,3],[5,7,5],[3,7,3,43,3,113,3,7,3,193,3,3,7,3,19,3,11,3,7,3,3,29,3,7,3,11,3,23,3,7,3,19,3,3,7,3,463,3],[5,17,7,5,7,59,79,5,17,7,5,47,7,43,5,7,73,67],[5,31,5,47,13],[11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,113,3,5,3,7,3,5,3,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,11,3,5],[3,7,3,5,3,17,3,5,3,131,3,5,3,7,3,5,3,11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,3209,3,5,3,7,3,5],[5,3,31,3,5,3,11,3,5,3,3,5,3,167,3,5,3,14401,3,5,3,31,3,5,3,11,3,5,3,149,3],[5,23],[19,5,17,31,7,5,7,31,5,7,23,797,5,11,2837,7,5,17,7,467,5,7],[3,7,3,11,3,3,7,3,43,3,263,3,7,3,23],[13,37,5,23,19],[5,13],[29,3,7,3,19,3,3,7,3,3,3,7,3,3,3,7,3,19,3,38921,3,7,3,29,3,346169,3,7,3,74201,3,619,3],[3,3,11,3,127,3,3,173,3,3,11,3,3,131,3,127,3,29,3,11,3,29959,3,77617,3,59,3,571,3,11,3,83],[11,5,73,37,5,13,5,11,73,23,5,19,109,5,13,11,5,149,23,5,7559,103,853,5],[3,7,3,19],[5,29,89,5],[5,11,5],[7,3,5,3,3,5,3,23,3,5,3,7,3,5,3,47,3,5,3,19,3],[5,61,13,5,17,131,5,11,23,5,17,1249,13,5,3853,107,29,5,17,23,41,5,199,28793],[5,7,41,5],[7,3,3],[5],[3,17,3,5,3,113,3,5,3,17,3,5,3,37,3,5,3,17,3,5,3,3,5,3,17,3,5,3,3,5,3,17,3,5,3,3,5,3,17,3,5,3,79],[3,41,3,3],[3,3,5,3,19,3,5,3,3,5,3,53,3,5,3,31,3,5,3,23,3,5],[5,7,31],[],[5,11,5,41,367,5,19,13]]
private def rowTree129 : Cache := (row 3869 17 [8] (row 2297 7 [2] (row 1961 3 [] (row 1643 1 [] (row 1531 38 [1,5,7,11,21,25] (leaf 1523 31 [2,14,24]) .nil) (row 1951 33 [3,7,11,17,21,23,27,29,33] (leaf 1899 4 [1]) .nil)) (row 2263 6 [] (row 2257 9 [1,5] (leaf 2201 2 [2]) .nil) (leaf 2283 8 [4,7,8]))) (row 3061 25 [1] (row 2627 5 [] (row 2543 4 [] (leaf 2531 11 [6]) .nil) (leaf 2927 15 [4])) (row 3763 5 [3] (row 3391 26 [1,3,9,15,19,25] (leaf 3233 15 [6,12,14]) .nil) (leaf 3789 3 [1])))) (row 4603 16 [] (row 4453 33 [7] (row 4331 3 [] (row 3967 26 [1,5,9,17] (leaf 3937 6 [1]) .nil) (leaf 4383 2 [])) (row 4583 3 [] (row 4569 6 [1,3] (leaf 4513 3 []) .nil) (leaf 4593 26 [2,8,14,19,26]))) (row 5843 4 [2,4] (row 5087 3 [2] (row 5051 22 [18] (leaf 4699 29 [1,3,15]) .nil) (leaf 5183 8 [2,6])) (row 6121 38 [1,7,11,19,33,35,37] (row 6091 30 [5,11,19,23,29] (leaf 5853 15 [7,14]) .nil) (leaf 6143 35 [2,8,12,14])))))
private def wsTree129 : List (List Nat) := [[3,5,3,103,3,5,3,3,5,3,157,3,5,3,101,3],[3,3,11,3,7,3],[3,11,3],[3],[3,37,3,3,3,11,3,3,563,3,23,3,67,3,11,3,3,547,3,3,2099,3,11,3,1598827,3,331,3,47,3,23,3],[3,3,7,3,11,3,31,3,7,3,107,3,3,7,3,31,3,67,3,7,3,3,11,3,7,3,71,3],[47,3,3,149,3,3,967,3,3,19,3,3109,3,3,7417,3,3,3,29,3,3,3,19,3],[5,11,23],[5,3,43,3,5,3],[3,5,3,3,5,3,11],[3],[5,23,7,5,7],[3,47,3,7,3,13,3,661,3,7,3,83,3,887,3,7,3,13,3,23,3,7,3,43],[3,7,3,11,3],[3,7,3,23],[3,53,3,5,3,3,5,3,7,3],[3,23,3,3,7,3,163,3,11,3,7,3,59,3],[5,3,3,5],[3,3,13,3,37,3,3,47,3,17,3,3,13,3,3,17,3,647,3,3],[3,67,3,13,3,3,71,3,857,3,3,3],[5,17],[5,3,23,3,5,3,7,3,5,3,29,3,5,3,5477,3],[5,3,7,3,5,3,3,5,3,127,3,5,3,7,3,5,3,67,3,5,3,859,3,5,3,7,3,5,3,937,3,5],[3,17,3],[3,5,3,3,5,3,3,5,3,11,3,5,3,3,5,3,353,3,5,3,19,3],[3,5,3,11,3],[5,47],[3,23,3],[5,41,293,5],[5,3,79],[5,7,43,5,7,23,5,13,11,7,5,7,47,5,7,41,5,13,71,7,5],[3,3],[3,3],[3,89,3,5,3,29,3,5,3,7,3,5,3,19,3,5,3,3,5,3,7],[3,3,7,3,13,3,11,3,7,3,211,3,3,7,3,11,3,26489,3,7,3,521,3,5153,3,7],[3,3,13,3,3,23],[3,23,3,13,3,3,379,3,3,233,3,11813,3,13,3,3,21227,3,19,3,23,3,29,3,13,3,59,3,3,3,3],[13,3,7,3,3,11,3,7,3,3,13,3,7,3,11,3,3,7,3,3,13,3,7,3,3],[5,41,7,37,5,7,13,5,11,83,7,5,7],[3,3,7,3,11,3,3,7,3,3,3,7,3,839,3,29,3,7,3,797,3,11,3,7,3,1457891,3,23,3,7,3]]
private def rowTree64 : Cache := row 1461 5 [2,5] rowTree128 rowTree129
private def rowTree130 : Cache := (row 10471 12 [11] (row 9017 3 [2] (row 7873 10 [3] (row 7593 2 [] (row 6781 20 [5,13] (leaf 6731 29 [6]) .nil) (row 7807 13 [] (leaf 7747 26 [1,13]) .nil)) (row 8773 5 [3] (row 8191 45 [1,5,7,37,41] (leaf 7933 25 [3,7]) .nil) (leaf 8781 2 []))) (row 9343 34 [15] (row 9187 6 [5] (row 9183 5 [] (leaf 9137 6 [4,6]) .nil) (leaf 9271 30 [1,3,15])) (row 10123 30 [] (row 10103 13 [] (leaf 9397 12 [1,9]) .nil) (leaf 10173 2 [])))) (row 15153 1 [] (row 13051 4 [] (row 12241 26 [1,3,5,7,13,17,19] (row 11651 15 [] (leaf 11607 1 []) .nil) (leaf 12871 27 [1,3,13,17,25])) (row 13943 20 [4,6,12,18] (row 13567 35 [25] (leaf 13359 12 [1,3,7]) .nil) (leaf 14981 1 []))) (row 15607 32 [5] (row 15577 2 [1] (row 15493 25 [7] (leaf 15403 29 [11,27]) .nil) (leaf 15583 33 [7,31])) (row 17559 1 [1] (row 17263 15 [7] (leaf 16381 40 [11]) .nil) (leaf 18273 14 [2,4,10])))))
private def wsTree130 : List (List Nat) := [[43,3,211,3,11,3,13,3,1051,3,3],[3,3],[5,3,3,5,3,11,3,5,3],[5,11],[71,3,17,3,3,109,3,13,3,17,3,3,163,3,659,3,17,3],[3,13,3,5,3,3,5,3,7,3,5,3,13,3,5,3,31,3,5,3,7,3,5,3,13,3,5,3],[13,3,5,3,7,3,5,3,773,3,5,3,13],[3,5,3,157,3,5,3,41,3,5,3,3,5,3,2137,3,5,3,10369,3,5,3,727,3],[5,3,3,5],[3,7,3,3,3,7,3,1531,3,11,3,7,3,19,3,33601,3,7,3,11,3,23,3,7,3,503,3,587,3,7,3,19,3,3,7,3,3,11,3,7],[5,3,3,5,3,3,5,3,7,3,5,3,67,3,5,3,11,3,5,3,7,3,5],[17,11],[5,3,41,3,5,3,331,3,5,3,19,3,5,3,3,5,3,1129,3,5,3,41,3,5,3,983,3,5,3,479,3,5,3],[19,3,5,3,3],[5,23,13,11,5],[3,7,3,3],[3,3,241,3,523,3,19,3,13,3,41,3,3,571,3,31,3,23,3,13,3,47,3,19,3,31,3],[5,3,7,3,5,3,19,3,5,3,337,3,5,3,7,3,5,3,3779,3,5,3,397,3,5,3,7,3,5,3],[3,7,3,109,3,11,3,7,3,269,3,223,3],[3,5,3,13,3,5,3,3,5,3],[5,7],[5],[43,3,131,3],[3,3,3,3,13,3,1307,3,3,47,3,3,3,13,3,29,3,53,3],[3,29,3,5,3,43,3,5,3,67,3,5,3,47,3],[139],[3,3,71,3,17,3,83,3,389,3,3,17,3,3,277,3,1913,3,17,3,3,673],[3,43,3,3,3,29,3,461,3,3,19,3,43,3,3,59],[43,3,5,3,191,3,5,3,7,3,5,3,331,3,5,3,463,3,5,3,7,3,5,3,3,5,3,43,3,5,3,7,3,5],[5,211,293,5,163,13,5,139,2417],[3],[7,3,5,3,3,5,3,59,3,5,3,7,3,5,3,89,3,5,3,16661,3,5,3,7,3,5,3,5119,3,5,3],[3],[5,3,41,3,5,3,3,5,3,7,3,5,3,19,3,5,3,79,3,5,3,7,3,5],[5,3,149,3,5,3,23,3,5,3,3,5,3,151,3,5,3,877,3,5,3,230611,3,5,3,3,5],[5,3,7,3,5,3,3,5,3,139,3,5,3,7,3,5,3,89,3,5,3,11,3,5,3,7,3,5,3,3,5],[],[5,3,7,3,5,3,3,5,3,229,3,5,3,7],[181,3,7,3,19,3,233,3,7,3,3,1381,3,7,3,7247,3,11,3,7,3,19,3,18719,3,7,3,11,3,559201,3,7,3,5416303,3,8338021,3,7,3],[5,17,5,43,53,251,5,17,61,5,151]]
private def rowTree131 : Cache := (row 26717 13 [2,12] (row 23141 7 [] (row 20193 1 [] (row 18541 34 [7,9,13,15,17,23,27,29] (row 18429 1 [1] (leaf 18371 25 [2,6,14,18,22]) .nil) (row 19337 4 [2,4] (leaf 18793 10 [3]) .nil)) (row 20659 9 [9] (row 20299 4 [1,3] (leaf 20287 30 [5]) .nil) (leaf 20731 17 [11]))) (row 24571 34 [5,23] (row 24257 28 [4,12] (row 23363 6 [6] (leaf 23241 13 [5]) .nil) (leaf 24481 29 [9,13,15])) (row 25741 29 [1,13,19] (row 25681 14 [1,11] (leaf 24573 23 [3,16]) .nil) (leaf 25811 6 [])))) (row 34577 5 [] (row 28029 29 [5,7,25] (row 27813 14 [] (row 27127 34 [33] (leaf 26797 31 [1]) .nil) (leaf 27959 22 [8])) (row 30733 18 [3,7,11] (row 29891 1 [] (leaf 28031 26 [6,10,14]) .nil) (leaf 31231 30 []))) (row 37591 9 [1,7] (row 36527 6 [] (row 35941 16 [1,7,13,15] (leaf 35551 6 [3]) .nil) (leaf 36723 17 [2,10])) (row 40333 6 [] (row 40259 7 [4] (leaf 38613 13 []) .nil) (leaf 40597 4 [])))))
private def wsTree131 : List (List Nat) := [[3,3,11,3,157,3,113,3,37,3,3],[3,151,3,5,3,17,3],[5],[11,3,23,3,29,3,3,3,11,3,3,3,3,3011,3,11,3,3,23,3,3,3,11,3,29,3],[],[3,3,5,3,3,5,3,11,3,5,3,3,5,3,3,5,3,3,5,3],[3,3],[5,3,3,5,3,97,3,5,3],[79,3,29,3,7,3,157,3],[3,3],[13,3,5,3,3,5,3,7,3,5,3,13,3,5,3,12049,3,5,3,7,3,5,3,13,3,5,3,19,3],[7,3,11,3,17,3,7,3,1811,3,3,7,3,97,3,19],[157,3,7,3,3,11,3,7,3,2213,3,47,3,7,3,11,3,8039,3,7,3,3,29,3,7,3,3491,3,277,3,7,3],[3,7,3,3,13,3,7,3,29,3,3,7,3,53,3,13,3,7,3,199,3,65581,3,7,3,563],[3,113,3,7,3],[53,13,7,5,7,17,5,7,223,239,5,37],[11,3,151,3,7,3,37,3,3,7,3,3,3,7,3,22147,3,11,3,7,3,233,3,59,3,7],[3,43,3,7,3,19,3,23,3,7,3,3,157,3,7,3,3,823,3,7,3,19,3,1637,3,7],[3,11,3,233,3,13,3,103,3,3,11,3],[5,227,19,5,23,61,13,5,787,1201,6761,5,103,11,5,30431,1237,13,5,19,13103],[3,7,3,5,3,11],[3,13,3,7,3],[29,5,7,277,5,163,7,5,37,7,2711,5,7,19,47,5,131,11,7,5,53,7,5,7,257,29],[5,7,101,43,5,11,13,7,5,107,7,89,5,7],[227,3,5,3,7,3,5,3,31,3,5,3,179,3,5,3,7,3,5,3,29,3,5,3,103,3,5,3,7,3,5,3,3],[3,5,3,109,3,5,3,7,3,5,3,131,3,5,3,1039,3,5,3,7,3,5,3,43,3,5,3,1609,3,5],[3,5,3,13,3,5,3,3,5,3,7,3,5,3,13,3,5,3,1933,3,5],[5,3,3,5,3,3,5,3,3,5,3,11,3,5,3],[3],[3,11,3,5,3,3,5,3,3,5,3,3,5,3,113,3,5,3,11,3,5,3,347],[7,3,13,3,97,3,7,3,11,3,19,3,7,3,13,3,149,3,7,3,1571,3,17,3,7,3,13,3,11,3],[3,7,3,211,3,3,7],[3,13,3,53,3,7],[3,19,3,29,3,3,4597,3,293,3,3,3],[97,3,3,11,3],[5,7,367,5,7,19,53,5,421,7,5,43,7,11,5],[5,3,11,3,5,3],[3,5,3,3,5,3],[5,11,7,67,5,7,43,13,5,691,6337,7,5],[7,3,5,3]]
private def rowTree65 : Cache := row 18363 10 [7] rowTree130 rowTree131
private def rowTree32 : Cache := row 6541 1 [] rowTree64 rowTree65
private def rowTree132 : Cache := (row 71881 22 [9] (row 53467 12 [] (row 48767 33 [6,26] (row 46821 15 [] (row 46479 17 [1,3,7,13,15] (leaf 46421 14 [2,6]) .nil) (row 48641 18 [] (leaf 46831 17 [13]) .nil)) (row 51361 5 [] (row 49143 22 [3] (leaf 48991 35 [9,21]) .nil) (leaf 51481 24 [7,11,21]))) (row 59713 24 [] (row 55553 27 [] (row 53887 26 [1] (leaf 53593 29 [11,19]) .nil) (leaf 55623 19 [7])) (row 62983 9 [] (row 61849 10 [] (leaf 60547 3 []) .nil) (leaf 63463 29 [])))) (row 80391 15 [1] (row 73483 30 [3,15] (row 73153 22 [] (row 73091 21 [2] (leaf 72223 6 []) .nil) (leaf 73443 13 [6,11])) (row 77043 2 [] (row 75181 16 [5,7] (leaf 74167 29 [13,21]) .nil) (leaf 77223 10 [6,7]))) (row 81143 19 [8] (row 80831 9 [] (row 80813 21 [2,12,18] (leaf 80411 16 []) .nil) (leaf 81023 20 [10])) (row 92903 7 [] (row 92199 2 [] (leaf 84023 3 []) .nil) (leaf 92957 16 [6])))))
private def wsTree132 : List (List Nat) := [[233,3,11,3,227,3,47,3,3,3467,3,11,3,401,3,41,3,29,3,806483,3],[61,3,5,3,13,3,5,3,7,3,5,3],[3,97,3,41,3,3,11,3,13,3,547,3,929,3,269,3,11,3,359,3,13,3,41,3,3,11,3,1543,3,47,3],[29,19,463,5,199,11,23,5,13,41,419,5,349,103,6547],[5,37,43,5,11,433,5,29,109,5,17,179],[3,3,5,3,3,5,3,7,3,5,3,953],[3,53,3,5,3,17,3,5,3,83,3,5,3,17,3,5,3,19],[229,3,7,3,41,3,19,3,7,3,157,3,3,7,3,743],[139,3,251,3,7],[5,17,37,5,41,29,13,5,17,11,31,5,109,1663,2141,5,17,39983,13,5,31],[13,3,349,3,29,3,11,3,3,23,3,13,3,53,3,11,3,104891,3,3,193,3,13,3,11,3,4651,3,23929,3,23,3,71],[19,3,37,3,73,3,3,79,3,3,1201,3,89,3,53,3,19,3,3,73,3],[5,3,541,3,5,3,19,3,5,3,109,3,5,3,337,3,5,3,941,3,5,3,61,3],[3,11,3,83,3,7,3,23,3,13,3,7,3,19,3,647,3,7,3,31,3,11,3,7,3,409,3],[3,5,3,19,3,5,3,7,3,5,3,107,3,5,3,1021,3,5,3,7,3,5,3,43,3],[5,3,7,3,5,3,103,3,5,3,3,5,3,7,3,5,3,3,5,3,163,3,5,3,7,3,5],[5,271,7,13,5,7,37,5,59,157,7,5,5431,7,13,5,7,19],[5,3,17,3,5,3,7,3,5],[7,3,11,3,37,3,7,3,13,3],[7,3,5],[5,3,7,3,5,3,17,3,5,3,373,3,5,3,7,3,5,3,59,3,5,3,17,3,5,3,7,3,5],[11,17,5,983,13,31,5,71,613,17,5,23,3373,47],[5,3,3,5,3,7,3,5,3,79,3,5,3,3,5,3,7,3,5,3,109,3,5,3,853,3,5,3],[5,3,599,3,5,3,17,3,5,3,13,3,5,3,17,3,5,3,317,3,5,3],[3,3,5,3,1103,3,5,3,7,3,5,3,769,3,5,3,179,3,5,3],[5,3,23,3,5,3],[5,263,11,113,5,13,31,5,4421,71,5],[5,31],[53,3,7,3,3,3,7,3,13,3,11,3,7,3],[19,3,5,3,7,3,5,3,41,3,5,3,3,5,3,7,3,5,3,3,5,3,937,3,5,3,7],[5,11,173,31,5,13,5,7489],[3,13,3,179,3,31,3,3,9011,3,163,3,13,3,31,3,41,3],[3,7,3,5,3,23,3,5,3],[3,3,19,3,449,3,73,3,43,3,3,139,3,283,3,3,22111,3],[3,7,3,5,3,157,3,5,3,11,3,5,3,7,3,5],[3,43,3,439,3,313,3,17,3,3,19,3,47,3,17,3,139,3,137],[3,23,3,83,3,1117,3],[97,5],[3,7,3],[3,71,3,7,3,3,17,3,7,3,41,3,14699,3,7]]
private def rowTree133 : Cache := (row 149503 34 [23] (row 111763 27 [] (row 103403 1 [] (row 97927 32 [9,21] (row 93693 18 [2,3,7,12,14] (leaf 93391 13 []) .nil) (row 102967 27 [] (leaf 98047 28 []) .nil)) (row 107773 28 [19] (row 106871 12 [] (leaf 106867 11 []) .nil) (leaf 111179 16 []))) (row 142423 21 [] (row 131071 39 [5,9,19,23] (row 126943 17 [7,11,15] (leaf 119143 11 []) .nil) (leaf 139263 2 [])) (row 146891 27 [2,6,14] (row 146177 13 [2,8,10] (leaf 145351 5 [1,3]) .nil) (leaf 146973 18 [2,8])))) (row 161983 8 [] (row 154443 20 [4,7,16] (row 154379 7 [4] (row 154083 1 [] (leaf 150343 23 [3]) .nil) (leaf 154391 2 [])) (row 160781 28 [18] (row 160779 17 [7,8,11,15] (leaf 160571 16 [14]) .nil) (leaf 161661 13 [2,3,11]))) (row 194437 22 [9] (row 185683 17 [11] (row 184763 3 [2] (leaf 162233 11 [2,10]) .nil) (leaf 186721 14 [5])) (row 195967 29 [] (row 195071 27 [6,22] (leaf 194911 29 [7,25]) .nil) (leaf 196583 20 [4,12])))))
private def wsTree133 : List (List Nat) := [[5,3,23,3,5,3,7,3,5,3,839,3,5,3,71,3,5,3,7,3,5,3,3,5,3,61,3,5,3,7,3,5,3],[5,3,7,3,5,3,31,3,5,3,13,3,5,3,7,3,5,3,163,3,5,3,13,3,5,3,7],[3],[7,3,5,3,13,3,5,3,3,5,3,7,3,5,3,13,3,5,3,3,5,3,7,3,5,3,13,3,5,3],[5,373,5,103,29,5,1429,11,5,67,19,5,1279],[7,3,29,3,53,3,7,3,1303,3,79,3,7],[7,3,5,3,1427,3,5,3,1879,3,5,3,7,3,5,3,6737,3,5,3,31,3,5,3,7,3,5],[157,3,5,3,17,3,5,3,53,3,5,3,17,3,5,3,97973,3,5,3,17,3,5,3,102562939,3,5,3],[5,3,7,3,5,3,3407,3,5,3,11,3,5,3,7,3,5,3,3,5,3,57829,3,5,3,7,3],[3,7,3,5,3,41,3,5,3,43,3,5],[13,3,5,3,769,3,5,3,11,3,5],[3,5,3,17,3,5,3,13,3,5,3,17,3,5,3,131],[5,3,7,3,5,3,227,3,5,3,11,3,5,3,7,3,5,3,379,3,5],[11,3,13,3,3,71,3,3,11,3,8941,3,13,3,61,3,3,11,3,3,311,3,13,3,37,3,11,3,367,3,1571,3,163,3,13],[5,3,211,3,5,3,3,5,3,3,5,3,3,5],[5,3,23,3,5,3,71,3,5,3,5081],[5,11],[3,3,5,3,3,5,3,13,3,5,3,3,5,3,97,3,5,3,13,3,5,3,23,3],[3,3,11,3,101,3,3,3,23,3],[3,3,13],[5,7,31,5,7,43,5,11149,23819,7,5,23,7,3691,5,7],[5,3,353,3,5,3,11,3],[5,7,17,5,19,7,5,31,7,11,5,7,31,5,61,17,7],[3,5,3,3,5,3],[5],[5,3,3,5,3,7,3,5,3,11,3,5,3,199,3,5,3,7,3,5,3,257],[3,547],[3,13,3,5,3,11,3,5,3,601,3,5,3,13,3,5,3,3,5,3,4241,3,5,3,11,3,5],[89,5,37,41,733,5,13,5,11,43,5,63781,23],[3,37,3,5,3,3413,3,5,3,839,3,5,3,3,5],[29,5,17,11,13,5,41,19,5,17],[19,3,5,3,17,3,5,3,3,5,3,17,3,5,3,2713,3,5,3,17,3],[5,3,7,3,5,3,19,3,5,3,3,5,3,7,3,5],[3,3],[3,3,947,3,7,3,41,3,3],[37,3,11,3,3,31,3,5099,3,13,3,11,3],[31,3,5,3,7,3,5,3,11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,89,3,5,3,7],[3,7,3,5,3,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,3,5,3,7,3],[457,3,113,3,313,3,3,11,3,13,3,1777,3,7741,3,23,3,11,3,139,3,13,3,3,29,3,11],[3,7,3,3,61,3,7,3,19,3,3,7,3,55163,3,283,3,7]]
private def rowTree66 : Cache := row 93017 5 [2] rowTree132 rowTree133
private def rowTree134 : Cache := (row 292367 8 [6] (row 247777 25 [5,25] (row 223453 12 [7] (row 216991 22 [1,5,11] (row 213671 9 [2,6] (leaf 206911 11 [5,9,11]) .nil) (row 223087 22 [9,17] (leaf 222501 8 [1,2,3,5]) .nil)) (row 245863 15 [] (row 240761 3 [2] (leaf 236009 9 []) .nil) (leaf 247543 15 [3]))) (row 289591 15 [7] (row 284407 3 [] (row 262111 30 [1,21] (leaf 249727 34 [9,13]) .nil) (leaf 286639 1 [1])) (row 291463 15 [] (row 290893 1 [] (leaf 290701 4 []) .nil) (leaf 292363 15 [])))) (row 323251 20 [11] (row 308901 22 [1,3,7,10] (row 303067 16 [9] (row 293781 25 [2] (leaf 292421 21 [2]) .nil) (leaf 308111 6 [6])) (row 321437 1 [] (row 321353 17 [2,6,8] (leaf 320381 21 [2,6,10]) .nil) (leaf 323041 24 [11]))) (row 371551 10 [7] (row 368723 4 [4] (row 336019 3 [] (leaf 335289 2 [1]) .nil) (leaf 370607 3 [])) (row 372067 3 [] (row 371831 10 [6] (leaf 371729 3 []) .nil) (leaf 372641 17 [10])))))
private def wsTree134 : List (List Nat) := [[3,13,3,11,3,3,17],[277,3,5,3,3,5,3,11,3,5,3,353,3,5,3,110321,3,5,3,4951,3,5,3],[5,3,631,3,5,3,3,5,3,199,3],[3,137,3,3,1913,3,13,3,3,151,3,641,3,23,3,787,3,13,3],[3,3,5,3,3,5,3],[227,3,23,3,3,863,3,3],[7,3,5,3,47,3,5,3,3,5,3,7,3,5,3,3,5,3,409,3],[5,19,13,5],[5,3,47,3,5,3,23,3,5,3,7,3,5,3,199],[3,3],[3,5,3,7,3,5,3,11,3],[5,3,3,5,3,31,3,5,3,7,3,5,3,11],[47,3,7,3,449,3,3,7,3,683,3,367,3,7],[7,3,5],[3,13,3,137,3,761,3,41,3,5197,3,71,3,13,3,131,3,28627,3,3,61,3,23,3,13,3,41,3],[19,3,5,3,7,3,5,3,3,5,3,3,5,3,7,3,5,3,59,3,5,3,29,3,5,3,7,3,5,3,109,3],[],[5,3,11,3,5,3,7,3,5,3,17,3,5,3,31],[5],[421,3,47,3],[5,3,7,3,5,3,13,3,5,3,431,3,5,3,7],[37,3,193,3,839,3,13,3,2111,3,3,7537,3,3329,3,23,3,13,3],[29,5,11,1867,5,13,97,5,193,59,11,5,47,60689,67,5,13,79],[11,3,5,3,7,3,5,3,3,5,3,17,3,5,3],[13,29,5,19,17,1699,5,67,23,293,5,13,17,947,5,487,11,97,5,23,17,19,5,13],[3,3,5,3,13,3,5,3,4007,3,5,3,17,3,5,3,13,3,5,3],[3,163,3,5,3],[3],[3,3,7,3,3,3,7,3,137,3,691,3,7,3],[3,3,5,3,3,5,3,3,5,3,67,3,5,3,139,3,5,3],[67,3,79,3,19,3,103,3,271,3,3,23,3,32369,3,1871,3,41,3,257,3,19,3],[31,3,953,3,13,3,3,149,3],[3,11,3],[23,3,1087],[5],[3,47,3],[13,3,5],[3,29,3,5,3,3,5,3,47],[3,5,3],[3,739,3,5,3,11,3,5,3,3,5,3,67,3,5,3]]
private def rowTree135 : Cache := (row 481451 4 [] (row 430657 18 [] (row 391711 24 [1,11,17] (row 374783 23 [4,6,22] (row 374771 19 [] (leaf 374723 12 [6,12]) .nil) (row 388747 12 [] (leaf 388111 27 [1,3,9,11,15]) .nil)) (row 410591 7 [2] (row 393213 19 [10,18,19] (leaf 393143 26 []) .nil) (leaf 411661 24 [3,23]))) (row 445001 7 [2,6] (row 434123 4 [] (row 433981 21 [3,9,13,15] (leaf 430783 18 []) .nil) (leaf 444643 19 [])) (row 448509 16 [8,9] (row 448439 26 [12,16] (leaf 446833 29 [15,27]) .nil) (leaf 476227 1 [])))) (row 524221 28 [19,27] (row 495179 23 [8] (row 491363 10 [2,4] (row 485327 1 [] (leaf 484571 2 []) .nil) (leaf 495013 6 [])) (row 499711 41 [7,27,31,33] (row 499651 32 [13,17,25,27,29] (leaf 499423 29 [7]) .nil) (leaf 503809 8 [5]))) (row 579109 1 [1] (row 569923 18 [] (row 565531 14 [] (leaf 524287 37 [1,5,29]) .nil) (leaf 569983 20 [])) (row 583309 9 [1,3,7] (row 581561 2 [] (leaf 579583 23 [3,11]) .nil) (leaf 583311 6 [5])))))
private def wsTree135 : List (List Nat) := [[3,11,3,5],[659,3,5,3,19,3,5,3,3373,3,5,3,11,3,5,3,109,3],[3,577,3,113,3,53,3,13,3,3,44699,3,37,3,3,73351,3,13,3,2246581,3],[3,59,3,3,3,17,3,71,3,37,3,7351,3,17,3,73,3,89,3,3],[3,41,3,5,3,23,3,5,3,11,3,5,3,61967,3,5,3,1117,3],[3,19,3,337,3,3,43,3,79,3],[199,3,5,3,7,3,5,3,13,3,5,3],[3,3,907,3,311,3,3,3,41,3,3,23,3,37,3,561083,3,53,3,61,3,1049],[3,3,5,3,11,3],[5,7,11,1873,5,233,97,7,5,7,1823,5,7,19,3259,5],[3,7,3,1019,3,2027,3,7,3,31,3,11,3,7,3,17,3,179,3,7,3,11,3,17,3,7],[41,3,3,1759,3,11,3,607,3,28949,3,109,3,43,3,11,3,71,3,41,3,3],[3,3,5,3,3],[3,29,3,7],[283,3,3,7,3,3547,3,3,7,3,3,3,7,3,256049,3,1492807],[5,3,211,3,5,3,19,3,5,3,13,3,5,3,37,3,5,3],[5,3,37,3,5,3,179,3,5,3,241,3,5,3,857,3,5,3,67],[11,5,17,13,31,5,67,5,11,41,53,5,31,13],[3,5,3,43,3,5,3,23,3,5,3,3,5,3,3,5,3,127,3,5,3,518767,3,5],[5,3,139,3,5,3,137,3,5,3,7,3,5,3,3,5,3,11,3,5,3,7,3,5,3,3,5],[23],[17,3,41,3,1447,3,29,3,17,3,43,3,37,3,73,3,17,3,3,1423,3,41,3,17,3,3],[3,5,3,13,3,5,3,3,5,3,11,3,5,3,13,3,5,3,67,3,5,3],[3,3,3,9739,3,11,3,37],[3],[3,197],[5,3,7,3,5,3],[53,3,317,3,7,3,3,9013,3,7,3,53281,3,23,3,7,3,54493,3,29,3,7,3,43,3,3,7,3,3,3,7,3,23,3,43,3,7],[181,3,53,3,29,3,5821,3,491,3,2797,3,3,19,3,3,1201,3,59,3,283,3,3,3,3,271,3],[5,3,7,3,5,3,3,5,3,13,3,5,3,7,3,5,3,41,3,5,3,13,3,5,3,7,3,5],[13,3,857,3,3,167,3],[],[5,3,17,3,5,3,7,3,5,3,17,3,5,3,401,3,5,3],[17,3,7,3,11,3,19,3,7,3,521,3,8527,3],[3,5,3,3,5,3,7,3,5,3,59,3,5,3,20897,3,5,3,7,3,5,3,67,3,5,3,3,5,3,7,3,5,3,605221],[5,3,7,3,5,3,29,3,5,3,271,3,5,3,7,3,5,3,25301,3],[3,3,157,3,3,79],[3,23],[5,3,3,5,3,7,3,5,3,3,5,3,17,3,5,3,7,3,5,3,17],[107,11,7,5,7]]
private def rowTree67 : Cache := row 373381 21 [11,19] rowTree134 rowTree135
private def rowTree33 : Cache := row 206851 11 [5,7] rowTree66 rowTree67
private def rowTree16 : Cache := row 46209 15 [7,15] rowTree32 rowTree33
private def rowTree136 : Cache := (row 663353 11 [6] (row 617597 3 [2] (row 587891 8 [] (row 584733 10 [10] (row 584707 7 [] (leaf 584651 17 [2]) .nil) (row 587863 28 [3] (leaf 587563 18 []) .nil)) (row 616283 6 [] (row 597943 28 [] (leaf 587901 9 [2,3,7,9]) .nil) (leaf 617503 5 []))) (row 646643 5 [] (row 641183 2 [] (row 638731 1 [1] (leaf 617801 21 []) .nil) (leaf 645871 10 [7])) (row 648931 9 [3,9] (row 648191 19 [2] (leaf 647681 15 [2,14]) .nil) (leaf 649183 23 [15])))) (row 749543 13 [6] (row 745597 6 [5] (row 743331 8 [] (row 738979 7 [] (leaf 737519 1 []) .nil) (leaf 743711 12 [])) (row 749181 8 [1] (row 747233 20 [] (leaf 746701 9 []) .nil) (leaf 749183 12 [8]))) (row 783421 24 [3,19] (row 780161 20 [2,6] (row 777367 21 [1,9] (leaf 776221 29 [7,9,27]) .nil) (leaf 780287 19 [8,18])) (row 786333 14 [7] (row 786271 26 [11,17,25] (leaf 783487 24 []) .nil) (leaf 786431 27 [])))))
private def wsTree136 : List (List Nat) := [[3,17,3,11,3,3,73,3,17,3],[3,3],[3,59,3,5,3,227,3,5],[5,7,47,197,5,9293,13,7,5],[7,3,5,3,3907,3,5],[3,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3],[5,3,3,5,3,4973,3,5,3,211,3,5,3,953,3,5,3,152461,3,5,3,19,3,5,3,149,3],[5,3,149,3,5,3,7,3,5,3,13,3,5,3,3089,3,5,3],[3,67,3,17,3,37],[5,3,59,3,5,3,17,3,5,3,29,3,5,3,17,3,5,3,113,3,5,3,17,3,5,3,163,3],[11,5,19,191,5],[5,3,11,3,5],[3,13,3,7,3],[3,13],[],[3,7,3,5,3,17,3,5,3,149,3,5,3,7,3,5,3,5669,3,5,3],[11,3,13,3,7,3,3,41,3],[211,3,3,1597,3,11,3],[3,3,5,3,11,3,5,3,47,3,5,3,5743,3,5,3,59,3],[3,3,5,3,211,3,5,3,11,3,5,3,3],[5,3,11,3,5,3,59,3,5,3,13,3,5,3,3,5,3,19,3,5,3,11],[3,11,3,7,3,3,659,3,7,3,11,3],[11,3,5,3,3],[11,61,7,5,2423,7,173,5],[13,3,19,3,11,3,227],[3],[3,23,3,5,3,37,3,5,3,11,3,5],[73,31,5,17,19,5431,5],[3,11,3,7,3,23,3,337,3,7,3,11,3,79,3,7,3,19,3,67],[7,3,31,3,11,3,7,3,67],[3,41,3,37,3,7,3,3,79,3,7],[29,3,3,7,3,1777,3,176779,3,7,3,19,3,4909,3,7,3,3,199,3,7,3],[3,3,5,3,3,5,3,7,3,5,3,35731,3,5,3,743,3,5],[3,5,3,17,3,5,3,3,5,3,17,3,5,3,11,3,5,3,17],[11,3,103,3,41,3,3,3,11,3,1447,3,269,3,37,3,47,3,11,3,71,3,41,3,3,19],[3,937,3,7,3,17,3,3,7,3,13,3,17,3,7,3,3],[5,7,17,11,5,23,7,5,53,7,79,5,7],[89,3,13,3,9941,3,23,3,11,3,3,19,3,13,3,3,11,3,137,3,89,3,3],[373,3,5,3,17,3,5,3,97,3,5,3,17,3,5,3,43,3,5,3,17,3,5,3],[3,7,3,5,3,1289,3,5,3,211,3,5,3,7,3,5,3,29,3,5,3,113,3,5,3,7,3]]
private def rowTree137 : Cache := (row 1015423 5 [3] (row 893593 13 [] (row 861187 6 [1,5] (row 827587 16 [5] (row 825899 1 [] (leaf 821371 8 [1]) .nil) (row 854683 9 [] (leaf 850523 8 []) .nil)) (row 890003 5 [4] (row 868193 22 [2,20] (leaf 862207 23 [1,17]) .nil) (leaf 892351 13 [7]))) (row 970337 4 [] (row 952417 22 [] (row 939583 19 [7,19] (leaf 896927 18 [2]) .nil) (leaf 969123 13 [2,7])) (row 991489 2 [] (row 990463 13 [11] (leaf 990391 14 [9,13]) .nil) (leaf 999241 26 [5,9])))) (row 1139311 19 [3,5,15,19] (row 1120143 1 [] (row 1048573 30 [11,23] (row 1048447 29 [1,13,17] (leaf 1040257 27 [17]) .nil) (leaf 1106393 10 [2])) (row 1131001 18 [15] (row 1130989 15 [3,5] (leaf 1122661 9 [5]) .nil) (leaf 1137559 2 []))) (row 1166617 16 [5] (row 1163263 6 [] (row 1155547 14 [5,13] (leaf 1146373 2 []) .nil) (leaf 1163381 1 [])) (row 1175123 21 [2,14] (row 1169683 19 [15] (leaf 1169111 11 [10]) .nil) (leaf 1175133 11 [8,10])))))
private def wsTree137 : List (List Nat) := [[5,3,3,5],[5,3,7,3,5,3,11,3,5,3,71,3,5],[3,5,3,3],[13,3,5,3,3,5,3,11,3,5,3,13,3,5,3],[3],[3,13,3,23,3,97,3],[5,3,23,3,5,3,7,3,5],[3,7,3,89,3,1181,3,7],[3,7,3,3],[3,3,7,3,61,3,47,3,7,3,13,3,97,3,7,3,359,3,3,7],[3,5,3,89,3,5,3,13,3,5,3,23,3,5,3,3,5,3,13,3,5],[31,3,13,3,37,3,3,2617,3,29,3,109],[3,41,3,7],[7,3,5,3,13,3,5,3,17,3,5,3,7,3,5,3,13,3,5,3,59,3],[5,3,7,3,5,3,3,5,3,19,3,5,3,7,3,5,3],[3,3,11,3,1019,3,31,3,1373,3,37,3,11,3,59,3,31],[5,7,59,5,7,3371,5,11,139,7,5],[31,3],[5,3,19,3,5,3,13,3,5,3,3,5],[11,3,41,3,1153,3,181,3,3,11,3,3],[37,3,17,3,3,29,3,3,17,3,23,3,47,3,22303,3,17,3,19,3,445853,3,103,3],[349,3,3,3,11,3,79,3,19,3,23,3,3,11,3],[5],[5,3,7,3,5,3,13,3,5,3,3,5,3,7,3,5,3,13,3,5,3,3,5,3,7,3,5,3],[3,5,3,29,3,5,3,7,3,5,3,3,5,3,3,5,3,7,3,5,3,149,3,5,3,308813],[71,3,5,3,887,3,5,3,7,3,5,3,29,3,5,3,3,5,3,7,3,5,3,1949,3,5],[3,3,17,3,7,3,8747,3,83],[7,3,89,3,17,3,7,3,691,3,83,3,7,3,3,251,3],[31,3,3,3,4133,3,11,3,13,3,197,3,59],[13,3,7,3,3,269,3,7],[13,3],[7,3,5,3,3,5,3,17,3,5,3,7,3,5,3],[5,3,43,3,5,3],[107,3,5,3,3,5,3,7,3,5,3,3],[5,3],[3],[3,3,463,3,19,3,11,3,37,3,13,3,3,137,3,11,3,83,3],[5,3,17,3,5,3,7,3,5,3,17,3,5,3,3,5,3,7],[3,31,3,5,3,17,3,5,3,3],[5,11,7,311,5,7,19583,5,31]]
private def rowTree68 : Cache := row 821129 5 [] rowTree136 rowTree137
private def rowTree138 : Cache := (row 1493341 23 [5,7,11,17,19,21,23] (row 1288681 7 [3] (row 1234983 6 [] (row 1186561 26 [13,17,23,25] (row 1178623 11 [] (leaf 1175807 13 []) .nil) (row 1202743 17 [3] (leaf 1195813 22 [7]) .nil)) (row 1285411 19 [5] (row 1285201 17 [1,13] (leaf 1281523 11 [3,7,11]) .nil) (leaf 1285621 21 [5]))) (row 1298753 12 [4] (row 1295171 6 [6] (row 1293287 8 [6] (leaf 1291531 14 [11]) .nil) (leaf 1296173 19 [12,14])) (row 1479677 8 [] (row 1341083 9 [] (leaf 1329817 5 []) .nil) (leaf 1490707 4 [])))) (row 1568767 26 [5,17] (row 1499133 20 [10] (row 1498831 16 [5,7] (row 1498361 4 [] (leaf 1498269 22 [1,15,16]) .nil) (leaf 1498953 6 [4])) (row 1564481 13 [] (row 1554733 21 [7] (leaf 1554607 19 [1]) .nil) (leaf 1566847 20 []))) (row 1642363 6 [] (row 1572861 20 [1,9,11,19] (row 1572663 19 [] (leaf 1572607 31 [13]) .nil) (leaf 1634617 15 [13])) (row 1655243 15 [4] (row 1654747 7 [] (leaf 1642741 13 [7,9,13]) .nil) (leaf 1670107 6 [])))))
private def wsTree138 : List (List Nat) := [[29,3,13,3,3,3,41,3,3,263,3,13,3,3,3,3],[829,3,3,7,3,1789],[5,251,7,13,5,7],[41,3,71,3,257,3,313,3,11,3,883,3,3,61,3,3,11,3,41,3,3,3],[5,3,353,3,5,3,19,3,5,3,11],[3,31,3,13,3,19,3,397,3,457,3,31,3],[5,3,3,5,3,829,3,5,3,631,3,5,3,653,3,5],[5,3,541,3,5,3,3,5,3,347,3,5,3,433,3,5,3,19,3,5,3],[11,3,7,3,3,229,3,7,3,11,3,83,3,7,3,65629,3,70249],[3,7,3,19,3,23311,3,7,3,26347,3,3,7,3,239],[5,3,3,5,3,3,5,3],[37,3,7,3,3,89,3,7,3,2719,3,11,3,7,3,1297,3,402511,3,7],[3,31,3,3,7,3,41,3,59,3,7],[3,43,3,5,3],[3,7,3,787,3,3,7],[13,3,2153,3,11,3,47,3,91753,3,3,13,3],[3,79,3,7,3,5821,3,23,3,7,3,3,3,7,3,30241,3],[3,317,3,199,3,31,3,135721],[3,7,3,19,3,17,3,7,3],[17,3,5,3,1523],[769,3,5,3],[7,3,5,3,3,5,3,11,3,5,3,7,3,5,3,3,5,3,29,3,5,3,7,3],[5,1453,31,11,5,13,23,31,5,19,353,5,11,47,29,5,13,1597,373],[17,3,3371,3,3,3,17,3,21269,3,67,3,23,3],[3,881,3,5],[5,23,47,17,5,13,4621,1129,5,659,11,17,5,31,5,13,19,17,5],[5,19,7,5,7],[3,7,3,5,3,11369,3,5,3,61,3,5,3],[5,3,17,3,5,3,3,5,3,17,3,5,3,29,3,5,3,17,3,5],[3,5,3,11,3,5,3,311,3,5,3,17,3,5,3,149,3,5],[79,3,5,3,7,3,5,3,71,3,5,3,11,3,5,3,7,3,5,3],[5,3,1187,3,5,3],[23,47,5,19,17,29,5,13,5,23,17,211,5,113,11,5],[5,29,7,31,5,7,3089,11,5,163,19,7,5,31,7,207497,5,7,31],[761,3,5,3,12277,3,5,3,7,3,5,3,3,5,3,31,3,5,3,7,3,5,3,19,3,5,3,191,3,5],[11,3,5,3,4159,3,5,3,73,3,5,3,3,5],[3,7,3,3,17,3,7,3,23,3,11701,3,7,3],[11,3,5,3,131,3,5],[23,3,311,3,7,3,3,3,7,3],[457,3,5,3,11,3]]
private def rowTree139 : Cache := (row 1937863 5 [] (row 1770761 11 [] (row 1723009 12 [] (row 1709949 12 [7,11] (row 1709891 4 [] (leaf 1709769 7 []) .nil) (row 1722373 7 [3] (leaf 1709951 9 [2,6]) .nil)) (row 1728511 30 [5,17,19] (row 1728301 25 [] (leaf 1724413 18 []) .nil) (leaf 1736191 23 [7]))) (row 1793683 26 [3,11] (row 1784513 22 [18] (row 1780007 12 [12] (leaf 1780003 18 [7]) .nil) (leaf 1787113 19 [3,11])) (row 1874713 4 [] (row 1793983 12 [3] (leaf 1793829 1 [1]) .nil) (leaf 1879093 19 [15])))) (row 1994623 16 [7,11] (row 1980271 21 [5,11] (row 1971373 21 [] (row 1965451 5 [] (leaf 1956181 20 [9,15]) .nil) (leaf 1979041 20 [])) (row 1982941 8 [1] (row 1982089 13 [] (leaf 1980343 8 []) .nil) (leaf 1983103 19 []))) (row 2209663 16 [] (row 2096893 29 [] (row 2080387 20 [5,13] (leaf 2031103 23 [3]) .nil) (leaf 2209381 1 [])) (row 2245039 14 [5,11] (row 2240103 5 [3] (leaf 2228059 2 []) .nil) (leaf 2245601 2 [])))))
private def wsTree139 : List (List Nat) := [[5,3,13,3,5],[3,11,3,5,3,47,3,5,3,8741,3],[691,3,7,3,17,3,43,3,7,3,13,3],[13,5,67,19,11,5,109,257,5,1249],[3,19,3,5],[11,5,83,13,23,5,6841],[5,3,3,5,3,8009],[3,3,5,3,3,5,3],[37,3,7,3,3,17,3,7,3,1699,3,509,3,7,3,3,3,7,3,17,3,593,3,7,3,157,3],[23,3,7,3,967,3,29,3,7,3,157,3,43,3,7,3,47,3,2011,3,7,3,23,3,65867],[5,3,43,3,5,3,8317,3,5,3,13,3,5,3,181,3,5,3],[11,3,17,3,7,3,3,163,3,7,3,41,3,23,3,7,3,17,3,11,3,7],[5,3,3,5,3,151,3,5,3,3,5,3,139,3,5,3,13291,3,5,3,83,3,5,3],[3,1447,3,181,3,11,3,13,3,37,3,23,3,25801,3,11,3,3,13,3,2591],[3,137,3,11,3,19,3,373,3,199,3],[5,3,7,3,5,3,3,5,3,97,3,5,3,7,3,5,3],[5,3,3,5,3,29,3,5,3,3,5,3,23,3,5,3,103],[5,3,7,3],[5,3,3,5,3,211,3,5,3,7,3],[],[5,3,11,3,5,3,23,3,5,3,17,3,5,3,3,5,3,17],[5,3,7,3,5,3,3,5,3,3,5,3,7,3],[13,3,11,3,3,19,3,17,3,3,11,3,293,3,17,3,5843,3,109],[5,3,29,3,5,3,11,3,5,3,71,3,5,3,17,3,5,3,608117,3,5],[13,3,79,3,89],[29,3,11,3,17,3,13,3,3,503,3,11,3,3,5927,3,13,3],[1249,3,7,3,31,3,137,3,7,3,71,3,23,3,7,3,83,3,9803,3],[3,271,3,7,3,19031,3],[7,3,13,3,11,3,7,3,29,3,103,3,7],[5,3,7,3,5,3,79,3],[5,3,13,3,5,3,17,3,5,3,3217,3,5,3,13,3,5,3,31],[5,3,7,3,5,3,967,3,5,3,157,3,5,3,7,3],[5,3,7,3,5,3,13,3,5,3,21407,3,5,3,7,3,5,3,13,3,5,3,11,3,5,3,7,3,5],[113,3,5,3,3,5,3,7,3,5,3,3,5,3,31,3,5,3],[5,3,3,5,3,7,3,5,3,79,3,5,3,317,3,5,3,7,3,5,3,19],[89],[59,3,149,3,3,17,3,19,3,3,47,3],[5,17,271,5],[47,3],[3,41]]
private def rowTree69 : Cache := row 1696593 1 [] rowTree138 rowTree139
private def rowTree34 : Cache := row 1175743 15 [] rowTree68 rowTree69
private def rowTree140 : Cache := (row 2590723 17 [] (row 2373247 25 [1] (row 2338603 11 [] (row 2332101 3 [] (row 2331713 12 [2,4] (leaf 2318053 4 []) .nil) (row 2333117 8 [4,8] (leaf 2332853 7 [4]) .nil)) (row 2350463 3 [] (row 2350461 5 [5] (leaf 2350263 19 [4,6]) .nil) (leaf 2351603 7 []))) (row 2570401 11 [] (row 2471207 13 [2,8] (row 2471087 20 [14,20] (leaf 2405791 19 [1,9,13]) .nil) (leaf 2564311 7 [])) (row 2582851 9 [9] (row 2576941 8 [7] (leaf 2576449 21 [11]) .nil) (leaf 2586203 9 [])))) (row 2959163 8 [] (row 2623693 2 [] (row 2596523 4 [] (row 2592763 24 [3,19,23] (leaf 2591297 21 [4]) .nil) (leaf 2597123 3 [2])) (row 2659597 13 [13] (row 2659351 2 [] (leaf 2644069 3 []) .nil) (leaf 2680779 3 []))) (row 2980937 8 [4] (row 2974787 18 [6,8,18] (row 2971373 12 [6,10,12] (leaf 2970943 12 [3]) .nil) (leaf 2976353 3 [])) (row 2996537 17 [2,8,14] (row 2988451 14 [] (leaf 2986981 19 [3,9]) .nil) (leaf 2997723 5 [4])))))
private def wsTree140 : List (List Nat) := [[5,3,13,3,5,3,11719,3,5,3,7,3,5,3,13,3,5],[3,5,3,7,3,5,3,59,3,5,3,241,3,5,3,7,3,5,3,1877,3,5,3,1279],[5,3,7,3,5,3,71,3,5,3,17],[41,7,13],[3,3,3,1721,3,367,3,89,3,37],[5,3,41,3],[3,97,3,3,7193,3],[3,607,3,3,23,3],[3,359,3],[67,11,7,5],[5,11,293,5,13,23,5,17,41,11,5,127,6871,373,5,17,13],[3,7,3,5077,3,19,3],[29,3,7,3,5113,3,47,3,7,3,13],[3,3,7,3,53,3,3,7,3,21493,3],[3,11,3,23,3,499,3,17,3,67,3,11,3,3,17,3,313,3],[3,37,3,13,3,17,3,3,419,3,3,17,3,13,3,101627],[29,3,7,3,23,3,79],[19,3,11,3,13,3,5417,3],[79,3,31,3,41,3,3],[23,3,7,3,41,3,31,3,7,3,3,11,3,7,3,31,3,67,3,7],[3,43,3,7,3,1933,3,11,3],[3,23,3,7,3,13,3,3529],[5,3],[3,43,3,127],[5,3,3,5,3,11,3,5,3,31,3,5,3,271,3,5,3,3,5,3,3],[3,7,3,3,11,3,7,3,23,3,1009,3,7,3,11,3,19,3,7,3],[3,3],[11,3,5,3,41,3,5,3,103,3,5,3],[31,3],[19,3,7],[151,5,17],[3,11,3,3,7,3,47],[3,13,3,7,3,3,3,7,3,29,3,13,3,7,3],[3,59,3,11,3,3,79,3,3],[5,3,3,5,3,11,3,5,3,2113,3],[3,7,3],[3,3,751,3,11,3,3,19,3,29,3,3,11,3],[7,3,223,3,13,3,7,3,619,3,42923,3,7,3],[7,3,3,29,3,7,3,3,167,3,7,3,461,3,11,3,7],[5,11,7,5]]
private def rowTree141 : Cache := (row 3392967 9 [2,5,6,8] (row 3145341 17 [1,7] (row 3121087 20 [] (row 3120517 27 [1] (row 3109213 16 [] (leaf 3109087 16 []) .nil) (row 3120771 5 [3] (leaf 3120643 24 []) .nil)) (row 3137153 23 [6,10,14,20] (row 3135487 24 [5] (leaf 3128771 21 []) .nil) (leaf 3145327 15 [9]))) (row 3269173 10 [] (row 3269023 16 [7] (row 3145721 22 [6] (leaf 3145719 25 [1,11,13]) .nil) (leaf 3269107 19 [])) (row 3302347 4 [] (row 3293287 12 [] (leaf 3293077 19 [17]) .nil) (leaf 3388733 6 [4])))) (row 3550793 7 [2] (row 3448831 24 [17] (row 3445129 17 [] (row 3418663 11 [] (leaf 3393003 3 [2,3]) .nil) (leaf 3448411 8 [])) (row 3472771 19 [1,5,13] (row 3471847 9 [5] (leaf 3456391 25 [13]) .nil) (leaf 3541331 8 []))) (row 3578369 16 [] (row 3559991 21 [10] (row 3559937 8 [2,4] (leaf 3559683 17 []) .nil) (leaf 3576343 20 [19])) (row 3587711 17 [] (row 3587707 21 [5,17] (leaf 3587439 8 []) .nil) (leaf 3642493 7 [])))))
private def wsTree141 : List (List Nat) := [[7,5,7,5,71],[19,113,5,5821,1319,5,3929,11,47,5,181,93893,233,5,211],[7,3,5,3,1597,3,5,3,11,3,5,3,7,3,5,3,967,3,5,3],[3,5,3,103,3,5,3,7,3,5,3,6091,3,5,3,127703,3,5,3,7,3,5,3,1543,3,5],[5,3,17,3,5,3,11,3,5,3,7,3,5,3,37,3],[13,3,5,3,7,3,5,3,29,3,5,3,13,3,5,3],[829,17,5,31],[5,3,7,3,5,3,13,3,5,3,1999,3,5,3,7,3,5,3,13,3,5,3,4789777,3],[3,71,3,19,3,3,151,3,3,53549,3,3,167,3,10627,3,3,19,3],[23,3,5,3,3,5,3,461,3,5,3,107,3,5,3,251,3,5,3,19,3,5,3],[3,7,3,5,3,461,3,5,3,83,3,5,3,7,3,5,3,1483,3,5,3],[19,3,5,3,22613,3,5,3,3,5,3,89,3,5],[5,3,67,3,5,3,3359,3,5,3],[5,3,317,3,5,3,3,5,3,7,3,5,3,11,3],[3,19,3,5,3,3,5,3,227,3,5,3,1487,3,5,3,89,3,5,3,491],[5,13,53,19,5,967,47,349,5,84067,5,13,11,23,5,251,509,8971,5,19,9048337,4561],[11,3,5,3,7,3,5,3,31,3,5,3,19469,3,5,3,7,3,5],[101,3,5,3],[7,3,5,3,83,3,5,3,31,3,5,3],[7,3,5,3,10499,3,5,3,13,3,5,3,7,3,5,3,3,5],[3,13,3,3,17],[3,3,421,3,7,3],[241,3,7,3,643,3,37,3,7,3,223,3,1019,3,7,3,3,68903,3,7,3,353,3],[11,3,211,3,7,3,113,3,151,3,7,3,53,3,288053,3,7],[5,3,19,3,5,3,101,3,5,3,11],[5],[73,3,7,3,11,3,191,3],[3,7,3,3,5231,3,7,3,23,3,3,7,3,5261,3,503],[167,3,5,3,3,5,3,7],[569,3,7,3,41,3,17,3,7,3,43,3,3,7,3,4159,3,113,3,7,3,17,3,41],[3,1987,3,5,3,2659,3,5],[3,5,3,7,3,5,3,26261,3,5,3,11,3,5,3,7],[3,499,3,5,3,7,3,5,3,3,5,3,17,3,5,3,7,3,5,3],[3,3,3,15647,3,17],[5,13,7,29,5,7,17,1039,5,5573,11,7,5,13,7,12497,5],[5,3,7,3,5,3,17,3,5,3,79,3,5,3,7,3,5,3,3],[3,13,3,5,3,7,3,5,3,173,3,5,3,13,3,5,3],[7,3,5,3,3,5,3,11,3,5,3,7,3,5,3,3,5,3,67],[41,5,8221,11,7,5,751,7],[5,3,7,3,5,3,11]]
private def rowTree70 : Cache := row 3104887 18 [1] rowTree140 rowTree141
private def rowTree142 : Cache := (row 4600447 15 [5] (row 3965323 1 [] (row 3912151 26 [] (row 3876281 16 [2,10] (row 3874593 2 [] (leaf 3843811 7 [3,5,7]) .nil) (row 3903091 1 [] (leaf 3876491 11 []) .nil)) (row 3933751 17 [9,11] (row 3933403 18 [15] (leaf 3912289 22 [5]) .nil) (leaf 3933823 12 []))) (row 4194271 27 [3,15] (row 3989017 9 [] (row 3966337 19 [9] (leaf 3965881 8 [5]) .nil) (leaf 3995647 27 [])) (row 4550041 4 [3] (row 4524187 10 [] (leaf 4480023 4 [3]) .nil) (leaf 4586041 6 [])))) (row 4702903 29 [] (row 4666471 17 [1,15,17] (row 4663821 9 [] (row 4636663 21 [7] (leaf 4635823 14 []) .nil) (leaf 4664199 3 [])) (row 4700491 16 [7,11] (row 4700351 10 [2] (leaf 4674823 9 [7]) .nil) (leaf 4700541 7 [3]))) (row 4903851 6 [5] (row 4811581 17 [1,5] (row 4746493 22 [7] (leaf 4703207 12 []) .nil) (leaf 4849627 6 [])) (row 5165491 17 [] (row 4942403 9 [] (leaf 4942271 4 []) .nil) (leaf 5181257 16 [])))))
private def wsTree142 : List (List Nat) := [[13,3,5,3,3,5,3,17,3,5,3,13,3,5],[5],[17,3,4339,3,181,3,8081,3,17,3,241,3,19,3,73,3,17,3,59,3,389,3,23,3,17,3],[3,3,5,3,2609,3,5,3,3,5,3,683,3,5],[5,7],[17,3,3,3],[3719],[3,11,3,5,3,43,3,5,3,23,3],[19,3,433,3,37,3,11,3,3,3,2357,3,17,3,11],[5,3,113,3,5,3,13,3,5,3,97,3,5,3,3,5,3],[23,3,11,3,3,53,3,19,3,37,3,11,3,99289,3,239,3,1607,3,659,3],[5,3,97,3,5,3,251,3,5,3,31,3],[7,3,3,229,3,7,3,31,3,43,3,7,3,3,19,3,7,3,20333,3,31013,3,7,3,3229],[7,3,5,3,11,3,5,3,136861],[7,3,5,3,13,3,5,3,3,5,3,7,3,5,3,13,3,5],[29,3,11,3,3,17,3],[2647,3,5,3,23,3,5,3,659,3,5,3,11,3,5,3,643,3,5,3,9137,3,5,3,23107649,3,5],[31,3,3],[31,3,5,3,23,3,5,3,109,3],[5,7,11],[59,3,13,3,29,3],[5,3,11,3,5,3,71,3,5,3,7,3,5,3,8111,3,5,3,37,3,5,3,7,3,5,3,29,3,5],[3,11,3,151,3,18691,3,131,3,19,3,11,3,3],[173,19,7,5,347,7,11,5,7],[5,3,13,3,5,3,3,5,3,17,3,5,3,13,3,5,3,17,3,5],[5,3,1093,3,5,3,83,3,5,3,2111,3,5,3],[13,5,7],[53,3,193,3,17,3,3,23,3,3,17,3,47,3],[3,3,5,3,17,3,5,3,23],[5,3,101,3,5,3,3,5],[47,157,5,11,67,37],[37,47,7,5,7],[3,61,3,3,29,3,13,3,173,3,59,3,2887,3,19],[5,3,173,3,5,3,3,5,3,149,3,5,3,19,3,5,3,401,3,5,3],[3,11,3,109,3,17,3,83,3,89,3,11],[19,3,5,3,157,3],[373,3,29,3,7,3,13,3,19,3,7,3,107,3,23,3,7],[3,911,3,7,3,4231,3,11,3],[3,1291,3,5],[3,3643,3,7,3,197,3,11,3,7,3,4657,3,61,3,7]]
private def rowTree143 : Cache := (row 5949311 5 [] (row 5870003 6 [2] (row 5247103 9 [] (row 5191447 4 [1] (row 5185533 20 [8,16,19] (leaf 5184903 2 []) .nil) (leaf 5191621 7 [])) (row 5340169 6 [] (row 5318419 2 [] (leaf 5247313 11 []) .nil) (leaf 5361339 4 []))) (row 5914751 9 [] (row 5914541 6 [] (row 5914119 9 [1,4] (leaf 5899349 13 [8]) .nil) (leaf 5914679 13 [])) (row 5949247 8 [5] (row 5947537 6 [] (leaf 5946267 6 [5,6]) .nil) (leaf 5949309 14 [])))) (row 6241033 21 [] (row 5977481 6 [6] (row 5973547 17 [] (row 5972011 5 [3] (leaf 5965121 21 []) .nil) (leaf 5975071 14 [3])) (row 6221857 20 [13,17] (row 6209773 20 [15] (leaf 5996527 27 [5,9,21]) .nil) (leaf 6233351 15 [10]))) (row 6290681 10 [] (row 6273923 1 [] (row 6267367 26 [5] (leaf 6241161 12 [1,3,9]) .nil) (leaf 6290679 24 [1,9,11,24])) (row 6570547 9 [5] (row 6538087 15 [] (leaf 6291437 16 [6,10]) .nil) (leaf 6589567 20 [13])))))
private def wsTree143 : List (List Nat) := [[3,31,3,5,3],[3,3,13,3,607],[5,3,7,3,5,3,17,3,5],[3,5,3],[5,31,1117,509,5,241,19,5,11,13,31,5,23581,29,5,62099,11],[5,29],[11,3,7,3,17,3,13],[19,3,109,3,7,3],[4651,3],[5,3,7,3,5,3,13,3,5,3,23],[7,5,17,7],[3,3919,3,5,3,47,3,5,3],[3,1373,3,5,3,73],[5,7,31,5,41,13,7],[3,5,3,47,3,5,3,3,5,3,7,3],[3,5,3,37,3,5,3,19,3,5,3,7,3],[5087,3,5,3,3,5,3],[101,3,5,3,13,3],[383,67,5,29],[19,5,421,157,7,5,29,7,6917,5,7,11,37,5],[5,3,7,3,5,3,13,3,5,3,97,3,5,3,7,3,5,3,13,3,5],[3,19,3,5,3],[89,3,5,3,457,3,5,3,13,3,5,3,53,3,5,3,11],[31,3,3,347],[3,31,3,5,3,7,3,5,3,23,3,5,3,673,3,5,3,7,3,5,3],[7,3,3,13,3,7,3,67891,3,131,3,7,3],[23,3,5,3,19,3,5,3,31,3,5,3,3,5,3,3,5,3],[5,3,23,3,5,3,31,3,5,3,809,3,5,3,3,5,3,5527,3],[881,3,5,3,3,5,3,3,5,3,19,3,5,3,137,3,5,3,3,5,3,45751,3,5],[3,11,3,5,3,313,3,5,3,3,5,3,311,3],[3,227,3,5,3,71,3,5,3,11],[3],[449,3,5,3,3,5,3,7,3,5,3,11,3,5,3,1987,3,5,3,7,3,5,3,912871,3],[11,5,19,17597,17,5,13,61,5],[5,13,17,11,5,7681,31,5,17,31,5,11,23,41,5,1123,17,80447,5,31],[7,3,5,3,3,5,3,149],[11,3,5,3,31,3,5,3,5581,3,5,3,107,3,5],[3,19,3,11,3,3,43,3,3,449,3,11,3,13],[11,3,5,3,1117,3,5,3,43,3,5,3,3,5,3,59,3,5,3]]
private def rowTree71 : Cache := row 5184481 19 [1,17] rowTree142 rowTree143
private def rowTree35 : Cache := row 3758113 15 [] rowTree70 rowTree71
private def rowTree17 : Cache := row 2279863 18 [3] rowTree34 rowTree35
private def rowTree8 : Cache := row 584581 9 [] rowTree16 rowTree17
private def rowTree144 : Cache := (row 7688383 3 [] (row 7101203 6 [6] (row 6839803 11 [] (row 6785861 8 [] (row 6619231 15 [3,15] (leaf 6615841 8 []) .nil) (row 6839589 5 [1] (leaf 6817543 6 []) .nil)) (row 6943711 17 [1,11,17] (row 6896401 12 [] (leaf 6843649 4 []) .nil) (leaf 6946763 5 []))) (row 7148671 11 [3] (row 7119743 12 [2] (row 7119741 14 [6,13] (leaf 7110023 17 [8]) .nil) (leaf 7120031 4 [])) (row 7284703 3 [3] (row 7157503 18 [3] (leaf 7157431 17 [7]) .nil) (leaf 7516591 9 [5,7])))) (row 8959547 4 [] (row 7928863 17 [] (row 7861807 4 [1] (row 7805761 4 [] (leaf 7748553 1 []) .nil) (leaf 7867429 17 [11,13])) (row 7995391 25 [1,5,11,19,21] (row 7995331 20 [5] (leaf 7977547 3 []) .nil) (leaf 8838373 2 []))) (row 9114487 12 [5,9] (row 8980453 3 [] (row 8960943 2 [] (leaf 8960351 13 []) .nil) (leaf 9047911 15 [1,7,9,15])) (row 9266839 6 [] (row 9170923 9 [] (leaf 9119683 16 [3,7,11]) .nil) (leaf 9290431 6 [])))))
private def wsTree144 : List (List Nat) := [[5,3,1459],[3,43,3,7,3],[5,3,19,3,5,3,373,3,5,3,37],[3,509,3,5,3,11,3,5],[17,3,3,29,3,137,3,13,3,167,3,37,3],[37,3,7,3,13,3,17,3],[5,7,11,127],[5,3,11,3,5,3],[3,421,3,47,3,41,3,13,3,3,857,3,101,3],[11,3,7,3,199,3,53,3,7,3,11,3],[13,3,7,3],[3,409,3,1103,3],[71,3,3,23,3,47,3,11,3,149],[3,3,19,3,7,3,11,3,79,3,7],[251,317,13,5,41,409,5,11,43,53,5,31],[3,61,3,7,3,1699,3,3,7,3,652667,3,11633,3,7,3],[3,7,3,5],[5,3],[5,3,3,5,3,103,3,5,3,13,3,5,3,67,3,5,3],[11,3,7,3,653,3,3,7,3,11,3,953,3,7,3,101],[113,3,157,3,3,3,307],[3,7,3,149],[5,3,71,3,5,3,11,3,5,3,113,3,5,3,83,3,5],[3,5,3],[19,3,11,3],[5],[41,3,23,3,13,3,941,3,28447,3,3,3,31,3,13],[3,619,3,3,11,3,101,3,3,53,3,17,3,11,3,3,3,17,3,509],[223,3,7,3,3,13,3,7,3,10267,3,74381,3,7,3,1103,3,13,3],[7,3,5],[5,3],[7,3,5,3,3,5,3,3,5,3],[5,3,101],[5,89],[3,13,3,5,3,7,3,5,3,83,3,5,3],[3,271,3,163,3,3,3,13,3,29,3],[1459,3,7,3,11,3],[5,3,853,3,5,3,79,3,5],[5,3,3,5,3,3,5,3,3,5,3,4679,3],[13,3,11,3,23,3]]
private def rowTree145 : Cache := (row 9807641 16 [] (row 9427841 6 [] (row 9355789 5 [] (row 9327639 4 [] (row 9327261 1 [] (leaf 9326851 9 [3]) .nil) (row 9332941 20 [] (leaf 9332341 15 []) .nil)) (row 9404933 23 [2,4] (row 9401023 16 [7,15] (leaf 9357281 9 [2]) .nil) (leaf 9406461 10 [1,2,7]))) (row 9623167 14 [13] (row 9621943 9 [] (row 9568183 23 [] (leaf 9492991 23 [15,23]) .nil) (leaf 9623161 20 [3,7,13])) (row 9807321 1 [] (row 9807069 3 [3] (leaf 9698107 5 [1,5]) .nil) (leaf 9807519 3 [])))) (row 10289837 25 [2,10,16] (row 9881341 3 [] (row 9879769 3 [] (row 9879231 3 [2,3] (leaf 9858803 4 [2]) .nil) (leaf 9879861 3 [1,3])) (row 10095997 7 [] (row 9896213 4 [2] (leaf 9884827 17 [1]) .nil) (leaf 10252183 11 [11]))) (row 10344391 8 [] (row 10309447 4 [1] (row 10305161 12 [2] (leaf 10289921 13 [6]) .nil) (leaf 10337101 24 [1,19])) (row 10386251 5 [] (row 10369173 10 [6] (leaf 10368961 18 []) .nil) (leaf 10389641 14 [])))))
private def wsTree145 : List (List Nat) := [[3,41,3,5,3,13,3,5,3,7,3,5,3,167,3,5],[3,131,3,5,3,11],[17,3,21149,3,7],[23,5,73,13],[197],[11,3,3,7,3,9041,3,2677],[13,3,67,3,7,3,37,3,11,3,7,3,13,3,19,3,7,3,11,3],[7,3,11,3,167,3,7,3,17317,3,43,3,7,3,13],[3,3,3,41,3,2251,3,19,3,66931,3,23,3,10867,3,18911,3,787,3,289019,3],[5,3,23,3,5,3,3,5,3,7,3,5,3,3],[3,3,5,3,3187,3,5,3],[7,5,43,7,5,7,2239],[1259,3,5,3,29,3,5,3,7,3,5,3,3],[5,3,211,3,5,3,13,3,5],[5,3,15349,3,5,3,359,3,5,3,7,3,5,3,12457,3,5,3,31,3,5,3,7],[7,3,439,3,47,3,7,3,11,3,31,3,7,3,3,19,3,7,3,31,3],[1571,3,3,7,3,3,113,3,7,3,3,829,3,7,3,313,3],[179],[19,5],[3,5,3],[13,5,7],[3,3,461,3,13,3,101,3,3,19,3,29,3,3,13,3,223,3,1129109,3,37,3],[23,3,7],[7,3,17],[19],[3,3,11],[1987],[53,3,5,3,7,3,5],[3,3,19],[3,5,3,61,3,5,3,7,3,5,3,11,3,5,3,193],[5,3,11,3,5,3,7,3,5,3],[137,3,7,3,31,3,23173,3],[3,5,3],[3,3,5,3,101,3,5,3,1289,3,5],[3,233,3,5,3,3,5,3,61,3,5,3],[3,691,3,197,3,59,3,13,3,463,3,324151,3,5101,3,15131,3,3,13,3,181,3],[3,97,3,5,3],[5,1279,1997,13,5,53,16759,5,11],[97,3,7,3,179,3,19,3,7,3,17,3,67,3,7,3,23,3],[3,199,3,5,3,7561,3,5,3,313,3,5,3,11]]
private def rowTree72 : Cache := row 9325321 6 [] rowTree144 rowTree145
private def rowTree146 : Cache := (row 12451969 9 [3] (row 11899011 2 [] (row 11828237 11 [4] (row 11736453 8 [] (row 11721683 10 [] (leaf 11274339 4 []) .nil) (row 11823611 2 [] (leaf 11736867 4 [1]) .nil)) (row 11883541 6 [] (row 11860657 4 [] (leaf 11843009 5 []) .nil) (leaf 11889571 5 []))) (row 11986147 23 [9] (row 11961473 10 [6] (row 11953987 6 [] (leaf 11899331 14 []) .nil) (leaf 11984993 19 [10])) (row 11992703 14 [6] (row 11991563 6 [4] (leaf 11986941 12 [2]) .nil) (leaf 12436729 21 [15])))) (row 12582813 17 [7,8] (row 12484543 18 [] (row 12474893 10 [] (row 12474367 17 [17] (leaf 12465941 21 []) .nil) (leaf 12482321 11 [])) (row 12540421 22 [3,13,15] (row 12535807 21 [9] (leaf 12534271 25 [13,17,25]) .nil) (leaf 12581357 11 []))) (row 13571867 8 [] (row 13242367 3 [] (row 13229731 7 [] (leaf 13076809 13 [9]) .nil) (leaf 13554859 3 [])) (row 13674943 3 [] (row 13630633 4 [3] (leaf 13608307 2 []) .nil) (leaf 13679177 4 [])))))
private def wsTree146 : List (List Nat) := [[47,3,3,857,3,19,3,11],[13,11],[3,11,3,3,7,3,263,3,31,3],[5,11,7,23,5,7,31,5623],[3,17,3,13879,3,7,3,233,3,17],[71,5,41,647],[3,7],[7,5,17],[13,3,2027,3,11,3],[7,3,5,3],[3,5,3,13,3],[17,3,7,3,173],[571,3,5,3,17,3,5,3,3,5,3,17,3,5,3,11,3,5,3,17,3,5],[3,1129,3,1229,3,3,17,3,13],[107,3,5,3,139,3],[3,29,3,5,3,19,3,5,3,643,3,5,3,42373],[3,389,3,11,3,101,3,41,3,3,2473,3,11,3,499687,3,211,3],[3,7,3,61,3,3,7,3,271,3,157,3,7],[3,71,3,3,13],[31,7,5,11,7,2467,5,7,47,31,5],[7,3,199,3,2423,3,7,3,577,3,29,3,7,3,3,11,3,7,3,32749],[5,2707,41,13,5,3037,5,11,4241,73061,5,1151,97,13,5],[5,3,7,3,5,3,13,3,5,3,17,3,5,3,7,3,5,3],[3,47,3,7,3,17,3,127,3,7],[941,3,5,3,23,3,5,3,107,3,5,3,449,3,5,3],[3,89,3,5,3,127,3,5,3,71,3,5,3,271,3,5,3,11,3,5,3],[3,19,3,5,3,11,3,5,3,47,3],[59,3,3,19,3,23,3,26981,3,13381,3,3,3,1051,3,67,3,4496197,3],[7,3,5,3,13,3,5,3,3,5,3,7,3,5,3,13,3,5,3,23],[89,3,7,3,1009,3,1693,3,7,3,503,3,3,7,3,3,11,3,7,3,89,3],[3,61,3,13,3,1201,3,971,3,163,3],[3,13,3,43,3,7,3,211],[11,3,5],[7,3,19,3,17,3,7],[7,3,13,3,4909,3,7,3,3,124471,3,7],[31,3,19],[5,3,11],[5,3,3],[23,3],[3,29,3,5189]]
private def rowTree147 : Cache := (row 15166891 2 [] (row 14296903 14 [3,11] (row 14228503 17 [] (row 14165897 14 [2,6] (row 13887421 18 [] (leaf 13778983 4 []) .nil) (row 14203171 5 [5] (leaf 14193901 5 []) .nil)) (row 14239747 10 [] (row 14239479 11 [] (leaf 14229389 12 [8]) .nil) (leaf 14240183 2 []))) (row 14997643 5 [] (row 14349463 34 [] (row 14305591 9 [7] (leaf 14304133 15 [11,15]) .nil) (leaf 14351863 7 [])) (row 15131161 4 [] (row 15104503 4 [] (leaf 15100123 1 []) .nil) (leaf 15166819 1 [])))) (row 15980641 20 [9,13,15] (row 15504913 15 [] (row 15496473 3 [] (row 15406361 6 [6] (leaf 15250021 11 [3,9]) .nil) (leaf 15498313 12 [])) (row 15840343 3 [] (row 15649237 16 [] (leaf 15505123 10 []) .nil) (leaf 15863191 8 [1,5]))) (row 16248703 14 [7] (row 16121761 7 [] (row 15990781 19 [] (leaf 15988771 13 []) .nil) (leaf 16121887 3 [1])) (row 16777183 33 [] (row 16646017 19 [1,9] (leaf 16248823 15 []) .nil) (leaf 17824189 1 [])))))
private def wsTree147 : List (List Nat) := [[67,3],[5,3,3,5,3,131,3,5,3,3,5,3],[5,3,541,3,5,3,79,3,5,3,7,3,5,3,23,3,5],[3,3,7,3,3,17,3,7,3,157,3,11],[139,3,4159,3,7,3,17,3,103,3,7,3,2129,3,17,3,7,3],[5,3,7,3],[29,3,47,3],[13,3,7,3,251],[7,3,5,3,43,3,5,3,199,3],[13,5,1523,131,7,5,59,7,1009,5,7],[3,5,3,11,3,5,3,3,5,3,173],[3,2237],[5,3,19,3,5],[5,3,11,3,5,3,23,3,5,3,7,3,5,3,1097,3,5,3,53,3,5,3,7,3,5,3,29,3,5,3,383533,3,5,3],[179,3,6719,3,37,3,3,5791],[5,3,14639,3,5,3,7,3,5,3,3,5,3],[5,3,7,3,5,3,13],[1069,3,179,3],[5,3,7,3],[5],[3083],[11,3,97,3,1429,3,29,3,3,11,3,3,3,32089,3,272717,3],[5,3,179,3,5,3,7,3,5,3,11,3,5,3,503],[5,11,13],[3,11,3,5,3],[11,3,3,47,3,3719,3,3,11],[5,3,2767,3,5,3,23,3,5,3,11,3],[5,3,7],[541,3,5,3,7,3,5,3,43,3,5,3,243437,3,5,3],[5,3,11,3,5,3,7,3,5,3],[3,7,3,3,13,3],[5,3,2239,3,5,3,3,5,3,7,3,5,3],[181,3,11,3,347,3,13],[467,3,43,3,7,3,47,3,71,3,7,3,48121,3,223,3,7,3,23],[79,3,7,3,353,3,13,3,7,3,163,3,11],[3,5],[5,3,19,3,5,3,17,3,5,3,33773,3,5,3,17,3,5,3,47,3,5,3,17,3,5,3,43,3,5,3,17,3,5],[3,5,3,13,3,5,3,3,5,3,17,3,5,3,13,3,5],[5,3,37,3,5,3,11,3,5,3,68699,3,5,3,17],[2843]]
private def rowTree73 : Cache := row 13687171 7 [] rowTree146 rowTree147
private def rowTree36 : Cache := row 10753793 8 [] rowTree72 rowTree73
private def rowTree148 : Cache := (row 19396213 5 [] (row 18698531 7 [] (row 18228193 19 [15] (row 17963657 7 [] (row 17960029 5 [1,3] (leaf 17920641 4 []) .nil) (row 18095821 15 [1,7,9] (leaf 18087721 4 []) .nil)) (row 18655157 14 [] (row 18238903 15 [3] (leaf 18230071 16 []) .nil) (leaf 18665571 11 [5]))) (row 18812921 15 [] (row 18801403 9 [] (row 18726977 8 [2] (leaf 18711551 4 []) .nil) (leaf 18802101 14 [1,6,11,14])) (row 19134103 16 [7] (row 18986881 23 [3] (leaf 18854531 8 []) .nil) (leaf 19396177 17 [5])))) (row 19769223 3 [] (row 19614261 6 [] (row 19588901 4 [] (row 19543241 4 [] (leaf 19398619 17 [13]) .nil) (leaf 19613927 5 [])) (row 19768701 15 [] (row 19717223 3 [] (leaf 19705501 5 []) .nil) (leaf 19768703 10 [2]))) (row 20579711 20 [2] (row 20566591 20 [9,17] (row 20504383 22 [11,15] (leaf 19769653 16 []) .nil) (leaf 20569883 4 [])) (row 20662597 16 [] (row 20603591 3 [2] (leaf 20584643 3 []) .nil) (leaf 20674201 9 [9])))))
private def wsTree148 : List (List Nat) := [[5,3,13,3,5],[3,59,3,5,3,11,3],[5,3,23,3,5,3,7,3,5,3,691,3,5,3,3,5,3,7],[3,13,3,23,3,223,3],[3,3,11],[7,67,19,5],[3,11,3,7,3,3,3,7,3,11,3,66529],[29,3,7,3],[3,31,3,4297,3,349,3,11,3,1213,3,13,3,131],[5,3,3,5,3,7,3,5,3,3167,3,5,3,751],[6701,3,41,3,23,3,17,3,11,3,13,3,67,3,17,3],[191,17,7,5,7,115459,5,7,11,13],[3,13,3,5,3,7,3,5,3,23,3,5,3,13,3],[5,3,17,3,5,3,41,3,5],[3,3,13,3,11,3,1231],[3,9091,3,5],[19,1607,5,11,13,5,1861,97,5,1097],[5,3,31,3,5,3,3,5,3,7,3,5,3,11,3],[7,3,3,31,3,7,3,14813,3,3499,3,7,3,23,3,37,3,7,3,9067,3,298247],[3,11,3,5,3,41,3,5],[151,3,5,3,3,5,3,13,3,5,3,31,3,5,3,642701],[5,293,113],[19,7,11,5,7,41],[3,37,3,5],[3,11,3,5],[73,3,67,3,7,3,13,3,19,3,7,3,3,257,3,7],[3,11,3,7,3],[193,17,7,5,29,7,35671,5,7,13,127,5,11,257,7],[3,503,3],[7,3,19,3,379],[3,3,11,3,4217,3,83,3,59],[3,3,5,3,17,3,5,3,3461,3,5,3,11,3,5,3,71,3,5],[6277,3,947,3,17,3,13,3,3,1619,3,17,3,101,3,3,13,3],[5,3,71,3,5,3,7,3,5,3,3,5,3,3,5,3,7,3,5,3],[5,3,7,3,5,3,317,3,5,3,67,3,5,3,7,3],[3,1879,3,13],[7,3,5,3,11,3,5,3,18593,3,5,3,7,3,5,3],[3,3],[3,7,3],[15527,3,443,3,7,3,41,3]]
private def rowTree149 : Cache := (row 23766791 14 [2] (row 21446013 3 [] (row 21276223 7 [3,7] (row 20772607 12 [1] (row 20771077 11 [1,5] (leaf 20742103 19 []) .nil) (row 20989261 10 [] (leaf 20780047 6 []) .nil)) (row 21346733 5 [] (row 21340691 8 [] (leaf 21276799 9 [9]) .nil) (leaf 21444571 4 []))) (row 23581993 13 [] (row 23473733 3 [] (row 23458769 8 [] (leaf 23387813 9 [8]) .nil) (leaf 23480011 5 [3])) (row 23713567 2 [] (row 23674771 2 [] (leaf 23597323 7 []) .nil) (leaf 23719783 5 [])))) (row 23981723 14 [4] (row 23857573 15 [7] (row 23786589 5 [5] (row 23769461 17 [] (leaf 23767543 7 []) .nil) (leaf 23797183 4 [])) (row 23895847 9 [1] (row 23894371 13 [3] (leaf 23894317 11 [1]) .nil) (leaf 23975057 2 [2]))) (row 24887809 19 [3,15] (row 23986111 19 [3] (row 23985993 2 [] (leaf 23982271 5 [1]) .nil) (leaf 23986173 5 [2])) (row 24952831 19 [] (row 24948607 10 [5] (leaf 24948263 11 [2]) .nil) (leaf 24966041 8 [])))))
private def wsTree149 : List (List Nat) := [[3,3,5,3,607,3,5,3,55967,3,5,3,331],[5,53,7],[5,3,3,5,3],[3,5,3,7,3,5,3,41,3,5,3],[3,5,3,3,5,3,61,3,5],[5,3,13,3,5,3,7,3,5,3,877,3,5,3,13,3,5,3,7],[13,3,11,3,21061,3,149,3,19,3],[61,3,5,3,29,3],[3,7,3,3821,3],[3,17,3,5,3,7,3,5],[19,3,101,3,13,3,67,3],[3539,3,7,3],[5,3,7,3,5,3,13,3,5,3,11,3,5],[3,13,3],[3,5,3,13,3,5,3,11],[3,6983,3,11,3,7,3,3],[929,3,3,7],[13,3],[197,3],[5,3,7,3,5,3,113],[5,3,19,3,5],[3,73,3,3,13,3,43,3,281,3,967,3,29],[5,3,31,3,5,3,3,5,3,19,3,5,3,101921],[23,5,7,79],[3,7,3,5,3,71,3,5,3,11,3,5,3,7,3,5,3],[5,3,71,3,5,3,11],[5,3,23,3],[3,5,3,19,3,5,3,1493],[7,3,3,283,3,7,3,4597,3,11,3,7],[3,5,3,41,3,5,3,461,3,5],[3],[3947,3,3,7,3,179,3,5333,3,7,3,19,3,3,7,3,37],[11,3,3,7,3,13,3,79,3,7,3,47,3,733,3,7,3,13],[5,17],[3,673,3,89],[5,7,601,5],[13,3,7,3,31,3,23,3,7,3,83,3,13,3,7,3,97,3,11],[1499,3,5,3,3,5,3,11,3],[3,3,7,3,127,3,61,3,7,3],[3,7,3,5,3,77863,3,5]]
private def rowTree74 : Cache := row 20687917 19 [9] rowTree148 rowTree149
private def rowTree150 : Cache := (row 27655981 24 [15] (row 26483887 8 [5] (row 26270077 4 [1] (row 25083391 21 [5] (row 25079311 24 [13,23] (leaf 25072651 5 [1,3]) .nil) (row 25161727 24 [] (leaf 25100287 21 [1]) .nil)) (row 26476927 4 [] (row 26277763 7 [7] (leaf 26277697 4 []) .nil) (leaf 26482783 6 []))) (row 27143733 10 [] (row 27123223 3 [] (row 26717923 4 [] (leaf 26484683 5 [4]) .nil) (leaf 27143663 3 [])) (row 27359159 1 [] (row 27256813 6 [] (leaf 27202793 2 []) .nil) (leaf 27557857 3 [])))) (row 28478973 15 [12,14] (row 28332103 12 [3] (row 27787211 17 [6] (row 27783713 1 [] (leaf 27775681 3 [1]) .nil) (leaf 28332049 15 [11])) (row 28405961 13 [] (row 28386271 17 [11] (leaf 28378531 4 [3]) .nil) (leaf 28478971 9 [1]))) (row 28699439 14 [] (row 28598923 12 [] (row 28594903 9 [] (leaf 28555073 19 [10,14]) .nil) (leaf 28601983 6 [3])) (row 29139661 6 [] (row 28704549 2 [] (leaf 28703743 9 []) .nil) (leaf 30051253 9 [])))))
private def wsTree150 : List (List Nat) := [[29,3,47,3,101,3,73,3,19,3,13,3,41,3,3,37,3,291833,3,307,3,13,3],[599,3,5,3,3,5,3],[3,5,3],[7,3,12823,3,3,7,3,13,3,613,3,7,3,967,3,2113,3,7,3,13],[41,3,2027,3,31,3,79,3,1621,3,19,3,3,31,3,47,3,5569,3,41,3,3],[3,3,7],[197,3,5,3,5059,3,5,3,229,3,5,3,923453,3,5,3,11,3,5,3,225263,3,5,3],[3,5,3,7,3,5,3,569,3,5,3,17,3,5,3,7,3,5,3,17],[1249,3,5,3],[5,3,7,3,5,3],[11,3,5,3],[5,3,9203,3,5,3],[5,283,7,137,5,7,13,29,5,11],[5,3,7],[5,3,7,3],[3,151,3,3],[3,23,3],[3],[5,3,4099,3,5,3],[3,7],[19,3,5],[5,3229,107,19,5,149,239,13,5,79,11,5,919253],[5,3,3,5,3,11,3,5,3,7,3],[3,13,3,5,3,3,5,3,7,3,5,3,13,3,5,3],[3],[3,1171],[7,3,13,3,79,3,7,3,31,3,3,7,3,13],[3,73,3,5,3,13,3,5,3,11,3,5,3],[7,3,4079,3,97,3,7,3,92179,3,3,7,3,857,3,61],[4447,3,3],[3,23,3,283,3,8941,3,71],[3,5,3,43,3,5,3,109,3,5,3,126229,3,5],[5,3,2081,3,5,3,2293,3,5,3,13,3],[5,3,7,3,5,3,17,3,5],[3,1021,3,29,3,7,3,193,3,3,7,3,3,11083,3,7,3],[5,3,3,5,3],[1597,3,13,3,23,3],[283,5],[5,3,97,3,5,3,71,3,5],[5,3,7,3,5,3,31,3,5]]
private def rowTree151 : Cache := (row 31959331 16 [1,5,11,13,15] (row 31224307 7 [1] (row 30771311 3 [2] (row 30750487 5 [1] (row 30499759 13 [] (leaf 30261901 2 []) .nil) (leaf 30765641 9 [])) (row 31011303 1 [] (row 30994001 13 [] (leaf 30986503 2 []) .nil) (leaf 31059397 15 []))) (row 31680613 7 [] (row 31545133 14 [3] (row 31447159 6 [1] (leaf 31437961 6 []) .nil) (leaf 31545343 20 [])) (row 31722373 3 [3] (row 31715329 14 [] (leaf 31682113 9 []) .nil) (leaf 31726381 9 [])))) (row 35354563 14 [] (row 32493697 4 [] (row 31981507 14 [5] (row 31977481 15 [5,11] (leaf 31975711 23 [7,19]) .nil) (leaf 31981567 20 [])) (row 33548287 30 [] (row 33292033 22 [] (leaf 33288097 23 []) .nil) (leaf 33554167 30 [5]))) (row 35920057 4 [] (row 35841343 8 [] (row 35663711 3 [] (leaf 35638391 8 []) .nil) (leaf 35841821 3 [])) (row 36173491 6 [] (row 35925151 5 [1,5] (leaf 35924869 7 [5]) .nil) (leaf 36191641 9 [7])))))
private def wsTree151 : List (List Nat) := [[3,23,3,3,11,3,29,3,3,3,3],[3,5,3,7,3,5],[3,3],[3,5,3,61],[97,3,3259,3,17,3,71,3,109,3,164999,3,17],[13,3],[3,13,3,5,3,11,3,5,3],[5],[3,23,3,5,3,11,3,5,3,53,3,5,3],[5,3],[11,3,5,3,31,3,5,3,37,3,5,3,85703,3,5],[5,3,41,3,5,3,11],[5,3,3,5,3,7,3,5,3,41,3,5,3],[3,11,3,7,3],[19,3,4751,3,7,3],[5,3,43,3,5,3,7,3,5,3,154079,3,5,3,97,3,5,3,7,3],[5,3],[2143,3,31,3,7,3,11,3,2477,3,7,3,31,3],[5,3,7,3,5,3,431,3,5],[19,3,7,3,13,3,47,3,7],[5,3,313,3,5,3,107,3,5,3,59,3,5,3],[149,3,5,3],[31,3,5,3,3,5,3,47,3,5,3,5171,3],[7,3,4861,3,3,7,3,42017,3,3,7,3,31531],[97,3,71,3,19,3,3,127,3,29,3,73,3,8669,3,197,3,3,167,3,19],[13,3,5,3,7,3,5,3,11,3,5,3,13,3,5,3,7,3,5,3],[397,3,5,3,1483,3,5,3,23,3,5,3,677,3,5,3,401,3,5,3,269,3,5,3,14879,3,5,3,37,3],[5,3,17,3,5,3,23,3,5,3,17,3,5,3,163,3,5,3,17,3,5,3],[61,3,5,3,13,3,5,3,251,3,5,3,11,3,5,3,13,3,5,3,29,3,5],[17,3,5,3,3,5,3,17,3,5,3,79,3,5,3,17,3,5,3,73523,3,5,3,17,3,5,3,71,3],[17,3,5,3],[5,3,13,3,5,3,167,3],[3,1069,3],[3,23,3,5,3,31,3,5],[3,41,3],[7,3,101,3,89,3],[3,43,3],[149,3,7,3,3,13],[1447,3,13,3,191,3,3,11]]
private def rowTree75 : Cache := row 30209099 2 [] rowTree150 rowTree151
private def rowTree37 : Cache := row 25034561 18 [18] rowTree74 rowTree75
private def rowTree18 : Cache := row 17837681 3 [2] rowTree36 rowTree37
private def rowTree152 : Cache := (row 37602813 7 [3] (row 37307407 13 [5] (row 36977503 8 [] (row 36474523 11 [] (row 36457951 9 [5,7] (leaf 36457879 9 []) .nil) (row 36803071 17 [] (leaf 36478903 22 [11]) .nil)) (row 37137467 12 [2] (row 37093093 8 [] (leaf 37067647 7 [1]) .nil) (leaf 37224377 4 []))) (row 37421311 7 [5] (row 37331743 6 [] (row 37329871 5 [5] (leaf 37310187 13 [4,10,12]) .nil) (leaf 37417013 7 [])) (row 37429697 10 [6] (row 37429123 13 [] (leaf 37423101 3 []) .nil) (leaf 37601303 5 [])))) (row 38272951 23 [5,7,15,21] (row 37618201 6 [] (row 37604327 4 [2] (row 37604207 14 [6,14] (leaf 37604201 18 [18]) .nil) (leaf 37604351 13 [10])) (row 37625843 12 [4] (row 37625087 7 [2] (leaf 37619731 13 [13]) .nil) (leaf 38268133 18 []))) (row 39203543 5 [] (row 38797201 4 [3] (row 38792539 4 [1] (leaf 38273023 23 [19,23]) .nil) (leaf 39177041 2 [])) (row 39508541 3 [] (row 39409471 1 [1] (leaf 39230427 7 []) .nil) (leaf 39520001 1 [])))))
private def wsTree152 : List (List Nat) := [[5,151,59,5,809,15973],[7,3,5,3,3,5,3,23,3,5,3,7],[5,3,151,3,5,3,47,3],[5,3,7,3,5,3,11,3,5,3,19],[19,3,53233,3,3,3,11],[53,3,11,3,211,3,17,3,23],[7,3,41,3,37,3,7,3,17,3,19,3,7,3,859,3,11],[5,3,293,3,5,3,13,3,5,3,3,5,3,11,3,5,3,13,3,5,3],[3,3,48661,3,97,3,11,3,613,3,131],[5,3,2459,3,5,3,4691,3],[3,5,3,61,3,5],[3,11,3,61],[7,3,13,3,3,7],[5,3,7,3,5,3],[13,3,11,3],[157,317,5,54193,29,5,59,11,5,26339],[3,13,3,7,3,691,3],[3,107,3,7,3,3,46499,3,7],[5,3,67,3,5,3,7,3,5,3,11,3,5],[173,7,17],[3,11,3,499,3],[97,3,43,3,3,3,11,3,13,3,29,3,3,43,3,11,3,3,13],[97,3,53,3,29,3],[3,3,47],[3,11,3,7,3,3,29,3,7,3,11,3],[3,23,3,5,3,673,3,5,3,19,3,5,3,1759,3,5,3],[3,29,3,5,3,7,3,5,3,3,5,3],[3,1571,3,3,173,3,230089,3,73,3,29],[3,3,8273,3,11,3],[11,3,79,3,7,3,13,3,10733,3,7,3],[5,3,7,3,5,3,67,3,5,3,127033,3,5,3,7,3,5,3],[3,17,3,733,3],[29,3,3],[3,23,3],[5,3,19,3,5,3,11,3,5,3,101,3,5,3,59,3,5,3,3,5,3],[3,14713],[3,7,3],[],[43,61,5,19,29,11,5],[3]]
private def rowTree153 : Cache := (row 42890709 1 [] (row 41349037 17 [9] (row 41139871 16 [5,9,15] (row 41026207 7 [] (row 41008007 4 [] (leaf 39539651 3 []) .nil) (row 41133151 12 [9] (leaf 41126221 13 [1,11]) .nil)) (row 41159981 13 [] (row 41159423 10 [2,6] (leaf 41159347 19 [5]) .nil) (leaf 41220643 8 [3]))) (row 41542153 7 [3] (row 41479013 10 [] (row 41460751 16 [11] (leaf 41445281 6 []) .nil) (leaf 41531437 4 [])) (row 42547069 7 [] (row 42454591 6 [] (leaf 42309349 8 [3]) .nil) (leaf 42679523 4 [])))) (row 47325407 5 [2] (row 47148583 1 [] (row 43005829 3 [1,3] (row 42915461 11 [2] (leaf 42912399 3 [1]) .nil) (leaf 46959833 6 [2])) (row 47294603 1 [] (row 47280713 5 [] (leaf 47191493 7 []) .nil) (leaf 47317943 1 []))) (row 47595917 4 [] (row 47424073 5 [3] (row 47419387 14 [] (leaf 47349481 1 []) .nil) (leaf 47564813 8 [4])) (row 47694991 8 [5] (row 47597507 4 [] (leaf 47597441 4 []) .nil) (leaf 47697857 10 [])))))
private def wsTree153 : List (List Nat) := [[211],[43,3,5,3,7,3,5,3,3,5,3,641,3,5,3,7],[461,3,73,3,3,13,3,3,23,3,101,3,3],[971,3,5,3,31,3,5],[3,1759,3,71],[3,19,3],[13,3,67,3,43,3,17,3,3,163,3],[3,353,3,17,3,13,3,19,3,3,17],[3,7,3,5,3,11,3,5,3,41,3,5,3],[3,3,7,3,3,53,3,7],[41,3,5,3,3,5,3,13,3,5,3,47,3,5,3,1021,3,5],[5,3,3,5,3,281,3],[5,3,3,5,3,887],[3,7,3,17,3,101,3,7,3,13],[13,3,81077,3,137,3,19,3,11,3,3,13,3,43,3],[3,6133,3,5,3,19],[29,3,5,3],[15269,3,643,3,223,3,13],[7,3,17,3,19,3],[7583,3,3,23473,3,107,3],[3,149,3,29],[3,3,367,3],[5],[3],[3,3,5,3,7,3,5,3,13,3],[5,41],[3,3,7,3,79],[3],[3,239,3,7,3],[3,37,3,59,3,773,3],[3],[3,19,3,2683],[5,3,3,5],[173,3,5,3,24917,3,5,3,7,3,5,3,331,3],[7],[3,7,3,3,541,3,7],[2017,3,7,3,3,13,3],[3,503,3,13],[3,79,3,5],[3,59,3,7,3,13,3,43,3,7]]
private def rowTree76 : Cache := row 39539327 11 [6] rowTree152 rowTree153
private def rowTree154 : Cache := (row 49938051 5 [] (row 47964541 5 [] (row 47814661 14 [1,3] (row 47788681 8 [] (row 47788633 14 [] (leaf 47786911 17 [11]) .nil) (row 47792707 8 [] (leaf 47791693 12 []) .nil)) (row 47962531 8 [] (row 47947763 11 [4] (leaf 47938021 13 [1]) .nil) (leaf 47962591 14 [5]))) (row 49747297 9 [] (row 47972291 13 [6] (row 47970751 8 [] (leaf 47966313 2 [2]) .nil) (leaf 47972343 6 [2,3])) (row 49929287 12 [6] (row 49929161 13 [] (leaf 49891381 8 []) .nil) (leaf 49930303 10 [])))) (row 50317313 22 [] (row 50142241 4 [] (row 50137111 25 [3,11,13,15,21,25] (row 50063201 13 [] (leaf 49938431 16 []) .nil) (leaf 50138623 21 [])) (row 50200543 15 [] (row 50200193 10 [2,8] (leaf 50145301 5 [3]) .nil) (leaf 50200573 20 []))) (row 52692397 12 [1,9] (row 52540153 3 [] (row 52280947 13 [] (leaf 50331549 17 [1,16]) .nil) (leaf 52594627 2 [])) (row 52924777 14 [1,9] (row 52923337 8 [] (leaf 52717927 14 []) .nil) (leaf 52953847 7 [])))))
private def wsTree154 : List (List Nat) := [[13,7,53,5,7],[19,3,907,3,7],[3,3,13,3,17,3,163,3,5197,3,37,3],[11,3,13,3,433,3,224797,3],[5,3,3767,3,5,3,7,3,5,3,109,3,5,3],[7,3,11,3,23,3,7,3,353,3,3,7,3,43,3,31],[7,3,5,3,23,3,5,3],[5,3,37,3,5,3,23,3,5,3,31,3],[14401,3,7,3,163,3,13,3],[3,43,3,3,2273,3,23,3,19,3],[3,409,3,11,3,577,3,2767,3,19,3,11213],[11,3,17,3,3,631,3,9403,3,11,3,307,3],[11,3,5,3,4451,3,5,3,59],[3,31,3,5,3,3,5,3,167,3,5,3],[53,3,17,3,439,3,181,3],[5],[5,9403,5,53],[3,7,3,23,3,3,7,3,11,3,199],[3,7,3,5,3,19,3,5,3,23,3,5,3],[13,3,7,3,19,3,17,3],[5,3,3673,3,5,3,29,3,5,3],[3,23,3,7,3,953,3,31,3,7,3,17,3,487,3,7,3,31,3,17,3,7],[11,3,43,3],[33751,3,3,13,3,347,3,11,3,3,3,3,13,3,11,3,3,151,3],[3,1487,3,5,3,109,3,5,3,11,3,5,3],[3,13,3,5,3,53,3,5,3,7,3,5,3,13,3,5],[5,3,11,3,5,3,163,3,5,3,13,3,5,3,704303,3,5,3,79,3,5],[5,3,7,3,5,3,11,3,5,3,41,3,5,3,7],[3,3,31,3,7,3,3,13],[379,3,3,13],[5,3,17,3,5,3,5179,3,5,3,17,3,5,3,19,3,5,3,17,3],[3,5,3,7,3,5,3,3,5,3],[5,3,7],[431,3,5,3,33871,3,5,3,277,3,5,3,28789],[5,2551,113,7,5,59,7,13,5,7,53,37,5,32839,7],[13,3],[3,5,3,41,3,5,3,3,5,3,23,3],[211,3,5,3,17,3,5,3],[17,3,5,3,23,3,5,3,17,3,5,3,109,3],[251,3,5,3,7,3,5]]
private def rowTree155 : Cache := (row 56960643 4 [] (row 55549951 11 [7] (row 55115587 3 [] (row 54684579 2 [] (row 54548009 4 [] (leaf 54433411 5 []) .nil) (row 54716709 3 [1] (leaf 54712547 6 []) .nil)) (row 55305421 18 [5,13,17] (row 55181311 20 [11] (leaf 55180891 7 []) .nil) (leaf 55312351 30 [3,25,29]))) (row 56754001 2 [] (row 56664133 10 [] (row 56663587 16 [1,13] (leaf 55574369 4 []) .nil) (leaf 56747791 12 [])) (row 56957941 8 [1] (row 56951753 14 [2,4] (leaf 56908213 7 [7]) .nil) (leaf 56958991 4 [1])))) (row 57397783 16 [3] (row 57189733 5 [] (row 57188503 10 [7] (row 57110527 11 [] (leaf 56960951 6 [6]) .nil) (leaf 57189367 16 [5,9])) (row 57260023 13 [] (row 57259649 19 [] (leaf 57194551 13 []) .nil) (leaf 57394049 12 []))) (row 62023937 3 [] (row 61500973 5 [] (row 61498693 7 [] (leaf 57409463 6 [2]) .nil) (leaf 61987791 4 [3])) (row 62887733 15 [8,14] (row 62872531 4 [] (leaf 62448613 13 []) .nil) (leaf 62894317 8 [])))))
private def wsTree155 : List (List Nat) := [[5,11,59,863],[11,3,19,3,7,3,3,35983,3,7],[13,3,5],[53,5],[3,5,3,13],[7,3,1619,3,11],[5,31],[3,71,3,43,3,7],[11,3,19,3,3,139,3,397,3,11,3,3,29,3,3],[19,3,1031,3,17,3,1259,3,83,3,3,17,3,37,3,163,3,19,3],[47,3,11,3,29,3,3643],[11,3,3,47,3,193,3,43,3,11,3,73,3,37021,3,83,3,89,3,11,3,37,3,3,225839,3,3],[29,3],[5,3,7,3,5,3,13,3,5,3],[3,5,3,34721,3,5,3,7,3,5,3,3,5,3],[3,5,3,7],[919,3,29,3,7,3,1543,3,751,3,7,3],[3,11,3,36919,3,17,3],[3,3,3,79,3,409,3,11,3,13,3,37],[5,3,23,3,5,3],[3,17,3],[5,3,3,5,3,199,3,5,3,7,3,5,3,97,3],[5,3,11,3,5],[5,3,7,3,5,3,3,5,3],[29,3,5,3,379,3,5,3,31,3,5],[3,11,3,5,3],[7,3,5,3,3,5,3,3,5,3,7,3,5,3],[5,3,11,3,5,3,113,3,5,3,7,3,5],[3,5,3,337,3,5,3,40099,3,5,3,137,3,5,3,617,3,5,3],[19,3,7,3,13,3,277,3,7,3,31,3,11],[3,5,3,11,3,5,3,50321,3,5,3,101],[3,5437,3],[5,3,1051,3,5],[5,3,7877,3,5,3,7],[3,3,79,3,17],[101,241,5],[3,23,3,163,3,13,3,3,199,3,151,3,3],[13,3,7,3],[5,3,11,3,5,3,13,3,5,3,33577,3,5],[23,3,5,3,89,3,5,3]]
private def rowTree77 : Cache := row 53443003 5 [] rowTree154 rowTree155
private def rowTree38 : Cache := row 47773027 2 [] rowTree76 rowTree77
private def rowTree156 : Cache := (row 71683113 1 [] (row 63955267 13 [] (row 63463297 14 [] (row 63368671 13 [13] (row 62941183 7 [] (leaf 62941111 11 [1]) .nil) (row 63455677 13 [] (leaf 63426721 15 []) .nil)) (row 63926143 23 [7] (row 63918661 12 [9] (leaf 63463423 16 [3,15]) .nil) (leaf 63954907 8 []))) (row 66576067 17 [5] (row 64983427 12 [] (row 63963007 22 [1,5,21] (leaf 63962953 20 [3]) .nil) (leaf 66572383 15 [])) (row 71682503 9 [] (row 67108351 24 [3,15] (leaf 66584449 22 []) .nil) (leaf 71682951 2 [])))) (row 74177413 14 [] (row 72957463 15 [] (row 72387841 7 [5] (row 72380221 7 [] (leaf 71841247 11 []) .nil) (leaf 72944593 7 [])) (row 73607041 2 [] (row 73552147 4 [] (leaf 73367323 5 []) .nil) (leaf 74135293 13 [11]))) (row 74650913 13 [8] (row 74614807 11 [] (row 74613767 1 [] (leaf 74613293 4 []) .nil) (leaf 74620501 5 [])) (row 74662277 2 [] (row 74662157 1 [] (leaf 74658601 8 []) .nil) (leaf 74663427 2 [])))))
private def wsTree156 : List (List Nat) := [[5],[17,3,5,3,23,3,5,3,11,3,5,3,19],[19,3,5,3,7,3,5,3,193,3,5,3,11,3],[673,3,17,3,7,3,29,3,47,3,7,3],[5,3,27397,3,5,3,7],[3,337,3,7,3,911,3,11,3,7],[1123,3,5,3,11,3,5,3,1117,3,5,3,47],[11,3,7,3,701,3,31,3,7,3,11,3,13,3,7],[5,3,7,3,5,3,3,5,3,11,3,5,3,7,3,5,3,338777,3,5,3,23],[47,3,37,3,7,3,113,3,3,7,3],[5,3,3,5,3,37,3,5,3,7,3,5,3,3],[31,3,5,3,7,3,5,3],[19,3,5,3,3,5,3,31,3,5,3,181,3,5,3,11],[17,3,5,3,6131,3,5,3,17,3,5,3],[3,5,3,3,5,3,482093,3,5,3,29,3,5,3,1907377,3,5,3,3],[5,3,3,5,3,79,3,5,3,13,3,5,3,11,3,5,3,31,3],[5,3,19,3,5,3,191,3,5,3,34883,3,5,3,42612151],[3,101,3,7,3,43,3,113,3],[31,3,3,7,3,761,3,11,3,7,3,18583,3,3,7,3,11,3,31,3,7,3],[109,3,7,3,61,3,11,3,7,3,23,3,19,3,7,3,11,3,181,3,7,3],[7,31],[5,3,167,3,5,3,359,3,5,3,7,3,5,3],[5,3,11,3,5,3,29,3,5,3,43,3,5,3,47],[12953,3,7,3,3,13],[7,3,23,3,59,3,7],[139,3,5,3,7,3,5,3,9817,3,5],[5,3,7,3,5,3,2657],[7,3],[7,3,5,3],[5,3,7,3,5],[5,3,7,3,5,3,307,3,5,3,3,5],[3,3181,3,269,3,7,3,3,41,3,7,3],[13,3,5,3,859,3,5,3,7,3,5],[3],[3,5591,3,79],[7,3,173,3,11],[3,61],[3],[11,3,23,3,179,3,107101,3],[13,11]]
private def rowTree157 : Cache := (row 82015253 8 [8] (row 77585041 1 [] (row 75938761 16 [9] (row 75237933 10 [] (row 75211831 5 [1] (leaf 74907907 15 []) .nil) (row 75251711 13 [] (leaf 75250173 7 [7]) .nil)) (row 76545829 19 [3,15,19] (row 76536631 14 [9] (leaf 76528513 15 [3]) .nil) (leaf 76985287 16 []))) (row 78460727 7 [6] (row 78397261 2 [] (row 78172903 3 [3] (leaf 78172543 7 []) .nil) (leaf 78456341 1 [])) (row 79076681 4 [2] (row 79074811 13 [11] (leaf 78783391 5 []) .nil) (leaf 79079213 9 [2])))) (row 82446241 8 [] (row 82266367 11 [1] (row 82252441 22 [7,9] (row 82050883 19 [] (leaf 82025617 1 [1]) .nil) (leaf 82255487 8 [4,6])) (row 82320257 11 [10] (row 82318843 11 [] (leaf 82279553 5 [4]) .nil) (leaf 82414237 2 []))) (row 82953173 14 [12] (row 82740431 2 [] (row 82671487 3 [] (leaf 82651021 11 []) .nil) (leaf 82890371 12 [])) (row 83107553 1 [] (row 82967943 7 [] (leaf 82967551 11 [1]) .nil) (leaf 85158813 6 [])))))
private def wsTree157 : List (List Nat) := [[3,19,3,23,3,29,3],[11],[89,3,157,3,353,3,11,3,3,13,3,23,3,50957,3],[5,17,7,181,5,7,37,983,5,11],[3,4759,3,7],[7,3,5,3,17,3,5,3,149,3,5,3,7,3,5],[3,71,3,5,3,17,3,5,3,139,3,5,3],[5,17,229,11,5,113],[23,3,3,29,3,11,3,71,3,127,3,18041,3,3,11,3],[11,3,53,3,37,3,3919,3,3,11,3,107,3],[5,3,3,5,3,97,3,5,3,11,3,5,3,2837],[43,3,5,3,379,3,5,3,7,3,5,3,1171,3,5,3],[3,7,3,37,3,3],[13,3],[5,3],[5,3,7,3,5,3,89],[3],[3,3,5],[7,3,61,3,17,3,7,3,11,3,3,7],[67,3,7,3,13],[3,3,179,3,5419,3,11,3],[13,3,17,3,181,3,811,3],[3,5,3,18367,3,5,3,7,3,5],[4733,3,11,3,13,3,3,3,17,3,11,3,133117,3,13,3,17,3,23,3],[5,3,13,3,5,3,23,3,5,3,503,3,5,3,13,3,5,3,11],[],[3,743,3,3,3,17],[3,73,3,503,3,829,3,17,3,3],[5,3,17,3,5,3,83,3,5,3,17],[3,6131,3,3],[1889,3],[3,7,3,821,3,131,3,7,3,13,3,3,7],[3,137],[37,3,5],[1093,3,37,3,13,3,227,3,11,3,19],[3,11,3,5,3,37,3,5,3,7,3,5],[3],[5,7,79,10039,5,17,13],[3,11,3,7,3,41,3,32089,3,7],[5,11,7207,17,5,13]]
private def rowTree78 : Cache := row 74845821 4 [] rowTree156 rowTree157
private def rowTree158 : Cache := (row 95389793 5 [] (row 94625903 5 [2] (row 93819673 4 [] (row 85784709 2 [1] (row 85442321 1 [] (leaf 85386859 7 []) .nil) (row 93551179 2 [] (leaf 85829239 2 [1]) .nil)) (row 94579189 15 [3,13] (row 94281763 6 [] (leaf 93835003 9 []) .nil) (leaf 94620629 13 [4]))) (row 95062237 14 [9] (row 94838713 6 [3] (row 94832653 1 [] (leaf 94636029 4 [4]) .nil) (leaf 94898591 3 [])) (row 95173499 5 [] (row 95144417 2 [2] (leaf 95067163 19 []) .nil) (leaf 95191961 1 [])))) (row 95877993 1 [] (row 95598091 3 [] (row 95577667 5 [] (row 95530447 2 [1] (leaf 95444801 3 []) .nil) (leaf 95581441 7 [])) (row 95873801 5 [] (row 95645441 11 [] (leaf 95629321 14 []) .nil) (leaf 95876041 8 []))) (row 99494467 10 [] (row 99356287 15 [] (row 95944701 1 [] (leaf 95929027 2 [1]) .nil) (leaf 99356671 21 [7])) (row 99615751 11 [3] (row 99551743 13 [] (leaf 99502849 12 [5]) .nil) (leaf 99745031 18 [])))))
private def wsTree158 : List (List Nat) := [[3,7,3,47,3],[3,3,11,3],[5,3,67,3],[5],[3],[4157,3,23,3,43,3,11],[13,3],[3],[61,3,3,29,3,59,3,97,3,41,3,3,101],[5,3,277,3,5,3],[5,3,89,3,5,3,277,3,5],[3,5,3,3,5,3,11,3,5,3,101,3],[7,3,5,3,83,3,5,3,3,5,3,7,3],[5,3,3,5,3],[5],[13,5,19],[3,797,3],[3,5,3,47,3],[3],[5,3,71,3,5,3,491,3,5,3,7,3,5,3,37,3,5,3,149],[3],[5],[11,3,7],[19,3,5,3,83],[3],[3,13,3],[7,3,83,3,11,3,7],[3,7,3,5,3],[3,809,3,5,3,19,3,5,3,11,3],[7,3,11,3,19,3,7,3,13,3,12613,3,7,3],[23,3,29,3,7,3,11,3],[11,3,5,3,7,3,5,3,193,3],[31,3,5,3,7,3,5,3,139,3,5,3,17,3,5],[11],[3],[1699,3,7,3,13,3,3,7,3,223,3,11,3,7,3,13,3,89,3,7],[7,3,3,37,3,7,3,29,3,967],[5,3,13,3,5,3,7,3,5,3,17,3,5],[11,3,4789,3,3,7873,3,43,3,11,3],[3,17,3,5,3,7,3,5,3,11,3,5,3,53,3,5,3,7]]
private def rowTree159 : Cache := (row 104559943 14 [] (row 100278271 22 [9,19] (row 99876737 8 [] (row 99864291 5 [3] (row 99856417 13 [] (leaf 99793051 4 []) .nil) (leaf 99876099 14 [11,13])) (row 100266031 8 [] (row 100138817 17 [12,16] (leaf 100126211 6 [2]) .nil) (leaf 100268101 4 []))) (row 100644861 16 [6] (row 100388513 12 [2] (row 100335583 17 [11] (leaf 100323367 17 []) .nil) (leaf 100628483 8 [])) (row 100662501 19 [1,3,15,18] (row 100650623 7 [4,6] (leaf 100646911 22 [7]) .nil) (leaf 100663097 17 [8,12])))) (row 105439171 12 [1,11] (row 105378253 20 [11] (row 105135067 3 [] (row 105133537 6 [5] (leaf 105103549 2 []) .nil) (leaf 105189193 1 [])) (row 105433087 19 [] (row 105426361 10 [1,5] (leaf 105384793 12 []) .nil) (leaf 105439021 14 [7,9]))) (row 108016421 1 [] (row 105849553 12 [] (row 105674617 4 [1] (leaf 105439231 13 []) .nil) (leaf 105904321 8 [])) (row 108855293 2 [2] (row 108574943 4 [2] (leaf 108574941 6 [5]) .nil) (leaf 108866753 2 [])))))
private def wsTree159 : List (List Nat) := [[5,3,17,3,5,3,67,3,5,3,17,3,5,3],[331,3,191,3,7,3,74713,3,3,7,3,67,3,349,3,7,3,3,29,3],[3,7,3,43,3,13,3,7],[13,7,5,7],[3109,3,5,3,13,3,5,3,22787,3,5,3,319279],[11,3,7,3],[97,5,7,307,13,5,19,11,7,5,7,5],[19,3,6599,3,29,3,11,3],[3,7,3,11,3,13,3,7,3,684221,3,3,7,3,3],[3,3,5,3,19],[677,3,89,3],[23,7,13,5,7,59,5,19,29,7,5,97,7,13,5],[3,3,1319,3,7,3,31,3,13,3,7],[5,3,11,3,5,3,17,3,5,3,3,5,3,17,3,5],[7,3,5,3,36131,3,5,3,17,3,5,3,7,3,5,3,17],[3,157,3,7,3,79,3,1223],[7,5,7,11,97,5,41,13,7,5,37,7,5,7,47],[3,1321,3,3,3],[17,3,7,3,79,3,3,7,3,167,3,292661,3,7,3,17,3,11,3,7,3],[3,43,3,197,3,23,3,3,109,3,3,53,3,43,3],[3,461,3,23,3,13,3,11,3,3],[5,3,7,3,5,3,13,3,5,3,3,5,3,7,3,5,3,11,3],[53,3,5],[929,3,5,3,3],[23,3],[5],[7,3,5,3,83,3,5,3,1520227,3,5,3,7,3,5,3,179,3,5],[3,11,3,3,617,3,49339,3],[5,3,29,3,5,3,11,3,5,3,643,3],[11,3,3529,3,7,3,3,3,7,3,23,3],[3],[5,3,11,3,5,3,29,3,5,3,47,3],[3,5,3],[31,3,11,3,7,3,9547,3,12893,3,7,3,11],[11,3,19,3,41,3,23,3],[3],[3,3,13],[13,29303,43,5,17],[3,7]]
private def rowTree79 : Cache := row 99776671 3 [] rowTree158 rowTree159
private def rowTree39 : Cache := row 85345103 2 [] rowTree78 rowTree79
private def rowTree19 : Cache := row 62940763 9 [] rowTree38 rowTree39
private def rowTree9 : Cache := row 36191647 11 [9] rowTree18 rowTree19
private def rowTree4 : Cache := row 6589741 19 [3] rowTree8 rowTree9
private def rowTree160 : Cache := (row 114220543 14 [3] (row 111127297 12 [] (row 110348731 4 [3] (row 109500289 5 [1] (row 109436863 4 [] (leaf 109414663 9 []) .nil) (row 110260511 15 [] (leaf 109758463 20 [19]) .nil)) (row 111099103 5 [] (row 110624557 23 [] (leaf 110610631 14 [9]) .nil) (leaf 111116287 16 [1,9]))) (row 113495509 15 [] (row 113328577 6 [] (row 113327173 15 [] (leaf 111128671 17 [9]) .nil) (leaf 113486311 4 [1])) (row 113897363 16 [8,12] (row 113771783 3 [] (leaf 113549677 18 [9]) .nil) (leaf 113909729 8 [])))) (row 114819069 11 [] (row 114519991 10 [3] (row 114375223 16 [15] (row 114367663 8 [] (leaf 114220927 7 []) .nil) (leaf 114379831 12 [11])) (row 114818303 10 [4,8] (row 114806623 21 [11] (leaf 114800311 11 [1]) .nil) (leaf 114818853 4 [3]))) (row 120956959 14 [3] (row 120266413 4 [] (row 120253753 7 [] (leaf 119327041 4 [1]) .nil) (leaf 120266623 10 [])) (row 123078199 1 [] (row 122292013 10 [3] (leaf 122000167 7 [1]) .nil) (leaf 123084823 5 [])))))
private def wsTree160 : List (List Nat) := [[5,3,3,5,3,11,3,5,3,10889,3,5,3],[11,3,5,3,577,3,5,3,7,3,5,3],[397,3,3],[3,23,3,17],[5,3,6857,3],[5,3,7,3,5,3,31,3,5],[3,13,3,5,3,113,3,5,3,7,3,5,3,11,3],[5,3,109,3,5,3,29,3,5,3,97,3,5,3,47,3,5,3,3],[5,3,1291,3,5],[127,3,5,3,11,3,5,3,7,3,5,3,227,3,5,3,19,3,5,3,7,3,5],[37,3,347,3,11,3,72949,3,3,102983,3,419,3],[3,5,3,7,3,5,3,3,5,3,11,3,5,3],[11,3,7,3,2767,3,9613,3,7,3,11,3,103,3,7],[37,3,5,3,11,3],[5,3,7,3,5,3,31,3,5,3,379,3,5,3,7],[191,3,53,3,37,3,60689,3,3,383,3,89,3,19,3,28723],[3,7,3],[3,23,3,643,3,103,3,3,263,3,3,149,3,333581],[3,23,3],[13,3,5,3,11,3,5,3,3,5,3,13,3,5,3,73,3],[3,5,3,29,3,5,3,19],[4643,5,7,179,43,5,97,19,7,5,17],[41,3,3,991,3,31,3,19,3],[5,3,73,3,5,3,7,3,5,3,11,3,5,3,3],[5,3,16763,3,5,3,7,3],[337,3,5,3,7,3,5],[13,3,23,3,67,3,91493,3,3061,3,3],[3,107,3,3,19,3,3,127],[5,3,7,3,5,3,11,3,5,3,3,5,3,7,3,5,3,221171,3,5],[3,19,3,11,3,787,3,59219,3,13],[5,7,911],[7,3,3,100361,3,7,3,11,3,19,3,7,3],[5,3,7,3],[5,3,181,3,5,3,7],[3,7,3],[5,3,7,3,5,3,1549,3,5,3],[12073],[5,3,3,5,3,7,3,5,3],[3,5,3,7,3,5],[5,3,7,3,5]]
private def rowTree161 : Cache := (row 127910473 12 [7] (row 126165973 14 [3,11] (row 124047743 12 [] (row 124039093 20 [7] (row 123975793 6 [] (leaf 123945959 3 []) .nil) (row 124046723 7 [2] (leaf 124046213 8 [2]) .nil)) (row 125882149 4 [1] (row 125788801 6 [3,5] (leaf 125193247 21 [5,9]) .nil) (leaf 125882221 16 [5,13]))) (row 126903163 3 [3] (row 126756481 15 [5,15] (row 126741943 11 [7,11] (leaf 126181303 20 [3]) .nil) (leaf 126765823 6 [])) (row 127836937 5 [] (row 127640353 15 [] (leaf 126903607 1 []) .nil) (leaf 127860223 21 [7,19])))) (row 144699817 7 [] (row 142721503 5 [] (row 133168771 23 [11] (row 133152769 16 [5,11] (leaf 127926013 19 [7]) .nil) (leaf 141418213 6 [])) (row 143365899 2 [] (row 143365333 10 [7] (leaf 143349691 3 []) .nil) (leaf 144692497 2 []))) (row 145816201 9 [3,9] (row 144768067 19 [] (row 144766519 12 [7] (leaf 144751099 4 []) .nil) (leaf 145591969 14 [7])) (row 147214303 8 [] (row 146753251 4 [] (leaf 145911223 15 []) .nil) (leaf 148270519 1 [])))))
private def wsTree161 : List (List Nat) := [[5,3,2423,3,5,3,3,5,3,13,3],[5,3,3,5,3,79,3,5,3,3,5,3],[3,593,3,109,3,7,3,17,3,983,3,7],[5,3,1321,3,5,3,3,5,3,23,3,5,3,21139,3,5,3,11,3],[5,3,11,3,5,3],[3,5,3],[3,3,11,3,197,3],[3,3,7,3,11,3,17],[3,7,3],[11,3,3,3],[7,3,5,3,3,5,3,3,5,3,7,3,5,3,71,3,5,3,15629],[17,3,47,3,3,157,3,17,3,23,3,3,43,3],[5,3],[13,3,769,3,3,281,3,251,3,19,3,13,3],[5,3,14197,3,5,3,3,5,3],[5,3,3,5,3,8311,3,5,3,11,3,5,3,646433,3,5,3,37,3],[5,3,71,3,5,3],[7,3,5,3,281],[5,3,7,3,5,3,419,3,5,3,93997,3,5,3,7],[11],[5,3,7,3,5,3,3,5,3,853,3,5,3,7,3,5,3,3,5],[47,3,5,3,31,3,5],[5,3,7,3,5],[131,3,7,3,11,3,17,3,7,3,3,19,3,7,3,62591,3,811,3,7,3,17],[41,3,7,3,3,331,3,7,3,3,61,3,7,3],[5,3,97,3,5,3,3,5,3,11,3,5,3,23,3,5,3,227431],[5,3,6803,3,5,3],[11,5],[5,3,17,3,5,3,3,5,3],[239,3,67],[67,3],[3917,3,3,13,3,23899,3],[701,3,5,3,23,3,5,3,19,3,5,3,181,3,5,3,163,3,5],[179,3,11,3,7,3,3,31531,3,7,3],[17,3,43,3],[11,3,31,3,17,3,3,43,3,11,3,17,3],[5,3,17,3,5,3,34807,3],[73,3,7,3],[5,3,11,3,5,3,17,3,5,3,67,3,5,3,17],[13]]
private def rowTree80 : Cache := row 123945821 2 [] rowTree160 rowTree161
private def rowTree162 : Cache := (row 151887871 22 [1,19] (row 150399091 18 [9,11,15] (row 149319361 8 [1] (row 148646513 7 [] (row 148549867 7 [] (leaf 148373221 11 []) .nil) (row 149241891 2 [1] (leaf 149240621 13 []) .nil)) (row 149685121 3 [1] (row 149646017 1 [] (leaf 149325581 9 [2,6]) .nil) (leaf 149685247 3 []))) (row 150478927 14 [] (row 150423661 5 [1] (row 150416831 9 [] (leaf 150415869 16 [4,9]) .nil) (leaf 150476861 1 [])) (row 151868251 3 [] (row 150862721 3 [] (leaf 150500347 10 [9]) .nil) (leaf 151869331 8 [])))) (row 156923021 4 [] (row 153970591 18 [3] (row 153064063 16 [3,7,11,15] (row 153047683 17 [] (leaf 151895047 12 []) .nil) (leaf 153073189 12 [5])) (row 155188027 6 [] (row 155170303 5 [] (leaf 153976831 4 []) .nil) (leaf 156818741 7 []))) (row 158034103 6 [] (row 157666163 1 [] (row 157560661 9 [] (leaf 157553911 1 []) .nil) (leaf 157758383 1 [])) (row 158126963 7 [] (row 158075873 5 [] (leaf 158069117 1 []) .nil) (leaf 158153573 5 [])))))
private def wsTree162 : List (List Nat) := [[3,13,3,7,3,3911,3,5333,3,7,3,109,3,13,3,7,3,3,79,3],[41,3,11,3,13,3,131,3,3,3,11,3,3,13,3],[3,23,3,7,3,389,3],[3,4327,3,53,3,7,3],[7,3,5,3,13,3,5],[17,3,11,3,9257,3,109,3,17,3,53],[17],[3,13,3,5,3,37,3,5,3,229,3,5,3],[3,163],[3],[3,3,5,3,3,5,3],[17,3,5],[7,3,5,3,941,3,5,3,563,3,5,3,7,3],[3,727,3,13],[3,37,3,5,3,67,3,5,3],[59,5,22343,7,5,13,7,5,7,139,19,5,11,13729],[3],[17,3,11],[3,7,3],[7,3,5,3,97,3,5,3,3],[37,3,43661,3,43,3,5209,3],[3,41,3,5],[23,3,3,18517,3,31,3,13,3,29,3,929,3,79,3,31,3],[5,3,3,5,3,3,5,3,3,5,3,3],[5,3,17,3,5,3,11,3,5,3,17,3,5,3,31,3,5],[47,3,5,3,19,3,5,3,268043,3,5,3],[14447,3,19,3,3,83,3,541,3,23,3],[13,3,5,3,17,3],[5,3,7,3,5],[28591,3,7,3],[3,7,3,5,3,3251,3],[5,3,11,3,5,3],[3],[23,3,127,3,13,3,491,3,41],[7],[3],[3,1201,3,173,3,7,3],[3,17,3,7,3],[3],[3,19,3,7,3]]
private def rowTree163 : Cache := (row 170209783 5 [] (row 165824863 15 [] (row 164637691 8 [5] (row 164048173 3 [] (row 164034943 4 [] (leaf 164024437 6 [1]) .nil) (row 164613971 12 [] (leaf 164532733 13 []) .nil)) (row 165301831 13 [] (row 164681537 1 [] (leaf 164640557 8 [2,6]) .nil) (leaf 165315757 11 []))) (row 165937053 18 [] (row 165935101 14 [5] (row 165916263 4 [] (leaf 165903181 8 [7]) .nil) (leaf 165936941 17 [10])) (row 166214723 12 [] (row 166170817 15 [] (leaf 166128481 4 []) .nil) (leaf 169807621 4 [])))) (row 187639273 4 [3] (row 171569199 3 [] (row 170718019 2 [] (row 170317541 1 [] (leaf 170215049 5 []) .nil) (leaf 171556531 14 [7])) (row 180389351 1 [] (row 171661843 7 [7] (leaf 171640253 1 []) .nil) (leaf 187101743 3 []))) (row 189251791 4 [] (row 189164681 6 [] (row 188116693 1 [] (leaf 187839331 5 []) .nil) (leaf 189251597 6 [])) (row 189541441 14 [3] (row 189398107 2 [1] (leaf 189271699 9 []) .nil) (leaf 189654307 7 [])))))
private def wsTree163 : List (List Nat) := [[5,3,11,3,5],[5,3,7,3,5,3,719,3,5,3,11,3,5,3,7],[43,3,7,3,3,31,3],[5,3,293],[5,3,151,3],[3,5,3,7069,3],[3,17,3,5,3,11,3,5,3,7,3,5],[5,3,7,3,5,3,73,3,5,3,31,3,5],[67,3,23,3,7,3,13,3,11,3,7,3,31],[3],[3,3,7,3,3,11],[14033,3,5,3,29,3,5,3,11,3,5],[5,7,11,13,5,3793,17,7,5,19471,7,61,5,7,17,13,5,123997],[13,3,109,3,3,1409,3,11,3,226643,3,13,3],[5,7,11,23],[31,3,2749,3,23,3,3],[3,7,3,5,3,11,3,5,3,3,5,3,7,3,5,3],[3,31,3,19,3,13,3,11,3,23,3,31],[13,3,5,3,11,3,5,3,7,3,5,3,13,3,5],[109,3,7,3],[7,3,53,3],[5,3,3],[7,5,37],[37,3],[3],[3,5,3,7,3],[5953,3,6271,3,83,3,3,79,3,1249,3,607,3],[3],[5,3,16273,3,5,3],[3],[3,13,3],[53,3,7,3],[3,5003,3,5,3,167],[5],[47,3,7,3,17749],[3,71693,3,89,3,41],[17,3,3,13,3,37,3,17,3,131,3,27239,3],[3],[5273,3,7,3,2731,3,13,3,7],[257,3,5,3,13,3,5]]
private def rowTree81 : Cache := row 158158543 18 [15] rowTree162 rowTree163
private def rowTree40 : Cache := row 148354543 12 [] rowTree80 rowTree81
private def rowTree164 : Cache := (row 198712831 15 [1] (row 191778429 9 [7] (row 191147647 10 [] (row 190386367 12 [5] (row 190386307 4 [] (leaf 190351537 8 [1]) .nil) (row 190855031 1 [] (leaf 190389891 11 [11]) .nil)) (row 191279009 4 [] (row 191164951 8 [] (leaf 191154967 5 [5]) .nil) (leaf 191289697 13 []))) (row 191888887 11 [5] (row 191852033 8 [] (row 191850367 12 [] (leaf 191790847 7 [5]) .nil) (leaf 191888863 12 [7])) (row 191889371 4 [] (row 191889021 14 [1,7] (leaf 191888981 1 []) .nil) (leaf 198689087 2 [])))) (row 199753347 5 [2] (row 199466471 6 [] (row 199102471 14 [1,11] (row 199005823 19 [] (leaf 198989569 11 [7,9]) .nil) (leaf 199233409 12 [])) (row 199721089 12 [5] (row 199717149 5 [1] (leaf 199621133 8 [6,8]) .nil) (leaf 199728201 4 [1]))) (row 200523871 7 [7] (row 200277443 8 [4] (row 200253377 13 [] (leaf 199753471 15 [13]) .nil) (leaf 200519821 1 [])) (row 200669701 13 [] (row 200555743 28 [3] (leaf 200548351 18 []) .nil) (leaf 200776643 10 [])))))
private def wsTree164 : List (List Nat) := [[3,13,3,7,3,29,3,71,3,7,3,79,3,13],[19,5,11,23,13,5,17,347],[1531,3,5,3,21617,3,5,3,1049,3],[11,3,5,3,3,5,3,103,3,5,3],[13,3,5,3],[3,5,3,23,3,5,3],[3],[149,61,41,5,11,19,67,5,87649,167],[3,5,3,11],[79,3,269,3,11,3,17,3],[23,3,5,3],[7,3,5,3,419,3,5,3,269,3,5,3,7],[109,3,5,3,3,5,3,7,3,5],[3,7,3,13,3,139,3,7],[13,3,5,3,7,3,5,3,29,3,5,3],[11,3,5,3,3,5],[5,3,41549,3,5,3,3,5,3,23,3],[3,7,3,5],[7,47,5,7,11,5,71,43,7,5,17,7],[3],[3,7],[233,5,239,73],[3,23,3,5,3,7],[3,7,3,101,3,2417,3,7,3,3,11,3],[5,3,17,3,5,3,67,3,5,3,7,3,5,3,47,3,5,3,17],[73,3,109,3,7,3,3,3,7],[7,3,23,3,13,3,7,3,61,3,83,3],[6329,3,7,3,3,89,3,7,3,661,3],[5,151,1847,7],[3,13,3,181,3,3],[13,7,5],[1607,3,2719,3,7,3],[3,7,3,3,43,3,7],[3,7,3,23,3,11,3,7,3,3191,3,29,3],[23,3,7,3,131,3,89899,3,7,3,29,3,3,7],[3463],[7019,3,7,3,13,3,53,3,7,3,71,3,59809],[5,3,3,5,3,73613,3,5,3,41,3,5,3,19,3,5,3,37,3,5,3,97,3,5,3,43,3],[23,3,29,3,2879,3,461,3,3259,3,236507,3,379,3,107,3,41,3],[3,17,3,7,3,53,3,375857,3,7]]
private def rowTree165 : Cache := (row 216018899 1 [] (row 210265123 7 [] (row 201326143 13 [] (row 201261061 20 [17,19] (row 200801921 14 [14] (leaf 200800771 12 [5,9]) .nil) (row 201325053 10 [2] (leaf 201325001 10 [2]) .nil)) (row 210257083 1 [] (row 210215861 8 [] (leaf 210193531 6 []) .nil) (leaf 210257503 5 []))) (row 210852721 7 [7] (row 210839851 6 [] (row 210378691 1 [] (leaf 210378331 4 []) .nil) (leaf 210844531 5 [])) (row 211349233 3 [] (row 210878341 16 [7] (leaf 210870271 13 [5]) .nil) (leaf 213769729 3 [1])))) (row 219520897 20 [] (row 218850371 1 [] (row 218049613 5 [] (row 217608401 2 [] (leaf 217159451 11 []) .nil) (leaf 218850127 9 [])) (row 219000577 4 [] (row 219000451 1 [] (leaf 218873471 5 []) .nil) (leaf 219494227 18 []))) (row 221222317 15 [1] (row 220724827 8 [] (row 220697041 4 [] (leaf 220496257 13 [9]) .nil) (leaf 220725247 19 [5])) (row 222198271 14 [] (row 222197257 12 [] (leaf 221248903 14 [11]) .nil) (leaf 222232447 14 [5])))))
private def wsTree165 : List (List Nat) := [[3],[5,3,1021,3,5,3,139],[5,3,11,3,5,3,7,3,5,3,557,3,5],[53,3,7,3,257,3,29,3,7,3,2226943,3,37,3,7,3,3,3],[3,83,3,5,3,29,3,5,3,11,3,5,3],[11,3,19,3,3,439,3,3,11,3],[5,71,73,5,47,37,119653,5,103],[3,3,5,3,2837,3,5,3,8329],[5],[3,7,3,5,3,43,3,5],[4703,3,4133,3,7,3],[5,3,7,3,5],[653,3,19,3,7,3],[31,3,547,3,251,3],[11],[13,3,107,3],[23,3,11,3,7],[5,3,11],[23,3,31,3,7,3,3,157,3,7,3,29,3,8623,3],[37,3,11,3,3,251,3,218081,3,71,3,11],[3,3167],[2251,3,5,3,13,3,5,3,7,3,5,3,272809,3,5,3,13,3,5,3],[3],[5,3,42179,3,5],[3,13],[3,11,3,5,3,8059,3,5,3,41,3],[31,3,5,3,131,3,5,3,467],[37,3,5,3],[13],[3,11,3,5,3],[53,3,5,3,43,3,5,3,7,3,5,3,11,3,5,3,327079,3],[3,5,3,17,3,5,3,7,3,5,3,17,3,5],[43,3,5,3,13,3,5,3],[23,3,17,3],[13,3,5,3,7,3,5,3,3,5,3,13],[11,3,5,3,3,5,3,7,3,5,3,677,3,5,3,31,3,5],[17,3,7,3,29,3,2819,3,7,3,601,3,47,3],[79,3,5,3,7,3,5,3,331,3,5,3],[5,3,7,3,5,3,139,3,5,3,3,5,3],[1013,3,5,3,3,5,3,13,3,5,3,181,3]]
private def rowTree82 : Cache := row 200777791 6 [3] rowTree164 rowTree165
private def rowTree166 : Cache := (row 229600621 13 [1,5] (row 227797741 13 [3,5,9] (row 226963351 7 [] (row 226633151 14 [] (row 222296363 16 [] (leaf 222241027 12 []) .nil) (row 226656823 12 [11] (leaf 226656751 10 [3,7]) .nil)) (row 227025187 1 [] (row 226972621 3 [] (leaf 226972549 3 []) .nil) (leaf 227693069 6 []))) (row 228400283 6 [] (row 227835841 5 [] (row 227807011 4 [1] (leaf 227806939 17 [5]) .nil) (leaf 227839351 5 [1])) (row 229012169 1 [] (row 228890551 12 [1] (leaf 228889093 12 []) .nil) (leaf 229566853 15 [])))) (row 240409951 2 [1] (row 238641211 3 [] (row 229637851 4 [1] (row 229637633 5 [2] (leaf 229636607 10 [6,8]) .nil) (leaf 238638679 1 [])) (row 239937583 1 [] (row 238654081 3 [] (leaf 238644811 5 [3]) .nil) (leaf 240394621 1 [1]))) (row 246152649 1 [] (row 244004443 4 [] (row 244000333 10 [] (leaf 240530911 4 []) .nil) (leaf 244004581 6 [])) (row 248061823 2 [] (row 247950953 13 [4,6,10] (leaf 246155711 2 []) .nil) (leaf 248081773 7 [7])))))
private def wsTree166 : List (List Nat) := [[3,17,3,3,11,3,47,3,17,3,193],[11,3,3,3,17,3,3,11,3,48799],[19,3,53,3,11,3,131],[3,23,3,5,3,19,3,5,3,13,3,5,3,227],[3,7,3,127,3,19,3,7,3,167087,3,11,3,7,3,1987],[109,3,5,3,19,3,5,3,7,3,5,3],[5,3,7,3,5,3,11,3,5,3,3],[1801,3,3,3187,3,3,11,3],[7],[311,3,7],[229,3,19],[3,5,3,17,3,5],[3,17,3,31,3,41],[71,3,23,3,7],[3,461,3],[23,3,3373,3,3,11,3,149,3,47,3,1423,3,1741,3,11],[3,223,3,29],[3],[3,7,3,11,3,13,3,7,3,61,3],[5,3,31,3,5,3,23,3,5,3,4909,3],[5,3,29,3,5,3,2131,3,5,3,37,3,5,3,11],[3],[7,3,1327],[3,17,3],[3,3,293,3],[3,47,3,7,3,3,3,7],[2851],[5],[11,3,7],[383,3,3,16217],[],[11],[5,3,41,3],[5,3,13,3,5,3,19,3,5,3],[89,3,19,3],[31,3,11,3,7,3],[5,3],[3,12143,3,3,3,13,3,3,29,3],[3,149],[5,3,1597,3,5,3]]
private def rowTree167 : Cache := (row 259979263 12 [7] (row 255265123 9 [7] (row 252361063 11 [11] (row 251764663 15 [] (row 251494417 1 [] (leaf 250364371 14 [3]) .nil) (leaf 252316543 13 [])) (row 253778773 4 [] (row 253444831 2 [] (leaf 253317121 5 []) .nil) (leaf 253790833 6 []))) (row 255721471 16 [1] (row 255658267 12 [] (row 255327769 3 [] (leaf 255311743 12 [7]) .nil) (leaf 255719521 8 [])) (row 255850591 20 [1,5,17] (row 255850531 14 [7] (leaf 255813121 13 [5]) .nil) (leaf 255852511 15 [1])))) (row 291680353 10 [] (row 286729951 2 [] (row 282968513 1 [] (row 282836443 4 [] (leaf 266305411 18 [1,17]) .nil) (leaf 285151927 5 [])) (row 289542601 3 [] (row 289536073 11 [] (leaf 289369387 5 [1]) .nil) (leaf 291663583 10 [7]))) (row 294428671 3 [] (row 293506441 2 [] (row 291791233 10 [] (leaf 291682231 17 [13]) .nil) (leaf 294220489 5 [])) (row 297292643 4 [] (row 297002581 4 [] (leaf 296746159 9 []) .nil) (leaf 298408741 10 [5])))))
private def wsTree167 : List (List Nat) := [[5,3,4021,3,5,3,3,5,3,55381,3],[5,3,7,3,5,3,3,5],[5,3,23,3,5,3,13,3,5,3],[5,3,11,3,5,3,23,3,5,3,19,3,5,3,89],[4583],[47,3,3,19,3,839,3,7573,3,2543,3,846973,3],[5,3,71,3,5,3,353,3,5,3,11,3,5],[5,3,151,3],[71,3],[83,3,7,3,31],[5,3,3299,3,5,3],[3,13,3,17,3,19,3,199,3,1879,3,17,3,13,3],[7,3,5,3,367,3,5,3,47,3,5,3],[7,3,19],[5,3,7,3,5,3,3,5,3,768983,3],[29,3,7,3,19,3,263,3],[3,11,3,3,103,3,43,3,937,3,11,3,1283,3,3,883,3],[53,3,23,3,1523,3,3,11,3,83,3,227,3],[7,3,13,3,3,7,3,131,3,113,3,7],[3,13,3,14303,3,2953,3,11,3,22643,3,1427,3,13],[5,3,283,3,5,3,11,3,5,3],[7,3],[3],[5,3,7,3],[3,7,3,2267,3,186469,3,7,3,37,3,31,3,7,3,3],[7,3,5,3,19],[7933,3,11],[5,3,7,3,5,3,53,3,5,3,269],[3,5,3,11],[5,3,7,3,5,3,3,5,3],[409,3,239],[7,3],[5,3,43,3,5,3,11,3,5,3],[1129,3,7,3,1171,3,103,3,7,3,37,3,3,7,3,3767],[31,3,439,3,317],[3,31,3,7],[73,3,7,3],[11,3,73,3,701,3,821,3,13],[13,3,7,3,3,29,3,7,3]]
private def rowTree83 : Cache := row 248095277 4 [] rowTree166 rowTree167
private def rowTree41 : Cache := row 222232573 16 [7,11] rowTree82 rowTree83
private def rowTree20 : Cache := row 190167871 12 [1,7] rowTree40 rowTree41
private def rowTree168 : Cache := (row 315115201 2 [] (row 301006749 7 [4] (row 300834813 5 [3] (row 298653581 1 [] (row 298638721 10 [9] (leaf 298483401 4 [2]) .nil) (row 300822503 4 [] (leaf 299634497 3 []) .nil)) (row 300951713 11 [6,8] (row 300935351 1 [] (leaf 300847321 6 []) .nil) (leaf 300990463 11 [11]))) (row 306181783 15 [] (row 303792127 15 [] (row 303775741 19 [3,7,11,17] (leaf 303720121 15 []) .nil) (leaf 306151423 20 [])) (row 315094951 6 [] (row 313843289 2 [] (leaf 313763531 6 []) .nil) (leaf 315095581 10 [3])))) (row 328048663 7 [] (row 316253341 7 [1] (row 316151413 8 [3] (row 316134759 5 [] (leaf 316132321 13 [13]) .nil) (leaf 316247783 9 [4])) (row 316316851 11 [5,11] (row 316314623 10 [10] (leaf 316299261 9 [6,7]) .nil) (leaf 316317063 3 []))) (row 329094719 4 [] (row 328225717 12 [] (row 328070143 12 [] (leaf 328048873 6 []) .nil) (leaf 329021821 10 [])) (row 329275391 9 [] (row 329275389 5 [] (leaf 329221799 17 []) .nil) (leaf 329280901 3 [])))))
private def wsTree168 : List (List Nat) := [[293,3],[2371,5,7,11,5,137],[5,719,89,5],[3],[491,3,11,3,197,3,83761,3,3],[61,11,5],[3,7,3,19],[3,2269,3],[3,13,3,17,3,3,3,23,3],[3],[19,3,223,3,233,3],[5,3,37,3,5,3,7,3,5,3],[5,3,395137,3,5,3,17,3,5,3,11,3,5,3,17],[421,3,5,3,7,3,5,3,823,3,5,3,331,3,5],[389,3,3,14071,3,3,37,3,3,107,3,1299899,3,3,97],[19,3,43,3,17,3,31,3,1823,3,70199,3,17,3,2141297],[5,3,41,3,5,3,7,3,5,3,11,3,5,3,37,3,5,3,7,3],[11,3,107,3,103,3],[3,5],[3,137,3,5,3,79],[1051,3,3,113,3,2777,3,13,3],[5,3,727,3,5,3,11],[3,881,3,37,3,11],[5,3,3,5,3,7,3],[11,5,13,5381,331],[23,3,7,3,11,3,53,3,7,3,17,3],[3,17,3,3,11,3,258131,3],[7,3,683,3,3,7,3,449,3],[3,7,3,11,3,31,3,7,3],[19,11,13,5,23,5,173],[5,13,11],[3,5,3,317],[11,3,5,3,439,3,5,3,7,3,5,3],[5,3,19,3,5,3,41,3,5,3,7,3],[5,3,53,3,5,3],[823,3,11,3,7,3,37,3,19,3],[3,6793,3,5,3,11,3,5,3],[17,5,19,53,7],[3,5,3,7,3,5,3,661,3,5,3,859,3,5,3,7,3],[7039,3,757]]
private def rowTree169 : Cache := (row 378530413 4 [] (row 338474791 10 [5] (row 331612481 4 [2] (row 331010047 9 [5] (row 331009837 9 [5] (leaf 330604717 2 [1]) .nil) (row 331027841 6 [] (leaf 331020091 9 []) .nil)) (row 332321347 9 [] (row 331873671 8 [1] (leaf 331820077 19 []) .nil) (leaf 332337223 4 []))) (row 343102989 3 [1] (row 341546197 1 [] (row 340616711 3 [] (leaf 340376269 9 []) .nil) (leaf 341770433 3 [])) (row 378231761 1 [] (row 377080843 10 [7] (leaf 376141267 2 []) .nil) (leaf 378467113 10 [3])))) (row 380335741 10 [] (row 379346587 3 [] (row 378796153 7 [] (row 378772673 5 [] (leaf 378543909 1 []) .nil) (leaf 379284133 4 [])) (row 380278783 8 [] (row 380271361 9 [] (leaf 379533277 1 []) .nil) (leaf 380280071 26 [10,26]))) (row 380755967 5 [] (row 380703013 13 [] (row 380678503 2 [] (leaf 380560199 5 [4]) .nil) (leaf 380703073 10 [3])) (row 382309387 17 [] (row 382298671 1 [] (leaf 381584383 8 [7]) .nil) (leaf 382331617 7 [1])))))
private def wsTree169 : List (List Nat) := [[5,3,17,3],[7,3,13,3,3,7,3,673,3],[3,3,5],[7,3,5,3,3,5,3,23],[7,3,5,3,3,5,3,5591],[3],[3,9181,3,5,3,167],[11,3,31817,3,53,3,613,3,29],[11,3,5,3,53,3,5,3,7],[176599,53,5,9551,13,11,5],[11,3,5,3,181,3,5,3,7,3,5,3,103,3,5,3,29,3,5],[5,3,7,3],[5,2887],[601],[3,541,3],[6967,3,107,3,7,3,61,3,11],[3,73,3],[3],[5,3,11,3,5,3,3,5,3],[29,3],[5,3,3,5,3,127,3,5,3],[263,3,42589,3,7,3,13,3,223,3],[7,3,5],[5,3,7,3,5,3,257],[3,73,3,43,3],[2221],[5,3,59,3],[5,3,23,3,5,3,19,3],[2531,3,7,3,19,3,11,3,7],[7],[3,37,3,5,3,19,3,5,3,3,5,3,23,3,5,3,109,3,5,3,953,3,5,3],[3,23,3,7,3],[5,3,17,3,5,3,83,3,5,3,13,3,5],[5,3],[3,5,3,3],[5,3,3,5,3,41,3,5,3],[641,3,5,3,17,3,5,3,18757,3,5,3,17,3,5,3,41],[37],[5,3,64781,3,5,3,3],[3,5,3,23,3,5]]
private def rowTree84 : Cache := row 329765143 7 [] rowTree168 rowTree169
private def rowTree170 : Cache := (row 399456529 2 [] (row 397425661 16 [13] (row 383777657 1 [] (row 383639551 6 [] (row 383479597 3 [] (leaf 382517287 19 [1,5,13]) .nil) (row 383766527 7 [] (leaf 383707567 4 [1]) .nil)) (row 397353917 13 [4,10] (row 383778041 11 [] (leaf 383778039 12 [4]) .nil) (leaf 397425151 14 [3,5,11]))) (row 398982407 10 [2] (row 398206849 12 [1] (row 398204941 13 [] (leaf 398011903 20 []) .nil) (leaf 398932181 9 [])) (row 399450497 9 [4] (row 399434297 5 [2] (leaf 399195053 10 [10]) .nil) (leaf 399456401 3 [])))) (row 401291941 6 [] (row 400506563 9 [4,6] (row 399506567 6 [] (row 399506313 10 [3,4,10] (leaf 399458307 3 []) .nil) (leaf 400504843 4 [])) (row 401208331 1 [] (row 401096887 20 [] (leaf 401023261 15 []) .nil) (leaf 401285281 14 [7]))) (row 402603647 14 [12] (row 401603459 8 [] (row 401555201 5 [] (leaf 401554051 9 []) .nil) (leaf 402497551 4 [])) (row 418220779 4 [] (row 402651967 16 [9] (leaf 402650111 12 [10]) .nil) (leaf 418247449 3 [])))))
private def wsTree170 : List (List Nat) := [[2819,3],[11,3,47,3,14557,3,41,3,35771,3,11,3,3,23,3],[3],[37,3,7,3,41,3],[7,3,5],[3,5,3,3,5,3,89,3,5,3,3,5,3,23,3,5],[3,19,3,7,3,37,3],[3,5,3],[3,7,3,3,13,3,7,3,3,15823,3],[3,13,3,5,3,33469,3,5,3,137,3],[13007,5,7,19,5,23,47,7,5,47819,7],[7,3,3,3,7,3,11,3,3,7,3],[3,3,173,3,37,3,127649,3,15797],[3,11,3,109,3,53,3,229,3,47,3],[107,3,7,3,15241,3,19,3,7,3,181,3,809],[5,3,17,3,5,3,67,3,5,3,7,3,5,3,607,3,5,3,17,3],[3,15439,3,5,3,19,3,5,3],[3,8849,3,3,457,3,17,3],[3,3,11,3],[3,13,3,17,3,47,3,11,3],[3,11,3],[11,3,7,3,13,3],[3,7,3,3,3,7,3],[3,53,3,11,3,41],[5,29,5,3181,11,43,5],[11,151,5],[5,3,3313,3],[53],[17,3,5,3,7,3,5,3,17,3,5,3,7211,3,5,3,7,3,5,3],[37,3,233,3,7,3,811,3,139,3,7,3,163,3,19],[13,3,23,3,101,3,3,17,3,431,3,13,3],[3,137,3,3109,3,23,3,3527,3,13,3,3,757487],[3,5,3,193,3,5,3,11],[3,11,3,5,3],[17,3,5167,3,23,3,11,3,17],[17,3,7,3],[7,3,23,3],[7,3,5,3,37,3,5,3,3,5,3,7,3,5,3],[3,31,3,5,3,311,3,5,3,3,5],[7,3,19]]
private def rowTree171 : Cache := (row 441396187 18 [] (row 435453833 3 [2] (row 427535491 2 [] (row 421680871 8 [1] (row 421663321 5 [] (leaf 418434943 4 []) .nil) (row 427485571 7 [] (leaf 423349441 5 [5]) .nil)) (row 434299557 2 [1] (row 434295031 1 [] (leaf 433757063 6 []) .nil) (leaf 435242737 4 []))) (row 438961657 4 [] (row 437542033 1 [] (row 437448603 2 [] (leaf 436180183 2 []) .nil) (leaf 438001537 2 [])) (row 441041917 5 [] (row 440924569 1 [] (leaf 438980263 16 []) .nil) (leaf 441388417 5 [])))) (row 455034623 2 [2] (row 444397567 8 [] (row 442444633 15 [] (row 442444423 13 [] (leaf 441449233 10 []) .nil) (leaf 442498807 24 [])) (row 453902221 3 [] (row 453313429 7 [] (leaf 453290177 5 []) .nil) (leaf 454195561 13 []))) (row 455638789 11 [11] (row 455607993 6 [2] (row 455607881 16 [] (leaf 455595409 14 [5,9]) .nil) (leaf 455630081 9 [])) (row 455663613 8 [8] (row 455663423 12 [6] (leaf 455639297 9 [8]) .nil) (leaf 455678701 5 [])))))
private def wsTree171 : List (List Nat) := [[79,3,5,3,13,3,5,3,7,3,5,3,71,3,5,3,13,3],[3,3],[17,3],[3,11,3,59,3,17,3],[29,3,73,3,7],[5,3,47,3],[37649,3,11,3,7,3,13],[7,3,199,3],[17],[17],[3,11,3,34673,3,13],[11,3,5,3],[1487,3,5,3],[5],[5,17],[5,3],[11,3],[23,3,5,3,827],[13],[5,3,7,3,5,3,241,3,5,3,32261,3,5,3,7,3],[17,3,5,3,31],[3],[67,3,5,3,65983,3,5,3],[5,3,7,3,5,3,127,3,5,3,17,3,5,3,7],[5,3,7,3,5,3,4817,3,5,3,23,3,5],[5,3,7,3,5,3,39397,3,5,3],[10867,3,5,3,7,3,5,3,31,3,5,3,195659,3,5,3,7,3,5,3,1511273,3,5,3],[257,3,31],[19,3,419,3,7,3,11],[3,29,3,7,3],[11,3,7,3,1723,3,13669,3,7,3,11,3,30839],[7,3,23,3,43,3,7,3,13,3],[5,7,13,5,7],[3,11,3,5,3,7,3,5,3,519413,3,5,3,251,3,5],[29,3,461,3,3,157,3,3,19,3,97,3],[3,13,3,5,3,11,3,5,3],[5,19157,29,11,5,3257,13553],[3,17,3,151,3,3,11273,3,17,3,83],[3,11,3,13,3,7,3,3],[19,3,113,3,7]]
private def rowTree85 : Cache := row 418434733 11 [3] rowTree170 rowTree171
private def rowTree42 : Cache := row 382332037 13 [13] rowTree84 rowTree85
private def rowTree172 : Cache := (row 500755117 12 [] (row 481038391 4 [] (row 459201241 6 [] (row 459143049 4 [] (row 457781101 13 [] (leaf 457722913 9 []) .nil) (row 459182263 18 [] (leaf 459175811 6 []) .nil)) (row 477280351 7 [] (row 466238893 5 [] (leaf 459259903 4 []) .nil) (leaf 480986983 9 []))) (row 492311273 9 [] (row 489168613 4 [] (row 488008879 10 [] (leaf 481051093 4 []) .nil) (leaf 491991443 4 [])) (row 496186891 10 [5] (row 496184851 9 [1] (leaf 495905493 6 [2]) .nil) (leaf 500719399 7 [3])))) (row 510655051 2 [] (row 507447169 17 [3] (row 506964673 9 [] (row 503466241 2 [] (leaf 503437273 4 []) .nil) (leaf 507080191 5 [3])) (row 507707383 10 [7] (row 507622111 3 [] (leaf 507621901 2 []) .nil) (leaf 510593689 2 []))) (row 511701181 12 [] (row 511595011 12 [] (row 511442941 16 [] (leaf 511378561 14 [1,7,13]) .nil) (leaf 511611391 12 [])) (row 519958657 4 [1] (row 511705021 24 [1,9] (leaf 511703623 6 []) .nil) (leaf 519962623 9 [3])))))
private def wsTree172 : List (List Nat) := [[2341,3,5,3,7,3,5,3,55147,3,5,3],[3623,3,7,3],[89,3,13,3,7,3],[71,5,7,829],[14221,3,7,3,13,3,11,3,7,3,3583,3,88853],[5,3,19,3,5,3,7,3,5],[5,3,7,3,5,3,47,3,5,3,71,3,5,3,7,3,5,3],[3,113,3,5,3,53],[997,3,691,3,7,3,197],[5,3,7,3,5],[5,3,29,3],[5,3,7,3,5,3,2957,3,5],[3,11,3,9521,3,13,3,29,3],[5,3,797,3],[11,3,7,3,103,3,211,3,7,3],[5,3,12689,3],[3,17393,3,11],[7,3,13,3,3,7,3,11,3],[3,7,3,19,3,11,3,7],[5,13,1571,5,23],[1193,3,3,13,3,389],[7,3],[31,3,3,17,3,1511,3,13,3,19,3,17,3,5273,3,23],[5,3,31,3,5,3,10141,3,5],[67,3],[5,3,41,3],[13,3,3,7],[5,3,7,3,5,3,3,5,3],[37,3,11],[11,3],[7,3],[9007,3,239,3,17,3,37,3,11,3,211,3],[7,3,13,3,223,3,7,3,61,3,59,3],[19,3,17,3,7,3,23039,3,227,3,7,3,71,3,29,3],[3,7,3,53,3,3,7,3,157,3,3],[7,3,13,3,73,3,7,3,107,3,69127,3],[3,5,3],[3,3833,3,7,3,2143,3,3,7,3,1153,3,1571,3,7,3,107,3,563,3,7,3],[5,3,19,3,5,3],[5,3,3,5,3,67,3,5]]
private def rowTree173 : Cache := (row 596962357 8 [] (row 583663543 18 [] (row 578738773 4 [3] (row 573462403 9 [] (row 536866807 22 [17] (leaf 532672417 17 []) .nil) (row 574835873 3 [] (leaf 574802149 9 [3]) .nil)) (row 579072451 6 [] (row 579053971 1 [1] (leaf 578806999 4 []) .nil) (leaf 583659163 7 []))) (row 588856201 12 [7] (row 588749521 2 [1] (row 587013187 3 [] (leaf 587012821 3 []) .nil) (leaf 588777271 5 [3])) (row 594197941 4 [] (row 593492863 20 [] (leaf 593420719 8 [3]) .nil) (leaf 596956847 7 [])))) (row 601565561 1 [] (row 597302323 9 [7] (row 597268681 14 [13] (row 597204277 1 [] (leaf 596962991 11 [10]) .nil) (leaf 597298271 10 [])) (row 598878017 4 [] (row 598352231 15 [10,14] (leaf 597307289 5 []) .nil) (leaf 601522651 8 []))) (row 602013487 14 [5] (row 601901933 3 [] (row 601667229 10 [3,9] (leaf 601662847 17 []) .nil) (leaf 602009103 7 [])) (row 607551103 16 [7] (row 607501897 6 [] (leaf 603454337 3 [2]) .nil) (leaf 607551487 19 [])))))
private def wsTree173 : List (List Nat) := [[43,3,5,3,79,3,5,3],[5,3,7,3,5,3,67,3,5,3,107,3,5,3,7,3,5,3],[5,3,3],[5,3,41,3,5,3,11,3,5],[29,3,5,3,59,3,5,3,7,3,5,3,2297,3,5,3,3,5,3,7,3],[7,3,5,3,131,3,5,3,11,3,5,3,7,3,5,3,43],[3,233,3],[263,3,3,23,3,17,3,15259],[9199,3,179,3,283,3],[],[17,3,7,3],[5,3,587,3,5,3,1627],[23,3,19,3,11,3,3,381637,3,811,3],[3],[13,3,5],[503,3,13],[29,3,3,23],[31,3,7,3],[5,3,11,3,5,3,37,3,5,3,13,3,5,3,853,3,5,3,17,3],[61,3,3,67,3,17,3],[3,11,3,7,3,107,3],[3],[5,3,241,3,5,3,3,5],[23,3,1163,3,7,3,41,3,293,3,7,3,3],[13],[3,7,3,5,3,1723,3,5,3,3],[3,479,3,5,3,433,3,5,3,109],[3,13,3,107],[3,4801,3,5,3,7,3,5,3,3,5,3,3],[3,5,3,31,3],[863,3,29,3,7,3,247339,3],[22441,3,5,3,3,5,3,47,3,5,3,113,3],[3,23,3],[13,5,11,7,5,353,7,5],[84131,3,5,3,7,3,5,3,7665067,3,5,3,983,3,5,3,7],[5,11,19,61,5,37,29],[5,3,36979,3,5,3,3,5,3,16729159,3,5,3,53,3],[127,3,5,3,7,3],[3,3],[7,3,5,3,151,3,5,3,31,3,5,3,7,3,5,3,173,3,5]]
private def rowTree86 : Cache := row 532610821 15 [5,13] rowTree172 rowTree173
private def rowTree174 : Cache := (row 658562227 11 [] (row 632628991 9 [5] (row 627685181 2 [2] (row 625383163 2 [] (row 612366631 14 [] (leaf 612228103 12 []) .nil) (row 627680057 10 [] (leaf 626959703 4 []) .nil)) (row 632506621 10 [1,3] (row 632269307 6 [2,4] (leaf 630252991 2 []) .nil) (leaf 632506681 9 [1]))) (row 658019639 8 [] (row 656139527 9 [] (row 656031913 3 [] (leaf 656017357 6 []) .nil) (leaf 656445343 4 [])) (row 658549357 13 [9] (row 658455673 3 [] (leaf 658429087 9 []) .nil) (leaf 658554943 9 [])))) (row 663299261 5 [] (row 661939283 3 [] (row 661587757 11 [9] (row 658726721 1 [] (leaf 658562691 9 [5]) .nil) (leaf 661587967 9 [])) (row 662049539 15 [] (row 662019713 6 [4] (leaf 662018047 9 []) .nil) (leaf 662067547 1 []))) (row 663747341 4 [] (row 663746709 5 [3] (row 663663997 2 [1] (leaf 663627071 4 []) .nil) (leaf 663747131 10 [])) (row 664674463 8 [] (row 664660897 8 [] (leaf 664524097 5 []) .nil) (leaf 664856707 3 [])))))
private def wsTree174 : List (List Nat) := [[17,3,5,3,13,3,5,3,7,3,5],[13,3,7,3,3,107,3,7],[3],[5,3],[17,3,23,3,7,3,11,3,17,3,7,3,19,3],[5,3,67559,3,5,3,7,3,5,3,19,3],[3,23,3,7,3,173,3,11,3,7],[3,6607,3,3617],[3,3,11,3,13,3,1821791,3],[3,3,3,41],[7,3],[3,83891,3,7,3,5477,3,37],[3,5,3,7,3,5,3,53],[3,17,3,19,3,7,3,271,3],[5,3,52249],[11,3,5,3,7,3],[5,3,7,3],[7,3,5,3,13,3,5,3,3,5,3,7],[5,3,7],[47,3,5,3,139,3,5,3,7],[5,3,20611,3,5,3,7,3,5],[3,7,3,5,3],[3,28711,3],[11,3,5,3,9781,3,5,3,3,5],[3],[11,19,521,5,34981,37,5,15889171],[97,3,5,3,9791,3,5,3,787],[3,5,3,7,3,5,3,18959,3,5,3,211,3,5,3],[3,11,3,3,11392649],[29,3,5,3,577,3,5,3,12391],[23],[3,13,3,5],[439,5,19,11],[3],[3,7,3,5],[3,11,3,5,3,71,3,5,3,137],[5,3,103,3,5,3,23,3],[173,3,5,3,11,3,5,3],[11,3,5,3,2371],[7,3,5]]
private def rowTree175 : Cache := (row 758640469 6 [3] (row 754608373 10 [] (row 686551669 12 [] (row 680860123 1 [] (row 680838853 7 [3] (leaf 671628901 6 [5]) .nil) (leaf 682889213 4 [])) (row 751093113 2 [] (row 748409359 3 [] (leaf 686560109 14 []) .nil) (leaf 751158101 11 []))) (row 757007021 9 [] (row 756997889 4 [] (row 756934153 10 [] (leaf 756633511 13 []) .nil) (leaf 757006177 9 [])) (row 758119049 6 [] (row 757570367 10 [4] (leaf 757204561 11 [7]) .nil) (leaf 758443793 7 [6])))) (row 764602537 3 [] (row 761557123 9 [3] (row 761372499 1 [1] (row 761037007 5 [] (leaf 758709703 4 []) .nil) (leaf 761545471 11 [])) (row 764566111 5 [1,5] (row 763168577 4 [] (leaf 761558929 3 [3]) .nil) (leaf 764590531 9 [3,7]))) (row 765034573 13 [] (row 764684227 9 [] (row 764663233 8 [] (leaf 764616613 11 []) .nil) (leaf 764684287 9 [])) (row 767113471 8 [3] (row 765534271 5 [] (leaf 765057541 2 []) .nil) (leaf 767164207 12 [5])))))
private def wsTree175 : List (List Nat) := [[9473,3,3,113,3],[5,3,7,3,5,3,23,3,5,3],[37,3,239,3,13,3,331,3,277,3,71,3],[5],[5,3,3,5,3,13],[19,3,227,3,3],[3,73,3,67],[5,73],[281,3,509],[3,5,3,7,3,5,3,11,3,5,3,13,3,5],[3,47,3,5,3,7,3,5,3,11,3],[3,17,3,5,3,7,3,5,3],[3,5,3,7],[5,3,19,3,5,3,11,3,5,3],[7,3,11,3,109,3,7,3,23,3,29,3,7],[7,3,5,3,67,3,5,3,1375481],[3,5,3,131,3,5],[3,17,3,3,7,3,11,3,17],[53,3,7,3,73,3,3,7,3,83],[3,7,3,27893,3,3],[11,3,5],[5,3,3,5,3,11,3,5],[],[23,3,5,3,41],[5,3,19,3],[3643,3,7,3,13,3,463,3,7,3,1789],[3,7,3],[3,37,3,12197],[509,3],[409,3,3,193,3,3,523],[5,3,61,3,5,3,32621,3,5,3,7,3,5],[9743,3,5,3,11,3,5,3,13],[5,3,17077,3,5,3,61,3],[5,3,19,3,5,3,71,3,5,3,179],[43,3,5,3,73,3,5,3,31],[13,3,3,124897,3,953,3],[1621,3,11,3,563],[11,3],[19,3,5,3,3,5,3,199,3,5,3]]
private def rowTree87 : Cache := row 664961153 1 [] rowTree174 rowTree175
private def rowTree43 : Cache := row 607576063 10 [3] rowTree86 rowTree87
private def rowTree21 : Cache := row 457517791 4 [] rowTree42 rowTree43
private def rowTree10 : Cache := row 298457741 6 [] rowTree20 rowTree21
private def rowTree176 : Cache := (row 802321771 7 [] (row 798489101 4 [] (row 797868167 10 [2,6] (row 795955609 11 [] (row 794851327 22 [9] (leaf 767532991 7 [1,7]) .nil) (row 796926007 10 [] (leaf 796413697 16 [13]) .nil)) (row 798355423 14 [3] (row 798353461 13 [9] (leaf 797964053 10 [10]) .nil) (leaf 798388583 12 [4]))) (row 801105761 18 [10] (row 799012499 2 [] (row 798916233 11 [2,3,8] (leaf 798852227 14 [4]) .nil) (leaf 799014911 12 [10])) (row 802224127 13 [] (row 802193407 18 [] (leaf 802120057 11 []) .nil) (leaf 802285591 10 [9])))) (row 805300007 19 [10] (row 803102977 2 [] (row 802668511 18 [5] (row 802582351 9 [3] (leaf 802521571 9 [3]) .nil) (leaf 802683397 17 [13])) (row 805203967 10 [] (row 805169153 11 [2] (leaf 803110019 9 []) .nil) (leaf 805300003 14 []))) (row 840642337 3 [] (row 836875009 1 [] (row 805304831 20 [6,18] (leaf 805300211 17 []) .nil) (leaf 836897107 4 [])) (row 843081517 16 [1] (row 841083391 5 [1,5] (leaf 841014409 12 [5]) .nil) (leaf 843310261 1 [])))))
private def wsTree176 : List (List Nat) := [[709,3,19,3,1381,3,28229],[3,11,3,5],[3,3,701,3,3,2273,3,112337],[13,3,7,3,2377,3,191953,3,7,3,107],[7,3,5,3,59167,3,5,3,3,5,3,7,3,5,3,47,3,5,3,11,3],[3,7,3,17,3],[13,3,5,3,83,3,5,3,124909,3],[17,3,5,3,7,3,5,3,11,3,5,3,3,5,3],[5,3,3,5,3,11,3,5,3,41,3,5,3],[58153,3,113,3,463,3,24533,3,3,23,3,389],[3,23,3,17,3,547,3,13,3],[3,11,3,3,1723,3,29,3,23,3,11],[3,23,3,5,3,7,3,5,3,3,5,3,18289,3,5,3,7],[3,5],[5,53,5,11,19,5,349,827429],[3,59,3,3,113,3,1483,3,13,3,23,3,47],[3,7,3,5,3,71,3,5,3,3,5],[17,3,5,3,5059,3,5,3,17,3,5,3,29],[103,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,29,3],[7,3,5,3,13,3,5,3,11,3,5],[619,3,29,3,7,3,11,3,3],[3,29,3,293,3,7,3,19,3,3,7,3,102299,3,23,3,7,3],[11,3],[29,3,7,3,3,73,3,7,3,37,3,11,3,7,3,19,3],[7,3,3,11,3,7,3,17],[13,3,3,6997,3,1319,3,59],[241,3,5,3,11,3,5,3,43,3,5,3,3,5,3,379],[31,3,5,3,19,3,5,3,7,3],[3,3,13,3,113,3,31469,3,4813,3],[3,5,3,37,3,5,3,131,3],[5,3,193,3,5,3,7,3,5,3,41,3,5,3],[19,3,5],[43],[3,7,3,5,3,3,5,3,11,3,5,3,7,3,5,3,3,5],[3,7,3,5,3,499,3,5,3,11,3,5,3,7,3,5,3],[7,3,5,3],[3,5,3,43,3,5,3,859,3,5,3,53,3,5,3],[3,7,3],[7,3,43,3,3,7,3,31,3,3917,3],[23]]
private def rowTree177 : Cache := (row 910013693 10 [2,4] (row 882722947 2 [] (row 873187529 4 [] (row 855094363 2 [] (row 846696931 10 [5,7] (leaf 843402697 5 [5]) .nil) (row 872111143 4 [] (leaf 872111083 8 []) .nil)) (row 877906933 13 [7] (row 875317243 22 [] (leaf 874904489 8 []) .nil) (leaf 881851297 2 [1]))) (row 889190699 14 [4,8] (row 884991181 16 [3,11] (row 882791953 6 [] (leaf 882768643 3 []) .nil) (leaf 888792451 3 [])) (row 908342131 10 [] (row 906617407 7 [5] (leaf 906580163 8 [2]) .nil) (leaf 909002881 2 [])))) (row 915113911 8 [5] (row 911327223 8 [4,6] (row 910667189 2 [] (row 910628791 10 [] (leaf 910622773 3 []) .nil) (leaf 911160363 5 [])) (row 915001783 13 [3,11] (row 914931961 18 [1,5,13] (leaf 913764343 12 []) .nil) (leaf 915107863 6 []))) (row 918396929 9 [4] (row 916151167 7 [1] (row 916053121 9 [] (leaf 915450733 14 []) .nil) (leaf 916159927 9 [9])) (row 954607057 2 [1] (row 954509221 10 [] (leaf 918454269 15 [5]) .nil) (leaf 962020681 13 [9])))))
private def wsTree177 : List (List Nat) := [[3,3,3,7,3,7829,3,13],[233,3],[3,5,3,7],[5,3],[167,3,67,3,3,3,29,3],[7,3,5,3],[5,3,7,3],[5,3,56101,3,5,3,7,3],[5,3,7,3,5,3,3,5,3,7351,3,5],[5,3,47,3,5,3,19079,3,5,3,239,3,5,3,37,3,5,3,41,3,5,3],[3,5,3,7,3,5,3,587],[3],[3,5,3,3,5,3,3,5,3,691,3,5],[7,3,3,11933,3,7,3,47,3,3,7,3,94399,3],[5,3,7,3,5,3],[5,3,7],[107,3,7],[7,3,23,3,307,3,7,3,13,3],[13,3,5,3,3,5],[3,3,1439,3,11,3,2663],[11,3],[373,3,1033,3,3,11,3],[5,7,16069,5,79,7],[3,5],[11,3,23,3,7,3,61,3,43,3],[5,3,239],[5,11,7,13,5],[5,3,3,5,3,1061,3,5,3,3,5],[3,5261,3,3,17,3,13,3,19,3,3,17,3,10182763,3],[5,3,31,3,5,3,11,3,5,3,7,3],[5,3,751,3,5,3],[3,5,3,3,5,3,7,3],[3,5,3,96911,3,5],[7,3,79,3,19,3,7,3,131],[5,3,7,3,5,3,17,3,5,3,13,3,5,3],[7,3,5,3,31,3,5,3],[3],[11,3,7,3,31,3,15259,3,7,3],[59,5,11,31,5,431,47,31,5,191,19,11,5,13],[11,3,23,3,13,3,43,3,3,11,3,29]]
private def rowTree88 : Cache := row 843361741 8 [7] rowTree176 rowTree177
private def rowTree178 : Cache := (row 1022757121 10 [] (row 1001564671 5 [1] (row 991803601 6 [5] (row 978335893 13 [] (row 976019173 2 [] (leaf 975338521 3 [3]) .nil) (row 984625381 9 [] (leaf 978336103 8 []) .nil)) (row 999118867 2 [] (row 992369701 9 [1,7] (leaf 992312533 14 []) .nil) (leaf 1001510023 10 []))) (row 1015243591 4 [] (row 1009450423 16 [] (row 1009327783 8 [] (leaf 1006923139 2 []) .nil) (leaf 1013779843 3 [3])) (row 1022698591 8 [7] (row 1015414657 11 [5] (leaf 1015407037 9 []) .nil) (leaf 1022755171 10 [])))) (row 1131873979 1 [] (row 1023410041 19 [5,7,9] (row 1023408163 22 [] (row 1023279391 10 [7] (leaf 1022883937 14 []) .nil) (leaf 1023408223 13 [3])) (row 1073602561 14 [1] (row 1039917313 3 [] (leaf 1039786243 1 []) .nil) (leaf 1073733343 20 [15]))) (row 1166529607 8 [] (row 1158132607 7 [] (row 1157539849 3 [] (leaf 1141238561 4 [2]) .nil) (leaf 1158199741 9 [7])) (row 1167319423 4 [] (row 1166654431 4 [3] (leaf 1166586793 8 []) .nil) (leaf 1167327013 9 [])))))
private def wsTree178 : List (List Nat) := [[19603,3,7,3,19,3,379,3,7,3],[3,17,3,7],[19,3,359,3,3],[5,3,11,3,5,3,19,3,5,3,13,3,5],[5,3],[151,3],[5557,3,53,3,29,3,101,3,23],[5,3,31,3,5,3,11,3],[19,3],[3,7,3,13,3,3,7],[5,3,811,3,5,3,37,3,5,3,7,3,5,3],[5,3,29,3,5,3,11,3,5,3],[71,3,149,3],[5,3,19,3,5,3,83,3,5,3,7,3,5,3,379,3],[5,3,439,3,5,3,41,3],[3373,3],[5,3],[71,3,13,3,137,3,3],[29,3,5,3,3,5,3,839,3,5],[105667,3,5,3,57457,3,5,3,7],[7,3,17,3,59,3,7,3,113,3],[541],[41,3,31,3,3,3,3,137,3,31,3,43,3,337,3,431],[5,3,7,3,5,3,11,3,5,3,103,3,5,3,7,3,5,3,19,3,5,3],[167,3,7,3,3449,3,3,7,3],[307,3,5,3,31,3,5,3,29,3,5,3,19,3],[5,3,3,5,3,13,3,5,3,29,3,5],[3,13,3,53,3,619,3,19,3,3833,3,13553,3],[5,3,7],[5],[5,3,17,3,5,3,7,3,5,3,17,3,5,3,3,5,3,7,3],[43,3,5,3,67,3,5,3],[191,3,5,3,7,3,5],[7,3,31],[3,3,5],[11,3,73,3,7589,3,3,17],[5,3,5233,3],[13,3,3],[5,3,7,3,5,3,7369,3],[5,3,17,3,5,3,193,3,5]]
private def rowTree179 : Cache := (row 1206907523 1 [] (row 1193929921 7 [3] (row 1189171721 8 [] (row 1186978693 10 [] (row 1186155319 1 [] (leaf 1177482661 3 []) .nil) (row 1188374687 2 [] (leaf 1186985983 13 [7]) .nil)) (row 1193837023 3 [] (row 1193831687 2 [] (leaf 1193634997 8 [1]) .nil) (leaf 1193864927 9 [4]))) (row 1203330943 11 [3] (row 1197303671 7 [] (row 1196753927 2 [] (leaf 1194029591 2 []) .nil) (leaf 1197338273 4 [])) (row 1203825281 7 [] (row 1203725023 8 [] (leaf 1203334463 9 [4]) .nil) (leaf 1204025861 1 [])))) (row 1231764991 19 [13] (row 1224596353 15 [] (row 1224512503 12 [] (row 1215159241 10 [9] (leaf 1214929627 4 []) .nil) (leaf 1224579073 14 [3])) (row 1231764607 13 [] (row 1224734431 17 [] (leaf 1224734359 16 []) .nil) (leaf 1231764727 12 []))) (row 1255373029 6 [5] (row 1255304199 6 [] (row 1255289339 6 [4] (leaf 1241504179 6 []) .nil) (leaf 1255311347 7 [])) (row 1260419047 2 [] (row 1260418417 8 [] (leaf 1260306361 2 []) .nil) (leaf 1263625631 1 [])))))
private def wsTree179 : List (List Nat) := [[3],[31963,3,3,7,3,11],[3,13,3,5,3,157,3,5],[5,3,619,3,5,3,19,3,5,3],[139],[97,3,19],[3,163],[5,3,7,3,5,3,3,5,3,17,3,5],[5,3,7],[3,29753],[3,5,3,7,3,5,3],[3,41,3,3,79,3,293,3],[5,3,3,5,3,17,3,5,3,907],[3,11,3,5,3,365089,3],[3,887],[3,17],[3,31,3,3061],[3,89,3,5,3,7,3],[5,3,73,3,5,3,7,3],[3,7,3,3,83,3,7,3],[3],[11,3,117511,3,7,3,9377,3,449,3,7,3,3,2441809,3,7,3,179],[5,3,7,3,5,3,13,3,5,3,373,3,5,3,7],[5,3,73,3,5,3,7,3,5,3,23,3],[19,3,10891,3,7,3,37,3,3],[53,3,5,3],[5,3,3,5,3,7,3,5,3,56659,3,5,3],[151,3,5,3,19,3,5,3,13,3,5,3,11],[7,3,1553,3,13,3,7,3,421,3,41,3,7,3,2037757,3,11],[107,3,389,3,7,3,359,3,11,3,7,3,71,3,193,3],[7,3,5,3,13,3,5,3,56081,3,5,3],[929,3,7,3,3],[11,5,29383,29,7,5],[3,5,3,3,5],[15601,3,1759,3,47,3],[3,19,3,17,3,29,3],[101,3],[79,3,5,3,13,3,5,3],[11,3],[3]]
private def rowTree89 : Cache := row 1176667483 2 [] rowTree178 rowTree179
private def rowTree44 : Cache := row 967655671 7 [] rowTree88 rowTree89
private def rowTree180 : Cache := (row 1327493207 7 [2] (row 1316475871 8 [] (row 1312811827 12 [1] (row 1265042613 5 [] (row 1265013361 8 [] (leaf 1265013241 6 []) .nil) (row 1312010233 3 [3] (leaf 1265267197 8 []) .nil)) (row 1316084401 1 [] (row 1315396871 3 [] (leaf 1315237061 2 []) .nil) (leaf 1316087791 4 []))) (row 1319484407 3 [] (row 1317099103 16 [] (row 1316858047 10 [] (leaf 1316857963 13 []) .nil) (leaf 1318626763 2 [])) (row 1326248801 1 [] (row 1324089343 5 [] (leaf 1322414437 10 [5]) .nil) (leaf 1327237763 5 [])))) (row 1373168739 3 [] (row 1361677423 1 [] (row 1329203483 4 [] (row 1327496447 13 [6] (leaf 1327496421 16 [3,5]) .nil) (leaf 1343257519 1 [])) (row 1367083073 2 [2] (row 1362448303 3 [] (leaf 1361713627 3 []) .nil) (leaf 1372402613 10 [4]))) (row 1502186099 4 [] (row 1501361143 13 [] (row 1496819959 3 [] (leaf 1373195237 2 []) .nil) (leaf 1502176883 15 [])) (row 1502265383 9 [8] (row 1502265351 4 [2] (leaf 1502247443 1 []) .nil) (leaf 1502265773 4 [])))))
private def wsTree180 : List (List Nat) := [[3,3,103,3,31,3],[7,3,11,3,79,3,7,3],[3,5,3,29,3,5,3,149,3,5,3],[5,7,41,193,5],[113,3,11,3,181,3,5051,3],[73,3,131,3,7,3],[5,3],[181,3,5,3,29,3,5,3],[31],[3,19,3],[3,47],[7,3,11,3],[3,23,3],[5,3,131,3,5,3,13931,3,5,3,983,3,5,3,19,3],[131,3,5,3,11,3,5,3,7,3],[5,3,7,3,5,3,17,3,5,3,23,3,5],[5,3],[3],[5,3,13,3,5],[17,3,5,3,3,5,3,7,3],[3,41,3,1103,3],[13,5,191],[5],[3,11,3,1579],[3,47,3,7,3,3,347,3,7,3,953,3],[1033,17,5,4673,23,5,13693,13,41,5,19,11,1559177,5],[41],[3],[5,3,11],[1259,3,5],[3,13,3,3,7,3,108557,3,19],[3,5,3,1171],[5,3,11,3,5,3,829,3,5,3,7,3,5],[409,3,17],[3,41],[3,79,3,7,3,13,3,17,3,7,3,29,3,11,3],[3,11,3,17,3,24137,3,3],[43,8951,5],[3],[3,61,3,241]]
private def rowTree181 : Cache := (row 1535065981 10 [] (row 1523042177 7 [4] (row 1514412833 7 [] (row 1510217941 9 [1] (row 1509216673 2 [] (leaf 1508369581 1 [1]) .nil) (row 1514173519 1 [] (leaf 1510233343 6 []) .nil)) (row 1521087157 1 [1] (row 1517183011 7 [] (leaf 1516331527 26 [17]) .nil) (leaf 1522341507 5 []))) (row 1530219529 1 [] (row 1529334271 7 [] (row 1529132221 5 [1] (leaf 1527119681 6 [6]) .nil) (leaf 1530086851 3 [])) (row 1534785033 1 [] (row 1534072961 13 [] (leaf 1530332801 7 []) .nil) (leaf 1534802911 10 [])))) (row 1596784781 3 [] (row 1592633467 8 [] (row 1591852417 11 [] (row 1535112191 10 [] (leaf 1535066111 5 []) .nil) (leaf 1592047489 9 [9])) (row 1596516001 2 [] (row 1595929627 9 [] (leaf 1595735573 1 []) .nil) (leaf 1596518101 9 [7]))) (row 1598017251 10 [3,7] (row 1597832339 4 [] (row 1597826561 7 [] (leaf 1596976679 3 []) .nil) (leaf 1597832463 9 [2])) (row 1604440111 1 [1] (row 1604381431 5 [] (leaf 1604142187 9 [9]) .nil) (leaf 1604445943 16 [])))))
private def wsTree181 : List (List Nat) := [[13,3,7,3,4561,3,63533,3,7,3],[3,29,3,3,19,3],[3,1709,3,257,3,19,3],[3,7,3,13,3,19,3,7],[5,3],[],[17],[5,3,37,3,5,3],[],[1867,3,7,3,17,3,13],[7,3,5,3,139,3,5,3,37,3,5,3,7,3,5,3,3,5,3,641,3,5,3,7,3],[367,89,5,101,13],[13],[29,3,41,3,17,3,919],[3,7,3,3631],[3,21019,3,5,3],[13,3,11],[5],[3,11,3,5,3,7,3,5,3,43,3,5,3],[3,13,3,5,3,751,3],[239,3,13,3,181,3,1873,3,61,3],[3,19,3],[151,3,5,3,71,3,5,3],[251,3,5,3,17,3,5,3,7,3,5],[3,41,3,5,3,283,3,5,3,7],[3,107,3,5,3],[7,3,58787,3,11,3,7,3],[9103,3],[11,3,5,3,19,3,5,3,37],[3],[2531,3,41,3,17,3,3,11],[11,17,5,751,13,5,491,17],[3,5,3,311],[3,7,3,5,3,571,3],[3,5,3],[5,11,257,5,109,13,43,5],[],[67,3,47,3,7],[7,3,5,3,11,3,5,3],[5,3,41,3,5,3,17,3,5,3,7,3,5,3,17,3]]
private def rowTree90 : Cache := row 1504927423 1 [] rowTree180 rowTree181
private def rowTree182 : Cache := (row 1687014841 6 [5] (row 1610409967 3 [] (row 1606222327 3 [] (row 1605172357 10 [5,9] (row 1605165697 8 [1] (leaf 1604842507 1 []) .nil) (row 1606107907 13 [5,9,13] (leaf 1605365263 9 []) .nil)) (row 1610283007 18 [] (row 1610147873 8 [] (leaf 1606405793 13 [8]) .nil) (leaf 1610407423 7 [7]))) (row 1673762983 11 [] (row 1610600421 12 [7] (row 1610600063 9 [] (leaf 1610416127 8 [2]) .nil) (leaf 1672990093 1 [])) (row 1686163033 6 [] (row 1682166781 6 [] (leaf 1682013211 8 []) .nil) (leaf 1686702427 2 [])))) (row 1769773471 14 [] (row 1734975743 3 [] (row 1728151001 4 [] (row 1687027711 8 [] (leaf 1687027501 12 []) .nil) (leaf 1734836269 3 [3])) (row 1765429513 10 [] (row 1744396831 3 [3] (leaf 1740867017 2 [2]) .nil) (leaf 1765788091 4 []))) (row 1778240257 4 [1] (row 1777860607 8 [] (row 1777857217 2 [1] (leaf 1769996287 21 []) .nil) (leaf 1778059211 11 [2])) (row 1813161281 1 [] (row 1778381503 7 [] (leaf 1778370851 11 []) .nil) (leaf 1813254007 7 [5])))))
private def wsTree182 : List (List Nat) := [[11,3,7,3,3],[73,3,5],[11,3,5],[1087,3,5,3,3,5,3,3],[3,5,3,7,3,5,3],[3463],[281,3,5,3,3,5,3,3,5,3],[5,3,11,3,5,3,23,3,5],[7,3,5,3,223,3,5,3,13,3,5,3,7,3,5,3,571864057,3],[3,17,3,13,3,53,3,11],[3,11,3,19,3,29959,3,3,227569,3,11,3],[5,3,367,3,5,3],[5,3,37,3,5,3,7,3,5,3,179],[691,23,6203,5,383,17,5,43,11,101,5],[3,7,3,139,3,1531,3,7,3],[3,3,37,3,79,3,17093],[5],[5,3,179167,3,5,3],[587,3,7,3,2371,3],[7,3,47,3,11,3,7,3],[7,3],[7,3,8761,3,13,3,7,3,59,3,3581,3,7,3],[3,29,3],[3,347,3,5],[11,3,13,3,19,3,1163,3],[1049,3,197,3,23,3,89,3,9067,3,47,3],[43,3],[5,3,7,3,5,3,19,3,5,3],[19,3],[3],[7,3,8167,3],[3,5,3],[11,3,5,3,410387,3,5,3],[3],[13,3,5,3,1049,3,5,3,331,3,5,3,13,3,5,3,71,3,5,3,139],[3,3,5,3,11,3,5,3,101,3],[3],[5,3,307,3,5,3,11],[3,13,3,5,3,176321,3,5,3,1750037,3],[991,3,5,3,3,5]]
private def rowTree183 : Cache := (row 1832302333 7 [] (row 1822381927 12 [1] (row 1821053473 1 [] (row 1816810057 1 [] (row 1816624891 6 [3] (leaf 1815706681 2 []) .nil) (leaf 1820165887 18 [])) (row 1822357357 1 [] (row 1821556663 7 [] (leaf 1821248311 3 []) .nil) (leaf 1822381801 18 [1,9]))) (row 1827305617 8 [] (row 1822653309 10 [] (row 1822548353 13 [2] (leaf 1822431971 4 []) .nil) (leaf 1822654461 8 [1])) (row 1830919681 14 [] (row 1830059743 10 [] (leaf 1829863921 16 [3]) .nil) (leaf 1831087543 1 [])))) (row 1936788187 1 [1] (row 1837092847 6 [] (row 1836806071 10 [] (row 1836674969 6 [4] (leaf 1832320951 11 [1]) .nil) (leaf 1836806143 16 [])) (row 1924253113 2 [] (row 1923156757 3 [] (leaf 1890634061 5 [2]) .nil) (leaf 1924265923 9 []))) (row 1969150621 3 [] (row 1968285751 4 [3] (row 1967964241 2 [] (leaf 1952035123 1 []) .nil) (leaf 1969123951 6 [3])) (row 1983615853 3 [] (row 1983524063 2 [] (leaf 1969250551 10 []) .nil) (leaf 1983621971 3 [])))))
private def wsTree183 : List (List Nat) := [[5,3,7,3,5,3,41],[3,5,3,7,3,5,3,79,3,5,3],[5],[37],[7,3,3,113,3],[19,3],[13,3,5,3,16451,3,5,3,7,3,5,3,13,3,5,3,1097,3],[167],[5,3,23509,3,5,3,199],[31,3,7],[3,19,3,7,3,13,3,3,7,3,17,3,199,3,7,3],[7,3,5,3,659,3,5,3],[17,5,7,13,31,5,1483,11,7,5],[3,3,269,3,506147,3,59,3,163,3,67,3],[3,29,3,5],[547,23,5,19,1949,619,5],[23,3,26737,3,12011,3,11,3,397,3,19,3,1997,3],[5,3,7,3,5,3,17,3,5,3],[7,3,3,43,3,7,3,29,3,11,3,7,3,19,3],[5],[],[15391,3,5,3,7,3],[23,3,29,3,7,3,149,3,31319,3],[3,5,3,3,5],[3,61,3,11,3,13,3,107,3,47],[5,3,11,3,5,3,7,3,5,3,61,3,5,3,229,3],[5,3],[7,3,5],[3,3,5,3],[5,3,1367,3,5,3,11,3,5],[7,3,89],[73,3,3],[337,3],[5],[7,3,3,53,3],[5,3,1163],[3,193],[2017,3,33311,3,7,3,53,3,13,3],[3,7,3]]
private def rowTree91 : Cache := row 1815664507 9 [] rowTree182 rowTree183
private def rowTree45 : Cache := row 1604452351 7 [] rowTree90 rowTree91
private def rowTree22 : Cache := row 1264273121 1 [] rowTree44 rowTree45
private def rowTree184 : Cache := (row 2045520097 3 [] (row 2030229973 2 [] (row 2002914967 11 [] (row 1984763271 2 [1] (row 1984739401 4 [] (leaf 1984440863 8 []) .nil) (row 1998219193 1 [] (leaf 1984763901 3 [2]) .nil)) (row 2014080511 8 [3] (row 2003129341 6 [5] (leaf 2003021101 8 []) .nil) (leaf 2018886613 12 [7]))) (row 2030764543 11 [7] (row 2030573917 5 [] (row 2030488237 3 [] (leaf 2030486971 12 [1]) .nil) (leaf 2030683003 6 [])) (row 2042479393 16 [] (row 2030829187 12 [1] (leaf 2030814013 4 [3]) .nil) (leaf 2045513857 17 [])))) (row 2079833983 7 [] (row 2046556987 1 [] (row 2045765923 13 [11] (row 2045763583 14 [] (leaf 2045625097 11 []) .nil) (leaf 2046445507 14 [])) (row 2046820351 13 [13] (row 2046816223 16 [11] (leaf 2046804187 8 []) .nil) (leaf 2079453283 1 []))) (row 2147477503 30 [15] (row 2147074051 23 [1] (row 2130702241 18 [] (leaf 2130434143 10 []) .nil) (leaf 2147205121 13 [7])) (row 2262695653 7 [7] (row 2244915511 3 [] (leaf 2147483647 20 []) .nil) (leaf 2275680317 1 [])))))
private def wsTree184 : List (List Nat) := [[234457,3,5],[5,3],[7,3,5,3,17,3,5,3,126337,3,5],[13],[17,3,7,3],[3,11807,3,11,3,241811,3,37813],[5],[29,7],[7103,3,3,7,3,719,3],[31,3,13,3,3],[7,3,109,3,73,3,7,3],[5,3,11,3,5,3,3,5,3,7,3],[5,3,35081,3,5,3,3,5,3,13],[17,3,5,3,2113],[17,3,5],[3,11,3,7,3,13,3,73,3,7,3],[5,3,3271,3,5,3],[5,3,113,3,5,3,13,3,5,3,2731,3,5,3,19,3],[3,5,3,7,3,5,3,11,3,5,3],[5,3,3],[17,3,5,3,7,3,5,3,11,3,5,3,135647,3,5,3,7],[5,3,11,3,5,3,13],[13],[5,3,31,3,5,3,13,3,5,3,3,5],[5,3,3109,3,5,3,13,3,5,3,11,3,5,3],[83,3,5,3,11,3,5,3,53,3,5],[79,3,5,3,17,3,5,3,7,3,5,3,11,3],[241,3,10289,3,7,3,17,3,23,3,7,3],[5,3,19,3,5,3,7,3,5,3,3,5,3,271,3],[31,3,5,3,11,3,5,3],[5],[5,3,29,3,5,3,1511,3,5,3,11,3,5,3,3,5,3,1381,3,5,3,13,3,5,3,1889,3,5,3],[3,13,3,139,3,23,3,19427,3,419,3,181,3,13,3,31,3,397,3,32189,3,37],[3931,3,13,3,43,3,11,3,353,3,42643,3,521,3,13,3,11,3],[5,3,193,3,5,3,13,3,5,3],[11,3,67,3,373,3,3,29,3,11,3,929],[5,3,7,3,5,3],[13,3,97],[9241,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,19,3,5,3],[3]]
private def rowTree185 : Cache := (row 2407564713 4 [] (row 2387269993 6 [] (row 2334226903 10 [] (row 2316265087 8 [] (row 2316249979 7 [1] (leaf 2314980511 11 [11]) .nil) (row 2333199361 1 [] (leaf 2333031163 3 []) .nil)) (row 2334654403 12 [3] (row 2334654391 11 [7,11] (leaf 2334650011 5 [1]) .nil) (leaf 2378343059 6 []))) (row 2406360171 6 [] (row 2395500607 5 [5] (row 2394339137 3 [] (leaf 2389232141 10 [10]) .nil) (leaf 2406221471 11 [])) (row 2406662143 9 [3] (row 2406653903 12 [] (leaf 2406428303 4 []) .nil) (leaf 2406669247 9 [1])))) (row 2430318409 9 [] (row 2408054783 6 [] (row 2407905341 5 [] (row 2407890943 12 [] (leaf 2407661317 10 []) .nil) (leaf 2408050191 5 [])) (row 2430205927 15 [] (row 2430187411 10 [] (leaf 2430031081 1 [1]) .nil) (leaf 2430205951 19 [1]))) (row 2449454191 14 [1,13] (row 2449024951 15 [1] (row 2449008643 10 [] (leaf 2448903073 12 []) .nil) (leaf 2449165183 11 [])) (row 2509309067 2 [] (row 2463624613 10 [7] (leaf 2463314479 10 []) .nil) (leaf 2510573927 2 [2])))))
private def wsTree185 : List (List Nat) := [[5,19,7,79997],[5,3,11597,3,5,3],[5,3,7,3,5,3,11,3,5,3],[18397,3,5,3,17,3,5,3],[3,7,3,11,3,31],[7,3,293,3,2963,3,7,3,235111,3],[31],[5,3,7],[5,3,3,5,3,7,3,5,3,10357,3],[12037,3,193,3,59,3,3,163859,3],[3,7,3,1231],[3,5,3,71,3,5],[11,23,37,5,53,769],[127,3,5,3],[3,11,3],[3,7,3,5,3,743,3,5,3],[3,71,3,5,3,11,3,5,3,13,3],[5,3,3,5,3,7,3,5],[3,157,3,367,3,11,3,19,3,13,3,6569],[3,4967,3,191],[3,5,3,3803,3,5,3,13],[101,3,7,3,23,3,122653,3,7],[3,55217,3,353,3,7],[3,7,3,5,3],[5,3,11,3,5,3,1231,3,5,3,5857,3],[11,3,5,3,47,3,5,3,1089017,3],[28933,1283,7,5,37],[11,3,5,3,7,3,5,3,1789,3,5,3,23,3,5],[73,3,7,3,317,3,227,3,7,3],[],[3,41,3,7699,3,11,3,47,3,5717,3,67,3,61,3,11,3,223],[3,19,3,7,3,11,3,383,3,7,3,3],[3,41,3,7,3,23,3,53,3,7,3,449,3,11],[5,3,50459,3,5,3,7,3,5,3],[5,3,7,3,5,3,13,3,5,3,37,3],[5,3,449,3,5,3,2153,3,5,3,307],[3,19],[5,3,17,3,5,3,3,5,3],[23,3,71,3,11,3,29,3,41,3],[3]]
private def rowTree92 : Cache := row 2293849839 7 [4] rowTree184 rowTree185
private def rowTree186 : Cache := (row 2634238573 11 [] (row 2534177033 4 [4] (row 2529077017 15 [9] (row 2520764647 6 [] (row 2510745931 9 [5] (leaf 2510720167 7 []) .nil) (row 2523870803 2 [] (leaf 2522585573 3 []) .nil)) (row 2530085223 6 [4] (row 2529211303 4 [] (leaf 2529077227 5 []) .nil) (leaf 2530516927 6 []))) (row 2625623653 7 [] (row 2624560391 12 [6] (row 2624149819 4 [] (leaf 2601602543 2 []) .nil) (leaf 2625623527 2 [])) (row 2632522253 10 [] (row 2632091437 9 [5] (leaf 2631780691 1 []) .nil) (leaf 2633753561 9 [])))) (row 2658108421 3 [] (row 2646350341 17 [9,13] (row 2644731181 17 [] (row 2638121089 1 [] (leaf 2634247081 5 []) .nil) (leaf 2645055277 7 [])) (row 2652497411 7 [] (row 2648173637 3 [] (leaf 2647748941 3 [1,3]) .nil) (leaf 2654973543 2 []))) (row 2723354563 7 [7] (row 2686516453 6 [] (row 2659720969 2 [] (leaf 2659037377 11 [5,9]) .nil) (leaf 2686624183 2 [])) (row 2723506031 7 [] (row 2723440711 1 [] (leaf 2723356261 5 []) .nil) (leaf 2731547509 1 [1])))))
private def wsTree186 : List (List Nat) := [[5,3,7,3,5,3,127,3,5,3,44129],[3,11,3],[101,3,5,3,191747,3,5,3,3,5,3,19,3,5],[19,3,5,3,7,3],[491,3,7,3,3,17,3,7],[7,3,5,3,11,3,5],[3,11],[3,73,3],[5,7949,7,5,7],[5,3,61,3],[11,3,5,3,42589],[103,3,5,3,59,3],[5,3,23,3,5,3,367],[3,479,3,5,3,3,5,3,29,3,5],[7,3,13,3],[3,149],[13,3],[3,13,3,7,3,47,3,733,3,7],[58207,3,5,3,3,5,3,5501],[13],[3,13,3,5,3,23,3,5,3],[13,3,17],[53,3,967,3,13,3,11,3,3,43,3,3,17,3,11],[3457,3,7,3,311,3,26449,3,7,3,2521,3,29,3,7,3,4969],[19309],[7,3,61,3,13],[7,3,5,3,131,3,5],[3,11,3,5,3,23,3],[3,30553,3],[3],[5,73459],[5,3,23,3,5,3],[5,3,29,3,5,3],[37,3],[167,3,5,3,3,5,3,3,5],[5,3],[3,31,3,5,3,7,3],[461],[8581,3,101,3,11],[]]
private def rowTree187 : Cache := (row 3041673223 1 [] (row 3004530069 1 [] (row 2886062043 2 [] (row 2745107111 1 [] (row 2745106673 8 [4] (leaf 2744795883 8 [2,3]) .nil) (row 2863527663 1 [] (leaf 2746240363 7 []) .nil)) (row 3002214133 6 [] (row 2993639303 2 [] (leaf 2993319683 8 [2,6]) .nil) (leaf 3002401079 3 []))) (row 3026634823 4 [] (row 3020134093 2 [] (row 3016646533 1 [] (leaf 3004632331 4 []) .nil) (leaf 3020435881 6 [])) (row 3029911771 8 [5,7] (row 3027736903 12 [] (leaf 3027736693 6 []) .nil) (leaf 3036754529 4 [])))) (row 3058456969 3 [] (row 3054239171 6 [] (row 3052302431 1 [] (row 3045624583 7 [] (leaf 3041985493 4 []) .nil) (leaf 3053769343 9 [7])) (row 3058363771 8 [5] (row 3058362367 7 [5] (leaf 3058358137 6 []) .nil) (leaf 3058456003 5 []))) (row 3069749261 6 [] (row 3067955489 8 [] (row 3060664417 9 [9] (leaf 3058731031 2 [1]) .nil) (leaf 3068156257 6 [1])) (row 3179389247 8 [2] (row 3070226623 6 [3] (leaf 3070221823 9 []) .nil) (leaf 3179401207 11 [])))))
private def wsTree187 : List (List Nat) := [[5],[19],[5,19],[3],[3,13,3,3,7,3,29],[5,7,5,11,7,109],[5],[5,3,149,3,5,3,83],[5,3,18127,3,5,3],[3,41],[3,3,7,3,3,13],[3,5,3],[5,3,19,3],[5,3],[5],[7237,3,7,3],[19,3,7,3,43,3],[113,3,11,3,3,3],[5,3,53,3,5,3,1669,3,5,3,7,3],[5,3,277,3,5,3],[3,5,3,7],[281,3,7],[3,73,3,5,3,11],[3],[5,3,7,3,5,3,53],[5,3,7,3],[5,3,23,3,5,3,3,5],[1433,3,7,3,3,71,3],[7,3,5,3,3,5],[53,3,5,3,7,3],[5,3,7,3,5],[3,4349,3,5,3,19],[3,5,3,7,3,5,3,83],[47,3,5,3,191,3,5,3],[3],[3,5,3,57719,3],[3,3,43,3,1051,3,751],[5,3,3,5,3],[5,3,11971,3,5,3,7,3,5],[347,3,5,3,593,3,5,3,13,3,5]]
private def rowTree93 : Cache := row 2732089403 5 [] rowTree186 rowTree187
private def rowTree46 : Cache := row 2510625281 2 [2] rowTree92 rowTree93
private def rowTree188 : Cache := (row 3209166847 17 [1,5] (row 3195474431 3 [] (row 3192837091 10 [7] (row 3191472667 9 [1,5] (row 3185590657 10 [] (leaf 3185072497 4 []) .nil) (row 3191865343 14 [] (leaf 3191840231 11 [2]) .nil)) (row 3193438207 15 [1] (row 3193432117 11 [] (leaf 3193030111 7 []) .nil) (leaf 3195474367 5 [5]))) (row 3204441953 13 [10] (row 3196050503 12 [] (row 3195664931 17 [] (leaf 3195539329 3 []) .nil) (leaf 3204439087 5 [])) (row 3208756741 2 [] (row 3208749151 12 [1,11] (leaf 3208500751 2 []) .nil) (leaf 3209160727 16 [])))) (row 3220827647 17 [4,16] (row 3220289603 8 [8] (row 3210739711 24 [3,5] (row 3210343183 13 [7] (leaf 3210135427 13 []) .nil) (leaf 3212444671 6 [])) (row 3220695041 14 [] (row 3220676611 7 [1] (leaf 3220545541 12 [5]) .nil) (leaf 3220807683 6 []))) (row 3366059611 3 [] (row 3221219327 12 [2,6] (row 3221200127 8 [] (leaf 3221200029 15 [4,11]) .nil) (leaf 3347477863 8 [])) (row 3373643551 5 [] (row 3373630681 4 [] (leaf 3372324961 5 [5]) .nil) (leaf 3373898611 2 [])))))
private def wsTree188 : List (List Nat) := [[3,5,3,3,5,3,277,3,5,3,11,3,5,3,131],[3,7,3],[17,3,22381,3,272369,3,3,17,3],[3,5,3,3,5,3,23],[7,3,5,3,19,3,5,3,26683,3],[1433,3,5,3],[5,3,11,3,5,3,19,3,5,3,7,3,5,3],[3,3,5,3,457,3,5,3,311,3],[3,5,3,13,3,5,3,7,3,5,3,29209309,3,5],[2677,3,5,3,41,3,5,3,7,3,5],[73,3,11,3,13,3,29],[13,3,5,3],[3,31,3,11,3,73,3,173,3,3,31,3],[3,7,3,13,3,359,3,7,3,17,3,19],[3,1621,3,5,3,31,3,5,3,7,3,5,3,19937,3,5,3],[12211,3,653],[97,3,5,3,168409],[17,3],[3,31,3,47,3,787,3,80701,3,3],[37,3],[271,3,5,3,19,3,5,3,83,3,5,3,23,3,5,3],[3,7,3,3,19,3,7,3,31,3,223,3,7,3,3],[3,11,3,47,3,4229,3],[7,3,3,3,7,3,617,3,137,3,7,3,79,3,37,3,7,3,109,3,1553,3],[5,3,73,3,5,3,3,5,3,31,3,5],[23,3,5,3,7,3,5,3,79,3,5,3,1064957],[13,3,11,3,7,3],[3,11,3,5,3,131,3,5,3,7,3,5,3,1889],[3,277,3,109,3,67],[29,3,13,3,3,1487,3,23,3,449,3],[5,7,1303,84533,5,11],[17,3,13],[3,3,7,3,3,233,3,7,3,13],[3,41,3,211,3,31,3,53],[13789,5,19,101,5,5011,1907,13,5,11,89,5,97],[5,3,863,3,5,3,67,3],[757,3,13,3,73],[19,3,7,3],[17,3,13,3],[11,3]]
private def rowTree189 : Cache := (row 3626320651 7 [] (row 3512309587 8 [] (row 3488793589 2 [] (row 3472231349 1 [] (row 3420375169 6 [] (leaf 3374054791 11 [9]) .nil) (row 3488444503 5 [] (leaf 3474397821 5 [1,3]) .nil)) (row 3501264763 1 [] (row 3490470253 7 [] (leaf 3488867611 2 []) .nil) (leaf 3501269143 3 []))) (row 3555283777 2 [] (row 3539985613 15 [11] (row 3528975797 9 [6,8] (leaf 3528336299 2 []) .nil) (leaf 3555172351 7 [])) (row 3556059937 6 [] (row 3555711043 3 [] (leaf 3555563017 9 []) .nil) (leaf 3626121073 1 [])))) (row 3644845403 5 [] (row 3642070813 1 [] (row 3633441157 2 [] (row 3631552681 2 [] (leaf 3626494271 7 []) .nil) (leaf 3640054771 15 [1,15])) (row 3644763853 11 [] (row 3644763601 9 [7] (leaf 3642723583 4 []) .nil) (leaf 3644828753 5 []))) (row 3660007423 10 [7] (row 3659755873 3 [] (row 3645430783 13 [7] (leaf 3645308921 12 [6]) .nil) (leaf 3659982943 6 [])) (row 3664614089 1 [] (row 3660119479 4 [3] (leaf 3660009103 16 []) .nil) (leaf 3664639639 5 [1])))))
private def wsTree189 : List (List Nat) := [[31,3,13,3,7,3,11],[11,3,5,3,887,3,5,3],[11,3],[3],[197,3,7,3,29,3],[103,3,31,3,7,3,11,3,3,7],[5,3,23,3,5],[79,5,13],[5],[5,3,77279,3,5,3,7],[17,3],[5,3,7],[23,3],[5,3,53,3,5,3,67,3,5,3,3,5,3,11],[3,19,3,7,3,3,3],[3,5],[139,3,14563,3,253447,3,1051],[53,3,5,3,6101,3],[5,3,97],[11,3,5,3,107,3,5,3,4637],[5],[3,17,3,5153,3],[5],[337,3],[29,3],[3,13,3,5,3,7,3],[3,17,3,337,3,65101,3,199,3,13,3,1129,3],[5,3,16033,3,5,3,1571,3,5,3,31],[11,3,17,3,13,3,3,217429],[5,3,13,3],[3,19,3,31,3],[5,3,19,3,5,3,3,5,3],[5,3,29],[5,3,7,3,5,3,3,5,3,17,3,5],[3,7,3,5,3,3,5,3,11,3,5],[5,3,7,3,5,3],[3],[23,3,3],[5,3,2053,3,5,3,17,3,5,3,7,3,5,3,17,3],[3,733,3,13]]
private def rowTree94 : Cache := row 3374053411 19 [] rowTree188 rowTree189
private def rowTree190 : Cache := (row 4027481803 1 [] (row 3944543419 5 [] (row 3846148723 7 [] (row 3673163849 12 [8] (row 3673135049 7 [] (leaf 3664641901 11 [3,9]) .nil) (row 3673462783 13 [] (leaf 3673438213 15 []) .nil)) (row 3848408671 8 [] (row 3848408533 4 [] (leaf 3846544981 5 []) .nil) (leaf 3863508721 4 []))) (row 3969520153 8 [3] (row 3967275707 3 [] (row 3967243311 5 [2] (leaf 3967215247 7 []) .nil) (leaf 3969311743 5 [3])) (row 4006231891 2 [] (row 4005755191 5 [3] (leaf 3969526331 7 []) .nil) (leaf 4006258561 10 [])))) (row 4060973941 8 [1] (row 4055567881 17 [] (row 4037295733 8 [] (row 4028235703 3 [] (leaf 4028231071 14 [9]) .nil) (leaf 4037801623 8 [])) (row 4059577351 11 [] (row 4056207391 17 [] (leaf 4055595007 9 []) .nil) (leaf 4060885723 5 []))) (row 4084987903 8 [] (row 4061658373 8 [] (row 4061651389 4 [] (leaf 4061140087 3 []) .nil) (leaf 4061659009 8 [])) (row 4091038243 6 [3] (row 4090777987 1 [] (leaf 4090766377 14 [5]) .nil) (leaf 4091543551 11 [5])))))
private def wsTree190 : List (List Nat) := [[5],[83,3,157,3,13],[5,3,1163,3,5,3,7],[3,5,3,13187,3,5,3,3,5,3,11],[3,5,3,19,3,5,3],[7,3,3,13,3,7,3,3,79],[5,3,1451,3,5,3,7,3,5,3,401,3,5],[5,3,59,3,5,3,7,3,5,3,179,3,5,3,10594873],[4073,3,23,3,7,3,11,3],[5,3,23,3],[157,3,23,3,26513],[11,3,17,3],[5,3,3,5,3,7,3],[3,37,3],[19,13,5,349],[11,3,5,3,7,3,5],[5,3,3,5],[7,3],[7,3,3,29],[3,137,3,5,3,7,3],[7,3,31,3,137,3,7,3,43,3],[3,19427,3,13,3,71,3],[17,3,7,3,1013,3,271,3,7,3,373,3,79,3,7,3,17],[5,3,6151,3,5,3,1087,3],[5,3,71],[7,3,11,3,191,3,7,3,3,17,3,7,3],[5,3,11177,3,5,3,31,3],[7,3,61,3,13,3,7,3,29,3,461],[19,3,29,3,103,3,16879,3,359,3,13,3,2191433,3,37,3,4373],[53,3,5,3,7,3,5,3,11],[5,3,263,3,5],[5,3,11,3,5,3,23,3],[5,3,79,3,5,3,13,3],[271,3,431,3],[7,3,5],[73,3,13,3,7,3,19,3],[5,3,3,5,3],[47],[19,3,5,3,3,5,3,331,3,5,3,3023,3],[7,3,11,3,3,7,3,191089,3,1979]]
private def rowTree191 : Cache := (row 4630188307 1 [] (row 4261379209 13 [1,11] (row 4159168771 6 [3] (row 4093478401 8 [1] (row 4093140991 17 [] (leaf 4093132801 3 []) .nil) (leaf 4093609411 8 [1])) (row 4260632449 9 [] (row 4159700983 13 [] (leaf 4159689091 6 [5]) .nil) (leaf 4260888607 15 []))) (row 4525391023 5 [3] (row 4294434817 20 [] (row 4294148101 13 [5,13] (leaf 4261412863 26 []) .nil) (leaf 4489404589 1 [])) (row 4598382949 1 [] (row 4597839871 3 [1] (leaf 4562909341 1 []) .nil) (leaf 4598416909 6 [3])))) (row 4669300021 5 [1,5] (row 4668239293 2 [] (row 4632829879 4 [] (row 4632499957 11 [] (leaf 4632264421 1 []) .nil) (leaf 4666109089 10 [])) (row 4669128193 8 [3] (row 4668799873 10 [] (leaf 4668734491 1 []) .nil) (leaf 4669299511 10 []))) (row 4753571519 3 [] (row 4747942789 8 [] (row 4747365751 12 [] (leaf 4696102507 7 []) .nil) (leaf 4753498621 5 [])) (row 4775752577 5 [] (row 4775734289 2 [] (leaf 4775606009 6 []) .nil) (leaf 4789198303 1 [])))))
private def wsTree191 : List (List Nat) := [[37],[3,74887,3,11,3,4093,3,179,3,3,116741],[17,3,3,7,3],[3,19,3,23,3,17,3],[1249,3,251,3,7,3,109,3,55147,3,7,3,17,3,7537,3,7],[31643,3,29],[3,97,3,112997,3,157483,3],[3079,3,11,3,647891,3,109537,3,13],[5,3,26597,3,5,3,7,3,5,3,42293,3,5],[101,3,150889,3,3],[821,3,5,3,29,3,5,3,379,3,5,3,281,3,5],[5,3,3,5],[1447,3,5,3,7817,3,5,3,7,3,5,3,23,3,5,3,19,3,5,3],[61,3,383753,3,3,17,3,4591,3,661,3],[5,3,7,3,5,3,13,3,5,3,17,3,5,3,7,3,5,3,13,3,5,3,65537,3,5,3],[13],[11],[3,17],[7],[124823,3,3,7,3],[3,7,3],[5,3],[19,3,11,3],[13,3,5,3,17,3,5,3,7,3,5],[239],[241,3,13,3,31,3,151,3,9749,3],[5,3,3,5,3,1151,3],[5,3,2687,3,5,3,61,3,5,3],[29],[8731,3,937,3,7,3,11,3,197,3],[3,5,3],[10739,3,11,3,7,3,79,3],[367,3,11,3,7,3,233,3,509027,3,7,3],[36161,3,5,3,79,3,5],[7,3,2659,3,47],[3,3947,3,53,3],[3,5],[3,5,3,11,3,5],[5]]
private def rowTree95 : Cache := row 4092891007 11 [] rowTree190 rowTree191
private def rowTree47 : Cache := row 3664641829 13 [3,13] rowTree94 rowTree95
private def rowTree23 : Cache := row 3184091167 9 [] rowTree46 rowTree47
private def rowTree11 : Cache := row 1984421431 5 [] rowTree22 rowTree23
private def rowTree5 : Cache := row 767415133 3 [3] rowTree10 rowTree11
private def rowTree2 : Cache := row 109013893 7 [3] rowTree4 rowTree5
private def rowTree192 : Cache := (row 4898937727 20 [] (row 4860411901 13 [] (row 4813337831 5 [] (row 4812764791 3 [] (row 4794154817 7 [6] (leaf 4790927681 12 []) .nil) (row 4813337829 9 [] (leaf 4812960641 3 []) .nil)) (row 4815847423 4 [] (row 4815185833 7 [] (leaf 4813338493 10 []) .nil) (leaf 4859800051 7 [5]))) (row 4898049901 10 [1] (row 4860673921 14 [9,11] (row 4860664777 9 [] (leaf 4860608503 19 []) .nil) (leaf 4897796803 10 [3])) (row 4898908381 13 [5] (row 4898413441 15 [] (leaf 4898342047 8 []) .nil) (leaf 4898909623 9 [])))) (row 5059964527 9 [] (row 5041379887 4 [] (row 5021494529 3 [] (row 5021288949 2 [] (leaf 5014792901 1 []) .nil) (leaf 5028430201 2 [])) (row 5047117363 1 [] (row 5044978357 6 [1] (leaf 5044456297 1 []) .nil) (leaf 5058422417 1 []))) (row 5251327699 10 [] (row 5068354013 2 [] (row 5061069421 5 [] (leaf 5060052967 6 []) .nil) (leaf 5248161161 3 [])) (row 5265047341 6 [] (row 5264156077 2 [1] (leaf 5264083493 3 []) .nil) (leaf 5265515377 6 [])))))
private def wsTree192 : List (List Nat) := [[257,3,5,3,17,3,5,3,11,3,5,3,17,3,5,3,31,3,5,3],[13,3,29,3,7,3,157,3,97,3,7,3,13],[3,103,3,5,3],[67939,3,31],[3,13,3,7,3,3],[3,83,3,5,3,7,3,5,3,11,3,5],[29,5,211,101,23,5,59,53,19],[3,40253,3],[5,3,48121,3],[5,3,11,3,5,3,31],[5,3,11,3,5,3,113,3,5,3],[55889,3,7,3,3,5693],[3,167,3,472541,3,11,3,79,3],[157,3,373,3,89,3,71,3,3,3,163,3],[13,3,5,3,17,3,5,3,19],[5,3,37,3,5,3,1097,3,5,3,7,3,5,3,11353,3,5,3,101],[5,3,3,5,3,7,3,5,3],[383,3,101,3,3,107,3,61,3,7853,3,269],[1511,3,59,3,47387,3,17,3,107,3,19,3,193,3,17],[7,3,5,3,17,3,5,3],[5,3,24109,3,5,3,131,3,5],[13,3,5,3,7,3,5,3,11],[19,3,5,3],[3,5,3],[11,5],[3],[7,3],[5],[3,5,3,79,3],[557],[3],[13,3,73,3,7,3,37,3,11,3],[3,7],[17327,3,13,3,7],[7,3,5,3,89,3],[3,41,3],[751,3,7,3,23,3],[3],[3,5653,3],[157,3,5,3,1663,3]]
private def rowTree193 : Cache := (row 5989503181 9 [] (row 5425538551 6 [] (row 5309923231 7 [3] (row 5307357301 9 [] (row 5292595501 1 [] (leaf 5291734621 10 []) .nil) (row 5309124607 8 [] (leaf 5309124397 6 [5]) .nil)) (row 5316812401 2 [] (row 5309988861 4 [] (leaf 5309972827 5 []) .nil) (leaf 5318882243 6 []))) (row 5462394293 4 [] (row 5446993521 1 [] (row 5446859783 7 [2] (leaf 5446710823 4 []) .nil) (leaf 5449516649 5 [])) (row 5492779417 6 [5] (row 5492404009 4 [1] (leaf 5489591763 14 []) .nil) (leaf 5987113469 2 [])))) (row 6084492551 5 [] (row 6065316769 6 [] (row 6056048513 3 [2] (row 6051681049 6 [1] (leaf 5989714459 11 []) .nil) (leaf 6057627839 4 [])) (row 6069162487 1 [1] (row 6069123751 3 [3] (leaf 6068778523 2 []) .nil) (leaf 6072461947 5 []))) (row 6092363743 7 [] (row 6091241437 1 [] (row 6089365901 4 [] (leaf 6088128667 3 [1]) .nil) (leaf 6091249057 5 [5])) (row 6116962351 2 [1] (row 6116724247 12 [] (leaf 6092456983 7 []) .nil) (leaf 6117335137 6 [])))))
private def wsTree193 : List (List Nat) := [[7,3,179,3,23,3,7,3,11],[17,3,3919,3,3181,3],[7,3,3,3539,3,7],[24709,3,7,3,71,3,19,3,7],[7],[7829,3,534323,3,103,3,11,3,8009,3],[11,3,5,3,17,3,5,3],[23,3,5,3,3],[3823,3],[71,7,371617,5],[24977,3,5,3,23],[3,311,3,145753,3,13],[3,1297,3,37],[7],[3,3,23,3,7,3],[5,3,7,3],[3,5,3,257,3],[19,3,5,3,3],[3,7,3],[5,19,11,29,5,119921,13,523,5,79,389,31,5,1382207],[3,5],[3,31,3,5,3],[11,3,7,3,14087,3],[3,3],[3,7,3,13,3],[269,3,7,3,23,3,2609,3,7,3,2399],[3,5,3,7],[],[31,3],[5,3],[61,3,5,3,151],[5,3,23,3,5,3,7],[11],[3,11,3,5],[3,5],[23,3,5,3],[3],[7,3,5,3,366917,3,5,3,263,3,5,3],[5,3,97,3,5,3,7],[7,3,5,3,6637,3]]
private def rowTree96 : Cache := row 5276567551 11 [] rowTree192 rowTree193
private def rowTree194 : Cache := (row 6386858143 1 [] (row 6358026211 16 [3,7] (row 6139320323 8 [] (row 6136907263 22 [] (row 6136312513 7 [] (leaf 6120245377 2 []) .nil) (row 6137301671 1 [] (leaf 6136907767 7 []) .nil)) (row 6140448669 13 [1,9] (row 6140448623 6 [] (leaf 6140444383 9 []) .nil) (leaf 6357662671 5 []))) (row 6375468961 3 [1] (row 6367413097 8 [1] (row 6358778303 9 [6] (leaf 6358026527 5 []) .nil) (leaf 6367605121 11 [5,11])) (row 6386090677 1 [] (row 6382951423 5 [] (leaf 6382945333 10 [3]) .nil) (leaf 6386843383 12 [])))) (row 6392106723 2 [] (row 6391207951 6 [] (row 6390298751 7 [2] (row 6387874733 8 [] (leaf 6386876413 10 [7]) .nil) (leaf 6391074847 5 [])) (row 6391939457 16 [8] (row 6391329863 10 [] (leaf 6391329851 9 []) .nil) (leaf 6392101007 9 [2,4]))) (row 6416989261 3 [] (row 6408845897 9 [] (row 6408105007 5 [] (leaf 6407722817 10 [8]) .nil) (leaf 6416617891 4 [])) (row 6417544087 5 [5] (row 6417542017 1 [1] (leaf 6417498301 7 [5]) .nil) (leaf 6417797167 3 [])))))
private def wsTree194 : List (List Nat) := [[5],[179,3,3,97,3,3,1531,3,131,3,89,3,7013,3],[3,19,3,23,3,37,3,11],[5,3,17,3,5,3,7,3,5,3,17,3,5,3,280717,3,5,3,7,3,5,3],[5,3,53,3,5,3,13],[8719,3],[3],[7,3,5,3,53927,3,5],[5,17,555637,1249,5,263,19,5,17,11,37],[3,13,3,29,3,7],[5,3,11,3,5,3,691,3,5],[641,3,23,3,47],[3,7],[3,5,3,113,3,5,3],[3,19,3,11,3,3,701,3],[3,137,3,67,3],[13,3,19,3,3,17,3,59,3],[4397],[5,3,13171,3,5],[5,3,3,5,3,5119507,3,5,3],[5,3,41,3,5,3,7,3,5,3,19,3],[5,7],[1013,3,11,3,7,3],[3,3,5,3,53,3],[3,7,3,11,3,17,3,7],[5,3,7,3,5,3,3,5,3],[73,3,5,3,4721],[3,251,3,43,3,7,3,3,107,3,7,3,1999,3,40289],[3,7,3,13,3,47,3,7,3,23],[3,13,3,5,3,11,3,5,3],[3,3,3,41,3,83,3],[7,3,83],[3,11,3,293,3,13,3,2143,3],[151,3,5,3,277],[3,37,3,19,3,71,3,3,11],[107,3,401,3],[443,3,5,3],[],[7,3,227,3,3,7],[69427,3,5]]
private def rowTree195 : Cache := (row 6442450941 13 [5,9] (row 6440609921 5 [] (row 6421299361 17 [1] (row 6418333693 10 [7] (row 6418333183 13 [] (leaf 6418315333 3 []) .nil) (row 6420658807 7 [] (leaf 6420172567 8 []) .nil)) (row 6425661089 6 [] (row 6425624671 9 [3] (leaf 6421428901 9 [1]) .nil) (leaf 6440345761 5 [5]))) (row 6441615363 5 [] (row 6441353221 8 [3] (row 6441271103 7 [] (leaf 6441222153 5 [4]) .nil) (leaf 6441383939 6 [])) (row 6442432509 13 [9] (row 6442431487 7 [1] (leaf 6441664507 7 [5]) .nil) (leaf 6442432511 11 [2])))) (row 6748097977 3 [1] (row 6746875021 16 [9] (row 6695326207 5 [] (row 6695266243 6 [] (leaf 6695176729 4 [3]) .nil) (leaf 6743418841 1 [])) (row 6747666151 4 [] (row 6747248491 1 [] (leaf 6746999251 4 []) .nil) (leaf 6747848671 14 [9,11]))) (row 6939543301 5 [] (row 6779579137 2 [] (row 6774344329 9 [9] (leaf 6748110637 10 []) .nil) (leaf 6840703963 2 [])) (row 6976888603 2 [] (row 6948851603 7 [2] (leaf 6939902899 12 [5]) .nil) (leaf 6980940433 5 [])))))
private def wsTree195 : List (List Nat) := [[109,11,1667,5,1627,179,5,13,29,5,19434463],[3,761,3,5,3],[3,7,3,36251,3,71,3,7,3,9649,3,227159,3,7,3,251],[5,3,13,3,5,3,3,5,3],[5,3,19,3,5,3,89,3,5,3,13,3,5],[5,3,29],[347,3,5,3,31,3,5],[7,3,5,3,10321,3,5,3],[3,5,3,43,3,5],[7,3,3,13,3,7,3,41],[3,22721,3,19,3,11,3,81331],[345577,3,13,3],[5,17,7,29,5],[11,3,3,7,3,23,3],[3,11,3,37,3,7,3],[5,7,241,5],[3,5,3,7,3,5],[31,5,11,61,7,5,13,7,5,7,127,11],[3,5,3,7,3,5],[101,3,5,3,3,5],[3,3,5,3,109,3,5,3,7,3],[3,5],[89,3,11,3,2311,3,947,3,3,37,3,11,3,587,3],[269,3,5,3,13],[5,3,7,3,5,3],[13,3,3],[17],[11,3,13,3],[7],[23,3,13,3],[7,3,13,3,263,3,7,3,3,3,7,3],[31,3,617,3,17],[1759,3],[7,3,17,3,59,3,7,3],[17,3,5,3,7,3,5,3,13,3],[5,3],[5,3],[3,3,41,3,7,3],[11,3,1051,3,3,149,3,389,3,11,3],[5,3,17,3,5]]
private def rowTree97 : Cache := row 6417809407 5 [] rowTree194 rowTree195
private def rowTree48 : Cache := row 6117335557 13 [] rowTree96 rowTree97
private def rowTree196 : Cache := (row 7262713651 8 [3] (row 7079929237 17 [5] (row 7024618963 15 [11] (row 7003204003 6 [] (row 6999624161 4 [] (leaf 6999616357 5 []) .nil) (row 7024488103 4 [] (leaf 7023788467 9 []) .nil)) (row 7063207903 10 [] (row 7063022977 8 [] (leaf 7024668577 16 [9]) .nil) (leaf 7078688557 17 []))) (row 7112236843 8 [] (row 7111438303 8 [3] (row 7110285097 6 [] (leaf 7079929447 13 [9,13]) .nil) (leaf 7112106307 3 [])) (row 7253008951 9 [3] (row 7252232803 9 [] (leaf 7113001729 9 []) .nil) (leaf 7253036929 1 [])))) (row 7290193411 13 [] (row 7281387263 6 [4] (row 7272022921 4 [] (row 7266880783 5 [] (leaf 7263707977 4 [1]) .nil) (leaf 7280109541 5 [])) (row 7289527711 8 [] (row 7289518441 3 [] (leaf 7289264363 10 [6]) .nil) (leaf 7289822047 8 []))) (row 7290812801 1 [] (row 7290617781 10 [7] (row 7290562233 2 [2] (leaf 7290221441 6 [6]) .nil) (leaf 7290617853 2 [])) (row 7319502403 9 [] (row 7310147393 2 [] (leaf 7310133641 1 []) .nil) (leaf 7320014263 9 [])))))
private def wsTree196 : List (List Nat) := [[7,3,3,13,3,7,3],[53,3,5,3,3,5,3,73,3,5,3,11,3,5,3,149],[5,3,367,3,5,3,1447,3,5,3,3,5,3,11],[5,3,69497,3,5,3],[3,13,3,5],[1063,3,5,3,31],[5,3,53,3],[13,3,5,3,17,3,5,3,107],[5,3,168481,3,5,3,8111,3,5,3],[23,3,5,3,11,3,5,3],[43,3,5,3,67,3,5,3,3,5,3,29,3,5,3],[11,3,5,3,199,3,5,3,17,3,5,3,33503,3,5,3,17],[5,3,37,3,5,3,11,3],[5,3,3,5,3,7,3],[17,3,5,3,137,3],[37,3,5,3,373,3,5,3,3,5,3],[13,3,5],[613,3,3,13049,3,13,3,311041],[5,3,149,3,5,3,7,3,5],[1913,3,7,3,181,3,1103,3,7],[11],[7,3,509,3,3001,3,7,3,17,3,11,3,7],[3,47,3,3,19],[13,3,4219,3],[5,3,7,3,5],[3,5,3],[9887,3,53,3,23],[7,3,90407,3,13,3,7,3],[223,3,11],[3,71,3,139,3,3,125371,3,13],[7,3,5,3,21661,3,5,3],[3],[66403,47,11,5,17,701,5,14779,103919],[5],[3,2683,3,5,3],[5,37],[5,3,13,3,5,3,29,3,5],[3,179],[3],[5,3,114329,3,5,3,23,3,5]]
private def rowTree197 : Cache := (row 7934486411 8 [] (row 7347624833 14 [4] (row 7329279277 5 [1,5] (row 7324301473 5 [] (row 7323605791 5 [5] (leaf 7320313783 7 [3]) .nil) (row 7328361449 4 [] (leaf 7324497559 3 []) .nil)) (row 7347219871 6 [1] (row 7346709219 1 [] (leaf 7345879259 2 []) .nil) (leaf 7347224503 8 [3]))) (row 7697048533 5 [] (row 7696563943 1 [] (row 7696124353 3 [] (leaf 7632875839 5 []) .nil) (leaf 7696615351 6 [])) (row 7826642623 1 [] (row 7732145341 2 [] (leaf 7697063863 3 []) .nil) (leaf 7871862877 5 [])))) (row 8074576063 3 [] (row 8012367799 5 [] (row 7939052873 3 [] (row 7939051023 3 [] (leaf 7934487677 5 []) .nil) (leaf 8012314279 7 [3])) (row 8056268161 2 [] (row 8055600001 1 [] (leaf 8047680577 1 []) .nil) (leaf 8056322047 13 [5]))) (row 8118620161 11 [] (row 8111527199 9 [8] (row 8075607853 10 [7] (leaf 8075592661 6 []) .nil) (leaf 8117669947 5 [])) (row 8122778491 1 [1] (row 8122318909 1 [1] (leaf 8121947881 7 [1]) .nil) (leaf 8123301889 11 [])))))
private def wsTree197 : List (List Nat) := [[3,17,3,5,3,11,3,5],[3,23,3,3,157,3,13,3,19,3,1093,3,443],[3,5,3],[5,3,23,3,5],[2347,3,11,3],[5,3,3,5,3,17],[3,5,3,139],[19,3,7],[3,113,3,29,3],[9437],[3,5],[5,3,3,5,3,113,3],[5,3,13,3,5],[5],[5,3,7],[11,3,7,3,37],[919,3,11,3,17,3],[5],[7,3],[5,3,1579],[7,3,5,3,11],[5,3,7],[13,3,11,3,7],[3,61,3],[5,311,7],[3,2729,3,7,3],[7,3,3,2141,3,7],[7,3],[13],[23],[7,3,5,3,3,5,3,479,3,5,3,7],[37,3,7,3,29,3,5171,3,7,3,13],[3,5,3,13,3,5,3,3],[5,3,31,3,5,3,3,5,3],[131,3,432373,3,167,3],[61,3,5,3,7],[],[],[3,71,3,41011,3,401],[62143,3,3137,3,11,3,3797,3,622529,3,193]]
private def rowTree98 : Cache := row 7320119041 6 [3] rowTree196 rowTree197
private def rowTree198 : Cache := (row 9103677881 2 [] (row 8187218821 10 [] (row 8183022721 10 [] (row 8182088191 10 [] (row 8181517147 8 [] (leaf 8181048163 4 []) .nil) (row 8182547209 13 [] (leaf 8182546303 18 []) .nil)) (row 8186019871 5 [] (row 8185988641 1 [] (leaf 8185765891 15 [13,15]) .nil) (leaf 8186956801 11 [7]))) (row 8522760703 13 [] (row 8522758417 11 [] (row 8187265783 13 [] (leaf 8187218911 6 []) .nil) (leaf 8522760577 14 [])) (row 8588877823 14 [] (row 8588861443 14 [] (leaf 8588345347 20 []) .nil) (leaf 9102680953 1 [])))) (row 9333796279 7 [] (row 9175363753 11 [3] (row 9174777841 4 [3] (row 9174768851 2 [2] (leaf 9132600251 5 [2]) .nil) (leaf 9174899933 6 [6])) (row 9265160131 4 [] (row 9265141651 12 [] (leaf 9259801843 5 []) .nil) (leaf 9265597867 1 [1]))) (row 9494149123 3 [] (row 9338598949 5 [] (row 9336907843 5 [3] (leaf 9336891523 4 []) .nil) (leaf 9465085477 1 [])) (row 9549079711 6 [3] (row 9495829261 4 [] (leaf 9494165221 5 []) .nil) (leaf 9550724819 1 [])))))
private def wsTree198 : List (List Nat) := [[3,19319],[4133,3,29,3,9829,3,17,3,1901,3],[231607,3,1459,3,1259,3,43,3,61,3],[7,3,73,3,197,3,7,3,11,3],[17,3,5,3,13,3,5,3],[5,3,7,3],[7,3,13,3,9931,3,7,3,991,3,139,3,7],[5,3,7,3,5,3,11,3,5,3,19,3,5,3,7,3,5,3],[59,3,7,3,1061],[11],[11,3,43,3,7,3,3319819,3,61,3,7,3,3],[23,3,937,3,7,3,3,1423237,3,7],[5,3,17,3,5,3,19,3,5,3,7,3,5],[41,3,5,3,23,3,5,3,2293,3,5],[5,3,827,3,5,3,7,3,5,3,269,3,5],[7,3,101,3,89,3],[61,3,5,3,7,3,5,3,514639,3,5,3,17,3],[5,3,7,3,5,3,13,3,5,3,172348123,3,5,3],[5,3,7,3,5,3,11,3,5,3,151,3,5,3],[263,3,5,3,11,3,5,3,7,3,5,3,524047,3,5,3,151,3,5,3],[5],[23,3,3923,3,1151,3,479],[5,3,3,5,3,47,3,5,3,11],[31,3,3],[3],[3,3,5,3],[3,29,3,347,3],[9137,3,11,3],[2213,3,11,3,191,3,23,3,231431,3,569,3],[5,3,23,3,5],[],[5,3,617],[251,3,7,3,97],[5,3,3,5],[5,3,7,3],[19],[11,3,3,61,3],[11,3,43,3],[269,3,521,3,7],[3]]
private def rowTree199 : Cache := (row 9796099801 10 [3] (row 9629783803 5 [] (row 9624743311 7 [7] (row 9588236863 2 [] (row 9578749237 1 [] (leaf 9555316481 1 []) .nil) (row 9588309443 2 [] (leaf 9588303713 4 []) .nil)) (row 9626605567 7 [] (row 9625927447 3 [1] (leaf 9624869503 2 []) .nil) (leaf 9626647543 8 []))) (row 9720152137 2 [] (row 9719121151 8 [7] (row 9632219133 8 [2] (leaf 9630463991 6 []) .nil) (leaf 9719581561 4 [])) (row 9721142857 4 [] (row 9720805267 15 [5] (leaf 9720307711 12 []) .nil) (leaf 9795640321 9 [])))) (row 10528287097 7 [] (row 10088893471 3 [3] (row 10042433589 4 [3] (row 9796817539 14 [5] (leaf 9796632583 15 []) .nil) (leaf 10083038221 5 [])) (row 10120198181 7 [] (row 10120106701 5 [5] (leaf 10089956713 5 []) .nil) (leaf 10120289423 4 []))) (row 10536793087 13 [1,9] (row 10530094591 4 [] (row 10528366591 5 [] (leaf 10528312447 12 []) .nil) (leaf 10530990307 8 [])) (row 10580215831 13 [5] (row 10579249453 9 [] (leaf 10537008941 3 [2]) .nil) (leaf 10592213503 7 [])))))
private def wsTree199 : List (List Nat) := [[13,3,3,32423,3,443,3,67,3],[5,3,59,3,5],[5147,3,7,3,37,3],[5,3],[37],[3],[3,23],[3,7,3,311],[13,3,5,3,2539,3,5],[3,5],[5,3],[5,3,11,3,5,3,13,3],[13,3],[1301,3,17,3,19,3,3],[5,459791,11,5,131,163,211],[3,53,3,5,3,7],[7,3,173,3],[73,3,5,3],[17,3,5,3,3,5,3,17,3,5,3,23,3,5],[17,3,41,3,7,3,31,3,17,3,7,3],[17,3,1447,3,154619,3,229939,3,17],[19,3,5,3,1723,3,5],[13,3],[181,5,5009],[5399,3,431,3,3,941,3,53,3,13,3,101,3],[5,3,17,3,5,3,1789,3,5,3,17,3,5,3,5449],[7,3,23,3,19],[3,7,3,5,3,11,3],[269,3,43,3],[5,3,13,3,5],[3,13,3,33053],[3,5,3,7,3,5,3,3,5,3,11],[59,3,17,3],[11,3,7,3,257],[43,3,5,3,7,3,5,3,223,3,5,3],[811,3,5,3,23,3,5,3],[241,3,47,3,3,17,3,508513,3,182107,3,73],[5,3,461,3,5,3,13,3,5],[3,3],[5,3,131,3,5,3,7]]
private def rowTree99 : Cache := row 9551439367 4 [] rowTree198 rowTree199
private def rowTree49 : Cache := row 8169964321 14 [7,13] rowTree98 rowTree99
private def rowTree24 : Cache := row 6982117193 3 [] rowTree48 rowTree49
private def rowTree200 : Cache := (row 11501928253 1 [] (row 10894005583 4 [3] (row 10619765633 3 [] (row 10593087067 14 [] (row 10592321503 5 [] (leaf 10592314783 4 []) .nil) (row 10618243073 10 [8] (leaf 10616953043 6 [6]) .nil)) (row 10636210369 9 [] (row 10619971367 10 [4] (leaf 10619956839 1 []) .nil) (leaf 10831193311 7 [7]))) (row 10979133643 12 [7] (row 10936592959 2 [] (row 10899702631 1 [] (leaf 10899567883 1 []) .nil) (leaf 10936664393 5 [2])) (row 10984961671 7 [1] (row 10979183531 9 [] (leaf 10979174189 8 []) .nil) (leaf 11454648341 3 [2])))) (row 12139355203 3 [] (row 12068050261 1 [] (row 12012814547 1 [] (row 12011557003 8 [3] (leaf 11973278731 15 []) .nil) (leaf 12016819883 6 [6])) (row 12121125871 14 [] (row 12103362097 9 [] (leaf 12081866369 6 []) .nil) (leaf 12139089253 2 []))) (row 12233900323 5 [] (row 12233424991 6 [] (row 12178732053 2 [] (leaf 12144923767 1 []) .nil) (leaf 12233449411 11 [11])) (row 12273828617 3 [] (row 12272632831 8 [] (leaf 12240553183 11 []) .nil) (leaf 12276924721 3 [])))))
private def wsTree200 : List (List Nat) := [[5],[5,3,3],[3,90599,3],[103,3,5,3,31,3,5,3,11,3,5,3,2662487,3],[5,3,7,3,5],[5,3,7,3],[3,12517,3,7,3,19,3,3,7],[3,19,3,7,3],[43,3,7,3,17,3,379,3,7],[3,83,3,3,11,3,17,3,461],[37],[29,3,7,3,67,3],[5,3,1553,3,5,3,3,5,3,7,3],[11,3],[19],[5],[3,3,7,3],[3,126011,3,43,3,7673],[3,503927,3,5,3,7,3,5,3],[3,5,3,7,3,5,3,569],[3,3],[5,3,307],[13],[3],[5,3,3,5,3,69653,3],[31039,3,7,3,13,3,19,3,7,3,41983,3,11,3,7],[3,37,3,31,3],[37,3,7,3,3643,3,11,3,7,3,5741,3,137,3],[37,3,5,3,229,3,5,3,7],[3,5,3,29,3,5],[5,3],[5,3,7,3,5],[7,3,11,3,127,3],[5,23],[7],[43,3,7,3,107,3,4363,3,7,3],[3,37,3],[7,3,269,3,23,3,7,3],[5,3,67,3,5,3,59,3,5,3,1447],[11,3,179]]
private def rowTree201 : Cache := (row 12833454301 5 [] (row 12742619041 7 [1] (row 12717629759 9 [] (row 12717556987 10 [] (row 12280897337 15 [4,10] (leaf 12278398981 2 []) .nil) (row 12717621247 6 [1] (leaf 12717604831 12 []) .nil)) (row 12734826193 10 [] (row 12734818003 4 [3] (leaf 12717653887 15 [1]) .nil) (leaf 12735340417 13 []))) (row 12782157697 4 [] (row 12781635631 9 [9] (row 12767436263 11 [8] (leaf 12767360923 9 []) .nil) (leaf 12781881347 5 [])) (row 12784238589 13 [8] (row 12784138007 3 [] (leaf 12784137627 5 [4]) .nil) (leaf 12833219401 8 [])))) (row 12849770497 6 [] (row 12835389817 7 [] (row 12835070047 5 [] (row 12834300547 5 [] (leaf 12834043777 1 []) .nil) (leaf 12835082053 2 [])) (row 12842598721 6 [] (row 12841080001 6 [1] (leaf 12835582093 6 []) .nil) (leaf 12842857801 13 []))) (row 12881213699 11 [] (row 12879905251 7 [7] (row 12851245961 8 [] (leaf 12851118337 9 []) .nil) (leaf 12880634191 2 [])) (row 12882444303 5 [4] (row 12882255877 14 [] (leaf 12881223937 15 []) .nil) (leaf 12882526211 12 [])))))
private def wsTree201 : List (List Nat) := [[17,3,13,3,339799],[3,31,3,73,3,29],[3,5,3,863,3,5,3,7,3],[1597,3,5,3,7,3,5,3,313,3],[3,7,3,3,11,3,7,3,3,127,3,7,3],[47,3],[3,5,3,7,3],[491,3,7,3,853,3,11,3,7,3,473867,3],[5,3,73,3,5,3,17,3,5,3],[5,3,3],[3,5,3,17,3,5,3,7,3,5,3,17,3,5],[13,3,5,3,7,3,5,3,41,3,5,3,13],[29,3,5,3],[11,3,271,3,7,3,19,3],[3,13,3,47,3,7,3,3,309521,3],[5,3,13,3,5,3,877,3,5],[3,229,3,7,3],[839,5,13,179,373,5,1571,73,5,229,1301,199],[3,11,3],[229,7,5,7],[46141,3,17,3,7,3,941,3],[7,3,5,3,23,3],[61,3,5,3,41,3,5],[13,3,5,3,7],[251,3,5,3,53],[811],[5,3],[137,3,7,3,181,3],[3,7,3,1871,3],[5,3,41,3,5,3],[7,3,167,3,23,3,7,3,67,3,31,3,7],[3,5,3,7,3,5,3,13,3,5,3],[41,3,13,3,3929,3],[3,17,3,5,3,7,3,5],[23,3,5,3,17,3,5,3,7],[23,3],[5,11,7,5],[569,3,5,3,17,3,5,3,7,3,5,3,11,3],[20399,3,5,3,11,3,5,3,7,3,5,3,8757409,3,5],[3,7,3,5,3,11,3,5,3,37,3,5]]
private def rowTree100 : Cache := row 12278249033 2 [] rowTree200 rowTree201
private def rowTree202 : Cache := (row 13852351741 1 [] (row 13488416173 7 [7] (row 13390002049 5 [] (row 12884862973 6 [] (row 12883310591 12 [] (leaf 12882804607 10 [5]) .nil) (row 13383038131 7 [] (leaf 12884877307 7 []) .nil)) (row 13390782337 1 [] (row 13390782253 4 [3] (leaf 13390774717 2 []) .nil) (leaf 13449848767 1 []))) (row 13495987657 1 [] (row 13495671667 10 [] (row 13493972761 9 [] (leaf 13493736391 6 []) .nil) (leaf 13495697407 12 [])) (row 13547847721 7 [] (row 13496194687 10 [] (leaf 13496194477 8 []) .nil) (leaf 13681512577 2 [])))) (row 14113341217 10 [5] (row 14006399619 7 [3] (row 13953778231 3 [] (row 13953753823 4 [] (leaf 13898204791 3 []) .nil) (leaf 14005076791 3 [])) (row 14049318739 6 [] (row 14047550137 6 [5] (leaf 14007384579 1 []) .nil) (leaf 14111768449 1 []))) (row 14159862061 9 [3] (row 14126304307 5 [] (row 14124375457 5 [5] (leaf 14123812867 3 []) .nil) (leaf 14158233601 14 [7])) (row 14220720127 6 [] (row 14220689407 6 [] (leaf 14220543067 13 []) .nil) (leaf 14222333449 6 [])))))
private def wsTree202 : List (List Nat) := [[7],[5,3,7,3,5,3],[7,3,23,3,53],[5,3,1567,3,5,3],[3,149,3,5,3,269,3,5,3,7,3,5],[41,3,5,3,3,5,3,7,3],[919,3,7,3,43,3,17],[10667,3,5,3,239,3,5],[53],[5,3,3],[43,3],[17],[59],[29,3,5,3,7,3,5,3,113,3],[37,3,761,3,103,3,139,3,83],[659,3,13,3,7,3],[19,3,5,3,73,3,5,3,5749,3,5,3],[37,3,13,3,7,3,101],[127,3,5,3,19,3,5,3,13291,3],[22721,3,5,3,72367,3,5,3],[73,3],[29,3,5,3,3,5,3,23,3],[61,5,17,7,5,71],[6917,3,7],[5,3,8969,3],[23,3,1283],[17,3,52301],[163,3,7,3,3301,3],[97,3,5,3,3],[70619],[26099],[13,3,3,7,3,1607,3,19],[103,3,5,3,13],[683,3,5,3],[4463,3,5],[11,3,7,3,51031,3,3,7,3,11,3,47,3],[74587,3,5,3,53,3],[149,3,5,3,23,3],[163,3,5,3,400903,3,5,3,23,3,5,3,643],[37,3,17387,3,7,3]]
private def rowTree203 : Cache := (row 14640029623 12 [] (row 14532999127 3 [1] (row 14525408761 4 [] (row 14227051183 5 [3] (row 14225989891 4 [1] (leaf 14224280449 10 []) .nil) (row 14506036663 3 [] (leaf 14506008961 7 [1,7]) .nil)) (row 14527415953 3 [] (row 14526238537 3 [1] (leaf 14525653321 3 []) .nil) (leaf 14527425079 5 []))) (row 14580441121 10 [5] (row 14560219087 7 [] (row 14534284489 8 [3] (leaf 14533769221 10 [3]) .nil) (leaf 14579053087 8 [])) (row 14638911367 11 [] (row 14581235567 4 [] (leaf 14581217171 11 [6]) .nil) (leaf 14639051521 3 [])))) (row 14692867201 3 [] (row 14656990081 1 [1] (row 14641823743 6 [] (row 14640569239 5 [3] (leaf 14640380281 4 []) .nil) (leaf 14656694939 3 [])) (row 14658558553 6 [3] (row 14658456283 6 [] (leaf 14658320641 10 [5]) .nil) (leaf 14692057453 11 []))) (row 15393529783 5 [] (row 14696288897 7 [] (row 14694439741 7 [] (leaf 14694350863 8 []) .nil) (leaf 15392248633 1 [])) (row 15394118893 3 [] (row 15394024843 1 [] (leaf 15394024693 8 [7]) .nil) (leaf 15464935349 2 [])))))
private def wsTree203 : List (List Nat) := [[5,3,109,3,5,3,17,3,5,3,7,3],[3,5],[11,3,1913,3],[5,3,3,5],[3,7,3],[131,3,7,3,193,3,191,3,7,3],[5,3,101],[3,1193,3,23,3],[5,3,7],[3,5],[7,3,89],[1289,3,29,3,13],[47,3,7,3,3,17,3,7,3],[269,3,5,3,13,3,5],[7,3,3,11,3,7,3],[467,3,3,19,3,53,3,29,3],[7,3,5,3,2081,3,5,3],[101,3,5,3,79,3,5,3,37,3,5],[3,37,3,929],[3,79,3,5,3,3,5,3,1633873,3],[11,3,43],[2861,3,103],[],[5,3,7,3,5,3],[37,3,3,7],[13,3,41,3],[3,5,3],[5,3,3,5,3],[5,3,257,3,5,3],[563,3,61,3,3,11,3,8287,3],[5,3,11,3,5,3,709,3,5,3,19],[5,3,94207,3,5],[3,53,3,19,3,541,3],[13,3,251,3,7,3,157],[5,3,23,3,5,3,547,3],[5],[5,3,37],[5],[5,3,13249,3,5,3,3],[3,5]]
private def rowTree101 : Cache := row 14222772961 4 [] rowTree202 rowTree203
private def rowTree50 : Cache := row 12882796543 14 [11] rowTree100 rowTree101
private def rowTree204 : Cache := (row 16210324831 7 [] (row 16093571497 1 [1] (row 15869089261 5 [] (row 15751342643 3 [] (row 15744800987 9 [6] (leaf 15653395333 4 [3]) .nil) (row 15868860991 11 [5,9,11] (leaf 15752991607 3 []) .nil)) (row 16023078571 7 [3] (row 15877980511 6 [1] (leaf 15877003903 6 []) .nil) (leaf 16025025481 5 [1]))) (row 16112943031 5 [] (row 16112644087 7 [] (row 16112494591 6 [3] (leaf 16099259647 3 []) .nil) (leaf 16112942683 1 [])) (row 16149478273 13 [] (row 16149229141 3 [] (leaf 16147516243 6 [3]) .nil) (leaf 16151169919 3 [1,3])))) (row 16339913059 7 [] (row 16243895761 6 [3] (row 16238248321 7 [] (row 16222968703 4 [] (leaf 16222968631 5 [1]) .nil) (leaf 16243895557 6 [1])) (row 16246603651 11 [11] (row 16245541489 1 [] (leaf 16244630071 5 []) .nil) (leaf 16337949601 13 [7]))) (row 16372540543 6 [] (row 16366174207 10 [1] (row 16366108543 14 [] (leaf 16365078811 3 []) .nil) (leaf 16371946051 4 [1])) (row 16374560767 15 [9] (row 16374529663 12 [] (leaf 16374007297 10 []) .nil) (leaf 17042530303 3 [])))))
private def wsTree204 : List (List Nat) := [[6619,3,7,3,17,3,11],[],[7,3,17,3,89],[3,11,3],[3,11,3,17,3,3,43,3],[5,3,3],[7,3,6876707,3,3,7,3,3],[119363,3,5],[14699,3,3,37,3,13],[3,7,3,29,3],[5,3,53,3,5,3],[3,647,3,83],[41,3,47,3,89],[13,3,5,3,61,3,5],[7,3,3,13,3],[3119,3,5],[5],[5,3,17471,3,5,3,13,3,5,3,113,3,5],[31,3,29],[5,3,3,5,3],[3],[173,3,7,3,19,3,11],[7691,3,3,7,3],[271,3,7,3,277,3,103],[5,3,11,3],[3,401,3,7],[3,5,3,11,3],[1583,3,13,3,23,3,1087,3,80447,3],[71],[13,3,107,3,11],[11,3,7,3,443,3,3,7,3,11,3,110749],[5,3,11,3,5,3],[3,5,3,73,3,5,3,337,3],[5,3,7,3,5,3,31,3,5,3,548243,3,5,3],[7,3,67],[3,2069,3],[2389,3,5,3,151,3,5,3,3,5,3,618619,3,5],[5,3,15641,3,5,3,11,3,5,3,7,3],[7,3,5,3,11,3,5,3,409,3],[5,3,7]]
private def rowTree205 : Cache := (row 19101838831 11 [3] (row 18635762689 1 [] (row 18350791057 8 [] (row 18207397291 1 [] (row 18207391519 2 [] (leaf 17176674313 12 [11]) .nil) (row 18350762623 4 [] (leaf 18349024283 2 []) .nil)) (row 18526927381 4 [3] (row 18521502409 9 [9] (leaf 18490180063 7 [3]) .nil) (leaf 18530114431 6 []))) (row 18677233303 5 [] (row 18675236803 6 [] (row 18667667383 7 [] (leaf 18635772031 11 [1]) .nil) (leaf 18677110783 5 [])) (row 18991663333 3 [] (row 18826968451 1 [] (leaf 18677235223 4 []) .nil) (leaf 19100684557 6 [1])))) (row 19253215231 14 [] (row 19148074247 6 [] (row 19110633727 6 [5] (row 19102815363 7 [3] (leaf 19102717817 7 []) .nil) (leaf 19113544069 2 [])) (row 19251059077 9 [9] (row 19248700351 4 [1,3] (leaf 19160577223 5 []) .nil) (leaf 19253150261 5 []))) (row 19263334583 5 [] (row 19260909631 8 [5,7] (row 19253351407 6 [1] (leaf 19253297143 11 []) .nil) (leaf 19261296641 11 [6])) (row 19441591993 9 [] (row 19437055741 7 [1,5] (leaf 19264431583 13 []) .nil) (leaf 19591271299 13 [7])))))
private def wsTree205 : List (List Nat) := [[3253,3,3,23,3,16547,3,88643,3,83],[29],[7,3,5,3,17,3,5,3],[11],[17,3],[5,3,7,3,5,3,13,3,5,3,3],[5,3,17,3],[3,7],[7,3,3],[7,3,227,3,547,3,7,3],[5,3,3,5,3,1693],[41,3,163,3,991,3],[5,3,7,3,5],[5,3,43,3,5,3],[5,3,7,3,5,3,38197],[3,703459,3,7,3,11,3,281,3,7],[5,3,75011,3,5],[5,3,14009],[7],[5,3,8123,3],[3,5,3,61,3],[71,3,101,3,199,3,11,3,31,3,59,3,3919,3],[3,23,3,37,3,7],[7237,3,5,3,3],[5,7,47,5,11,23],[3,41,3,23,3,7,3],[7,3],[311,3,5,3,29,3,5,3],[3,3],[5,3,11,3,5],[3,7,3,5,3],[3,1231,3,11,3],[23,3,11,3,3,3],[3,5,3,373,3],[5,3,229,3,5,3,107,3,5,3,13],[3,643,3,5,3,3,5,3,709,3],[5,3,13,3,5,3,61,3,5],[3,431,3,3,53],[5,3,233,3,5,3,73,3,5,3,19,3,5],[11,3,16139,3,17,3,3,4889,3,11,3,17]]
private def rowTree102 : Cache := row 17043546271 13 [13] rowTree204 rowTree205
private def rowTree206 : Cache := (row 21074006111 4 [] (row 20995101139 1 [] (row 20181188051 3 [] (row 19708239871 5 [5] (row 19705607353 3 [] (leaf 19595507713 6 []) .nil) (row 20177786731 2 [] (leaf 20059171393 3 []) .nil)) (row 20242998453 1 [] (row 20239401811 4 [] (leaf 20239394783 2 []) .nil) (leaf 20273416211 9 []))) (row 21069712799 2 [] (row 21059757601 7 [1] (row 21056547067 5 [] (leaf 21006143203 7 []) .nil) (leaf 21069703987 1 [])) (row 21073757827 7 [1] (row 21073726451 6 [] (leaf 21073586173 8 [7]) .nil) (leaf 21074005731 4 [])))) (row 21236498221 2 [] (row 21181976243 3 [] (row 21170706943 5 [] (row 21158703151 2 [] (leaf 21103693759 8 []) .nil) (leaf 21170808013 6 [])) (row 21225576161 8 [] (row 21223210817 4 [] (leaf 21184630433 4 []) .nil) (leaf 21236065671 2 []))) (row 21272400451 7 [7] (row 21239913467 2 [] (row 21237019553 2 [] (leaf 21236498431 8 [1]) .nil) (leaf 21269844289 5 [])) (row 21783838093 3 [3] (row 21702153821 7 [] (leaf 21272428543 5 []) .nil) (leaf 21786836221 5 [])))))
private def wsTree206 : List (List Nat) := [[3,23,3,5],[101],[3,165947,3],[4937,3,619,3],[5,3,191],[5,3,2273,3,5,3],[7,3],[5,3,37],[5],[5851,3,13,3],[3,11],[3,17,3,5,3,149,3,5,3],[3,5],[3,7,3,740053,3,19],[11,3,5,3,83],[5,3,156119,3,5,3,13],[13],[3,5,3,101,3,5],[3,59,3,5,3,7],[5,3,389,3,5,3,3],[83,7,71,5],[859,3],[3,577,3],[5,3,7,3,5],[41,3],[17,3,7,3,19,3,157,3],[5,3,257,3,5,3],[3,13,3,5,3,271,3,5],[3,29,3,7],[3,31,3,29],[1249,7],[157,3,7,3,251,3],[3,11],[3,107],[3,7,3,29,3,179,3],[29,3,7,3,59],[5,3],[3,13,3,5,3,211,3],[5,3,2389,3,5],[13,3,11,3,50513]]
private def rowTree207 : Cache := (row 24364996609 1 [1] (row 24033191327 10 [] (row 21969475049 5 [] (row 21958441807 5 [] (row 21958367063 6 [] (leaf 21787679437 7 [1]) .nil) (leaf 21959235967 4 [])) (row 23958981847 5 [] (row 23086493893 1 [] (leaf 21969923341 7 [1,3]) .nil) (leaf 23960477341 3 []))) (row 24210487871 7 [2] (row 24163718101 3 [3] (row 24133172053 3 [] (leaf 24071763007 7 []) .nil) (leaf 24163733431 2 [])) (row 24278726083 2 [] (row 24226823559 2 [] (leaf 24224197453 7 []) .nil) (leaf 24341487487 8 [1])))) (row 24483712769 3 [] (row 24462418921 9 [9] (row 24369905667 4 [1,4] (row 24369406337 4 [] (leaf 24369143297 4 []) .nil) (leaf 24421302593 4 [])) (row 24467232193 8 [] (row 24466910107 2 [] (leaf 24466361371 6 []) .nil) (leaf 24469082497 4 []))) (row 24549254623 6 [] (row 24545259521 13 [] (row 24543677449 4 [] (leaf 24483746569 7 []) .nil) (leaf 24547638909 3 [])) (row 24561774463 8 [] (row 24561026561 3 [] (leaf 24557297673 3 []) .nil) (leaf 24561794687 8 [4,6])))))
private def wsTree207 : List (List Nat) := [[],[3,160687,3,269,3,50993,3,107,3,2239],[3,5,3,7,3],[19,3,5,3,17],[3,17,3,13,3,293],[3,5,3,269,3,5],[7,3,5,3],[691,3,5,3,409],[5],[3,3,7,3,19],[61,3,111577],[3,3,5,3,1670353,3],[11,3],[5,3,23],[11,3,5,3,29,3,5],[37,3],[5,3],[4987,5],[5,3,7,3,5,3,151],[3,5,3,7,3,5,3],[3,5,3],[11,3,13,3,2719,3,67,3],[7,5],[3,239,3,419],[3,7,3,19],[3,7,3,449],[5,3,71,3,5,3,11,3],[1553,3],[7,3,227,3,73,3],[13711,3,5,3],[5,3,41,3,5,3],[3,19,3,5,3,269,3,5,3,163,3,5,3],[7,3,13,3],[305743,3,11,3,7,3,2153],[937,5,1733],[5,3,13,3,5,3,31,3],[3,128599,3],[5,181,11],[3,65381,3,3,3,61]]
private def rowTree103 : Cache := row 21787439131 5 [] rowTree206 rowTree207
private def rowTree51 : Cache := row 19592200063 9 [7] rowTree102 rowTree103
private def rowTree25 : Cache := row 15651434143 6 [] rowTree50 rowTree51
private def rowTree12 : Cache := row 10592314573 4 [] rowTree24 rowTree25
private def rowTree208 : Cache := (row 25682774017 11 [] (row 25560154747 13 [] (row 25485238081 4 [] (row 25469640577 5 [5] (row 25435307773 12 [7] (leaf 25435242493 6 []) .nil) (row 25485052027 5 [] (leaf 25470664831 4 []) .nil)) (row 25547179681 12 [1] (row 25534721087 7 [] (leaf 25530246407 9 []) .nil) (leaf 25551649709 7 []))) (row 25568404027 6 [5] (row 25568151041 9 [6] (row 25567904129 8 [] (leaf 25561195003 5 []) .nil) (leaf 25568275251 6 [])) (row 25682111011 2 [] (row 25670115613 4 [] (leaf 25667743897 3 []) .nil) (leaf 25682160001 6 [1])))) (row 25765406753 9 [] (row 25699197217 5 [1] (row 25685867173 11 [] (row 25685392351 14 [11] (leaf 25685344417 15 []) .nil) (leaf 25685917687 13 [])) (row 25764487183 14 [] (row 25761391237 5 [] (leaf 25702498433 3 [2]) .nil) (leaf 25765036041 3 [2,3]))) (row 25769752831 15 [5] (row 25769730043 12 [] (row 25766633469 5 [4] (leaf 25766600711 5 []) .nil) (leaf 25769730047 9 [2])) (row 26781549307 3 [] (row 26780524417 4 [] (leaf 26779820923 4 []) .nil) (leaf 26912461087 8 [])))))
private def wsTree208 : List (List Nat) := [[71,3,5,3,11,3,5,3,59,3,5],[11,3,5,3,97,3,5,3,7,3,5,3,61],[11,3,439,3],[6247,3,5,3],[5,3,7,3,5,3,3,5,3,17,3],[5,3,17,3,5,3],[11,3,5,3,17],[617,3,11,3],[3,29,3,7,3,79687,3,6397,3,7,3],[3,757,3,29,3,7,3],[3,41,3,19,3,7,3,13,3],[3,5,3,83,3,5,3],[89,3,5,3,3],[3,17,3,5,3,3,5,3],[3,5,3,11,3,5,3,47],[5,3,7,3,5],[97,53,7,5,154267,7],[7,3],[5,3,71,3],[51839,3,5],[3,7,3,43,3],[3,7,3,11,3,107,3,7,3],[3,5,3,41],[5,3,7,3,5,3,17,3,5,3,43607],[29,3,229,3,221623,3,239,3,13,3,3,241,3],[67,3,5,3,442271,3,5,3,53,3,5,3,11,3,5],[17,3,5,3,367,3,5,3,17,3,5,3,1882658009],[5,3,7,3,5,3,13,3,5,3,11,3,5,3],[131,3,5,3,11],[3,3],[113],[7,3,23,3,3,7,3,219941,3,73,3,7,3,1915687],[5,3,7,3,5,3,17,3,5,3,257,3],[5051,5,13,359],[3,17,3,5,3],[3,3,13,3,1657,3,349,3],[877,3,5],[59,3,5,3],[5,3,23,3],[11,3,5,3,23,3,5,3]]
private def rowTree209 : Cache := (row 28098166783 14 [] (row 27097485823 11 [7] (row 26991317593 6 [] (row 26987421301 5 [] (row 26978507053 13 [11] (leaf 26976871177 7 []) .nil) (row 26990819047 3 [] (leaf 26988074227 5 []) .nil)) (row 26992427647 7 [] (row 26992427227 4 [] (leaf 26992388743 7 []) .nil) (leaf 27094301791 7 []))) (row 27923760493 1 [] (row 27795406411 6 [5] (row 27793966129 1 [] (leaf 27760445183 8 []) .nil) (leaf 27921097693 1 [])) (row 28095234259 7 [] (row 27996645191 3 [] (leaf 27923761951 4 []) .nil) (leaf 28098113191 10 [7])))) (row 28314738691 14 [1] (row 28231638101 6 [] (row 28223520769 7 [3,7] (row 28219051639 4 [3] (leaf 28098610681 7 []) .nil) (leaf 28223536771 3 [1])) (row 28252253569 7 [7] (row 28248697027 3 [1] (leaf 28247609353 2 []) .nil) (leaf 28252615771 12 [3]))) (row 28448940031 13 [7] (row 28444639771 13 [3,7] (row 28441221769 8 [3] (leaf 28314755071 13 [7]) .nil) (leaf 28445769343 9 [])) (row 29012036023 3 [] (row 29012017921 9 [] (leaf 29011953977 4 []) .nil) (leaf 29012073253 4 [])))))
private def wsTree209 : List (List Nat) := [[5,3,7,3,5,3,12011,3,5,3,1493,3,5,3],[5,3,13,3,5,3,3,5,3,7],[5,3,762577,3,5,3],[23,3,7,3,14957],[5,3,7,3,5,3,17,3,5,3,3,5],[7,3,5,3,139,3,5],[19,3,5],[71,3,5,3,7],[43,3,5,3,71,3,5],[857,3,5,3],[5,3,207409,3,5,3,17],[7,3,11,3,13,3,7],[5],[17,3,557,3,3],[11],[3,7,3,11,3,1398521,3,7],[5],[307423,3,7,3,29,3,37],[3,199,3],[13,3,7,3],[101,3,7,3,479,3,3,7,3],[3,7,3,4733,3,11,3,7,3,61,3,23,3],[3,7,3,5,3,25423],[19,3,3,61,3],[313,3,3],[773,3,7,3,13,3,101],[3,79],[13,3,7,3,19,3],[3,5],[5,3],[11,3,3,7,3,2803,3,601,3,7,3],[11,3,7,3,354971,3,3,7,3,11,3,41],[47,3,3,7,3,3,107,3,7,3,53],[23,3,3,7,3,283,3],[29,3,7,3,41,3,3,7,3,5179,3,2399],[5,3,23,3,5,3,25999,3,5],[5,3,97],[23,3,11,3,17,3,307,3,3352093],[3,21481,3,2377],[5,3,197,3]]
private def rowTree104 : Cache := row 26928425947 4 [] rowTree208 rowTree209
private def rowTree210 : Cache := (row 29317134631 4 [] (row 29277822751 8 [] (row 29162459071 8 [] (row 29157706387 3 [] (row 29154990331 1 [1] (leaf 29139779233 5 []) .nil) (row 29160923133 5 [2,4] (leaf 29160315841 2 []) .nil)) (row 29240459263 7 [] (row 29240394751 9 [] (leaf 29232107453 8 [2,6]) .nil) (leaf 29274698053 4 []))) (row 29294855041 8 [] (row 29283645151 4 [] (row 29280955903 8 [] (leaf 29280072751 9 [7,9]) .nil) (leaf 29293825513 7 [])) (row 29313445723 2 [] (row 29297654401 6 [1] (leaf 29294864383 4 []) .nil) (leaf 29317052507 1 [])))) (row 31489771031 4 [] (row 29390471303 4 [2] (row 29388898303 7 [] (row 29386940801 3 [] (leaf 29317135207 5 [1]) .nil) (leaf 29390452617 6 [])) (row 31302808573 2 [] (row 30545735509 4 [3] (leaf 29390536607 9 []) .nil) (leaf 31306749631 1 []))) (row 31755961021 7 [5] (row 31507770227 6 [2,6] (row 31507697591 1 [] (leaf 31502684903 9 [2]) .nil) (leaf 31737600353 1 [])) (row 32045559199 9 [9] (row 31756161223 6 [] (leaf 31756159693 1 []) .nil) (leaf 32048322451 7 [5])))))
private def wsTree210 : List (List Nat) := [[839,3,7,3],[19,3,10159,3,7,3,103,3],[7,3,13,3,79,3,7,3],[89,3,5],[],[5,3,1153,3,5],[5,251,5],[13,3],[5,3,7,3,5,3,719],[6571,3,7,3,47,3,19,3,7],[3,3,37,3,3,13],[5,3,11,3],[7,3,43,3,269,3,7,3],[13,3,19,3],[5,3,487,3,5,3,29,3],[11,3,41,3,37,3,3],[5,3,7,3,5,3,167],[5,3],[3,7,3,53,3],[5,3,7,3],[3],[3,97,3,5],[3,3,7],[5,3,47581,3,5,3,109],[3,13,3],[3,5,3,19],[6689,31123,5,11,29,7],[5,3],[131,3,3],[3,11,3,157127,3,53,3,13,3],[15907],[19,3,7,3,3,17],[3,3,15427,3],[3],[3,3,7,3,37,3,127591,3],[3],[16067,3,734933,3,11597,3,2063,3],[5,3,2357,3,5,3],[5],[881,3,2963,3,3,31]]
private def rowTree211 : Cache := (row 32744048257 5 [] (row 32487791113 5 [] (row 32302412911 13 [] (row 32050050961 3 [] (row 32049855001 1 [] (leaf 32049854917 2 []) .nil) (row 32298458209 6 [] (leaf 32293061113 1 []) .nil)) (row 32476626817 6 [] (row 32446099453 5 [] (leaf 32445937261 6 [1,3]) .nil) (leaf 32485210243 1 []))) (row 32679903103 7 [7] (row 32493268897 5 [] (row 32493025057 13 [] (leaf 32493017437 1 []) .nil) (leaf 32493269023 9 [])) (row 32732284033 9 [] (row 32728344577 13 [5,13] (leaf 32726209051 5 [3]) .nil) (leaf 32732348413 13 [])))) (row 36701597423 2 [] (row 34355150881 9 [] (row 32749121311 10 [] (row 32748875227 10 [5] (leaf 32747983363 6 []) .nil) (leaf 33277345663 6 [])) (row 36503326493 2 [] (row 36203061679 4 [] (leaf 34355273761 10 []) .nil) (leaf 36530401003 3 []))) (row 37060617283 3 [] (row 37043643337 8 [1] (row 37040705641 5 [3] (leaf 37039265929 5 []) .nil) (leaf 37057486591 1 [])) (row 37271544061 9 [] (row 37060640767 4 [] (leaf 37060640707 2 [1]) .nil) (leaf 37331329921 2 [])))))
private def wsTree211 : List (List Nat) := [[7,3,5,3,13],[5,3,7,3,5],[79087,3,71,3,11,3,131,3,103,3,13,3,23],[97,3,541],[41],[557,3],[11,3,210053,3,97,3],[5],[377633,3,5,3,13,3],[5,3,7451,3,5],[3,3,577,3],[5],[5,3,7,3,5,3],[967,3,5,3,13],[19,3,5,3,306419,3,5,3,29,3,5,3,691],[67],[5,3,97,3,5,3,613,3,5],[5,3,7,3,5,3,53,3,5],[809,3,5,3,3,5,3,701,3,5,3],[7,3,3,61],[5,3,19,3,5,3,251,3,5,3,7,3,5],[3,13],[151,3,11,3,7,3,211,3,281],[7,3,47,3,3251,3,7,3,131023,3],[788531,3,5,3,3,5,3,11,3],[5,3,11,3,5,3],[5,3,47,3,5,3],[3,13],[271,3,7,3],[7,3,347,3,43,3,7,3,17,3],[5,3,13],[5,3,59669],[3,5,3,256133,3,5,3],[53,3,3,7],[11,3,7,3,193],[47],[17137,3,2309,3,13,3,23,3,137],[13,3,5,3],[3],[7,3]]
private def rowTree105 : Cache := row 32048340781 4 [] rowTree210 rowTree211
private def rowTree52 : Cache := row 29054868919 13 [1,3,7] rowTree104 rowTree105
private def rowTree212 : Cache := (row 38881230721 13 [5] (row 38220867551 4 [] (row 37653928969 1 [] (row 37353025543 9 [] (row 37346435803 1 [] (leaf 37335334693 9 [3]) .nil) (row 37354466533 13 [3] (leaf 37354186213 4 []) .nil)) (row 38201369113 7 [] (row 38201344543 4 [] (leaf 38053119217 1 []) .nil) (leaf 38202784261 5 [1]))) (row 38522604037 8 [] (row 38506702813 6 [] (row 38327912891 3 [] (leaf 38320661117 2 []) .nil) (leaf 38521331743 6 [])) (row 38876159107 11 [] (row 38874111481 12 [] (leaf 38526181621 5 [5]) .nil) (leaf 38880645631 14 [])))) (row 40020382153 4 [] (row 39186755071 7 [] (row 38885086441 8 [] (row 38884793929 5 [] (leaf 38883294847 6 [5]) .nil) (leaf 39182374423 8 [])) (row 39728133691 6 [] (row 39191276911 13 [] (leaf 39187073953 7 [3,7]) .nil) (leaf 40017138787 3 []))) (row 40169677159 3 [] (row 40125420781 4 [] (row 40125419041 7 [1] (leaf 40118342447 5 []) .nil) (leaf 40148804767 6 [])) (row 40480427437 3 [] (row 40331296501 5 [5] (leaf 40171523437 4 []) .nil) (leaf 40480476787 3 [1])))))
private def wsTree212 : List (List Nat) := [[7,3,17,3,3,7,3,13,3,17,3,7],[3,229,3,5],[13],[5,3,7,3,5,3,19,3,5],[5],[5,3,3,5,3,11,3,5],[5,3,3,5,3,1151,3,5,3,109,3,5],[5,3,7,3],[5,3,157,3,5,3,18503],[5,3,167,3],[61],[3,13,3,1847],[181,3,5,3,41,3,5,3],[5,3,11,3,5,3],[3,7,3],[3,47],[5,3,541,3,5,3],[189353,3,5,3,7,3,5,3,463,3,5],[41,3,11,3,7,3,37,3,163,3,7,3],[7,3,13,3],[23,3,53,3,7,3,47,3,4477013,3,7,3,3169,3],[5,3,491,3],[457183,3,1373,3,7,3,31],[149,3,31,3,647,3,13,3],[13,3,42649,3,7],[13,3,5,3,3],[5,3,2687,3,5,3,19,3],[29,3,7,3,2579,3],[11,3,2971,3,523,3,19,3,31,3,11,3,13],[5,3,3,5,3],[129707,3,5],[401,3,11],[11,3,19,3],[3,7,3,29,3,13],[3,248051,3,23,3],[74507,3,5,3,601,3],[4157,3,5],[47,3,59,3],[23,3,5,3],[3,5]]
private def rowTree213 : Cache := (row 42472996861 12 [7] (row 42147774463 8 [3] (row 42010621381 6 [] (row 41990228653 3 [3] (row 40488555157 2 [] (leaf 40488084353 1 []) .nil) (row 41992977671 3 [] (leaf 41992976383 5 []) .nil)) (row 42124001929 1 [] (row 42119515201 8 [] (leaf 42113249791 5 []) .nil) (leaf 42147515653 8 []))) (row 42446421443 8 [8] (row 42317261773 4 [] (row 42315702061 6 [5] (leaf 42147982381 5 []) .nil) (leaf 42317261983 8 [7])) (row 42471243781 12 [] (row 42466083871 1 [] (leaf 42458605333 8 []) .nil) (leaf 42472050703 10 [])))) (row 43601307663 1 [] (row 42555942409 9 [5] (row 42479885471 12 [] (row 42479816173 5 [] (leaf 42479305601 1 []) .nil) (leaf 42550535107 1 [])) (row 43576253443 3 [] (row 43575358873 8 [] (leaf 42985932361 2 []) .nil) (leaf 43598838553 4 []))) (row 43939846681 5 [] (row 43921706767 4 [] (row 43916734101 6 [1] (leaf 43679712863 6 []) .nil) (leaf 43939222729 8 [])) (row 47898185471 1 [] (row 46172987713 2 [] (leaf 45820644161 4 []) .nil) (leaf 48065323351 3 [])))))
private def wsTree213 : List (List Nat) := [[60901,3,7,3,245711,3,3,7,3,431,3],[5,3,3,5,3,7,3],[163,3,7,3,43,3],[5,3],[11,3],[3],[3,59,3],[5,3,7,3,5],[1039],[19,3,7,3,199,3,41,3],[7,3,137,3,113],[5,3,31,3,5,3,199,3],[3,13,3,4241,3,751,3],[5,3,53,3],[11,3,31,3,3],[157,3,7,3,11],[5,3,11,3,5,3,3],[59,3,7,3,11,3,337,3,7,3,37,3],[37],[5,3,61,3,5,3,7,3],[5,3,19,3,5,3,28867,3,5,3],[5],[64627,3,7,3,3,13,3,7],[3,7,3,5,3,17987923,3,5,3,11,3,5],[5,3,77719,3,5],[3],[23],[5,3,307],[5,3,59,3,5,3,7,3],[17,3],[5,3,67,3],[19,3,151,3,25589],[113,3,5,3],[7,48311,5,7,53],[3,179,3,23,3,79697],[11,3,59,3,29,3,179,3],[3],[5,3],[3,149,3,5],[61,3,157]]
private def rowTree106 : Cache := row 40486254311 4 [] rowTree212 rowTree213
private def rowTree214 : Cache := (row 48939788311 1 [] (row 48739810953 5 [] (row 48671865343 6 [] (row 48295921591 3 [] (row 48295906261 1 [] (leaf 48295598623 1 []) .nil) (row 48579695449 6 [1] (leaf 48448434819 7 [7]) .nil)) (row 48682974973 10 [3,7] (row 48675848327 5 [2] (leaf 48674539297 3 []) .nil) (leaf 48729985847 4 []))) (row 48933797827 4 [] (row 48867829601 7 [2] (row 48739811333 3 [] (leaf 48739811207 2 [2]) .nil) (leaf 48929323477 3 [])) (row 48935671747 3 [] (row 48935545609 4 [] (leaf 48935199097 4 []) .nil) (leaf 48939421051 4 [])))) (row 51063562663 5 [] (row 49123588989 3 [] (row 49090529377 8 [] (row 49086272597 1 [] (leaf 48970465409 5 []) .nil) (leaf 49114089217 2 [])) (row 50963230687 7 [] (row 50939304649 13 [3,13] (leaf 50864209687 5 []) .nil) (leaf 50969452543 11 []))) (row 51095011327 6 [] (row 51088317121 9 [7] (row 51069455111 4 [] (leaf 51063562687 5 []) .nil) (leaf 51094359361 5 [])) (row 51126526147 6 [] (row 51120301303 7 [] (leaf 51102996341 3 [2]) .nil) (leaf 51130638813 5 [])))))
private def wsTree214 : List (List Nat) := [[881],[5,157,7,11,5],[5,3,139,3,5,3],[359,3,7],[41051],[5],[3,59,3,11,3],[17,5,7,4733,23,5],[5,3,3,5,3,3,5,3],[3,3,363911,3],[13,3,5],[3,13,3,7],[19,3,5,3],[3,3,5,3,61,3],[3,53,3],[3],[103,3,5],[7,3,5],[2131,3,1181,3],[29,3,5,3],[12343,3,41,3],[5,3,7,3,5],[13,5,5591],[827,3,5,3,11,3,5,3],[3],[3,5,3,251,3],[7,3],[11,3,5,3,28493,3,5],[29,3,3,7,3,641,3,11,3,7,3],[7,3,5,3,79],[5,3,36277,3,5,3,1721,3,5,3,7],[61,3,5,3,157877,3],[11,3,1375417,3,7,3,3,23],[3,17,3,5],[7,3,5,3,61837],[919,3,37,3,13709],[7,3,5,3,283813,3],[5,3,7,3,5,3,13],[3,3],[5,7,1877,19,5]]
private def rowTree215 : Cache := (row 51404767489 6 [1] (row 51362412547 7 [] (row 51341853049 5 [] (row 51335389867 5 [1,5] (row 51334037533 2 [] (leaf 51136954367 6 []) .nil) (leaf 51336003097 3 [])) (row 51342474751 5 [5] (row 51342344191 8 [5] (leaf 51341952481 5 []) .nil) (leaf 51354957163 1 []))) (row 51371429677 7 [] (row 51364515967 9 [9] (row 51364320001 9 [] (leaf 51362427397 7 []) .nil) (leaf 51365515423 6 [])) (row 51398394433 5 [] (row 51395453023 11 [] (leaf 51371835391 16 [1,15]) .nil) (leaf 51399114751 4 [])))) (row 53981586613 4 [] (row 51533242351 8 [1] (row 51530055701 6 [] (row 51530022939 1 [] (leaf 51529646153 3 []) .nil) (leaf 51530825767 7 [])) (row 53957230381 5 [] (row 51539607551 8 [] (leaf 51539200463 8 []) .nil) (leaf 53977463707 2 []))) (row 53984879821 4 [] (row 53984474701 6 [] (row 53984259529 2 [] (leaf 53983127041 3 []) .nil) (leaf 53984778751 7 [5])) (row 55710847249 3 [] (row 55592819383 3 [3] (leaf 54224738371 2 []) .nil) (leaf 55732125503 1 [])))))
private def wsTree215 : List (List Nat) := [[3,53,3,67,3],[11,3,5,3,329101,3,5],[7,3,17,3,31],[3,5,3],[5,3],[3,7,3,41,3,17],[41,3,5],[81049,3,7,3],[11,3,19,3,3,827,3],[11,3,7,3,43],[5],[17,3,5,3,281,3,5],[11,3,5,3,7,3,5,3],[13,3,7,3,359,3,431,3,7],[11,3,5,3,1104293,3,5],[5,3,227,3,5,3],[5,3,7,3,5],[5,3,13,3,5,3,224633,3,5,3,23],[3,1009,3,7,3,11,3,69941,3,7,3,38677,3,3],[11,3,54059,3],[5,3,223,3],[3,53,3,619,3,11,3],[3,11,3,5,3,23],[197],[3,143999,3],[23,3,5,3,43,3,5],[54851,3,30727,3,11],[3,11,3,5,3,31,3,5],[3,7,3,617,3,1759,3,7],[229,3],[19717,3,41,3],[197,3,29,3,19,3],[7,3],[7,3,60509],[13,3,7,3,3,19],[47,3,7],[5,3],[29,3],[3]]
private def rowTree107 : Cache := row 51135759491 7 [] rowTree214 rowTree215
private def rowTree53 : Cache := row 48266347903 3 [] rowTree106 rowTree107
private def rowTree26 : Cache := row 37332942847 4 [] rowTree52 rowTree53
private def rowTree216 : Cache := (row 58024146871 1 [] (row 56632643071 7 [] (row 56197348489 11 [9] (row 56190441721 4 [] (row 56025551761 3 [] (leaf 55847523829 2 []) .nil) (row 56196172789 7 [5] (leaf 56190468391 3 []) .nil)) (row 56504090623 8 [] (row 56503982851 9 [] (leaf 56495300611 4 []) .nil) (leaf 56629477381 11 []))) (row 56897879551 12 [9] (row 56891427553 2 [] (row 56882416411 2 [1] (leaf 56882323651 1 []) .nil) (leaf 56891506423 6 [])) (row 58024036351 5 [] (row 58023758833 2 [] (leaf 58017909139 2 []) .nil) (leaf 58024071607 5 [])))) (row 58324813061 1 [] (row 58244376191 4 [2] (row 58135083007 11 [] (row 58109737837 9 [] (leaf 58101709207 7 []) .nil) (leaf 58137434623 7 [3])) (row 58316147401 4 [] (row 58279802653 2 [] (leaf 58251375869 4 []) .nil) (leaf 58316212571 7 []))) (row 58562361271 1 [1] (row 58556009881 3 [] (row 58474921793 8 [] (leaf 58473556657 2 []) .nil) (leaf 58560118711 7 [7])) (row 58595308801 8 [1] (row 58566848143 3 [] (leaf 58562510263 4 []) .nil) (leaf 58595998213 7 [])))))
private def wsTree216 : List (List Nat) := [[149],[7,3,103,3,18367,3,7],[20143,3,11,3,7,3,79,3,3,7],[19,3,7,3],[7,3,2069],[17,3],[4493,3,7,3,3,151],[241,3,7],[5,3,7,3,5,3,13,3],[36013,3,7,3,113,3,11,3,7],[37,3,7,3],[19,3,7,3,29,3,223,3,7,3,353],[19,3,11,3,7,3,13,3,3,7,3],[5,3],[3],[3259],[5,3,1487,3,5,3],[11,3,7,3,3307],[5,3],[29,3],[67,3,5,3,173],[3],[3,3,5],[167,3,5,3,18773,3,5,3,7,3,5],[7,3,5,3,29,3,5,3,13],[79,3,5,3,67,3,5],[5,3,3,5,3,14173],[11,3,7,3],[5,3],[3,5,3,457],[3,29,3,5,3,7,3],[],[11,3,13],[3,26879,3,17,3,7,3,47],[19,3],[11,3,1809163,3,502217,3],[3,7,3,23,3,79,3],[5,3,997],[5,3,17,3],[5,3,37,3,5,3,7]]
private def rowTree217 : Cache := (row 64100139007 5 [] (row 62964244351 2 [] (row 61394051857 3 [] (row 58773813897 8 [8] (row 58770228367 7 [] (leaf 58634270413 6 []) .nil) (row 58777796023 8 [] (leaf 58777348169 2 []) .nil)) (row 61568994763 1 [] (row 61544950741 5 [] (leaf 61541016013 2 []) .nil) (leaf 61574119423 5 []))) (row 63508987693 3 [] (row 63475400057 2 [] (row 63019571837 1 [] (leaf 63012770131 2 [1]) .nil) (leaf 63500811443 3 [])) (row 64098514231 5 [] (row 64096681351 11 [1,9] (leaf 64084945531 8 [3]) .nil) (leaf 64100138797 2 [])))) (row 64953253507 8 [] (row 64597950253 11 [] (row 64439970523 3 [] (row 64395670531 2 [] (leaf 64384513471 1 []) .nil) (leaf 64449978367 5 [])) (row 64945077247 7 [] (row 64891874521 8 [] (leaf 64604356213 4 [3]) .nil) (leaf 64952756383 2 []))) (row 65456193697 3 [] (row 65452707937 3 [1] (row 65452693507 3 [1] (leaf 64986537667 5 []) .nil) (leaf 65452709887 8 [])) (row 65459987497 6 [] (row 65459872033 4 [] (leaf 65456455807 3 []) .nil) (leaf 65464179817 8 [])))))
private def wsTree217 : List (List Nat) := [[23,3,5,3,7],[317,3],[11,3,5],[139,15149,5,88259,19,7,5],[7,3,5,3,43,3,5],[5,3,149,3,5,3],[5,3,173,3,5,3,17,3],[3,5],[5],[23,3,7,3,11],[5,3],[5,3,17,3,5],[5,3,19],[3,11],[3],[3],[3,11,3],[37,3,41,3,13],[3,38528323,3,11,3,19,3,3,41],[6899,3,3,191,3,47,3],[67,3],[1637,3,5,3,7,3,5,3],[5,3,13,3,5,3,7,3,5,3,433],[5,3,6421],[41,3],[2857],[887,3,5,3,197],[11,3,5,3,13,3,5],[37,3,251,3,17,3,13,3],[5,3,3],[5,3],[109,3,5],[3,5],[3,5],[61,3,5,3,7],[20051,3,5,3,41,3,5,3],[59,3,5,3,7,3],[5,3,449,3],[11,3,5],[182603,3,5,3,31,3,5,3]]
private def rowTree108 : Cache := row 58627107073 5 [] rowTree216 rowTree217
private def rowTree218 : Cache := (row 74087286673 8 [] (row 68718821377 20 [9] (row 65497733923 1 [] (row 65490247681 12 [] (row 65489881087 4 [] (leaf 65489756221 6 []) .nil) (row 65497620481 4 [] (leaf 65490255871 6 []) .nil)) (row 68706353251 10 [] (row 68182084489 7 [] (leaf 66545588299 9 []) .nil) (leaf 68710170691 7 []))) (row 73398207121 4 [] (row 73060801817 10 [] (row 72406260613 3 [] (leaf 68718952447 22 []) .nil) (leaf 73396095181 1 [])) (row 73964600419 1 [] (row 73403187523 2 [] (leaf 73403048501 2 []) .nil) (leaf 74078516251 2 [])))) (row 74708800291 1 [] (row 74700377533 1 [] (row 74670667873 8 [3] (row 74670527401 1 [1] (leaf 74125269961 5 [5]) .nil) (leaf 74695262683 2 [])) (row 74708795899 9 [] (row 74708793343 10 [] (leaf 74700938113 3 []) .nil) (leaf 74708800279 3 []))) (row 76405568521 5 [1] (row 75966523393 4 [3] (row 75373593727 6 [] (leaf 74708932993 4 []) .nil) (leaf 76107014273 1 [])) (row 76411456481 3 [] (row 76411181569 9 [] (leaf 76407330847 2 []) .nil) (leaf 77003346911 4 [])))))
private def wsTree218 : List (List Nat) := [[5,3,7,3,5,3,131,3],[89,3,5,3,13,3,5,3,3,5,3,43,3,5,3,11,3,5,3],[5],[4409,3,47,3,15731,3,33647,3,149,3,163,3],[13,3,5,3],[307,3,7,3,11,3],[13,3,11,3],[277,3,11,3,19,3],[7,3,43,3,443867,3,7,3,401,3],[569,3,7,3,180751,3,39503],[17,3,7,3,19,3,29,3,7],[17,3,7,3,6337,3,11],[4799,3,7,3],[3,11,3,29,3,1128451,3,13,3,107],[5,3,7],[31,3,5,3,26627,3,5,3,11,3,5,3,53,3,5,3,59,3,5,3,31,3],[151],[11],[5,3],[3,883],[179,3],[9473],[5],[5,3,3,5,3,7,3],[],[11,3,7,3],[5,3],[101,3,17,3,31,3,667123,3,113],[5,3,59,3,5,3,11,3,5,3],[5,3,13463],[17,3,7],[3,11,3,7],[5,3,3],[170927,3,5,3,17,3],[5,3,1283,3],[3],[3,19,3],[176467,3,1051,3,7,3,11,3,13],[499,3],[3,13,3,5]]
private def rowTree219 : Cache := (row 80250838081 7 [] (row 77765978611 7 [1] (row 77043638527 3 [] (row 77013041717 8 [] (row 77012924927 5 [] (leaf 77007462401 1 []) .nil) (row 77043589537 14 [] (leaf 77035806203 10 []) .nil)) (row 77752301833 6 [] (row 77057601519 2 [] (leaf 77052289759 7 [5]) .nil) (leaf 77752969081 4 []))) (row 78382479361 7 [] (row 78372612163 9 [] (row 78368798407 6 [5] (leaf 77766541183 6 []) .nil) (leaf 78372986953 6 [3])) (row 78826063291 4 [] (row 78822880441 1 [] (leaf 78382534039 8 [7]) .nil) (leaf 79456894939 5 [3])))) (row 84021242551 2 [] (row 80328471463 4 [] (row 80328348403 3 [] (row 80328340867 3 [] (leaf 80328335743 5 []) .nil) (leaf 80328348487 1 [1])) (row 80666510107 7 [] (row 80343869791 5 [5] (leaf 80343045283 7 []) .nil) (leaf 80962263903 1 []))) (row 84280726951 5 [] (row 84226925983 4 [] (row 84226269649 3 [] (leaf 84021645139 4 [3]) .nil) (leaf 84247990291 1 [])) (row 84615908071 2 [] (row 84294295937 2 [2] (leaf 84284776601 3 []) .nil) (leaf 84671194291 6 [3])))))
private def wsTree219 : List (List Nat) := [[211,3,7,3,13,3,73],[3,61,3,29,3,13913],[19,3,5],[3,21803,3,59,3,29,3,179],[3,19,3,39233,3],[3],[167,3,5,3,173,3,5,3,11,3,5,3,227,3],[3,9439,3,17,3,23,3,11,3,29],[5,3,131,3,5,3],[67,5],[7,3,17,3,3,7],[7,3,11,3],[7,3,66499,3,11,3,7],[5,3,53,3,5,3,167,3,5],[7,3,5,3,3],[5,3,29,3,5,3],[5,3,3,5,3],[79,3,541,3],[7],[3571,3,11,3,29,3,3],[198571,3,3,7],[15937,3],[5,3,113,3],[5,3,17],[29,3,5],[5,3,11,3,5],[],[121369,3,5,3,197,3,5],[403103,3,181,3],[5,3,89,3,5,3,7],[5],[10301,3,7,3,6163],[5,3,13,3],[7,3,15467],[55001,3,3],[479],[191,3],[3],[3,11,3],[23,3,3,1297,3]]
private def rowTree109 : Cache := row 77004334591 5 [3] rowTree218 rowTree219
private def rowTree54 : Cache := row 65488065283 1 [] rowTree108 rowTree109
private def rowTree220 : Cache := (row 96130631299 5 [] (row 87136246969 4 [] (row 84959565037 3 [] (row 84727904761 1 [1] (row 84727642861 2 [] (leaf 84683209381 2 [1]) .nil) (row 84944216073 2 [] (leaf 84911618047 5 []) .nil)) (row 85115075459 1 [] (row 85089196063 8 [3] (leaf 84959772607 7 []) .nil) (leaf 86809535633 1 []))) (row 87833468253 4 [4] (row 87833063023 3 [] (row 87192061963 1 [] (leaf 87152139671 3 []) .nil) (leaf 87833468201 5 [2])) (row 96092455897 4 [] (row 95835263371 3 [] (leaf 95796370181 6 []) .nil) (leaf 96092456023 5 [])))) (row 97114896829 2 [] (row 96292103491 1 [] (row 96144982253 2 [2] (row 96133262891 3 [2] (leaf 96130637431 2 [1]) .nil) (leaf 96148234519 2 [1])) (row 96957176671 3 [] (row 96922183807 4 [] (leaf 96841951483 5 []) .nil) (leaf 97106309851 1 []))) (row 97429854289 1 [] (row 97159390897 11 [] (row 97159390771 1 [] (leaf 97114904449 2 []) .nil) (leaf 97422944033 6 [])) (row 97685601731 3 [] (row 97479124481 2 [] (leaf 97474668097 5 [1]) .nil) (leaf 97735659011 6 [2])))))
private def wsTree220 : List (List Nat) := [[61,3,41,3,11],[19,3,13,3],[7,3,5],[],[643,3],[3],[5,107],[7,3,5,3,529259],[3],[5,3,3,5,3,7,3],[11,3,5,3,31,3,5],[3],[5,11,157],[5,3,43],[5],[3,7,3],[3,3,5,3],[7,3,5,3],[619,3,7],[3,6967,3,5,3,7],[5,3,13,3,5],[79,3],[359],[3],[3,3],[3],[3],[401,3,131],[13,3,5,3],[5,3,79,3,5],[231589],[907],[2609,3,5,3,7,3,5,3,283,3,5],[73],[241,3],[3,7,3,103,3,13],[3,11,3],[3,757],[3,5,3,7],[3,3,5,3,116903]]
private def rowTree221 : Cache := (row 102260891713 5 [] (row 101878562689 4 [] (row 98190457259 1 [] (row 97871202523 2 [] (row 97870924933 12 [] (leaf 97870427041 6 []) .nil) (row 98169077663 2 [] (leaf 97941317923 1 []) .nil)) (row 98244012551 7 [] (row 98229108787 13 [5] (leaf 98190557183 6 []) .nil) (leaf 101740431647 4 []))) (row 102127125343 5 [3] (row 101938900897 5 [1] (row 101927958577 1 [] (leaf 101890270057 3 []) .nil) (leaf 101940791419 3 [])) (row 102259180931 6 [] (row 102189303457 10 [] (leaf 102176439331 2 []) .nil) (leaf 102260314691 7 [6])))) (row 102680803327 11 [] (row 102670779733 4 [] (row 102273616111 9 [] (row 102273189377 4 [4] (leaf 102273100889 10 []) .nil) (leaf 102665738827 9 [])) (row 102680748031 9 [] (row 102679948351 2 [] (leaf 102671269369 5 []) .nil) (leaf 102680795137 6 []))) (row 102730016707 5 [] (row 102693137143 3 [3] (row 102683773891 6 [] (leaf 102683608171 11 []) .nil) (leaf 102693339103 21 [11])) (row 102742885381 10 [] (row 102741573631 11 [] (leaf 102731128831 7 []) .nil) (leaf 102742950529 6 [3])))))
private def wsTree221 : List (List Nat) := [[5,3,7,3,5],[13,3,7,3],[3],[5,3],[5,3,67,3,5,3,503,3,5,3,13,3],[47,3,8513,3,7,3],[3,59],[5],[3,11,3,5,3,73,3],[127,3,5,3,3,5,3,5705201,3,5,3,11],[3,19,3,1013,3,29],[3,13,3,521],[5,3,3,5],[3,5,3,6581],[7],[263,3,5],[19,3,139],[3,19,3,5,3,4561],[13,3,5,3,11,3,5,3,73,3],[43,3],[3,179,3,5,3,3],[7,3,5,3,13,3,5,3,17,3,5],[5,3,137,3],[101,3,11,3,7,3,369079,3,59],[3,7,3],[3,5,3,773,3,5,3,149,3,5],[71,3,5,3,17,3,5,3,7],[16189,3,7,3,29,3,103,3,7],[2029,3],[7,3,79,3,17],[7,3,5,3,13,3],[23,3,5,3,11],[5,3],[11,3,157,3,19,3],[7,3,31,3,1013,3,7,3,3499,3,337],[5,3,41,3,5,3,17,3,5,3,3,5,3,17,3,5,3,113,3,5],[311,3,193153,3,164173,3,13,3,3329,3],[7,3,103,3,89,3,7,3,13,3,19],[205063,3,239,3,7,3,13],[92809,3,3,7,3]]
private def rowTree110 : Cache := row 97867593727 5 [] rowTree220 rowTree221
private def rowTree222 : Cache := (row 107955442249 7 [] (row 103065911321 1 [] (row 103057432741 4 [] (row 102809436931 2 [] (row 102797083009 2 [] (leaf 102743670781 13 [7]) .nil) (row 103057326241 3 [1] (leaf 102809534977 8 []) .nil)) (row 103060029497 2 [] (row 103058112511 17 [3,11,15] (leaf 103057457311 6 [3]) .nil) (leaf 103062235169 11 []))) (row 107713907131 2 [] (row 107071352659 9 [] (row 103078920187 5 [1] (leaf 103078297601 2 []) .nil) (leaf 107126257813 2 [])) (row 107914460551 3 [] (row 107914396801 2 [] (leaf 107900876371 6 []) .nil) (leaf 107946547321 4 [])))) (row 112372087423 7 [] (row 110550658237 3 [1] (row 107969773507 2 [] (row 107969759431 4 [] (leaf 107968416091 6 [3]) .nil) (leaf 108389916169 12 [5,7])) (row 111181607107 1 [] (row 111175449533 1 [] (leaf 111165289861 3 []) .nil) (leaf 112051196951 4 []))) (row 113007857929 8 [] (row 112894083583 4 [] (row 112393879987 6 [5] (leaf 112380883231 3 []) .nil) (leaf 112927218773 5 [4])) (row 113278896487 11 [] (row 113278896277 7 [] (leaf 113011324927 6 []) .nil) (leaf 113765560417 3 [1])))))
private def wsTree222 : List (List Nat) := [[7,3,13,3,61,3,7],[3],[7,3,577,3],[188677,3],[157,3],[1861,3,24517,3,13,3,3,714551,3,1321,3,137],[3,1777],[11,3,5,3,7,3,5,3],[3,127],[7,3,3,83,3,7,3,11,3,3,7,3,3,29],[7,3,3,7603,3],[3,5,3,1217,3,5,3,41,3,5,3],[11,3],[174599,3,11,3,13,3,307,3,131],[3,5,3,71],[3,47293],[5,3],[83,3,11],[19213,3],[156419,3,7,3,4597,3],[7,3,449,3],[5,3,7,3,5,3,127],[3,5],[293,3],[11,3,269,3],[7,3,3,17,3],[293,3,11,3,3,3,19,3,13,3],[7],[3],[19,3,73],[3,347,3,5],[37,3,7,3,11,3,149,3],[5,3,7,3],[7,3,5,3,3],[97,3,7],[3,89,3,3],[19,3,5,3,442069,3,5,3,7,3,5],[61,3,5,3,7013,3,5],[7,3,5,3,89,3],[3,5]]
private def rowTree223 : Cache := (row 117190617601 7 [] (row 116481751943 2 [] (row 116196359047 6 [1] (row 116047028033 3 [] (row 116042260673 6 [] (leaf 113816633291 7 []) .nil) (leaf 116048071561 1 [])) (row 116270153767 6 [] (row 116205226441 1 [] (leaf 116203251547 8 []) .nil) (leaf 116274275911 5 []))) (row 116946890227 2 [1] (row 116643692163 4 [] (row 116643085249 5 [3] (leaf 116632443391 5 [1]) .nil) (leaf 116928429811 11 [9])) (row 117124553839 2 [] (row 117122044801 1 [] (leaf 116961613969 1 []) .nil) (leaf 117165153403 2 [])))) (row 126023691691 5 [1] (row 122177128807 3 [] (row 117550659511 5 [] (row 117540794729 2 [] (leaf 117536451433 21 []) .nil) (leaf 119352342283 4 [])) (row 125226994093 1 [] (row 123952530853 1 [] (leaf 122786964403 2 []) .nil) (leaf 125227162381 1 []))) (row 126950860717 3 [] (row 126922110493 1 [] (row 126031080907 4 [] (leaf 126030790153 1 []) .nil) (leaf 126922156093 1 [])) (row 127218444961 5 [5] (row 127024845757 4 [] (leaf 127016173813 3 []) .nil) (leaf 128184628567 3 [])))))
private def wsTree223 : List (List Nat) := [[23,3,7,3,19,3,31],[3,431],[3,5,3,11,3],[3,83,3],[3,2673523,3,11,3,43],[3,13,3,5,3,19,3],[37],[31,3,5,3,52817,3],[19],[971,3,5,3,313,3,5,3],[1013,3,17,3,19],[3],[5,73,124759,11],[43,3,3,113],[3,613,3,7],[7,3,33073,3,13,3,7,3,3,11],[13,3],[83],[7],[5,3],[3,11,3,7],[17293,3,5],[59,3,389,3,11],[3,5],[5,3,41,3,5,3,19,3,5,3,7,3,5,3,14969,3,5,3,26369039,3,5],[5,3,13,3],[5],[5],[5,3],[71711],[41,3,5],[5],[7,3,5,3],[5],[5],[19,3,17,3],[7753,3,5,3],[5,3,19],[11,3,5]]
private def rowTree111 : Cache := row 113777989417 3 [] rowTree222 rowTree223
private def rowTree55 : Cache := row 102743670751 18 [11] rowTree110 rowTree111
private def rowTree27 : Cache := row 84681482401 3 [1] rowTree54 rowTree55
private def rowTree13 : Cache := row 55815108763 1 [] rowTree26 rowTree27
private def rowTree6 : Cache := row 25435235261 1 [] rowTree12 rowTree13
private def rowTree224 : Cache := (row 130979512381 2 [] (row 129890154367 3 [] (row 129180129733 1 [] (row 128876354449 3 [] (row 128200203721 2 [] (leaf 128193363757 7 []) .nil) (row 128889749503 3 [] (leaf 128889749083 2 []) .nil)) (row 129209728951 7 [7] (row 129193463383 3 [] (leaf 129180129943 3 []) .nil) (leaf 129882704803 2 []))) (row 130928392801 2 [] (row 130904524063 5 [] (row 129973075207 9 [5] (leaf 129972836701 2 []) .nil) (leaf 130913411071 7 [7])) (row 130971517111 6 [] (row 130929393631 9 [1] (leaf 130928619649 15 []) .nil) (leaf 130972499971 3 [])))) (row 136364134561 9 [9] (row 130996127683 3 [] (row 130980487171 5 [3] (row 130979762047 5 [1] (leaf 130979749921 2 []) .nil) (leaf 130991277601 5 [])) (row 136347525247 5 [1] (row 130996502467 6 [] (leaf 130996485247 11 [1,5,9]) .nil) (leaf 136348565503 10 []))) (row 137422045183 12 [3] (row 137421389857 11 [1] (row 137420996737 10 [] (leaf 137412739231 10 [1,5]) .nil) (leaf 137421905953 20 [])) (row 144862402159 2 [] (row 137437872127 11 [] (leaf 137437511683 5 [3]) .nil) (leaf 145659210187 6 [])))))
private def wsTree224 : List (List Nat) := [[7,3],[11,3,5],[5],[271,3,11],[487,3],[7,3,5,3,169913,3,5],[5,3,74149],[5,3],[11,3,163,3,7,3],[5,3,223],[5,3,11],[5,3],[1237,3],[5,3,457,3,5],[3823,3,5,3,3,5,3,720257],[3217,3],[17,3,349,3,7,3],[11,3,7,3,241,3],[3,7,3,23,3,17,3,7],[19,3,113,3,7,3,991,3,29,3,7,3,397,3,1229329],[37,3,829],[7,3,13,3,145177,3,7,3],[5,3,7],[11,3,3,7],[3,5,3,113],[13,3],[2952881,3,89,3,7],[3,5,3,11],[11,3,5,3,79,3],[3,5,3,3,5,3,3,5],[5,3,11,3,5,3,17,3,5,3],[5,3,3,5,3,23,3,5,3,62903,3],[3,5,3,13,3,5,3,43,3,5],[4507,3,5,3,13,3,5,3,11,3],[3,211,3,3,3602747,3,9157,3],[5,3,61,3,5,3,43,3,5,3,122869,3,5,3,5209,3,5,3,11,3],[13,3],[11,3,5,3,31,3,5,3,29,3,5],[5,3,3,5],[17,3,5,3,701,3]]
private def rowTree225 : Cache := (row 152822717891 6 [] (row 149417584279 7 [7] (row 148250530651 2 [1] (row 147921440503 4 [] (row 146806390723 1 [] (leaf 146121603443 5 []) .nil) (row 148242563011 1 [] (leaf 148242544531 2 []) .nil)) (row 149390522011 8 [] (row 149340741559 5 [] (leaf 149330632081 2 []) .nil) (leaf 149394854473 2 []))) (row 151934205823 8 [7] (row 151915079713 5 [] (row 150640816201 6 [] (leaf 149417885623 1 []) .nil) (leaf 151933306381 1 [])) (row 152814710647 7 [] (row 152811137041 5 [1,5] (leaf 152809386731 3 []) .nil) (leaf 152822522903 4 [])))) (row 155504685571 7 [3,5] (row 153998437673 1 [] (row 153312528827 2 [2] (row 153309685601 4 [] (leaf 153260079157 5 [1,5]) .nil) (leaf 153998157763 2 [])) (row 154090420741 6 [5] (row 154087282191 1 [1] (leaf 154087270913 2 []) .nil) (leaf 154115201507 4 []))) (row 155533180927 8 [] (row 155524923391 14 [] (row 155523736831 3 [] (leaf 155520263131 8 []) .nil) (leaf 155531957221 5 [5])) (row 155541272737 10 [] (row 155541263593 2 [] (leaf 155539472383 6 []) .nil) (leaf 156736405723 5 [])))))
private def wsTree225 : List (List Nat) := [[3,23,3,5,3,13],[31,3,11,3,17,3],[3],[5,3,13,3],[5],[3,13,3,7,3],[7],[7,3],[137,3,31,3,107,3,197,3],[151,3,4703,3,7],[13,3],[5,3],[5,3,7,3,5,3,3],[5,3,149,3,5],[293,3,7,3,86117,3],[5],[17],[7,3,5,3,246539,3,5],[3,89,3],[3,17,3],[3,17,3,139],[7,3,3,3,7],[3],[3],[3,7,3,5],[3,5,3],[5,3],[17,3,4507,3,3],[],[3,7],[3,11,3,1093],[13,3,5,3,1151,3,5,3],[43,3,223,3,131,3,13,3,11,3,19,3,1979,3],[59,3,7],[1129,3,53,3,7,3,1818703,3],[7,3,37,3],[7,3,5,3,29,3,5,3,41,3],[5,3],[5,3,7,3,5,3],[5,3,11,3,5]]
private def rowTree112 : Cache := row 145997782657 1 [] rowTree224 rowTree225
private def rowTree226 : Cache := (row 168590615513 2 [2] (row 161319189727 2 [] (row 157672275931 1 [] (row 156764809219 11 [] (row 156749220769 8 [] (leaf 156745973833 2 []) .nil) (row 156766306231 10 [1] (leaf 156765857719 10 []) .nil)) (row 160686094381 4 [] (row 160081272733 2 [] (leaf 158913486847 5 []) .nil) (leaf 160688552953 1 []))) (row 168040206853 1 [] (row 167971912967 6 [] (row 167971865023 8 [3] (leaf 161923351087 3 []) .nil) (leaf 168040154791 8 [])) (row 168570357107 5 [] (row 168557819897 6 [] (leaf 168452512171 1 []) .nil) (leaf 168588625553 4 [4])))) (row 169919427583 3 [3] (row 169366196767 5 [] (row 169262808877 5 [1] (row 169247332027 3 [] (leaf 168592045467 3 [2]) .nil) (leaf 169267896697 1 [])) (row 169898037037 2 [] (row 169835423509 6 [] (leaf 169484574211 1 []) .nil) (leaf 169918300633 2 []))) (row 174304367443 2 [] (row 171944025829 1 [] (row 170137995301 2 [] (leaf 169919541871 6 []) .nil) (leaf 174295131851 1 [])) (row 191670861157 8 [] (row 191592908543 5 [4] (leaf 183274577407 3 []) .nil) (leaf 192142674901 2 [])))))
private def wsTree226 : List (List Nat) := [[3],[13,3],[12923],[7,3,11,3,719,3,7,3,79,3,3329],[79,3,7,3,13,3,23,3],[5,3],[3,11,3,241,3,199,3,463,3],[7949,3,491,3,7,3,19,3,409,3],[13,3,7,3],[5,3],[29,3,5,3,13],[5],[5],[3,17,3,117959,3,245639],[5,3,3,5,3,7,3],[41,3,5],[103,3,127,3,2791,3,3913181,3],[3,19,3,11,3],[3,731741,3,277,3,11],[31],[3,13,3],[5,3],[23,3,5,3,19],[3,5,3,59],[7,3,5],[157,5],[7],[23,3],[2543,3,47,3,13,3],[233551],[5,3],[5,3],[17],[23,3],[47,3,17,3,7,3],[3],[11,3,5,3,489431,3,5,3],[3,11,3,3],[17,3,5],[23,3]]
private def rowTree227 : Cache := (row 195750742177 11 [] (row 194919969697 3 [] (row 193843341667 1 [] (row 193050643771 3 [] (row 192574103929 3 [] (leaf 192276195623 1 []) .nil) (row 193781752019 2 [] (leaf 193065376213 1 []) .nil)) (row 194703760871 1 [] (row 194687445769 2 [] (leaf 194161583881 1 []) .nil) (leaf 194913701623 3 []))) (row 195730889017 5 [1,5] (row 195471317831 3 [] (row 195417380443 2 [] (leaf 194949336193 5 []) .nil) (leaf 195471318403 8 [])) (row 195736138777 3 [] (row 195735191551 9 [] (leaf 195733698211 6 []) .nil) (leaf 195742295521 2 [])))) (row 203780533993 1 [] (row 196493854721 4 [2] (row 196362123361 7 [1,5] (row 196345074007 9 [] (leaf 195759177667 5 []) .nil) (leaf 196454752261 8 [7])) (row 203481841663 7 [] (row 203481551857 8 [] (leaf 203455936531 8 []) .nil) (leaf 203763363871 5 []))) (row 204388638721 1 [] (row 203881388401 1 [] (row 203877801793 5 [] (leaf 203856889339 2 []) .nil) (leaf 204378412003 1 [])) (row 204546183683 5 [] (row 204522555647 3 [] (leaf 204505941889 9 []) .nil) (leaf 205083068513 7 [4])))))
private def wsTree227 : List (List Nat) := [[7,3,5,3,23,3,5,3,137,3,5],[19,3,5],[31],[149,3,11],[7,3,29],[3],[3,5],[5],[3],[467,3],[71],[5,3,659],[3,5,3],[3,13,3],[5,3],[5,3,11,3,5],[5,3,181,3,5,3,7,3],[7,3,5],[7,3,31,3,41,3,7,3,109],[79,3,11,3,7,3],[61,3],[5],[3,3,5],[3,17,3,3,11],[19,3,5,3,29,3,5,3,89],[7,3,5,3,37],[67,3,73,3,174527,3,3],[5,3,41,3,5,3,9041],[281,3,5,3,23,3,5,3],[17,3,7,3,29,3,347,3],[7,3,103,3,19],[13],[19],[5,3,7,3,5],[71,3],[5],[3,7,3,17,3],[3,11,3],[7,3,11,3,6421,3,7,3,45626747],[3,31,3,3,7,3]]
private def rowTree113 : Cache := row 192275981251 5 [3] rowTree226 rowTree227
private def rowTree56 : Cache := row 156745971841 3 [] rowTree112 rowTree113
private def rowTree228 : Cache := (row 206132215841 2 [2] (row 205487273983 8 [] (row 205449715711 6 [1] (row 205343261731 4 [1] (row 205343132131 1 [] (leaf 205342440811 10 []) .nil) (row 205368203137 1 [1] (leaf 205367803903 10 []) .nil)) (row 205481530561 11 [] (row 205461013249 6 [] (leaf 205458055681 1 []) .nil) (leaf 205485705091 8 []))) (row 206099705857 8 [] (row 205621428223 14 [] (row 205619859457 9 [] (leaf 205594067971 7 [3]) .nil) (leaf 206087127041 6 [2])) (row 206123172097 12 [] (row 206119764041 7 [] (leaf 206116487167 14 [9]) .nil) (leaf 206123247881 2 [])))) (row 215939135053 5 [] (row 206158430111 8 [] (row 206157840373 5 [3] (row 206157807103 9 [] (leaf 206156853887 7 []) .nil) (leaf 206158036927 10 [9])) (row 215814662143 6 [] (row 215801752531 2 [1] (leaf 214138709671 4 []) .nil) (leaf 215939122393 3 []))) (row 222235151527 6 [] (row 218898063619 7 [] (row 218873161753 6 [] (leaf 215939518651 2 []) .nil) (leaf 222076892767 8 [])) (row 223535976193 3 [] (row 223390082413 2 [] (leaf 222901304539 1 []) .nil) (leaf 224761230817 5 [])))))
private def wsTree228 : List (List Nat) := [[3],[5,3,17,3,5,3,37,3],[3,41,3,7,3],[3,59,3],[7],[7,3,101,3,37,3,7,3,11,3],[],[5,3,607,3,5,3,17,3,5,3],[17,3,103,3,11,3,20809,3,13,3,523],[107,3,925087,3,7,3],[7],[137573,3,11,3,7,3,17,3],[59,3,5,3,337,3,5,3],[5,3,7,3,5,3,19,3,5,3,31,3,5,3],[107,3,5,3,19,3,5,3,167],[11,3,3,397,3,13],[3,3,5,3,757],[191,3,5,3,13,3,5,3,37,3,5,3],[3,7,3,5,3,1007519,3],[751,3,5,3,129229,3,5,3,3,5,3,19,3],[3,344621],[5,3,13,3,5],[3,13,3,5,3,13649,3,5],[5,3,3,5],[5,3,449,3,5,3,947,3,5],[3,13,3,15541,3,157,3],[4903,3,5,3,13,3,5,3,3],[5,3,23,3,5,3],[3],[17,3,11,3],[5,3,7],[7,3,5,3,677,3],[7,3,593,3,17,3,7],[5,3,7,3,5,3],[17,3],[29,3,5,3,7,3,5,3],[5,3,67],[5,3],[7],[7,3,5,3,467]]
private def rowTree229 : Cache := (row 232438655191 3 [] (row 226559393791 15 [] (row 225988449289 1 [1] (row 225813519797 3 [] (row 225788166151 4 [] (leaf 224789528449 8 []) .nil) (row 225854451007 3 [] (leaf 225853098077 3 []) .nil)) (row 226557735373 9 [] (row 226557665281 5 [] (leaf 226020926167 6 [1]) .nil) (leaf 226557735583 6 [3]))) (row 227632818943 10 [7] (row 227557118167 8 [1] (row 227530596547 2 [] (leaf 227529774151 7 [7]) .nil) (leaf 227616041761 2 [])) (row 232392717967 2 [] (row 232096288111 3 [] (leaf 232067813359 1 []) .nil) (leaf 232392718093 10 [])))) (row 233299770943 8 [] (row 233077107643 3 [3] (row 232981232903 1 [] (row 232540330501 3 [] (leaf 232438951351 8 []) .nil) (leaf 233006170039 4 [1])) (row 233274380161 8 [5] (row 233264849407 5 [] (leaf 233120989111 1 []) .nil) (leaf 233299623549 3 []))) (row 234383998903 1 [] (row 234269179831 2 [] (row 234268733071 10 [] (leaf 233897903423 5 [4]) .nil) (leaf 234354122113 3 [])) (row 235099824493 5 [3] (row 235086015361 5 [] (leaf 234535372801 8 []) .nil) (leaf 235109464321 1 [])))))
private def wsTree229 : List (List Nat) := [[11,3,7],[6917,3,324073,3,29,3,23,3,41,3,619,3,23789,3,6077039],[],[3,167,3],[211,3,47,3],[179,3,13,3,365471,3,31,3],[41,3,5],[3,1409659,3],[5,3,131,3,5,3,7,3,5],[43,3,71,3,389],[3,5,3,593,3],[5,3,3,5,3],[5,3,127,3,5,3,3,5,3],[3,5,3,2607659,3,5,3],[13,3],[103,3,7,3,205417,3],[2879,3],[7,3],[11,3,41],[7],[5,3,89,3,5,3,7,3,5,3],[5,3,7,3,5,3,11,3],[5,3],[3],[11,3,179],[409,3,41,3,158129,3,1619,3],[3,19,3],[7,3,193,3,3,7,3],[31,3,5,3,7],[53],[1019,5,13],[5],[359,3],[19,3,907,3,7,3,193,3,67,3],[3,7,3,3],[5,3,17],[5,3,3,5],[101,3,7,3,11],[19,3,31,3,7,3,1367,3],[7]]
private def rowTree114 : Cache := row 224783565703 6 [] rowTree228 rowTree229
private def rowTree230 : Cache := (row 259902332077 4 [] (row 257516366857 3 [] (row 250452504223 2 [] (row 241999530321 2 [] (row 235123963903 8 [] (leaf 235111180289 6 []) .nil) (row 246305999743 1 [] (leaf 245506003507 1 []) .nil)) (row 253902709301 2 [2] (row 252047383381 4 [] (leaf 250454042413 3 []) .nil) (leaf 254407520827 2 []))) (row 259394882911 3 [1] (row 258417580033 9 [] (row 258417486463 5 [] (leaf 257802305503 8 []) .nil) (leaf 258418949749 4 [3])) (row 259811975041 1 [1] (row 259780259839 1 [] (leaf 259615912373 4 []) .nil) (leaf 259812272221 5 [])))) (row 261856989571 1 [] (row 261808024483 3 [] (row 259946184577 2 [] (row 259945660321 8 [] (leaf 259928896219 1 []) .nil) (leaf 259946184643 14 [])) (row 261840986401 10 [] (row 261825523969 1 [1] (leaf 261810839551 4 []) .nil) (leaf 261841495081 3 []))) (row 261992970493 8 [] (row 261961015297 5 [] (row 261959000131 1 [] (leaf 261858787327 14 []) .nil) (leaf 261991981057 10 [9])) (row 272695050367 4 [] (row 272695042303 7 [3] (leaf 261992970751 13 [13]) .nil) (leaf 272695050493 4 [3])))))
private def wsTree230 : List (List Nat) := [[2683,3,5,3],[41,3,5],[5,3],[37,389],[5,3,75167,3,5,3,79,3],[3,5,3,41,3,5],[5],[11],[3],[4663,3,23,3],[5,3,7],[241,3],[3,156719],[5,3,13999,3,5,3,7,3,5],[5,3,53,3,5],[5,3,7,3,5,3,311,3],[1981277,3,3],[],[41],[3,443,3,15937],[17,3,11,3,89],[19],[5,3,13],[167,3],[7,3,102679,3,29,3,7,3],[12611],[5,3,433,3,5,3,43,3,5,3,13,3,5,3],[13,3,7,3,23431,3,251983,3,7,3],[],[29,3,307,3],[97,3,239],[5,3,47,3,5,3,1607,3],[13,3,5,3,7],[37],[7,3,5,3,773,3,5,3,6763,3,5,3,7,3],[16561,3,5,3,7,3,5,3,3],[542071,3,5,3],[5,3,3,5,3,3943],[11,3,7,3,43,3,31,3,7,3,11,3],[5,3,3]]
private def rowTree231 : Cache := (row 298835732263 10 [] (row 274842517603 7 [] (row 274827034723 10 [] (row 272730423169 12 [] (row 272729643007 10 [] (leaf 272729642881 12 [7]) .nil) (leaf 274825478461 23 [])) (row 274842255427 8 [] (row 274842181897 7 [5] (leaf 274841862403 4 []) .nil) (leaf 274842255487 6 []))) (row 296501061229 1 [] (row 289624000513 2 [] (row 274842779713 8 [] (leaf 274842779647 13 []) .nil) (leaf 296427643801 1 [])) (row 298682679223 2 [] (row 298682677543 7 [] (leaf 298625945521 1 []) .nil) (leaf 298797058243 1 [])))) (row 306520158313 4 [] (row 304229344261 2 [] (row 303867832321 1 [] (row 303829579843 2 [] (leaf 298835762047 5 []) .nil) (leaf 304222989043 1 [])) (row 305645045681 3 [2] (row 305638686649 1 [] (leaf 305622274081 5 [5]) .nil) (leaf 305769944737 8 []))) (row 308017338367 7 [] (row 308012664653 2 [] (row 307996482203 2 [] (leaf 307979572741 3 [1]) .nil) (leaf 308017313797 4 [])) (row 308179075969 1 [] (row 308174458901 1 [] (leaf 308050824513 5 [4]) .nil) (leaf 308208928681 9 [3,7])))))
private def wsTree231 : List (List Nat) := [[5,3,251,3,5,3,24341677,3,5,3],[5,3,24169,3,5,3,349],[5,3,41,3,5,3,23,3,5,3],[11,3,7,3,24023,3,89,3,7,3,11,3],[23,3,5,3,137,3,5,3,223,3],[13,3,988591,3,17,3,3,67,3,23,3],[11,3,23,3,7,3,29,3,2473,3,7,3,15227,3,79,3,7,3,73897,3,11,3,7],[1451,3,5,3,37,3,5,3],[1109,3,5,3,3,5],[5,3,31,3],[13,3,5,3,7,3],[41011],[5,3],[5,3,11,3,5,3,53,3],[13,3,5,3,7,3,5,3,3623821,3,5,3,11],[61],[5,3],[5,3,780721,3,5,3,11],[13],[5],[5,3,13,3],[47,3],[7],[5,3],[7,3,5,3,109],[5],[3,3],[563],[13,3,709,3],[9649,3,5,3,17,3,5,3],[7,3,5,3,13,3,5],[3,233],[3,11],[3,7],[7,3,5,3],[11],[3],[5,11,4053107,5],[23,3,3,19,3,3,773561]]
private def rowTree115 : Cache := row 272696870911 6 [] rowTree230 rowTree231
private def rowTree57 : Cache := row 235110737993 2 [] rowTree114 rowTree115
private def rowTree28 : Cache := row 205323893251 6 [] rowTree56 rowTree57
private def rowTree232 : Cache := (row 324284924573 2 [] (row 313493741641 9 [] (row 311083138999 10 [] (row 311065750003 5 [] (row 311047464319 4 [3] (leaf 311010690271 5 [5]) .nil) (row 311066329087 18 [] (leaf 311065768543 6 []) .nil)) (row 313475201023 6 [] (row 313472811373 4 [] (leaf 313441645441 4 []) .nil) (leaf 313491794179 6 []))) (row 313532612461 9 [1] (row 313496591623 5 [] (row 313496582281 9 [] (leaf 313494331393 10 []) .nil) (leaf 313498161247 10 [])) (row 323905032887 2 [] (row 322684207987 2 [1] (leaf 321353413889 5 []) .nil) (leaf 323905248273 2 [])))) (row 337182369281 4 [] (row 336901327171 3 [1,3] (row 335942866313 1 [] (row 335902498307 1 [] (leaf 335880859987 1 [1]) .nil) (leaf 336741592127 1 [])) (row 337177270783 4 [] (row 337116245891 6 [] (leaf 336920362621 1 []) .nil) (leaf 337182195703 6 []))) (row 338566906591 7 [] (row 338538093973 6 [] (row 338525617753 5 [] (leaf 337697746879 4 []) .nil) (leaf 338566900471 3 [])) (row 339609309301 3 [] (row 338888768377 5 [] (leaf 338731115137 4 []) .nil) (leaf 339668832541 3 [])))))
private def wsTree232 : List (List Nat) := [[3,149],[41,3,53,3,1673377,3,31,3,92927],[11,3,37,3,709,3,263,3,1697,3],[5,3,7,3,5],[7,3,3],[11,3,7,3],[13,3,5,3,23,3,5,3,1104119,3,5,3,13,3,5,3,11,3],[5,3,17,3,5,3],[5,3,67,3,5,3],[5,3,7,3],[547,3,7,3],[7,3,13,3,23,3],[3,233,3,1663,3,23,3,11],[5,3,241,3,5],[15551,3,7,3,47,3,1423,3,7],[5,3,29,3,5,3,17,3,5,3],[19,3,5,3,13,3,5,3,4561,3],[3,7],[3],[3,5,3,7,3],[5,59],[3,7,3,5],[3],[3],[3],[],[3],[5,3,17,3],[3,41,3,5,3,29],[37],[5,3,163,3,5,3],[7,3,897601,3,6091,3,7],[5,3,19,3,5,3],[5,3,7,3,5],[89,3,29,3],[13,3,103],[23,3,47],[41,3,5,3,127],[9157,3,5,3],[919,3,59]]
private def rowTree233 : Cache := (row 391484091331 1 [] (row 384522586681 5 [] (row 348608625077 4 [2] (row 340237876357 1 [] (row 339839090687 5 [] (leaf 339783772193 1 []) .nil) (row 340358207521 4 [] (leaf 340306365697 5 []) .nil)) (row 349971523729 1 [] (row 349437702143 1 [] (leaf 348810368261 1 []) .nil) (leaf 351333383389 1 []))) (row 388412198917 1 [] (row 387828706561 2 [] (row 387566096173 7 [3] (leaf 384579331723 5 []) .nil) (leaf 387876027713 1 [])) (row 390942636043 5 [] (row 389463799783 8 [] (leaf 389406792703 9 []) .nil) (leaf 391461778033 5 [])))) (row 392988221441 7 [] (row 392699073289 8 [] (row 391764547871 1 [] (row 391761201409 6 [] (leaf 391517565847 1 [1]) .nil) (leaf 392698296449 7 [])) (row 392908267681 4 [] (row 392724246721 10 [] (leaf 392722428289 13 [1]) .nil) (leaf 392909479951 3 [1]))) (row 406964128031 3 [] (row 406962579427 3 [] (row 406961811391 3 [1] (leaf 406890411007 3 [1]) .nil) (leaf 406963879423 9 [])) (row 407526735871 10 [7] (row 407514437191 8 [1,5,7] (leaf 407512621363 1 []) .nil) (leaf 407564189569 10 [7])))))
private def wsTree233 : List (List Nat) := [[7],[47,3,547,3,7],[3,3,11],[1483],[3,2161,3,23,3],[3],[13,3,10709,3],[7,3,5,3,1283],[37],[3],[3],[7757],[11],[29,3],[5,3,3,5,3,7],[5,3,6784933,3,5],[3],[5,3,7,3,5],[5,3,41,3,5,3,13,3],[5,3,71,3,5,3,13,3,5],[5,3,11,3,5],[3,13,3,5,3,103,3],[11,3,5183881,3,857,3,23,3],[3],[7,3,41,3,17,3],[],[3,5,3,7,3,5,3],[11,3,39359,3],[233,3,521491,3,7,3,161563,3,307,3],[3,18701,3,7,3,17,3,82243079,3,7,3,821],[3,89],[3,17,3],[727061,3,5],[3,13],[3,5],[5,3,1215649,3,5,3,8527,3,5],[23,3,1549,3,19,3,3,11,3],[3,7,3,3,3],[5],[67,3,71333,3,29,3,3,23,3]]
private def rowTree116 : Cache := row 339776389243 1 [] rowTree232 rowTree233
private def rowTree234 : Cache := (row 410971416577 1 [] (row 410722217023 5 [] (row 409045111169 7 [] (row 408756972031 4 [] (row 408707511523 2 [] (leaf 408555640127 1 []) .nil) (row 409043014403 4 [] (leaf 409009283707 2 []) .nil)) (row 410685460993 7 [3] (row 410169376577 9 [] (leaf 410168594431 6 []) .nil) (leaf 410685740041 5 []))) (row 410738229247 8 [5] (row 410737445827 4 [] (row 410732376217 5 [] (leaf 410723213311 7 []) .nil) (leaf 410737578403 2 [])) (row 410921830531 4 [1,3] (row 410899431421 6 [3] (leaf 410770216471 2 []) .nil) (leaf 410924515327 6 [])))) (row 412313616381 2 [1] (row 412174249987 3 [] (row 411239870369 1 [] (row 411235688737 1 [] (leaf 411191087137 6 []) .nil) (leaf 411239883007 9 [])) (row 412246600193 6 [] (row 412239134939 2 [] (leaf 412232163493 4 []) .nil) (leaf 412249747423 7 []))) (row 430855627261 8 [] (row 428504783197 1 [] (row 412316045311 7 [] (leaf 412315549697 7 []) .nil) (leaf 428504958457 1 [])) (row 449521604173 2 [] (row 431878223053 4 [] (leaf 431656116013 1 []) .nil) (leaf 451626918943 5 [])))))
private def wsTree234 : List (List Nat) := [[13],[5,3,67,3,5],[3,5,3,157,3,5,3],[17,3,13,3],[5,3],[3],[3,7,3,4441],[31,3],[5,3,3,5,3,19],[3,7,3,59,3,13,3,7,3],[19,3,7,3,13,3],[19,3,13,3,6779],[97,3,5,3,3,5,3],[13,3,5,3],[13,3,5,3,7],[23,3,257,3,199,3,31],[5,3],[3,3],[11,3,3,13,3],[371071,3],[7,3,5,3,29,3],[7],[65843,3,5],[3],[277],[11,3,5,3,23,3],[167,3,5,3,7,3,5,3,41],[3,1297,3,71,3,7],[3,5],[5,3,11,3],[5,3,31,3,5,3,11],[13,3,353,3,3881,3,1021,3],[97],[8039,3,47,3,7,3,293],[3,7,3,67,3,13,3],[42839],[5,3],[5,3,1117,3],[5],[5,3,13,3,5]]
private def rowTree235 : Cache := (row 466491808823 1 [] (row 453119049517 9 [1,5] (row 453061746721 2 [] (row 452045176831 22 [] (row 452041852333 10 [] (leaf 452041728001 2 []) .nil) (row 453060280531 1 [] (leaf 453032624761 4 []) .nil)) (row 453117753133 5 [3] (row 453063467041 17 [7] (leaf 453062008831 5 [1]) .nil) (leaf 453117753343 4 []))) (row 455179567741 2 [] (row 455132309503 7 [] (row 455114643241 4 [] (leaf 455114236333 6 []) .nil) (leaf 455149609729 5 [])) (row 466011006191 5 [] (row 464995505251 3 [] (leaf 455232978943 9 []) .nil) (leaf 466268617229 3 [])))) (row 467799375871 4 [] (row 466529773441 3 [] (row 466523598847 4 [] (row 466523580307 1 [] (leaf 466512919231 4 []) .nil) (leaf 466526653051 8 [])) (row 466611580361 4 [] (row 466574760833 1 [] (leaf 466574115871 7 []) .nil) (leaf 466615140223 9 [7]))) (row 468538322359 6 [] (row 468477375973 1 [] (row 468445154689 8 [] (leaf 467846316031 7 [5]) .nil) (leaf 468500074543 1 [])) (row 470244344197 1 [1] (row 469066260511 7 [1] (leaf 469013784959 6 [4]) .nil) (leaf 483998277221 1 [])))))
private def wsTree235 : List (List Nat) := [[3],[3,5,3,3,5,3,7],[31,3],[11,3,229,3,19,3,37,3,397,3,11,3,1871,3,547,3,7854313,3,167,3,11,3],[5,3,7,3,5,3,13,3,5,3],[11,3],[163],[149,3,3463,3],[5,3,3,5],[2381,3,17,3,269,3,3,137,3,17,3,181,3,233,3,43],[3,173,3,37],[5,3,241,3],[10433,3],[5,3,10009,3,5,3,7],[2711,3,63781,3],[5,3,7,3,5,3],[71,3,31,3,113],[3,23,3,5,3],[7,3,151],[5,3,7,3,5,3,16547801,3,5],[3,5,3],[223747,3,601,3],[7,3,103],[13,3,5,3],[449],[37,3,11,3],[7,3,241,3,79,3,7,3],[3,11,3,5],[3],[11,3,1193,3,251,3,13],[5,3,7,3,5,3,3,5],[609283,3,51864601,3,7,3],[5],[11,3,7,3,210809,3,10663,3],[11,3,241,3,3,1217],[5],[],[3,19,3,7,3,439],[3,5,3,3,5],[3]]
private def rowTree117 : Cache := row 451673011711 2 [1] rowTree234 rowTree235
private def rowTree58 : Cache := row 407763943297 4 [] rowTree116 rowTree117
private def rowTree236 : Cache := (row 523681473379 3 [] (row 512773455661 9 [7,9] (row 499339851679 3 [] (row 492612079033 2 [] (row 492612076501 3 [] (leaf 492554588671 4 [3]) .nil) (row 499276992157 3 [] (leaf 494527136017 2 []) .nil)) (row 512679564247 5 [] (row 508064988973 2 [] (leaf 504038574269 6 []) .nil) (leaf 512773450597 1 []))) (row 519828905857 10 [] (row 516744263683 1 [] (row 516718548403 3 [] (leaf 512800806121 1 []) .nil) (leaf 516783295393 7 [7])) (row 523653644287 7 [5] (row 523650798211 4 [] (leaf 523588115209 1 []) .nil) (leaf 523679884369 1 [])))) (row 549684503041 8 [7] (row 523983462403 6 [] (row 523920990337 9 [5] (row 523920498817 2 [] (leaf 523890049027 5 []) .nil) (leaf 523968202273 5 [])) (row 549650809627 4 [] (row 545393221759 2 [] (leaf 523985940991 10 []) .nil) (leaf 549683986633 8 []))) (row 597301426273 3 [3] (row 582636639829 1 [1] (row 549687132289 8 [1] (leaf 549686607871 12 []) .nil) (leaf 597292437943 1 [])) (row 597365342983 6 [] (row 597361213441 10 [7] (leaf 597301428223 4 []) .nil) (leaf 597606374401 8 [])))))
private def wsTree236 : List (List Nat) := [[269,3,7],[431,3,139,3,1627,3,3],[7,3,5407],[5,3],[11,3,709],[19,3,3],[193,3,5],[260003,3],[7,3,5,3,102667],[5,3],[3,5,3,13,3,5],[31],[153277,3,5,3,7,3,5,3,179,3],[5],[5,3,7],[37],[5,3,7,3,5,3],[7,3,5,3,3,5],[233,3,3359,3],[19],[17],[1171,3,151,3,7,3,3],[5,3,223,3,5,3],[17,3,5,3,3,5,3,17],[53,3],[13,3,5,3,7],[5,3,197,3,5],[1905179,3,5,3],[271,3],[53,3,11,3,7,3,13,3,89,3],[5,3,17,3,5,3,131,3],[5,3],[],[3,7,3,17,3,24767,3],[23,3,41,3,7,3,7129,3,1279661,3,7,3],[5],[5,3,19,3,5,3],[59,3,13,3,593,3,3,16143109,3],[5,3,36779,3],[23,3,7,3,613,3,97,3]]
private def rowTree237 : Cache := (row 622161531319 1 [] (row 616024154183 2 [] (row 611642584577 4 [] (row 608855729137 5 [] (row 607735085059 1 [] (leaf 607662057601 1 []) .nil) (row 611290091613 2 [] (leaf 611258793857 9 [4,6]) .nil)) (row 615994416581 4 [2] (row 613251284801 4 [] (leaf 612712684543 7 []) .nil) (leaf 615994930121 1 []))) (row 616343198761 3 [1] (row 616103411709 6 [] (row 616101712301 1 [] (leaf 616027322433 4 [3]) .nil) (leaf 616286443481 5 [])) (row 622098507007 2 [] (row 622018789267 9 [] (leaf 616361486369 1 []) .nil) (leaf 622127810347 9 [])))) (row 642744378307 6 [1] (row 627056097313 3 [] (row 626988081079 6 [1] (row 626950389763 7 [] (leaf 622165091329 2 []) .nil) (leaf 626993323393 6 [])) (row 642311729849 1 [] (row 630584284801 1 [] (leaf 627065224921 21 [9]) .nil) (leaf 642724954241 1 []))) (row 674231263207 1 [] (row 673912226851 2 [] (row 672078782653 6 [] (leaf 671887622143 9 [3]) .nil) (leaf 674034377227 2 [1])) (row 677369554327 3 [] (row 674354757631 4 [1] (leaf 674246238209 3 []) .nil) (leaf 677465673517 2 [])))))
private def wsTree237 : List (List Nat) := [[5647],[3,787],[3,89,3,1667],[31,3,5,3,419],[7],[7],[5,11],[3,13,3,3,3,73,3],[3,3,5],[3,317,3,5],[5,3,7,3,5,3,251],[3],[3,29],[31,5,421,43,7,5],[3],[5,67,743],[3,7,3,5,3],[479,3],[23,3,5,3,557,3,5,3,7],[3],[37,3,5,3,11,3,5,3,7],[3,5,3,111229,3],[5,3,1482541],[3,43,3,163,3],[5,3,11321,3,5,3,139],[29,3],[5,3,19,3,5,3],[3],[245587],[67,3,13,3,7,3,37,3,3,7,3,2710861,3,13,3,7,3,23,3,383],[3],[251],[11,3],[5,3,13,3,5,3],[5,3,3,5,3,29,3,5],[3],[7,3,5],[3,311,3],[3,5,3],[11,3]]
private def rowTree118 : Cache := row 597670402159 7 [] rowTree236 rowTree237
private def rowTree238 : Cache := (row 815128314241 1 [] (row 779301864961 1 [] (row 769062116321 8 [] (row 680895485449 4 [] (row 680713568503 6 [] (leaf 679678181373 4 [3]) .nil) (row 766289838427 8 [] (leaf 697535665811 5 []) .nil)) (row 774735611681 2 [2] (row 772355755663 6 [] (leaf 769185895351 6 []) .nil) (leaf 776824397773 2 []))) (row 813780797759 2 [] (row 785819082757 3 [] (row 783019142671 4 [1] (leaf 782940766207 4 []) .nil) (leaf 785970790417 10 [])) (row 813929856833 5 [] (row 813924382633 8 [] (leaf 813923428919 2 []) .nil) (leaf 815028874381 9 [])))) (row 820332299263 4 [] (row 818180638241 2 [] (row 818018436343 1 [] (row 817117528063 21 [] (leaf 815523725311 4 []) .nil) (leaf 818172883361 2 [])) (row 818188928897 2 [] (row 818188928643 1 [] (leaf 818187075583 7 []) .nil) (leaf 818191269507 1 [1]))) (row 821843661061 3 [] (row 821470060057 2 [] (row 821375397187 3 [] (leaf 821320783363 2 []) .nil) (leaf 821474108233 3 [])) (row 821943081517 6 [1] (row 821938705057 2 [] (leaf 821848760353 3 []) .nil) (leaf 822327248383 4 [])))))
private def wsTree238 : List (List Nat) := [[13],[7],[3,7,3,5,3,19,3,5],[7,3,733,3],[5,3,383107,3,5,3],[5,7,13],[10889,3,5,3,31,3,5,3],[3,13,3,5,3],[3],[5,3,19,3,5,3],[137,3,31,3,547,3],[5,3],[3,5],[13,3,5],[3,11,3],[11,3,5,3],[13,3,5,3,11,3,5,3,7,3],[3,7,3,139,3],[5,3,37,3,5,3,14699,3],[3,5],[13,3,7,3,223577,3,1397448139,3,7],[5,3,7,3],[3,227],[5],[5,3,13,3,5,3,7,3,5,3,17,3,5,3,13,3,5,3,7,3,5],[31,3,7,3],[3,19433],[3,137],[5],[5,3,17,3,5,3,23201],[],[13,3,2417],[541,3],[13,3,5],[5,3],[5,3,167],[3,5,3,661267,3],[271,3],[5,3,78791],[5,3,277,3]]
private def rowTree239 : Cache := (row 899151039769 4 [3] (row 856450493113 1 [] (row 824462541283 1 [] (row 824348508163 5 [] (row 822486236801 5 [] (leaf 822484144129 7 []) .nil) (leaf 824398848001 6 [5])) (row 824627207167 8 [] (row 824497406209 12 [] (leaf 824464900087 20 []) .nil) (leaf 824633720831 8 []))) (row 867786115969 2 [] (row 863602415617 6 [] (row 863258149153 2 [] (leaf 856976781217 6 []) .nil) (leaf 863755960321 1 [])) (row 899031570433 3 [] (row 893560382359 4 [] (leaf 893041807003 5 []) .nil) (leaf 899139568519 5 [5])))) (row 910458998017 9 [] (row 906231185407 10 [1] (row 906121764931 5 [1] (row 906071621731 14 [9] (leaf 904086980611 3 []) .nil) (leaf 906124017661 5 [])) (row 906238099033 11 [11] (row 906237575167 8 [] (leaf 906235846657 7 []) .nil) (leaf 910223888209 3 []))) (row 933059482111 4 [] (row 930161326597 2 [] (row 929641811401 1 [] (leaf 928289377153 8 []) .nil) (leaf 933059401063 3 [])) (row 936819020827 2 [] (row 935596967231 3 [] (leaf 933197898943 7 [3]) .nil) (leaf 936961876063 3 [])))))
private def wsTree239 : List (List Nat) := [[107,3,3],[5],[5],[5,3,331,3,5],[3,23,3,5,3],[7,3,17,3,11,3,7],[89,3,7,3,3],[17,3,5,3,19,3,5,3],[4481,3,7,3,733,3,19,3,7,3,26041,3],[131,3,5,3,23,3,5,3,547,3,5,3,29,3,5,3,337,3,5,3],[3,74887,3,5,3,17,3,5],[487,3],[7,3,5,3,23,3],[5,3],[7,3,5,3,13,3],[13],[5,3,11],[1093,3,7,3],[5,3,41,3,5],[41,3,83,3],[6337,3,5,3,7,3,5,3,479],[3,5,3,7,3,5,3,127,3],[3,1063,3,1854673],[43,3,23,3,31,3,977,3,3,5323,3,271,3],[29,3,839],[43,3,13,3,7],[5,3,7,3,5,3,23,3,5,3],[4157,3,5,3,643883,3,5,3],[263,3,5,3,13,3,5],[71,3,11839],[43,3,7,3],[59,3],[11],[5,3,19,3,5,3,41,3],[5,3,19],[7,3],[3,11,3],[5,3,3,5,3,29],[5,3,13]]
private def rowTree119 : Cache := row 822380605507 6 [] rowTree238 rowTree239
private def rowTree59 : Cache := row 677466079021 5 [] rowTree118 rowTree119
private def rowTree29 : Cache := row 492521876533 2 [] rowTree58 rowTree59
private def rowTree14 : Cache := row 308231012253 5 [] rowTree28 rowTree29
private def rowTree240 : Cache := (row 1039743513727 3 [] (row 1025457886177 8 [] (row 985222196821 2 [] (row 940444736311 1 [] (row 940404679021 7 [1] (leaf 940392032897 1 []) .nil) (row 985185910711 5 [] (leaf 940497174527 4 []) .nil)) (row 1015614422023 1 [] (row 1007667263167 3 [1] (leaf 1001815590913 1 []) .nil) (leaf 1023088119043 3 []))) (row 1033669930453 2 [] (row 1033488529111 2 [] (row 1030163954273 1 [] (leaf 1025473319809 7 []) .nil) (leaf 1033551052873 5 [])) (row 1038275173153 2 [] (row 1037585468767 1 [] (leaf 1033675860397 9 [9]) .nil) (leaf 1039183380481 2 [])))) (row 1047840497923 2 [] (row 1047427140457 4 [] (row 1047236592739 3 [] (row 1047174148483 9 [7] (leaf 1045755433087 6 []) .nil) (leaf 1047307026463 6 [3])) (row 1047777133093 6 [] (row 1047746551297 2 [] (leaf 1047435149311 5 []) .nil) (leaf 1047778017667 3 []))) (row 1090787483521 6 [] (row 1047963893761 4 [] (row 1047930470527 4 [] (leaf 1047930189577 1 []) .nil) (leaf 1047964007263 6 [])) (row 1099373740291 3 [] (row 1099373216131 3 [1] (leaf 1099301897731 8 []) .nil) (leaf 1099376361463 8 [3])))))
private def wsTree240 : List (List Nat) := [[11,3,5],[7,3,5,3,11,3,5,3],[137,3],[17],[3,31,3,67,3,66109],[3],[277,3,51638203,3,7],[3,337,3,11],[5],[3,5],[5],[5,3,773],[5,3],[274123,3],[3],[9209,3,7,3,47,3,4941263],[5,3,29,3,5],[5,3],[23],[38791,3,5,3,13,3,5,3],[233,3],[5,3],[47,3,5,3],[1433,3,7],[5,3,7,3,5,3,3,5],[23,3,5,3,19,3],[5,3,3,5,3],[5,3,19,3,5,3],[11,3],[29,3,13,3,103],[23,3,5],[59,3,7,3,11,3],[31,3,7,3],[11,3,5,3],[23],[5,3,21821,3,5,3],[17,3,7],[3,7],[107,3,752299,3,7,3,47,3],[5,3,3,5,3,17,3]]
private def rowTree241 : Cache := (row 1244255823361 4 [] (row 1231918954381 5 [3] (row 1194598063489 4 [] (row 1185937631617 1 [] (row 1185254617363 3 [] (leaf 1165271196631 2 []) .nil) (row 1192543818079 1 [1] (leaf 1185938112787 1 []) .nil)) (row 1222492770689 1 [] (row 1215320375593 2 [] (leaf 1195304781313 2 []) .nil) (leaf 1225425368327 5 []))) (row 1232914623041 6 [] (row 1232682608233 5 [] (row 1232572891057 1 [] (leaf 1232202249479 1 []) .nil) (leaf 1232722985023 7 [7])) (row 1244195827453 6 [] (row 1244037484567 5 [] (leaf 1232921696261 9 []) .nil) (leaf 1244199383071 6 [])))) (row 1295395698227 1 [] (row 1254122061823 10 [] (row 1244313331561 5 [] (row 1244262549889 3 [] (leaf 1244255935891 2 []) .nil) (leaf 1253976162157 5 [])) (row 1294887432493 10 [] (row 1285488756613 5 [] (leaf 1254128058367 13 []) .nil) (leaf 1294887432703 6 []))) (row 1354151816131 1 [] (row 1348492435111 3 [] (row 1347971955457 3 [] (leaf 1343774920183 8 []) .nil) (leaf 1348699225427 8 [])) (row 1354921498111 1 [1] (row 1354894165171 5 [5] (leaf 1354268301613 1 []) .nil) (leaf 1354931374591 4 [])))))
private def wsTree241 : List (List Nat) := [[37,3,13,3],[887,3,3,13],[11,3,17,3],[7],[5,3,17],[101,3],[],[12653],[3],[5,3],[5,3],[3,233,3,29,3],[3,13,3,5,3,6719],[5,3,23,3,5],[7],[3],[5,3,241,3,5,3],[5,3,11,3,5,3],[13,3,5,3,641],[3,1259,3,5,3,12619,3,5,3],[191497,3,7,3,31,3],[3],[5,3,7,3,5,3,113,3,5,3],[17,3,43,3,20411],[43,3,11],[13,3],[149531,3,5,3,326023],[5,3,13,3,5,3,7,3,5,3],[5,3,19,3,5],[23,3,5,3,7,3,5,3,137,3,5,3,17],[5,3,11,3,5,3],[61],[89,3,43],[11,3,5],[5,3,185429,3,5,3,23,3],[3,307381,3,19,3,7,3,11],[],[19,3,7,3],[5],[7,3,2371,3]]
private def rowTree120 : Cache := row 1099503239167 9 [] rowTree240 rowTree241
private def rowTree242 : Cache := (row 1627847294273 3 [] (row 1557627145703 4 [] (row 1405335464067 3 [] (row 1361790157087 5 [] (row 1359354527743 6 [] (leaf 1359079776421 3 [1]) .nil) (row 1405329106303 5 [] (leaf 1394434234663 2 []) .nil)) (row 1550264385463 1 [] (row 1549301695009 1 [] (leaf 1538371742081 2 [2]) .nil) (leaf 1552533943231 1 []))) (row 1565934324001 2 [] (row 1563708748991 3 [] (row 1559645077889 3 [] (leaf 1559359498337 7 []) .nil) (leaf 1565879334913 2 [])) (row 1627842712081 3 [] (row 1571941468193 1 [] (leaf 1570896996353 1 []) .nil) (leaf 1627846857647 1 [])))) (row 1642939199641 5 [] (row 1636049312129 2 [] (row 1634230379783 15 [4] (row 1633923352811 4 [2] (leaf 1630251046009 1 []) .nil) (leaf 1634235055367 4 [])) (row 1642879434241 8 [] (row 1636336062089 2 [] (leaf 1636115160961 3 []) .nil) (leaf 1642892853247 10 []))) (row 1644769054849 2 [] (row 1643895072769 4 [1] (row 1643886163033 7 [] (leaf 1643885748133 5 []) .nil) (leaf 1644752543767 4 [])) (row 1648919292421 7 [1] (row 1644966719491 4 [] (leaf 1644952461601 3 []) .nil) (leaf 1648948283753 1 [])))))
private def wsTree242 : List (List Nat) := [[3,29,3],[3,41,3,47],[29,29587,5],[151,3,5,3,43],[5,3,1367,3,5,3],[3,799307],[5,3,13,3,5],[5,3],[5],[317],[3],[53],[23,3],[3,397,3],[3,5,3],[3,11,3,7,3,409,3],[5,3],[223,3,673],[3],[3],[3],[8179,3,19,3,67],[3,5],[3,17,3,3,7,3,1487,3,11,3,7,3,163,3],[3,3,5],[119419],[3,10499,3,29],[906461,3,37,3,11833,3,13,3],[3,5],[11,3,7],[5077,3,5,3,7,3,5,3,6823169,3],[7,3],[3,17,3],[5,3,47,3,5,3,37],[5,3,13,3,5],[7,3,5,3],[3,617,3,7,3,37],[7,3,11,3],[13,3,7],[3]]
private def rowTree243 : Cache := (row 2016492547777 1 [] (row 1812253900927 9 [5] (row 1798268472031 2 [] (row 1727513080213 2 [] (row 1726517269933 7 [7] (leaf 1723418787841 5 []) .nil) (row 1798095667327 7 [] (leaf 1786081120777 1 [1]) .nil)) (row 1812243529861 4 [] (row 1812140868217 3 [] (leaf 1798302508333 2 []) .nil) (leaf 1812252172417 1 []))) (row 1873792306849 6 [] (row 1859141743609 1 [] (row 1812469964803 6 [] (leaf 1812461938687 6 []) .nil) (leaf 1866296679553 2 [])) (row 1880809358041 5 [3] (row 1880798464873 3 [] (leaf 1875068303629 3 []) .nil) (leaf 1936001751883 2 [])))) (row 2094478312963 3 [] (row 2062235982721 2 [] (row 2051166121639 3 [] (row 2051089911337 7 [] (leaf 2050984927021 3 []) .nil) (leaf 2060327908493 3 [])) (row 2079565267201 1 [] (row 2078495784961 1 [] (leaf 2062454308351 7 []) .nil) (leaf 2091257548927 15 []))) (row 2095672190881 1 [] (row 2094715405633 1 [] (row 2094614568961 1 [] (leaf 2094602065987 6 []) .nil) (leaf 2094865778689 2 [])) (row 2095927656451 2 [1] (row 2095687917601 1 [] (leaf 2095679930401 2 []) .nil) (leaf 2129448100321 4 [1])))))
private def wsTree243 : List (List Nat) := [[887],[11839,3,5,3,3,5,3,7],[57397,3],[5,3],[5,3,7,3,5,3],[59,3,19,3,7],[191,3,5,3,13,3,5],[],[11,3,5147,3],[80039,3,5],[5,3],[547],[59,3,7,3,17,3],[13],[5,3,7,3,5,3],[641,3,5,3,193,3],[5,3],[449,3,3,316067],[5,3,29],[613,3,113],[5,3],[5,3,7],[59,3],[487,3,31],[47,3,5,3,1057003,3,5],[241,3,163],[3,13,3],[8147],[113],[113,3,2383,3,811,3,11],[97,3,5,3,29,3,5,3,7,3,5,3,31,3,5],[499],[5],[37],[7,3,5,3,1013,3],[331,3],[3],[79],[10909,3],[3,43517,3]]
private def rowTree121 : Cache := row 1648962191957 2 [] rowTree242 rowTree243
private def rowTree60 : Cache := row 1355889982849 2 [] rowTree120 rowTree121
private def rowTree244 : Cache := (row 2488091454973 5 [] (row 2389169154121 2 [] (row 2199006445567 8 [] (row 2198745383689 7 [] (row 2198724937891 2 [] (leaf 2181560338423 4 []) .nil) (row 2199002152993 5 [] (leaf 2199001759777 5 []) .nil)) (row 2371445705527 5 [1] (row 2366743047937 4 [] (leaf 2348902606361 1 []) .nil) (leaf 2372008638679 3 [1]))) (row 2445158334337 7 [] (row 2390667891571 4 [] (row 2390412071713 5 [] (leaf 2389460836351 4 []) .nil) (leaf 2430942134281 2 [])) (row 2464417188053 1 [] (row 2464012439929 2 [] (leaf 2463971464481 2 []) .nil) (leaf 2465228773621 5 [])))) (row 2508253724671 4 [] (row 2488611903889 2 [] (row 2488522726531 5 [3] (row 2488361312257 2 [] (leaf 2488175801929 2 []) .nil) (leaf 2488530894847 4 [])) (row 2507934984553 2 [] (row 2507682726271 5 [] (leaf 2488665047551 7 [5]) .nil) (leaf 2508239190049 3 [1]))) (row 2696655755609 4 [] (row 2687529984193 5 [] (row 2590795092883 4 [] (leaf 2522336352871 1 []) .nil) (leaf 2695648172447 2 [2])) (row 2709864315397 3 [] (row 2709842996011 5 [5] (leaf 2696925118141 1 []) .nil) (leaf 2711715799201 2 [])))))
private def wsTree244 : List (List Nat) := [[5,3,151,3,5],[14771,3],[4421,3,5,3,17,3,5,3],[37,3,7,3,23,3,11],[101,3],[5,3,521,3],[5,3,211,3,5],[7,3,5,3,59],[3,5,3,17],[167,3,5,3],[3],[3,7],[139,3,5,3,2160311,3,5],[4049,3,7,3],[5,3,7,3,5],[11,3,7,3],[199,3],[3],[41,3],[3,7],[149,3,86629,3,19],[155777,3,83,3],[13,3],[11,3,3,7],[127,3],[1361,3],[7,3,5,3],[5,3],[743,3,383,3,7],[7,3,37,3,3,7],[3,43],[3,5,3,7],[5,3,31,3,5],[5,3,5569,3],[41],[3],[2341,3,5],[7,3,23,3],[13],[193,3]]
private def rowTree245 : Cache := (row 3267846704861 2 [] (row 3131872230937 7 [] (row 3100528769383 5 [] (row 2812149303443 1 [] (row 2718701277199 4 [3] (leaf 2718270070573 1 []) .nil) (row 3100400796013 6 [] (leaf 3065483845031 3 []) .nil)) (row 3127435393727 2 [] (row 3119283962369 1 [] (leaf 3100528770853 3 [3]) .nil) (leaf 3131805671713 1 []))) (row 3143883554881 2 [] (row 3133581615103 6 [] (row 3132146433541 9 [] (leaf 3132064045573 3 []) .nil) (leaf 3141793986563 3 [])) (row 3255719394943 6 [] (row 3143909718527 5 [] (leaf 3143901151249 8 [7]) .nil) (leaf 3260115497473 6 [])))) (row 3285858911809 3 [] (row 3272741864993 3 [2] (row 3272089872241 7 [1,5,7] (row 3270057515713 2 [] (leaf 3268463683327 3 []) .nil) (leaf 3272221992439 4 [])) (row 3285303626083 12 [] (row 3281329096207 3 [] (leaf 3272765078783 5 []) .nil) (leaf 3285483687943 4 []))) (row 3287797463557 2 [] (row 3287787010051 1 [] (row 3286161725647 8 [5] (leaf 3285899042329 7 []) .nil) (leaf 3287790145537 3 [])) (row 3297972795401 4 [] (row 3297972719617 1 [1] (leaf 3297838584841 5 [3]) .nil) (leaf 3298504736801 4 [])))))
private def wsTree245 : List (List Nat) := [[3,3257],[89,3,5,3,7,3,5],[5,3,6917,3,5],[3],[11,3,3],[5],[5,3,577,3,5,3],[3,11,3],[3,311],[3],[5,3],[5],[29,3],[5,3,641,3,5,3],[43,3,19,3,41,3,3821,3,13],[5,3,7],[3,113,3],[5,3,7,3,5,3],[3,919,3,7,3],[89,3,23,3,211,3,3],[5,3,1069,3,5,3],[67,3,433],[3,3],[3,7,3,3],[5,3],[53,3,5],[41,3,7,3],[5,3,3742337,3,5,3,31,3,5,3,11,3],[131,3,5],[3,4872403,3,7,3],[5,3,829,3],[131,3],[31],[97,3,5,3,3,5,3],[13,3,7,3,362237,3,29],[67,3,5],[3,241,3,5],[],[127,3,3,61],[3,179,3,5]]
private def rowTree122 : Cache := row 2718213030521 3 [] rowTree244 rowTree245
private def rowTree246 : Cache := (row 3720770035639 1 [] (row 3573859012441 5 [] (row 3454898519551 7 [] (row 3427980761911 2 [] (row 3298534881791 5 [] (leaf 3298525444607 5 [2]) .nil) (row 3453262755937 2 [] (leaf 3452828041921 1 []) .nil)) (row 3468477317407 5 [] (row 3468464269321 1 [1] (leaf 3455025758893 2 []) .nil) (leaf 3471151016737 1 []))) (row 3624507728137 11 [1] (row 3616351068163 3 [] (row 3615599534851 2 [1] (leaf 3596537855143 3 []) .nil) (leaf 3624502616323 2 [])) (row 3641464323967 5 [5] (row 3640913890687 5 [] (leaf 3624923876863 5 []) .nil) (leaf 3719023221631 10 [5])))) (row 4064795064013 5 [] (row 3752568207361 1 [] (row 3750042204673 2 [] (row 3749609665591 1 [] (leaf 3732598149089 2 []) .nil) (leaf 3752110279289 2 [])) (row 3872222496301 1 [] (row 3761972692111 1 [] (leaf 3761525873921 1 []) .nil) (leaf 4032343667201 3 []))) (row 4159138406623 5 [] (row 4153556355841 6 [] (row 4134266353801 6 [] (leaf 4124798507779 3 []) .nil) (leaf 4156499761279 4 [])) (row 4189727561731 6 [] (row 4189715579041 1 [] (leaf 4189229129731 2 []) .nil) (leaf 4189728608353 2 [])))))
private def wsTree246 : List (List Nat) := [[13],[7,3,29,3,109],[11,3,61,3,13,3,47],[619,3],[3,7,3,5,3],[3,3,157,3],[13,3],[274579],[7,3,5,3,13],[],[5,3],[2369557],[3,5,3,7,3,5,3,288679,3,5],[5,3,7],[3],[5,3,552749],[5,3],[79,3,5,3],[17,3,5,3,191],[5,3,73,3,5],[7,3,30059,3,3,7,3,37,3],[5,3,87644189,3,5],[11],[5,3],[17],[3,5],[3,5],[5333],[7],[3],[3,11,3],[5,3,13,3,5],[7,3,179,3,37,3],[19,3,17,3,3085307,3],[61,3,157],[286751,3,97,3],[976513,3,107,3,127,3],[15823],[3089,3],[5,3]]
private def rowTree247 : Cache := (row 4928851697177 3 [] (row 4397207525377 4 [] (row 4191879561217 6 [] (row 4191855968257 1 [] (row 4191375827011 11 [1,7] (leaf 4191088416481 6 []) .nil) (leaf 4191856099267 10 [])) (row 4191887556607 11 [] (row 4191887527903 9 [7] (leaf 4191879624703 7 []) .nil) (leaf 4363119767647 1 []))) (row 4742891411053 4 [] (row 4397476016137 9 [] (row 4397470847137 3 [] (leaf 4397207655391 6 []) .nil) (leaf 4697805178867 1 [])) (row 4780860011203 5 [3] (row 4780788080713 4 [] (leaf 4778105258761 1 []) .nil) (leaf 4928277413887 4 [])))) (row 5045298211207 1 [] (row 5015066460163 1 [] (row 4977051772417 2 [] (row 4931337107419 8 [] (leaf 4930792663073 3 []) .nil) (leaf 4977225068617 3 [])) (row 5016483397633 4 [] (row 5016473960521 1 [] (leaf 5015946577801 1 []) .nil) (leaf 5016483528631 6 []))) (row 5416572596377 3 [] (row 5393969901223 1 [] (row 5393847960187 5 [] (leaf 5149447717541 1 []) .nil) (leaf 5394070601347 2 [])) (row 5436543598207 7 [] (row 5419618009087 7 [1] (leaf 5419607671987 5 []) .nil) (leaf 5577736500041 1 [])))))
private def wsTree247 : List (List Nat) := [[3,7,3],[139,3,5,3],[7927,3,5,3,235273,3],[23],[3,267353,3,7,3,3,23,3,7],[59,3,7,3,11,3],[7,3,5,3,1282081,3,5,3,14221,3],[67,3,5,3,7,3,5,3,167,3,5],[5,3,587,3,5,3,3,5],[5,3,7,3,5,3,20479],[7],[5,3,17,3],[11,3,5,3,61,3,5,3,7],[7,3,5],[17,3,13,3,197,3],[919],[5,3,3,5],[5,3,7,3],[37],[19,3,5,3],[13],[5],[7,3],[59,3,23,3,7,3,11,3],[3,61,3],[7,3,5],[5,3,7,3],[3709],[449],[2557,3,7,3,47,3],[13,3,5],[5],[43,3,5,3,13],[3],[2161,3],[13,3,5,3,17,3,5],[3,5,3,7,3,5],[6599,3,5,3,991],[3]]
private def rowTree123 : Cache := row 4189740595297 2 [] rowTree246 rowTree247
private def rowTree61 : Cache := row 3298508832767 5 [2] rowTree122 rowTree123
private def rowTree30 : Cache := row 2129759766019 3 [] rowTree60 rowTree61
private def rowTree248 : Cache := (row 6905680705747 3 [1] (row 6538930167457 1 [] (row 6268219571969 2 [] (row 6262610068447 3 [] (row 6197206779983 1 [] (leaf 6153267011461 2 []) .nil) (row 6264293685283 9 [] (leaf 6263705386489 2 []) .nil)) (row 6286552047781 1 [] (row 6284181052189 4 [1] (leaf 6268239157249 3 []) .nil) (leaf 6523293527809 2 []))) (row 6575582388223 4 [3] (row 6571719455233 2 [] (row 6544721778577 1 [] (leaf 6544179744481 5 []) .nil) (leaf 6571791817291 3 [])) (row 6596236151067 4 [1] (row 6595943926049 3 [] (leaf 6595165425697 4 []) .nil) (leaf 6597017659391 4 [])))) (row 7464780165151 3 [] (row 7249890535423 4 [] (row 7249015456273 8 [3] (row 7169723537413 8 [] (leaf 6942302019907 6 []) .nil) (leaf 7249845157921 11 [])) (row 7441604217727 1 [] (row 7440893171071 3 [] (leaf 7424955292871 5 []) .nil) (leaf 7464476352517 1 [1]))) (row 7500134875063 2 [] (row 7495694606263 3 [] (row 7495122624511 8 [] (leaf 7465583191543 5 []) .nil) (leaf 7495698642871 4 [])) (row 7523917965401 3 [] (row 7523543167337 2 [2] (leaf 7523242213303 2 []) .nil) (leaf 8124886550741 1 [])))))
private def wsTree248 : List (List Nat) := [[3,5],[11],[3,5],[59,3,5],[3],[44983,3],[5,3,11,3,5,3,7,3,5],[120413,3],[19],[3,11,3],[113,3,19963],[59,3],[5,3,3],[5,3],[1601],[53,3,7,3,29],[293,3,7],[767471,5,53],[3,5,3],[19,3,5,3],[3,191,3,5],[83,3,7],[5,3,13331,3],[5,3,3,5,3,11,3],[5,3,1061,3,5,3,11,3],[13,3,5,3,7,3],[139,3,24767,3,7,3,751,3,277,3,7],[367],[37273,3,29],[3,2657,3,5,3],[],[5,3],[5,3,338161],[7,3,59,3,19,3,7,3],[5,3,7,3,5],[503,3,71,3],[3,1193,3],[3],[5,3],[3]]
private def rowTree249 : Cache := (row 10031890623649 4 [] (row 8796067856383 8 [] (row 8383710199747 3 [] (row 8378911065409 4 [] (row 8378444224771 2 [] (leaf 8378442327967 1 []) .nil) (row 8382751645831 3 [] (leaf 8382736263133 8 [7]) .nil)) (row 8794951649443 3 [] (row 8794949812513 5 [] (leaf 8727306960769 6 []) .nil) (leaf 8795010891703 6 []))) (row 9952300908547 1 [] (row 9780140701711 9 [3] (row 9639259957273 1 [] (leaf 9561415091713 1 []) .nil) (leaf 9855351610477 6 [1])) (row 10031129963863 1 [] (row 9954123579391 12 [] (leaf 9953445281719 2 []) .nil) (leaf 10031799724321 4 [])))) (row 11155473877231 1 [1] (row 10806327900001 1 [] (row 10781438900611 1 [] (row 10272107719303 1 [] (leaf 10032964665271 2 []) .nil) (leaf 10782796295617 1 [])) (row 10873087191041 1 [] (row 10872638186797 2 [] (leaf 10844440587853 3 []) .nil) (leaf 10889803688737 1 []))) (row 12527414465281 4 [] (row 12266502514477 2 [] (row 12261946146679 2 [] (leaf 11242668170521 1 []) .nil) (leaf 12412000818691 1 [1])) (row 12573104070991 4 [1] (row 12568362104377 4 [] (leaf 12567125690369 1 []) .nil) (leaf 12575628591103 12 [])))))
private def wsTree249 : List (List Nat) := [[61,3,59,3],[5,3,19,3,5,3,8867,3],[17,3,5],[193357,3,859,3],[73,3],[161969],[1777,3,29],[5,3,7,3,5,3,3],[5,3,7],[5,3,11,3,5],[13,3,19,3,101,3],[5,3,7,3,5,3],[7],[11,3,3,7,3,40819,3,11215931],[5],[5],[3,5,3,7,3],[5],[31,3,67,3,1667,3,89669,3,11,3,31,3],[23,3],[7,3,201247,3],[],[7],[43],[5],[41,3],[127],[3],[17,3],[5,3,19],[11],[61,3,79,3],[689317,3],[313,3],[7],[],[3,12671,3],[17,3,5,3],[3],[5,3,2175233,3,5,3,7,3,5,3,11,3]]
private def rowTree124 : Cache := row 8242645814401 1 [] rowTree248 rowTree249
private def rowTree250 : Cache := (row 14499809584543 4 [3] (row 13191622756391 3 [] (row 13143129241729 1 [] (row 13048179851137 3 [] (row 13022778224641 1 [1] (leaf 12575638874109 3 []) .nil) (row 13140730200067 4 [] (leaf 13048446185377 2 []) .nil)) (row 13191354314797 4 [1] (row 13151189859967 5 [] (leaf 13148756726257 3 []) .nil) (leaf 13191585876881 1 []))) (row 13819220146177 1 [] (row 13191966363649 3 [] (row 13191891271681 5 [5] (leaf 13191698436611 6 []) .nil) (leaf 13191992043521 2 [])) (row 14497975632961 4 [] (row 14386419636223 4 [] (leaf 13873909269631 8 [1]) .nil) (leaf 14499671310547 2 [])))) (row 16758826338337 5 [] (row 16249797265021 1 [] (row 15045279117313 2 [] (row 14874009930649 2 [] (leaf 14854181229553 2 []) .nil) (leaf 15046503563191 4 [])) (row 16636553626369 4 [] (row 16538835746743 4 [] (leaf 16256197392307 4 []) .nil) (leaf 16754786138401 3 []))) (row 17452599738241 1 [1] (row 16767550226431 6 [] (row 16765471690783 5 [] (leaf 16764481568767 8 []) .nil) (leaf 17452516511839 4 [])) (row 17588930746369 11 [3] (row 17454609760129 2 [] (leaf 17454580105471 3 []) .nil) (leaf 17589987184801 1 [])))))
private def wsTree250 : List (List Nat) := [[5,3,3],[3,7,3],[7],[7,3,5],[],[41,5,17],[29,3,5,3],[1289,3],[3,5,3],[907,3,5,3,17],[43,3,5],[3],[11],[10301,3,11],[17,3,13,3],[3,7,3,5,3,31],[3,195479],[17,3,11,3],[5,3,599,3],[3,1091,3,21571603,3,23,3],[13,3],[11,3,5,3,297589],[104161],[5,3],[43,3],[5,3],[193,3,67,3],[11,3,53,3],[5,3,17,3],[2513653,3,5,3],[19,3,34797163],[],[7,3,1217,3,73,3],[5,3,17,3,5],[97,3,5,3,7,3,5,3],[43,3,23,3],[17,3,3,499,3,17682347,3,13,3,593573],[1217977,3],[688087,3,367],[29]]
private def rowTree251 : Cache := (row 25146208117411 2 [] (row 20063882310529 3 [] (row 19710703220953 6 [] (row 19123403971489 2 [] (row 17592013553929 11 [9] (leaf 17590038552577 4 []) .nil) (row 19571154395479 3 [] (leaf 19125486864823 3 []) .nil)) (row 20062259927653 3 [] (row 19909130770813 3 [] (leaf 19908089912563 1 []) .nil) (leaf 20063522390083 1 []))) (row 21678472036141 2 [] (row 21561931947529 5 [] (row 20066048409601 1 [1] (leaf 20063939713921 3 [3]) .nil) (leaf 21575400406243 2 [])) (row 22498309489441 3 [] (row 21678914528461 5 [] (leaf 21678901993471 5 []) .nil) (leaf 23628994185241 2 [])))) (row 27636871489501 6 [] (row 26286235514857 3 [1] (row 26176793870209 2 [] (row 26084108134423 6 [] (leaf 26081711095681 2 []) .nil) (leaf 26282428992283 1 [])) (row 26378045937667 3 [] (row 26287041790753 11 [] (leaf 26286285643777 3 []) .nil) (leaf 26380737187969 4 []))) (row 28996051533613 3 [] (row 28994309177347 3 [] (row 28773043011457 5 [5] (leaf 28769547321133 1 []) .nil) (leaf 28995895953571 1 [])) (row 28999619182591 7 [1] (row 28999546568737 8 [5] (leaf 28999391018797 1 []) .nil) (leaf 29134910638849 4 [1])))))
private def wsTree251 : List (List Nat) := [[37,3],[9791,3,7],[5,3,79,3,5,3],[113,3],[61,3,137,3,193,3,19,3,3,196597],[13691,3,5,3],[4217,3,7],[5,3,71],[5,3,683],[5,3,37],[5],[5],[7,3],[11,3,7,3,19],[],[61,3],[5,3],[67,3,23],[53,3,7,3,97673],[6037,3,19,3,7],[7,3],[59,3,7,3,11,3],[3,5],[1292113,3],[5,3,17,3,5,3],[13,3],[5],[7,3,5],[5,3,11,3,5,3,19,3,5,3,7],[19,3,5],[17,3,3931,3],[5,3,361649],[13,3,5],[19,3,5,3],[5],[73],[3,7,3,19,3,17],[95003,3,5,3,3,5,3],[59],[3,7,3]]
private def rowTree125 : Cache := row 17589988227073 1 [] rowTree250 rowTree251
private def rowTree62 : Cache := row 12575638873087 7 [5] rowTree124 rowTree125
private def rowTree252 : Cache := (row 39809203683331 1 [] (row 33535104647167 13 [] (row 33273107252611 1 [] (row 32516139834781 1 [] (row 30092949704101 3 [3] (leaf 30092192705921 1 []) .nil) (row 33224394739681 3 [] (leaf 32819032664191 2 []) .nil)) (row 33528896548963 2 [] (row 33515777278729 1 [] (leaf 33515645735041 1 []) .nil) (leaf 33534781186561 3 []))) (row 35184036545023 6 [] (row 35177929621507 3 [] (row 34909394288767 5 [] (leaf 34905232760833 13 []) .nil) (leaf 35183993553691 2 [1])) (row 39120562806847 3 [] (row 37578792326651 1 [] (leaf 35184094183423 6 []) .nil) (leaf 39450583578781 1 [])))) (row 49649429256547 3 [] (row 40132058546179 1 [] (row 40127198921857 2 [] (row 39814380379009 2 [] (leaf 39813244248073 3 []) .nil) (leaf 40127573164033 3 [])) (row 43349864935921 3 [] (row 43332580673089 3 [] (leaf 41428810615477 1 []) .nil) (leaf 43477868418113 2 []))) (row 52765669726213 3 [] (row 52091410968577 2 [] (row 50032956916513 1 [] (leaf 49839990096649 1 []) .nil) (leaf 52578989637631 7 [])) (row 57988504326553 1 [] (row 55149520288987 1 [] (leaf 52765820690437 3 []) .nil) (leaf 57988583110657 4 [])))))
private def wsTree252 : List (List Nat) := [[23],[7,3,5,3,41,3,5,3,11,3,5,3,7],[11],[1283],[7,3],[3],[109,3,8297],[7,3],[5,3],[7],[139],[7,3,13],[5,3,12899,3,5,3],[53,3,5],[23,3,5,3,13],[5,3,7,3,5,3,13,3,5,3,11,3,5],[3],[7,3,5],[3],[5,3,17,3,5,3],[7],[29,3,5],[11],[2267,3],[41,3],[5,3,41],[5,3,683],[826019,3,43],[1741,3,7],[23],[3,31],[5,3,41],[23,3],[5],[7],[11,3,67,3,7,3,16193],[5],[13],[23,3,5],[9601,3,5,3]]
private def rowTree253 : Cache := (row 70359497903131 1 [] (row 66397427162881 1 [] (row 59965187897161 2 [1] (row 57998746755337 1 [1] (row 57992124829663 4 [3] (leaf 57992123781247 6 [5]) .nil) (row 57999238365181 9 [7] (leaf 57999037825123 2 []) .nil)) (row 66155216805961 1 [] (row 65032083951691 1 [] (leaf 60185937706351 1 []) .nil) (leaf 66155342987191 1 []))) (row 67061254257601 2 [] (row 67035452736001 2 [] (row 66546214505857 2 [] (leaf 66405596644129 1 []) .nil) (leaf 67035700922401 2 [])) (row 67070075076607 10 [] (row 67069882139011 1 [] (leaf 67062022012927 6 []) .nil) (leaf 69809931886207 1 [])))) (row 104707175456773 1 [] (row 78852438597637 1 [] (row 75164294273449 1 [] (row 70368542818303 14 [] (leaf 70368206127103 7 []) .nil) (leaf 78241125613687 5 [])) (row 86317457815553 1 [] (row 80245885500289 1 [] (leaf 80245655633953 2 []) .nil) (leaf 98095569173359 1 []))) (row 105157175220703 4 [] (row 105148768830241 7 [5] (row 105147485079961 2 [] (leaf 105145142607871 5 [1]) .nil) (leaf 105149087457283 1 [])) (row 110497041363073 2 [] (row 105531641429503 6 [] (leaf 105207371350177 3 []) .nil) (leaf 110503899575689 1 [])))))
private def wsTree253 : List (List Nat) := [[41],[47],[3],[],[5,3,3],[53,3,5,3,3],[683041,3,7,3,9157,3,3,7],[5,3],[787],[193],[11],[86209],[37,3],[59,3],[19,3],[11],[19,3],[173,3,5,3,11903,3,5,3,7,3],[7330619],[7,3,5,3,1303363,3],[67079],[5],[43],[53],[5,3,316321,3,5,3,19,3,5,3,7,3,5,3],[5,3,43,3,5,3,25793],[101,3,5,3,1307814829],[3],[227],[5,3],[2281],[5,3,179,3],[17,3,76493,3,3,13],[16253401,3],[3,193,3,7],[5],[5,3],[5,3,61,3,5,3],[96587,3,5],[7]]
private def rowTree126 : Cache := row 57992123650183 6 [] rowTree252 rowTree253
private def rowTree254 : Cache := (row 210296631099769 1 [] (row 134139138803617 1 [] (row 119058219745441 4 [] (row 115997522895361 3 [1] (row 115984081625443 1 [] (leaf 114740423819591 1 []) .nil) (row 119008743092191 6 [] (leaf 118832657940481 5 []) .nil)) (row 131245964535337 1 [1] (row 128975605503827 1 [] (leaf 119931178287031 1 []) .nil) (leaf 131268967983217 1 []))) (row 172540410284929 1 [] (row 159273501851521 3 [] (row 153002871359623 1 [] (leaf 140711445970951 5 []) .nil) (leaf 160511211110401 1 [])) (row 209142189108821 8 [] (row 208672466588161 1 [] (leaf 198747089575417 9 [9]) .nil) (leaf 209182087184383 12 [])))) (row 281474439839743 8 [] (row 231996372025609 5 [] (row 211063014422527 13 [] (row 210419037698047 4 [] (leaf 210389048747041 1 []) .nil) (leaf 230152084119553 1 [])) (row 262539855790081 2 [] (row 240743566702729 10 [5] (leaf 238906496132609 1 []) .nil) (leaf 268140206547361 2 []))) (row 400871125930273 2 [] (row 331682006204977 1 [] (row 321057395159551 12 [7] (leaf 318529524203521 2 []) .nil) (leaf 344006379568391 8 [])) (row 477196636164881 5 [] (row 463908670326271 7 [] (leaf 420834864660481 7 [7]) .nil) (leaf 532369716043681 1 [])))))
private def wsTree254 : List (List Nat) := [[7],[148279],[7,3,47,3],[3,2355917],[5],[3],[8111,3,7,3,3371,3],[53,3,31,3,7],[],[3],[13],[1171],[79],[107,3,7],[5],[29,3,1901,3,7],[7],[3,23,3,5,3,59,3,5],[199],[479,3,5,3,1087,3,5,3],[5,3,17,3,5,3,172409777,3,5,3,17,3],[5,3,11,3,5,3,17,3],[89,3,23,3,7],[13,3,5,3,251,3,5,3,7,3,5,3,13],[59,3,5,3],[23],[5],[53,3],[154067,3,13327469,3,3,17,3,11,3],[3],[29,3],[5,3],[61],[11,3,7,3,13,3,3,7,3,11,3],[13,3],[3,16425391,3,5,3,7,3,5],[3,359,3,5,3],[727,3,272453,3,7,3,79],[83843,3,11,3,13,3],[23]]
private def rowTree255 : Cache := (row 1386770049394711 1 [] (row 841161140592673 8 [] (row 562944433201441 1 [] (row 562876939493377 9 [] (row 558547645366273 7 [] (leaf 536496105857407 4 []) .nil) (leaf 562944038416411 1 [])) (row 793702534117513 6 [] (row 642108666815617 3 [] (leaf 627417788966207 7 []) .nil) (leaf 794992907296249 7 []))) (row 1073121201225727 6 [5] (row 927985434887233 6 [] (row 927980181434377 1 [] (leaf 927872650906651 1 []) .nil) (leaf 1073118130501633 7 [])) (row 1125897758834689 1 [] (row 1125684824561929 5 [1] (leaf 1125683012976637 3 []) .nil) (leaf 1213825179628681 1 [])))) (row 7703794134487327 5 [] (row 2234203365703681 5 [5] (row 1855747994542081 2 [] (row 1688300146384897 1 [1] (leaf 1683349090861057 5 [5]) .nil) (leaf 1855974520389631 7 [])) (row 4292484804902911 9 [] (row 3217500698196481 3 [3] (leaf 2251369649123857 4 []) .nil) (leaf 5095577536774147 2 []))) (row 71494503441104929 1 [1] (row 41095346580422527 6 [] (row 40771774819762177 1 [] (leaf 11093209651881793 1 []) .nil) (leaf 61148986205342569 2 [])) (row 313351390610497831 2 [] (row 225891947359395841 2 [] (leaf 137333314667224771 3 []) .nil) (leaf 411994179687374857 1 [])))))
private def wsTree255 : List (List Nat) := [[13],[5,3,31,3,5,3,1103,3],[7],[23,3,5,3,43,3,5,3,6653],[5,3,17,3,5,3,12868291],[13,3,5,3],[947],[5,3,1031,3,5,3],[73,3,5],[3,19,3,23,3,7,3],[7,3,59,3,103,3,7],[96989,3,5,3,3],[5,3,1499,3,5,3],[8345723],[193],[5,3,11,3,5,3,27407],[269],[3,29,3,7],[306941,3,5],[7],[19,3,5,3,7],[19,3,7,3],[31,3],[],[7,3,5,3],[119653,3,13,3,1001743,3,267647],[23,3,7,3,17,3,13,3,7],[7,3],[256211,3,5,3],[13,3],[],[23,3,5,3,193,3],[101],[5],[11,3],[7,3],[70123,3],[7,3,11],[103]]
private def rowTree127 : Cache := row 536284648714369 3 [1] rowTree254 rowTree255
private def rowTree63 : Cache := row 113784397563283 2 [] rowTree126 rowTree127
private def rowTree31 : Cache := row 29860743415681 1 [] rowTree62 rowTree63
private def rowTree15 : Cache := row 5623613852819 1 [] rowTree30 rowTree31
private def rowTree7 : Cache := row 940329945343 4 [] rowTree14 rowTree15
private def rowTree3 : Cache := row 128193282733 3 [3] rowTree6 rowTree7
private def rowTree1 : Cache := row 4790148401 2 [] rowTree2 rowTree3
def table : Cache := rowTree1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000000 in
private theorem validFacts :
  (((((((validateWith rowTree128 wsTree128 = some [] ∧
  (validateWith rowTree129 wsTree129 = some [] ∧
  (0 < 1461 && checkKeep (2*1461) (2^(5+1)*1461-2) 128 ([2,5].map (fun j => 2^j*1461-1)) [23,13,5]) = true)) ∧
  ((validateWith rowTree130 wsTree130 = some [] ∧
  validateWith rowTree131 wsTree131 = some []) ∧
  ((0 < 18363 && checkKeep (2*18363) (2^(10+1)*18363-2) 128 ([7].map (fun j => 2^j*18363-1)) [5,7,41,229,5,23,7,5,19]) = true ∧
  (0 < 6541 && checkKeep (2*6541) (2^(1+1)*6541-2) 128 ([].map (fun j => 2^j*6541-1)) [103]) = true))) ∧
  (((validateWith rowTree132 wsTree132 = some [] ∧
  validateWith rowTree133 wsTree133 = some []) ∧
  ((0 < 93017 && checkKeep (2*93017) (2^(5+1)*93017-2) 128 ([2].map (fun j => 2^j*93017-1)) [3,3,67,3]) = true ∧
  validateWith rowTree134 wsTree134 = some [])) ∧
  ((validateWith rowTree135 wsTree135 = some [] ∧
  (0 < 373381 && checkKeep (2*373381) (2^(21+1)*373381-2) 128 ([11,19].map (fun j => 2^j*373381-1)) [479,3,7,3,3307,3,11,3,7,3,3,227,3,7,3,11,3,3,7]) = true) ∧
  ((0 < 206851 && checkKeep (2*206851) (2^(11+1)*206851-2) 128 ([5,7].map (fun j => 2^j*206851-1)) [23,3,7,3,3,3,7,3,3677]) = true ∧
  (0 < 46209 && checkKeep (2*46209) (2^(15+1)*46209-2) 128 ([7,15].map (fun j => 2^j*46209-1)) [13,5,43,11,7,5,7,3391,5,7,53,13,5]) = true)))) ∧
  ((((validateWith rowTree136 wsTree136 = some [] ∧
  validateWith rowTree137 wsTree137 = some []) ∧
  ((0 < 821129 && checkKeep (2*821129) (2^(5+1)*821129-2) 128 ([].map (fun j => 2^j*821129-1)) [3,5,3,19,3]) = true ∧
  validateWith rowTree138 wsTree138 = some [])) ∧
  ((validateWith rowTree139 wsTree139 = some [] ∧
  (0 < 1696593 && checkKeep (2*1696593) (2^(1+1)*1696593-2) 128 ([].map (fun j => 2^j*1696593-1)) [5]) = true) ∧
  ((0 < 1175743 && checkKeep (2*1175743) (2^(15+1)*1175743-2) 128 ([].map (fun j => 2^j*1175743-1)) [5,3,257,3,5,3,11,3,5,3,7,3,5,3,67]) = true ∧
  validateWith rowTree140 wsTree140 = some []))) ∧
  (((validateWith rowTree141 wsTree141 = some [] ∧
  (0 < 3104887 && checkKeep (2*3104887) (2^(18+1)*3104887-2) 128 ([1].map (fun j => 2^j*3104887-1)) [3,5,3,7,3,5,3,41,3,5,3,101,3,5,3,7,3]) = true) ∧
  (validateWith rowTree142 wsTree142 = some [] ∧
  validateWith rowTree143 wsTree143 = some [])) ∧
  (((0 < 5184481 && checkKeep (2*5184481) (2^(19+1)*5184481-2) 128 ([1,17].map (fun j => 2^j*5184481-1)) [3,7,3,17,3,701,3,7,3,1087,3,17,3,7,3,3,1259]) = true ∧
  (0 < 3758113 && checkKeep (2*3758113) (2^(15+1)*3758113-2) 128 ([].map (fun j => 2^j*3758113-1)) [5,3,11,3,5,3,43,3,5,3,7,3,5,3,19]) = true) ∧
  ((0 < 2279863 && checkKeep (2*2279863) (2^(18+1)*2279863-2) 128 ([3].map (fun j => 2^j*2279863-1)) [5,3,3,5,3,19,3,5,3,733,3,5,3,89,3,5,3]) = true ∧
  (0 < 584581 && checkKeep (2*584581) (2^(9+1)*584581-2) 128 ([].map (fun j => 2^j*584581-1)) [7,3,271,3,43,3,7,3,223]) = true))))) ∧
  (((((validateWith rowTree144 wsTree144 = some [] ∧
  validateWith rowTree145 wsTree145 = some []) ∧
  ((0 < 9325321 && checkKeep (2*9325321) (2^(6+1)*9325321-2) 128 ([].map (fun j => 2^j*9325321-1)) [907,3,13,3,131,3]) = true ∧
  validateWith rowTree146 wsTree146 = some [])) ∧
  ((validateWith rowTree147 wsTree147 = some [] ∧
  (0 < 13687171 && checkKeep (2*13687171) (2^(7+1)*13687171-2) 128 ([].map (fun j => 2^j*13687171-1)) [53,3,7,3,811,3,6983]) = true) ∧
  ((0 < 10753793 && checkKeep (2*10753793) (2^(8+1)*10753793-2) 128 ([].map (fun j => 2^j*10753793-1)) [3,53,3,61,3,7,3,17]) = true ∧
  validateWith rowTree148 wsTree148 = some []))) ∧
  (((validateWith rowTree149 wsTree149 = some [] ∧
  (0 < 20687917 && checkKeep (2*20687917) (2^(19+1)*20687917-2) 128 ([9].map (fun j => 2^j*20687917-1)) [89,3,5,3,263,3,5,3,3,5,3,213397,3,5,3,11,3,5]) = true) ∧
  (validateWith rowTree150 wsTree150 = some [] ∧
  validateWith rowTree151 wsTree151 = some [])) ∧
  (((0 < 30209099 && checkKeep (2*30209099) (2^(2+1)*30209099-2) 128 ([].map (fun j => 2^j*30209099-1)) [3,5]) = true ∧
  (0 < 25034561 && checkKeep (2*25034561) (2^(18+1)*25034561-2) 128 ([18].map (fun j => 2^j*25034561-1)) [3,37,3,5,3,17,3,5,3,19,3,5,3,17,3,5,3]) = true) ∧
  ((0 < 17837681 && checkKeep (2*17837681) (2^(3+1)*17837681-2) 128 ([2].map (fun j => 2^j*17837681-1)) [3,3]) = true ∧
  validateWith rowTree152 wsTree152 = some [])))) ∧
  ((((validateWith rowTree153 wsTree153 = some [] ∧
  (0 < 39539327 && checkKeep (2*39539327) (2^(11+1)*39539327-2) 128 ([6].map (fun j => 2^j*39539327-1)) [3,7,3,13,3,3,7,3,17,3]) = true) ∧
  (validateWith rowTree154 wsTree154 = some [] ∧
  validateWith rowTree155 wsTree155 = some [])) ∧
  (((0 < 53443003 && checkKeep (2*53443003) (2^(5+1)*53443003-2) 128 ([].map (fun j => 2^j*53443003-1)) [5,3,19,3,5]) = true ∧
  (0 < 47773027 && checkKeep (2*47773027) (2^(2+1)*47773027-2) 128 ([].map (fun j => 2^j*47773027-1)) [4289,3]) = true) ∧
  (validateWith rowTree156 wsTree156 = some [] ∧
  validateWith rowTree157 wsTree157 = some []))) ∧
  ((((0 < 74845821 && checkKeep (2*74845821) (2^(4+1)*74845821-2) 128 ([].map (fun j => 2^j*74845821-1)) [11,7817,7,5]) = true ∧
  validateWith rowTree158 wsTree158 = some []) ∧
  (validateWith rowTree159 wsTree159 = some [] ∧
  (0 < 99776671 && checkKeep (2*99776671) (2^(3+1)*99776671-2) 128 ([].map (fun j => 2^j*99776671-1)) [13,3,7]) = true)) ∧
  (((0 < 85345103 && checkKeep (2*85345103) (2^(2+1)*85345103-2) 128 ([].map (fun j => 2^j*85345103-1)) [3,47]) = true ∧
  (0 < 62940763 && checkKeep (2*62940763) (2^(9+1)*62940763-2) 128 ([].map (fun j => 2^j*62940763-1)) [5,3,2213,3,5,3,7,3,5]) = true) ∧
  ((0 < 36191647 && checkKeep (2*36191647) (2^(11+1)*36191647-2) 128 ([9].map (fun j => 2^j*36191647-1)) [19,3,5,3,7,3,5,3,3,5]) = true ∧
  (0 < 6589741 && checkKeep (2*6589741) (2^(19+1)*6589741-2) 128 ([3].map (fun j => 2^j*6589741-1)) [7,3,3,397,3,7,3,59,3,13,3,7,3,83,3,10687,3,7]) = true)))))) ∧
  ((((((validateWith rowTree160 wsTree160 = some [] ∧
  validateWith rowTree161 wsTree161 = some []) ∧
  ((0 < 123945821 && checkKeep (2*123945821) (2^(2+1)*123945821-2) 128 ([].map (fun j => 2^j*123945821-1)) [3,19]) = true ∧
  validateWith rowTree162 wsTree162 = some [])) ∧
  ((validateWith rowTree163 wsTree163 = some [] ∧
  (0 < 158158543 && checkKeep (2*158158543) (2^(18+1)*158158543-2) 128 ([15].map (fun j => 2^j*158158543-1)) [5,3,463,3,5,3,7,3,5,3,197,3,5,3,3,5,3]) = true) ∧
  ((0 < 148354543 && checkKeep (2*148354543) (2^(12+1)*148354543-2) 128 ([].map (fun j => 2^j*148354543-1)) [5,3,7,3,5,3,127,3,5,3,41,3]) = true ∧
  validateWith rowTree164 wsTree164 = some []))) ∧
  (((validateWith rowTree165 wsTree165 = some [] ∧
  (0 < 200777791 && checkKeep (2*200777791) (2^(6+1)*200777791-2) 128 ([3].map (fun j => 2^j*200777791-1)) [7,3,3,19,3]) = true) ∧
  (validateWith rowTree166 wsTree166 = some [] ∧
  validateWith rowTree167 wsTree167 = some [])) ∧
  (((0 < 248095277 && checkKeep (2*248095277) (2^(4+1)*248095277-2) 128 ([].map (fun j => 2^j*248095277-1)) [3,37,3,61]) = true ∧
  (0 < 222232573 && checkKeep (2*222232573) (2^(16+1)*222232573-2) 128 ([7,11].map (fun j => 2^j*222232573-1)) [5,3,15391,3,5,3,3,5,3,3,5,3,333397,3]) = true) ∧
  ((0 < 190167871 && checkKeep (2*190167871) (2^(12+1)*190167871-2) 128 ([1,7].map (fun j => 2^j*190167871-1)) [3,43,3,12479,3,3,691,3,229,3]) = true ∧
  validateWith rowTree168 wsTree168 = some [])))) ∧
  ((((validateWith rowTree169 wsTree169 = some [] ∧
  (0 < 329765143 && checkKeep (2*329765143) (2^(7+1)*329765143-2) 128 ([].map (fun j => 2^j*329765143-1)) [5,3,7,3,5,3,13]) = true) ∧
  (validateWith rowTree170 wsTree170 = some [] ∧
  validateWith rowTree171 wsTree171 = some [])) ∧
  (((0 < 418434733 && checkKeep (2*418434733) (2^(11+1)*418434733-2) 128 ([3].map (fun j => 2^j*418434733-1)) [5,3,3,5,3,101,3,5,3,13]) = true ∧
  (0 < 382332037 && checkKeep (2*382332037) (2^(13+1)*382332037-2) 128 ([13].map (fun j => 2^j*382332037-1)) [31,3,5,3,11,3,5,3,71,3,5,3]) = true) ∧
  (validateWith rowTree172 wsTree172 = some [] ∧
  validateWith rowTree173 wsTree173 = some []))) ∧
  ((((0 < 532610821 && checkKeep (2*532610821) (2^(15+1)*532610821-2) 128 ([5,13].map (fun j => 2^j*532610821-1)) [11,3,7,3,3,53,3,7,3,11,3,3,7]) = true ∧
  validateWith rowTree174 wsTree174 = some []) ∧
  (validateWith rowTree175 wsTree175 = some [] ∧
  (0 < 664961153 && checkKeep (2*664961153) (2^(1+1)*664961153-2) 128 ([].map (fun j => 2^j*664961153-1)) [3]) = true)) ∧
  (((0 < 607576063 && checkKeep (2*607576063) (2^(10+1)*607576063-2) 128 ([3].map (fun j => 2^j*607576063-1)) [5,3,3,5,3,191,3,5,3]) = true ∧
  (0 < 457517791 && checkKeep (2*457517791) (2^(4+1)*457517791-2) 128 ([].map (fun j => 2^j*457517791-1)) [41,3,43,3]) = true) ∧
  ((0 < 298457741 && checkKeep (2*298457741) (2^(6+1)*298457741-2) 128 ([].map (fun j => 2^j*298457741-1)) [3,13,3,5,3,7]) = true ∧
  validateWith rowTree176 wsTree176 = some []))))) ∧
  (((((validateWith rowTree177 wsTree177 = some [] ∧
  (0 < 843361741 && checkKeep (2*843361741) (2^(8+1)*843361741-2) 128 ([7].map (fun j => 2^j*843361741-1)) [503,3,129581,3,23,3,3]) = true) ∧
  (validateWith rowTree178 wsTree178 = some [] ∧
  validateWith rowTree179 wsTree179 = some [])) ∧
  (((0 < 1176667483 && checkKeep (2*1176667483) (2^(2+1)*1176667483-2) 128 ([].map (fun j => 2^j*1176667483-1)) [5,3]) = true ∧
  (0 < 967655671 && checkKeep (2*967655671) (2^(7+1)*967655671-2) 128 ([].map (fun j => 2^j*967655671-1)) [13921,3,613,3,47,3,23]) = true) ∧
  (validateWith rowTree180 wsTree180 = some [] ∧
  validateWith rowTree181 wsTree181 = some []))) ∧
  ((((0 < 1504927423 && checkKeep (2*1504927423) (2^(1+1)*1504927423-2) 128 ([].map (fun j => 2^j*1504927423-1)) [5]) = true ∧
  validateWith rowTree182 wsTree182 = some []) ∧
  (validateWith rowTree183 wsTree183 = some [] ∧
  (0 < 1815664507 && checkKeep (2*1815664507) (2^(9+1)*1815664507-2) 128 ([].map (fun j => 2^j*1815664507-1)) [13,3,5,3,10837,3,5,3,17]) = true)) ∧
  (((0 < 1604452351 && checkKeep (2*1604452351) (2^(7+1)*1604452351-2) 128 ([].map (fun j => 2^j*1604452351-1)) [89,3,11,3,263,3,121421]) = true ∧
  (0 < 1264273121 && checkKeep (2*1264273121) (2^(1+1)*1264273121-2) 128 ([].map (fun j => 2^j*1264273121-1)) [3]) = true) ∧
  (validateWith rowTree184 wsTree184 = some [] ∧
  validateWith rowTree185 wsTree185 = some [])))) ∧
  (((((0 < 2293849839 && checkKeep (2*2293849839) (2^(7+1)*2293849839-2) 128 ([4].map (fun j => 2^j*2293849839-1)) [11,5,7,17,5,23]) = true ∧
  validateWith rowTree186 wsTree186 = some []) ∧
  (validateWith rowTree187 wsTree187 = some [] ∧
  (0 < 2732089403 && checkKeep (2*2732089403) (2^(5+1)*2732089403-2) 128 ([].map (fun j => 2^j*2732089403-1)) [3,20443,3,28669,3]) = true)) ∧
  (((0 < 2510625281 && checkKeep (2*2510625281) (2^(2+1)*2510625281-2) 128 ([2].map (fun j => 2^j*2510625281-1)) [3]) = true ∧
  validateWith rowTree188 wsTree188 = some []) ∧
  (validateWith rowTree189 wsTree189 = some [] ∧
  (0 < 3374053411 && checkKeep (2*3374053411) (2^(19+1)*3374053411-2) 128 ([].map (fun j => 2^j*3374053411-1)) [13109,3,7,3,29,3,227,3,7,3,2003,3,5039,3,7,3,23,3,26993]) = true))) ∧
  (((validateWith rowTree190 wsTree190 = some [] ∧
  validateWith rowTree191 wsTree191 = some []) ∧
  ((0 < 4092891007 && checkKeep (2*4092891007) (2^(11+1)*4092891007-2) 128 ([].map (fun j => 2^j*4092891007-1)) [17,3,5,3,7,3,5,3,17,3,5]) = true ∧
  (0 < 3664641829 && checkKeep (2*3664641829) (2^(13+1)*3664641829-2) 128 ([3,13].map (fun j => 2^j*3664641829-1)) [1567,3,3,7,3,525839,3,11,3,7,3]) = true)) ∧
  (((0 < 3184091167 && checkKeep (2*3184091167) (2^(9+1)*3184091167-2) 128 ([].map (fun j => 2^j*3184091167-1)) [27647,3,5,3,73,3,5,3,233]) = true ∧
  (0 < 1984421431 && checkKeep (2*1984421431) (2^(5+1)*1984421431-2) 128 ([].map (fun j => 2^j*1984421431-1)) [11059,3,13,3,73]) = true) ∧
  ((0 < 767415133 && checkKeep (2*767415133) (2^(3+1)*767415133-2) 128 ([3].map (fun j => 2^j*767415133-1)) [5,3]) = true ∧
  (0 < 109013893 && checkKeep (2*109013893) (2^(7+1)*109013893-2) 128 ([3].map (fun j => 2^j*109013893-1)) [5,3,3,5,3,59]) = true))))))) ∧
  (((((((validateWith rowTree192 wsTree192 = some [] ∧
  validateWith rowTree193 wsTree193 = some []) ∧
  ((0 < 5276567551 && checkKeep (2*5276567551) (2^(11+1)*5276567551-2) 128 ([].map (fun j => 2^j*5276567551-1)) [17,3,19,3,1217,3,1861,3,11,3,557]) = true ∧
  validateWith rowTree194 wsTree194 = some [])) ∧
  ((validateWith rowTree195 wsTree195 = some [] ∧
  (0 < 6417809407 && checkKeep (2*6417809407) (2^(5+1)*6417809407-2) 128 ([].map (fun j => 2^j*6417809407-1)) [131,3,5,3,7]) = true) ∧
  ((0 < 6117335557 && checkKeep (2*6117335557) (2^(13+1)*6117335557-2) 128 ([].map (fun j => 2^j*6117335557-1)) [7,3,5,3,73,3,5,3,13,3,5,3,7]) = true ∧
  validateWith rowTree196 wsTree196 = some []))) ∧
  (((validateWith rowTree197 wsTree197 = some [] ∧
  (0 < 7320119041 && checkKeep (2*7320119041) (2^(6+1)*7320119041-2) 128 ([3].map (fun j => 2^j*7320119041-1)) [7,3,3,3089,3]) = true) ∧
  (validateWith rowTree198 wsTree198 = some [] ∧
  validateWith rowTree199 wsTree199 = some [])) ∧
  (((0 < 9551439367 && checkKeep (2*9551439367) (2^(4+1)*9551439367-2) 128 ([].map (fun j => 2^j*9551439367-1)) [17,3,5,3]) = true ∧
  (0 < 8169964321 && checkKeep (2*8169964321) (2^(14+1)*8169964321-2) 128 ([7,13].map (fun j => 2^j*8169964321-1)) [17,3,7,3,19,3,3,7,3,23,3,3]) = true) ∧
  ((0 < 6982117193 && checkKeep (2*6982117193) (2^(3+1)*6982117193-2) 128 ([].map (fun j => 2^j*6982117193-1)) [3,7,3]) = true ∧
  validateWith rowTree200 wsTree200 = some [])))) ∧
  ((((validateWith rowTree201 wsTree201 = some [] ∧
  (0 < 12278249033 && checkKeep (2*12278249033) (2^(2+1)*12278249033-2) 128 ([].map (fun j => 2^j*12278249033-1)) [3,67]) = true) ∧
  (validateWith rowTree202 wsTree202 = some [] ∧
  validateWith rowTree203 wsTree203 = some [])) ∧
  (((0 < 14222772961 && checkKeep (2*14222772961) (2^(4+1)*14222772961-2) 128 ([].map (fun j => 2^j*14222772961-1)) [13,3,1373,3]) = true ∧
  (0 < 12882796543 && checkKeep (2*12882796543) (2^(14+1)*12882796543-2) 128 ([11].map (fun j => 2^j*12882796543-1)) [5,3,7,3,5,3,13,3,5,3,3,5,3]) = true) ∧
  (validateWith rowTree204 wsTree204 = some [] ∧
  validateWith rowTree205 wsTree205 = some []))) ∧
  ((((0 < 17043546271 && checkKeep (2*17043546271) (2^(13+1)*17043546271-2) 128 ([13].map (fun j => 2^j*17043546271-1)) [41,3,67,3,13,3,877,3,5939,3,43,3]) = true ∧
  validateWith rowTree206 wsTree206 = some []) ∧
  (validateWith rowTree207 wsTree207 = some [] ∧
  (0 < 21787439131 && checkKeep (2*21787439131) (2^(5+1)*21787439131-2) 128 ([].map (fun j => 2^j*21787439131-1)) [17,3,11,3,229]) = true)) ∧
  (((0 < 19592200063 && checkKeep (2*19592200063) (2^(9+1)*19592200063-2) 128 ([7].map (fun j => 2^j*19592200063-1)) [5,3,11,3,5,3,3,5]) = true ∧
  (0 < 15651434143 && checkKeep (2*15651434143) (2^(6+1)*15651434143-2) 128 ([].map (fun j => 2^j*15651434143-1)) [5,3,1291,3,5,3]) = true) ∧
  ((0 < 10592314573 && checkKeep (2*10592314573) (2^(4+1)*10592314573-2) 128 ([].map (fun j => 2^j*10592314573-1)) [5,3,7,3]) = true ∧
  validateWith rowTree208 wsTree208 = some []))))) ∧
  (((((validateWith rowTree209 wsTree209 = some [] ∧
  (0 < 26928425947 && checkKeep (2*26928425947) (2^(4+1)*26928425947-2) 128 ([].map (fun j => 2^j*26928425947-1)) [13,3,5,3]) = true) ∧
  (validateWith rowTree210 wsTree210 = some [] ∧
  validateWith rowTree211 wsTree211 = some [])) ∧
  (((0 < 32048340781 && checkKeep (2*32048340781) (2^(4+1)*32048340781-2) 128 ([].map (fun j => 2^j*32048340781-1)) [11,3,59,3]) = true ∧
  (0 < 29054868919 && checkKeep (2*29054868919) (2^(13+1)*29054868919-2) 128 ([1,3,7].map (fun j => 2^j*29054868919-1)) [3,3,11,3,3,53,3,37,3,20289559]) = true) ∧
  (validateWith rowTree212 wsTree212 = some [] ∧
  validateWith rowTree213 wsTree213 = some []))) ∧
  ((((0 < 40486254311 && checkKeep (2*40486254311) (2^(4+1)*40486254311-2) 128 ([].map (fun j => 2^j*40486254311-1)) [3,659,3,5]) = true ∧
  validateWith rowTree214 wsTree214 = some []) ∧
  (validateWith rowTree215 wsTree215 = some [] ∧
  (0 < 51135759491 && checkKeep (2*51135759491) (2^(7+1)*51135759491-2) 128 ([].map (fun j => 2^j*51135759491-1)) [3,11,3,5,3,167,3]) = true)) ∧
  (((0 < 48266347903 && checkKeep (2*48266347903) (2^(3+1)*48266347903-2) 128 ([].map (fun j => 2^j*48266347903-1)) [5,3,5167]) = true ∧
  (0 < 37332942847 && checkKeep (2*37332942847) (2^(4+1)*37332942847-2) 128 ([].map (fun j => 2^j*37332942847-1)) [7,3,5,3]) = true) ∧
  (validateWith rowTree216 wsTree216 = some [] ∧
  validateWith rowTree217 wsTree217 = some [])))) ∧
  (((((0 < 58627107073 && checkKeep (2*58627107073) (2^(5+1)*58627107073-2) 128 ([].map (fun j => 2^j*58627107073-1)) [5,3,11,3,5]) = true ∧
  validateWith rowTree218 wsTree218 = some []) ∧
  (validateWith rowTree219 wsTree219 = some [] ∧
  (0 < 77004334591 && checkKeep (2*77004334591) (2^(5+1)*77004334591-2) 128 ([3].map (fun j => 2^j*77004334591-1)) [73,3,3,7]) = true)) ∧
  (((0 < 65488065283 && checkKeep (2*65488065283) (2^(1+1)*65488065283-2) 128 ([].map (fun j => 2^j*65488065283-1)) [5]) = true ∧
  validateWith rowTree220 wsTree220 = some []) ∧
  (validateWith rowTree221 wsTree221 = some [] ∧
  (0 < 97867593727 && checkKeep (2*97867593727) (2^(5+1)*97867593727-2) 128 ([].map (fun j => 2^j*97867593727-1)) [13,3,5,3,151]) = true))) ∧
  (((validateWith rowTree222 wsTree222 = some [] ∧
  validateWith rowTree223 wsTree223 = some []) ∧
  ((0 < 113777989417 && checkKeep (2*113777989417) (2^(3+1)*113777989417-2) 128 ([].map (fun j => 2^j*113777989417-1)) [24709,3,5]) = true ∧
  (0 < 102743670751 && checkKeep (2*102743670751) (2^(18+1)*102743670751-2) 128 ([11].map (fun j => 2^j*102743670751-1)) [13,3,7,3,146833,3,233,3,7,3,3,11,3,7,3,5303,3]) = true)) ∧
  (((0 < 84681482401 && checkKeep (2*84681482401) (2^(3+1)*84681482401-2) 128 ([1].map (fun j => 2^j*84681482401-1)) [3,2251]) = true ∧
  (0 < 55815108763 && checkKeep (2*55815108763) (2^(1+1)*55815108763-2) 128 ([].map (fun j => 2^j*55815108763-1)) [5]) = true) ∧
  ((0 < 25435235261 && checkKeep (2*25435235261) (2^(1+1)*25435235261-2) 128 ([].map (fun j => 2^j*25435235261-1)) [3]) = true ∧
  validateWith rowTree224 wsTree224 = some [])))))) ∧
  ((((((validateWith rowTree225 wsTree225 = some [] ∧
  (0 < 145997782657 && checkKeep (2*145997782657) (2^(1+1)*145997782657-2) 128 ([].map (fun j => 2^j*145997782657-1)) [29]) = true) ∧
  (validateWith rowTree226 wsTree226 = some [] ∧
  validateWith rowTree227 wsTree227 = some [])) ∧
  (((0 < 192275981251 && checkKeep (2*192275981251) (2^(5+1)*192275981251-2) 128 ([3].map (fun j => 2^j*192275981251-1)) [7,3,3,23]) = true ∧
  (0 < 156745971841 && checkKeep (2*156745971841) (2^(3+1)*156745971841-2) 128 ([].map (fun j => 2^j*156745971841-1)) [7,3,19]) = true) ∧
  (validateWith rowTree228 wsTree228 = some [] ∧
  validateWith rowTree229 wsTree229 = some []))) ∧
  ((((0 < 224783565703 && checkKeep (2*224783565703) (2^(6+1)*224783565703-2) 128 ([].map (fun j => 2^j*224783565703-1)) [5,3,71,3,5,3]) = true ∧
  validateWith rowTree230 wsTree230 = some []) ∧
  (validateWith rowTree231 wsTree231 = some [] ∧
  (0 < 272696870911 && checkKeep (2*272696870911) (2^(6+1)*272696870911-2) 128 ([].map (fun j => 2^j*272696870911-1)) [17,3,4969,3,23,3]) = true)) ∧
  (((0 < 235110737993 && checkKeep (2*235110737993) (2^(2+1)*235110737993-2) 128 ([].map (fun j => 2^j*235110737993-1)) [3,1284623]) = true ∧
  (0 < 205323893251 && checkKeep (2*205323893251) (2^(6+1)*205323893251-2) 128 ([].map (fun j => 2^j*205323893251-1)) [23,3,7,3,359,3]) = true) ∧
  (validateWith rowTree232 wsTree232 = some [] ∧
  validateWith rowTree233 wsTree233 = some [])))) ∧
  (((((0 < 339776389243 && checkKeep (2*339776389243) (2^(1+1)*339776389243-2) 128 ([].map (fun j => 2^j*339776389243-1)) [5]) = true ∧
  validateWith rowTree234 wsTree234 = some []) ∧
  (validateWith rowTree235 wsTree235 = some [] ∧
  (0 < 451673011711 && checkKeep (2*451673011711) (2^(2+1)*451673011711-2) 128 ([1].map (fun j => 2^j*451673011711-1)) [3]) = true)) ∧
  (((0 < 407763943297 && checkKeep (2*407763943297) (2^(4+1)*407763943297-2) 128 ([].map (fun j => 2^j*407763943297-1)) [7,3,5,3]) = true ∧
  validateWith rowTree236 wsTree236 = some []) ∧
  (validateWith rowTree237 wsTree237 = some [] ∧
  (0 < 597670402159 && checkKeep (2*597670402159) (2^(7+1)*597670402159-2) 128 ([].map (fun j => 2^j*597670402159-1)) [11,3,29,3,118081,3,199]) = true))) ∧
  (((validateWith rowTree238 wsTree238 = some [] ∧
  validateWith rowTree239 wsTree239 = some []) ∧
  ((0 < 822380605507 && checkKeep (2*822380605507) (2^(6+1)*822380605507-2) 128 ([].map (fun j => 2^j*822380605507-1)) [19,3,5,3,11,3]) = true ∧
  (0 < 677466079021 && checkKeep (2*677466079021) (2^(5+1)*677466079021-2) 128 ([].map (fun j => 2^j*677466079021-1)) [7,3,163,3,19]) = true)) ∧
  (((0 < 492521876533 && checkKeep (2*492521876533) (2^(2+1)*492521876533-2) 128 ([].map (fun j => 2^j*492521876533-1)) [5,3]) = true ∧
  (0 < 308231012253 && checkKeep (2*308231012253) (2^(5+1)*308231012253-2) 128 ([].map (fun j => 2^j*308231012253-1)) [5,173,17,9601,5]) = true) ∧
  (validateWith rowTree240 wsTree240 = some [] ∧
  validateWith rowTree241 wsTree241 = some []))))) ∧
  ((((((0 < 1099503239167 && checkKeep (2*1099503239167) (2^(9+1)*1099503239167-2) 128 ([].map (fun j => 2^j*1099503239167-1)) [7,3,5,3,17,3,5,3,13]) = true ∧
  validateWith rowTree242 wsTree242 = some []) ∧
  (validateWith rowTree243 wsTree243 = some [] ∧
  (0 < 1648962191957 && checkKeep (2*1648962191957) (2^(2+1)*1648962191957-2) 128 ([].map (fun j => 2^j*1648962191957-1)) [3,11]) = true)) ∧
  (((0 < 1355889982849 && checkKeep (2*1355889982849) (2^(2+1)*1355889982849-2) 128 ([].map (fun j => 2^j*1355889982849-1)) [11,3]) = true ∧
  validateWith rowTree244 wsTree244 = some []) ∧
  (validateWith rowTree245 wsTree245 = some [] ∧
  (0 < 2718213030521 && checkKeep (2*2718213030521) (2^(3+1)*2718213030521-2) 128 ([].map (fun j => 2^j*2718213030521-1)) [3,7,3]) = true))) ∧
  (((validateWith rowTree246 wsTree246 = some [] ∧
  validateWith rowTree247 wsTree247 = some []) ∧
  ((0 < 4189740595297 && checkKeep (2*4189740595297) (2^(2+1)*4189740595297-2) 128 ([].map (fun j => 2^j*4189740595297-1)) [152981,3]) = true ∧
  (0 < 3298508832767 && checkKeep (2*3298508832767) (2^(5+1)*3298508832767-2) 128 ([2].map (fun j => 2^j*3298508832767-1)) [3,3,257,3]) = true)) ∧
  (((0 < 2129759766019 && checkKeep (2*2129759766019) (2^(3+1)*2129759766019-2) 128 ([].map (fun j => 2^j*2129759766019-1)) [7,3,1231]) = true ∧
  validateWith rowTree248 wsTree248 = some []) ∧
  (validateWith rowTree249 wsTree249 = some [] ∧
  (0 < 8242645814401 && checkKeep (2*8242645814401) (2^(1+1)*8242645814401-2) 128 ([].map (fun j => 2^j*8242645814401-1)) [1999]) = true)))) ∧
  ((((validateWith rowTree250 wsTree250 = some [] ∧
  validateWith rowTree251 wsTree251 = some []) ∧
  ((0 < 17589988227073 && checkKeep (2*17589988227073) (2^(1+1)*17589988227073-2) 128 ([].map (fun j => 2^j*17589988227073-1)) [5]) = true ∧
  (0 < 12575638873087 && checkKeep (2*12575638873087) (2^(7+1)*12575638873087-2) 128 ([5].map (fun j => 2^j*12575638873087-1)) [23,3,5,3,3,5]) = true)) ∧
  ((validateWith rowTree252 wsTree252 = some [] ∧
  validateWith rowTree253 wsTree253 = some []) ∧
  ((0 < 57992123650183 && checkKeep (2*57992123650183) (2^(6+1)*57992123650183-2) 128 ([].map (fun j => 2^j*57992123650183-1)) [5,3,89,3,5,3]) = true ∧
  validateWith rowTree254 wsTree254 = some []))) ∧
  (((validateWith rowTree255 wsTree255 = some [] ∧
  (0 < 536284648714369 && checkKeep (2*536284648714369) (2^(3+1)*536284648714369-2) 128 ([1].map (fun j => 2^j*536284648714369-1)) [3,241]) = true) ∧
  ((0 < 113784397563283 && checkKeep (2*113784397563283) (2^(2+1)*113784397563283-2) 128 ([].map (fun j => 2^j*113784397563283-1)) [5,3]) = true ∧
  (0 < 29860743415681 && checkKeep (2*29860743415681) (2^(1+1)*29860743415681-2) 128 ([].map (fun j => 2^j*29860743415681-1)) [19]) = true)) ∧
  (((0 < 5623613852819 && checkKeep (2*5623613852819) (2^(1+1)*5623613852819-2) 128 ([].map (fun j => 2^j*5623613852819-1)) [3]) = true ∧
  (0 < 940329945343 && checkKeep (2*940329945343) (2^(4+1)*940329945343-2) 128 ([].map (fun j => 2^j*940329945343-1)) [5,3,67,3]) = true) ∧
  ((0 < 128193282733 && checkKeep (2*128193282733) (2^(3+1)*128193282733-2) 128 ([3].map (fun j => 2^j*128193282733-1)) [5,3]) = true ∧
  (0 < 4790148401 && checkKeep (2*4790148401) (2^(2+1)*4790148401-2) 128 ([].map (fun j => 2^j*4790148401-1)) [3,67]) = true)))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩

private theorem valid128 : Valid rowTree128 := valid_of_validateWith rowTree128 wsTree128 [] validFacts.1.1.1.1.1.1.1
private theorem valid129 : Valid rowTree129 := valid_of_validateWith rowTree129 wsTree129 [] validFacts.1.1.1.1.1.1.2.1
private theorem valid64 : Valid rowTree64 := valid_node validFacts.1.1.1.1.1.1.2.2 valid128 valid129
private theorem valid130 : Valid rowTree130 := valid_of_validateWith rowTree130 wsTree130 [] validFacts.1.1.1.1.1.2.1.1
private theorem valid131 : Valid rowTree131 := valid_of_validateWith rowTree131 wsTree131 [] validFacts.1.1.1.1.1.2.1.2
private theorem valid65 : Valid rowTree65 := valid_node validFacts.1.1.1.1.1.2.2.1 valid130 valid131
private theorem valid32 : Valid rowTree32 := valid_node validFacts.1.1.1.1.1.2.2.2 valid64 valid65
private theorem valid132 : Valid rowTree132 := valid_of_validateWith rowTree132 wsTree132 [] validFacts.1.1.1.1.2.1.1.1
private theorem valid133 : Valid rowTree133 := valid_of_validateWith rowTree133 wsTree133 [] validFacts.1.1.1.1.2.1.1.2
private theorem valid66 : Valid rowTree66 := valid_node validFacts.1.1.1.1.2.1.2.1 valid132 valid133
private theorem valid134 : Valid rowTree134 := valid_of_validateWith rowTree134 wsTree134 [] validFacts.1.1.1.1.2.1.2.2
private theorem valid135 : Valid rowTree135 := valid_of_validateWith rowTree135 wsTree135 [] validFacts.1.1.1.1.2.2.1.1
private theorem valid67 : Valid rowTree67 := valid_node validFacts.1.1.1.1.2.2.1.2 valid134 valid135
private theorem valid33 : Valid rowTree33 := valid_node validFacts.1.1.1.1.2.2.2.1 valid66 valid67
private theorem valid16 : Valid rowTree16 := valid_node validFacts.1.1.1.1.2.2.2.2 valid32 valid33
private theorem valid136 : Valid rowTree136 := valid_of_validateWith rowTree136 wsTree136 [] validFacts.1.1.1.2.1.1.1.1
private theorem valid137 : Valid rowTree137 := valid_of_validateWith rowTree137 wsTree137 [] validFacts.1.1.1.2.1.1.1.2
private theorem valid68 : Valid rowTree68 := valid_node validFacts.1.1.1.2.1.1.2.1 valid136 valid137
private theorem valid138 : Valid rowTree138 := valid_of_validateWith rowTree138 wsTree138 [] validFacts.1.1.1.2.1.1.2.2
private theorem valid139 : Valid rowTree139 := valid_of_validateWith rowTree139 wsTree139 [] validFacts.1.1.1.2.1.2.1.1
private theorem valid69 : Valid rowTree69 := valid_node validFacts.1.1.1.2.1.2.1.2 valid138 valid139
private theorem valid34 : Valid rowTree34 := valid_node validFacts.1.1.1.2.1.2.2.1 valid68 valid69
private theorem valid140 : Valid rowTree140 := valid_of_validateWith rowTree140 wsTree140 [] validFacts.1.1.1.2.1.2.2.2
private theorem valid141 : Valid rowTree141 := valid_of_validateWith rowTree141 wsTree141 [] validFacts.1.1.1.2.2.1.1.1
private theorem valid70 : Valid rowTree70 := valid_node validFacts.1.1.1.2.2.1.1.2 valid140 valid141
private theorem valid142 : Valid rowTree142 := valid_of_validateWith rowTree142 wsTree142 [] validFacts.1.1.1.2.2.1.2.1
private theorem valid143 : Valid rowTree143 := valid_of_validateWith rowTree143 wsTree143 [] validFacts.1.1.1.2.2.1.2.2
private theorem valid71 : Valid rowTree71 := valid_node validFacts.1.1.1.2.2.2.1.1 valid142 valid143
private theorem valid35 : Valid rowTree35 := valid_node validFacts.1.1.1.2.2.2.1.2 valid70 valid71
private theorem valid17 : Valid rowTree17 := valid_node validFacts.1.1.1.2.2.2.2.1 valid34 valid35
private theorem valid8 : Valid rowTree8 := valid_node validFacts.1.1.1.2.2.2.2.2 valid16 valid17
private theorem valid144 : Valid rowTree144 := valid_of_validateWith rowTree144 wsTree144 [] validFacts.1.1.2.1.1.1.1.1
private theorem valid145 : Valid rowTree145 := valid_of_validateWith rowTree145 wsTree145 [] validFacts.1.1.2.1.1.1.1.2
private theorem valid72 : Valid rowTree72 := valid_node validFacts.1.1.2.1.1.1.2.1 valid144 valid145
private theorem valid146 : Valid rowTree146 := valid_of_validateWith rowTree146 wsTree146 [] validFacts.1.1.2.1.1.1.2.2
private theorem valid147 : Valid rowTree147 := valid_of_validateWith rowTree147 wsTree147 [] validFacts.1.1.2.1.1.2.1.1
private theorem valid73 : Valid rowTree73 := valid_node validFacts.1.1.2.1.1.2.1.2 valid146 valid147
private theorem valid36 : Valid rowTree36 := valid_node validFacts.1.1.2.1.1.2.2.1 valid72 valid73
private theorem valid148 : Valid rowTree148 := valid_of_validateWith rowTree148 wsTree148 [] validFacts.1.1.2.1.1.2.2.2
private theorem valid149 : Valid rowTree149 := valid_of_validateWith rowTree149 wsTree149 [] validFacts.1.1.2.1.2.1.1.1
private theorem valid74 : Valid rowTree74 := valid_node validFacts.1.1.2.1.2.1.1.2 valid148 valid149
private theorem valid150 : Valid rowTree150 := valid_of_validateWith rowTree150 wsTree150 [] validFacts.1.1.2.1.2.1.2.1
private theorem valid151 : Valid rowTree151 := valid_of_validateWith rowTree151 wsTree151 [] validFacts.1.1.2.1.2.1.2.2
private theorem valid75 : Valid rowTree75 := valid_node validFacts.1.1.2.1.2.2.1.1 valid150 valid151
private theorem valid37 : Valid rowTree37 := valid_node validFacts.1.1.2.1.2.2.1.2 valid74 valid75
private theorem valid18 : Valid rowTree18 := valid_node validFacts.1.1.2.1.2.2.2.1 valid36 valid37
private theorem valid152 : Valid rowTree152 := valid_of_validateWith rowTree152 wsTree152 [] validFacts.1.1.2.1.2.2.2.2
private theorem valid153 : Valid rowTree153 := valid_of_validateWith rowTree153 wsTree153 [] validFacts.1.1.2.2.1.1.1.1
private theorem valid76 : Valid rowTree76 := valid_node validFacts.1.1.2.2.1.1.1.2 valid152 valid153
private theorem valid154 : Valid rowTree154 := valid_of_validateWith rowTree154 wsTree154 [] validFacts.1.1.2.2.1.1.2.1
private theorem valid155 : Valid rowTree155 := valid_of_validateWith rowTree155 wsTree155 [] validFacts.1.1.2.2.1.1.2.2
private theorem valid77 : Valid rowTree77 := valid_node validFacts.1.1.2.2.1.2.1.1 valid154 valid155
private theorem valid38 : Valid rowTree38 := valid_node validFacts.1.1.2.2.1.2.1.2 valid76 valid77
private theorem valid156 : Valid rowTree156 := valid_of_validateWith rowTree156 wsTree156 [] validFacts.1.1.2.2.1.2.2.1
private theorem valid157 : Valid rowTree157 := valid_of_validateWith rowTree157 wsTree157 [] validFacts.1.1.2.2.1.2.2.2
private theorem valid78 : Valid rowTree78 := valid_node validFacts.1.1.2.2.2.1.1.1 valid156 valid157
private theorem valid158 : Valid rowTree158 := valid_of_validateWith rowTree158 wsTree158 [] validFacts.1.1.2.2.2.1.1.2
private theorem valid159 : Valid rowTree159 := valid_of_validateWith rowTree159 wsTree159 [] validFacts.1.1.2.2.2.1.2.1
private theorem valid79 : Valid rowTree79 := valid_node validFacts.1.1.2.2.2.1.2.2 valid158 valid159
private theorem valid39 : Valid rowTree39 := valid_node validFacts.1.1.2.2.2.2.1.1 valid78 valid79
private theorem valid19 : Valid rowTree19 := valid_node validFacts.1.1.2.2.2.2.1.2 valid38 valid39
private theorem valid9 : Valid rowTree9 := valid_node validFacts.1.1.2.2.2.2.2.1 valid18 valid19
private theorem valid4 : Valid rowTree4 := valid_node validFacts.1.1.2.2.2.2.2.2 valid8 valid9
private theorem valid160 : Valid rowTree160 := valid_of_validateWith rowTree160 wsTree160 [] validFacts.1.2.1.1.1.1.1.1
private theorem valid161 : Valid rowTree161 := valid_of_validateWith rowTree161 wsTree161 [] validFacts.1.2.1.1.1.1.1.2
private theorem valid80 : Valid rowTree80 := valid_node validFacts.1.2.1.1.1.1.2.1 valid160 valid161
private theorem valid162 : Valid rowTree162 := valid_of_validateWith rowTree162 wsTree162 [] validFacts.1.2.1.1.1.1.2.2
private theorem valid163 : Valid rowTree163 := valid_of_validateWith rowTree163 wsTree163 [] validFacts.1.2.1.1.1.2.1.1
private theorem valid81 : Valid rowTree81 := valid_node validFacts.1.2.1.1.1.2.1.2 valid162 valid163
private theorem valid40 : Valid rowTree40 := valid_node validFacts.1.2.1.1.1.2.2.1 valid80 valid81
private theorem valid164 : Valid rowTree164 := valid_of_validateWith rowTree164 wsTree164 [] validFacts.1.2.1.1.1.2.2.2
private theorem valid165 : Valid rowTree165 := valid_of_validateWith rowTree165 wsTree165 [] validFacts.1.2.1.1.2.1.1.1
private theorem valid82 : Valid rowTree82 := valid_node validFacts.1.2.1.1.2.1.1.2 valid164 valid165
private theorem valid166 : Valid rowTree166 := valid_of_validateWith rowTree166 wsTree166 [] validFacts.1.2.1.1.2.1.2.1
private theorem valid167 : Valid rowTree167 := valid_of_validateWith rowTree167 wsTree167 [] validFacts.1.2.1.1.2.1.2.2
private theorem valid83 : Valid rowTree83 := valid_node validFacts.1.2.1.1.2.2.1.1 valid166 valid167
private theorem valid41 : Valid rowTree41 := valid_node validFacts.1.2.1.1.2.2.1.2 valid82 valid83
private theorem valid20 : Valid rowTree20 := valid_node validFacts.1.2.1.1.2.2.2.1 valid40 valid41
private theorem valid168 : Valid rowTree168 := valid_of_validateWith rowTree168 wsTree168 [] validFacts.1.2.1.1.2.2.2.2
private theorem valid169 : Valid rowTree169 := valid_of_validateWith rowTree169 wsTree169 [] validFacts.1.2.1.2.1.1.1.1
private theorem valid84 : Valid rowTree84 := valid_node validFacts.1.2.1.2.1.1.1.2 valid168 valid169
private theorem valid170 : Valid rowTree170 := valid_of_validateWith rowTree170 wsTree170 [] validFacts.1.2.1.2.1.1.2.1
private theorem valid171 : Valid rowTree171 := valid_of_validateWith rowTree171 wsTree171 [] validFacts.1.2.1.2.1.1.2.2
private theorem valid85 : Valid rowTree85 := valid_node validFacts.1.2.1.2.1.2.1.1 valid170 valid171
private theorem valid42 : Valid rowTree42 := valid_node validFacts.1.2.1.2.1.2.1.2 valid84 valid85
private theorem valid172 : Valid rowTree172 := valid_of_validateWith rowTree172 wsTree172 [] validFacts.1.2.1.2.1.2.2.1
private theorem valid173 : Valid rowTree173 := valid_of_validateWith rowTree173 wsTree173 [] validFacts.1.2.1.2.1.2.2.2
private theorem valid86 : Valid rowTree86 := valid_node validFacts.1.2.1.2.2.1.1.1 valid172 valid173
private theorem valid174 : Valid rowTree174 := valid_of_validateWith rowTree174 wsTree174 [] validFacts.1.2.1.2.2.1.1.2
private theorem valid175 : Valid rowTree175 := valid_of_validateWith rowTree175 wsTree175 [] validFacts.1.2.1.2.2.1.2.1
private theorem valid87 : Valid rowTree87 := valid_node validFacts.1.2.1.2.2.1.2.2 valid174 valid175
private theorem valid43 : Valid rowTree43 := valid_node validFacts.1.2.1.2.2.2.1.1 valid86 valid87
private theorem valid21 : Valid rowTree21 := valid_node validFacts.1.2.1.2.2.2.1.2 valid42 valid43
private theorem valid10 : Valid rowTree10 := valid_node validFacts.1.2.1.2.2.2.2.1 valid20 valid21
private theorem valid176 : Valid rowTree176 := valid_of_validateWith rowTree176 wsTree176 [] validFacts.1.2.1.2.2.2.2.2
private theorem valid177 : Valid rowTree177 := valid_of_validateWith rowTree177 wsTree177 [] validFacts.1.2.2.1.1.1.1.1
private theorem valid88 : Valid rowTree88 := valid_node validFacts.1.2.2.1.1.1.1.2 valid176 valid177
private theorem valid178 : Valid rowTree178 := valid_of_validateWith rowTree178 wsTree178 [] validFacts.1.2.2.1.1.1.2.1
private theorem valid179 : Valid rowTree179 := valid_of_validateWith rowTree179 wsTree179 [] validFacts.1.2.2.1.1.1.2.2
private theorem valid89 : Valid rowTree89 := valid_node validFacts.1.2.2.1.1.2.1.1 valid178 valid179
private theorem valid44 : Valid rowTree44 := valid_node validFacts.1.2.2.1.1.2.1.2 valid88 valid89
private theorem valid180 : Valid rowTree180 := valid_of_validateWith rowTree180 wsTree180 [] validFacts.1.2.2.1.1.2.2.1
private theorem valid181 : Valid rowTree181 := valid_of_validateWith rowTree181 wsTree181 [] validFacts.1.2.2.1.1.2.2.2
private theorem valid90 : Valid rowTree90 := valid_node validFacts.1.2.2.1.2.1.1.1 valid180 valid181
private theorem valid182 : Valid rowTree182 := valid_of_validateWith rowTree182 wsTree182 [] validFacts.1.2.2.1.2.1.1.2
private theorem valid183 : Valid rowTree183 := valid_of_validateWith rowTree183 wsTree183 [] validFacts.1.2.2.1.2.1.2.1
private theorem valid91 : Valid rowTree91 := valid_node validFacts.1.2.2.1.2.1.2.2 valid182 valid183
private theorem valid45 : Valid rowTree45 := valid_node validFacts.1.2.2.1.2.2.1.1 valid90 valid91
private theorem valid22 : Valid rowTree22 := valid_node validFacts.1.2.2.1.2.2.1.2 valid44 valid45
private theorem valid184 : Valid rowTree184 := valid_of_validateWith rowTree184 wsTree184 [] validFacts.1.2.2.1.2.2.2.1
private theorem valid185 : Valid rowTree185 := valid_of_validateWith rowTree185 wsTree185 [] validFacts.1.2.2.1.2.2.2.2
private theorem valid92 : Valid rowTree92 := valid_node validFacts.1.2.2.2.1.1.1.1 valid184 valid185
private theorem valid186 : Valid rowTree186 := valid_of_validateWith rowTree186 wsTree186 [] validFacts.1.2.2.2.1.1.1.2
private theorem valid187 : Valid rowTree187 := valid_of_validateWith rowTree187 wsTree187 [] validFacts.1.2.2.2.1.1.2.1
private theorem valid93 : Valid rowTree93 := valid_node validFacts.1.2.2.2.1.1.2.2 valid186 valid187
private theorem valid46 : Valid rowTree46 := valid_node validFacts.1.2.2.2.1.2.1.1 valid92 valid93
private theorem valid188 : Valid rowTree188 := valid_of_validateWith rowTree188 wsTree188 [] validFacts.1.2.2.2.1.2.1.2
private theorem valid189 : Valid rowTree189 := valid_of_validateWith rowTree189 wsTree189 [] validFacts.1.2.2.2.1.2.2.1
private theorem valid94 : Valid rowTree94 := valid_node validFacts.1.2.2.2.1.2.2.2 valid188 valid189
private theorem valid190 : Valid rowTree190 := valid_of_validateWith rowTree190 wsTree190 [] validFacts.1.2.2.2.2.1.1.1
private theorem valid191 : Valid rowTree191 := valid_of_validateWith rowTree191 wsTree191 [] validFacts.1.2.2.2.2.1.1.2
private theorem valid95 : Valid rowTree95 := valid_node validFacts.1.2.2.2.2.1.2.1 valid190 valid191
private theorem valid47 : Valid rowTree47 := valid_node validFacts.1.2.2.2.2.1.2.2 valid94 valid95
private theorem valid23 : Valid rowTree23 := valid_node validFacts.1.2.2.2.2.2.1.1 valid46 valid47
private theorem valid11 : Valid rowTree11 := valid_node validFacts.1.2.2.2.2.2.1.2 valid22 valid23
private theorem valid5 : Valid rowTree5 := valid_node validFacts.1.2.2.2.2.2.2.1 valid10 valid11
private theorem valid2 : Valid rowTree2 := valid_node validFacts.1.2.2.2.2.2.2.2 valid4 valid5
private theorem valid192 : Valid rowTree192 := valid_of_validateWith rowTree192 wsTree192 [] validFacts.2.1.1.1.1.1.1.1
private theorem valid193 : Valid rowTree193 := valid_of_validateWith rowTree193 wsTree193 [] validFacts.2.1.1.1.1.1.1.2
private theorem valid96 : Valid rowTree96 := valid_node validFacts.2.1.1.1.1.1.2.1 valid192 valid193
private theorem valid194 : Valid rowTree194 := valid_of_validateWith rowTree194 wsTree194 [] validFacts.2.1.1.1.1.1.2.2
private theorem valid195 : Valid rowTree195 := valid_of_validateWith rowTree195 wsTree195 [] validFacts.2.1.1.1.1.2.1.1
private theorem valid97 : Valid rowTree97 := valid_node validFacts.2.1.1.1.1.2.1.2 valid194 valid195
private theorem valid48 : Valid rowTree48 := valid_node validFacts.2.1.1.1.1.2.2.1 valid96 valid97
private theorem valid196 : Valid rowTree196 := valid_of_validateWith rowTree196 wsTree196 [] validFacts.2.1.1.1.1.2.2.2
private theorem valid197 : Valid rowTree197 := valid_of_validateWith rowTree197 wsTree197 [] validFacts.2.1.1.1.2.1.1.1
private theorem valid98 : Valid rowTree98 := valid_node validFacts.2.1.1.1.2.1.1.2 valid196 valid197
private theorem valid198 : Valid rowTree198 := valid_of_validateWith rowTree198 wsTree198 [] validFacts.2.1.1.1.2.1.2.1
private theorem valid199 : Valid rowTree199 := valid_of_validateWith rowTree199 wsTree199 [] validFacts.2.1.1.1.2.1.2.2
private theorem valid99 : Valid rowTree99 := valid_node validFacts.2.1.1.1.2.2.1.1 valid198 valid199
private theorem valid49 : Valid rowTree49 := valid_node validFacts.2.1.1.1.2.2.1.2 valid98 valid99
private theorem valid24 : Valid rowTree24 := valid_node validFacts.2.1.1.1.2.2.2.1 valid48 valid49
private theorem valid200 : Valid rowTree200 := valid_of_validateWith rowTree200 wsTree200 [] validFacts.2.1.1.1.2.2.2.2
private theorem valid201 : Valid rowTree201 := valid_of_validateWith rowTree201 wsTree201 [] validFacts.2.1.1.2.1.1.1.1
private theorem valid100 : Valid rowTree100 := valid_node validFacts.2.1.1.2.1.1.1.2 valid200 valid201
private theorem valid202 : Valid rowTree202 := valid_of_validateWith rowTree202 wsTree202 [] validFacts.2.1.1.2.1.1.2.1
private theorem valid203 : Valid rowTree203 := valid_of_validateWith rowTree203 wsTree203 [] validFacts.2.1.1.2.1.1.2.2
private theorem valid101 : Valid rowTree101 := valid_node validFacts.2.1.1.2.1.2.1.1 valid202 valid203
private theorem valid50 : Valid rowTree50 := valid_node validFacts.2.1.1.2.1.2.1.2 valid100 valid101
private theorem valid204 : Valid rowTree204 := valid_of_validateWith rowTree204 wsTree204 [] validFacts.2.1.1.2.1.2.2.1
private theorem valid205 : Valid rowTree205 := valid_of_validateWith rowTree205 wsTree205 [] validFacts.2.1.1.2.1.2.2.2
private theorem valid102 : Valid rowTree102 := valid_node validFacts.2.1.1.2.2.1.1.1 valid204 valid205
private theorem valid206 : Valid rowTree206 := valid_of_validateWith rowTree206 wsTree206 [] validFacts.2.1.1.2.2.1.1.2
private theorem valid207 : Valid rowTree207 := valid_of_validateWith rowTree207 wsTree207 [] validFacts.2.1.1.2.2.1.2.1
private theorem valid103 : Valid rowTree103 := valid_node validFacts.2.1.1.2.2.1.2.2 valid206 valid207
private theorem valid51 : Valid rowTree51 := valid_node validFacts.2.1.1.2.2.2.1.1 valid102 valid103
private theorem valid25 : Valid rowTree25 := valid_node validFacts.2.1.1.2.2.2.1.2 valid50 valid51
private theorem valid12 : Valid rowTree12 := valid_node validFacts.2.1.1.2.2.2.2.1 valid24 valid25
private theorem valid208 : Valid rowTree208 := valid_of_validateWith rowTree208 wsTree208 [] validFacts.2.1.1.2.2.2.2.2
private theorem valid209 : Valid rowTree209 := valid_of_validateWith rowTree209 wsTree209 [] validFacts.2.1.2.1.1.1.1.1
private theorem valid104 : Valid rowTree104 := valid_node validFacts.2.1.2.1.1.1.1.2 valid208 valid209
private theorem valid210 : Valid rowTree210 := valid_of_validateWith rowTree210 wsTree210 [] validFacts.2.1.2.1.1.1.2.1
private theorem valid211 : Valid rowTree211 := valid_of_validateWith rowTree211 wsTree211 [] validFacts.2.1.2.1.1.1.2.2
private theorem valid105 : Valid rowTree105 := valid_node validFacts.2.1.2.1.1.2.1.1 valid210 valid211
private theorem valid52 : Valid rowTree52 := valid_node validFacts.2.1.2.1.1.2.1.2 valid104 valid105
private theorem valid212 : Valid rowTree212 := valid_of_validateWith rowTree212 wsTree212 [] validFacts.2.1.2.1.1.2.2.1
private theorem valid213 : Valid rowTree213 := valid_of_validateWith rowTree213 wsTree213 [] validFacts.2.1.2.1.1.2.2.2
private theorem valid106 : Valid rowTree106 := valid_node validFacts.2.1.2.1.2.1.1.1 valid212 valid213
private theorem valid214 : Valid rowTree214 := valid_of_validateWith rowTree214 wsTree214 [] validFacts.2.1.2.1.2.1.1.2
private theorem valid215 : Valid rowTree215 := valid_of_validateWith rowTree215 wsTree215 [] validFacts.2.1.2.1.2.1.2.1
private theorem valid107 : Valid rowTree107 := valid_node validFacts.2.1.2.1.2.1.2.2 valid214 valid215
private theorem valid53 : Valid rowTree53 := valid_node validFacts.2.1.2.1.2.2.1.1 valid106 valid107
private theorem valid26 : Valid rowTree26 := valid_node validFacts.2.1.2.1.2.2.1.2 valid52 valid53
private theorem valid216 : Valid rowTree216 := valid_of_validateWith rowTree216 wsTree216 [] validFacts.2.1.2.1.2.2.2.1
private theorem valid217 : Valid rowTree217 := valid_of_validateWith rowTree217 wsTree217 [] validFacts.2.1.2.1.2.2.2.2
private theorem valid108 : Valid rowTree108 := valid_node validFacts.2.1.2.2.1.1.1.1 valid216 valid217
private theorem valid218 : Valid rowTree218 := valid_of_validateWith rowTree218 wsTree218 [] validFacts.2.1.2.2.1.1.1.2
private theorem valid219 : Valid rowTree219 := valid_of_validateWith rowTree219 wsTree219 [] validFacts.2.1.2.2.1.1.2.1
private theorem valid109 : Valid rowTree109 := valid_node validFacts.2.1.2.2.1.1.2.2 valid218 valid219
private theorem valid54 : Valid rowTree54 := valid_node validFacts.2.1.2.2.1.2.1.1 valid108 valid109
private theorem valid220 : Valid rowTree220 := valid_of_validateWith rowTree220 wsTree220 [] validFacts.2.1.2.2.1.2.1.2
private theorem valid221 : Valid rowTree221 := valid_of_validateWith rowTree221 wsTree221 [] validFacts.2.1.2.2.1.2.2.1
private theorem valid110 : Valid rowTree110 := valid_node validFacts.2.1.2.2.1.2.2.2 valid220 valid221
private theorem valid222 : Valid rowTree222 := valid_of_validateWith rowTree222 wsTree222 [] validFacts.2.1.2.2.2.1.1.1
private theorem valid223 : Valid rowTree223 := valid_of_validateWith rowTree223 wsTree223 [] validFacts.2.1.2.2.2.1.1.2
private theorem valid111 : Valid rowTree111 := valid_node validFacts.2.1.2.2.2.1.2.1 valid222 valid223
private theorem valid55 : Valid rowTree55 := valid_node validFacts.2.1.2.2.2.1.2.2 valid110 valid111
private theorem valid27 : Valid rowTree27 := valid_node validFacts.2.1.2.2.2.2.1.1 valid54 valid55
private theorem valid13 : Valid rowTree13 := valid_node validFacts.2.1.2.2.2.2.1.2 valid26 valid27
private theorem valid6 : Valid rowTree6 := valid_node validFacts.2.1.2.2.2.2.2.1 valid12 valid13
private theorem valid224 : Valid rowTree224 := valid_of_validateWith rowTree224 wsTree224 [] validFacts.2.1.2.2.2.2.2.2
private theorem valid225 : Valid rowTree225 := valid_of_validateWith rowTree225 wsTree225 [] validFacts.2.2.1.1.1.1.1.1
private theorem valid112 : Valid rowTree112 := valid_node validFacts.2.2.1.1.1.1.1.2 valid224 valid225
private theorem valid226 : Valid rowTree226 := valid_of_validateWith rowTree226 wsTree226 [] validFacts.2.2.1.1.1.1.2.1
private theorem valid227 : Valid rowTree227 := valid_of_validateWith rowTree227 wsTree227 [] validFacts.2.2.1.1.1.1.2.2
private theorem valid113 : Valid rowTree113 := valid_node validFacts.2.2.1.1.1.2.1.1 valid226 valid227
private theorem valid56 : Valid rowTree56 := valid_node validFacts.2.2.1.1.1.2.1.2 valid112 valid113
private theorem valid228 : Valid rowTree228 := valid_of_validateWith rowTree228 wsTree228 [] validFacts.2.2.1.1.1.2.2.1
private theorem valid229 : Valid rowTree229 := valid_of_validateWith rowTree229 wsTree229 [] validFacts.2.2.1.1.1.2.2.2
private theorem valid114 : Valid rowTree114 := valid_node validFacts.2.2.1.1.2.1.1.1 valid228 valid229
private theorem valid230 : Valid rowTree230 := valid_of_validateWith rowTree230 wsTree230 [] validFacts.2.2.1.1.2.1.1.2
private theorem valid231 : Valid rowTree231 := valid_of_validateWith rowTree231 wsTree231 [] validFacts.2.2.1.1.2.1.2.1
private theorem valid115 : Valid rowTree115 := valid_node validFacts.2.2.1.1.2.1.2.2 valid230 valid231
private theorem valid57 : Valid rowTree57 := valid_node validFacts.2.2.1.1.2.2.1.1 valid114 valid115
private theorem valid28 : Valid rowTree28 := valid_node validFacts.2.2.1.1.2.2.1.2 valid56 valid57
private theorem valid232 : Valid rowTree232 := valid_of_validateWith rowTree232 wsTree232 [] validFacts.2.2.1.1.2.2.2.1
private theorem valid233 : Valid rowTree233 := valid_of_validateWith rowTree233 wsTree233 [] validFacts.2.2.1.1.2.2.2.2
private theorem valid116 : Valid rowTree116 := valid_node validFacts.2.2.1.2.1.1.1.1 valid232 valid233
private theorem valid234 : Valid rowTree234 := valid_of_validateWith rowTree234 wsTree234 [] validFacts.2.2.1.2.1.1.1.2
private theorem valid235 : Valid rowTree235 := valid_of_validateWith rowTree235 wsTree235 [] validFacts.2.2.1.2.1.1.2.1
private theorem valid117 : Valid rowTree117 := valid_node validFacts.2.2.1.2.1.1.2.2 valid234 valid235
private theorem valid58 : Valid rowTree58 := valid_node validFacts.2.2.1.2.1.2.1.1 valid116 valid117
private theorem valid236 : Valid rowTree236 := valid_of_validateWith rowTree236 wsTree236 [] validFacts.2.2.1.2.1.2.1.2
private theorem valid237 : Valid rowTree237 := valid_of_validateWith rowTree237 wsTree237 [] validFacts.2.2.1.2.1.2.2.1
private theorem valid118 : Valid rowTree118 := valid_node validFacts.2.2.1.2.1.2.2.2 valid236 valid237
private theorem valid238 : Valid rowTree238 := valid_of_validateWith rowTree238 wsTree238 [] validFacts.2.2.1.2.2.1.1.1
private theorem valid239 : Valid rowTree239 := valid_of_validateWith rowTree239 wsTree239 [] validFacts.2.2.1.2.2.1.1.2
private theorem valid119 : Valid rowTree119 := valid_node validFacts.2.2.1.2.2.1.2.1 valid238 valid239
private theorem valid59 : Valid rowTree59 := valid_node validFacts.2.2.1.2.2.1.2.2 valid118 valid119
private theorem valid29 : Valid rowTree29 := valid_node validFacts.2.2.1.2.2.2.1.1 valid58 valid59
private theorem valid14 : Valid rowTree14 := valid_node validFacts.2.2.1.2.2.2.1.2 valid28 valid29
private theorem valid240 : Valid rowTree240 := valid_of_validateWith rowTree240 wsTree240 [] validFacts.2.2.1.2.2.2.2.1
private theorem valid241 : Valid rowTree241 := valid_of_validateWith rowTree241 wsTree241 [] validFacts.2.2.1.2.2.2.2.2
private theorem valid120 : Valid rowTree120 := valid_node validFacts.2.2.2.1.1.1.1.1 valid240 valid241
private theorem valid242 : Valid rowTree242 := valid_of_validateWith rowTree242 wsTree242 [] validFacts.2.2.2.1.1.1.1.2
private theorem valid243 : Valid rowTree243 := valid_of_validateWith rowTree243 wsTree243 [] validFacts.2.2.2.1.1.1.2.1
private theorem valid121 : Valid rowTree121 := valid_node validFacts.2.2.2.1.1.1.2.2 valid242 valid243
private theorem valid60 : Valid rowTree60 := valid_node validFacts.2.2.2.1.1.2.1.1 valid120 valid121
private theorem valid244 : Valid rowTree244 := valid_of_validateWith rowTree244 wsTree244 [] validFacts.2.2.2.1.1.2.1.2
private theorem valid245 : Valid rowTree245 := valid_of_validateWith rowTree245 wsTree245 [] validFacts.2.2.2.1.1.2.2.1
private theorem valid122 : Valid rowTree122 := valid_node validFacts.2.2.2.1.1.2.2.2 valid244 valid245
private theorem valid246 : Valid rowTree246 := valid_of_validateWith rowTree246 wsTree246 [] validFacts.2.2.2.1.2.1.1.1
private theorem valid247 : Valid rowTree247 := valid_of_validateWith rowTree247 wsTree247 [] validFacts.2.2.2.1.2.1.1.2
private theorem valid123 : Valid rowTree123 := valid_node validFacts.2.2.2.1.2.1.2.1 valid246 valid247
private theorem valid61 : Valid rowTree61 := valid_node validFacts.2.2.2.1.2.1.2.2 valid122 valid123
private theorem valid30 : Valid rowTree30 := valid_node validFacts.2.2.2.1.2.2.1.1 valid60 valid61
private theorem valid248 : Valid rowTree248 := valid_of_validateWith rowTree248 wsTree248 [] validFacts.2.2.2.1.2.2.1.2
private theorem valid249 : Valid rowTree249 := valid_of_validateWith rowTree249 wsTree249 [] validFacts.2.2.2.1.2.2.2.1
private theorem valid124 : Valid rowTree124 := valid_node validFacts.2.2.2.1.2.2.2.2 valid248 valid249
private theorem valid250 : Valid rowTree250 := valid_of_validateWith rowTree250 wsTree250 [] validFacts.2.2.2.2.1.1.1.1
private theorem valid251 : Valid rowTree251 := valid_of_validateWith rowTree251 wsTree251 [] validFacts.2.2.2.2.1.1.1.2
private theorem valid125 : Valid rowTree125 := valid_node validFacts.2.2.2.2.1.1.2.1 valid250 valid251
private theorem valid62 : Valid rowTree62 := valid_node validFacts.2.2.2.2.1.1.2.2 valid124 valid125
private theorem valid252 : Valid rowTree252 := valid_of_validateWith rowTree252 wsTree252 [] validFacts.2.2.2.2.1.2.1.1
private theorem valid253 : Valid rowTree253 := valid_of_validateWith rowTree253 wsTree253 [] validFacts.2.2.2.2.1.2.1.2
private theorem valid126 : Valid rowTree126 := valid_node validFacts.2.2.2.2.1.2.2.1 valid252 valid253
private theorem valid254 : Valid rowTree254 := valid_of_validateWith rowTree254 wsTree254 [] validFacts.2.2.2.2.1.2.2.2
private theorem valid255 : Valid rowTree255 := valid_of_validateWith rowTree255 wsTree255 [] validFacts.2.2.2.2.2.1.1.1
private theorem valid127 : Valid rowTree127 := valid_node validFacts.2.2.2.2.2.1.1.2 valid254 valid255
private theorem valid63 : Valid rowTree63 := valid_node validFacts.2.2.2.2.2.1.2.1 valid126 valid127
private theorem valid31 : Valid rowTree31 := valid_node validFacts.2.2.2.2.2.1.2.2 valid62 valid63
private theorem valid15 : Valid rowTree15 := valid_node validFacts.2.2.2.2.2.2.1.1 valid30 valid31
private theorem valid7 : Valid rowTree7 := valid_node validFacts.2.2.2.2.2.2.1.2 valid14 valid15
private theorem valid3 : Valid rowTree3 := valid_node validFacts.2.2.2.2.2.2.2.1 valid6 valid7
private theorem valid1 : Valid rowTree1 := valid_node validFacts.2.2.2.2.2.2.2.2 valid2 valid3

theorem all_checked : Valid table := valid1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p => lo-1 < p && p ≤ hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d % 3 != 0
  | _ :: _ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1 < 2*d then [] else
  if d = 0 then [] else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p => !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661 < lo then scan (lo-1) hi (fun _ => true) 128 (2*d)
    else scan (lo-1) hi fixedOK 128 (2*d)
  match lookup d table with
  | some (H, ps) =>
    if hi ≤ H then
      if 661 < lo then window lo hi ps
      else ps.filter (fun p => lo-1 < p && p ≤ hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [], d => emitRow d
  | c :: cs, d =>
    let left := walk emitRow H cs d
    let z := c * d
    if z ≤ H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n) = valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n % 3 = 0
    · have f : (2*n) % 3 = 0 := by omega
      simp only [e, f, if_pos, show 2*n/3 = 2*(n/3) by omega, ih]
    · have f : (2*n) % 3 ≠ 0 := by omega
      simp only [e, f, if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z = 0
  · simp [h]
  · simp only [validShape, Nat.sub_add_cancel (by omega : 1 ≤ 2*z), Nat.sub_add_cancel (by omega : 1 ≤ z), val_double]

private theorem far_fixed (present : Bool) {p : Nat} (large : 661 < p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r ≤ 661))) = true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d ≠ 0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape, Nat.sub_add_cancel (by omega : 1 ≤ 2*d), val_double]
    change (d % 3 != 0) = (valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d % 3 = 0 <;> simp [e]

private theorem shape_of_mem_doubles (parts : List Nat) {hi : Nat} :
    ∀ k z p, 0 < z → p ∈ (doubles (hi+1) k z).map (fun x => x - 1) →
      validShape parts p = validShape parts (z - 1) := by
  intro k
  induction k with
  | zero => intro _ _ _ h; simp [doubles] at h
  | succ k ih =>
    intro z p hz hp
    by_cases h : z ≤ hi + 1
    · simp only [doubles, h, if_true, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | htail
      · rfl
      · exact (ih (2*z) p (by omega) htail).trans (shape_double parts z)
    · simp only [doubles, h, if_false, List.map_nil, List.not_mem_nil] at hp

private theorem row_bounds (present : Bool) (s : Node) (lo hi d p : Nat)
    (hp : p ∈ row present s lo hi d) : lo ≤ p ∧ p ≤ hi := by
  unfold row at hp
  split at hp
  · simp at hp
  split at hp
  · simp at hp
  dsimp only at hp
  split at hp
  · simp at hp
  split at hp
  · split at hp
    · split at hp
      · simp only [window, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
      · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
    · split at hp
      · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
      · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
  · split at hp
    · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
    · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega

private theorem row_complete (present : Bool) (s : Node) (lo hi d p : Nat)
    (hd : 0 < d) (hmem : p ∈ (doubles (hi+1) 128 (2*d)).map (fun x => x - 1))
    (hlo : lo - 1 < p) (hhi : p ≤ hi) (hpr : p.Prime)
    (hexcl : (excluded present).contains p = false) (hsh : validShape s.parts p = true) :
    p ∈ row present s lo hi d := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  have hxb := doubles_le hx
  have h2d : ¬ (hi + 1 < 2 * d) := by omega
  have hd0 : d ≠ 0 := by omega
  have hsh0 : rowShape s.parts d = true := by
    rw [shape_at d hd0 s.parts]
    have hmap : x - 1 ∈ (doubles (hi+1) 128 (2*d)).map (fun y => y - 1) := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [← shape_of_mem_doubles s.parts 128 (2*d) (x - 1) (by omega) hmap]
    exact hsh
  unfold row
  simp only [h2d, hd0, hsh0, Bool.not_true, Bool.false_eq_true, if_false]
  cases hlu : lookup d table with
  | none =>
    dsimp only
    split
    · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, trivial⟩
    · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, by simpa using hexcl⟩
  | some val =>
    obtain ⟨H, ps⟩ := val
    dsimp only
    by_cases hfit : hi ≤ H
    · simp only [hfit, if_true]
      have hxH : x ∈ doubles (H+1) 128 (2*d) := doubles_mono (by omega) 128 (2*d) x hx
      have hps : x - 1 ∈ ps := all_checked d H ps hlu (x - 1) (List.mem_map.mpr ⟨x, hxH, rfl⟩) hpr
      split
      · simp only [window, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hps, hlo, hhi⟩
      · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hps, ⟨hlo, hhi⟩, by simpa using hexcl⟩
    · simp only [hfit, if_false]
      split
      · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, trivial⟩
      · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, by simpa using hexcl⟩

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀ c ∈ xs, 0 < c)
    {u : Nat} (mem : u ∈ products U xs) : 0 < u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1 ≤ U
    · simp [products, hu] at mem; omega
    · simp [products, hu] at mem
  | cons c cs ih =>
    rw [products, List.mem_append] at mem
    have tail : ∀ r ∈ cs, 0 < r := fun r hr => positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left | right
    · exact ih tail left
    · obtain ⟨v, hv, eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [← eq]; exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀ x, check x = false → f x = []) :
    (xs.filter check).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h, ih, empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H ≤ U) (up : 0 < U)
    (dead : ∀ k, H < k → emitRow k = []) (xs : List Nat) (positive : ∀ c ∈ xs, 0 < c)
    (d : Nat) (dpos : 0 < d) :
    walk emitRow H xs d = (products U xs).flatMap (fun u => emitRow (d * u)) := by
  induction xs generalizing d with
  | nil => simp [walk, products, show 1 ≤ U by omega]
  | cons c cs ih =>
    have tail : ∀ r ∈ cs, 0 < r := fun r hr => positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk, products, List.flatMap_append, ih tail d dpos]
    have ignored (x : Nat) (no : decide (x ≤ U) = false) : emitRow (d * x) = [] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x ≤ d * x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1 ≤ d by omega)
      omega
    rw [flat_filter _ _ _ ignored, List.flatMap_map]
    by_cases yes : c * d ≤ H
    · rw [if_pos yes, ih tail (c * d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x => emitRow (d * (c * x))) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c * d) (show 1 ≤ x by omega)
        calc
          H < c * d := Nat.lt_of_not_ge yes
          _ ≤ (c * d) * x := by simpa only [mul_one] using le
          _ = d * (c * x) := by ac_rfl
      rw [empty, List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _ :: _ => (List.range (s.parts.sum + 1)).flatMap (fun j => row present s lo hi (3^j * d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d = (List.range (s.parts.sum + 1)).flatMap (fun j => row present s lo hi (3^j * d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp
  | cons j js => rfl

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi + 1) / 2 < d) :
    emit present s lo hi d = [] := by
  have out : hi + 1 < 2 * d := by omega
  unfold emit
  split
  · simp only [row, out, if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1 ≤ 3 ^ x := Nat.one_le_pow x 3 (by decide)
    have le : d ≤ 3 ^ x * d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row, show hi + 1 < 2 * (3 ^ x * d) by omega, if_true]

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d => (List.range (s.parts.sum+1)).flatMap
    (fun j => row present s lo hi (3^j * d)))
  all.insertionSort (· ≤ ·)

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (· ≤ ·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi = choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀ r ∈ s.openPrimes, 0 < r := by
      intro r hr
      by_contra! no
      have eq : r = 0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul, choicesRow, emit_eq]

theorem choices_pairwise (present : Bool) (s : Node) (lo hi : Nat) :
    (choices present s lo hi).Pairwise (· ≤ ·) := by
  rw [choices_eq, choicesRow]
  exact List.pairwise_insertionSort _ _

theorem choices_bounds (present : Bool) (s : Node) (lo hi p : Nat)
    (hp : p ∈ choices present s lo hi) : lo ≤ p ∧ p ≤ hi := by
  rw [choices_eq, choicesRow, List.mem_insertionSort, List.mem_flatMap] at hp
  obtain ⟨d, _, hj⟩ := hp
  obtain ⟨j, _, hrow⟩ := List.mem_flatMap.mp hj
  exact row_bounds present s lo hi (3^j * d) p hrow

theorem choices_complete (present : Bool) (s : Node) (lo hi p : Nat)
    (hpos : ∀ r ∈ s.openPrimes, 0 < r)
    (raw : p ∈ Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (hpr : p.Prime)
    (hexcl : (excluded present).contains p = false)
    (hsh : validShape s.parts p = true) :
    p ∈ choices present s lo hi := by
  rw [choices_eq, choicesRow, List.mem_insertionSort, List.mem_flatMap]
  simp only [Core243Event.candidates, Core243Event.shifts, List.mem_filter, List.mem_map,
    List.mem_flatMap, decide_eq_true_eq] at raw
  obtain ⟨⟨x, ⟨d, hd, j, hj, hx⟩, rfl⟩, hlo, hhi⟩ := raw
  have hdpos : 0 < d := products_pos hpos hd
  have h3d : 0 < 3^j * d := Nat.mul_pos (Nat.pow_pos (by decide)) hdpos
  refine ⟨d, hd, List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩
  exact row_complete present s lo hi (3^j * d) (x - 1) h3d (List.mem_map.mpr ⟨x, hx, rfl⟩) hlo hhi hpr hexcl hsh

end Fast
end RowCache

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  RowCache.Fast.choices present s lo hi

end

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
    exact RowCache.Fast.choices_pairwise present s lo hi
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hb := RowCache.Fast.choices_bounds present s lo hi p hp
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
  have ef : (excluded present).contains p=false := by simpa using excludedP
  have hpos : ∀ q ∈ s.openPrimes, 0 < q := fun q hq => by
    have := (r.state.old q (List.mem_toFinset.mpr hq)).2; omega
  exact RowCache.Fast.choices_complete present s lo hi p hpos raw (r.state.future p hp).1 ef (shape_ok r hp limit)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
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
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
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
    lo≤p ∧ p≤hi :=
  RowCache.Fast.choices_bounds present s lo hi p h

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
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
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

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound

namespace OMA.ElevenCensusReplay


def children (present : Bool) (s : Node) : Option (List Node) :=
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
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else
    some (ps.map (after s))

theorem one_layer (present : Bool) (k : ℕ) (s : Node) :
    run present (k+1) s = ((children present s).map (fun xs => xs.all (run present k))).getD false := by
  by_cases o : 2*s.denominator ≤ 2^s.twos
  · simp only [run,children,if_pos o]; rfl
  by_cases g : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos
  · simp only [run,children,if_neg o,if_pos g]; rfl
  by_cases b : 2^128 ≤ ceiling s+1
  · simp only [run,children,if_neg o,if_neg g,if_pos b]; rfl
  by_cases u : ceiling s < floor s
  · simp only [run,children,if_neg o,if_neg g,if_neg b,if_pos u]; rfl
  cases h : choices present s (floor s) (ceiling s) with
  | nil => simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]; rfl
  | cons p tail =>
    simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]
    split <;> simp_all [List.all_map,Function.comp_def]

theorem link {present : Bool} {k : ℕ} {s : Node} {xs : List Node}
    (layer : children present s = some xs) (rest : xs.all (run present k) = true) :
    run present (k+1) s = true := by
  rw [one_layer,layer]
  exact rest

def cutRun (present : Bool) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s => if refs.contains (k+1,s) then true else
      match children present s with
      | none => false
      | some xs => xs.all (cutRun present refs k)

theorem cut_sound {present : Bool} {refs : List (ℕ × Node)}
    (known : ∀ z∈refs,run present z.1 z.2 = true) :
    ∀ k s, cutRun present refs k s = true → run present k s = true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known (k+1,s) seen
    · have skip : refs.contains (k+1,s) = false := by simpa using seen
      cases next : children present s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        apply link next
        have all : xs.all (cutRun present refs k) = true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact List.all_eq_true.mpr (fun q hq => ih q (List.all_eq_true.mp all q hq))

end OMA.ElevenCensusReplay


/- Reuse the proven remaining-weight cap on progressively shorter candidate
lists. A larger supplier horizon sharpens this cap while the next prime still
obeys the original smaller horizon. -/
namespace OMA.ElevenWideSuffix
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap

def prune (s : Node) (x scan : ℕ) (xs : List ℕ) : Bool :=
  let v := cap (x::xs) s x scan
  decide (2^s.twos*v.numerator*(threshold+1)  <  s.denominator*v.denominator*(2*threshold))

def keep (s : Node) (hi scan : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if hi < x || prune s x scan xs then [] else x :: keep s hi scan xs

private theorem no_prune {present a s S x xs scan} (r : Realizes present a s S)
    (ha : 262 ≤ a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p ≤ scan) : prune s x scan xs=false := by
  let v := cap (x::xs) s x scan
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have h := cap_sound r.state cat r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  change W  ≤  (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W  ≤  v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold  ≤  N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)  ≤  N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _  ≤  (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _  ≤  (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  rw [prune,decide_eq_false_iff_not]
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

private theorem mem_keep {present a s S hi scan p} (r : Realizes present a s S)
    (ha : 262 ≤ a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hiP : p ≤ hi) (wide : hi ≤ scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x ≤ p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

def run (present : Bool) (scale : ℕ) : ℕ → Node → Bool
  | 0, _ => false
  | k+1,s =>
    let N := 2^s.twos
    let D := s.denominator
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*D ≤ N then true else
    if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then false else
    (keep s hi scan (choices present s (floor s) scan)).all (fun p => run present scale k (after s p))

/-- A successful replay excludes the underlying exact balance at any scale. -/
theorem run_sound {present a s S} (ha : 262 ≤ a) (scale fuel : ℕ)
    (r : Realizes present a s S) : run present scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi ≤ scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos) || decide (2^128 ≤ scan+1)
      then false else (keep s hi scan (choices present s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos ∨ 2^128 ≤ scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p ≤ scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=present) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenWideSuffix

/- Independent kernel-checked checkpoints for the extended-horizon pair search. -/
namespace OMA.ElevenWideSuffix
open ElevenCensusReplay hiding run children one_layer link cutRun cut_sound

def children (present : Bool) (scale : ℕ) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  let hi := ceiling s
  let scan := max hi (scale*hi)
  if 2*D ≤ N then some [] else
  if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then none else
  some ((keep s hi scan (choices present s (floor s) scan)).map (after s))

theorem one_layer (present : Bool) (scale k : ℕ) (s : Node) :
    run present scale (k+1) s =
      ((children present scale s).map (fun xs => xs.all (run present scale k))).getD false := by
  simp only [run, children]
  split
  · rfl
  · split
    · rfl
    · simp [List.all_map, Function.comp_def]

def cutRun (present : Bool) (scale : ℕ) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0,s => refs.contains (0,s)
  | k+1,s => if refs.contains (k+1,s) then true else
      match children present scale s with
      | none => false
      | some xs => xs.all (cutRun present scale refs k)

theorem cut_sound {present : Bool} {scale : ℕ} {refs : List (ℕ × Node)}
    (known : ∀z∈refs,run present scale z.1 z.2=true) :
    ∀ k s, cutRun present scale refs k s=true → run present scale k s=true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known _ seen
    · have skip : refs.contains (k+1,s)=false := by simpa using seen
      cases next : children present scale s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        rw [one_layer,next]
        apply List.all_eq_true.mpr
        have all : xs.all (cutRun present scale refs k)=true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact fun q hq => ih q (List.all_eq_true.mp all q hq)

end OMA.ElevenWideSuffix


namespace OMA.ElevenPair3153
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

def root (parts : List ℕ) : Node := ⟨[37,31,53],parts,257*3^2*37*31*53,28,54⟩

private theorem partition_two (R : Finset ℕ) (total : ∑ r ∈ R, cost r = 2) :
    encode (partition R) = [2] ∨ encode (partition R) = [1,1] := by
  have hv := (partition_value R (bounded_cost (by omega))).trans total
  generalize partition R = v at hv ⊢
  obtain ⟨s,t,u,f,g⟩ := v
  change s+2*t+3*u+4*f+5*g=2 at hv
  have hu : u=0 := by omega
  have hf : f=0 := by omega
  have hg : g=0 := by omega
  have h : (s=0 ∧ t=1 ∧ u=0 ∧ f=0 ∧ g=0) ∨ (s=2 ∧ t=0 ∧ u=0 ∧ f=0 ∧ g=0) := by
    by_cases ht : t=0
    · right; omega
    · left; omega
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide

private theorem encoded_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 2)
    (j : ℕ) (hj : 0<j) : (encode (partition R)).count j = count R j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count R j=0 := by
      apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr; obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hr
      exact ne (cost r) (bounded_cost (by omega : ∑ r∈R,cost r≤5) r hr) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem v3_54 : (53+1 : ℕ).factorization 3 = 3 := by
  have h54 : (53+1 : ℕ) = 3^3 * 2 := by decide
  rw [h54, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]

private theorem realized {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 53<r ∧ r.Prime ∧ r≠2 ∧
      r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal0 : (2^a+1)*2^27*(53+1)*(∏ r ∈ R,(r+1))=2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R,r))
    (no257 : ∀ r ∈ R, ¬ 257 ∣ r+1) (total0 : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5) :
    Realizes true a (root (encode (partition R))) R := by
  have total : ∑ r ∈ R, cost r = 2 := by
    have h3 := v3_54; change ∑ r ∈ R, (r+1).factorization 3 = 2; omega
  have bal : (2^a+1)*2^28*(∏ r ∈ R,(r+1))=2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R,r) := by
    have h27 : 27 * ((2^a+1)*2^28*(∏ r ∈ R,(r+1))) = 27 * (2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R,r)) := by
      have hL : 27 * ((2^a+1)*2^28*(∏ r ∈ R,(r+1))) = (2^a+1)*2^27*(53+1)*(∏ r ∈ R,(r+1)) := by ring
      have hR : 27 * (2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R,r)) = 2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R,r) := by ring
      rw [hL, hR, bal0]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27) h27
  let parts := encode (partition R)
  have kinds := partition_two R total
  have complete : parts.sum=2 := by rcases kinds with h|h <;> simp [parts,h]
  have positive : 0∉parts := by rcases kinds with h|h <;> simp [parts,h]
  let O := ([37,31,53] : List ℕ).toFinset
  have den : denominator 2 O=3^2*257*37*31*53 := by decide
  have state : State a 28 2 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,no257,total,?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    · apply disjoint_left.mpr; intro r hr hR; have hlt := (pr r hR).1
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr; omega
    · simpa only [den] using bal
  have fixed : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr; intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)
  change Realizes true a (root parts) R
  refine ⟨?_,?_,(by decide : ([37,31,53] : List ℕ).Nodup),positive,encoded_counts total,?_,?_,fixed,(by decide : 2≤54)⟩
  · change State a 28 parts.sum O R; rwa [complete]
  · change 257*3^2*37*31*53=denominator parts.sum O; rw [complete,den]; decide
  · change parts.sum≤5; omega
  · intro r hr; exact (pr r hr).1

theorem from_wide
    (h2 : ElevenWideSuffix.run true 4 50 (root [2]) = true)
    (h11 : ElevenWideSuffix.run true 4 50 (root [1,1]) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1.H1 := by
  intro a R ha pr bal blocked total
  have r := realized pr bal (fun p hp => (blocked p hp).2.2) total
  have total2 : ∑ r ∈ R, cost r = 2 := by
    have h3 := v3_54; change ∑ r ∈ R, (r+1).factorization 3 = 2; omega
  rcases partition_two R total2 with h|h <;> rw [h] at r
  · exact ElevenWideSuffix.run_sound ha 4 _ r h2
  · exact ElevenWideSuffix.run_sound ha 4 _ r h11

end OMA.ElevenPair3153

namespace OMA.ElevenPairSlices
open OMA.ElevenCensusReplay

private abbrev Point := ℕ × Node
private abbrev Pass (p : Point) := ElevenWideSuffix.run true 4 p.1 p.2 = true
private abbrev Slice (refs : List Point) (p : Point) := ElevenWideSuffix.cutRun true 4 refs p.1 p.2 = true

private theorem linkSlices (p : Point) (refs : List {z : Point // Pass z})
    (ok : Slice (refs.map Subtype.val) p) : Pass p := by
  have known : ∀ z ∈ refs.map Subtype.val, Pass z := by
    intro z hz; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hz; exact r.property
  exact ElevenWideSuffix.cut_sound (scale:=4) (refs:=refs.map Subtype.val) known p.1 p.2 ok

private def q_2_0 : Point := (39,⟨[211,283,75181,131071,262111,499711],[],19807099442843127163442941811,95,499712⟩)
private def q_2_1 : Point := (39,⟨[61,211,283,75181,131071,524221],[],4835718089862352111289771,83,524222⟩)
private def q_2_2 : Point := (38,⟨[61,211,75181,131071,262111,524287,579583],[],2596151902358269095034526934658907,112,579584⟩)
private def q_2_3 : Point := (36,⟨[211,75181,131071,499711,579583,1048447,1048573],[],170141395172863826272302250026640639931,128,1048574⟩)
private def q_2_4 : Point := (44,⟨[37,61,127,211,283,8191],[],36030826146225809,56,8192⟩)
private def q_2_5 : Point := (48,⟨[37,53,61,71],[],2182724387,32,72⟩)
private def q_2_6 : Point := (42,⟨[73,127,421,1151,1951,8191],[],18450635072214139117,65,8192⟩)
private def q_2_7 : Point := (40,⟨[73,421,3967,16381,71881],[],36893919889530793247,66,71882⟩)
private def q_2_8 : Point := (39,⟨[283,421,3967,16381,74167,131071],[],19342900189418551448876189,85,131072⟩)
private def q_2_9 : Point := (41,⟨[73,127,283,421,3967,16381],[],18447216576697962467,65,16382⟩)
private def q_2_10 : Point := (39,⟨[283,3967,8191,18541,53887,131071],[],309487033522333269872726399,89,131072⟩)
private def q_2_11 : Point := (43,⟨[73,127,283,421,3967],[],1126134947603807,51,3968⟩)
private def q_2_12 : Point := (50,⟨[37,31,53],[2],140609583,28,54⟩)
private def q_11_0 : Point := (38,⟨[61,127,191,3391,48991,149503,524287,4194271],[],20769193143244559310074340060962179,115,4194272⟩)
private def q_11_1 : Point := (41,⟨[61,73,127,191,3391,48991,131071],[],604468416163622401450747,80,131072⟩)
private def q_11_2 : Point := (40,⟨[61,127,191,8191,9343,13567,48991],[],19342983023505503873379229,85,48992⟩)
private def q_11_3 : Point := (37,⟨[53,127,191,1531,9343,16381,31231,524287,4194271],[],5316912316591641678644924992247244347,123,4194272⟩)
private def q_11_4 : Point := (42,⟨[61,73,127,191,1531,8191,13567],[],4723009817199266206279,73,13568⟩)
private def q_11_5 : Point := (44,⟨[53,61,73,127,191,1531],[],2252547547445171,52,1532⟩)
private def q_11_6 : Point := (39,⟨[73,127,191,1951,98047,131071,216991],[],2475899345554577238524824009,92,216992⟩)
private def q_11_7 : Point := (42,⟨[73,127,191,383,1951,6781],[],2305912690259188421,62,6782⟩)
private def q_11_8 : Point := (37,⟨[73,383,8191,27127,131071,249727,388111,524287],[],10633851831590981930477820867042942079,124,524288⟩)
private def q_11_9 : Point := (38,⟨[73,383,1951,27127,131071,262111,388111],[],5070626318913787137789635975041,103,388112⟩)
private def q_11_10 : Point := (40,⟨[73,127,191,383,1951,8191,27127,131071],[],9903630330449554982085086927,94,131072⟩)
private def q_11_11 : Point := (41,⟨[73,127,191,383,1951,8191,27127],[],75559279554207681196337,77,27128⟩)
private def q_11_12 : Point := (43,⟨[73,127,191,383,1951,3391],[],1153126372610073431,61,3392⟩)
private def q_11_13 : Point := (39,⟨[73,211,383,761,31231,131071,524287,1048447],[],2596150967506455208373964659159597,112,1048448⟩)
private def q_11_14 : Point := (43,⟨[61,73,211,383,761,8191],[],576485821520698823,60,8192⟩)
private def q_11_15 : Point := (40,⟨[73,211,1523,1531,8191,31231,131071],[],309487392452229202332700693,89,131072⟩)
private def q_11_16 : Point := (43,⟨[61,73,211,1523,1531],[],563045339189503,50,1532⟩)
private def q_11_17 : Point := (40,⟨[73,211,1951,6091,8191,98047],[],37779442373906525895047,76,98048⟩)
private def q_11_18 : Point := (38,⟨[211,383,1951,8191,131071,149503,194911],[],1267656004735402519811513139283,101,194912⟩)
private def q_11_19 : Point := (38,⟨[73,211,383,8191,131071,194911,249727],[],79228712980550747446958798581,97,249728⟩)
private def q_11_20 : Point := (40,⟨[73,211,383,1951,6091,8191,131071],[],19343124201683741102643193,85,131072⟩)
private def q_11_21 : Point := (39,⟨[211,383,1523,8191,9343,15607,131071],[],4951805455449842560126195823,93,131072⟩)
private def q_11_22 : Point := (43,⟨[73,211,383,1523,1951],[],4504995748397489,53,1952⟩)
private def q_11_23 : Point := (40,⟨[73,127,211,1951,6143,8191,48991],[],2417871269069491852767061,82,48992⟩)
private def q_11_24 : Point := (37,⟨[73,1531,1951,6143,8191,53593,524287,4194271],[],332307030917177246088689403070253413,119,4194272⟩)
private def q_11_25 : Point := (39,⟨[73,1531,1951,6143,8191,53593,131071],[],19807085035603754489505386299,95,131072⟩)
private def q_11_26 : Point := (39,⟨[211,1531,1951,6143,8191,74167,131071],[],79228750228144340077147624567,97,131072⟩)
private def q_11_27 : Point := (38,⟨[127,211,1951,6143,8191,131071,149503,195967],[],2596172078380548743866612384706317,112,195968⟩)
private def q_11_28 : Point := (41,⟨[73,127,211,1531,1951,6143,8191],[],75560019451437856475401,77,8192⟩)
private def q_11_29 : Point := (38,⟨[211,6143,15607,18541,48991,131071],[],618972843507508516013458927,90,131072⟩)
private def q_11_30 : Point := (36,⟨[127,211,8191,9343,131071,195967,499423,524287],[1],10633861865733347798131656981698689767,124,524288⟩)
private def q_11_31 : Point := (38,⟨[127,211,1531,9343,15607,131071,262111],[1],158457713336548295356628784357,98,262112⟩)
private def q_11_32 : Point := (39,⟨[127,211,1531,8191,9343,15607,131071],[1],4951822433776785740644789317,93,131072⟩)
private def q_11_33 : Point := (39,⟨[127,211,1951,9343,16381,48991],[1],302232307680012202515861,79,48992⟩)
private def q_11_34 : Point := (40,⟨[127,211,1531,1951,9343,16381],[1],9444952400606206896201,74,16382⟩)
private def q_11_35 : Point := (37,⟨[127,211,1951,9343,73483,131071,262111],[],316914168878354177053696344431,99,262112⟩)
private def q_11_36 : Point := (41,⟨[127,211,1531,1951,8191,9343],[1],4722764490163325846211,73,9344⟩)
private def q_11_37 : Point := (35,⟨[1531,16381,18541,131071,499423,524287,1728511],[1],21267650849007224707331141111660745801,125,1728512⟩)
private def q_11_38 : Point := (36,⟨[211,1531,16381,18541,131071,499423,524287],[1],2596150287235964603781445865580501,112,524288⟩)
private def q_11_39 : Point := (37,⟨[211,1531,15607,16381,18541,131071,524287],[1],81129858922980518660968809254109,107,524288⟩)
private def q_11_40 : Point := (39,⟨[211,1531,15607,16381,18541],[1],1180606088656439889117,71,18542⟩)
private def q_11_41 : Point := (40,⟨[73,127,211,1531,15607,16381],[1],590334882041629589127,70,16382⟩)
private def q_11_42 : Point := (39,⟨[211,8191,15607,18371,18541],[],2361227790488459882989,72,18542⟩)
private def q_11_43 : Point := (42,⟨[73,127,211,1531,1951,8191],[1],36900546696127880421,66,8192⟩)
private def q_11_44 : Point := (37,⟨[73,127,211,6121,8191,24571,131071,499711],[],40564844871526729406105313961937,106,499712⟩)
private def q_11_45 : Point := (32,⟨[73,127,6121,8191,24571,524287,1728511,67108351,511705021],[],91343852525682769731473593054417886274080333729,157,511705022⟩)
private def q_11_46 : Point := (35,⟨[73,127,6121,8191,24571,131071,524287,1728511,7995391],[],2787593213572664563238900361081763652939339,142,7995392⟩)
private def q_11_47 : Point := (36,⟨[61,73,127,6121,8191,24571,131071,524287,1728511],[],21267651078969438562488428899348084769,125,1728512⟩)
private def q_11_48 : Point := (37,⟨[61,73,127,211,6121,8191,24571,131071,524287],[],2596150315307540152585120081829069,112,524288⟩)
private def q_11_49 : Point := (36,⟨[61,73,127,211,24571,131071,783487,1048447],[],81129671165891302636858370150213,107,1048448⟩)
private def q_11_50 : Point := (37,⟨[61,73,127,211,6121,8191,131071,786271],[],158456540846364909020294175287,98,786272⟩)
private def q_11_51 : Point := (38,⟨[61,73,127,211,6121,8191,24571,131071],[],4951773199235419059761390387,93,131072⟩)
private def q_11_52 : Point := (37,⟨[61,127,211,6121,8191,24571,149503,524287],[],40564886832685283656461546313829,106,524288⟩)
private def q_11_53 : Point := (38,⟨[61,73,127,211,6121,24571,262111],[],1208933614889909828720237,81,262112⟩)
private def q_11_54 : Point := (36,⟨[73,127,6121,6143,25741,131071,524287,1048447],[],166153769051717783966946063600204739,118,1048448⟩)
private def q_11_55 : Point := (39,⟨[73,127,6121,6143,8191,25741],[],18889694741554040584771,75,25742⟩)
private def q_11_56 : Point := (36,⟨[127,211,6121,6143,8191,31231,131071,149503,524287],[],680566582442123086408738826870587851637,130,524288⟩)
private def q_11_57 : Point := (40,⟨[61,73,127,211,6121,6143,8191],[],9445214289209512309801,74,8192⟩)
private def q_11_58 : Point := (36,⟨[61,73,127,211,24481,24571,131071,524287],[],1267650939621229681052750022299,101,524288⟩)
private def q_11_59 : Point := (37,⟨[61,73,127,211,24481,24571,131071],[],2417856898266082662840677,82,131072⟩)
private def q_11_60 : Point := (39,⟨[61,73,127,211,12241,24571],[],9223839227959368107,64,24572⟩)
private def q_11_61 : Point := (40,⟨[61,73,127,211,6143,12241],[],2306053655828187631,62,12242⟩)
private def q_11_62 : Point := (38,⟨[61,8191,9343,12241,53593],[1],2361198258324717839439,72,53594⟩)
private def q_11_63 : Point := (35,⟨[61,127,211,9343,97927,131071,262111,524287],[1],20769217659117163036155439377678669,115,524288⟩)
private def q_11_64 : Point := (36,⟨[61,127,211,9343,97927,131071,262111],[1],39614214464820152008643051187,96,262112⟩)
private def q_11_65 : Point := (32,⟨[127,211,9343,131071,499711,1048447,1048573,1175123],[],5444520652079148025963753970470180322491,133,1175124⟩)
private def q_11_66 : Point := (28,⟨[127,9343,499711,1048573,1728511,2096893,33554167,50138623],[1],2923003327949354161456643531641756286533148653299,162,50138624⟩)
private def q_11_67 : Point := (25,⟨[127,9343,97927,1048573,2096893,63963007,442498807,1073733343],[1],5986310714114240860594764967949383680520509757585851,173,1073733344⟩)
private def q_11_68 : Point := (26,⟨[127,9343,97927,1048573,2096893,33554167,63963007,442498807],[1],187072209990295975110293713827906401862813187623219,168,442498808⟩)
private def q_11_69 : Point := (27,⟨[127,9343,97927,1048573,2096893,33554167,55312351,63963007],[1],23384026301632396421777990493752252071004966305467,165,63963008⟩)
private def q_11_70 : Point := (30,⟨[127,9343,97927,499711,1048573,1728511,2096893,4194271],[1],713623894863468720538877332552607190748419363,150,4194272⟩)
private def q_11_71 : Point := (35,⟨[127,211,8191,9343,97927,131071,499711,524287],[1],5316929365718034033094387170304933839,123,524288⟩)
private def q_11_72 : Point := (37,⟨[61,127,211,8191,9343,97927,131071],[1],1237948925002544208761918547,91,131072⟩)
private def q_11_73 : Point := (34,⟨[127,8191,9343,102967,131071,524287,783421],[1],41538455491497202316669906999212719,116,783422⟩)
private def q_11_74 : Point := (37,⟨[127,8191,9343,12241,102967,131071],[1],1237949543771527772100989877,91,131072⟩)
private def q_11_75 : Point := (35,⟨[61,211,9343,131071,195071,262111,391711],[],81130116678525512367446275239481,107,391712⟩)
private def q_11_76 : Point := (38,⟨[61,127,211,8191,9343,12241,131071],[1],154745195818886963344681701,88,131072⟩)
private def q_11_77 : Point := (39,⟨[61,127,211,8191,9343,12241],[1],1180621158142433973531,71,12242⟩)
private def q_11_78 : Point := (39,⟨[61,127,211,6121,9343,16381],[1],1180645532157970250601,71,16382⟩)
private def q_11_79 : Point := (37,⟨[73,211,15493,16381,391711],[1],1180596230427280617519,71,391712⟩)
private def q_11_80 : Point := (39,⟨[73,211,8191,12241,15493],[1],18447989306724460779,65,15494⟩)
private def q_11_81 : Point := (34,⟨[61,16381,18541,131071,146891,524287,1728511],[],83076761744626447151477772730968409,117,1728512⟩)
private def q_11_82 : Point := (36,⟨[61,211,16381,18541,131071,146891],[],19342863993715736008406107,85,146892⟩)
private def q_11_83 : Point := (32,⟨[16381,18541,131071,374783,524287,783421,1728511],[],2722260173258598855903793658764386102037,132,1728512⟩)
private def q_11_84 : Point := (33,⟨[61,211,18541,131071,393143,524287,783421],[],1298075717633613803349646807972537,111,783422⟩)
private def q_11_85 : Point := (31,⟨[16381,18541,131071,499711,783421,1048573,1728511],[1],21778075143945732369023103386638535818173,135,1728512⟩)
private def q_11_86 : Point := (28,⟨[16381,499711,524287,1728511,4194271,4746493,6267367],[1],713623911834582337655395691166468440797620477,150,6267368⟩)
private def q_11_87 : Point := (33,⟨[211,16381,18541,131071,499711,524287,783421],[1],1329230255892028663644349539138445587,121,783422⟩)
private def q_11_88 : Point := (35,⟨[61,211,16381,18541,131071,391711,524287],[1],81130042272535219929392078783667,107,524288⟩)
private def q_11_89 : Point := (36,⟨[61,211,16381,18541,131071,391711],[1],154743570358477742018001741,88,391712⟩)
private def q_11_90 : Point := (38,⟨[61,211,12241,16381,18541],[1],36894117835879231101,66,18542⟩)
private def q_11_91 : Point := (34,⟨[61,73,211,16381,24481,48767,131071,16777183],[],10384594253481590391216287601332221,114,16777184⟩)
private def q_11_92 : Point := (35,⟨[61,73,211,16381,24481,48767,131071,524287],[],324518589764151859191117708952669,109,524288⟩)
private def q_11_93 : Point := (37,⟨[61,73,211,16381,24481,48767],[],4722412044639161058397,73,48768⟩)
private def q_11_94 : Point := (38,⟨[61,73,127,211,16381,24481],[1],36894600631728840471,66,24482⟩)
private def q_11_95 : Point := (37,⟨[73,127,12241,16381,51481],[1],73787915493538958841,67,51482⟩)
private def q_11_96 : Point := (37,⟨[73,12241,16381,31231,53593],[1],18889849820875385258169,75,53594⟩)
private def q_11_97 : Point := (38,⟨[73,127,211,12241,16381,31231],[1],9445101144739008802701,74,31232⟩)
private def q_11_98 : Point := (39,⟨[61,73,127,211,12241,16381],[1],18448053851272118631,65,16382⟩)
private def q_11_99 : Point := (37,⟨[211,8191,18541,24481,31231],[1],18889565024736477267621,75,31232⟩)
private def q_11_100 : Point := (35,⟨[8191,18541,51481,97927,131071],[1],77371407103365810164122377,87,131072⟩)
private def q_11_101 : Point := (32,⟨[18541,51481,131071,391711,524221,524287],[1],10384614770842573976184395534158317,114,524288⟩)
private def q_11_102 : Point := (36,⟨[8191,12241,18541,51481,131071],[1],9671524649507295048546591,84,131072⟩)
private def q_11_103 : Point := (40,⟨[61,73,127,211,8191,12241],[1],9224590018666132941,64,12242⟩)
private def q_11_104 : Point := (43,⟨[61,73,127,211,3061],[1],281615515898271,49,3062⟩)
private def q_11_105 : Point := (44,⟨[61,73,127,211,1531],[1],140853758523441,48,1532⟩)
private def q_11_106 : Point := (41,⟨[61,421,761,6143,8191,9343],[],2361203949879409779383,72,9344⟩)
private def q_11_107 : Point := (33,⟨[73,421,761,16381,499711,786271,1048573,33554167],[],1361129498885389279490713063421214968491,131,33554168⟩)
private def q_11_108 : Point := (35,⟨[73,421,761,16381,131071,499711,786271,1048573],[],5316913531139272754174682743150264083,123,1048574⟩)
private def q_11_109 : Point := (38,⟨[73,421,761,16381,24571,131071,499711],[],158457026040652746251720128171,98,499712⟩)
private def q_11_110 : Point := (42,⟨[61,73,421,761,6143,8191],[],18448880267708114513,65,8192⟩)
private def q_11_111 : Point := (38,⟨[73,6091,6143,8191,15607,53887],[],4835768041577142487558267,83,53888⟩)
private def q_11_112 : Point := (40,⟨[73,421,1951,6091,6143,8191],[],4722819953585669305873,73,8192⟩)
private def q_11_113 : Point := (43,⟨[73,421,1523,1951],[1],70407108141339,47,1952⟩)
private def q_11_114 : Point := (37,⟨[127,1531,8191,9343,15583,20287,131071,524287],[],83076829074665540728240885167890789,117,524288⟩)
private def q_11_115 : Point := (47,⟨[53,61,73,127],[1,1],69327879759,37,128⟩)
private def q_11_116 : Point := (41,⟨[73,191,421,1951,3061],[],9009320678910481,54,3062⟩)
private def q_11_117 : Point := (50,⟨[37,31,53],[1,1],140609583,28,54⟩)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000000 in
private theorem arithmeticFacts0 :
  (((((((Pass q_2_0 ∧
  Pass q_2_1) ∧
  (Pass q_2_2 ∧
  Pass q_2_3)) ∧
  ((Slice [q_2_0,q_2_1,q_2_2,q_2_3] q_2_4 ∧
  Slice [q_2_4] q_2_5) ∧
  (Pass q_2_6 ∧
  Pass q_2_7))) ∧
  (((Pass q_2_8 ∧
  Slice [q_2_7,q_2_8] q_2_9) ∧
  (Pass q_2_10 ∧
  Slice [q_2_9,q_2_10] q_2_11)) ∧
  ((Slice [q_2_5,q_2_6,q_2_11] q_2_12 ∧
  Pass q_11_0) ∧
  (Slice [q_11_0] q_11_1 ∧
  Pass q_11_2)))) ∧
  ((((Pass q_11_3 ∧
  Pass q_11_4) ∧
  (Slice [q_11_1,q_11_2,q_11_3,q_11_4] q_11_5 ∧
  Pass q_11_6)) ∧
  ((Slice [q_11_6] q_11_7 ∧
  Pass q_11_8) ∧
  (Pass q_11_9 ∧
  Slice [q_11_8,q_11_9] q_11_10))) ∧
  (((Slice [q_11_10] q_11_11 ∧
  Slice [q_11_7,q_11_11] q_11_12) ∧
  (Pass q_11_13 ∧
  Slice [q_11_13] q_11_14)) ∧
  ((Pass q_11_15 ∧
  Slice [q_11_15] q_11_16) ∧
  (Pass q_11_17 ∧
  Pass q_11_18))))) ∧
  (((((Pass q_11_19 ∧
  Slice [q_11_18,q_11_19] q_11_20) ∧
  (Pass q_11_21 ∧
  Slice [q_11_17,q_11_20,q_11_21] q_11_22)) ∧
  ((Pass q_11_23 ∧
  Pass q_11_24) ∧
  (Slice [q_11_24] q_11_25 ∧
  Pass q_11_26))) ∧
  (((Pass q_11_27 ∧
  Slice [q_11_23,q_11_25,q_11_26,q_11_27] q_11_28) ∧
  (Pass q_11_29 ∧
  Pass q_11_30)) ∧
  ((Pass q_11_31 ∧
  Slice [q_11_30,q_11_31] q_11_32) ∧
  (Pass q_11_33 ∧
  Slice [q_11_33] q_11_34)))) ∧
  ((((Pass q_11_35 ∧
  Slice [q_11_32,q_11_34,q_11_35] q_11_36) ∧
  (Pass q_11_37 ∧
  Slice [q_11_37] q_11_38)) ∧
  ((Pass q_11_39 ∧
  Slice [q_11_38,q_11_39] q_11_40) ∧
  (Slice [q_11_40] q_11_41 ∧
  Pass q_11_42))) ∧
  (((Slice [q_11_36,q_11_41,q_11_42] q_11_43 ∧
  Pass q_11_44) ∧
  (Pass q_11_45 ∧
  Slice [q_11_45] q_11_46)) ∧
  ((Slice [q_11_46] q_11_47 ∧
  Slice [q_11_47] q_11_48) ∧
  (Pass q_11_49 ∧
  (Pass q_11_50 ∧
  Slice [q_11_44,q_11_48,q_11_49,q_11_50] q_11_51))))))) ∧
  ((((((Pass q_11_52 ∧
  Pass q_11_53) ∧
  (Pass q_11_54 ∧
  Slice [q_11_54] q_11_55)) ∧
  ((Pass q_11_56 ∧
  Slice [q_11_51,q_11_52,q_11_53,q_11_55,q_11_56] q_11_57) ∧
  (Pass q_11_58 ∧
  Slice [q_11_58] q_11_59))) ∧
  (((Pass q_11_60 ∧
  Slice [q_11_59,q_11_60] q_11_61) ∧
  (Pass q_11_62 ∧
  Pass q_11_63)) ∧
  ((Slice [q_11_63] q_11_64 ∧
  Pass q_11_65) ∧
  (Pass q_11_66 ∧
  Pass q_11_67)))) ∧
  ((((Slice [q_11_67] q_11_68 ∧
  Slice [q_11_68] q_11_69) ∧
  (Slice [q_11_66,q_11_69] q_11_70 ∧
  Slice [q_11_65,q_11_70] q_11_71)) ∧
  ((Slice [q_11_64,q_11_71] q_11_72 ∧
  Pass q_11_73) ∧
  (Slice [q_11_73] q_11_74 ∧
  Pass q_11_75))) ∧
  (((Slice [q_11_75] q_11_76 ∧
  Slice [q_11_62,q_11_72,q_11_74,q_11_76] q_11_77) ∧
  (Pass q_11_78 ∧
  Pass q_11_79)) ∧
  ((Slice [q_11_79] q_11_80 ∧
  Pass q_11_81) ∧
  (Slice [q_11_81] q_11_82 ∧
  (Pass q_11_83 ∧
  Pass q_11_84)))))) ∧
  (((((Pass q_11_85 ∧
  Pass q_11_86) ∧
  (Slice [q_11_85,q_11_86] q_11_87 ∧
  Pass q_11_88)) ∧
  ((Slice [q_11_84,q_11_87,q_11_88] q_11_89 ∧
  Slice [q_11_82,q_11_83,q_11_89] q_11_90) ∧
  (Pass q_11_91 ∧
  Slice [q_11_91] q_11_92))) ∧
  (((Slice [q_11_92] q_11_93 ∧
  Slice [q_11_93] q_11_94) ∧
  (Pass q_11_95 ∧
  Pass q_11_96)) ∧
  ((Slice [q_11_96] q_11_97 ∧
  Slice [q_11_90,q_11_94,q_11_95,q_11_97] q_11_98) ∧
  (Pass q_11_99 ∧
  Pass q_11_100)))) ∧
  ((((Pass q_11_101 ∧
  Slice [q_11_101] q_11_102) ∧
  (Slice [q_11_80,q_11_98,q_11_99,q_11_100,q_11_102] q_11_103 ∧
  Slice [q_11_57,q_11_61,q_11_77,q_11_78,q_11_103] q_11_104)) ∧
  ((Slice [q_11_28,q_11_29,q_11_43,q_11_104] q_11_105 ∧
  Pass q_11_106) ∧
  (Pass q_11_107 ∧
  Slice [q_11_107] q_11_108))) ∧
  (((Slice [q_11_108] q_11_109 ∧
  Slice [q_11_106,q_11_109] q_11_110) ∧
  (Pass q_11_111 ∧
  Slice [q_11_111] q_11_112)) ∧
  ((Slice [q_11_112] q_11_113 ∧
  Pass q_11_114) ∧
  (Slice [q_11_5,q_11_12,q_11_14,q_11_16,q_11_22,q_11_105,q_11_110,q_11_113,q_11_114] q_11_115 ∧
  (Pass q_11_116 ∧
  Slice [q_11_115,q_11_116] q_11_117)))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩

private theorem t_2_0 : Pass q_2_0 := arithmeticFacts0.1.1.1.1.1.1.1
private theorem t_2_1 : Pass q_2_1 := arithmeticFacts0.1.1.1.1.1.1.2
private theorem t_2_2 : Pass q_2_2 := arithmeticFacts0.1.1.1.1.1.2.1
private theorem t_2_3 : Pass q_2_3 := arithmeticFacts0.1.1.1.1.1.2.2
private theorem t_2_4 : Pass q_2_4 := linkSlices q_2_4 [⟨q_2_0,t_2_0⟩,⟨q_2_1,t_2_1⟩,⟨q_2_2,t_2_2⟩,⟨q_2_3,t_2_3⟩] arithmeticFacts0.1.1.1.1.2.1.1
private theorem t_2_5 : Pass q_2_5 := linkSlices q_2_5 [⟨q_2_4,t_2_4⟩] arithmeticFacts0.1.1.1.1.2.1.2
private theorem t_2_6 : Pass q_2_6 := arithmeticFacts0.1.1.1.1.2.2.1
private theorem t_2_7 : Pass q_2_7 := arithmeticFacts0.1.1.1.1.2.2.2
private theorem t_2_8 : Pass q_2_8 := arithmeticFacts0.1.1.1.2.1.1.1
private theorem t_2_9 : Pass q_2_9 := linkSlices q_2_9 [⟨q_2_7,t_2_7⟩,⟨q_2_8,t_2_8⟩] arithmeticFacts0.1.1.1.2.1.1.2
private theorem t_2_10 : Pass q_2_10 := arithmeticFacts0.1.1.1.2.1.2.1
private theorem t_2_11 : Pass q_2_11 := linkSlices q_2_11 [⟨q_2_9,t_2_9⟩,⟨q_2_10,t_2_10⟩] arithmeticFacts0.1.1.1.2.1.2.2
private theorem t_2_12 : Pass q_2_12 := linkSlices q_2_12 [⟨q_2_5,t_2_5⟩,⟨q_2_6,t_2_6⟩,⟨q_2_11,t_2_11⟩] arithmeticFacts0.1.1.1.2.2.1.1
private theorem t_11_0 : Pass q_11_0 := arithmeticFacts0.1.1.1.2.2.1.2
private theorem t_11_1 : Pass q_11_1 := linkSlices q_11_1 [⟨q_11_0,t_11_0⟩] arithmeticFacts0.1.1.1.2.2.2.1
private theorem t_11_2 : Pass q_11_2 := arithmeticFacts0.1.1.1.2.2.2.2
private theorem t_11_3 : Pass q_11_3 := arithmeticFacts0.1.1.2.1.1.1.1
private theorem t_11_4 : Pass q_11_4 := arithmeticFacts0.1.1.2.1.1.1.2
private theorem t_11_5 : Pass q_11_5 := linkSlices q_11_5 [⟨q_11_1,t_11_1⟩,⟨q_11_2,t_11_2⟩,⟨q_11_3,t_11_3⟩,⟨q_11_4,t_11_4⟩] arithmeticFacts0.1.1.2.1.1.2.1
private theorem t_11_6 : Pass q_11_6 := arithmeticFacts0.1.1.2.1.1.2.2
private theorem t_11_7 : Pass q_11_7 := linkSlices q_11_7 [⟨q_11_6,t_11_6⟩] arithmeticFacts0.1.1.2.1.2.1.1
private theorem t_11_8 : Pass q_11_8 := arithmeticFacts0.1.1.2.1.2.1.2
private theorem t_11_9 : Pass q_11_9 := arithmeticFacts0.1.1.2.1.2.2.1
private theorem t_11_10 : Pass q_11_10 := linkSlices q_11_10 [⟨q_11_8,t_11_8⟩,⟨q_11_9,t_11_9⟩] arithmeticFacts0.1.1.2.1.2.2.2
private theorem t_11_11 : Pass q_11_11 := linkSlices q_11_11 [⟨q_11_10,t_11_10⟩] arithmeticFacts0.1.1.2.2.1.1.1
private theorem t_11_12 : Pass q_11_12 := linkSlices q_11_12 [⟨q_11_7,t_11_7⟩,⟨q_11_11,t_11_11⟩] arithmeticFacts0.1.1.2.2.1.1.2
private theorem t_11_13 : Pass q_11_13 := arithmeticFacts0.1.1.2.2.1.2.1
private theorem t_11_14 : Pass q_11_14 := linkSlices q_11_14 [⟨q_11_13,t_11_13⟩] arithmeticFacts0.1.1.2.2.1.2.2
private theorem t_11_15 : Pass q_11_15 := arithmeticFacts0.1.1.2.2.2.1.1
private theorem t_11_16 : Pass q_11_16 := linkSlices q_11_16 [⟨q_11_15,t_11_15⟩] arithmeticFacts0.1.1.2.2.2.1.2
private theorem t_11_17 : Pass q_11_17 := arithmeticFacts0.1.1.2.2.2.2.1
private theorem t_11_18 : Pass q_11_18 := arithmeticFacts0.1.1.2.2.2.2.2
private theorem t_11_19 : Pass q_11_19 := arithmeticFacts0.1.2.1.1.1.1.1
private theorem t_11_20 : Pass q_11_20 := linkSlices q_11_20 [⟨q_11_18,t_11_18⟩,⟨q_11_19,t_11_19⟩] arithmeticFacts0.1.2.1.1.1.1.2
private theorem t_11_21 : Pass q_11_21 := arithmeticFacts0.1.2.1.1.1.2.1
private theorem t_11_22 : Pass q_11_22 := linkSlices q_11_22 [⟨q_11_17,t_11_17⟩,⟨q_11_20,t_11_20⟩,⟨q_11_21,t_11_21⟩] arithmeticFacts0.1.2.1.1.1.2.2
private theorem t_11_23 : Pass q_11_23 := arithmeticFacts0.1.2.1.1.2.1.1
private theorem t_11_24 : Pass q_11_24 := arithmeticFacts0.1.2.1.1.2.1.2
private theorem t_11_25 : Pass q_11_25 := linkSlices q_11_25 [⟨q_11_24,t_11_24⟩] arithmeticFacts0.1.2.1.1.2.2.1
private theorem t_11_26 : Pass q_11_26 := arithmeticFacts0.1.2.1.1.2.2.2
private theorem t_11_27 : Pass q_11_27 := arithmeticFacts0.1.2.1.2.1.1.1
private theorem t_11_28 : Pass q_11_28 := linkSlices q_11_28 [⟨q_11_23,t_11_23⟩,⟨q_11_25,t_11_25⟩,⟨q_11_26,t_11_26⟩,⟨q_11_27,t_11_27⟩] arithmeticFacts0.1.2.1.2.1.1.2
private theorem t_11_29 : Pass q_11_29 := arithmeticFacts0.1.2.1.2.1.2.1
private theorem t_11_30 : Pass q_11_30 := arithmeticFacts0.1.2.1.2.1.2.2
private theorem t_11_31 : Pass q_11_31 := arithmeticFacts0.1.2.1.2.2.1.1
private theorem t_11_32 : Pass q_11_32 := linkSlices q_11_32 [⟨q_11_30,t_11_30⟩,⟨q_11_31,t_11_31⟩] arithmeticFacts0.1.2.1.2.2.1.2
private theorem t_11_33 : Pass q_11_33 := arithmeticFacts0.1.2.1.2.2.2.1
private theorem t_11_34 : Pass q_11_34 := linkSlices q_11_34 [⟨q_11_33,t_11_33⟩] arithmeticFacts0.1.2.1.2.2.2.2
private theorem t_11_35 : Pass q_11_35 := arithmeticFacts0.1.2.2.1.1.1.1
private theorem t_11_36 : Pass q_11_36 := linkSlices q_11_36 [⟨q_11_32,t_11_32⟩,⟨q_11_34,t_11_34⟩,⟨q_11_35,t_11_35⟩] arithmeticFacts0.1.2.2.1.1.1.2
private theorem t_11_37 : Pass q_11_37 := arithmeticFacts0.1.2.2.1.1.2.1
private theorem t_11_38 : Pass q_11_38 := linkSlices q_11_38 [⟨q_11_37,t_11_37⟩] arithmeticFacts0.1.2.2.1.1.2.2
private theorem t_11_39 : Pass q_11_39 := arithmeticFacts0.1.2.2.1.2.1.1
private theorem t_11_40 : Pass q_11_40 := linkSlices q_11_40 [⟨q_11_38,t_11_38⟩,⟨q_11_39,t_11_39⟩] arithmeticFacts0.1.2.2.1.2.1.2
private theorem t_11_41 : Pass q_11_41 := linkSlices q_11_41 [⟨q_11_40,t_11_40⟩] arithmeticFacts0.1.2.2.1.2.2.1
private theorem t_11_42 : Pass q_11_42 := arithmeticFacts0.1.2.2.1.2.2.2
private theorem t_11_43 : Pass q_11_43 := linkSlices q_11_43 [⟨q_11_36,t_11_36⟩,⟨q_11_41,t_11_41⟩,⟨q_11_42,t_11_42⟩] arithmeticFacts0.1.2.2.2.1.1.1
private theorem t_11_44 : Pass q_11_44 := arithmeticFacts0.1.2.2.2.1.1.2
private theorem t_11_45 : Pass q_11_45 := arithmeticFacts0.1.2.2.2.1.2.1
private theorem t_11_46 : Pass q_11_46 := linkSlices q_11_46 [⟨q_11_45,t_11_45⟩] arithmeticFacts0.1.2.2.2.1.2.2
private theorem t_11_47 : Pass q_11_47 := linkSlices q_11_47 [⟨q_11_46,t_11_46⟩] arithmeticFacts0.1.2.2.2.2.1.1
private theorem t_11_48 : Pass q_11_48 := linkSlices q_11_48 [⟨q_11_47,t_11_47⟩] arithmeticFacts0.1.2.2.2.2.1.2
private theorem t_11_49 : Pass q_11_49 := arithmeticFacts0.1.2.2.2.2.2.1
private theorem t_11_50 : Pass q_11_50 := arithmeticFacts0.1.2.2.2.2.2.2.1
private theorem t_11_51 : Pass q_11_51 := linkSlices q_11_51 [⟨q_11_44,t_11_44⟩,⟨q_11_48,t_11_48⟩,⟨q_11_49,t_11_49⟩,⟨q_11_50,t_11_50⟩] arithmeticFacts0.1.2.2.2.2.2.2.2
private theorem t_11_52 : Pass q_11_52 := arithmeticFacts0.2.1.1.1.1.1.1
private theorem t_11_53 : Pass q_11_53 := arithmeticFacts0.2.1.1.1.1.1.2
private theorem t_11_54 : Pass q_11_54 := arithmeticFacts0.2.1.1.1.1.2.1
private theorem t_11_55 : Pass q_11_55 := linkSlices q_11_55 [⟨q_11_54,t_11_54⟩] arithmeticFacts0.2.1.1.1.1.2.2
private theorem t_11_56 : Pass q_11_56 := arithmeticFacts0.2.1.1.1.2.1.1
private theorem t_11_57 : Pass q_11_57 := linkSlices q_11_57 [⟨q_11_51,t_11_51⟩,⟨q_11_52,t_11_52⟩,⟨q_11_53,t_11_53⟩,⟨q_11_55,t_11_55⟩,⟨q_11_56,t_11_56⟩] arithmeticFacts0.2.1.1.1.2.1.2
private theorem t_11_58 : Pass q_11_58 := arithmeticFacts0.2.1.1.1.2.2.1
private theorem t_11_59 : Pass q_11_59 := linkSlices q_11_59 [⟨q_11_58,t_11_58⟩] arithmeticFacts0.2.1.1.1.2.2.2
private theorem t_11_60 : Pass q_11_60 := arithmeticFacts0.2.1.1.2.1.1.1
private theorem t_11_61 : Pass q_11_61 := linkSlices q_11_61 [⟨q_11_59,t_11_59⟩,⟨q_11_60,t_11_60⟩] arithmeticFacts0.2.1.1.2.1.1.2
private theorem t_11_62 : Pass q_11_62 := arithmeticFacts0.2.1.1.2.1.2.1
private theorem t_11_63 : Pass q_11_63 := arithmeticFacts0.2.1.1.2.1.2.2
private theorem t_11_64 : Pass q_11_64 := linkSlices q_11_64 [⟨q_11_63,t_11_63⟩] arithmeticFacts0.2.1.1.2.2.1.1
private theorem t_11_65 : Pass q_11_65 := arithmeticFacts0.2.1.1.2.2.1.2
private theorem t_11_66 : Pass q_11_66 := arithmeticFacts0.2.1.1.2.2.2.1
private theorem t_11_67 : Pass q_11_67 := arithmeticFacts0.2.1.1.2.2.2.2
private theorem t_11_68 : Pass q_11_68 := linkSlices q_11_68 [⟨q_11_67,t_11_67⟩] arithmeticFacts0.2.1.2.1.1.1.1
private theorem t_11_69 : Pass q_11_69 := linkSlices q_11_69 [⟨q_11_68,t_11_68⟩] arithmeticFacts0.2.1.2.1.1.1.2
private theorem t_11_70 : Pass q_11_70 := linkSlices q_11_70 [⟨q_11_66,t_11_66⟩,⟨q_11_69,t_11_69⟩] arithmeticFacts0.2.1.2.1.1.2.1
private theorem t_11_71 : Pass q_11_71 := linkSlices q_11_71 [⟨q_11_65,t_11_65⟩,⟨q_11_70,t_11_70⟩] arithmeticFacts0.2.1.2.1.1.2.2
private theorem t_11_72 : Pass q_11_72 := linkSlices q_11_72 [⟨q_11_64,t_11_64⟩,⟨q_11_71,t_11_71⟩] arithmeticFacts0.2.1.2.1.2.1.1
private theorem t_11_73 : Pass q_11_73 := arithmeticFacts0.2.1.2.1.2.1.2
private theorem t_11_74 : Pass q_11_74 := linkSlices q_11_74 [⟨q_11_73,t_11_73⟩] arithmeticFacts0.2.1.2.1.2.2.1
private theorem t_11_75 : Pass q_11_75 := arithmeticFacts0.2.1.2.1.2.2.2
private theorem t_11_76 : Pass q_11_76 := linkSlices q_11_76 [⟨q_11_75,t_11_75⟩] arithmeticFacts0.2.1.2.2.1.1.1
private theorem t_11_77 : Pass q_11_77 := linkSlices q_11_77 [⟨q_11_62,t_11_62⟩,⟨q_11_72,t_11_72⟩,⟨q_11_74,t_11_74⟩,⟨q_11_76,t_11_76⟩] arithmeticFacts0.2.1.2.2.1.1.2
private theorem t_11_78 : Pass q_11_78 := arithmeticFacts0.2.1.2.2.1.2.1
private theorem t_11_79 : Pass q_11_79 := arithmeticFacts0.2.1.2.2.1.2.2
private theorem t_11_80 : Pass q_11_80 := linkSlices q_11_80 [⟨q_11_79,t_11_79⟩] arithmeticFacts0.2.1.2.2.2.1.1
private theorem t_11_81 : Pass q_11_81 := arithmeticFacts0.2.1.2.2.2.1.2
private theorem t_11_82 : Pass q_11_82 := linkSlices q_11_82 [⟨q_11_81,t_11_81⟩] arithmeticFacts0.2.1.2.2.2.2.1
private theorem t_11_83 : Pass q_11_83 := arithmeticFacts0.2.1.2.2.2.2.2.1
private theorem t_11_84 : Pass q_11_84 := arithmeticFacts0.2.1.2.2.2.2.2.2
private theorem t_11_85 : Pass q_11_85 := arithmeticFacts0.2.2.1.1.1.1.1
private theorem t_11_86 : Pass q_11_86 := arithmeticFacts0.2.2.1.1.1.1.2
private theorem t_11_87 : Pass q_11_87 := linkSlices q_11_87 [⟨q_11_85,t_11_85⟩,⟨q_11_86,t_11_86⟩] arithmeticFacts0.2.2.1.1.1.2.1
private theorem t_11_88 : Pass q_11_88 := arithmeticFacts0.2.2.1.1.1.2.2
private theorem t_11_89 : Pass q_11_89 := linkSlices q_11_89 [⟨q_11_84,t_11_84⟩,⟨q_11_87,t_11_87⟩,⟨q_11_88,t_11_88⟩] arithmeticFacts0.2.2.1.1.2.1.1
private theorem t_11_90 : Pass q_11_90 := linkSlices q_11_90 [⟨q_11_82,t_11_82⟩,⟨q_11_83,t_11_83⟩,⟨q_11_89,t_11_89⟩] arithmeticFacts0.2.2.1.1.2.1.2
private theorem t_11_91 : Pass q_11_91 := arithmeticFacts0.2.2.1.1.2.2.1
private theorem t_11_92 : Pass q_11_92 := linkSlices q_11_92 [⟨q_11_91,t_11_91⟩] arithmeticFacts0.2.2.1.1.2.2.2
private theorem t_11_93 : Pass q_11_93 := linkSlices q_11_93 [⟨q_11_92,t_11_92⟩] arithmeticFacts0.2.2.1.2.1.1.1
private theorem t_11_94 : Pass q_11_94 := linkSlices q_11_94 [⟨q_11_93,t_11_93⟩] arithmeticFacts0.2.2.1.2.1.1.2
private theorem t_11_95 : Pass q_11_95 := arithmeticFacts0.2.2.1.2.1.2.1
private theorem t_11_96 : Pass q_11_96 := arithmeticFacts0.2.2.1.2.1.2.2
private theorem t_11_97 : Pass q_11_97 := linkSlices q_11_97 [⟨q_11_96,t_11_96⟩] arithmeticFacts0.2.2.1.2.2.1.1
private theorem t_11_98 : Pass q_11_98 := linkSlices q_11_98 [⟨q_11_90,t_11_90⟩,⟨q_11_94,t_11_94⟩,⟨q_11_95,t_11_95⟩,⟨q_11_97,t_11_97⟩] arithmeticFacts0.2.2.1.2.2.1.2
private theorem t_11_99 : Pass q_11_99 := arithmeticFacts0.2.2.1.2.2.2.1
private theorem t_11_100 : Pass q_11_100 := arithmeticFacts0.2.2.1.2.2.2.2
private theorem t_11_101 : Pass q_11_101 := arithmeticFacts0.2.2.2.1.1.1.1
private theorem t_11_102 : Pass q_11_102 := linkSlices q_11_102 [⟨q_11_101,t_11_101⟩] arithmeticFacts0.2.2.2.1.1.1.2
private theorem t_11_103 : Pass q_11_103 := linkSlices q_11_103 [⟨q_11_80,t_11_80⟩,⟨q_11_98,t_11_98⟩,⟨q_11_99,t_11_99⟩,⟨q_11_100,t_11_100⟩,⟨q_11_102,t_11_102⟩] arithmeticFacts0.2.2.2.1.1.2.1
private theorem t_11_104 : Pass q_11_104 := linkSlices q_11_104 [⟨q_11_57,t_11_57⟩,⟨q_11_61,t_11_61⟩,⟨q_11_77,t_11_77⟩,⟨q_11_78,t_11_78⟩,⟨q_11_103,t_11_103⟩] arithmeticFacts0.2.2.2.1.1.2.2
private theorem t_11_105 : Pass q_11_105 := linkSlices q_11_105 [⟨q_11_28,t_11_28⟩,⟨q_11_29,t_11_29⟩,⟨q_11_43,t_11_43⟩,⟨q_11_104,t_11_104⟩] arithmeticFacts0.2.2.2.1.2.1.1
private theorem t_11_106 : Pass q_11_106 := arithmeticFacts0.2.2.2.1.2.1.2
private theorem t_11_107 : Pass q_11_107 := arithmeticFacts0.2.2.2.1.2.2.1
private theorem t_11_108 : Pass q_11_108 := linkSlices q_11_108 [⟨q_11_107,t_11_107⟩] arithmeticFacts0.2.2.2.1.2.2.2
private theorem t_11_109 : Pass q_11_109 := linkSlices q_11_109 [⟨q_11_108,t_11_108⟩] arithmeticFacts0.2.2.2.2.1.1.1
private theorem t_11_110 : Pass q_11_110 := linkSlices q_11_110 [⟨q_11_106,t_11_106⟩,⟨q_11_109,t_11_109⟩] arithmeticFacts0.2.2.2.2.1.1.2
private theorem t_11_111 : Pass q_11_111 := arithmeticFacts0.2.2.2.2.1.2.1
private theorem t_11_112 : Pass q_11_112 := linkSlices q_11_112 [⟨q_11_111,t_11_111⟩] arithmeticFacts0.2.2.2.2.1.2.2
private theorem t_11_113 : Pass q_11_113 := linkSlices q_11_113 [⟨q_11_112,t_11_112⟩] arithmeticFacts0.2.2.2.2.2.1.1
private theorem t_11_114 : Pass q_11_114 := arithmeticFacts0.2.2.2.2.2.1.2
private theorem t_11_115 : Pass q_11_115 := linkSlices q_11_115 [⟨q_11_5,t_11_5⟩,⟨q_11_12,t_11_12⟩,⟨q_11_14,t_11_14⟩,⟨q_11_16,t_11_16⟩,⟨q_11_22,t_11_22⟩,⟨q_11_105,t_11_105⟩,⟨q_11_110,t_11_110⟩,⟨q_11_113,t_11_113⟩,⟨q_11_114,t_11_114⟩] arithmeticFacts0.2.2.2.2.2.2.1
private theorem t_11_116 : Pass q_11_116 := arithmeticFacts0.2.2.2.2.2.2.2.1
private theorem t_11_117 : Pass q_11_117 := linkSlices q_11_117 [⟨q_11_115,t_11_115⟩,⟨q_11_116,t_11_116⟩] arithmeticFacts0.2.2.2.2.2.2.2.2

theorem part_2 : Pass q_2_12 := t_2_12
theorem part_11 : Pass q_11_117 := t_11_117
end OMA.ElevenPairSlices

theorem oma_aux_67b245621e : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1.H1 :=
  OMA.ElevenPair3153.from_wide OMA.ElevenPairSlices.part_2 OMA.ElevenPairSlices.part_11

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1.H4]
  intros
  have aux2 := oma_aux_67b245621e
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1.H1] at aux2
  apply aux2
  all_goals assumption
