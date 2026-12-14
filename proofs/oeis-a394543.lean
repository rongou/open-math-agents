import OMAStatements.S_oeis_a394543
import Mathlib.Tactic.Eval

namespace Cert543
open Function Finset OMA.S_oeis_a394543

def ds (n : ℕ) := ArithmeticFunction.sigma 1 n

theorem ds_sum (n : ℕ) : ds n = ∑ d ∈ n.divisors, d := ArithmeticFunction.sigma_one_apply n

def F (n : ℕ) := if n = 0 then 0 else 4*n+1-ds (2*n)

theorem F_eq : F = step := by
  funext n
  simp [F, step, ds_sum]

theorem four {n a b c d : ℕ} (hn : n ≠ 0) (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) (hd : d ∣ n)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : a+b+c+d ≤ ds n := by
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact Nat.mem_divisors.mpr ⟨by assumption,hn⟩
  rw [ds_sum]
  have he := sum_le_sum_of_subset (f := id) sub
  simpa [show a≠b by omega, show a≠c by omega, show a≠d by omega,
    show b≠c by omega, show b≠d by omega, show c≠d by omega, add_assoc] using he

theorem decrease {n : ℕ} (h : 2 < n) : F n ≤ n-2 := by
  have he := four (n:=2*n) (a:=1) (b:=2) (c:=n) (d:=2*n) (by omega)
    (one_dvd _) (dvd_mul_right 2 n) (dvd_mul_left n 2) (dvd_refl _) (by omega) h (by omega)
  simp only [F, show n ≠ 0 by omega, if_false]
  omega

theorem triple {n : ℕ} (h : 3 ∣ n) : F n ≤ 1 := by
  obtain ⟨m,rfl⟩ := h
  by_cases hm : m=0
  · simp [hm,F]
  have H (k : ℕ) (hk : k ∣ 6) : k*m ∣ 2*(3*m) := by
    convert Nat.mul_dvd_mul_right hk m using 1 <;> ring
  have hy := four (n:=2*(3*m)) (a:=m) (b:=2*m) (c:=3*m) (d:=6*m)
    (by omega) (by simpa using H 1 (by decide)) (H 2 (by decide)) (H 3 (by decide))
    (H 6 (by decide)) (by omega) (by omega) (by omega)
  simp only [F, show 3*m≠0 by omega, if_false]
  omega

theorem cp {m : ℕ} (hm : Odd m) : Nat.Coprime 2 m :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)

theorem ds_two (a : ℕ) : ds (2^(a+1)) + 1 = 4*2^a := by
  rw [ds, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h : (∑ i ∈ range (a+1+1), (2:ℕ)^i) + 1 = 2^(a+1+1) := by
    simpa using geom_sum_mul_add (1:ℕ) (a+1+1)
  rw [pow_succ, pow_succ] at h
  omega

theorem Fpow (a : ℕ) : F (2^a) = 2 := by
  have h := ds_two a
  rw [F,if_neg (by positivity : (2:ℕ)^a≠0),← pow_succ']
  omega

theorem low {n : ℕ} (h : n ≤ 2) : F n ≤ 2 := by
  interval_cases n
  · decide
  · simpa only [pow_zero,Fpow] using (show F (2^0) ≤ 2 by rw [Fpow])
  · simpa only [pow_one,Fpow] using (show F (2^1) ≤ 2 by rw [Fpow])

theorem stay {n : ℕ} (h : n ≤ 2) (i : ℕ) : (F^[i]) n ≤ 2 := by
  induction i with
  | zero => exact h
  | succ i ih => rw [iterate_succ_apply']; exact low ih

theorem earlier {n i j : ℕ} (h : 2 < (F^[j]) n) (hi : i ≤ j) : 2 < (F^[i]) n := by
  by_contra! hh
  have := stay hh (j-i)
  rw [← iterate_add_apply, Nat.sub_add_cancel hi] at this
  omega

theorem ds_split (a m : ℕ) (hm : Odd m) : ds (2*(2^a*m)) = (4*2^a-1)*ds m := by
  have he : ds (2^(a+1)) = 4*2^a-1 := by have := ds_two a; omega
  rw [show 2*(2^a*m) = 2^(a+1)*m by ring, ds_sum, ((cp hm).pow_left _).sum_divisors_mul, ← ds_sum, ← ds_sum, he]

def Shape (n : ℕ) := ∃ a r : ℕ, Odd r ∧ n = 2^a*r^2

theorem oddSquare {m : ℕ} (hm : Odd m) (hs : Odd (ds m)) : IsSquare m := by
  have hn : m ≠ 0 := by rintro rfl; simp at hm
  have he := Nat.ModEq.sum (n:=2) (s:=m.divisors) (f:=id) (g:=fun _ => 1) (by
    intro d hd
    have ho := hm.of_dvd_nat (Nat.mem_divisors.mp hd).1
    simpa [Nat.ModEq, Nat.odd_iff] using ho)
  simp only [sum_const,smul_eq_mul,mul_one] at he
  change (∑ d ∈ m.divisors, d) % 2 = m.divisors.card % 2 at he
  rw [← ds_sum] at he
  have hc := Nat.odd_iff.mpr (he ▸ Nat.odd_iff.mp hs)
  rw [Nat.card_divisors hn] at hc
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization hn).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  have h := hc.of_dvd_nat (Finset.dvd_prod_of_mem (fun i => m.factorization i + 1) hp)
  rw [Nat.odd_iff] at h
  rw [← pow_add]
  congr 1
  omega

theorem shape_of_even {n : ℕ} (hp : 0 < F n) (he : Even (F n)) : Shape n := by
  have hn : n ≠ 0 := by rintro rfl; simp [F] at hp
  have hs : Odd (ds (2*n)) := by
    simp only [F, hn, if_false, Nat.even_iff] at hp he
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨a,m,hm,ha⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [ha,ds_split _ _ hm] at hs
  obtain ⟨r,hr⟩ := oddSquare hm (hs.of_dvd_nat (dvd_mul_left _ _))
  have hor : Odd r := hm.of_dvd_nat (by rw [hr]; exact dvd_mul_right _ _)
  exact ⟨a,r,hor,by rw [ha,hr,pow_two]⟩

theorem ds_mod3 {n : ℕ} (hn : n%3=2) : 3 ∣ ds n := by
  have hp (d : ℕ) (hd : d ∈ n.divisors) : 3 ∣ (d+n/d) := by
    have he := congrArg (fun z : ℕ => z%3) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1)
    change (d*(n/d))%3 = n%3 at he
    rw [Nat.mul_mod,hn] at he
    have h₁ := Nat.mod_lt d (by decide : 0<3)
    have h₂ := Nat.mod_lt (n/d) (by decide : 0<3)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    interval_cases a : d%3 <;> interval_cases b : (n/d)%3 <;> simp_all
  have h := Finset.dvd_sum hp
  rw [Finset.sum_add_distrib] at h
  have e := Nat.sum_div_divisors n id
  change (∑ d ∈ n.divisors, n/d) = ∑ d ∈ n.divisors, d at e
  rw [e,←ds_sum] at h
  omega

def R (n : ℕ) := n%3=2 ∧ Even n

theorem ds_or_reset {n : ℕ} (h : 2 < F n) : 3 ∣ ds (2*n) ∨ R n := by
  by_cases he : Even n
  · by_cases h0 : n%3=0
    · have := triple (Nat.dvd_of_mod_eq_zero h0); omega
    · by_cases h1 : n%3=1
      · exact Or.inl (ds_mod3 (by omega))
      · exact Or.inr ⟨by omega, he⟩
  · left
    have ho := Nat.not_even_iff_odd.mp he
    have hs := ds_split 0 n ho
    simp at hs
    rw [hs]
    exact dvd_mul_right _ _

theorem active3 {n : ℕ} (h : 2 < (F^[3]) n) : R n ∨ R (F n) := by
  change 2 < F (F (F n)) at h
  have prev {x : ℕ} (hx : 2 < F x) : 2 < x := by by_contra! z; exact (not_lt_of_ge (low z)) hx
  have h₂ := prev h
  have h₁ := prev h₂
  have h₀ := prev h₁
  have nd {x : ℕ} (hx : 2 < F x) : x%3 ≠ 0 := fun e => by have := triple (Nat.dvd_of_mod_eq_zero e); omega
  by_contra! hh
  have d₁ := (ds_or_reset h₁).resolve_right hh.1
  have d₂ := (ds_or_reset h₂).resolve_right hh.2
  have advance {x : ℕ} (hx : 2 < F x) (hpos : x ≠ 0) (hd : 3 ∣ ds (2*x)) : F x%3 = (x+1)%3 := by
    simp only [F,hpos,if_false] at hx ⊢
    omega
  have c₁ := advance h₁ (by omega) d₁
  have c₂ := advance h₂ (by omega) d₂
  have := nd h₁
  have := nd h₂
  have := nd h
  omega

theorem active4 {n : ℕ} (h : 2 < (F^[4]) n) : Shape n ∨ Shape (F n) := by
  have h₁ := earlier h (i:=1) (by decide)
  have h₂ := earlier h (i:=2) (by decide)
  change 2 < F n at h₁
  change 2 < F (F n) at h₂
  rcases active3 (n:=F n) h with e|e
  · exact Or.inl (shape_of_even (by omega) e.2)
  · exact Or.inr (shape_of_even (by omega) e.2)

def seg (lo : ℕ) : ℕ → ℕ
  | 0 => if Nat.gcd lo 30030 = 1 then lo else 1
  | k+1 => seg lo k * seg (lo+2^k) k

theorem seg_cov {p lo k : ℕ} (hc : Nat.gcd p 30030 = 1) (hl : lo ≤ p) (hh : p < lo+2^k) : p ∣ seg lo k := by
  induction k generalizing lo with
  | zero =>
    simp only [pow_zero] at hh
    have : lo = p := by omega
    subst lo
    simp [seg,hc]
  | succ k ih =>
    rw [seg,pow_succ] at *
    by_cases h : p < lo+2^k
    · exact dvd_mul_of_dvd_left (ih hl h) _
    · exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

theorem cov (k : ℕ) {p : ℕ} (hp : p.Prime) (hb : p ≤ 2^k) : p ∣ 30030 * seg 1 k := by
  by_cases h : p ∣ 30030
  · exact h.trans (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_right (seg_cov (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one (by have := hp.two_le; omega) (by omega)) _

def P₁ : ℕ := eval% (30030*seg 1 9)
def P₂ : ℕ := eval% (30030*seg 1 12)
def P₃ : ℕ := eval% (30030*seg 1 15)
def P₄ : ℕ := eval% (30030*seg 1 17)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P₁_eq : P₁ = 30030*seg 1 9 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P₂_eq : P₂ = 30030*seg 1 12 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P₃_eq : P₃ = 30030*seg 1 15 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P₄_eq : P₄ = 30030*seg 1 17 := by decide +kernel

def eg (b a : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => if a=0 then b else eg a (b%a) k

theorem eg_bound (a b : ℕ) : ∀ k, a < 2^k → eg b a (2*k+1) = a.gcd b := by
  intro k
  induction k generalizing a b with
  | zero => intro h; simp at h; simp [show a=0 by omega,eg]
  | succ k ih =>
    intro hk
    by_cases h : a = 0
    · simp [h,eg]
    by_cases hh : b%a=0
    · rw [show 2*(k+1)+1 = ((2*k+1)+1)+1 by omega,eg,if_neg h,eg,if_pos hh,Nat.gcd_rec,hh,Nat.gcd_zero_left]
    have hlt := Nat.mod_lt b (by omega : 0<a)
    have hlt' := Nat.mod_lt a (by omega : 0<b%a)
    have hle : a % (b % a) < 2^k := by
      rw [pow_succ] at hk
      by_cases hy : b%a < 2^k
      · omega
      · have e : a % (b%a) = a - b%a := by
          rw [Nat.mod_eq_sub_mod (by omega : b%a ≤ a),Nat.mod_eq_of_lt (by omega)]
        omega
    rw [show 2*(k+1)+1 = ((2*k+1)+1)+1 by omega,eg,if_neg h,eg,if_neg hh,ih _ _ hle,Nat.gcd_rec a b,Nat.gcd_rec (b%a) a]

def cop (n p : ℕ) : Bool := eg n (p%n) 73 == 1

theorem cop_ok {n P : ℕ} (hn : 2 ≤ n) (hb : n < 2^36) (h : cop n P = true) : n.gcd P = 1 := by
  simp only [cop,beq_iff_eq] at h
  rw [show 73=2*36+1 by decide,eg_bound _ _ _ ((Nat.mod_lt _ (by omega)).trans hb),← Nat.gcd_rec n P] at h
  exact h

theorem prime_coverage {n L P : ℕ} (hn : 2 ≤ n) (hb : n ≤ L^2) (hc : ∀ p, p.Prime → p ≤ L → p ∣ P)
    (hg : n.gcd P=1) : n.Prime := by
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n≠1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0<n) hnp
  have hle : n.minFac ≤ L := (Nat.pow_le_pow_iff_left (by decide)).mp (hsq.trans hb)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hc _ hm hle)
  rw [hg] at hd
  exact hm.not_dvd_one hd

theorem cover23 (p : ℕ) (hp : p.Prime) (h : p ≤ 23) : p ∣ 30030*17*19*23 := by
  interval_cases p <;> first | decide | norm_num at hp

def primeCheck (p : ℕ) : Bool :=
  if p ≤ 23 then (0x8a28ac : ℕ).testBit p else
  if p ≤ 512 then cop p (30030*17*19*23) else
  if p ≤ 262144 then cop p P₁ else
  if p ≤ 16777216 then cop p P₂ else
  if p ≤ 1073741824 then cop p P₃ else
  decide (p ≤ 17179869184) && cop p P₄

theorem primeCheck_ok {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  have small (j : ℕ) (hj : j ≤ 23) (hh : (0x8a28ac : ℕ).testBit j = true) : j.Prime := by
    interval_cases j <;> first | exact False.elim (Bool.false_ne_true hh) | norm_num
  have good {k P : ℕ} (hl : 2 ≤ p) (hb : p ≤ (2^k)^2) (hh : p < 2^36) (he : P = 30030*seg 1 k) (hc : cop p P = true) :=
    prime_coverage hl hb (fun q hq hq' => he ▸ cov k hq hq') (cop_ok hl hh hc)
  unfold primeCheck at h
  split at h
  · exact small p (by assumption) h
  split at h
  · apply prime_coverage (L:=23) (by omega) (by omega) cover23
    exact cop_ok (by omega) (by omega) h
  split at h
  · exact good (by omega) (by omega) (by omega) P₁_eq h
  split at h
  · exact good (by omega) (by omega) (by omega) P₂_eq h
  split at h
  · exact good (by omega) (by omega) (by omega) P₃_eq h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact good (by omega) (by omega) (by omega) P₄_eq h.2

abbrev Fs := List (ℕ × ℕ)

def checkDS (e : ℕ) : ℕ → Fs → ℕ
  | n, [] => if n = 1 then 1 else 0
  | n, (p,k)::fs =>
    let d := p^k
    let m := n/d
    if m*d=n ∧ m%p≠0 ∧ primeCheck p=true then
      ((p^(e*k+1)-1)/(p-1)) * checkDS e m fs
    else 0

theorem checkDS_ok {e n : ℕ} {fs : Fs} (h : checkDS e n fs ≠ 0) : checkDS e n fs = ds (n^e) := by
  induction fs generalizing n with
  | nil =>
    by_cases hn : n=1
    · simp [checkDS,hn,ds]
    · simp [checkDS,hn] at h
  | cons x fs ih =>
    obtain ⟨p,k⟩ := x
    let m := n/p^k
    change (if m*p^k=n ∧ m%p≠0 ∧ primeCheck p=true then _ else 0) ≠ 0 at h
    by_cases hm : m*p^k=n ∧ m%p≠0 ∧ primeCheck p=true
    · simp only [if_pos hm] at h
      have hrec : checkDS e m fs ≠ 0 := by
        intro hz
        change ((p^(e*k+1)-1)/(p-1))*checkDS e m fs ≠ 0 at h
        simp [hz] at h
      have hp := primeCheck_ok hm.2.2
      have hc : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr (by simpa [Nat.dvd_iff_mod_eq_zero] using hm.2.1)).symm
      have heq : ds (n^e) = ds (m^e)*ds (p^(k*e)) := by
        rw [← hm.1,mul_pow, ← pow_mul,ds_sum,((hc.pow_left e).pow_right (k*e)).sum_divisors_mul, ← ds_sum, ← ds_sum]
      have hpw : ds (p^(k*e)) = (p^(e*k+1)-1)/(p-1) := by
        rw [ds,ArithmeticFunction.sigma_one_apply_prime_pow hp,mul_comm k e,Nat.geomSum_eq hp.two_le]
      change (if m*p^k=n ∧ m%p≠0 ∧ primeCheck p=true then ((p^(e*k+1)-1)/(p-1))*checkDS e m fs else 0) = _
      rw [if_pos hm,ih hrec,heq,hpw,mul_comm]
    · simp [hm] at h

def make (n : ℕ) : Fs :=
  let xs := n.primeFactorsList
  xs.dedup.map fun p => (p, xs.count p)

def getDS (e : ℕ) (c : Fs) : ℕ := c.foldl (fun a (p,k) => a*((p^(e*k+1)-1)/(p-1))) 1

def may (x : ℕ) := (0x2060216020603170206021702070317 : ℕ).testBit (x%128) &&
  (0x526583932c54b97 : ℕ).testBit (x%63) && (0x1b79ea1bb7615e7b7 : ℕ).testBit (x%65)

theorem mask {m w : ℕ} (hm : 0 < m)
    (ht : ∀ i : Fin m, w.testBit (i.val^2%m) = true ∧ w.testBit (2*i.val^2%m) = true)
    {a r : ℕ} : w.testBit (2^a*r^2%m) = true := by
  have hh (t : ℕ) := ht ⟨t%m,Nat.mod_lt _ hm⟩
  have h1 (t : ℕ) : (t%m)^2%m = t^2%m := (Nat.mod_modEq t m).pow 2
  have h2 (t : ℕ) : 2*(t%m)^2%m = 2*t^2%m := (Nat.ModEq.refl 2).mul ((Nat.mod_modEq t m).pow 2)
  have e : (2^(a/2)*r)^2 = 2^(a/2*2)*r^2 := by rw [mul_pow,pow_mul]
  by_cases h : a = a/2*2
  · have v : 2^a*r^2 = (2^(a/2)*r)^2 := by rw [e,←h]
    rw [v]
    exact h1 _ ▸ (hh _).1
  · have v : 2^a*r^2 = 2*(2^(a/2)*r)^2 := by
      rw [e]
      conv_lhs => rw [show a=a/2*2+1 by omega,pow_succ]
      ring
    rw [v]
    exact h2 _ ▸ (hh _).2

theorem may_yes {x : ℕ} (h : Shape x) : may x = true := by
  obtain ⟨a,r,_,rfl⟩ := h
  simp only [may,Bool.and_eq_true]
  exact ⟨⟨mask (by decide) (by decide +kernel),mask (by decide) (by decide +kernel)⟩,mask (by decide) (by decide +kernel)⟩

def trivialStop (x k : ℕ) : Bool := decide (x ≤ 2) || x%3==0 ||
  (decide (2 ≤ k) && !(x%3==2 && x%2==0) && !may x)

theorem trivial_ok {x k : ℕ} (h : trivialStop x k = true) : (F^[k+1]) x ≤ 2 := by
  simp only [trivialStop,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at h
  rcases h with ((h|h)|h)
  · exact stay h _
  · rw [iterate_succ_apply]; exact stay ((triple (Nat.dvd_of_mod_eq_zero h)).trans (by decide)) _
  · have h3 : (F^[3]) x ≤ 2 := by
      by_contra! hh
      rcases active3 hh with e|e
      · have he := e.2
        rw [Nat.even_iff] at he
        simp [e.1,he] at h
      · have ha := earlier hh (i:=1) (by decide)
        change 2 < F x at ha
        have hs := may_yes (shape_of_even (by omega : 0 < F x) e.2)
        simp [hs] at h
    have he := stay h3 (k+1-3)
    rw [← iterate_add_apply,show k+1-3+3=k+1 by omega] at he
    exact he

def vShort (x : ℕ) : ℕ → List Fs → Bool
  | 0, _ => decide (x ≤ 2)
  | k+1, fs => trivialStop x k || match fs with
    | [] => false
    | c::cs => let d := checkDS 1 (2*x) c
               !(d==0) && vShort (4*x+1-d) k cs

theorem short_ok {x k : ℕ} {cs : List Fs} (h : vShort x k cs = true) : (F^[k]) x ≤ 2 := by
  induction k generalizing x cs with
  | zero => simpa [vShort] using h
  | succ k ih =>
    simp only [vShort,Bool.or_eq_true] at h
    rcases h with ht|h
    · exact trivial_ok ht
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at h
      by_cases hx : x=0
      · exact stay (by omega) _
      · have e := checkDS_ok h.1
        rw [pow_one] at e
        rw [iterate_succ_apply,F,if_neg hx]
        exact ih (by simpa only [e] using h.2)

def gShort (x : ℕ) : ℕ → List Fs
  | 0 => []
  | k+1 => if trivialStop x k then [] else
    let c := make (2*x)
    c :: gShort (4*x+1-getDS 1 c) k

def B : ℕ := 15742220288

def jump (s u d : ℕ) := d+1-4*u*(d-s)

theorem jump_eq {r : ℕ} (hr : Odd r) (a : ℕ) : F (2^a*r^2) = jump (r^2) (2^a) (ds (r^2)) := by
  have hz : r≠0 := by rintro rfl; simp at hr
  have hp : 2^a*r^2 ≠ 0 := by positivity
  have hd : r^2 ≤ ds (r^2) := by
    rw [ds_sum]
    exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,pow_ne_zero _ hz⟩)
  have h1 : 1 ≤ (4:ℕ)*2^a := by have := Nat.one_le_two_pow (n:=a); omega
  have e1 : (4*2^a-1)*ds (r^2)+ds (r^2) = 4*2^a*ds (r^2) := by
    calc
      _ = (4*2^a-1+1)*ds (r^2) := by ring
      _ = _ := by rw [Nat.sub_add_cancel h1]
  have e2 : 4*2^a*r^2+4*2^a*(ds (r^2)-r^2) = 4*2^a*ds (r^2) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hd]
  rw [F,if_neg hp,ds_split _ _ (hr.pow : Odd (r^2))]
  unfold jump
  rw [←mul_assoc]
  omega

def vRow (s u d : ℕ) : ℕ → List (List Fs) → Bool
  | 0, _ => true
  | k+1, l =>
    let n := u*s
    let nx := jump s u d
    decide (n > B) || decide (nx ≤ 2) || match l with
    | [] => false
    | c::cs => (n==1682 || n==7678441 || vShort nx 5 c) && vRow s (2*u) d k cs

def Listed (n : ℕ) := (F^[6]) n ≤ 2 ∨ n=1682 ∨ n=7678441

theorem row_ok {r b a k : ℕ} {l : List (List Fs)} (hr : Odd r) (ha : a < k) (hb : 2^(b+a)*r^2 ≤ B)
    (h : vRow (r^2) (2^b) (ds (r^2)) k l = true) : Listed (2^(b+a)*r^2) := by
  induction k generalizing b a l with
  | zero => omega
  | succ k ih =>
    simp only [vRow,Bool.or_eq_true,decide_eq_true_eq] at h
    have hu : (2:ℕ)^b ≤ 2^(b+a) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases h with ((h|h)|h)
    · have hb' := Nat.mul_le_mul_right (r^2) hu
      omega
    · left
      rw [show 6=5+1 by decide,iterate_succ_apply,jump_eq hr]
      have he := Nat.mul_le_mul_right (ds (r^2)-r^2) (Nat.mul_le_mul_left 4 hu)
      apply stay
      unfold jump at h ⊢
      omega
    cases l with
    | nil => simp at h
    | cons c cs =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
      cases a with
      | zero =>
        rw [add_zero]
        rcases h.1 with ((e|e)|e)
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
        · left
          rw [show 6=5+1 by decide,iterate_succ_apply,jump_eq hr]
          exact short_ok e
      | succ a =>
        rw [show b+(a+1)=b+1+a by omega] at hb ⊢
        apply ih (by omega) hb
        simpa only [pow_succ'] using h.2

def gRow (s u d : ℕ) : ℕ → List (List Fs)
  | 0 => []
  | k+1 =>
    let n := u*s
    let nx := jump s u d
    if n > B || nx ≤ 2 then [] else
    (if n == 1682 || n == 7678441 then [] else gShort nx 5) :: gRow s (2*u) d k

abbrev Entry := Fs × List (List Fs)

def item (i : ℕ) (c : Entry) :=
  let r := 2*i+1
  r%3==0 || decide (r^2>B) ||
    let d := checkDS 2 r c.1
    !(d==0) && vRow (r^2) 1 d 35 c.2

theorem item_ok {i a : ℕ} {c : Entry} (h : item i c = true) (ha : a < 35) (hb : 2^a*(2*i+1)^2 ≤ B) : Listed (2^a*(2*i+1)^2) := by
  let r := 2*i+1
  change 2^a*r^2 ≤ B at hb
  have hr : Odd r := ⟨i,rfl⟩
  change Listed (2^a*r^2)
  change (r%3==0 || decide (r^2 > B) || (!(checkDS 2 r c.1==0) && vRow (r^2) 1 (checkDS 2 r c.1) 35 c.2)) = true at h
  simp only [Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne,decide_eq_true_eq,Bool.and_eq_true] at h
  rcases h with ((h|h)|h)
  · left
    rw [show 6=5+1 by decide,iterate_succ_apply]
    have hd : 3 ∣ 2^a*r^2 := dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide)) _
    exact stay ((triple hd).trans (by decide)) _
  · have hh := Nat.mul_le_mul_right (r^2) (Nat.one_le_two_pow (n:=a))
    simp only [one_mul] at hh
    omega
  · have e := checkDS_ok h.1
    have hrow := h.2
    rw [e] at hrow
    have hh := row_ok (b:=0) hr ha (by simpa using hb : 2^(0+a)*r^2 ≤ B) hrow
    simpa using hh

def gItem (i : ℕ) : Entry :=
  let r := 2*i+1
  if r%3=0 || r*r>B then ([],[]) else
    let c := make r
    (c,gRow (r*r) 1 (getDS 2 c) 35)

def block (lo : ℕ) : ℕ → List Entry → Bool
  | 0,_ => true
  | _+1,[] => false
  | k+1,c::cs => item lo c && block (lo+1) k cs

def gen (lo n : ℕ) : List Entry := (List.range n).map fun i => gItem (lo+i)

def group (lo : ℕ) : ℕ → List (List Entry) → Bool
  | 0, _ => true
  | _+1, [] => false
  | k+1, c::cs => block lo 256 c && group (lo+256) k cs

def genGroup (lo n : ℕ) : List (List Entry) := (List.range n).map fun i => gen (lo+256*i) 256

theorem block_ok {lo k i : ℕ} {cs : List Entry} (hl : lo ≤ i) (hu : i < lo+k) (h : block lo k cs = true) : ∃ c, item i c = true := by
  induction k generalizing lo cs with
  | zero => omega
  | succ k ih =>
    cases cs with
    | nil => simp [block] at h
    | cons c cs =>
      simp only [block,Bool.and_eq_true] at h
      by_cases e : i=lo
      · exact ⟨c,e ▸ h.1⟩
      · exact ih (by omega : lo+1 ≤ i) (by omega) h.2

theorem group_ok {lo k i : ℕ} {cs : List (List Entry)} (hl : lo ≤ i) (hu : i < lo+256*k) (h : group lo k cs = true) : ∃ c, item i c = true := by
  induction k generalizing lo cs with
  | zero => omega
  | succ k ih =>
    cases cs with
    | nil => simp [group] at h
    | cons c cs =>
      simp only [group,Bool.and_eq_true] at h
      by_cases e : i<lo+256
      · exact block_ok hl e h.1
      · exact ih (by omega : lo+256 ≤ i) (by omega) h.2

theorem useGroup {lo i : ℕ} (h : ∃ c, group lo 16 c = true) (hl : lo ≤ i) (hu : i < lo+4096) : ∃ c, item i c = true := by
  obtain ⟨c,hc⟩ := h
  exact group_ok hl hu hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g0 : ∃ c, group 0 16 c = true := ⟨eval% genGroup 0 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g1 : ∃ c, group 4096 16 c = true := ⟨eval% genGroup 4096 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g2 : ∃ c, group 8192 16 c = true := ⟨eval% genGroup 8192 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g3 : ∃ c, group 12288 16 c = true := ⟨eval% genGroup 12288 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g4 : ∃ c, group 16384 16 c = true := ⟨eval% genGroup 16384 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g5 : ∃ c, group 20480 16 c = true := ⟨eval% genGroup 20480 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g6 : ∃ c, group 24576 16 c = true := ⟨eval% genGroup 24576 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g7 : ∃ c, group 28672 16 c = true := ⟨eval% genGroup 28672 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g8 : ∃ c, group 32768 16 c = true := ⟨eval% genGroup 32768 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g9 : ∃ c, group 36864 16 c = true := ⟨eval% genGroup 36864 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g10 : ∃ c, group 40960 16 c = true := ⟨eval% genGroup 40960 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g11 : ∃ c, group 45056 16 c = true := ⟨eval% genGroup 45056 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g12 : ∃ c, group 49152 16 c = true := ⟨eval% genGroup 49152 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g13 : ∃ c, group 53248 16 c = true := ⟨eval% genGroup 53248 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g14 : ∃ c, group 57344 16 c = true := ⟨eval% genGroup 57344 16, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem g15 : ∃ c, group 61440 16 c = true := ⟨eval% genGroup 61440 16, by decide +kernel⟩

theorem table (i : ℕ) (hi : i < 62734) : ∃ c, item i c = true := by
  have b : i/4096 < 16 := by omega
  interval_cases e : i/4096
  · exact useGroup g0 (by omega) (by omega)
  · exact useGroup g1 (by omega) (by omega)
  · exact useGroup g2 (by omega) (by omega)
  · exact useGroup g3 (by omega) (by omega)
  · exact useGroup g4 (by omega) (by omega)
  · exact useGroup g5 (by omega) (by omega)
  · exact useGroup g6 (by omega) (by omega)
  · exact useGroup g7 (by omega) (by omega)
  · exact useGroup g8 (by omega) (by omega)
  · exact useGroup g9 (by omega) (by omega)
  · exact useGroup g10 (by omega) (by omega)
  · exact useGroup g11 (by omega) (by omega)
  · exact useGroup g12 (by omega) (by omega)
  · exact useGroup g13 (by omega) (by omega)
  · exact useGroup g14 (by omega) (by omega)
  · exact useGroup g15 (by omega) (by omega)

theorem small_check {n : ℕ} (h : Shape n) (hn : n ≤ B) : Listed n := by
  obtain ⟨a,r,hr,rfl⟩ := h
  obtain ⟨i,hi⟩ := hr
  have b : B = 15742220288 := rfl
  have hrle : r^2 ≤ B := by
    have hh := Nat.mul_le_mul_right (r^2) (Nat.one_le_two_pow (n:=a))
    simpa using hh.trans hn
  have hil : i < 62734 := by nlinarith
  have hal : a < 35 := by
    by_contra! hh
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) hh
    have h1 : 1 ≤ r^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    have h3 := Nat.mul_le_mul_left (2^a) h1
    norm_num at h2
    simp only [mul_one] at h3
    omega
  obtain ⟨c,hc⟩ := table i hil
  have er : 2*i+1=r := by omega
  have hh := item_ok hc hal (by rwa [er])
  rwa [er] at hh

def vOrbit (x : ℕ) : ℕ → List Fs → Option ℕ
  | 0, _ => some x
  | _+1, [] => none
  | k+1, c::cs =>
    let d := checkDS 1 (2*x) c
    if d = 0 then none else vOrbit (4*x+1-d) k cs

def gOrbit (x : ℕ) : ℕ → List Fs
  | 0 => []
  | k+1 => let c := make (2*x); c :: gOrbit (4*x+1-getDS 1 c) k

theorem orbit_ok {x k y : ℕ} {cs : List Fs} (h : vOrbit x k cs = some y) : (F^[k]) x = y := by
  induction k generalizing x cs with
  | zero => simpa [vOrbit] using h
  | succ k ih =>
    cases cs with
    | nil => simp [vOrbit] at h
    | cons c cs =>
      by_cases he : checkDS 1 (2*x) c = 0
      · simp [vOrbit,he] at h
      · simp [vOrbit,he] at h
        have hd := checkDS_ok he
        rw [pow_one] at hd
        have hx : x ≠ 0 := by
          intro hz
          apply he
          rw [hd,hz]
          simp [ds]
        rw [iterate_succ_apply,F,if_neg hx]
        exact ih (hd ▸ h)

set_option maxRecDepth 16384 in
theorem witness : 2 < (F^[7]) B ∧ (F^[8]) B = 0 := by
  have h7 : (F^[7]) B = 8667 := orbit_ok (cs:=eval% gOrbit B 7) (by decide +kernel)
  have h8 : (F^[8]) B = 0 := orbit_ok (cs:=eval% gOrbit B 8) (by decide +kernel)
  omega

set_option maxRecDepth 16384 in
theorem tail : (F^[7]) 1682 ≤ 2 ∧ (F^[7]) 7678441 = 0 := by
  have h1 : (F^[7]) 1682 = 1 := orbit_ok (cs:=eval% gOrbit 1682 7) (by decide +kernel)
  have h2 : (F^[7]) 7678441 = 0 := orbit_ok (cs:=eval% gOrbit 7678441 7) (by decide +kernel)
  omega

theorem witness_hit : HasLifetime B 8 := by
  refine ⟨by decide,?_,?_⟩
  · change (step^[8]) B ≤ 2
    rw [← F_eq,witness.2]
    decide
  · intro i hi
    change (step^[i]) B ≤ 2 at hi
    rw [← F_eq] at hi
    by_contra! h
    exact (not_le_of_gt (earlier witness.1 (show i ≤ 7 by omega))) hi

theorem zero_iter (d : ℕ) : (F^[d]) 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply',ih]; rfl

theorem noPow {x : ℕ} (life : HasLifetime x 8) (hd : (F^[8]) x=0) :
    ¬ ∃ t k : ℕ, (step^[t]) x = 2^k := by
  rintro ⟨t,k,h⟩
  rw [← F_eq] at h
  by_cases hle : 8 ≤ t
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm 8 d,iterate_add_apply,hd,zero_iter] at h
    exact (pow_ne_zero k (by decide : (2:ℕ)≠0)) h.symm
  · have hp : (F^[t+1]) x = 2 := by rw [iterate_succ_apply',h,Fpow]
    have hle' : 8 ≤ t+1 := life.2.2 (show (step^[t+1]) x ≤ 2 by rw [← F_eq,hp])
    have h8 : t+1=8 := by omega
    rw [h8,hd] at hp
    contradiction

end Cert543

open Function OMA.S_oeis_a394543 Cert543 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394543.main) := by
  classical
  let ex : ∃ x, HasLifetime x 8 := ⟨B,witness_hit⟩
  let x := Nat.find ex
  have hx : x ≤ B := Nat.find_min' ex witness_hit
  have life : HasLifetime x 8 := Nat.find_spec ex
  intro h
  apply noPow life _ (h 8 x ⟨life, fun _ h' => Nat.find_min' ex h'⟩)
  have active (i : ℕ) (hi : i < 8) : 2 < (F^[i]) x := by
    rw [F_eq]
    by_contra! hh
    exact (not_le_of_gt hi) (life.2.2 hh)
  have exshape (hs : Shape x) : False := by
    rcases small_check hs hx with hstop|hval|hval
    · exact (not_le_of_gt (active 6 (by decide))) hstop
    · have hh := active 7 (by decide)
      rw [hval] at hh
      exact (not_le_of_gt hh) tail.1
    · have hh := active 7 (by decide)
      rw [hval,tail.2] at hh
      omega
  rcases active4 (active 4 (by decide)) with hs|hs
  · exact (exshape hs).elim
  have hx0 : 2 < x := active 0 (by decide)
  have hb : F x ≤ B := by have := decrease hx0; omega
  rcases small_check hs hb with hstop|hval|hval
  · have hh := active 7 (by decide)
    rw [show 7=6+1 by decide,iterate_succ_apply] at hh
    omega
  · have he : Even (F x) := by rw [hval]; decide
    exact (exshape (shape_of_even (by omega) he)).elim
  · rw [show 8=7+1 by decide,iterate_succ_apply,hval,tail.2]
