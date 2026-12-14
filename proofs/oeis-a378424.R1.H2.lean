import OMAReductions.R_oeis_a378424_R1
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Cancelling the multiples of p from a central binomial coefficient

Writing the binomial coefficient as a quotient of two products and
separating positions divisible by p gives an exact natural-number
identity with no rational denominators.
-/

namespace Conjectures.CatalanDivisibility
open Finset

def rise (a n : ℕ) := ∏ i∈range n,(a+i+1)

def kept (p n t : ℕ) := ∏ i∈range n,if p∣i+1 then 1 else t+i+1
def dropped (p n t : ℕ) := ∏ i∈range n,if p∣i+1 then t+i+1 else 1

theorem rise_pos (a n : ℕ) : 0<rise a n := prod_pos fun _ _ => by omega

theorem fact_rise (a n : ℕ) : a.factorial*rise a n=(a+n).factorial := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,prod_range_succ,← rise,← Nat.mul_assoc,ih,← Nat.add_assoc,Nat.factorial_succ,mul_comm]

theorem central_rise (n : ℕ) : n.centralBinom*rise 0 n=rise n n := by
  apply Nat.eq_of_mul_eq_mul_left n.factorial_pos
  have f:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega,show 2*n=n+n by omega] at f
  have g:=fact_rise 0 n
  simp only [Nat.factorial_zero,one_mul,zero_add] at g
  rw [g,fact_rise]
  simp only [Nat.centralBinom,two_mul,Nat.mul_two]
  convert f using 1 <;> ac_rfl

theorem rise_split (p n t : ℕ) : rise t n=kept p n t*dropped p n t := by
  unfold rise kept dropped
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : p ∣ i+1 <;> simp [h]

theorem dropped_block (p n d : ℕ) (hp : 0<p) :
    (∏ j∈range p,if p∣p*n+j+1 then p*d+(p*n+j)+1 else 1)=p*(d+n+1) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [prod_range_succ]
  have small : (∏ j∈range k,if k+1 ∣ (k+1)*n+j+1 then (k+1)*d+((k+1)*n+j)+1 else 1)=1 := by
    apply prod_eq_one
    intro j hj
    have jlt:=mem_range.mp hj
    rw [if_neg]
    rw [Nat.add_assoc,Nat.dvd_add_right (dvd_mul_right _ _)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [small,one_mul,if_pos (show k+1∣(k+1)*n+k+1 from ⟨n+1,by ring⟩)]
  simp only [Nat.succ_eq_add_one]; ring

theorem dropped_eq (p n d : ℕ) (hp : 0<p) : dropped p (p*n) (p*d)=p^n*rise d n := by
  induction n with
  | zero => simp [dropped,rise]
  | succ n ih =>
    rw [Nat.mul_succ,dropped,prod_range_add,← dropped,dropped_block _ _ _ hp,ih,
      show rise d (n+1)=rise d n*(d+n+1) by simp only [rise,prod_range_succ],pow_succ]
    ring

theorem central_cancel (p n : ℕ) (hp : 0<p) :
    (p*n).centralBinom*kept p (p*n) 0=n.centralBinom*kept p (p*n) (p*n) := by
  have f:=central_rise (p*n)
  rw [rise_split p (p*n) 0,rise_split p (p*n) (p*n)] at f
  have d0:=dropped_eq p n 0 hp
  simp only [mul_zero] at d0
  rw [d0,dropped_eq p n n hp,← central_rise] at f
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos hp _) (rise_pos 0 n))
  simpa only [mul_assoc,mul_left_comm,mul_comm] using f

def indices (p n : ℕ) := (Icc 1 n).filter (fun i => ¬p∣i)

theorem kept_indices (p n t : ℕ) : kept p n t=∏ i∈indices p n,(t+i) := by
  unfold indices
  rw [prod_filter]
  have e : Icc 1 n=Ico 1 (n+1) := by ext i; simp
  rw [e,prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  unfold kept
  apply prod_congr rfl
  intro i _
  rw [Nat.add_comm 1 i]
  simp only [Nat.add_assoc,ite_not]

theorem kept_coprime (p n : ℕ) (hp : Nat.Prime p) : p.Coprime (kept p n 0) := by
  rw [kept_indices]
  apply Nat.Coprime.prod_right
  intro i hi
  simpa only [zero_add] using hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2

end Conjectures.CatalanDivisibility

/-! # Pairing complementary unit positions in the binomial product

For M = pm and p not dividing i, pair i with M−i. The two shifted
factors differ from the unshifted product by exactly 2M². The only
possible fixed position is M/2. It is absent for odd p and for p=2
with m even.
-/

namespace Conjectures.CatalanDivisibility
open Finset

private theorem paired_product {A R : Type*} [DecidableEq A] [CommMonoid R]
    (s : Finset A) (r : A → A) (f g : A → R)
    (mem : ∀ x∈s,r x∈s) (inv : ∀ x∈s,r (r x)=x)
    (free : ∀ x∈s,r x≠x) (pair : ∀ x∈s,f x*f (r x)=g x*g (r x)) :
    ∏ x∈s,f x=∏ x∈s,g x := by
  induction s using Finset.strongInduction with
  | H s ih =>
    obtain rfl|⟨x,hx⟩:=s.eq_empty_or_nonempty
    · simp
    have sub : {x,r x}⊆s := by simp [insert_subset_iff,hx,mem x hx]
    let t:=s \ {x,r x}
    have smaller : t⊂s := ssubset_iff.mpr ⟨x,by simp [t,insert_subset_iff,hx]⟩
    have step : ∀ a∈t,r a∈t := by
      intro a ha
      obtain ⟨ha,na⟩:=mem_sdiff.mp ha
      apply mem_sdiff.mpr
      refine ⟨mem a ha,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at na ⊢
      constructor
      · intro e
        exact na.2 ((inv a ha).symm.trans (congrArg r e))
      · intro e
        exact na.1 ((inv a ha).symm.trans ((congrArg r e).trans (inv x hx)))
    have rest:=ih t smaller step (fun a ha => inv a (sdiff_subset ha))
      (fun a ha => free a (sdiff_subset ha)) (fun a ha => pair a (sdiff_subset ha))
    rw [← prod_sdiff sub (f:=f),← prod_sdiff sub (f:=g)]
    change (∏ a∈t,f a)*_= (∏ a∈t,g a)*_
    rw [rest]
    simp only [prod_insert (by simpa using (free x hx).symm : x∉{r x}),prod_singleton,pair x hx]

private theorem partner_mem {p M i : ℕ} (hp : p∣M) (hi : i∈indices p M) : M-i∈indices p M := by
  obtain ⟨range,unit⟩:=mem_filter.mp hi
  obtain ⟨lo,le⟩:=mem_Icc.mp range
  have ne : i≠M := by rintro rfl; exact unit hp
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  intro h
  apply unit
  have eq : M-(M-i)=i := by omega
  exact eq ▸ Nat.dvd_sub hp h

private theorem partner_free {p n i : ℕ} (hp : Nat.Prime p) (safe : p≠2 ∨ 2∣n)
    (hi : i∈indices p (p*n)) : p*n-i≠i := by
  obtain ⟨range,unit⟩:=mem_filter.mp hi
  have le:=(mem_Icc.mp range).2
  intro eq
  have mm : p*n=2*i := by omega
  have d : p∣2*i := mm ▸ dvd_mul_right p n
  rcases hp.dvd_mul.mp d with h|h
  · have p2 : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    have even:=safe.resolve_left (by simp)
    have en : n=i := by omega
    exact unit (en ▸ even)
  · exact unit h

theorem kept_pair {p n q : ℕ} (hp : Nat.Prime p) (safe : p≠2 ∨ 2∣n)
    (modulus : q∣2*(p*n)^2) :
    (kept p (p*n) (p*n):ZMod q)=(kept p (p*n) 0:ZMod q) := by
  let M:=p*n
  rw [kept_indices,kept_indices]
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_zero,zero_add]
  change (∏ i∈indices p M,((M:ZMod q)+i))=∏ i∈indices p M,(i:ZMod q)
  apply paired_product _ (fun i => M-i) _ _ (fun _ h => partner_mem (dvd_mul_right p n) h)
    (fun _ h => Nat.sub_sub_self (mem_Icc.mp (mem_filter.mp h).1).2) (fun _ h => partner_free hp safe h)
  intro i hi
  have le:=(mem_Icc.mp (mem_filter.mp hi).1).2
  have z := (ZMod.natCast_eq_zero_iff (2*M^2) q).mpr modulus
  push_cast at z
  rw [Nat.cast_sub le]
  linear_combination z

theorem central_mod {p n q : ℕ} (hp : Nat.Prime p) (safe : p≠2 ∨ 2∣n)
    (co : q.Coprime (kept p (p*n) 0)) (m : q∣2*(p*n)^2) :
    (p*n).centralBinom ≡ n.centralBinom [MOD q] := by
  apply Nat.ModEq.cancel_right_of_coprime co
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have eq:=congrArg (fun t : ℕ => (t:ZMod q)) (central_cancel p n hp.pos)
  push_cast at eq ⊢
  rwa [kept_pair hp safe m] at eq

end Conjectures.CatalanDivisibility

/-! # The first doubling at an odd index

Every odd factor changes sign modulo four when shifted by twice an odd
number. An odd number of sign changes, together with the even central
binomial coefficient, gives a congruence modulo eight.
-/

namespace Conjectures.CatalanDivisibility
open Finset

private theorem kept_two_succ (k t : ℕ) :
    kept 2 (2*(k+1)) t=kept 2 (2*k) t*(t+2*k+1) := by
  rw [show 2*(k+1)=2*k+1+1 by omega,kept,prod_range_succ,prod_range_succ]
  rw [if_pos (show 2∣2*k+1+1 by omega),if_neg (show ¬2∣2*k+1 by omega)]
  simp [kept]

private theorem shift_four (n k : ℕ) (hn : ¬2∣n) :
    (kept 2 (2*k) (2*n):ZMod 4)=(-1)^k*(kept 2 (2*k) 0:ZMod 4) := by
  induction k with
  | zero => simp [kept]
  | succ k ih =>
    rw [kept_two_succ,kept_two_succ,Nat.cast_mul,Nat.cast_mul,ih,pow_succ]
    have h : 4∣2*n+2*(2*k+1) := by omega
    have e:=(ZMod.natCast_eq_zero_iff _ 4).mpr h
    push_cast at e ⊢
    have v : (2:ZMod 4)*n+2*k+1= -(2*k+1) := by linear_combination e
    rw [show (2:ZMod 4)*n+2*k+1= -(2*k+1) from v]
    ring

theorem binary_sum (n : ℕ) (hn : ¬2∣n) :
    8∣(2*n).centralBinom+n.centralBinom := by
  let A:=kept 2 (2*n) 0
  let B:=kept 2 (2*n) (2*n)
  have h : 4∣B+A := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,show (B:ZMod 4)=(-1)^n*(A:ZMod 4) from shift_four n n hn]
    have odd : Odd n := Nat.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))
    simp [odd.neg_one_pow]
  have H : 8∣n.centralBinom*(B+A) := by
    exact mul_dvd_mul (Nat.two_dvd_centralBinom_of_one_le (by omega : 0<n)) h
  rw [Nat.mul_add,← central_cancel 2 n (by decide),← Nat.add_mul] at H
  have co : Nat.Coprime 8 A := (kept_coprime 2 (2*n) Nat.prime_two).pow_left 3
  exact co.dvd_of_dvd_mul_right H

end Conjectures.CatalanDivisibility

/-! # Primitive balanced counts by Möbius inversion

The divisor sum of the primitive counts is the central binomial
coefficient. We record positivity and a prime-power layer formula
before extracting the Lyndon exponents.
-/

namespace Conjectures.CatalanDivisibility
open Finset ArithmeticFunction

def primitive (n : ℕ) : ℤ := ∑ x∈n.divisorsAntidiagonal, moebius x.1*(x.2.centralBinom:ℤ)

theorem primitive_sum (n : ℕ) (hn : 0<n) :
    ∑ d∈n.divisors,primitive d=(n.centralBinom:ℤ) :=
  (sum_eq_iff_sum_mul_moebius_eq (f:=primitive) (g:=fun n => (n.centralBinom:ℤ))).mpr
    (fun _ _ => rfl) n hn

theorem prior_binomials (n : ℕ) : ∑ j∈range n,(j.centralBinom:ℤ) ≤ n.centralBinom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h:=Nat.succ_mul_centralBinom_succ n
    have h' : 2*n.centralBinom ≤ (n+1).centralBinom := by
      apply Nat.le_of_mul_le_mul_left (c:=n+1) (by nlinarith [Nat.zero_le (n*n.centralBinom)]) (by omega)
    exact_mod_cast (show ∑ j∈range n,(j.centralBinom:ℤ) + (n.centralBinom:ℤ) ≤ ((n+1).centralBinom:ℤ) by
      push_cast at *; linarith [show (2:ℤ)*n.centralBinom ≤ (n+1).centralBinom by exact_mod_cast h'])

theorem primitive_bounds (n : ℕ) : 0≤primitive n ∧ primitive n≤n.centralBinom := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases h0 : n=0
  · subst n; simp [primitive]
  have hn : n∈n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,h0⟩
  let s:=n.divisors.erase n
  have sub : s⊆range n := by
    intro d hd
    obtain ⟨ne,h⟩:=mem_erase.mp hd
    exact mem_range.mpr (lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors h)) ne)
  have eqn:=sum_erase_add n.divisors primitive hn
  rw [primitive_sum n (by omega)] at eqn
  have lo : 0≤∑ d∈s,primitive d := sum_nonneg fun d h => (ih d (mem_range.mp (sub h))).1
  have hi : ∑ d∈s,primitive d ≤ n.centralBinom := calc
    _ ≤ ∑ d∈s,(d.centralBinom:ℤ) := sum_le_sum fun d h => (ih d (mem_range.mp (sub h))).2
    _ ≤ ∑ d∈range n,(d.centralBinom:ℤ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := prior_binomials n
  change (∑ d∈s,primitive d)+primitive n=_ at eqn
  omega

theorem divisor_product_sum {a b : ℕ} (h : a.Coprime b) (f : ℕ → ℤ) :
    ∑ d∈(a*b).divisors,f d=∑ x∈a.divisors,∑ y∈b.divisors,f (x*y) := by
  rw [h.divisors_mul,sum_map]
  change (∑ z ∈ (a.divisors ×ˢ b.divisors).attach, f (z.val.1*z.val.2)) = _
  rw [sum_attach (f:=fun z : ℕ×ℕ => f (z.1*z.2)),sum_product]

theorem primitive_layer {p m : ℕ} (hp : p.Prime) (hm : 0<m) (hn : ¬p∣m) (e : ℕ) :
    ∑ d∈m.divisors,primitive (p^(e+1)*d) =
      ((p^(e+1)*m).centralBinom:ℤ)-(p^e*m).centralBinom := by
  have sums (k : ℕ) :
      (∑ j∈range (k+1),∑ d∈m.divisors,primitive (p^j*d))=((p^k*m).centralBinom:ℤ) := by
    rw [← primitive_sum _ (Nat.mul_pos (pow_pos hp.pos _) hm),divisor_product_sum ((hp.coprime_iff_not_dvd.mpr hn).pow_left k),Nat.sum_divisors_prime_pow hp]
  have h:=sums (e+1)
  rw [sum_range_succ,sums] at h
  linarith

/-- Invert a divisor sum restricted to the numbers coprime to p. -/
theorem invert_dvd (p : ℕ) (q : ℤ) (f : ℕ → ℤ)
    (h : ∀ m,0<m → ¬p∣m → q∣∑ d∈m.divisors,f d) :
    ∀ m,0<m → ¬p∣m → q∣f m := by
  intro m
  induction m using Nat.strong_induction_on with | _ m ih
  intro hm hu
  have self:=Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩
  have r:=h m hm hu
  rw [← sum_erase_add _ _ self] at r
  exact (dvd_add_right (Finset.dvd_sum fun d hd => by
    obtain ⟨ne,hd⟩:=mem_erase.mp hd
    have div:=Nat.dvd_of_mem_divisors hd
    exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hm div) ne) (Nat.pos_of_mem_divisors hd) (fun H => hu (H.trans div)))).mp r

end Conjectures.CatalanDivisibility

/-! # Lifting the binomial congruences through divisor sums -/

namespace Conjectures.CatalanDivisibility
open Finset

def count (n : ℕ) := (primitive n).toNat

@[simp] theorem cast_count (n : ℕ) : (count n : ℤ)=primitive n :=
  Int.toNat_of_nonneg (primitive_bounds n).1

theorem count_even {n : ℕ} (hn : 0<n) : 2∣count n := by
  apply Int.natCast_dvd_natCast.mp
  rw [cast_count]
  apply invert_dvd 0 2 primitive _ n hn (by simpa using hn.ne')
  intro m hm _
  rw [primitive_sum m hm]
  exact_mod_cast Nat.two_dvd_centralBinom_of_one_le hm

private theorem lift_central {p q : ℕ} (hp : p.Prime) (e : ℕ)
    (step : ∀ d,0<d → ¬p∣d → (q:ℤ)∣((p^(e+1)*d).centralBinom:ℤ)-(p^e*d).centralBinom)
    (m : ℕ) (hm : 0<m) (hn : ¬p∣m) : q∣count (p^(e+1)*m) := by
  apply Int.natCast_dvd_natCast.mp
  rw [cast_count]
  apply invert_dvd p q (fun d => primitive (p^(e+1)*d)) _ m hm hn
  intro d hd hunit
  rw [primitive_layer hp hd hunit]
  exact step d hd hunit

theorem odd_layer {p m : ℕ} (hp : p.Prime) (h2 : p≠2) (hm : 0<m) (hu : ¬p∣m)
    (e : ℕ) : (p^(e+1))^2∣count (p^(e+1)*m) := by
  apply lift_central hp e _ m hm hu
  intro d _ _
  let t:=p^e*d
  have form : p*t=p^(e+1)*d := by dsimp [t]; rw [pow_succ']; ring
  have q := central_mod (n:=t) hp (Or.inl h2)
    (((kept_coprime p (p*t) hp).pow_left (e+1)).pow_left 2)
    (show (p^(e+1))^2∣2*(p*t)^2 from ⟨2*d^2,by rw [form]; ring⟩)
  rw [form] at q
  exact q.symm.dvd

theorem two_high {m : ℕ} (hm : 0<m) (hu : ¬2∣m)
    (e : ℕ) : 2*(2^(e+2))^2∣count (2^(e+2)*m) := by
  apply lift_central Nat.prime_two (e+1) _ m hm hu
  intro d _ _
  let t:=2^(e+1)*d
  have ev : 2∣t := ⟨2^e*d,by dsimp [t]; rw [pow_succ']; ring⟩
  have form : 2*t=2^(e+2)*d := by dsimp [t]; rw [pow_succ' 2 (e+1)]; ring
  have co:=kept_coprime 2 (2*t) Nat.prime_two
  have q:=central_mod Nat.prime_two (Or.inr ev) (co.mul_left ((co.pow_left (e+2)).pow_left 2))
    (show 2*(2^(e+2))^2∣2*(2*t)^2 from ⟨d^2,by rw [form]; ring⟩)
  rw [form] at q
  exact q.symm.dvd

theorem two_low {m : ℕ} (hm : 0<m) (hu : ¬2∣m) : 4∣count (2*m) := by
  have h:=lift_central (p:=2) (q:=4) Nat.prime_two 0 (fun d hd hunit => by
    have plus : (8:ℤ) ∣ ((2*d).centralBinom:ℤ)+d.centralBinom := by exact_mod_cast binary_sum d hunit
    have even : (2:ℤ) ∣ (d.centralBinom:ℤ) := by exact_mod_cast Nat.two_dvd_centralBinom_of_one_le hd
    norm_num
    omega) m hm hu
  simpa using h

theorem two_first_pair {m : ℕ} (hm : 0<m) (hu : ¬2∣m) :
    8 ∣ count (2*m)+2*count m := by
  apply Int.natCast_dvd_natCast.mp
  push_cast
  simp only [cast_count]
  apply invert_dvd 2 8 (fun d => primitive (2*d)+2*primitive d) _ m hm hu
  intro d hd hunit
  rw [sum_add_distrib,← mul_sum,primitive_sum d hd]
  have h:=primitive_layer Nat.prime_two hd hunit 0
  norm_num at h
  rw [h]
  have plus : (8:ℤ) ∣ ((2*d).centralBinom:ℤ)+d.centralBinom := by exact_mod_cast binary_sum d hunit
  convert plus using 1 <;> ring

end Conjectures.CatalanDivisibility

/-! # Natural exponents and their prime-power divisibility

First divide the primitive balanced count by the word length 2n. The
exponent of the positive factor at n is the sum of these necklace counts
along the successive halvings of n.
-/

namespace Conjectures.CatalanDivisibility
open Finset

theorem two_layer (e m : ℕ) (hm : 0<m) (hu : ¬2∣m) : 2^(e+1)∣count (2^e*m) := by
  cases e with
  | zero => simpa using count_even hm
  | succ e =>
    cases e with
    | zero => simpa using two_low hm hu
    | succ k =>
      apply dvd_trans _ (two_high hm hu k)
      refine ⟨2^(k+2),?_⟩
      rw [pow_succ 2 (k+2)]
      ring

theorem length_dvd (n : ℕ) (hn : 0<n) : 2*n∣count n := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp h
  obtain ⟨e,m,hu,rfl⟩:=Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm : 0<m:=Nat.pos_of_mul_pos_left hn
  by_cases h2 : p=2
  · subst p
    have h': 2^k∣2^(e+1)*m := by simpa only [pow_succ',mul_assoc] using h
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hu).pow_left k |>.dvd_of_dvd_mul_right h').trans
      (two_layer e m hm hu)
  have cop:=hp.coprime_iff_not_dvd.mpr (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have h': p^k∣p^e*(2*m) := by convert h using 1 <;> ring
  have pe:=((cop.mul_right (hp.coprime_iff_not_dvd.mpr hu)).pow_left k).dvd_of_dvd_mul_right h'
  apply pe.trans
  cases e with
  | zero => simp
  | succ j => exact (dvd_pow_self _ (by decide : 2≠0)).trans (odd_layer hp h2 hm hu j)

def necklace (n : ℕ) := count n/(2*n)

theorem necklace_spec {n : ℕ} (hn : 0<n) : 2*n*necklace n=count n :=
  Nat.mul_div_cancel' (length_dvd n hn)

theorem necklace_sum {n : ℕ} (hn : 0<n) :
    2*(∑ d∈n.divisors,d*necklace d)=n.centralBinom := by
  rw [mul_sum]
  have h:=primitive_sum n hn
  exact_mod_cast (show (∑ d∈n.divisors,((2*(d*necklace d):ℕ):ℤ))=n.centralBinom by
    convert h using 1
    apply sum_congr rfl
    intro d hd
    rw [← mul_assoc,necklace_spec (Nat.pos_of_mem_divisors hd),cast_count])

theorem necklace_odd {p : ℕ} (hp : p.Prime) (h2 : p≠2) (n k : ℕ) (hn : 0<n)
    (hd : p^k∣n) : p^k∣necklace n := by
  obtain ⟨e,m,hu,rfl⟩:=Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hkm:=((hp.coprime_iff_not_dvd.mpr hu).pow_left k).dvd_of_dvd_mul_right hd
  apply hkm.trans
  cases e with
  | zero => simp
  | succ j =>
    let P:=p^(j+1)
    have h:=odd_layer hp h2 (Nat.pos_of_mul_pos_left hn) hu j
    rw [← necklace_spec hn] at h
    change P^2∣2*(P*m)*necklace (P*m) at h
    rw [show P^2=P*P by ring,show 2*(P*m)*necklace (P*m)=P*((2*m)*necklace (P*m)) by ring] at h
    have hh:=(Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (j+1)) h)
    have cp:=hp.coprime_iff_not_dvd.mpr (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
    exact ((cp.mul_right (hp.coprime_iff_not_dvd.mpr hu)).pow_left (j+1)).dvd_of_dvd_mul_left hh

theorem necklace_even_high (k m : ℕ) (hm : 0<m) (hu : ¬2∣m) : 2∣necklace (2^(k+2)*m) := by
  let P:=2^(k+2)
  have hp : 0<P := by dsimp [P]; positivity
  have h:=two_high hm hu k
  rw [← necklace_spec (Nat.mul_pos hp hm)] at h
  change 2*P^2∣2*(P*m)*necklace (P*m) at h
  rw [show 2*P^2=(2*P)*P by ring,show 2*(P*m)*necklace (P*m)=(2*P)*(m*necklace (P*m)) by ring] at h
  have u:=(Nat.dvd_of_mul_dvd_mul_left (by omega : 0<2*P) h)
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hu).dvd_of_dvd_mul_left)
    ((dvd_pow_self 2 (by omega : k+2≠0)).trans u)

theorem necklace_first_pair {m : ℕ} (hm : 0<m) (hu : ¬2∣m) : 2∣necklace (2*m)+necklace m := by
  have h:=two_first_pair hm hu
  rw [← necklace_spec (by omega : 0<2*m),← necklace_spec hm] at h
  rw [show 2*(2*m)*necklace (2*m)+2*(2*m*necklace m)=4*(m*(necklace (2*m)+necklace m)) by ring] at h
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hu).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) (show 4*2∣_ from h))

end Conjectures.CatalanDivisibility

/-! # The multiplicative divisor of the Catalan product exponent -/

namespace Conjectures.CatalanDivisibility
open Finset

def exponent (n : ℕ) : ℕ :=
  if h : 0<n ∧ 2∣n then necklace n + exponent (n/2) else necklace n
termination_by n
decreasing_by omega

theorem exponent_odd {n : ℕ} (h : ¬2∣n) : exponent n=necklace n := by
  rw [exponent,dif_neg (fun H => h H.2)]

theorem exponent_twice {n : ℕ} (hn : 0<n) : exponent (2*n)=necklace (2*n)+exponent n := by
  rw [exponent,dif_pos ⟨by omega,dvd_mul_right 2 n⟩,Nat.mul_div_cancel_left _ (by decide)]

theorem exponent_odd_prime {p : ℕ} (hp : p.Prime) (h2 : p≠2) (k n : ℕ) (hn : 0<n)
    (hd : p^k∣n) : p^k∣exponent n := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases h : 2∣n
  · obtain ⟨d,rfl⟩:=h
    have hd' : 0<d := by omega
    rw [exponent_twice hd']
    apply dvd_add (necklace_odd hp h2 _ _ hn hd)
    have cp:=hp.coprime_iff_not_dvd.mpr (fun dt => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dt))
    exact ih d (by omega) hd' ((cp.pow_left k).dvd_of_dvd_mul_left hd)
  · rw [exponent_odd h]
    exact necklace_odd hp h2 _ _ hn hd

theorem exponent_even_pow (m : ℕ) (hm : 0<m) (hu : ¬2∣m) (e : ℕ) :
    2∣exponent (2^(e+1)*m) := by
  induction e with
  | zero =>
    rw [pow_one,exponent_twice hm,exponent_odd hu]
    exact necklace_first_pair hm hu
  | succ e ih =>
    have h : 2^(e+2)*m=2*(2^(e+1)*m) := by rw [pow_succ']; ring
    change 2∣exponent (2^(e+2)*m)
    rw [h,exponent_twice (by positivity)]
    exact dvd_add (h ▸ necklace_even_high e m hm hu) ih

def scheuerleDivisor (n : ℕ) := ∏ p∈n.primeFactors,p^min (n.factorization p) (p-1)

theorem divisor_dvd (n : ℕ) (hn : 0<n) : scheuerleDivisor n∣exponent n := by
  have each (p : ℕ) (h : p∈n.primeFactors) : p^min (n.factorization p) (p-1)∣exponent n := by
    have hp:=Nat.prime_of_mem_primeFactors h
    by_cases h2 : p=2
    · subst p
      have hd:=Nat.dvd_of_mem_primeFactors h
      have hn' := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mp hd
      rw [show min (n.factorization 2) (2-1)=1 by omega,pow_one]
      obtain ⟨e,m,hu,hx⟩:=Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
      cases e with
      | zero => simp_all
      | succ e =>
        rw [hx]
        exact exponent_even_pow m (by rw [hx] at hn; exact Nat.pos_of_mul_pos_left hn) hu e
    · exact exponent_odd_prime hp h2 _ n hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (min_le_left ..))
  suffices aux : ∀ s : Finset ℕ, s⊆n.primeFactors →
      (∏ p∈s,p^min (n.factorization p) (p-1))∣exponent n from aux _ (by rfl)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hs ih =>
    intro sub
    have hp:=Nat.prime_of_mem_primeFactors (sub (mem_insert_self ..))
    have rest : s⊆n.primeFactors := (subset_insert ..).trans sub
    rw [prod_insert hs]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (each p (sub (mem_insert_self ..))) (ih rest)
    apply Nat.Coprime.prod_right
    intro q hq
    have hq':=Nat.prime_of_mem_primeFactors (rest hq)
    exact (((Nat.coprime_primes hp hq').mpr (fun h => hs (h ▸ hq))).pow_left _).pow_right _

end Conjectures.CatalanDivisibility

/-! # The logarithmic derivative of the Catalan series

With D = X d/dX and C the Catalan series, the quadratic equation gives
2 DC = C(C + DC − 1). The coefficients of the second factor are the
central binomial coefficients in positive degrees.
-/

namespace Conjectures.CatalanDivisibility
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

abbrev Series := ℚ⟦X⟧
def E (f : Series) := X*derivative ℚ f

theorem E_coeff (f : Series) (n : ℕ) : coeff n (E f)=n*coeff n f := by
  cases n with
  | zero => simp [E]
  | succ n => rw [E,mul_comm,coeff_succ_mul_X,coeff_derivative]; push_cast; ring

theorem E_mul (f g : Series) : E (f*g)=E f*g+f*E g := by
  simp only [E,Derivation.leibniz,smul_eq_mul]; ring

theorem E_pow (f : Series) (k : ℕ) : E (f^k)=k*f^(k-1)*E f := by
  rw [E,derivative_pow,E]; ring

theorem E_Xpow (k : ℕ) : E ((X:Series)^k)=(k:Series)*X^k := by
  cases k with
  | zero => simp [E,derivative_one]
  | succ k => rw [E_pow]; simp [E,pow_succ]; ring

def catQ : Series := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries
def catLog : Series := catQ+E catQ-1

theorem cat_coeff (n : ℕ) : coeff n catQ=(catalan n:ℚ) := by simp [catQ]
theorem catLog_coeff (n : ℕ) : coeff n catLog=if n=0 then 0 else (n.centralBinom:ℚ) := by
  rw [catLog,map_sub,map_add,E_coeff,cat_coeff,coeff_one]
  by_cases h : n=0
  · simp [h]
  · rw [if_neg h,← succ_mul_catalan_eq_centralBinom]
    simp only [if_neg h,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; ring

theorem cat_equation : catQ=1+X*catQ^2 := by
  have h:=congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  unfold catQ
  rw [map_add,map_mul,map_pow,map_one,map_X,add_comm ( _ * _),mul_comm (_ ^ 2)] at h
  exact h.symm

theorem cat_differential : 2*E catQ=catQ*catLog := by
  have h:=cat_equation
  have d:=congrArg (derivative ℚ) h
  simp only [map_add,derivative_one,zero_add,Derivation.leibniz,smul_eq_mul,derivative_pow,
    derivative_X,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one] at d
  unfold catLog E
  linear_combination X*catQ*d - (2*X*derivative ℚ catQ+catQ)*h

def geomTerm (k : ℕ) : Series := mk fun n => if k∣n then 1 else 0
def harmonic (k : ℕ) : Series := geomTerm k-1

theorem harmonic_coeff {k : ℕ} (hk : 0<k) (n : ℕ) :
    coeff n (harmonic k)=if 0<n ∧ k∣n then 1 else 0 := by
  rw [harmonic,map_sub,geomTerm,coeff_mk,coeff_one]
  by_cases h : n=0
  · simp [h]
  · simp [h,show 0<n by omega]

theorem geom_cancel {k : ℕ} (hk : 0<k) : geomTerm k*(1-(X:Series)^k)=1 := by
  ext n
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',geomTerm,coeff_mk,coeff_one]
  by_cases h : k≤n
  · simp only [if_pos h,coeff_mk,Nat.dvd_sub_iff_left h (dvd_refl k),sub_self,if_neg (show n≠0 by omega)]
  · rw [if_neg h,sub_zero]
    by_cases hn : n=0
    · simp [hn]
    · simp [hn,show ¬k∣n from fun d => h (Nat.le_of_dvd (by omega) d)]

theorem plus_log {k : ℕ} (hk : 0<k) :
    (1+(X:Series)^k)*(harmonic k-2*harmonic (2*k))=X^k := by
  have a:=geom_cancel hk
  have b:=geom_cancel (show 0<2*k by omega : 0<2*k)
  rw [show X^(2*k)=(X:Series)^k*X^k by rw [← pow_add]; congr 1; omega] at b
  unfold harmonic
  apply mul_right_cancel₀ (b:=1-X^k) (by
    intro h
    have hh:=congrArg constantCoeff h
    simpa [zero_pow hk.ne'] using hh)
  linear_combination (1+X^k)*a - 2*b

end
end Conjectures.CatalanDivisibility

/-! # Logarithmic derivatives of the finite positive-factor products

A term at k contributes k a(k)(H_k − 2H_{2k}), where H_k has
coefficient one in the positive multiples of k. Doubling cancels every
interior correction, leaving only terms beyond the truncation degree.
-/

namespace Conjectures.CatalanDivisibility
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def product (a : ℕ → ℕ) : ℕ → Series
  | 0 => 1
  | k+1 => product a k*(1+X^(k+1))^(a (k+1))

def term (a : ℕ → ℕ) (k : ℕ) : Series := (k:Series)*(a k:ℕ)*harmonic k
def twiceTerm (k : ℕ) : Series := (2*k:ℕ)*(exponent k:ℕ)*harmonic (2*k)
def plusTerm (k : ℕ) : Series := (k:Series)*(exponent k:ℕ)*(harmonic k-2*harmonic (2*k))

def logPartial (n : ℕ) : Series := ∑ i∈range n,plusTerm (i+1)
def ordinary (n : ℕ) : Series := ∑ i∈range n,term necklace (i+1)
def extra (n : ℕ) : Series := ∑ i∈range n,twiceTerm (i+1)

theorem E_factor {k : ℕ} (hk : 0<k) : E ((1+(X:Series)^k)^(exponent k))=
    (1+X^k)^(exponent k)*plusTerm k := by
  have e : E (1+(X:Series)^k)=(k:Series)*X^k := by
    simpa [E,map_add,derivative_one] using E_Xpow k
  generalize h : exponent k=b
  unfold plusTerm
  rw [h]
  cases b with
  | zero => simp [E,derivative_one]
  | succ b =>
    rw [E_pow,e,Nat.succ_sub_one,pow_succ (1+X^k)]
    push_cast
    linear_combination -(k:Series)*(b+1)*(1+X^k)^b*plus_log hk

theorem product_diff (n : ℕ) : E (product exponent n)=product exponent n*logPartial n := by
  induction n with
  | zero => simp [product,logPartial,E,derivative_one]
  | succ n ih =>
    rw [product,E_mul,ih,E_factor (by omega),show logPartial (n+1)=logPartial n+plusTerm (n+1) by simp only [logPartial,sum_range_succ]]
    ring

theorem telescope (n : ℕ) : logPartial n+extra n=ordinary n+extra (n/2) := by
  induction n with
  | zero => simp [logPartial,extra,ordinary]
  | succ n ih =>
    rw [logPartial,extra,ordinary,sum_range_succ,sum_range_succ,sum_range_succ,← logPartial,
      ← extra,← ordinary]
    by_cases h : 2∣n+1
    · obtain ⟨j,hj⟩:=h
      have hj' : 0<j := by omega
      obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj'.ne'
      have h1 : (n+1)/2=i+1 := by omega
      have h0 : n/2=i := by omega
      rw [h0] at ih
      rw [h1,show extra (i+1)=extra i+twiceTerm (i+1) by simp only [extra,sum_range_succ],hj]
      unfold plusTerm term twiceTerm
      rw [exponent_twice (by omega : 0 < i+1)]
      push_cast
      linear_combination ih
    · have eq : (n+1)/2=n/2 := by omega
      rw [eq]
      unfold plusTerm term twiceTerm
      rw [exponent_odd h]
      push_cast
      linear_combination ih

theorem coeff_nat_mul (n k : ℕ) (f : Series) : coeff n ((k:Series)*f)=(k:ℚ)*coeff n f := by
  simpa only [map_natCast] using coeff_C_mul n f (k:ℚ)

theorem extra_coeff {n j : ℕ} (hj : j≤n) : coeff j (extra n)=coeff j (extra (n/2)) := by
  simp only [extra,map_sum]
  symm
  apply sum_subset (range_mono (Nat.div_le_self ..))
  intro i hi hni
  have H : j<2*(i+1) := by simp only [mem_range] at hi hni; omega
  unfold twiceTerm
  rw [mul_assoc,coeff_nat_mul,coeff_nat_mul,harmonic_coeff (by omega)]
  rw [if_neg (fun h => (Nat.not_dvd_of_pos_of_lt h.1 H) h.2)]
  ring

theorem term_coeff (a : ℕ → ℕ) (d n : ℕ) (hd : 0<d) (hn : 0<n) :
    coeff n (term a d)=if d∣n then ((d*a d:ℕ):ℚ) else 0 := by
  simp only [term,mul_assoc,coeff_nat_mul,harmonic_coeff hd,and_iff_right hn]
  split_ifs <;> push_cast <;> ring

theorem ordinary_coeff {j n : ℕ} (hj : 0<j) (hle : j≤n) :
    2*coeff j (ordinary n)=(j.centralBinom:ℚ) := by
  let f (d : ℕ) : ℚ := if d∣j then ((d*necklace d:ℕ):ℚ) else 0
  have q : (∑ i∈range n,f (i+1))=∑ i∈range (n+1),f i := by
    rw [sum_range_succ']; simp [f]
  have sub : j.divisors⊆range (n+1) := fun d h => mem_range.mpr (by
    have h':=Nat.le_of_dvd hj (Nat.dvd_of_mem_divisors h); omega)
  have sum : (∑ i∈range n,f (i+1))=∑ i∈j.divisors,((i*necklace i:ℕ):ℚ) := by
    rw [q,← sum_subset sub (f:=f) (fun d _ hd => if_neg (fun h => hd (Nat.mem_divisors.mpr ⟨h,hj.ne'⟩)))]
    exact sum_congr rfl fun d hd => if_pos (Nat.dvd_of_mem_divisors hd)
  simp only [ordinary,map_sum,term_coeff _ _ _ (Nat.succ_pos _) hj]
  rw [show (∑ i∈range n,if i+1∣j then (((i+1)*necklace (i+1):ℕ):ℚ) else 0)=_ from sum]
  exact_mod_cast necklace_sum hj

theorem log_coeff {j n : ℕ} (hle : j≤n) : 2*coeff j (logPartial n)=coeff j catLog := by
  have h:=congrArg (coeff j) (telescope n)
  simp only [map_add,extra_coeff hle] at h
  have eq:=add_right_cancel h
  rw [eq,catLog_coeff]
  by_cases h0 : j=0
  · subst j
    simp only [ordinary,map_sum,term,mul_assoc,coeff_nat_mul,harmonic_coeff (Nat.succ_pos _)]
    simp
  · rw [if_neg h0]
    exact ordinary_coeff (by omega) hle

end
end Conjectures.CatalanDivisibility

/-! # Scheuerle's divisibility conjecture for the Catalan positive-factor product

The finite product through N agrees with the Catalan series in every
degree up to N. Its natural exponents are unique at every positive
index. In fact the whole odd part of n divides its exponent, and every
even index has even exponent.
-/

namespace Conjectures.CatalanDivisibility
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def Represents (a : ℕ → ℕ) := ∀ n N : ℕ,n≤N → coeff n (product a N)=(catalan n:ℚ)

theorem constant_product (a : ℕ → ℕ) (N : ℕ) : constantCoeff (product a N)=1 := by
  induction N with
  | zero => simp [product]
  | succ N ih => simp [product,ih,zero_pow (Nat.succ_ne_zero N)]

theorem exponent_represents : Represents exponent := by
  intro n N hn
  suffices eq : coeff n (product exponent N)=coeff n catQ by simpa [cat_coeff] using eq
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases hz : n=0
  · subst n
    rw [cat_coeff,coeff_zero_eq_constantCoeff_apply,constant_product]; simp
  have prod:=congrArg (coeff n) (product_diff N)
  rw [E_coeff] at prod
  have cat:=congrArg (coeff n) cat_differential
  rw [show coeff n (2*E catQ)=2*coeff n (E catQ) from coeff_nat_mul n 2 _,E_coeff] at cat
  have e : 2*coeff n (product exponent N*logPartial N)=coeff n (catQ*catLog) := by
    rw [coeff_mul,coeff_mul,mul_sum]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have add:=Finset.mem_antidiagonal.mp hij
    change i+j=n at add
    have h:=log_coeff (j:=j) (n:=N) (by omega)
    change 2*(coeff i (product exponent N)*coeff j (logPartial N))=coeff i catQ*coeff j catLog
    by_cases hj : j=0
    · subst j
      rw [catLog_coeff] at h ⊢
      norm_num at h ⊢
      simp [h]
    · rw [ih i (by omega) (by omega)]
      linear_combination (coeff i catQ)*h
  rw [← prod,← cat] at e
  have nn : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr hz
  exact (mul_left_cancel₀ nn) (by linarith)

theorem product_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ d,0<d → d≤n → a d=b d) :
    product a n=product b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product,product,ih (fun d hd le => h d hd (by omega)),h _ (by omega) (by omega)]

theorem next_coeff (f : Series) {n : ℕ} (hn : 0<n) (k : ℕ) :
    coeff n (f*(1+X^n)^k)=coeff n f+k*constantCoeff f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_add,mul_one,map_add,ih,coeff_mul_X_pow',
      if_pos (le_refl n),Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
    simp [zero_pow hn.ne'];ring

theorem represents_unique {a : ℕ → ℕ} (ha : Represents a) (n : ℕ) (hn : 0<n) :
    a n=exponent n := by
  induction n using Nat.strong_induction_on with | _ n ih
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have eq:= (ha (k+1) (k+1) (le_refl _)).trans (exponent_represents (k+1) (k+1) (le_refl _)).symm
  rw [product,product,next_coeff _ hn,next_coeff _ hn,constant_product,constant_product,
    product_congr k (fun d hd le => ih d (by omega) hd)] at eq
  exact_mod_cast (show ((a (k+1):ℕ):ℚ)=((exponent (k+1):ℕ):ℚ) by linarith)

theorem scheuerle : (∃ a,Represents a) ∧
    ∀ a,Represents a → ∀ n,0<n → scheuerleDivisor n∣a n := by
  refine ⟨⟨exponent,exponent_represents⟩,?_⟩
  intro a ha n hn
  rw [represents_unique ha n hn]
  exact divisor_dvd n hn

end
end Conjectures.CatalanDivisibility

open Conjectures.CatalanDivisibility in

theorem OMA.solution : OMA.R_oeis_a378424_R1.H2 := by
  have eq (a : ℕ → ℕ) (k : ℕ) : OMA.S_oeis_a378424.partialProduct a k = product a k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [OMA.S_oeis_a378424.partialProduct, product, ih]
  have repr (a : ℕ → ℕ) : OMA.S_oeis_a378424.represents a ↔ Represents a := by
    simp only [OMA.S_oeis_a378424.represents, Represents, eq]
  intro a ha n hn
  exact scheuerle.2 a ((repr a).mp ha) n hn
