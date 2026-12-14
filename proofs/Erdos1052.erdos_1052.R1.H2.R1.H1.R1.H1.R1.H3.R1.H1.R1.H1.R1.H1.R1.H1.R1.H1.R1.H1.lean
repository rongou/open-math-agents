import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Divisor restrictions on the index of a candidate Fermat prime

For a unitary-perfect number whose only repeated odd prime is 3 and whose
3-adic exponent is 2 modulo 4, a prime Fermat number F_s dividing the binary
source forces a separate successor chain for each odd d dividing 2^s-1.
The full prime-power equation excludes repeated ordinary factors in a
successor, two different successors spending the same factor, and any
ordinary prime congruent to 4 modulo 5. The resulting index gap is s ≤ 4
or 89 ≤ s. The universal residue families include arbitrarily large exact
multiplicative orders.

The early unitary-perfect balance and the initial Fermat-index sieve are
from the accepted Erdős 1052 reductions, including work by.
Numeric candidate factors come from the Cunningham project and FermatSearch.
The binary modular-power and Lucas primality verifiers come from the earlier
Erdős 1052 Pratt certificates. All listed facts are checked by the Lean kernel.
-/

/- Prime branches below a Fermat number in a unitary-perfect number
with exactly one repeated odd prime, namely 3. -/

namespace OMA.FermatRoot

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

abbrev Ordinary (q : ℕ) : Prop := q.Prime ∧ q ≠ 2 ∧ q ≠ 3

/-- Consequences of the exact balance for ordinary prime divisors of 2^d+1
and their successors. The source 2^d+1 lies in the factor F_s+1, so it
also consumes the unique occurrence of every ordinary prime dividing it. -/
structure ResidueForest (d : ℕ) (P : Finset ℕ) : Prop where
  ordinary : ∀ {p}, p ∈ P → Ordinary p
  root : ∀ {q}, Ordinary q → q ∣ 2^d+1 → q ∈ P
  child : ∀ {p q}, p ∈ P → Ordinary q → q ∣ p+1 → q ∈ P
  avoid : ∀ {p}, p ∈ P → p%5 ≠ 4
  unique : ∀ {p r q}, p ∈ P → r ∈ P → Ordinary q → q ∣ p+1 → q ∣ r+1 → p = r
  square : ∀ {p q}, p ∈ P → Ordinary q → ¬q*q ∣ p+1
  root_square : ∀ {q}, Ordinary q → ¬q*q ∣ 2^d+1
  root_collision : ∀ {p q}, p ∈ P → p ≤ 2^d+1 → Ordinary q → q ∣ 2^d+1 → ¬q ∣ p+1

private theorem root_factor {s d : ℕ} (hs : 0 < s) (hd : d ∣ 2^s-1) :
    2^d+1 ∣ (2^(2^s)+1)+1 ∧ 2^d+1 < 2^(2^s)+1 := by
  have two : 2 ≤ 2^s := (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hs)
  have even : 2 ∣ 2^s := dvd_pow_self 2 hs.ne'
  have odd : Odd (2^s-1) := Nat.odd_iff.mpr (by have := Nat.dvd_iff_mod_eq_zero.mp even; omega)
  have small : d < 2^s := by have := Nat.le_of_dvd (by omega : 0 < 2^s-1) hd; omega
  obtain ⟨k, eq⟩ := hd
  have ko : Odd k := (Nat.odd_mul.mp (eq ▸ odd)).2
  have part : 2^d+1 ∣ 2^(2^s-1)+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^d) 1
  have step : 2^(2^s) = 2^(2^s-1)*2 := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2^s)]
  refine ⟨part.trans ⟨2, ?_⟩, Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) small) 1⟩
  omega

/-- The residual set is exactly the prime support with 2 and 3 removed.
Every divisor d of 2^s−1 yields a simultaneous certificate on that same set. -/
theorem actual {n s d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) (hs : 0 < s)
    (hmod : padicValNat 2 n % 2^(s+1) = 2^s) (hF : (2^(2^s)+1).Prime)
    (hd : d ∣ 2^s-1) : ResidueForest d ((n.primeFactors.erase 2).erase 3) := by
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hS 3).mpr rfl).2.2
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hm r2 r3
    have rp := Nat.prime_of_mem_primeFactors hm
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    by_contra ne
    exact r3 ((hS r).mp ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨pr,bal⟩ := kernel_balance_one hn hmem (by decide) simple
  simp only [mem_singleton,filter_ne'] at pr bal
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨child,seed,unique,_,_,square,_,foreign⟩ := facts pr (prime_dvd_prime_pow Nat.prime_three) bal
  have ordinary {q : ℕ} (o : Ordinary q) : q ∉ ({3} : Finset ℕ) := fun m => o.2.2 (mem_singleton.mp m)
  have hdF := two_pow_add_one_dvd_of_odd_mul (by rwa [pow_succ'] at hmod)
  have s2 : 2 ≤ 2^s := (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hs)
  have F4 : 4 ≤ 2^(2^s) := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) s2)
  have Fmem := seed (2^(2^s)+1) hF (by omega) (by simp only [mem_singleton]; omega) hdF
  have five : 5 ∣ 1+3^(n.factorization 3) :=
    (show 5 ∣ 1+3^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) he)
  obtain ⟨divides,less⟩ := root_factor hs hd
  exact {
    ordinary := fun hp => ⟨(pr _ hp).1,(pr _ hp).2,ne_of_mem_erase hp⟩
    root := fun o dv => child _ o.1 o.2.1 (ordinary o) _ Fmem (dv.trans divides)
    child := fun hp o dv => child _ o.1 o.2.1 (ordinary o) _ hp dv
    avoid := fun hp h => foreign 5 (by decide) (by decide) (by decide) five _ hp (by omega)
    unique := fun hp hr o dp dr => unique _ o.1 o.2.1 (ordinary o) _ hp _ hr dp dr
    square := fun hp o => square _ o.1 o.2.1 (ordinary o) _ hp
    root_square := fun o sq => square _ o.1 o.2.1 (ordinary o) _ Fmem (sq.trans divides)
    root_collision := fun hp le o dv dp =>
      (le.trans_lt less).ne (unique _ o.1 o.2.1 (ordinary o) _ hp _ Fmem dp (dv.trans divides)) }

/-- A checked residue modulo d suffices to propagate the obstruction to every
multiple of m, without requiring that m be the exact multiplicative order. -/
theorem period_dvd {d m s : ℕ} (hz : 2^m % d = 1) (ms : m ∣ s) : d ∣ 2^s-1 := by
  obtain ⟨k,rfl⟩ := ms
  have base := Nat.mod_modEq (2^m) d
  rw [hz] at base
  simpa only [one_pow,←pow_mul] using (base.pow k).dvd'

/-- Each local contradiction rules out an entire progression of Fermat indices. -/
theorem excludes {n s d m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) (hs : 0 < s)
    (hmod : padicValNat 2 n % 2^(s+1) = 2^s) (hF : (2^(2^s)+1).Prime)
    (hz : 2^m % d = 1) (bad : ∀ P : Finset ℕ, ResidueForest d P → False) : ¬m ∣ s :=
  fun ms => bad _ (actual hn hS he hs hmod hF (period_dvd hz ms))

/-- If an ordinary prime q divides 2^t+1, it divides the numerator twice
at exponent q*t. This produces an obstruction without factoring that numerator. -/
theorem square_lift {q t : ℕ} (oq : Ordinary q) (dv : q ∣ 2^t+1) :
    q*q ∣ 2^(q*t)+1 := by
  let : Fact q.Prime := ⟨oq.1⟩
  have odd := oq.1.odd_of_ne_two oq.2.1
  have non : ¬q ∣ 2^t := fun h => oq.2.1 ((Nat.prime_dvd_prime_iff_eq oq.1 Nat.prime_two).mp
    (oq.1.dvd_of_dvd_pow h))
  have lift := padicValNat.pow_add_pow odd dv non odd
  rw [one_pow,padicValNat_self] at lift
  have positive := one_le_padicValNat_of_dvd (by positivity : 2^t+1 ≠ 0) dv
  have sq := (padicValNat_dvd_iff_le (p:=q) (n:=2)
    (by positivity : (2^t)^q+1 ≠ 0)).mpr (by omega)
  simpa only [pow_two,←pow_mul,mul_comm t q] using sq

/-- Euler's criterion supplies a root for all primes congruent to 3 modulo 8. -/
theorem half_factor {q : ℕ} (prime : q.Prime) (res : q%8 = 3) : q ∣ 2^(q/2)+1 := by
  let : Fact q.Prime := ⟨prime⟩
  have character : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two (by omega : q≠2), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [res,show q%2=1 by omega]
  have euler := legendreSym.eq_pow q (2:ℤ)
  rw [character] at euler
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at euler ⊢
  rw [←euler]
  simp

/-- For every ordinary prime q congruent to 3 modulo 8, q(q−1)/2
cannot divide the odd exponent from the successor of a prime Fermat number. -/
theorem quadratic_sieve {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) (hs : 0 < s)
    (hmod : padicValNat 2 n % 2^(s+1) = 2^s) (hF : (2^(2^s)+1).Prime)
    {q : ℕ} (oq : Ordinary q) (res : q%8 = 3) : ¬q*(q/2) ∣ 2^s-1 := by
  intro hd
  exact (actual hn hS he hs hmod hF hd).root_square oq (square_lift oq (half_factor oq.1 res))

/-- A forbidden residue at the successor of the Euler root rules out its
half-exponent without requiring the root itself to be 4 modulo 5. -/
theorem blocked_edge {q r : ℕ} (oq : Ordinary q) (qr : q%8=3)
    (orr : Ordinary r) (rr : r%5=4) (edge : r ∣ q+1)
    {P : Finset ℕ} (f : ResidueForest (q/2) P) : False :=
  f.avoid (f.child (f.root oq (half_factor oq.1 qr)) orr edge) rr

/-- For q congruent to 75 modulo 152, q+1 supplies the forbidden prime 19. -/
theorem nineteen_sieve {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) (hs : 0 < s)
    (hmod : padicValNat 2 n % 2^(s+1) = 2^s) (hF : (2^(2^s)+1).Prime)
    {q : ℕ} (prime : q.Prime) (res : q%152=75) : ¬q/2 ∣ 2^s-1 :=
  fun hd => blocked_edge ⟨prime,by omega,by omega⟩ (by omega) (r:=19) (by decide)
    (by decide) (by omega) (actual hn hS he hs hmod hF hd)

/-- The exact multiplicative order always supplies the local exponent check. -/
theorem order_residue {d : ℕ} (hd : 1 < d) :
    2^(orderOf (2 : ZMod d)) % d = 1 := by
  have congr := (ZMod.natCast_eq_natCast_iff' (2^(orderOf (2 : ZMod d))) 1 d).mp
    (by push_cast; exact pow_orderOf_eq_one _)
  simpa only [Nat.mod_eq_of_lt hd] using congr

/-- The excluded exponent may be taken as the exact order of 2 modulo
q(q−1)/2. The separate threshold theorem gives unbounded such orders. -/
theorem quadratic_order_sieve {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) (hs : 0 < s)
    (hmod : padicValNat 2 n % 2^(s+1) = 2^s) (hF : (2^(2^s)+1).Prime)
    {q : ℕ} (oq : Ordinary q) (res : q%8=3) :
    ¬orderOf (2 : ZMod (q*(q/2))) ∣ s := by
  have qh : 1 ≤ q/2 := by omega
  have dmin : 1 < q*(q/2) := oq.1.one_lt.trans_le (Nat.le_mul_of_pos_right q qh)
  exact fun h => quadratic_sieve hn hS he hs hmod hF oq res (period_dvd (order_residue dmin) h)

end OMA.FermatRoot

/- Unbounded exact multiplicative orders for both Fermat-root obstructions. -/

namespace OMA.FermatRoot

private theorem large_order {B d : ℕ} (odd : Odd d) (large : 2^B < d) :
    B < orderOf (2 : ZMod d) := by
  have power_pos : 0 < (2:ℕ)^B := pow_pos (by decide) _
  have dmin : 1 < d := by omega
  let : NeZero d := ⟨by omega⟩
  have unit : IsUnit (2 : ZMod d) := by
    simpa using (ZMod.isUnit_iff_coprime 2 d).mpr odd.coprime_two_left
  let m := orderOf (2 : ZMod d)
  have pos : 0 < m := unit.isOfFinOrder.orderOf_pos
  have lifts : d ∣ 2^m-1 := period_dvd (order_residue dmin) (dvd_refl m)
  have two : 2 ≤ 2^m := (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) pos)
  have cap := Nat.le_of_dvd (by omega : 0 < 2^m-1) lifts
  change B < m
  by_contra! below
  have small := Nat.pow_le_pow_right (by decide : 0<2) below
  omega

/-- Arbitrarily large exact orders occur already with prime roots congruent to
2 modulo 5. For these roots, 19 is a forbidden successor. -/
theorem unbounded_root_orders (B : ℕ) :
    ∃ q : ℕ, Ordinary q ∧ q%760 = 227 ∧ B < orderOf (2 : ZMod (q/2)) ∧
      B < orderOf (2 : ZMod (q*(q/2))) := by
  obtain ⟨q,large,prime,residue⟩ := Nat.forall_exists_prime_gt_and_modEq (2*2^B+3)
    (q:=760) (a:=227) (by decide) (by decide)
  have res : q%760 = 227 := residue
  have hq : 0 < q/2 := by omega
  have odd := Nat.odd_iff.mpr (by omega : (q/2)%2=1)
  have power_pos : 0 < (2:ℕ)^B := pow_pos (by decide) _
  have big : 2^B < q/2 := by omega
  refine ⟨q,⟨prime,by omega,by omega⟩,res,large_order odd big,?_⟩
  exact large_order ((prime.odd_of_ne_two (by omega)).mul odd)
    ((by omega : 2^B < q).trans_le (Nat.le_mul_of_pos_right q hq))

theorem unbounded_quadratic_orders (B : ℕ) :
    ∃ q : ℕ, Ordinary q ∧ q%8 = 3 ∧ B < orderOf (2 : ZMod (q*(q/2))) := by
  obtain ⟨q,ordinary,res,_,large⟩ := unbounded_root_orders B
  exact ⟨q,ordinary,by omega,large⟩

end OMA.FermatRoot

/- Lucas certificates for the forced successor primes. -/

namespace OMA.FermatCertificates

namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt

theorem cert7 : Nat.Prime 7 := by norm_num

theorem cert11 : Nat.Prime 11 := by norm_num

theorem cert13 : Nat.Prime 13 := by norm_num

theorem cert19 : Nat.Prime 19 := by norm_num

theorem cert29 : Nat.Prime 29 := by norm_num

theorem cert37 : Nat.Prime 37 := by norm_num

theorem cert59 : Nat.Prime 59 := by norm_num

theorem cert79 : Nat.Prime 79 := by norm_num

theorem cert89 : Nat.Prime 89 := by norm_num

theorem cert97 : Nat.Prime 97 := by norm_num

theorem cert109 : Nat.Prime 109 := by norm_num

theorem cert173 : Nat.Prime 173 := by norm_num

theorem cert179 : Nat.Prime 179 := by norm_num

theorem cert193 : Nat.Prime 193 := by norm_num

theorem cert227 : Nat.Prime 227 := by norm_num

theorem cert347 : Nat.Prime 347 := by norm_num

theorem cert359 : Nat.Prime 359 := by norm_num

theorem cert599 : Nat.Prime 599 := by norm_num

theorem cert653 : Nat.Prime 653 := by norm_num

theorem cert907 : Nat.Prime 907 := by norm_num

theorem cert1013 : Nat.Prime 1013 := by norm_num

theorem cert1019 : Nat.Prime 1019 := by norm_num

theorem cert1319 : Nat.Prime 1319 := by norm_num

theorem cert1399 : Nat.Prime 1399 := by norm_num

theorem cert1579 : Nat.Prime 1579 := by norm_num

theorem cert1879 : Nat.Prime 1879 := by norm_num

theorem cert2029 : Nat.Prime 2029 := by norm_num

theorem cert2129 : Nat.Prime 2129 := by norm_num

theorem cert2459 : Nat.Prime 2459 := by norm_num

theorem cert2797 : Nat.Prime 2797 := by norm_num

theorem cert3917 : Nat.Prime 3917 := by norm_num

theorem cert4051 : Nat.Prime 4051 := by norm_num

theorem cert5323 : Nat.Prime 5323 := by norm_num

theorem cert6529 : Nat.Prime 6529 := by norm_num

theorem cert7699 : Nat.Prime 7699 := by norm_num

theorem cert16829 : Nat.Prime 16829 := by norm_num

theorem cert25121 : Nat.Prime 25121 := by norm_num

theorem cert2 : Nat.Prime 2 := by norm_num

theorem cert33563 : Nat.Prime 33563 := by norm_num

theorem cert5 : Nat.Prime 5 := by norm_num

theorem cert479 : Nat.Prime 479 := by norm_num

theorem cert38321 : Nat.Prime 38321 := by norm_num

theorem cert137 : Nat.Prime 137 := by norm_num

theorem cert30689 : Nat.Prime 30689 := by norm_num

theorem cert61379 : Nat.Prime 61379 := by norm_num

theorem cert103 : Nat.Prime 103 := by norm_num

theorem cert1103 : Nat.Prime 1103 := by norm_num

theorem cert227219 : Nat.Prime 227219 := by norm_num

theorem cert3 : Nat.Prime 3 := by norm_num

theorem cert1487 : Nat.Prime 1487 := by norm_num

theorem cert321193 : Nat.Prime 321193 := by norm_num

theorem cert391249 : Nat.Prime 391249 := by norm_num

theorem cert151 : Nat.Prime 151 := by norm_num

theorem cert55871 : Nat.Prime 55871 := by norm_num

theorem cert446969 : Nat.Prime 446969 := by norm_num

theorem cert1439 : Nat.Prime 1439 := by norm_num

theorem cert448969 : Nat.Prime 448969 := by norm_num

theorem cert42437 : Nat.Prime 42437 := by norm_num

theorem cert594119 : Nat.Prime 594119 := by norm_num

theorem cert1367 : Nat.Prime 1367 := by norm_num

theorem cert688969 : Nat.Prime 688969 := by norm_num

theorem cert61 : Nat.Prime 61 := by norm_num

theorem cert797 : Nat.Prime 797 := by norm_num

theorem cert875107 : Nat.Prime 875107 := by norm_num

theorem cert47 : Nat.Prime 47 := by norm_num

theorem cert1097 : Nat.Prime 1097 := by norm_num

theorem cert1237417 : Nat.Prime 1237417 := by norm_num

theorem cert17 : Nat.Prime 17 := by norm_num

theorem cert257 : Nat.Prime 257 := by norm_num

theorem cert131071 : Nat.Prime 131071 := by norm_num

theorem cert2883563 : Nat.Prime 2883563 := by norm_num

theorem cert73 : Nat.Prime 73 := by norm_num

theorem cert3191707 : Nat.Prime 3191707 := by norm_num

theorem cert41 : Nat.Prime 41 := by norm_num

theorem cert23 : Nat.Prime 23 := by norm_num

theorem cert45403 : Nat.Prime 45403 := by norm_num

theorem cert3723047 : Nat.Prime 3723047 := by norm_num

theorem cert5571457 : Nat.Prime 5571457 := by norm_num

theorem cert6361 : Nat.Prime 6361 := by norm_num

theorem cert7442371 : Nat.Prime 7442371 := by norm_num

set_option maxRecDepth 32768 in
theorem cert11142913 : Nat.Prime 11142913 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,11,1319]
  refine Pratt.certify (p:=11142913) (g:=19) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=11142913) (g:=19) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=1319 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=11142913) (g:=19) (r:=11142912) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=11142913) (g:=19) (r:=9161343) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=11142913) (g:=19) (r:=8520365) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1319,?_⟩
      rw [Pratt.binary_pow (p:=11142913) (g:=19) (r:=1375444) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert53 : Nat.Prime 53 := by norm_num

theorem cert1493 : Nat.Prime 1493 := by norm_num

set_option maxRecDepth 32768 in
theorem cert14084963 : Nat.Prime 14084963 := by
  let fs : List ℕ := [2,53,89,1493]
  refine Pratt.certify (p:=14084963) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=14084963) (g:=5) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=53 ∨ q=89 ∨ q=1493 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=14084963) (g:=5) (r:=14084962) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert53,?_⟩
      rw [Pratt.binary_pow (p:=14084963) (g:=5) (r:=6824177) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert89,?_⟩
      rw [Pratt.binary_pow (p:=14084963) (g:=5) (r:=12411782) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1493,?_⟩
      rw [Pratt.binary_pow (p:=14084963) (g:=5) (r:=1521041) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert31 : Nat.Prime 31 := by norm_num

theorem cert569 : Nat.Prime 569 := by norm_num

set_option maxRecDepth 32768 in
theorem cert13264529 : Nat.Prime 13264529 := by
  let fs : List ℕ := [2,2,2,2,31,47,569]
  refine Pratt.certify (p:=13264529) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13264529) (g:=3) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=31 ∨ q=47 ∨ q=569 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=13264529) (g:=3) (r:=13264528) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=13264529) (g:=3) (r:=1930639) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert47,?_⟩
      rw [Pratt.binary_pow (p:=13264529) (g:=3) (r:=131072) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert569,?_⟩
      rw [Pratt.binary_pow (p:=13264529) (g:=3) (r:=8448877) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert26529059 : Nat.Prime 26529059 := by
  let fs : List ℕ := [2,13264529]
  refine Pratt.certify (p:=26529059) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=26529059) (g:=2) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13264529 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=26529059) (g:=2) (r:=26529058) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13264529,?_⟩
      rw [Pratt.binary_pow (p:=26529059) (g:=2) (r:=4) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert10639 : Nat.Prime 10639 := by norm_num

theorem cert1212847 : Nat.Prime 1212847 := by norm_num

set_option maxRecDepth 32768 in
theorem cert29108329 : Nat.Prime 29108329 := by
  let fs : List ℕ := [2,2,2,3,1212847]
  refine Pratt.certify (p:=29108329) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=29108329) (g:=7) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=1212847 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=29108329) (g:=7) (r:=29108328) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=29108329) (g:=7) (r:=7601572) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1212847,?_⟩
      rw [Pratt.binary_pow (p:=29108329) (g:=7) (r:=5637201) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert107 : Nat.Prime 107 := by norm_num

theorem cert601 : Nat.Prime 601 := by norm_num

theorem cert31253 : Nat.Prime 31253 := by norm_num

set_option maxRecDepth 32768 in
theorem cert40128853 : Nat.Prime 40128853 := by
  let fs : List ℕ := [2,2,3,107,31253]
  refine Pratt.certify (p:=40128853) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=40128853) (g:=2) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=107 ∨ q=31253 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=40128853) (g:=2) (r:=40128852) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=40128853) (g:=2) (r:=5746085) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert107,?_⟩
      rw [Pratt.binary_pow (p:=40128853) (g:=2) (r:=28938512) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31253,?_⟩
      rw [Pratt.binary_pow (p:=40128853) (g:=2) (r:=36062775) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert113 : Nat.Prime 113 := by norm_num

theorem cert15193 : Nat.Prime 15193 := by norm_num

set_option maxRecDepth 32768 in
theorem cert54937889 : Nat.Prime 54937889 := by
  let fs : List ℕ := [2,2,2,2,2,113,15193]
  refine Pratt.certify (p:=54937889) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=54937889) (g:=3) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=113 ∨ q=15193 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=54937889) (g:=3) (r:=54937888) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert113,?_⟩
      rw [Pratt.binary_pow (p:=54937889) (g:=3) (r:=46043710) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert15193,?_⟩
      rw [Pratt.binary_pow (p:=54937889) (g:=3) (r:=27883617) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert730753 : Nat.Prime 730753 := by norm_num

set_option maxRecDepth 32768 in
theorem cert77459819 : Nat.Prime 77459819 := by
  let fs : List ℕ := [2,53,730753]
  refine Pratt.certify (p:=77459819) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=77459819) (g:=6) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=53 ∨ q=730753 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=77459819) (g:=6) (r:=77459818) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert53,?_⟩
      rw [Pratt.binary_pow (p:=77459819) (g:=6) (r:=35214751) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert730753,?_⟩
      rw [Pratt.binary_pow (p:=77459819) (g:=6) (r:=70961645) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert3391 : Nat.Prime 3391 := by norm_num

set_option maxRecDepth 32768 in
theorem cert120848459 : Nat.Prime 120848459 := by
  let fs : List ℕ := [2,103,173,3391]
  refine Pratt.certify (p:=120848459) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=120848459) (g:=6) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=103 ∨ q=173 ∨ q=3391 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=120848459) (g:=6) (r:=120848458) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert103,?_⟩
      rw [Pratt.binary_pow (p:=120848459) (g:=6) (r:=10436442) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert173,?_⟩
      rw [Pratt.binary_pow (p:=120848459) (g:=6) (r:=75637946) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3391,?_⟩
      rw [Pratt.binary_pow (p:=120848459) (g:=6) (r:=80175541) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert149 : Nat.Prime 149 := by norm_num

theorem cert9689 : Nat.Prime 9689 := by norm_num

set_option maxRecDepth 32768 in
theorem cert170351999 : Nat.Prime 170351999 := by
  let fs : List ℕ := [2,59,149,9689]
  refine Pratt.certify (p:=170351999) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=170351999) (g:=11) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=59 ∨ q=149 ∨ q=9689 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=170351999) (g:=11) (r:=170351998) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert59,?_⟩
      rw [Pratt.binary_pow (p:=170351999) (g:=11) (r:=59445753) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert149,?_⟩
      rw [Pratt.binary_pow (p:=170351999) (g:=11) (r:=145871048) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert9689,?_⟩
      rw [Pratt.binary_pow (p:=170351999) (g:=11) (r:=22467594) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert157 : Nat.Prime 157 := by norm_num

theorem cert11447 : Nat.Prime 11447 := by norm_num

set_option maxRecDepth 32768 in
theorem cert431322961 : Nat.Prime 431322961 := by
  let fs : List ℕ := [2,2,2,2,3,5,157,11447]
  refine Pratt.certify (p:=431322961) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=431322961) (g:=7) (r:=1) 29 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=157 ∨ q=11447 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=431322961) (g:=7) (r:=431322960) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=431322961) (g:=7) (r:=13732286) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=431322961) (g:=7) (r:=44878529) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert157,?_⟩
      rw [Pratt.binary_pow (p:=431322961) (g:=7) (r:=135675663) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11447,?_⟩
      rw [Pratt.binary_pow (p:=431322961) (g:=7) (r:=274075616) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert283 : Nat.Prime 283 := by norm_num

theorem cert1307 : Nat.Prime 1307 := by norm_num

set_option maxRecDepth 32768 in
theorem cert505997209 : Nat.Prime 505997209 := by
  let fs : List ℕ := [2,2,2,3,3,19,283,1307]
  refine Pratt.certify (p:=505997209) (g:=17) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=505997209) (g:=17) (r:=1) 29 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=19 ∨ q=283 ∨ q=1307 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=505997209) (g:=17) (r:=505997208) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=505997209) (g:=17) (r:=34969605) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=505997209) (g:=17) (r:=130892426) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert283,?_⟩
      rw [Pratt.binary_pow (p:=505997209) (g:=17) (r:=176446396) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1307,?_⟩
      rw [Pratt.binary_pow (p:=505997209) (g:=17) (r:=453997211) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert331 : Nat.Prime 331 := by norm_num

set_option maxRecDepth 32768 in
theorem cert715827883 : Nat.Prime 715827883 := by
  let fs : List ℕ := [2,3,7,11,31,151,331]
  refine Pratt.certify (p:=715827883) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=715827883) (g:=5) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=11 ∨ q=31 ∨ q=151 ∨ q=331 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=715827882) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=151888732) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=131416656) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=423957234) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=4096) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert151,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=451339760) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert331,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=446444286) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert983 : Nat.Prime 983 := by norm_num

set_option maxRecDepth 32768 in
theorem cert880060241 : Nat.Prime 880060241 := by
  let fs : List ℕ := [2,2,2,2,5,19,19,31,983]
  refine Pratt.certify (p:=880060241) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=880060241) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=19 ∨ q=31 ∨ q=983 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=880060241) (g:=3) (r:=880060240) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=880060241) (g:=3) (r:=780714896) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=880060241) (g:=3) (r:=792825363) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=880060241) (g:=3) (r:=231910936) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert983,?_⟩
      rw [Pratt.binary_pow (p:=880060241) (g:=3) (r:=421390786) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert67 : Nat.Prime 67 := by norm_num

theorem cert587 : Nat.Prime 587 := by norm_num

set_option maxRecDepth 32768 in
theorem cert13821503 : Nat.Prime 13821503 := by
  let fs : List ℕ := [2,61,193,587]
  refine Pratt.certify (p:=13821503) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13821503) (g:=5) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=61 ∨ q=193 ∨ q=587 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=13821503) (g:=5) (r:=13821502) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert61,?_⟩
      rw [Pratt.binary_pow (p:=13821503) (g:=5) (r:=484479) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert193,?_⟩
      rw [Pratt.binary_pow (p:=13821503) (g:=5) (r:=246342) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert587,?_⟩
      rw [Pratt.binary_pow (p:=13821503) (g:=5) (r:=5592295) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1852081403 : Nat.Prime 1852081403 := by
  let fs : List ℕ := [2,67,13821503]
  refine Pratt.certify (p:=1852081403) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1852081403) (g:=5) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=67 ∨ q=13821503 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1852081403) (g:=5) (r:=1852081402) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert67,?_⟩
      rw [Pratt.binary_pow (p:=1852081403) (g:=5) (r:=1845961353) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13821503,?_⟩
      rw [Pratt.binary_pow (p:=1852081403) (g:=5) (r:=504233408) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert20399 : Nat.Prime 20399 := by norm_num

set_option maxRecDepth 32768 in
theorem cert2030149279 : Nat.Prime 2030149279 := by
  let fs : List ℕ := [2,3,3,3,19,97,20399]
  refine Pratt.certify (p:=2030149279) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2030149279) (g:=3) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=19 ∨ q=97 ∨ q=20399 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=2030149278) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=589861502) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=618116451) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert97,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=90941401) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert20399,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=1780601521) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert719 : Nat.Prime 719 := by norm_num

theorem cert17599 : Nat.Prime 17599 := by norm_num

set_option maxRecDepth 32768 in
theorem cert3138112889 : Nat.Prime 3138112889 := by
  let fs : List ℕ := [2,2,2,31,719,17599]
  refine Pratt.certify (p:=3138112889) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3138112889) (g:=3) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=31 ∨ q=719 ∨ q=17599 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=3138112889) (g:=3) (r:=3138112888) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=3138112889) (g:=3) (r:=2517264615) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert719,?_⟩
      rw [Pratt.binary_pow (p:=3138112889) (g:=3) (r:=145783057) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17599,?_⟩
      rw [Pratt.binary_pow (p:=3138112889) (g:=3) (r:=1377129573) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert439 : Nat.Prime 439 := by norm_num

theorem cert199753 : Nat.Prime 199753 := by norm_num

set_option maxRecDepth 32768 in
theorem cert5612260289 : Nat.Prime 5612260289 := by
  let fs : List ℕ := [2,2,2,2,2,2,439,199753]
  refine Pratt.certify (p:=5612260289) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5612260289) (g:=3) (r:=1) 33 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=439 ∨ q=199753 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=5612260289) (g:=3) (r:=5612260288) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert439,?_⟩
      rw [Pratt.binary_pow (p:=5612260289) (g:=3) (r:=5478042561) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert199753,?_⟩
      rw [Pratt.binary_pow (p:=5612260289) (g:=3) (r:=121943920) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert167 : Nat.Prime 167 := by norm_num

theorem cert233 : Nat.Prime 233 := by norm_num

theorem cert622577 : Nat.Prime 622577 := by norm_num

set_option maxRecDepth 32768 in
theorem cert5614399387 : Nat.Prime 5614399387 := by
  let fs : List ℕ := [2,3,3,3,167,622577]
  refine Pratt.certify (p:=5614399387) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5614399387) (g:=3) (r:=1) 33 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=167 ∨ q=622577 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=5614399387) (g:=3) (r:=5614399386) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=5614399387) (g:=3) (r:=4403049138) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert167,?_⟩
      rw [Pratt.binary_pow (p:=5614399387) (g:=3) (r:=1341436139) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert622577,?_⟩
      rw [Pratt.binary_pow (p:=5614399387) (g:=3) (r:=1538333700) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert773 : Nat.Prime 773 := by norm_num

set_option maxRecDepth 32768 in
theorem cert58745093521 : Nat.Prime 58745093521 := by
  let fs : List ℕ := [2,2,2,2,3,5,29,61,179,773]
  refine Pratt.certify (p:=58745093521) (g:=19) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=58745093521) (g:=19) (r:=1) 36 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=61 ∨ q=179 ∨ q=773 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=58745093520) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=49792440108) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=24503522696) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=40443354632) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert61,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=57618891522) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert179,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=58208222609) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert773,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=56833696861) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1979 : Nat.Prime 1979 := by norm_num

theorem cert353 : Nat.Prime 353 := by norm_num

theorem cert47303 : Nat.Prime 47303 := by norm_num

set_option maxRecDepth 32768 in
theorem cert108965109469 : Nat.Prime 108965109469 := by
  let fs : List ℕ := [2,2,3,97,1979,47303]
  refine Pratt.certify (p:=108965109469) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=108965109469) (g:=6) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=97 ∨ q=1979 ∨ q=47303 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=108965109469) (g:=6) (r:=108965109468) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=108965109469) (g:=6) (r:=42510061267) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert97,?_⟩
      rw [Pratt.binary_pow (p:=108965109469) (g:=6) (r:=69621639880) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1979,?_⟩
      rw [Pratt.binary_pow (p:=108965109469) (g:=6) (r:=47280572089) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert47303,?_⟩
      rw [Pratt.binary_pow (p:=108965109469) (g:=6) (r:=32861353730) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert2887 : Nat.Prime 2887 := by norm_num

theorem cert15271 : Nat.Prime 15271 := by norm_num

set_option maxRecDepth 32768 in
theorem cert165768537521 : Nat.Prime 165768537521 := by
  let fs : List ℕ := [2,2,2,2,5,47,2887,15271]
  refine Pratt.certify (p:=165768537521) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=165768537521) (g:=3) (r:=1) 38 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=47 ∨ q=2887 ∨ q=15271 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=165768537520) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=68616265392) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert47,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=165734983089) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2887,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=6910349427) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert15271,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=78255376458) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert223 : Nat.Prime 223 := by norm_num

theorem cert293 : Nat.Prime 293 := by norm_num

theorem cert2179 : Nat.Prime 2179 := by norm_num

theorem cert335567 : Nat.Prime 335567 := by norm_num

set_option maxRecDepth 32768 in
theorem cert219256122131 : Nat.Prime 219256122131 := by
  let fs : List ℕ := [2,5,223,293,335567]
  refine Pratt.certify (p:=219256122131) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=219256122131) (g:=6) (r:=1) 38 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=223 ∨ q=293 ∨ q=335567 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=219256122130) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=83775092159) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert223,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=208026254868) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert293,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=198591088661) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert335567,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=208399723861) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert3701 : Nat.Prime 3701 := by norm_num

theorem cert3560363 : Nat.Prime 3560363 := by norm_num

set_option maxRecDepth 32768 in
theorem cert71207261 : Nat.Prime 71207261 := by
  let fs : List ℕ := [2,2,5,3560363]
  refine Pratt.certify (p:=71207261) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=71207261) (g:=3) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=3560363 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=71207261) (g:=3) (r:=71207260) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=71207261) (g:=3) (r:=63010339) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3560363,?_⟩
      rw [Pratt.binary_pow (p:=71207261) (g:=3) (r:=68835873) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert257627870299 : Nat.Prime 257627870299 := by
  let fs : List ℕ := [2,3,3,3,67,71207261]
  refine Pratt.certify (p:=257627870299) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=257627870299) (g:=2) (r:=1) 38 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=67 ∨ q=71207261 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=257627870299) (g:=2) (r:=257627870298) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=257627870299) (g:=2) (r:=3339954229) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert67,?_⟩
      rw [Pratt.binary_pow (p:=257627870299) (g:=2) (r:=193374966515) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert71207261,?_⟩
      rw [Pratt.binary_pow (p:=257627870299) (g:=2) (r:=212203503243) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert101 : Nat.Prime 101 := by norm_num

theorem cert593 : Nat.Prime 593 := by norm_num

theorem cert647 : Nat.Prime 647 := by norm_num

theorem cert863 : Nat.Prime 863 := by norm_num

set_option maxRecDepth 32768 in
theorem cert535070645969 : Nat.Prime 535070645969 := by
  let fs : List ℕ := [2,2,2,2,101,593,647,863]
  refine Pratt.certify (p:=535070645969) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=535070645969) (g:=3) (r:=1) 39 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=101 ∨ q=593 ∨ q=647 ∨ q=863 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=535070645969) (g:=3) (r:=535070645968) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert101,?_⟩
      rw [Pratt.binary_pow (p:=535070645969) (g:=3) (r:=371008379655) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert593,?_⟩
      rw [Pratt.binary_pow (p:=535070645969) (g:=3) (r:=26047920814) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert647,?_⟩
      rw [Pratt.binary_pow (p:=535070645969) (g:=3) (r:=179436666890) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert863,?_⟩
      rw [Pratt.binary_pow (p:=535070645969) (g:=3) (r:=97380363322) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert181 : Nat.Prime 181 := by norm_num

theorem cert43441 : Nat.Prime 43441 := by norm_num

theorem cert1164193 : Nat.Prime 1164193 := by norm_num

set_option maxRecDepth 32768 in
theorem cert809179329809 : Nat.Prime 809179329809 := by
  let fs : List ℕ := [2,2,2,2,43441,1164193]
  refine Pratt.certify (p:=809179329809) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=809179329809) (g:=3) (r:=1) 40 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=43441 ∨ q=1164193 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=809179329809) (g:=3) (r:=809179329808) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert43441,?_⟩
      rw [Pratt.binary_pow (p:=809179329809) (g:=3) (r:=547414850322) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1164193,?_⟩
      rw [Pratt.binary_pow (p:=809179329809) (g:=3) (r:=270639739871) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert163 : Nat.Prime 163 := by norm_num

theorem cert461 : Nat.Prime 461 := by norm_num

theorem cert150287 : Nat.Prime 150287 := by norm_num

theorem cert704161 : Nat.Prime 704161 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1481567418899 : Nat.Prime 1481567418899 := by
  let fs : List ℕ := [2,7,150287,704161]
  refine Pratt.certify (p:=1481567418899) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1481567418899) (g:=6) (r:=1) 41 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=150287 ∨ q=704161 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1481567418899) (g:=6) (r:=1481567418898) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=1481567418899) (g:=6) (r:=947493390738) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert150287,?_⟩
      rw [Pratt.binary_pow (p:=1481567418899) (g:=6) (r:=654805754719) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert704161,?_⟩
      rw [Pratt.binary_pow (p:=1481567418899) (g:=6) (r:=1237591301469) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert71 : Nat.Prime 71 := by norm_num

theorem cert313 : Nat.Prime 313 := by norm_num

theorem cert431 : Nat.Prime 431 := by norm_num

theorem cert4493 : Nat.Prime 4493 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1807447391779 : Nat.Prime 1807447391779 := by
  let fs : List ℕ := [2,3,7,71,313,431,4493]
  refine Pratt.certify (p:=1807447391779) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=1) 41 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=71 ∨ q=313 ∨ q=431 ∨ q=4493 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=1807447391778) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=766205195307) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=1468309492770) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert71,?_⟩
      rw [Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=1629217136525) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert313,?_⟩
      rw [Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=22243939144) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert431,?_⟩
      rw [Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=1242177055346) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4493,?_⟩
      rw [Pratt.binary_pow (p:=1807447391779) (g:=15) (r:=1790914107984) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1109 : Nat.Prime 1109 := by norm_num

theorem cert18211 : Nat.Prime 18211 := by norm_num

theorem cert109267 : Nat.Prime 109267 := by norm_num

set_option maxRecDepth 32768 in
theorem cert101399777 : Nat.Prime 101399777 := by
  let fs : List ℕ := [2,2,2,2,2,29,109267]
  refine Pratt.certify (p:=101399777) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=101399777) (g:=3) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=29 ∨ q=109267 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=101399777) (g:=3) (r:=101399776) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=101399777) (g:=3) (r:=51522126) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert109267,?_⟩
      rw [Pratt.binary_pow (p:=101399777) (g:=3) (r:=44400939) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert4498094107721 : Nat.Prime 4498094107721 := by
  let fs : List ℕ := [2,2,2,5,1109,101399777]
  refine Pratt.certify (p:=4498094107721) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4498094107721) (g:=3) (r:=1) 43 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=1109 ∨ q=101399777 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=4498094107721) (g:=3) (r:=4498094107720) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=4498094107721) (g:=3) (r:=1871952858474) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1109,?_⟩
      rw [Pratt.binary_pow (p:=4498094107721) (g:=3) (r:=2850367008597) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert101399777,?_⟩
      rw [Pratt.binary_pow (p:=4498094107721) (g:=3) (r:=1152142204563) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert659 : Nat.Prime 659 := by norm_num

theorem cert1193 : Nat.Prime 1193 := by norm_num

theorem cert2027 : Nat.Prime 2027 := by norm_num

set_option maxRecDepth 32768 in
theorem cert6132176836553 : Nat.Prime 6132176836553 := by
  let fs : List ℕ := [2,2,2,13,37,659,1193,2027]
  refine Pratt.certify (p:=6132176836553) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=6132176836553) (g:=3) (r:=1) 43 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=37 ∨ q=659 ∨ q=1193 ∨ q=2027 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=6132176836553) (g:=3) (r:=6132176836552) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=6132176836553) (g:=3) (r:=5305685291386) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert37,?_⟩
      rw [Pratt.binary_pow (p:=6132176836553) (g:=3) (r:=4960102378923) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert659,?_⟩
      rw [Pratt.binary_pow (p:=6132176836553) (g:=3) (r:=665789388158) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1193,?_⟩
      rw [Pratt.binary_pow (p:=6132176836553) (g:=3) (r:=533054553372) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2027,?_⟩
      rw [Pratt.binary_pow (p:=6132176836553) (g:=3) (r:=5236858489638) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert877 : Nat.Prime 877 := by norm_num

theorem cert6367 : Nat.Prime 6367 := by norm_num

theorem cert1744559 : Nat.Prime 1744559 := by norm_num

set_option maxRecDepth 32768 in
theorem cert976953041 : Nat.Prime 976953041 := by
  let fs : List ℕ := [2,2,2,2,5,7,1744559]
  refine Pratt.certify (p:=976953041) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=976953041) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=7 ∨ q=1744559 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=976953041) (g:=3) (r:=976953040) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=976953041) (g:=3) (r:=360776748) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=976953041) (g:=3) (r:=278114398) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1744559,?_⟩
      rw [Pratt.binary_pow (p:=976953041) (g:=3) (r:=526584720) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert11995029437399 : Nat.Prime 11995029437399 := by
  let fs : List ℕ := [2,7,877,976953041]
  refine Pratt.certify (p:=11995029437399) (g:=13) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=11995029437399) (g:=13) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=877 ∨ q=976953041 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=11995029437399) (g:=13) (r:=11995029437398) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=11995029437399) (g:=13) (r:=2319086573276) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert877,?_⟩
      rw [Pratt.binary_pow (p:=11995029437399) (g:=13) (r:=6906811641646) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert976953041,?_⟩
      rw [Pratt.binary_pow (p:=11995029437399) (g:=13) (r:=140049956136) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert823 : Nat.Prime 823 := by norm_num

theorem cert3719 : Nat.Prime 3719 := by norm_num

theorem cert11831 : Nat.Prime 11831 := by norm_num

set_option maxRecDepth 32768 in
theorem cert13615553872073 : Nat.Prime 13615553872073 := by
  let fs : List ℕ := [2,2,2,47,823,3719,11831]
  refine Pratt.certify (p:=13615553872073) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13615553872073) (g:=3) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=47 ∨ q=823 ∨ q=3719 ∨ q=11831 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=13615553872073) (g:=3) (r:=13615553872072) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert47,?_⟩
      rw [Pratt.binary_pow (p:=13615553872073) (g:=3) (r:=10796968199687) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert823,?_⟩
      rw [Pratt.binary_pow (p:=13615553872073) (g:=3) (r:=8450409927006) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3719,?_⟩
      rw [Pratt.binary_pow (p:=13615553872073) (g:=3) (r:=9367358803652) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11831,?_⟩
      rw [Pratt.binary_pow (p:=13615553872073) (g:=3) (r:=4520674836059) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 32768 in
theorem cert2550183799 : Nat.Prime 2550183799 := by
  let fs : List ℕ := [2,3,83,83,103,599]
  refine Pratt.certify (p:=2550183799) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2550183799) (g:=11) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=83 ∨ q=103 ∨ q=599 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2550183799) (g:=11) (r:=2550183798) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2550183799) (g:=11) (r:=1845914307) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert83,?_⟩
      rw [Pratt.binary_pow (p:=2550183799) (g:=11) (r:=1809467352) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert103,?_⟩
      rw [Pratt.binary_pow (p:=2550183799) (g:=11) (r:=1771212089) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert599,?_⟩
      rw [Pratt.binary_pow (p:=2550183799) (g:=11) (r:=1933012518) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert22155996845713 : Nat.Prime 22155996845713 := by
  let fs : List ℕ := [2,2,2,2,3,181,2550183799]
  refine Pratt.certify (p:=22155996845713) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=22155996845713) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=181 ∨ q=2550183799 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=22155996845713) (g:=5) (r:=22155996845712) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=22155996845713) (g:=5) (r:=8927592059308) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert181,?_⟩
      rw [Pratt.binary_pow (p:=22155996845713) (g:=5) (r:=5914308942385) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2550183799,?_⟩
      rw [Pratt.binary_pow (p:=22155996845713) (g:=5) (r:=4886940622653) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert43 : Nat.Prime 43 := by norm_num

theorem cert13367 : Nat.Prime 13367 := by norm_num

theorem cert20287 : Nat.Prime 20287 := by norm_num

set_option maxRecDepth 32768 in
theorem cert22388317722241 : Nat.Prime 22388317722241 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,5,43,13367,20287]
  refine Pratt.certify (p:=22388317722241) (g:=17) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=22388317722241) (g:=17) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=43 ∨ q=13367 ∨ q=20287 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=22388317722241) (g:=17) (r:=22388317722240) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=22388317722241) (g:=17) (r:=22002800559009) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=22388317722241) (g:=17) (r:=14764741990486) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert43,?_⟩
      rw [Pratt.binary_pow (p:=22388317722241) (g:=17) (r:=7986529405997) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13367,?_⟩
      rw [Pratt.binary_pow (p:=22388317722241) (g:=17) (r:=14929015304365) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert20287,?_⟩
      rw [Pratt.binary_pow (p:=22388317722241) (g:=17) (r:=14459866956582) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert457 : Nat.Prime 457 := by norm_num

theorem cert1163 : Nat.Prime 1163 := by norm_num

theorem cert7951 : Nat.Prime 7951 := by norm_num

theorem cert95413 : Nat.Prime 95413 := by norm_num

set_option maxRecDepth 32768 in
theorem cert5992127227 : Nat.Prime 5992127227 := by
  let fs : List ℕ := [2,3,3,3,1163,95413]
  refine Pratt.certify (p:=5992127227) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5992127227) (g:=3) (r:=1) 33 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=1163 ∨ q=95413 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=5992127227) (g:=3) (r:=5992127226) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=5992127227) (g:=3) (r:=1331992985) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1163,?_⟩
      rw [Pratt.binary_pow (p:=5992127227) (g:=3) (r:=1245079249) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert95413,?_⟩
      rw [Pratt.binary_pow (p:=5992127227) (g:=3) (r:=1599072235) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert65721651425737 : Nat.Prime 65721651425737 := by
  let fs : List ℕ := [2,2,2,3,457,5992127227]
  refine Pratt.certify (p:=65721651425737) (g:=10) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=65721651425737) (g:=10) (r:=1) 46 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=457 ∨ q=5992127227 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=65721651425737) (g:=10) (r:=65721651425736) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=65721651425737) (g:=10) (r:=27434641374762) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert457,?_⟩
      rw [Pratt.binary_pow (p:=65721651425737) (g:=10) (r:=3780283381699) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5992127227,?_⟩
      rw [Pratt.binary_pow (p:=65721651425737) (g:=10) (r:=39797482519523) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1609 : Nat.Prime 1609 := by norm_num

theorem cert228479 : Nat.Prime 228479 := by norm_num

theorem cert7349 : Nat.Prime 7349 := by norm_num

set_option maxRecDepth 32768 in
theorem cert212885833 : Nat.Prime 212885833 := by
  let fs : List ℕ := [2,2,2,3,17,71,7349]
  refine Pratt.certify (p:=212885833) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=212885833) (g:=11) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=17 ∨ q=71 ∨ q=7349 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=212885833) (g:=11) (r:=212885832) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=212885833) (g:=11) (r:=165136364) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17,?_⟩
      rw [Pratt.binary_pow (p:=212885833) (g:=11) (r:=149124937) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert71,?_⟩
      rw [Pratt.binary_pow (p:=212885833) (g:=11) (r:=256) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7349,?_⟩
      rw [Pratt.binary_pow (p:=212885833) (g:=11) (r:=197012818) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert389119537904057 : Nat.Prime 389119537904057 := by
  let fs : List ℕ := [2,2,2,228479,212885833]
  refine Pratt.certify (p:=389119537904057) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=389119537904057) (g:=3) (r:=1) 49 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=228479 ∨ q=212885833 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=389119537904057) (g:=3) (r:=389119537904056) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert228479,?_⟩
      rw [Pratt.binary_pow (p:=389119537904057) (g:=3) (r:=223068300778645) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert212885833,?_⟩
      rw [Pratt.binary_pow (p:=389119537904057) (g:=3) (r:=352678729239934) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert821 : Nat.Prime 821 := by norm_num

theorem cert11177 : Nat.Prime 11177 := by norm_num

theorem cert8583937 : Nat.Prime 8583937 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1113491139767 : Nat.Prime 1113491139767 := by
  let fs : List ℕ := [2,79,821,8583937]
  refine Pratt.certify (p:=1113491139767) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1113491139767) (g:=5) (r:=1) 41 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=79 ∨ q=821 ∨ q=8583937 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1113491139767) (g:=5) (r:=1113491139766) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert79,?_⟩
      rw [Pratt.binary_pow (p:=1113491139767) (g:=5) (r:=131072) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert821,?_⟩
      rw [Pratt.binary_pow (p:=1113491139767) (g:=5) (r:=273316486115) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert8583937,?_⟩
      rw [Pratt.binary_pow (p:=1113491139767) (g:=5) (r:=432347556920) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert576788410399307 : Nat.Prime 576788410399307 := by
  let fs : List ℕ := [2,7,37,1113491139767]
  refine Pratt.certify (p:=576788410399307) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=576788410399307) (g:=5) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=37 ∨ q=1113491139767 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=576788410399307) (g:=5) (r:=576788410399306) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=576788410399307) (g:=5) (r:=227130613832955) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert37,?_⟩
      rw [Pratt.binary_pow (p:=576788410399307) (g:=5) (r:=265241628625029) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1113491139767,?_⟩
      rw [Pratt.binary_pow (p:=576788410399307) (g:=5) (r:=507954356875449) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert421 : Nat.Prime 421 := by norm_num

theorem cert617 : Nat.Prime 617 := by norm_num

theorem cert8060489 : Nat.Prime 8060489 := by norm_num

set_option maxRecDepth 32768 in
theorem cert3203431780337 : Nat.Prime 3203431780337 := by
  let fs : List ℕ := [2,2,2,2,59,421,8060489]
  refine Pratt.certify (p:=3203431780337) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3203431780337) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=59 ∨ q=421 ∨ q=8060489 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=3203431780337) (g:=3) (r:=3203431780336) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert59,?_⟩
      rw [Pratt.binary_pow (p:=3203431780337) (g:=3) (r:=1099511627776) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert421,?_⟩
      rw [Pratt.binary_pow (p:=3203431780337) (g:=3) (r:=1155214014233) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert8060489,?_⟩
      rw [Pratt.binary_pow (p:=3203431780337) (g:=3) (r:=2436749554261) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert980250124783123 : Nat.Prime 980250124783123 := by
  let fs : List ℕ := [2,3,3,17,3203431780337]
  refine Pratt.certify (p:=980250124783123) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=980250124783123) (g:=5) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=17 ∨ q=3203431780337 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=980250124783123) (g:=5) (r:=980250124783122) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=980250124783123) (g:=5) (r:=842735153062327) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17,?_⟩
      rw [Pratt.binary_pow (p:=980250124783123) (g:=5) (r:=167796091218153) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3203431780337,?_⟩
      rw [Pratt.binary_pow (p:=980250124783123) (g:=5) (r:=836213014862664) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert643 : Nat.Prime 643 := by norm_num

theorem cert5507 : Nat.Prime 5507 := by norm_num

theorem cert12809 : Nat.Prime 12809 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1081756861144651 : Nat.Prime 1081756861144651 := by
  let fs : List ℕ := [2,3,3,5,5,53,643,5507,12809]
  refine Pratt.certify (p:=1081756861144651) (g:=14) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=53 ∨ q=643 ∨ q=5507 ∨ q=12809 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=1081756861144650) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=665142762644795) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=319686897139759) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert53,?_⟩
      rw [Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=523404458132262) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert643,?_⟩
      rw [Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=895274284803117) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5507,?_⟩
      rw [Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=618137396589073) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert12809,?_⟩
      rw [Pratt.binary_pow (p:=1081756861144651) (g:=14) (r:=865264935175602) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert60343 : Nat.Prime 60343 := by norm_num

set_option maxRecDepth 32768 in
theorem cert15625216421 : Nat.Prime 15625216421 := by
  let fs : List ℕ := [2,2,5,11,11,107,60343]
  refine Pratt.certify (p:=15625216421) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=15625216421) (g:=2) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=11 ∨ q=107 ∨ q=60343 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=15625216421) (g:=2) (r:=15625216420) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=15625216421) (g:=2) (r:=6707209251) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=15625216421) (g:=2) (r:=5091122988) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert107,?_⟩
      rw [Pratt.binary_pow (p:=15625216421) (g:=2) (r:=4597008489) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert60343,?_⟩
      rw [Pratt.binary_pow (p:=15625216421) (g:=2) (r:=14061031819) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1110671633637523 : Nat.Prime 1110671633637523 := by
  let fs : List ℕ := [2,3,3,11,359,15625216421]
  refine Pratt.certify (p:=1110671633637523) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1110671633637523) (g:=3) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=359 ∨ q=15625216421 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1110671633637523) (g:=3) (r:=1110671633637522) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1110671633637523) (g:=3) (r:=593039164148248) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=1110671633637523) (g:=3) (r:=445599199085789) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert359,?_⟩
      rw [Pratt.binary_pow (p:=1110671633637523) (g:=3) (r:=423814134338997) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert15625216421,?_⟩
      rw [Pratt.binary_pow (p:=1110671633637523) (g:=3) (r:=53561854330910) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert18287 : Nat.Prime 18287 := by norm_num

theorem cert196687 : Nat.Prime 196687 := by norm_num

theorem cert1466449 : Nat.Prime 1466449 := by norm_num

set_option maxRecDepth 32768 in
theorem cert94941828139767859 : Nat.Prime 94941828139767859 := by
  let fs : List ℕ := [2,3,3,18287,196687,1466449]
  refine Pratt.certify (p:=94941828139767859) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=94941828139767859) (g:=3) (r:=1) 57 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=18287 ∨ q=196687 ∨ q=1466449 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=94941828139767859) (g:=3) (r:=94941828139767858) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=94941828139767859) (g:=3) (r:=12243289645789650) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert18287,?_⟩
      rw [Pratt.binary_pow (p:=94941828139767859) (g:=3) (r:=76029146942368177) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert196687,?_⟩
      rw [Pratt.binary_pow (p:=94941828139767859) (g:=3) (r:=51891399723806921) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1466449,?_⟩
      rw [Pratt.binary_pow (p:=94941828139767859) (g:=3) (r:=21536176488549456) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert563 : Nat.Prime 563 := by norm_num

theorem cert14887 : Nat.Prime 14887 := by norm_num

theorem cert595481 : Nat.Prime 595481 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1412480933 : Nat.Prime 1412480933 := by
  let fs : List ℕ := [2,2,593,595481]
  refine Pratt.certify (p:=1412480933) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1412480933) (g:=2) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=593 ∨ q=595481 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1412480933) (g:=2) (r:=1412480932) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert593,?_⟩
      rw [Pratt.binary_pow (p:=1412480933) (g:=2) (r:=792435228) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert595481,?_⟩
      rw [Pratt.binary_pow (p:=1412480933) (g:=2) (r:=579092038) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert522114085011580241 : Nat.Prime 522114085011580241 := by
  let fs : List ℕ := [2,2,2,2,5,29,283,563,1412480933]
  refine Pratt.certify (p:=522114085011580241) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=522114085011580241) (g:=7) (r:=1) 59 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=29 ∨ q=283 ∨ q=563 ∨ q=1412480933 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=522114085011580241) (g:=7) (r:=522114085011580240) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=522114085011580241) (g:=7) (r:=98205638557298184) 57 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=522114085011580241) (g:=7) (r:=97284029648595301) 54 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert283,?_⟩
      rw [Pratt.binary_pow (p:=522114085011580241) (g:=7) (r:=400795605071914391) 51 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert563,?_⟩
      rw [Pratt.binary_pow (p:=522114085011580241) (g:=7) (r:=155832819784620788) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1412480933,?_⟩
      rw [Pratt.binary_pow (p:=522114085011580241) (g:=7) (r:=467361634979740137) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert5387 : Nat.Prime 5387 := by norm_num

theorem cert389 : Nat.Prime 389 := by norm_num

theorem cert911 : Nat.Prime 911 := by norm_num

theorem cert3543791 : Nat.Prime 3543791 := by norm_num

set_option maxRecDepth 32768 in
theorem cert13119770765051463547 : Nat.Prime 13119770765051463547 := by
  let fs : List ℕ := [2,3,3,3,3,3,3,11,73,587,5387,3543791]
  refine Pratt.certify (p:=13119770765051463547) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=1) 64 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=73 ∨ q=587 ∨ q=5387 ∨ q=3543791 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=13119770765051463546) 63 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=12111068943706966634) 62 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=3907293564301290298) 61 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=9674430476895619127) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert587,?_⟩
      rw [Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=5919568897858987316) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5387,?_⟩
      rw [Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=10883718494945262238) 52 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3543791,?_⟩
      rw [Pratt.binary_pow (p:=13119770765051463547) (g:=11) (r:=10462141958465466286) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert79241 : Nat.Prime 79241 := by norm_num

theorem cert379 : Nat.Prime 379 := by norm_num

theorem cert1627 : Nat.Prime 1627 := by norm_num

theorem cert195241 : Nat.Prime 195241 := by norm_num

set_option maxRecDepth 32768 in
theorem cert295985357 : Nat.Prime 295985357 := by
  let fs : List ℕ := [2,2,379,195241]
  refine Pratt.certify (p:=295985357) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=295985357) (g:=2) (r:=1) 29 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=379 ∨ q=195241 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=295985357) (g:=2) (r:=295985356) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert379,?_⟩
      rw [Pratt.binary_pow (p:=295985357) (g:=2) (r:=133457018) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert195241,?_⟩
      rw [Pratt.binary_pow (p:=295985357) (g:=2) (r:=143258768) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert341117531003194129 : Nat.Prime 341117531003194129 := by
  let fs : List ℕ := [2,2,2,2,3,3,101,79241,295985357]
  refine Pratt.certify (p:=341117531003194129) (g:=13) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=341117531003194129) (g:=13) (r:=1) 59 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=101 ∨ q=79241 ∨ q=295985357 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=341117531003194129) (g:=13) (r:=341117531003194128) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=341117531003194129) (g:=13) (r:=174298295857939128) 57 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert101,?_⟩
      rw [Pratt.binary_pow (p:=341117531003194129) (g:=13) (r:=26397399537068650) 52 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert79241,?_⟩
      rw [Pratt.binary_pow (p:=341117531003194129) (g:=13) (r:=118819919042072036) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert295985357,?_⟩
      rw [Pratt.binary_pow (p:=341117531003194129) (g:=13) (r:=174595277175233213) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert712253404734669341353 : Nat.Prime 712253404734669341353 := by
  let fs : List ℕ := [2,2,2,3,3,29,341117531003194129]
  refine Pratt.certify (p:=712253404734669341353) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=712253404734669341353) (g:=11) (r:=1) 70 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=29 ∨ q=341117531003194129 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=712253404734669341353) (g:=11) (r:=712253404734669341352) 69 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=712253404734669341353) (g:=11) (r:=96263722183170618663) 68 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=712253404734669341353) (g:=11) (r:=380609190935224924174) 65 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert341117531003194129,?_⟩
      rw [Pratt.binary_pow (p:=712253404734669341353) (g:=11) (r:=204637482848417310763) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1321 : Nat.Prime 1321 := by norm_num

set_option maxRecDepth 32768 in
theorem cert2305843009213693951 : Nat.Prime 2305843009213693951 := by
  let fs : List ℕ := [2,3,3,5,5,7,11,13,31,41,61,151,331,1321]
  refine Pratt.certify (p:=2305843009213693951) (g:=37) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=1) 61 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=31 ∨ q=41 ∨ q=61 ∨ q=151 ∨ q=331 ∨ q=1321 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=2305843009213693950) 60 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=1669582390241348315) 60 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=725554454131936870) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=1165310750493918737) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=2266698407988980144) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=1032504562576723207) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=484083891529811867) 57 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert41,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=1562651311446036838) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert61,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=35184372088832) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert151,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=1433721343585656393) 54 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert331,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=185945230422323302) 53 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1321,?_⟩
      rw [Pratt.binary_pow (p:=2305843009213693951) (g:=37) (r:=30210013857155493) 51 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1328165573307087715777 : Nat.Prime 1328165573307087715777 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,2305843009213693951]
  refine Pratt.certify (p:=1328165573307087715777) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1328165573307087715777) (g:=5) (r:=1) 71 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=2305843009213693951 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1328165573307087715777) (g:=5) (r:=1328165573307087715776) 70 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1328165573307087715777) (g:=5) (r:=171466177264528958806) 69 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2305843009213693951,?_⟩
      rw [Pratt.binary_pow (p:=1328165573307087715777) (g:=5) (r:=229589213516672566032) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert229 : Nat.Prime 229 := by norm_num

theorem cert2861 : Nat.Prime 2861 := by norm_num

theorem cert6473 : Nat.Prime 6473 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1097821317841 : Nat.Prime 1097821317841 := by
  let fs : List ℕ := [2,2,2,2,3,5,13,19,2861,6473]
  refine Pratt.certify (p:=1097821317841) (g:=14) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=1) 40 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=19 ∨ q=2861 ∨ q=6473 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=1097821317840) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=557610379962) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=675072940333) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=340313315410) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=950637671697) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2861,?_⟩
      rw [Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=75704065391) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert6473,?_⟩
      rw [Pratt.binary_pow (p:=1097821317841) (g:=14) (r:=470194616120) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert59833457464970183 : Nat.Prime 59833457464970183 := by
  let fs : List ℕ := [2,7,17,229,1097821317841]
  refine Pratt.certify (p:=59833457464970183) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59833457464970183) (g:=5) (r:=1) 56 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=17 ∨ q=229 ∨ q=1097821317841 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=59833457464970183) (g:=5) (r:=59833457464970182) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=59833457464970183) (g:=5) (r:=56337910890200589) 53 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17,?_⟩
      rw [Pratt.binary_pow (p:=59833457464970183) (g:=5) (r:=10929328506344253) 52 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert229,?_⟩
      rw [Pratt.binary_pow (p:=59833457464970183) (g:=5) (r:=17592186044416) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1097821317841,?_⟩
      rw [Pratt.binary_pow (p:=59833457464970183) (g:=5) (r:=25122161300270983) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert5383575168868157185609 : Nat.Prime 5383575168868157185609 := by
  let fs : List ℕ := [2,2,2,3,23,163,59833457464970183]
  refine Pratt.certify (p:=5383575168868157185609) (g:=19) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5383575168868157185609) (g:=19) (r:=1) 73 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=23 ∨ q=163 ∨ q=59833457464970183 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=5383575168868157185609) (g:=19) (r:=5383575168868157185608) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=5383575168868157185609) (g:=19) (r:=2267217070082413287612) 71 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=5383575168868157185609) (g:=19) (r:=3506510131079244650238) 68 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert163,?_⟩
      rw [Pratt.binary_pow (p:=5383575168868157185609) (g:=19) (r:=3069504310326178690849) 65 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert59833457464970183,?_⟩
      rw [Pratt.binary_pow (p:=5383575168868157185609) (g:=19) (r:=2788754840951985905106) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert383 : Nat.Prime 383 := by norm_num

set_option maxRecDepth 32768 in
theorem cert91870409 : Nat.Prime 91870409 := by
  let fs : List ℕ := [2,2,2,7,37,101,439]
  refine Pratt.certify (p:=91870409) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=91870409) (g:=3) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=37 ∨ q=101 ∨ q=439 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=91870409) (g:=3) (r:=91870408) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=91870409) (g:=3) (r:=88890313) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert37,?_⟩
      rw [Pratt.binary_pow (p:=91870409) (g:=3) (r:=80887012) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert101,?_⟩
      rw [Pratt.binary_pow (p:=91870409) (g:=3) (r:=89823755) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert439,?_⟩
      rw [Pratt.binary_pow (p:=91870409) (g:=3) (r:=76312705) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert523 : Nat.Prime 523 := by norm_num

theorem cert131 : Nat.Prime 131 := by norm_num

theorem cert1429 : Nat.Prime 1429 := by norm_num

theorem cert374399 : Nat.Prime 374399 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1002640523 : Nat.Prime 1002640523 := by
  let fs : List ℕ := [2,13,103,374399]
  refine Pratt.certify (p:=1002640523) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1002640523) (g:=2) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=103 ∨ q=374399 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1002640523) (g:=2) (r:=1002640522) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=1002640523) (g:=2) (r:=154171987) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert103,?_⟩
      rw [Pratt.binary_pow (p:=1002640523) (g:=2) (r:=426205513) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert374399,?_⟩
      rw [Pratt.binary_pow (p:=1002640523) (g:=2) (r:=594304286) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert4195047948233 : Nat.Prime 4195047948233 := by
  let fs : List ℕ := [2,2,2,523,1002640523]
  refine Pratt.certify (p:=4195047948233) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4195047948233) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=523 ∨ q=1002640523 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=4195047948233) (g:=3) (r:=4195047948232) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert523,?_⟩
      rw [Pratt.binary_pow (p:=4195047948233) (g:=3) (r:=1114103472891) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1002640523,?_⟩
      rw [Pratt.binary_pow (p:=4195047948233) (g:=3) (r:=1488871177043) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert5609122817914313723820539 : Nat.Prime 5609122817914313723820539 := by
  let fs : List ℕ := [2,19,383,91870409,4195047948233]
  refine Pratt.certify (p:=5609122817914313723820539) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5609122817914313723820539) (g:=6) (r:=1) 83 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=19 ∨ q=383 ∨ q=91870409 ∨ q=4195047948233 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=5609122817914313723820539) (g:=6) (r:=5609122817914313723820538) 82 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=5609122817914313723820539) (g:=6) (r:=5592869821890080580035658) 78 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert383,?_⟩
      rw [Pratt.binary_pow (p:=5609122817914313723820539) (g:=6) (r:=3845677659365211025403811) 74 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert91870409,?_⟩
      rw [Pratt.binary_pow (p:=5609122817914313723820539) (g:=6) (r:=3705136087335139166851055) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4195047948233,?_⟩
      rw [Pratt.binary_pow (p:=5609122817914313723820539) (g:=6) (r:=1716320015176154010133416) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert3673 : Nat.Prime 3673 := by norm_num

theorem cert2677 : Nat.Prime 2677 := by norm_num

set_option maxRecDepth 32768 in
theorem cert193707721 : Nat.Prime 193707721 := by
  let fs : List ℕ := [2,2,2,3,3,3,5,67,2677]
  refine Pratt.certify (p:=193707721) (g:=59) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=193707721) (g:=59) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=67 ∨ q=2677 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=193707721) (g:=59) (r:=193707720) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=193707721) (g:=59) (r:=21410572) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=193707721) (g:=59) (r:=100501928) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert67,?_⟩
      rw [Pratt.binary_pow (p:=193707721) (g:=59) (r:=66794868) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2677,?_⟩
      rw [Pratt.binary_pow (p:=193707721) (g:=59) (r:=163885194) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert2551 : Nat.Prime 2551 := by norm_num

theorem cert8539 : Nat.Prime 8539 := by norm_num

set_option maxRecDepth 32768 in
theorem cert761838257287 : Nat.Prime 761838257287 := by
  let fs : List ℕ := [2,3,3,29,67,2551,8539]
  refine Pratt.certify (p:=761838257287) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=761838257287) (g:=3) (r:=1) 40 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=29 ∨ q=67 ∨ q=2551 ∨ q=8539 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=761838257287) (g:=3) (r:=761838257286) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=761838257287) (g:=3) (r:=117431938835) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=761838257287) (g:=3) (r:=165427668523) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert67,?_⟩
      rw [Pratt.binary_pow (p:=761838257287) (g:=3) (r:=356659771753) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2551,?_⟩
      rw [Pratt.binary_pow (p:=761838257287) (g:=3) (r:=606727432103) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert8539,?_⟩
      rw [Pratt.binary_pow (p:=761838257287) (g:=3) (r:=640168619105) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert26017878137370310304681809 : Nat.Prime 26017878137370310304681809 := by
  let fs : List ℕ := [2,2,2,2,3,3673,193707721,761838257287]
  refine Pratt.certify (p:=26017878137370310304681809) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=26017878137370310304681809) (g:=7) (r:=1) 85 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=3673 ∨ q=193707721 ∨ q=761838257287 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=26017878137370310304681809) (g:=7) (r:=26017878137370310304681808) 84 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=26017878137370310304681809) (g:=7) (r:=25387019161376906286540702) 83 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3673,?_⟩
      rw [Pratt.binary_pow (p:=26017878137370310304681809) (g:=7) (r:=7971511135592419330098128) 73 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert193707721,?_⟩
      rw [Pratt.binary_pow (p:=26017878137370310304681809) (g:=7) (r:=11499625492783131486581732) 57 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert761838257287,?_⟩
      rw [Pratt.binary_pow (p:=26017878137370310304681809) (g:=7) (r:=25438578122895269406678331) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert139 : Nat.Prime 139 := by norm_num

theorem cert28571 : Nat.Prime 28571 := by norm_num

theorem cert4285651 : Nat.Prime 4285651 := by norm_num

theorem cert22247 : Nat.Prime 22247 := by norm_num

theorem cert1973 : Nat.Prime 1973 := by norm_num

set_option maxRecDepth 32768 in
theorem cert168513931 : Nat.Prime 168513931 := by
  let fs : List ℕ := [2,3,3,5,13,73,1973]
  refine Pratt.certify (p:=168513931) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=168513931) (g:=2) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=73 ∨ q=1973 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=168513931) (g:=2) (r:=168513930) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=168513931) (g:=2) (r:=132991834) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=168513931) (g:=2) (r:=163945916) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=168513931) (g:=2) (r:=89458085) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=168513931) (g:=2) (r:=12487078) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1973,?_⟩
      rw [Pratt.binary_pow (p:=168513931) (g:=2) (r:=49558790) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert19254501516307153 : Nat.Prime 19254501516307153 := by
  let fs : List ℕ := [2,2,2,2,3,107,22247,168513931]
  refine Pratt.certify (p:=19254501516307153) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=19254501516307153) (g:=5) (r:=1) 55 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=107 ∨ q=22247 ∨ q=168513931 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=19254501516307153) (g:=5) (r:=19254501516307152) 54 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=19254501516307153) (g:=5) (r:=15503099536339238) 53 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert107,?_⟩
      rw [Pratt.binary_pow (p:=19254501516307153) (g:=5) (r:=16206589411998154) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert22247,?_⟩
      rw [Pratt.binary_pow (p:=19254501516307153) (g:=5) (r:=452088678000174) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert168513931,?_⟩
      rw [Pratt.binary_pow (p:=19254501516307153) (g:=5) (r:=5176842767407302) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert123876132205208335762278423601 : Nat.Prime 123876132205208335762278423601 := by
  let fs : List ℕ := [2,2,2,2,3,3,3,5,5,139,4285651,19254501516307153]
  refine Pratt.certify (p:=123876132205208335762278423601) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=123876132205208335762278423601) (g:=7) (r:=1) 97 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=139 ∨ q=4285651 ∨ q=19254501516307153 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=123876132205208335762278423601) (g:=7) (r:=123876132205208335762278423600) 96 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=123876132205208335762278423601) (g:=7) (r:=47186138982446715061195803128) 96 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=123876132205208335762278423601) (g:=7) (r:=731050033196640401601996748) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert139,?_⟩
      rw [Pratt.binary_pow (p:=123876132205208335762278423601) (g:=7) (r:=49296410032834371897586384392) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4285651,?_⟩
      rw [Pratt.binary_pow (p:=123876132205208335762278423601) (g:=7) (r:=25377446536671608243730398279) 75 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19254501516307153,?_⟩
      rw [Pratt.binary_pow (p:=123876132205208335762278423601) (g:=7) (r:=59864426755151977641623297150) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert94145860475958335179331601936761 : Nat.Prime 94145860475958335179331601936761 := by
  let fs : List ℕ := [2,2,2,5,19,123876132205208335762278423601]
  refine Pratt.certify (p:=94145860475958335179331601936761) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=94145860475958335179331601936761) (g:=3) (r:=1) 107 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=19 ∨ q=123876132205208335762278423601 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=94145860475958335179331601936761) (g:=3) (r:=94145860475958335179331601936760) 106 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=94145860475958335179331601936761) (g:=3) (r:=15797937694124863188227826663971) 104 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=94145860475958335179331601936761) (g:=3) (r:=84861748460853835683372862176760) 102 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert123876132205208335762278423601,?_⟩
      rw [Pratt.binary_pow (p:=94145860475958335179331601936761) (g:=3) (r:=27506121846070755714010644513058) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert4523 : Nat.Prime 4523 := by norm_num

set_option maxRecDepth 32768 in
theorem cert852133201 : Nat.Prime 852133201 := by
  let fs : List ℕ := [2,2,2,2,3,5,5,157,4523]
  refine Pratt.certify (p:=852133201) (g:=17) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=852133201) (g:=17) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=157 ∨ q=4523 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=852133201) (g:=17) (r:=852133200) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=852133201) (g:=17) (r:=382258210) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=852133201) (g:=17) (r:=397488225) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert157,?_⟩
      rw [Pratt.binary_pow (p:=852133201) (g:=17) (r:=606045187) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4523,?_⟩
      rw [Pratt.binary_pow (p:=852133201) (g:=17) (r:=669717376) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert5688127 : Nat.Prime 5688127 := by norm_num

set_option maxRecDepth 32768 in
theorem cert193396319 : Nat.Prime 193396319 := by
  let fs : List ℕ := [2,17,5688127]
  refine Pratt.certify (p:=193396319) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=193396319) (g:=7) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=17 ∨ q=5688127 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=193396319) (g:=7) (r:=193396318) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17,?_⟩
      rw [Pratt.binary_pow (p:=193396319) (g:=7) (r:=173435646) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5688127,?_⟩
      rw [Pratt.binary_pow (p:=193396319) (g:=7) (r:=182778750) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert60726444167 : Nat.Prime 60726444167 := by
  let fs : List ℕ := [2,157,193396319]
  refine Pratt.certify (p:=60726444167) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=60726444167) (g:=5) (r:=1) 36 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=157 ∨ q=193396319 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=60726444167) (g:=5) (r:=60726444166) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert157,?_⟩
      rw [Pratt.binary_pow (p:=60726444167) (g:=5) (r:=12871265540) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert193396319,?_⟩
      rw [Pratt.binary_pow (p:=60726444167) (g:=5) (r:=10654596257) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert5431 : Nat.Prime 5431 := by norm_num

theorem cert3911 : Nat.Prime 3911 := by norm_num

theorem cert242483 : Nat.Prime 242483 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1654058017289 : Nat.Prime 1654058017289 := by
  let fs : List ℕ := [2,2,2,157,5431,242483]
  refine Pratt.certify (p:=1654058017289) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1654058017289) (g:=3) (r:=1) 41 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=157 ∨ q=5431 ∨ q=242483 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1654058017289) (g:=3) (r:=1654058017288) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert157,?_⟩
      rw [Pratt.binary_pow (p:=1654058017289) (g:=3) (r:=700419334764) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5431,?_⟩
      rw [Pratt.binary_pow (p:=1654058017289) (g:=3) (r:=171413962763) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert242483,?_⟩
      rw [Pratt.binary_pow (p:=1654058017289) (g:=3) (r:=784790737593) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert59401245014394359166868016105394923 : Nat.Prime 59401245014394359166868016105394923 := by
  let fs : List ℕ := [2,347,852133201,60726444167,1654058017289]
  refine Pratt.certify (p:=59401245014394359166868016105394923) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59401245014394359166868016105394923) (g:=5) (r:=1) 116 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=347 ∨ q=852133201 ∨ q=60726444167 ∨ q=1654058017289 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=59401245014394359166868016105394923) (g:=5) (r:=59401245014394359166868016105394922) 115 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert347,?_⟩
      rw [Pratt.binary_pow (p:=59401245014394359166868016105394923) (g:=5) (r:=7052485482385211649032317784101820) 108 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert852133201,?_⟩
      rw [Pratt.binary_pow (p:=59401245014394359166868016105394923) (g:=5) (r:=56139046012135049750314203811531276) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert60726444167,?_⟩
      rw [Pratt.binary_pow (p:=59401245014394359166868016105394923) (g:=5) (r:=42286960448011226600830812177012141) 80 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1654058017289,?_⟩
      rw [Pratt.binary_pow (p:=59401245014394359166868016105394923) (g:=5) (r:=52484758584938664283083103981740084) 75 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert127 : Nat.Prime 127 := by norm_num

theorem cert337 : Nat.Prime 337 := by norm_num

theorem cert5419 : Nat.Prime 5419 := by norm_num

theorem cert92737 : Nat.Prime 92737 := by norm_num

theorem cert1289 : Nat.Prime 1289 := by norm_num

theorem cert649657 : Nat.Prime 649657 := by norm_num

theorem cert174763 : Nat.Prime 174763 := by norm_num

theorem cert699053 : Nat.Prime 699053 := by norm_num

set_option maxRecDepth 32768 in
theorem cert77158673929 : Nat.Prime 77158673929 := by
  let fs : List ℕ := [2,2,2,3,3,3,7,73,699053]
  refine Pratt.certify (p:=77158673929) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=77158673929) (g:=11) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=73 ∨ q=699053 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=77158673928) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=2097151) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=8589930496) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=73884964140) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert699053,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=43682531219) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  let fs : List ℕ := [2,3,3,7,7,19,43,73,127,337,5419,92737,649657,77158673929]
  refine Pratt.certify (p:=56713727820156410577229101238628035243) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=1) 126 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=43 ∨ q=73 ∨ q=127 ∨ q=337 ∨ q=5419 ∨ q=92737 ∨ q=649657 ∨ q=77158673929 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=56713727820156410577229101238628035242) 125 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=13898838222708156118891936879880683890) 124 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=22413134788282663057132454040641006030) 123 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=21686871186406268342679139743340261140) 122 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert43,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=48481389567981860097400250027525513468) 120 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=54360113558161921598803107142848346327) 120 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert127,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=1024) 119 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert337,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=16262741045374821133307621766389701814) 118 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5419,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=47545762000174170391976693409797500763) 114 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert92737,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=25499935037649012188329682365827475352) 109 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert649657,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=31216958263131545345602498431503910922) 107 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert77158673929,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=4890363098866336102523420127418625199) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert499 : Nat.Prime 499 := by norm_num

theorem cert2657 : Nat.Prime 2657 := by norm_num

theorem cert155377 : Nat.Prime 155377 := by norm_num

theorem cert2711 : Nat.Prime 2711 := by norm_num

theorem cert623531 : Nat.Prime 623531 := by norm_num

theorem cert1247063 : Nat.Prime 1247063 := by norm_num

set_option maxRecDepth 32768 in
theorem cert13455809771 : Nat.Prime 13455809771 := by
  let fs : List ℕ := [2,5,13,83,1247063]
  refine Pratt.certify (p:=13455809771) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13455809771) (g:=6) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=13 ∨ q=83 ∨ q=1247063 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=13455809770) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=1965912534) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=3658939577) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert83,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=1932386723) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1247063,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=2765812487) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert4049 : Nat.Prime 4049 := by norm_num

theorem cert8963 : Nat.Prime 8963 := by norm_num

set_option maxRecDepth 32768 in
theorem cert19628971 : Nat.Prime 19628971 := by
  let fs : List ℕ := [2,3,5,73,8963]
  refine Pratt.certify (p:=19628971) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=19628971) (g:=2) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=73 ∨ q=8963 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=19628970) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=18267651) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=2329197) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=7078272) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert8963,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=1598816) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert2812085643403 : Nat.Prime 2812085643403 := by
  let fs : List ℕ := [2,3,3,3,7,379,19628971]
  refine Pratt.certify (p:=2812085643403) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=379 ∨ q=19628971 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=2812085643402) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=1861256251728) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=2411702389629) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert379,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=1756790367693) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19628971,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=2629013928282) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert11248342573613 : Nat.Prime 11248342573613 := by
  let fs : List ℕ := [2,2,2812085643403]
  refine Pratt.certify (p:=11248342573613) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=11248342573613) (g:=2) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=2812085643403 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=11248342573613) (g:=2) (r:=11248342573612) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2812085643403,?_⟩
      rw [Pratt.binary_pow (p:=11248342573613) (g:=2) (r:=16) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  let fs : List ℕ := [2,2,2,5,83,383,4049,11248342573613]
  refine Pratt.certify (p:=57912614113275649087721) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=1) 76 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=83 ∨ q=383 ∨ q=4049 ∨ q=11248342573613 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=57912614113275649087720) 75 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=2789656255697642251826) 74 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert83,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=2048) 70 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert383,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=13840262541632795827357) 68 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4049,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=49137993049991644527724) 64 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11248342573613,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=12190088266157509011350) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 := by
  let fs : List ℕ := [2,167,499,1163,2657,155377,13455809771,57912614113275649087721]
  refine Pratt.certify (p:=62357403192785191176690552862561408838653121833643) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=1) 166 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=167 ∨ q=499 ∨ q=1163 ∨ q=2657 ∨ q=155377 ∨ q=13455809771 ∨ q=57912614113275649087721 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=62357403192785191176690552862561408838653121833642) 165 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert167,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=4722366482869645213696) 159 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert499,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=5654690063819526687114185670138774069384207763612) 157 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1163,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=52975413414649427173654278002932500914073322812877) 156 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2657,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=19479191169619287166628604435995117003532175761136) 155 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert155377,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=25099234347126700213636254703795719764041584271199) 149 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13455809771,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=19230407800519824566556629448312403520362982478802) 132 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert57912614113275649087721,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=13225062437438194656646142161181233982784987732573) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel

end OMA.FermatCertificates

/- Restrictions on the index of a Fermat prime dividing the binary source. -/

namespace OMA.FermatPeriods
open OMA.FermatRoot OMA.FermatCertificates

private theorem root_divides {p d : ℕ} (pos : 1 ≤ p)
    (h : (2 : ZMod p)^d = ((p-1 : ℕ) : ZMod p)) : p ∣ 2^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h]
  calc
    ((p-1 : ℕ) : ZMod p) + 1 = ((p-1+1 : ℕ) : ZMod p) := by simp only [Nat.cast_add, Nat.cast_one]
    _ = 0 := by rw [Nat.sub_add_cancel pos, ZMod.natCast_self]

private def Obstruction (m : ℕ) : Prop :=
  ∃ d : ℕ, 2^m % d = 1 ∧ ∀ P : Finset ℕ, ResidueForest d P → False

private theorem blocked5 : Obstruction 5 := by
  refine ⟨31, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 715827883 from ⟨cert715827883, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 59 from ⟨cert59, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked6 : Obstruction 6 := by
  refine ⟨9, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 19 from ⟨cert19, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked7 : Obstruction 7 := by
  refine ⟨127, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 56713727820156410577229101238628035243 from ⟨cert56713727820156410577229101238628035243, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 4051 from ⟨cert4051, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 1013 from ⟨cert1013, by decide, by decide⟩) (by decide +kernel)
  exact f.square h2 (show Ordinary 13 from ⟨cert13, by decide, by decide⟩) (by decide +kernel)

private theorem blocked8 : Obstruction 8 := by
  refine ⟨51, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 6529 from ⟨cert6529, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked9 : Obstruction 9 := by
  refine ⟨511, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 3191707 from ⟨cert3191707, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 61379 from ⟨cert61379, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked11 : Obstruction 11 := by
  refine ⟨89, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 179 from ⟨cert179, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked17 : Obstruction 17 := by
  refine ⟨131071, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 2883563 from ⟨cert2883563, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=2883563) (g:=2) (e:=131071) (r:=2883562) 17 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 173 from ⟨cert173, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 29 from ⟨cert29, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h2 (by decide)

private theorem blocked23 : Obstruction 23 := by
  refine ⟨47, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 165768537521 from ⟨cert165768537521, by decide, by decide⟩) (by decide +kernel)
  exact f.square h0 (show Ordinary 7 from ⟨cert7, by decide, by decide⟩) (by decide +kernel)

private theorem blocked29 : Obstruction 29 := by
  refine ⟨1103, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 227219 from ⟨cert227219, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked37 : Obstruction 37 := by
  refine ⟨223, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 219256122131 from ⟨cert219256122131, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 2030149279 from ⟨cert2030149279, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked41 : Obstruction 41 := by
  refine ⟨13367, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 22388317722241 from ⟨cert22388317722241, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=22388317722241) (g:=2) (e:=13367) (r:=22388317722240) 14 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 2459 from ⟨cert2459, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked43 : Obstruction 43 := by
  refine ⟨431, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1807447391779 from ⟨cert1807447391779, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked47 : Obstruction 47 := by
  refine ⟨13264529, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 26529059 from ⟨cert26529059, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=26529059) (g:=2) (e:=13264529) (r:=26529058) 24 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked52 : Obstruction 52 := by
  refine ⟨785, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 25121 from ⟨cert25121, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 79 from ⟨cert79, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked53 : Obstruction 53 := by
  refine ⟨6361, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 7442371 from ⟨cert7442371, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=7442371) (g:=2) (e:=6361) (r:=7442370) 13 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 2029 from ⟨cert2029, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked57 : Obstruction 57 := by
  refine ⟨1212847, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 29108329 from ⟨cert29108329, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=29108329) (g:=2) (e:=1212847) (r:=29108328) 21 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked59 : Obstruction 59 := by
  refine ⟨3203431780337, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 980250124783123 from ⟨cert980250124783123, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=980250124783123) (g:=2) (e:=3203431780337) (r:=980250124783122) 42 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 108965109469 from ⟨cert108965109469, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked61 : Obstruction 61 := by
  refine ⟨2305843009213693951, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1328165573307087715777 from ⟨cert1328165573307087715777, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=1328165573307087715777) (g:=2) (e:=2305843009213693951) (r:=1328165573307087715776) 61 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 3723047 from ⟨cert3723047, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 89 from ⟨cert89, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h2 (by decide)

private theorem blocked67 : Obstruction 67 := by
  refine ⟨147573952589676412927, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 26017878137370310304681809 from ⟨cert26017878137370310304681809, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=26017878137370310304681809) (g:=2) (e:=147573952589676412927) (r:=26017878137370310304681808) 67 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked71 : Obstruction 71 := by
  refine ⟨48639942238007, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 389119537904057 from ⟨cert389119537904057, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=389119537904057) (g:=2) (e:=48639942238007) (r:=389119537904056) 46 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 347 from ⟨cert347, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 29 from ⟨cert29, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h2 (by decide)

private theorem blocked73 : Obstruction 73 := by
  refine ⟨439, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 5612260289 from ⟨cert5612260289, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked76 : Obstruction 76 := by
  refine ⟨1371, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 65721651425737 from ⟨cert65721651425737, by decide, by decide⟩) (by decide +kernel)
  exact f.square h0 (show Ordinary 7 from ⟨cert7, by decide, by decide⟩) (by decide +kernel)

private theorem blocked79 : Obstruction 79 := by
  refine ⟨1113491139767, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 576788410399307 from ⟨cert576788410399307, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=576788410399307) (g:=2) (e:=1113491139767) (r:=576788410399306) 41 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 89 from ⟨cert89, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked83 : Obstruction 83 := by
  refine ⟨167, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 62357403192785191176690552862561408838653121833643 from ⟨cert62357403192785191176690552862561408838653121833643, by decide, by decide⟩) (by decide +kernel)
  exact f.square h0 (show Ordinary 11 from ⟨cert11, by decide, by decide⟩) (by decide +kernel)

private theorem blocked97 : Obstruction 97 := by
  refine ⟨11447, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 431322961 from ⟨cert431322961, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=431322961) (g:=2) (e:=11447) (r:=431322960) 14 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 193 from ⟨cert193, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 97 from ⟨cert97, by decide, by decide⟩) (by decide +kernel)
  exact f.square h2 (show Ordinary 7 from ⟨cert7, by decide, by decide⟩) (by decide +kernel)

private theorem blocked101 : Obstruction 101 := by
  refine ⟨341117531003194129, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 712253404734669341353 from ⟨cert712253404734669341353, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=712253404734669341353) (g:=2) (e:=341117531003194129) (r:=712253404734669341352) 59 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 11995029437399 from ⟨cert11995029437399, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked103 : Obstruction 103 := by
  refine ⟨2550183799, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 22155996845713 from ⟨cert22155996845713, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=22155996845713) (g:=2) (e:=2550183799) (r:=22155996845712) 32 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 257627870299 from ⟨cert257627870299, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked113 : Obstruction 113 := by
  refine ⟨3391, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 120848459 from ⟨cert120848459, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked131 : Obstruction 131 := by
  refine ⟨263, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1579 from ⟨cert1579, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked139 : Obstruction 139 := by
  refine ⟨123876132205208335762278423601, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 94145860475958335179331601936761 from ⟨cert94145860475958335179331601936761, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=94145860475958335179331601936761) (g:=2) (e:=123876132205208335762278423601) (r:=94145860475958335179331601936760) 97 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 907 from ⟨cert907, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 227 from ⟨cert227, by decide, by decide⟩) (by decide +kernel)
  have h3 := f.child h2 (show Ordinary 19 from ⟨cert19, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h3 (by decide)

private theorem blocked151 : Obstruction 151 := by
  refine ⟨55871, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 446969 from ⟨cert446969, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=446969) (g:=2) (e:=55871) (r:=446968) 16 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked157 : Obstruction 157 := by
  refine ⟨85592572066850661623729129834863, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 59401245014394359166868016105394923 from ⟨cert59401245014394359166868016105394923, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=59401245014394359166868016105394923) (g:=2) (e:=85592572066850661623729129834863) (r:=59401245014394359166868016105394922) 107 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 594119 from ⟨cert594119, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked163 : Obstruction 163 := by
  refine ⟨105826244207, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1481567418899 from ⟨cert1481567418899, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=1481567418899) (g:=2) (e:=105826244207) (r:=1481567418898) 37 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked173 : Obstruction 173 := by
  refine ⟨730753, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 77459819 from ⟨cert77459819, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=77459819) (g:=2) (e:=730753) (r:=77459818) 20 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked178 : Obstruction 178 := by
  refine ⟨179, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 58745093521 from ⟨cert58745093521, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 359 from ⟨cert359, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked179 : Obstruction 179 := by
  refine ⟨359, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1110671633637523 from ⟨cert1110671633637523, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 19 from ⟨cert19, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked181 : Obstruction 181 := by
  refine ⟨50573708113, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 809179329809 from ⟨cert809179329809, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=809179329809) (g:=2) (e:=50573708113) (r:=809179329808) 36 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked191 : Obstruction 191 := by
  refine ⟨383, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 5609122817914313723820539 from ⟨cert5609122817914313723820539, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked193 : Obstruction 193 := by
  refine ⟨13821503, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1852081403 from ⟨cert1852081403, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=1852081403) (g:=2) (e:=13821503) (r:=1852081402) 24 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 29 from ⟨cert29, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked211 : Obstruction 211 := by
  refine ⟨15193, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 54937889 from ⟨cert54937889, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=54937889) (g:=2) (e:=15193) (r:=54937888) 14 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked214 : Obstruction 214 := by
  refine ⟨643, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1081756861144651 from ⟨cert1081756861144651, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 40128853 from ⟨cert40128853, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 89 from ⟨cert89, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h2 (by decide)

private theorem blocked223 : Obstruction 223 := by
  refine ⟨5274546007764881, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 94941828139767859 from ⟨cert94941828139767859, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=94941828139767859) (g:=2) (e:=5274546007764881) (r:=94941828139767858) 53 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked229 : Obstruction 229 := by
  refine ⟨59833457464970183, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 5383575168868157185609 from ⟨cert5383575168868157185609, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=5383575168868157185609) (g:=2) (e:=59833457464970183) (r:=5383575168868157185608) 56 (by decide +kernel) (by decide +kernel)))
  exact f.avoid h0 (by decide)

private theorem blocked233 : Obstruction 233 := by
  refine ⟨622577, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 5614399387 from ⟨cert5614399387, by decide, by decide⟩) (root_divides (by decide) (Pratt.binary_pow (p:=5614399387) (g:=2) (e:=622577) (r:=5614399386) 20 (by decide +kernel) (by decide +kernel)))
  have h1 := f.child h0 (show Ordinary 1879 from ⟨cert1879, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked239 : Obstruction 239 := by
  refine ⟨479, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 38321 from ⟨cert38321, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 2129 from ⟨cert2129, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked274 : Obstruction 274 := by
  refine ⟨1097, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1237417 from ⟨cert1237417, by decide, by decide⟩) (by decide +kernel)
  exact f.square h0 (show Ordinary 13 from ⟨cert13, by decide, by decide⟩) (by decide +kernel)

private theorem blocked298 : Obstruction 298 := by
  refine ⟨1193, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 6132176836553 from ⟨cert6132176836553, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 1319 from ⟨cert1319, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked359 : Obstruction 359 := by
  refine ⟨719, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 3138112889 from ⟨cert3138112889, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked411 : Obstruction 411 := by
  refine ⟨823, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 13615553872073 from ⟨cert13615553872073, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 170351999 from ⟨cert170351999, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked431 : Obstruction 431 := by
  refine ⟨863, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 535070645969 from ⟨cert535070645969, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked443 : Obstruction 443 := by
  refine ⟨887, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 5323 from ⟨cert5323, by decide, by decide⟩) (by decide +kernel)
  exact f.square h0 (show Ordinary 11 from ⟨cert11, by decide, by decide⟩) (by decide +kernel)

private theorem blocked491 : Obstruction 491 := by
  refine ⟨983, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 880060241 from ⟨cert880060241, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 97 from ⟨cert97, by decide, by decide⟩) (by decide +kernel)
  exact f.square h1 (show Ordinary 7 from ⟨cert7, by decide, by decide⟩) (by decide +kernel)

private theorem blocked508 : Obstruction 508 := by
  refine ⟨509, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 1019 from ⟨cert1019, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked562 : Obstruction 562 := by
  refine ⟨563, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 522114085011580241 from ⟨cert522114085011580241, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 37 from ⟨cert37, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 19 from ⟨cert19, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h2 (by decide)

private theorem blocked586 : Obstruction 586 := by
  refine ⟨587, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 13119770765051463547 from ⟨cert13119770765051463547, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 19 from ⟨cert19, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked659 : Obstruction 659 := by
  refine ⟨1319, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 11142913 from ⟨cert11142913, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 5571457 from ⟨cert5571457, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 33563 from ⟨cert33563, by decide, by decide⟩) (by decide +kernel)
  have h3 := f.child h2 (show Ordinary 2797 from ⟨cert2797, by decide, by decide⟩) (by decide +kernel)
  have h4 := f.child h3 (show Ordinary 1399 from ⟨cert1399, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h4 (by decide)

private theorem blocked683 : Obstruction 683 := by
  refine ⟨1367, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 688969 from ⟨cert688969, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked719 : Obstruction 719 := by
  refine ⟨1439, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 448969 from ⟨cert448969, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked743 : Obstruction 743 := by
  refine ⟨1487, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 321193 from ⟨cert321193, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 3917 from ⟨cert3917, by decide, by decide⟩) (by decide +kernel)
  have h2 := f.child h1 (show Ordinary 653 from ⟨cert653, by decide, by decide⟩) (by decide +kernel)
  have h3 := f.child h2 (show Ordinary 109 from ⟨cert109, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h3 (by decide)

private theorem blocked796 : Obstruction 796 := by
  refine ⟨797, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 875107 from ⟨cert875107, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 16829 from ⟨cert16829, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked1108 : Obstruction 1108 := by
  refine ⟨1109, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 4498094107721 from ⟨cert4498094107721, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 599 from ⟨cert599, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private theorem blocked1228 : Obstruction 1228 := by
  refine ⟨1229, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 2459 from ⟨cert2459, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked1282 : Obstruction 1282 := by
  refine ⟨1283, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 7699 from ⟨cert7699, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked1306 : Obstruction 1306 := by
  refine ⟨1307, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 505997209 from ⟨cert505997209, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h0 (by decide)

private theorem blocked1492 : Obstruction 1492 := by
  refine ⟨1493, by decide +kernel, ?_⟩
  intro P f
  have h0 := f.root (show Ordinary 14084963 from ⟨cert14084963, by decide, by decide⟩) (by decide +kernel)
  have h1 := f.child h0 (show Ordinary 391249 from ⟨cert391249, by decide, by decide⟩) (by decide +kernel)
  exact f.avoid h1 (by decide)

private def group0 : List ℕ := [5,6,7,8,9,11,17,23,29,37]
private theorem checked0 {m : ℕ} (h : m ∈ group0) : Obstruction m := by
  simp only [group0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked5
  · exact blocked6
  · exact blocked7
  · exact blocked8
  · exact blocked9
  · exact blocked11
  · exact blocked17
  · exact blocked23
  · exact blocked29
  · exact blocked37

private def group1 : List ℕ := [41,43,47,52,53,57,59,61,67,71]
private theorem checked1 {m : ℕ} (h : m ∈ group1) : Obstruction m := by
  simp only [group1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked41
  · exact blocked43
  · exact blocked47
  · exact blocked52
  · exact blocked53
  · exact blocked57
  · exact blocked59
  · exact blocked61
  · exact blocked67
  · exact blocked71

private def group2 : List ℕ := [73,76,79,83,97,101,103,113,131,139]
private theorem checked2 {m : ℕ} (h : m ∈ group2) : Obstruction m := by
  simp only [group2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked73
  · exact blocked76
  · exact blocked79
  · exact blocked83
  · exact blocked97
  · exact blocked101
  · exact blocked103
  · exact blocked113
  · exact blocked131
  · exact blocked139

private def group3 : List ℕ := [151,157,163,173,178,179,181,191,193,211]
private theorem checked3 {m : ℕ} (h : m ∈ group3) : Obstruction m := by
  simp only [group3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked151
  · exact blocked157
  · exact blocked163
  · exact blocked173
  · exact blocked178
  · exact blocked179
  · exact blocked181
  · exact blocked191
  · exact blocked193
  · exact blocked211

private def group4 : List ℕ := [214,223,229,233,239,274,298,359,411,431]
private theorem checked4 {m : ℕ} (h : m ∈ group4) : Obstruction m := by
  simp only [group4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked214
  · exact blocked223
  · exact blocked229
  · exact blocked233
  · exact blocked239
  · exact blocked274
  · exact blocked298
  · exact blocked359
  · exact blocked411
  · exact blocked431

private def group5 : List ℕ := [443,491,508,562,586,659,683,719,743,796]
private theorem checked5 {m : ℕ} (h : m ∈ group5) : Obstruction m := by
  simp only [group5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked443
  · exact blocked491
  · exact blocked508
  · exact blocked562
  · exact blocked586
  · exact blocked659
  · exact blocked683
  · exact blocked719
  · exact blocked743
  · exact blocked796

private def group6 : List ℕ := [1108,1228,1282,1306,1492]
private theorem checked6 {m : ℕ} (h : m ∈ group6) : Obstruction m := by
  simp only [group6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact blocked1108
  · exact blocked1228
  · exact blocked1282
  · exact blocked1306
  · exact blocked1492

def forbiddenPeriods : List ℕ := group0 ++ (group1 ++ (group2 ++ (group3 ++ (group4 ++ (group5 ++ (group6))))))

theorem exclude_periods {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) (hs : 0 < s)
    (hmod : padicValNat 2 n % 2^(s+1) = 2^s) (hF : (2^(2^s)+1).Prime) :
    ∀ m ∈ forbiddenPeriods, ¬m ∣ s := by
  intro m mem
  have obs : Obstruction m := by
    simp only [forbiddenPeriods, List.mem_append] at mem
    rcases mem with h | h | h | h | h | h | h
    · exact checked0 h
    · exact checked1 h
    · exact checked2 h
    · exact checked3 h
    · exact checked4 h
    · exact checked5 h
    · exact checked6 h
  obtain ⟨d, hz, bad⟩ := obs
  exact excludes hn hS he hs hmod hF hz bad

end OMA.FermatPeriods

/- A uniform gap in the indices of a Fermat prime in the binary source. Factor data: https://www.fermatsearch.org/factors/faclist.php . -/

namespace OMA.FermatPeriods
open OMA.FermatCertificates

private theorem proper_factor {s r z : ℕ} (one : 1 < r) (small : r < 2^z)
    (bound : z ≤ 2^s) (h : (2 : ZMod r)^(2^s) = ((r-1 : ℕ) : ZMod r)) :
    ¬(2^(2^s)+1).Prime := by
  have div : r ∣ 2^(2^s)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [h]
    calc
      ((r-1 : ℕ) : ZMod r) + 1 = ((r-1+1 : ℕ) : ZMod r) := by simp only [Nat.cast_add, Nat.cast_one]
      _ = 0 := by rw [Nat.sub_add_cancel one.le, ZMod.natCast_self]
  have smaller := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) bound)
  intro prime
  rcases (Nat.dvd_prime prime).mp div with hx | hx <;> omega

private theorem composite13 : ¬(2^(2^13)+1).Prime := by
  exact proper_factor (r := 2710954639361) (z := 42) (by decide) (by decide +kernel)
    (by decide +kernel) (Pratt.binary_pow (p := 2710954639361) (g := 2) (e := 2^13) (r := 2710954639360) 14
      (by decide +kernel) (by decide +kernel))

private theorem composite19 : ¬(2^(2^19)+1).Prime := by
  exact proper_factor (r := 70525124609) (z := 37) (by decide) (by decide +kernel)
    (by decide +kernel) (Pratt.binary_pow (p := 70525124609) (g := 2) (e := 2^19) (r := 70525124608) 20
      (by decide +kernel) (by decide +kernel))

private theorem composite26 : ¬(2^(2^26)+1).Prime := by
  exact proper_factor (r := 76861124116481) (z := 47) (by decide) (by decide +kernel)
    (by decide +kernel) (Pratt.binary_pow (p := 76861124116481) (g := 2) (e := 2^26) (r := 76861124116480) 27
      (by decide +kernel) (by decide +kernel))

private theorem composite31 : ¬(2^(2^31)+1).Prime := by
  exact proper_factor (r := 46931635677864055013377) (z := 76) (by decide) (by decide +kernel)
    (by decide +kernel) (Pratt.binary_pow (p := 46931635677864055013377) (g := 2) (e := 2^31) (r := 46931635677864055013376) 32
      (by decide +kernel) (by decide +kernel))

private theorem composite38 : ¬(2^(2^38)+1).Prime := by
  exact proper_factor (r := 6597069766657) (z := 43) (by decide) (by decide +kernel)
    (by decide +kernel) (Pratt.binary_pow (p := 6597069766657) (g := 2) (e := 2^38) (r := 6597069766656) 39
      (by decide +kernel) (by decide +kernel))

private theorem composite39 : ¬(2^(2^39)+1).Prime := by
  exact proper_factor (r := 46179488366593) (z := 46) (by decide) (by decide +kernel)
    (by decide +kernel) (Pratt.binary_pow (p := 46179488366593) (g := 2) (e := 2^39) (r := 46179488366592) 40
      (by decide +kernel) (by decide +kernel))

private theorem composite62 : ¬(2^(2^62)+1).Prime := by
  exact proper_factor (r := 12857380619375557476353) (z := 74) (by decide) (by decide +kernel)
    (by decide +kernel) (Pratt.binary_pow (p := 12857380619375557476353) (g := 2) (e := 2^62) (r := 12857380619375557476352) 63
      (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3500000 in
theorem index_gap {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2)
    (hmod : padicValNat 2 n % 2^(s+1) = 2^s) (hF : (2^(2^s)+1).Prime) :
    s ≤ 4 ∨ 89 ≤ s := by
  by_contra! outside
  have table : ∀ v : Fin 89, 5 ≤ v.val →
      (∃ m ∈ forbiddenPeriods, m ∣ v.val) ∨ v.val ∈ ([13,19,26,31,38,39,62] : List ℕ) := by
    decide +kernel
  rcases table ⟨s, by omega⟩ (by change 5 ≤ s; omega) with ⟨m, mem, dv⟩ | comp
  · exact (exclude_periods hn hS he (by omega) hmod hF m mem) dv
  · change s ∈ ([13,19,26,31,38,39,62] : List ℕ) at comp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at comp
    rcases comp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact composite13 hF
    · exact composite19 hF
    · exact composite26 hF
    · exact composite31 hF
    · exact composite38 hF
    · exact composite39 hF
    · exact composite62 hF

end OMA.FermatPeriods


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n s hn hS he hs exactIndex fermat
  refine ⟨OMA.FermatPeriods.index_gap hn hS he exactIndex fermat, ?_, ?_, ?_⟩
  · change ∀ m ∈ OMA.FermatPeriods.forbiddenPeriods, ¬m ∣ s
    exact OMA.FermatPeriods.exclude_periods hn hS he hs exactIndex fermat
  · intro q prime ne res
    exact OMA.FermatRoot.quadratic_sieve hn hS he hs exactIndex fermat ⟨prime,by omega,ne⟩ res
  · intro q prime res
    exact OMA.FermatRoot.nineteen_sieve hn hS he hs exactIndex fermat prime res
