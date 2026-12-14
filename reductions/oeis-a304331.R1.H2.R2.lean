import OMAReductions.R_oeis_a304331_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp

-- Reduction oeis-a304331.R1.H2.R2 of step oeis-a304331.R1.H2
-- Credit: @zainhash

/-!
# Prime-square covers of a Fibonacci prefix

In a least exception, the primes whose squares hit two or more indices form a
finite set P. Each divides a nonzero Fibonacci difference. The uncovered
indices must use distinct new primes. Chinese remaindering the selected classes
recovers the least exception itself, as any smaller representative would also
exclude every squarefree difference.

H1 asks whether a core of repeated classes can have its representative in the
required Fibonacci interval. Such a cover is excluded through prefix index 92
by checking five finite lists of Fibonacci differences. H2 is the corresponding
height estimate with singleton classes. The position of a singleton gives a
lower bound for its prime, sharpened when 5 is a quadratic residue.

The period estimates use Cassini's identity, the conic of determinant-one
Fibonacci states, and lifting from p to p squared. They recover the classical
bounds of D. D. Wall, Fibonacci series modulo m (1960).
-/

namespace OMA.R_oeis_a304331_R1_H2_R2

open scoped Classical BigOperators
open Finset

theorem moduli_ne_zero (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) :
    ∀ p ∈ P, p*p ≠ 0 := fun p hp => Nat.mul_ne_zero (prime p hp).ne_zero (prime p hp).ne_zero

theorem moduli_coprime (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) :
    Set.Pairwise (P : Set ℕ) (fun p q => (p*p).Coprime (q*q)) := by
  intro p hp q hq hne
  have h := (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne
  simpa only [pow_two] using (h.pow_left 2).pow_right 2

/-- Height of the canonical residue of a covering by repeated prime squares.
Every candidate prime divides a nonzero difference in this Fibonacci prefix. -/
def H1 : Prop :=
  ∀ m : ℕ, 93 ≤ m → ∀ (P : Finset ℕ) (a : ℕ → ℕ) (prime : ∀ p ∈ P, p.Prime),
    (2 ∈ P ∧ 3 ∈ P ∧ 5 ∈ P) →
    (∀ p ∈ P, a p ∈ Icc 2 m ∧
      ∃ j ∈ Icc 2 m, j ≠ a p ∧ Nat.fib j ≡ Nat.fib (a p) [MOD p*p]) →
    (∀ k ∈ Icc 2 m, ∃ p ∈ P, Nat.fib k ≡ Nat.fib (a p) [MOD p*p]) →
    let r := (Nat.chineseRemainderOfFinset (fun p => Nat.fib (a p)) (fun p => p*p)
      P (moduli_ne_zero P prime) (moduli_coprime P prime)).val
    (∀ p : ℕ, p.Prime → ∀ i ∈ Icc 2 m, r ≡ Nat.fib i [MOD p*p] →
      ∀ j ∈ Icc 2 m, j ≠ i → Nat.fib j ≡ Nat.fib i [MOD p*p] → p ∈ P) →
    Nat.fib m < r → Nat.fib (m+1) < r

/-- Height after adjoining one distinct singleton square for each uncovered
index. The period bound and the positive-difference bound bracket each prime.
The repeated classes are exhaustive for the candidate integer, which is computed by CRT. -/
def H2 : Prop :=
  ∀ m : ℕ, 13 ≤ m → ∀ (P : Finset ℕ) (a : ℕ → ℕ),
    (2 ∈ P ∧ (24 ≤ m → 3 ∈ P) ∧ (74 ≤ m → 5 ∈ P)) →
    (∀ p ∈ P, p.Prime ∧ a p ∈ Icc 2 m ∧
      ∃ j ∈ Icc 2 m, j ≠ a p ∧ Nat.fib j ≡ Nat.fib (a p) [MOD p*p]) →
    let U := (Icc 2 m).filter fun k => ∀ p ∈ P, ¬ Nat.fib k ≡ Nat.fib (a p) [MOD p*p]
    U.Nonempty → ∀ q : ℕ → ℕ, Set.InjOn q (U : Set ℕ) →
    (∀ k ∈ U, (q k).Prime ∧ q k ∉ P ∧ a (q k) = k ∧
      max (k-2) (m-k) ≤
        (if q k%5=1 ∨ q k%5=4 then q k*(q k-1)-1 else 2*q k*(q k+1)) ∧ q k*q k ≤ Nat.fib (m+1)-Nat.fib k ∧
      ∀ j ∈ Icc 2 m, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD q k*q k]) →
    let Q := P ∪ U.image q
    ∀ prime : ∀ p ∈ Q,p.Prime,
    let r := (Nat.chineseRemainderOfFinset (fun p => Nat.fib (a p)) (fun p => p*p)
      Q (moduli_ne_zero Q prime) (moduli_coprime Q prime)).val
    (∀ p : ℕ, p.Prime → ∀ i ∈ Icc 2 m, r ≡ Nat.fib i [MOD p*p] →
      ∀ j ∈ Icc 2 m, j ≠ i → Nat.fib j ≡ Nat.fib i [MOD p*p] → p ∈ P) →
    Nat.fib m < r → 300 < r → Nat.fib (m+1) < r

/-- A small finite verification initializes descent to the least exception. -/
theorem represented_small (n : ℕ) (hn : 1 < n) (hu : n ≤ 300) :
    ∃ k s : ℕ, 1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = n := by
  have lookup : ∀ v : Fin 301, 1 < v.val →
      [2,3,4,5,6,7,8,9,10,11,12,13].any (fun k : ℕ =>
        decide (1 < k ∧ Nat.fastFib k < v.val ∧ Squarefree (v.val-Nat.fastFib k))) = true := by
    decide +kernel
  obtain ⟨k,_,hh⟩ := List.any_eq_true.mp (lookup ⟨n,by omega⟩ hn)
  obtain ⟨hk,hf,hs⟩ := of_decide_eq_true hh
  simp only [Nat.fastFib_eq] at hf hs
  exact ⟨k,n-Nat.fib k,hk,by omega,hs,by omega⟩

/-- A simultaneous residue smaller than a least exception would itself exclude
every possible squarefree difference. The residues zero and one are impossible. -/
theorem least_cover {n x : ℕ} (hn : 300 < n) (hx : x ≤ n)
    (hmin : ∀ y, 1 < y → y < n →
      ∃ k s : ℕ, 1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = y)
    (cover : ∀ i ∈ Icc 2 (Nat.greatestFib (n-1)),
      ∃ p : ℕ, p.Prime ∧ x ≡ Nat.fib i [MOD p*p]) : x=n := by
  have h13 : 13 ≤ Nat.greatestFib (n-1) := Nat.le_greatestFib.mpr (by
    have : Nat.fib 13=233 := by decide
    omega)
  have hx1 : 1 < x := by
    by_contra h
    rcases (by omega : x=0 ∨ x=1) with hz|ho
    · obtain ⟨p,hp,hm⟩ := cover 2 (mem_Icc.mpr ⟨by decide,by omega⟩)
      have big : 1 < p*p := by nlinarith [hp.two_le]
      simpa [hz,Nat.ModEq,Nat.mod_eq_of_lt big] using hm
    · obtain ⟨p,hp,hm⟩ := cover 3 (mem_Icc.mpr ⟨by decide,by omega⟩)
      have big : 2 < p*p := by nlinarith [hp.two_le]
      have fib3 : Nat.fib 3=2 := by decide
      simpa [ho,fib3,Nat.ModEq,Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt (by omega : 1<p*p)] using hm
  by_contra hne
  obtain ⟨k,s,hk,hs,hfree,hval⟩ := hmin x hx1 (by omega)
  have hi : k ≤ Nat.greatestFib (n-1) := Nat.le_greatestFib.mpr (by omega)
  obtain ⟨p,hp,hcon⟩ := cover k (mem_Icc.mpr ⟨hk,hi⟩)
  have hd := (Nat.modEq_iff_dvd' (by omega : Nat.fib k ≤ x)).mp hcon.symm
  exact Nat.squarefree_iff_prime_squarefree.mp hfree p hp (by rwa [show x - Nat.fib k = s by omega] at hd)

theorem combine_moduli (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) {x n : ℕ}
    (h : ∀ p ∈ P, x ≡ n [MOD p*p]) : x ≡ n [MOD ∏ p ∈ P,p*p] := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one (a:=x) (b:=n))
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S,q.Prime := fun q hq => prime q (mem_insert_of_mem hq)
    have hc : (p*p).Coprime (∏ q ∈ S,q*q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      moduli_coprime _ prime (mem_insert_self p S) (mem_insert_of_mem hq) (fun he => hp (he ▸ hq))
    rw [prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h p (mem_insert_self p S),ih hS (fun q hq => h q (mem_insert_of_mem hq))⟩

/-- A least exception is exactly the least nonnegative CRT representative
for every finite prime-square cover of its eligible Fibonacci indices. -/
theorem least_crt {n : ℕ} (hn : 300 < n)
    (hmin : ∀ y, 1 < y → y < n →
      ∃ k s : ℕ, 1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = y)
    (P : Finset ℕ) (a : ℕ → ℕ) (prime : ∀ p ∈ P,p.Prime)
    (hres : ∀ p ∈ P,n ≡ Nat.fib (a p) [MOD p*p])
    (cover : ∀ i ∈ Icc 2 (Nat.greatestFib (n-1)),
      ∃ p ∈ P, Nat.fib i ≡ Nat.fib (a p) [MOD p*p]) :
    (Nat.chineseRemainderOfFinset (fun p => Nat.fib (a p)) (fun p => p*p)
      P (moduli_ne_zero P prime) (moduli_coprime P prime)).val = n := by
  let x := Nat.chineseRemainderOfFinset (fun p => Nat.fib (a p)) (fun p => p*p)
      P (moduli_ne_zero P prime) (moduli_coprime P prime)
  let M := ∏ p ∈ P,p*p
  have hlt : x.val < M := Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  have hcon : x.val ≡ n [MOD M] := combine_moduli P prime
    (fun p hp => (x.property p hp).trans (hres p hp).symm)
  have hxn : x.val ≤ n := calc
    x.val = x.val % M := (Nat.mod_eq_of_lt hlt).symm
    _ = n % M := hcon
    _ ≤ n := Nat.mod_le _ _
  apply least_cover hn hxn hmin
  intro k hk
  obtain ⟨p,hp,hit⟩ := cover k hk
  exact ⟨p,prime p hp,(x.property p hp).trans hit.symm⟩

/-- Cassini's invariant is especially simple on the even-indexed states. -/
theorem even_invariant (p k : ℕ) :
    (Nat.fib (2*k+1) : ZMod p)^2 - (Nat.fib (2*k) : ZMod p)*Nat.fib (2*k+1)
      - (Nat.fib (2*k) : ZMod p)^2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega, show 2*(k+1)=2*k+2 by omega,
      Nat.fib_add_two (n := 2*k+1),Nat.fib_add_two (n := 2*k)]
    push_cast
    linear_combination ih

theorem state_back (p x y d : ℕ)
    (ha : (Nat.fib (x+d) : ZMod p)=Nat.fib (y+d))
    (hb : (Nat.fib (x+d+1) : ZMod p)=Nat.fib (y+d+1)) :
    (Nat.fib x : ZMod p)=Nat.fib y ∧ (Nat.fib (x+1) : ZMod p)=Nat.fib (y+1) := by
  induction d with
  | zero => simpa using And.intro ha hb
  | succ d ih =>
    apply ih _ ha
    change (Nat.fib (x+d+2) : ZMod p)=Nat.fib (y+d+2) at hb
    simp only [Nat.fib_add_two,Nat.cast_add] at hb
    exact add_right_cancel (ha ▸ hb)

theorem pair_shift (R : Type*) [CommRing R] (k t : ℕ) :
    ((Nat.fib (k+t) : R) =
      ((Nat.fib (t+1) : R)-Nat.fib t)*Nat.fib k + (Nat.fib t : R)*Nat.fib (k+1)) ∧
    ((Nat.fib (k+t+1) : R) =
      (Nat.fib t : R)*Nat.fib k + (Nat.fib (t+1) : R)*Nat.fib (k+1)) := by
  have a := congrArg (fun d : ℕ => (d:R)) (Nat.fib_add k t)
  have b := congrArg (fun d : ℕ => (d:R)) (Nat.fib_add (k+1) t)
  rw [show k+1+t+1=k+t+2 by omega,Nat.fib_add_two (n:=k+t),Nat.fib_add_two (n:=k)] at b
  push_cast at a b
  constructor
  · linear_combination b-a
  · linear_combination a

/-- Lifting a return modulo p to a return modulo p squared needs at most p
repetitions, including when the period already stays the same. -/
theorem lift_period {p T : ℕ} (h0 : (Nat.fib T : ZMod p)=0)
    (h1 : (Nat.fib (T+1) : ZMod p)=1) :
    ∀ k, Nat.fib (k+p*T) ≡ Nat.fib k [MOD p*p] := by
  obtain ⟨A,hA⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hp1 : 1 ≤ Nat.fib (T+1) := Nat.fib_pos.mpr (by omega)
  have hcon : 1 ≡ Nat.fib (T+1) [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using h1.symm)
  obtain ⟨B,hB⟩ := (Nat.modEq_iff_dvd' hp1).mp hcon
  have hB' : Nat.fib (T+1)=1+p*B := by omega
  let R := ZMod (p*p)
  have a : (Nat.fib T : R) = (p:R)*A := by rw [hA,Nat.cast_mul]
  have b : (Nat.fib (T+1) : R) = 1+(p:R)*B := by rw [hB',Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  have sq : (p:R)^2=0 := by
    rw [pow_two,← Nat.cast_mul]
    exact ZMod.natCast_self _
  have power (j : ℕ) :
      (Nat.fib (j*T) : R) = (j:R)*p*A ∧
      (Nat.fib (j*T+1) : R) = 1+(j:R)*p*B := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨u,v⟩ := pair_shift R (j*T) T
      rw [Nat.succ_mul,Nat.cast_succ]
      constructor
      · rw [u,a,b,ih.1,ih.2]
        linear_combination (j:R)*(A:R)*(2*(B:R)-(A:R))*sq
      · rw [v,a,b,ih.1,ih.2]
        linear_combination (j:R)*((A:R)^2+(B:R)^2)*sq
  have us : (Nat.fib (p*T) : R)=0 := by simpa only [← pow_two,sq,zero_mul] using (power p).1
  have vs : (Nat.fib (p*T+1) : R)=1 := by simpa only [← pow_two,sq,zero_mul,add_zero] using (power p).2
  intro k
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [us,vs,sub_zero,one_mul,zero_mul,add_zero] using (pair_shift R k (p*T)).1

open Finset

theorem pair_table (p K n m : ℕ) (hpos : 0<p*p) (hm : K ≤ m) (rows : List (ℕ × ℕ))
    (test : ∀ v : Fin (p*p), let t := rows[v.val]!
      (2 ≤ t.1 ∧ t.1 ≤ K) ∧ (2 ≤ t.2 ∧ t.2 ≤ K) ∧ t.1 ≠ t.2 ∧
      Nat.fastFib t.1 % (p*p) = v.val ∧ Nat.fastFib t.2 % (p*p) = v.val) :
    ∃ i ∈ Icc 2 m, ∃ j ∈ Icc 2 m, j ≠ i ∧ n ≡ Nat.fib i [MOD p*p] ∧ Nat.fib j ≡ Nat.fib i [MOD p*p] := by
  let v : Fin (p*p) := ⟨n%(p*p),Nat.mod_lt _ hpos⟩
  let t := rows[v.val]!
  obtain ⟨h1,h2,hne,ha,hb⟩ := test v
  simp only [Nat.fastFib_eq] at ha hb
  exact ⟨t.1,mem_Icc.mpr ⟨h1.1,h1.2.trans hm⟩,t.2,mem_Icc.mpr ⟨h2.1,h2.2.trans hm⟩,
    hne.symm,ha.symm,hb.trans ha.symm⟩

theorem pair2 (n m : ℕ) (hm : 12 ≤ m) :
    ∃ i ∈ Icc 2 m, ∃ j ∈ Icc 2 m, j ≠ i ∧ n ≡ Nat.fib i [MOD 2*2] ∧
      Nat.fib j ≡ Nat.fib i [MOD 2*2] :=
  pair_table 2 12 n m (by decide) hm [(6, 12), (2, 5), (3, 9), (4, 10)] (by decide +kernel)

theorem pair3 (n m : ℕ) (hm : 24 ≤ m) :
    ∃ i ∈ Icc 2 m, ∃ j ∈ Icc 2 m, j ≠ i ∧ n ≡ Nat.fib i [MOD 3*3] ∧
      Nat.fib j ≡ Nat.fib i [MOD 3*3] :=
  pair_table 3 24 n m (by decide) hm [(12, 24), (2, 10), (3, 21), (4, 8), (7, 17), (5, 19), (16, 20), (9, 15), (6, 11)] (by decide +kernel)

theorem pair5 (n m : ℕ) (hm : 74 ≤ m) :
    ∃ i ∈ Icc 2 m, ∃ j ∈ Icc 2 m, j ≠ i ∧ n ≡ Nat.fib i [MOD 5*5] ∧
      Nat.fib j ≡ Nat.fib i [MOD 5*5] :=
  pair_table 5 74 n m (by decide) hm [(25, 50), (2, 48), (3, 14), (4, 33), (29, 58), (5, 10), (19, 62), (23, 74), (6, 13), (9, 18), (15, 70), (22, 28), (16, 34), (7, 66), (11, 72), (20, 30), (41, 59), (37, 56), (24, 26), (12, 31), (45, 55), (8, 21), (17, 54), (47, 53), (49, 51)] (by decide +kernel)

/-- Parametrization of b²-ab-a²=1 over a field of characteristic different
from 2 and 5, by lines through (0,1). The tangent labels (0,1) itself. -/
theorem conic_code (K : Type*) [Field K] (h2 : (2:K)≠0) (h5 : (5:K)≠0) :
    ∃ code : K → K → Option K, ∀ a b c d : K,
      b^2-a*b-a^2=1 → d^2-c*d-c^2=1 → code a b = code c d → a=c ∧ b=d := by
  classical
  let code (a b : K) : Option K :=
    if a=0 then (if b=1 then some (2:K)⁻¹ else none) else some ((b-1)/a)
  have none_case (a b : K) (hg : b^2-a*b-a^2=1) (hn : code a b=none) : a=0 ∧ b=-1 := by
    by_cases ha : a=0
    · have hb : b≠1 := by intro he; simp [code,ha,he] at hn
      subst a
      have hz : (b-1)*(b+1)=0 := by linear_combination hg
      have hh := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hb)
      exact ⟨rfl,by linear_combination hh⟩
    · simp [code,ha] at hn
  have some_case (a b t : K) (hg : b^2-a*b-a^2=1) (ht : code a b=some t) :
      b=1+t*a ∧ a*(t^2-t-1)=1-2*t := by
    by_cases ha : a=0
    · subst a
      by_cases hb : b=1
      · subst b
        simp [code] at ht
        subst t
        simp [h2]
      · simp [code,hb] at ht
    · have hs : (b-1)/a = t := by simpa [code,ha] using ht
      have hba : b=1+t*a := by
        have h := (div_eq_iff ha).mp hs
        linear_combination h
      have hzero : a*(a*(t^2-t-1)-(1-2*t))=0 := by rw [hba] at hg; linear_combination hg
      exact ⟨hba,sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ha)⟩
  refine ⟨code,?_⟩
  intro a b c d h1 h3 he
  cases h : code a b with
  | none =>
    obtain ⟨ha,hb⟩ := none_case _ _ h1 h
    obtain ⟨hc,hd⟩ := none_case _ _ h3 (he.symm.trans h)
    exact ⟨ha.trans hc.symm,hb.trans hd.symm⟩
  | some t =>
    obtain ⟨hb,ha⟩ := some_case _ _ _ h1 h
    obtain ⟨hd,hc⟩ := some_case _ _ _ h3 (he.symm.trans h)
    have den : t^2-t-1 ≠ 0 := by
      intro hz
      have rhs : 1-2*t=0 := by simpa [hz] using ha.symm
      apply h5
      linear_combination (1-2*t)*rhs-4*hz
    have hac := mul_right_cancel₀ den (ha.trans hc.symm)
    exact ⟨hac,by rw [hb,hd,hac]⟩

theorem sharp_base_period (p : ℕ) (hp : p.Prime) :
    ∃ T : ℕ, 0<T ∧ T ≤ (if p=5 then 20 else 2*(p+1)) ∧
      (Nat.fib T : ZMod p)=0 ∧ (Nat.fib (T+1) : ZMod p)=1 := by
  classical
  by_cases h2 : p=2
  · subst p; exact ⟨3,by decide,by decide,by decide,by decide⟩
  by_cases h5 : p=5
  · subst p; exact ⟨20,by decide,by decide,by decide,by decide⟩
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have nz (q : ℕ) (hq : q.Prime) (hne : p≠q) : (q : ZMod p) ≠ 0 :=
    fun hz => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  obtain ⟨code,inj⟩ := conic_code (ZMod p) (nz 2 (by decide) h2) (nz 5 (by decide) h5)
  let u (i : ℕ) : ZMod p := Nat.fib (2*i)
  let v (i : ℕ) : ZMod p := Nat.fib (2*i+1)
  obtain ⟨i,j,hne,hkey⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (p+2) => code (u i) (v i)) (by simp)
  obtain ⟨hu,hv⟩ := inj _ _ _ _ (even_invariant p i) (even_invariant p j) hkey
  have finish (i j : Fin (p+2)) (hlt : i.val < j.val) (hu : u i = u j) (hv : v i = v j) :
      ∃ T : ℕ, 0<T ∧ T ≤ (if p=5 then 20 else 2*(p+1)) ∧
        (Nat.fib T : ZMod p)=0 ∧ (Nat.fib (T+1) : ZMod p)=1 := by
    let T := 2*j.val-2*i.val
    have sum : T+2*i.val=2*j.val := by dsimp [T]; omega
    have hh := state_back p T 0 (2*i.val)
      (by simpa only [sum,Nat.zero_add] using hu.symm)
      (by simpa only [sum,Nat.zero_add] using hv.symm)
    exact ⟨T,by dsimp [T]; omega,by rw [if_neg h5]; dsimp [T]; omega,
      by simpa using hh.1,by simpa using hh.2⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact finish i j h hu hv
  · exact finish j i h hu.symm hv.symm

theorem singleton_sharp {p k m : ℕ} (hp : p.Prime) (hk : k ∈ Finset.Icc 2 m)
    (unique : ∀ j ∈ Finset.Icc 2 m, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD p*p]) :
    max (k-2) (m-k) < p*(if p=5 then 20 else 2*(p+1)) := by
  obtain ⟨T,ht,hlim,ha,hb⟩ := sharp_base_period p hp
  have pos := Nat.mul_pos hp.pos ht
  have upper := Nat.mul_le_mul_left p hlim
  have hh := Finset.mem_Icc.mp hk
  have right : m < k+p*T := by
    by_contra h
    exact unique (k+p*T) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) (lift_period ha hb k)
  have left : k < 2+p*T := by
    by_contra h
    have hsub : k-p*T+p*T=k := by omega
    have hh' := lift_period ha hb (k-p*T)
    rw [hsub] at hh'
    exact unique (k-p*T) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) hh'.symm
  omega

open Finset

/-- The exceptional modulus 25 has a singleton as far as 60 positions from
an endpoint, attained at index 11 in the prefix ending at 71. -/
theorem singleton_five {k m : ℕ} (hk : k ∈ Icc 2 m)
    (unique : ∀ j ∈ Icc 2 m, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD 25]) :
    max (k-2) (m-k) ≤ 60 := by
  have hkm := mem_Icc.mp hk
  by_contra hlarge
  by_cases hhi : 74 ≤ m
  · obtain ⟨i,hi,j,hj,hne,hki,hji⟩ := pair5 (Nat.fib k) m hhi
    by_cases he : i=k
    · subst i
      exact unique j hj hne hji
    · exact unique i hi he hki.symm
  · have test : ∀ M K : Fin 74, 2 ≤ K.val → K.val ≤ M.val → 60 < max (K.val-2) (M.val-K.val) →
        (List.range 74).any (fun j : ℕ => decide (2 ≤ j ∧ j ≤ M.val ∧ j ≠ K.val ∧
          Nat.fastFib j % 25 = Nat.fastFib K.val % 25)) = true := by decide +kernel
    obtain ⟨j,_,hit⟩ := List.any_eq_true.mp (test ⟨m,by omega⟩ ⟨k,by omega⟩ hkm.1 hkm.2 (show 60 < max (k-2) (m-k) from lt_of_not_ge hlarge))
    obtain ⟨hl,hu,hn,hr⟩ := of_decide_eq_true hit
    exact unique j (mem_Icc.mpr ⟨hl,hu⟩) hn (by simpa only [Nat.ModEq,Nat.fastFib_eq] using hr)

theorem singleton_uniform {p k m : ℕ} (hp : p.Prime) (hk : k ∈ Icc 2 m)
    (unique : ∀ j ∈ Icc 2 m, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD p*p]) :
    max (k-2) (m-k) ≤ 2*p*(p+1) := by
  by_cases he : p=5
  · subst p; exact singleton_five hk unique
  · have h := singleton_sharp hp hk unique
    rw [if_neg he,show p*(2*(p+1)) = 2*p*(p+1) by ring] at h
    exact h.le

theorem fib_character {K : Type*} [Field K] (a : K) (ha : a^2-a=1) (i : ℕ) :
    (Nat.fib (i+1) : K)+(a-1)*Nat.fib i=a^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← ih,Nat.fib_add_two,Nat.cast_add]
    linear_combination -(Nat.fib i : K)*ha

theorem split_return {p : ℕ} (hp : p.Prime) (hp5 : 5<p) (split : IsSquare (5 : ZMod p)) :
    (Nat.fib (p-1) : ZMod p)=0 ∧ (Nat.fib (p-1+1) : ZMod p)=1 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨d,hd⟩ := split
  have hd2 : d^2=5 := by simpa only [pow_two] using hd.symm
  have nz (q : ℕ) (hq : q.Prime) (hqp : q<p) : (q : ZMod p) ≠ 0 := fun h =>
    (Nat.ne_of_lt hqp).symm ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h2 : (2 : ZMod p)≠0 := nz 2 (by decide) (by omega)
  have h5 : (5 : ZMod p)≠0 := nz 5 (by decide) hp5
  let a : ZMod p := (1+d)/2
  let b := 1-a
  have disc : 2*a-1=d := by dsimp [a]; field_simp [h2]; ring
  have sq : (2*a-1)^2=5 := by rw [disc,hd2]
  have ha : a^2-a=1 := by
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination sq
  have hb : b^2-b=1 := by dsimp [b]; linear_combination ha
  have ne : a-b ≠ 0 := by
    have E : a-b=d := by dsimp [b]; linear_combination disc
    rw [E]; intro hz; apply h5; simpa [hz] using hd2.symm
  have a0 : a ≠ 0 := by intro h; simp [h] at ha
  have b0 : b ≠ 0 := by intro h; simp [h] at hb
  have A := fib_character a ha (p-1)
  have B := fib_character b hb (p-1)
  rw [ZMod.pow_card_sub_one_eq_one a0] at A
  rw [ZMod.pow_card_sub_one_eq_one b0] at B
  have hmul : (a-b)*(Nat.fib (p-1) : ZMod p)=0 := by linear_combination A-B
  have hf := (mul_eq_zero.mp hmul).resolve_left ne
  exact ⟨hf,by simpa [hf] using A⟩

theorem singleton_split {p k m : ℕ} (hp : p.Prime) (hp5 : 5<p) (split : IsSquare (5 : ZMod p))
    (hk : k ∈ Finset.Icc 2 m)
    (unique : ∀ j ∈ Finset.Icc 2 m, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD p*p]) :
    max (k-2) (m-k) < p*(p-1) := by
  obtain ⟨ha,hb⟩ := split_return hp hp5 split
  have pos : 0 < p*(p-1) := Nat.mul_pos hp.pos (by omega)
  have hh := Finset.mem_Icc.mp hk
  have right : m < k+p*(p-1) := by
    by_contra h
    exact unique (k+p*(p-1)) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) (lift_period ha hb k)
  have left : k < 2+p*(p-1) := by
    by_contra h
    have hsub : k-p*(p-1)+p*(p-1)=k := by omega
    have hc := lift_period ha hb (k-p*(p-1))
    rw [hsub] at hc
    exact unique (k-p*(p-1)) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) hc.symm
  omega

/-- An arithmetic bound on the position of a singleton class. -/
theorem singleton_residue_bound {p k m : ℕ} (hp : p.Prime) (hk : k ∈ Finset.Icc 2 m)
    (unique : ∀ j ∈ Finset.Icc 2 m, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD p*p]) :
    max (k-2) (m-k) ≤
      (if p%5=1 ∨ p%5=4 then p*(p-1)-1 else 2*p*(p+1)) := by
  split
  · rename_i hres
    have hp5 : 5<p := by
      by_contra h
      have hlo := hp.two_le
      have hh : p=4 := by rcases hres with h|h <;> omega
      exact (by decide : ¬Nat.Prime 4) (hh ▸ hp)
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hs : IsSquare (p : ZMod 5) := by
      rcases hres with h|h
      · refine ⟨1,?_⟩
        have hm : p ≡ 1 [MOD 5] := h
        simpa only [Nat.cast_one,one_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
      · refine ⟨2,?_⟩
        have hm : p ≡ 4 [MOD 5] := h
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm).trans (by decide)
    have sq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p)
      (by decide) (by omega)).mp hs
    have hdist := singleton_split hp hp5 sq hk unique
    omega
  · exact singleton_uniform hp hk unique

open Finset

/-- Three residues, pairwise distinct for each of two moduli, cannot all be hit
by two congruence classes. The first two moduli are handled by the finite table. -/
theorem wheel_survivor (A : List (ℕ × ℕ)) (n : ℕ)
    (h : ∀ a : Fin 4, ∀ b : Fin 9,
      ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
      (x.2%4 ≠ a.val ∧ y.2%4 ≠ a.val ∧ z.2%4 ≠ a.val) ∧
      (x.2%9 ≠ b.val ∧ y.2%9 ≠ b.val ∧ z.2%9 ≠ b.val) ∧
      (x.2%25 ≠ y.2%25 ∧ x.2%25 ≠ z.2%25 ∧ y.2%25 ≠ z.2%25) ∧
      (x.2%49 ≠ y.2%49 ∧ x.2%49 ≠ z.2%49 ∧ y.2%49 ≠ z.2%49)) :
    ∃ t ∈ A, t.2%4 ≠ n%4 ∧ t.2%9 ≠ n%9 ∧ t.2%25 ≠ n%25 ∧ t.2%49 ≠ n%49 := by
  obtain ⟨x,hx,y,hy,z,hz,⟨hx4,hy4,hz4⟩,⟨hx9,hy9,hz9⟩,⟨hxy,hxz,hyz⟩,
    ⟨gxy,gxz,gyz⟩⟩ := h ⟨n%4,Nat.mod_lt _ (by decide)⟩ ⟨n%9,Nat.mod_lt _ (by decide)⟩
  by_contra! none
  have hX := none x hx hx4 hx9
  have hY := none y hy hy4 hy9
  have hZ := none z hz hz4 hz9
  by_cases x25 : x.2%25 = n%25
  · have y25 : y.2%25 ≠ n%25 := fun h => hxy (x25.trans h.symm)
    have z25 : z.2%25 ≠ n%25 := fun h => hxz (x25.trans h.symm)
    exact gyz ((hY y25).trans (hZ z25).symm)
  · have x49 := hX x25
    have y25 : y.2%25 = n%25 := by by_contra hne; exact gxy (x49.trans (hY hne).symm)
    have z25 : z.2%25 = n%25 := by by_contra hne; exact gxz (x49.trans (hZ hne).symm)
    exact hyz (y25.trans z25.symm)

/-- One row supplies three explicit surviving indices for a pair of residues. -/
theorem wheel_table (A : List (ℕ × ℕ)) (n : ℕ)
    (T : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))
    (test : ∀ a : Fin 4, ∀ b : Fin 9, T.any (fun w =>
      let x := w.1; let y := w.2.1; let z := w.2.2
      decide (x ∈ A ∧ y ∈ A ∧ z ∈ A ∧
        (x.2%4 ≠ a.val ∧ y.2%4 ≠ a.val ∧ z.2%4 ≠ a.val) ∧
        (x.2%9 ≠ b.val ∧ y.2%9 ≠ b.val ∧ z.2%9 ≠ b.val) ∧
        (x.2%25 ≠ y.2%25 ∧ x.2%25 ≠ z.2%25 ∧ y.2%25 ≠ z.2%25) ∧
        (x.2%49 ≠ y.2%49 ∧ x.2%49 ≠ z.2%49 ∧ y.2%49 ≠ z.2%49))) = true) :
    ∃ t ∈ A, t.2%4 ≠ n%4 ∧ t.2%9 ≠ n%9 ∧ t.2%25 ≠ n%25 ∧ t.2%49 ≠ n%49 := by
  apply wheel_survivor
  intro a b
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp (test a b)
  obtain ⟨hx,hy,hz,good⟩ := of_decide_eq_true hw
  exact ⟨w.1,hx,w.2.1,hy,w.2.2,hz,good⟩

/-- Every prime square dividing the certified envelope comes from the four
small primes or from the squarefree factor, where a square is impossible. -/
theorem small_of_square {p Q : ℕ} (hp : p.Prime) (hQ : Squarefree Q)
    (hd : p*p ∣ 210^8 * Q) : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
  have hsmall : p ∣ 210 := by
    by_contra hn
    have hc : Nat.Coprime (p^2) (210^8) := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).pow_right 8
    exact Nat.squarefree_iff_prime_squarefree.mp hQ p hp
      (by simpa [pow_two] using hc.dvd_mul_left.mp (by simpa [pow_two] using hd))
  change p ∣ 2*(3*(5*7)) at hsmall
  rcases hp.dvd_mul.mp hsmall with h2|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
  rcases hp.dvd_mul.mp h with h3|h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3))
  rcases hp.dvd_mul.mp h with h5|h7
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)))

theorem obstructed_band {m n : ℕ} (lo K Q : ℕ) (A : List (ℕ × ℕ))
    (hm : lo ≤ m) (hK : m ≤ K) (hQ : Squarefree Q)
    (values : ∀ t ∈ A, 2 ≤ t.1 ∧ t.1 ≤ lo ∧ Nat.fastFib t.1 = t.2)
    (diff : ∀ t ∈ A, ∀ j : Fin (K+1), 2 ≤ j.val → j.val ≠ t.1 →
      (t.2 - Nat.fastFib j.val + (Nat.fastFib j.val - t.2)) ∣ 210^8 * Q)
    (wheel : ∃ t ∈ A, t.2%4 ≠ n%4 ∧ t.2%9 ≠ n%9 ∧ t.2%25 ≠ n%25 ∧ t.2%49 ≠ n%49)
    (cover : ∀ i ∈ Icc 2 m, ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] ∧
      ∃ j ∈ Icc 2 m, j ≠ i ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) : False := by
  obtain ⟨t,ht,h4,h9,h25,h49⟩ := wheel
  obtain ⟨hlo,hhi,hval⟩ := values t ht
  rw [Nat.fastFib_eq] at hval
  obtain ⟨p,hp,hn,j,hj,hne,hcon⟩ := cover t.1 (mem_Icc.mpr ⟨hlo,hhi.trans hm⟩)
  rw [hval] at hn hcon
  have hbound := mem_Icc.mp hj
  have hjK : j < K+1 := by omega
  have hd := diff t ht ⟨j,hjK⟩ hbound.1 hne
  simp only [Nat.fastFib_eq] at hd
  have hs : p*p ∣ t.2 - Nat.fib j + (Nat.fib j - t.2) := by
    rcases Nat.le_total t.2 (Nat.fib j) with hh|hh
    · simpa [Nat.sub_eq_zero_of_le hh] using (Nat.modEq_iff_dvd' hh).mp hcon.symm
    · simpa [Nat.sub_eq_zero_of_le hh] using (Nat.modEq_iff_dvd' hh).mp hcon
  rcases small_of_square hp hQ (hs.trans hd) with rfl|rfl|rfl|rfl
  · exact h4 hn.symm
  · exact h9 hn.symm
  · exact h25 hn.symm
  · exact h49 hn.symm

/-!
## Certificates for the five prefix bands

For each anchor, the absolute difference from every distinct prefix value
divides 210 to the eighth power times a single squarefree integer. The lists
below give Lucas primality certificates for the factors of that integer.
Each row records the prime, a Lucas witness, a binary exponentiation bound,
and a prime factorization of the predecessor. The finite band lemmas then
check the differences and the two surviving small-prime congruences.
-/

/-- Lucas primality with binary modular exponentiation in the kernel. -/
theorem prime_of_data (p g fuel : ℕ) (L : List ℕ)
    (hsize : 1 < p ∧ p ≤ 2^fuel)
    (hprod : L.prod = p-1) (hprime : ∀ q ∈ L, q.Prime) :
    let pow := fun (d : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ prev e => let b := prev (e/2); if e%2=0 then (b*b)%p else (b*b*g)%p) d
    (pow fuel (p-1)=1 ∧ ∀ q ∈ L, pow fuel ((p-1)/q) % p ≠ 1) → p.Prime := by
  intro pow hcheck
  have spec (d e : ℕ) (h : e < 2^d) : (pow d e : ZMod p) = (g : ZMod p)^e := by
    induction d generalizing e with
    | zero =>
      have h0 : e=0 := by simpa using h
      simp [pow,h0]
    | succ d ih =>
      have hdiv : e/2 < 2^d := by rw [pow_succ] at h; omega
      change ((if e%2=0 then (pow d (e/2)*pow d (e/2))%p else
        (pow d (e/2)*pow d (e/2)*g)%p : ℕ) : ZMod p) = _
      split
      · rename_i he
        rw [ZMod.natCast_mod, Nat.cast_mul, ih _ hdiv, ← pow_add]
        congr 1; omega
      · rename_i he
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hdiv, ← pow_add, ← pow_succ]
        congr 1; omega
  have hp : p-1 < 2^fuel := by omega
  apply lucas_primality p (g:ZMod p)
  · rw [← spec fuel (p-1) hp, hcheck.1, Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    have h := (Nat.prime_dvd_prime_iff_eq hq (hprime _ hx)).mp hqx
    subst x
    rw [← spec fuel _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp)]
    intro he
    have hh : (pow fuel ((p-1)/q) : ℕ) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using he)
    exact hcheck.2 q hx (Eq.trans hh (Nat.mod_eq_of_lt hsize.1))

theorem list_squarefree (L : List ℕ) (hpr : ∀ p ∈ L,p.Prime)
    (hno : L.Nodup) : Squarefree L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hpr p (by simp)
    have htail : ∀ q ∈ L, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hnot := (List.nodup_cons.mp hno).1
    rw [List.prod_cons]
    apply (Nat.squarefree_mul ?_).mpr ⟨hp.squarefree,ih htail (List.nodup_cons.mp hno).2⟩
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have aux : ∀ xs : List ℕ, (∀ q ∈ xs,q.Prime) → p ∣ xs.prod → p ∈ xs := by
      intro xs
      induction xs with
      | nil => simp [hp.not_dvd_one]
      | cons q qs u =>
        intro hq hd
        rw [List.prod_cons,hp.dvd_mul] at hd
        rcases hd with hh|hh
        · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hq q (by simp))).mp hh))
        · exact List.mem_cons.mpr (Or.inr (u (fun j hj => hq _ (List.mem_cons_of_mem _ hj)) hh))
    exact hnot (aux L htail hd)

/-- Verify a list of Lucas certificates using prime factors from earlier rows. -/
theorem extend_table (S : List ℕ) (rows : List (ℕ × ℕ × ℕ × List ℕ))
    (primeS : ∀ p ∈ S, p.Prime) :
    let pow := fun (p g d : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ prev e => let b := prev (e/2); if e%2=0 then (b*b)%p else (b*b*g)%p) d
    (∀ row ∈ rows, let p := row.1; let g := row.2.1; let d := row.2.2.1
      let L := row.2.2.2
      (1 < p ∧ p ≤ 2^d) ∧ L.prod = p-1 ∧ (∀ q ∈ L, q ∈ S) ∧
      pow p g d (p-1)=1 ∧ ∀ q ∈ L, pow p g d ((p-1)/q) % p ≠ 1) →
    ∀ p ∈ rows.map Prod.fst ++ S, p.Prime := by
  intro pow hrows p hp
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨sz,fac,prev,checks⟩ := hrows row hr
    exact prime_of_data row.1 row.2.1 row.2.2.1 row.2.2.2 sz fac
      (fun q hq => primeS q (prev q hq)) checks
  · exact primeS _ h

theorem squarefree_sublist (L S : List ℕ) (z : ℕ)
    (hS : ∀ p ∈ S,p.Prime) (h : L.prod = z ∧ L.Nodup ∧ ∀ p ∈ L,p ∈ S) :
    Squarefree z := h.1 ▸ list_squarefree L (fun p hp => hS p (h.2.2 p hp)) h.2.1

theorem prime_append {A B : List ℕ} (ha : ∀ p ∈ A,p.Prime) (hb : ∀ p ∈ B,p.Prime) :
    ∀ p ∈ A ++ B,p.Prime := by
  intro p hp; rcases List.mem_append.mp hp with h|h
  · exact ha _ h
  · exact hb _ h

theorem prime_subset (A : List ℕ) {B : List ℕ} (hb : ∀ p ∈ B,p.Prime)
    (incl : ∀ p ∈ A,p ∈ B) : ∀ p ∈ A,p.Prime := fun p hp => hb _ (incl _ hp)

theorem table0 : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ),p.Prime := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem table1 : ∀ p ∈ ([101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (101,2,7,[2, 2, 5, 5]),
    (103,5,7,[2, 3, 17]),
    (107,2,7,[2, 53]),
    (109,6,7,[2, 2, 3, 3, 3]),
    (113,3,7,[2, 2, 2, 2, 7]),
    (127,3,7,[2, 3, 3, 7]),
    (131,2,8,[2, 5, 13]),
    (137,3,8,[2, 2, 2, 17]),
    (139,2,8,[2, 3, 23]),
    (149,2,8,[2, 2, 37]),
    (151,6,8,[2, 3, 5, 5]),
    (157,5,8,[2, 2, 3, 13]),
    (163,2,8,[2, 3, 3, 3, 3]),
    (167,5,8,[2, 83]),
    (173,2,8,[2, 2, 43]),
    (179,2,8,[2, 89])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 17, 23, 37, 43, 53, 83, 89] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 17, 23, 37, 43, 53, 83, 89] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table2 : ∀ p ∈ ([181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 241, 251, 257, 269, 271, 277] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (181,2,8,[2, 2, 3, 3, 5]),
    (191,19,8,[2, 5, 19]),
    (193,5,8,[2, 2, 2, 2, 2, 2, 3]),
    (197,2,8,[2, 2, 7, 7]),
    (199,3,8,[2, 3, 3, 11]),
    (211,2,8,[2, 3, 5, 7]),
    (223,3,8,[2, 3, 37]),
    (229,6,8,[2, 2, 3, 19]),
    (233,3,8,[2, 2, 2, 29]),
    (239,7,8,[2, 7, 17]),
    (241,7,8,[2, 2, 2, 2, 3, 5]),
    (251,6,8,[2, 5, 5, 5]),
    (257,3,9,[2, 2, 2, 2, 2, 2, 2, 2]),
    (269,2,9,[2, 2, 67]),
    (271,6,9,[2, 3, 3, 3, 5]),
    (277,5,9,[2, 2, 3, 23])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 17, 19, 23, 29, 37, 67] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 17, 19, 23, 29, 37, 67] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 241, 251, 257, 269, 271, 277] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table3 : ∀ p ∈ ([281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 367, 373, 379, 389, 397] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (281,3,9,[2, 2, 2, 5, 7]),
    (283,3,9,[2, 3, 47]),
    (293,2,9,[2, 2, 73]),
    (307,5,9,[2, 3, 3, 17]),
    (311,17,9,[2, 5, 31]),
    (313,10,9,[2, 2, 2, 3, 13]),
    (317,2,9,[2, 2, 79]),
    (331,3,9,[2, 3, 5, 11]),
    (337,10,9,[2, 2, 2, 2, 3, 7]),
    (349,2,9,[2, 2, 3, 29]),
    (353,3,9,[2, 2, 2, 2, 2, 11]),
    (367,6,9,[2, 3, 61]),
    (373,2,9,[2, 2, 3, 31]),
    (379,2,9,[2, 3, 3, 3, 7]),
    (389,2,9,[2, 2, 97]),
    (397,5,9,[2, 2, 3, 3, 11])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 29, 31, 47, 61, 73, 79, 97] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 29, 31, 47, 61, 73, 79, 97] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 367, 373, 379, 389, 397] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table4 : ∀ p ∈ ([401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 487, 491, 499, 521] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (401,3,9,[2, 2, 2, 2, 5, 5]),
    (409,21,9,[2, 2, 2, 3, 17]),
    (419,2,9,[2, 11, 19]),
    (421,2,9,[2, 2, 3, 5, 7]),
    (431,7,9,[2, 5, 43]),
    (433,5,9,[2, 2, 2, 2, 3, 3, 3]),
    (439,15,9,[2, 3, 73]),
    (443,2,9,[2, 13, 17]),
    (449,3,9,[2, 2, 2, 2, 2, 2, 7]),
    (457,13,9,[2, 2, 2, 3, 19]),
    (461,2,9,[2, 2, 5, 23]),
    (463,3,9,[2, 3, 7, 11]),
    (487,3,9,[2, 3, 3, 3, 3, 3]),
    (491,2,9,[2, 5, 7, 7]),
    (499,7,9,[2, 3, 83]),
    (521,3,10,[2, 2, 2, 5, 13])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 43, 73, 83] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 43, 73, 83] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 487, 491, 499, 521] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table5 : ∀ p ∈ ([523, 541, 547, 569, 577, 593, 599, 601, 613, 631, 641, 647, 659, 661, 673, 677] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (523,2,10,[2, 3, 3, 29]),
    (541,2,10,[2, 2, 3, 3, 3, 5]),
    (547,2,10,[2, 3, 7, 13]),
    (569,3,10,[2, 2, 2, 71]),
    (577,5,10,[2, 2, 2, 2, 2, 2, 3, 3]),
    (593,3,10,[2, 2, 2, 2, 37]),
    (599,7,10,[2, 13, 23]),
    (601,7,10,[2, 2, 2, 3, 5, 5]),
    (613,2,10,[2, 2, 3, 3, 17]),
    (631,3,10,[2, 3, 3, 5, 7]),
    (641,3,10,[2, 2, 2, 2, 2, 2, 2, 5]),
    (647,5,10,[2, 17, 19]),
    (659,2,10,[2, 7, 47]),
    (661,2,10,[2, 2, 3, 5, 11]),
    (673,5,10,[2, 2, 2, 2, 2, 3, 7]),
    (677,2,10,[2, 2, 13, 13])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 47, 71] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 47, 71] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [523, 541, 547, 569, 577, 593, 599, 601, 613, 631, 641, 647, 659, 661, 673, 677] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table6 : ∀ p ∈ ([683, 691, 701, 709, 727, 733, 739, 743, 751, 757, 769, 811, 821, 827, 829, 853] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (683,5,10,[2, 11, 31]),
    (691,3,10,[2, 3, 5, 23]),
    (701,2,10,[2, 2, 5, 5, 7]),
    (709,2,10,[2, 2, 3, 59]),
    (727,5,10,[2, 3, 11, 11]),
    (733,6,10,[2, 2, 3, 61]),
    (739,3,10,[2, 3, 3, 41]),
    (743,5,10,[2, 7, 53]),
    (751,3,10,[2, 3, 5, 5, 5]),
    (757,2,10,[2, 2, 3, 3, 3, 7]),
    (769,11,10,[2, 2, 2, 2, 2, 2, 2, 2, 3]),
    (811,3,10,[2, 3, 3, 3, 3, 5]),
    (821,2,10,[2, 2, 5, 41]),
    (827,2,10,[2, 7, 59]),
    (829,2,10,[2, 2, 3, 3, 23]),
    (853,2,10,[2, 2, 3, 71])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 23, 31, 41, 53, 59, 61, 71] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 23, 31, 41, 53, 59, 61, 71] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [683, 691, 701, 709, 727, 733, 739, 743, 751, 757, 769, 811, 821, 827, 829, 853] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table7 : ∀ p ∈ ([859, 877, 881, 883, 911, 919, 929, 937, 941, 947, 953, 967, 997, 1009, 1013, 1021] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (859,2,10,[2, 3, 11, 13]),
    (877,2,10,[2, 2, 3, 73]),
    (881,3,10,[2, 2, 2, 2, 5, 11]),
    (883,2,10,[2, 3, 3, 7, 7]),
    (911,17,10,[2, 5, 7, 13]),
    (919,7,10,[2, 3, 3, 3, 17]),
    (929,3,10,[2, 2, 2, 2, 2, 29]),
    (937,5,10,[2, 2, 2, 3, 3, 13]),
    (941,2,10,[2, 2, 5, 47]),
    (947,2,10,[2, 11, 43]),
    (953,3,10,[2, 2, 2, 7, 17]),
    (967,5,10,[2, 3, 7, 23]),
    (997,7,10,[2, 2, 3, 83]),
    (1009,11,10,[2, 2, 2, 2, 3, 3, 7]),
    (1013,3,10,[2, 2, 11, 23]),
    (1021,10,10,[2, 2, 3, 5, 17])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 23, 29, 43, 47, 73, 83] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 23, 29, 43, 47, 73, 83] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [859, 877, 881, 883, 911, 919, 929, 937, 941, 947, 953, 967, 997, 1009, 1013, 1021] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table8 : ∀ p ∈ ([1033, 1051, 1061, 1063, 1069, 1093, 1103, 1123, 1129, 1151, 1163, 1201, 1223, 1231, 1249, 1259] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1033,5,11,[2, 2, 2, 3, 43]),
    (1051,7,11,[2, 3, 5, 5, 7]),
    (1061,2,11,[2, 2, 5, 53]),
    (1063,3,11,[2, 3, 3, 59]),
    (1069,6,11,[2, 2, 3, 89]),
    (1093,5,11,[2, 2, 3, 7, 13]),
    (1103,5,11,[2, 19, 29]),
    (1123,2,11,[2, 3, 11, 17]),
    (1129,11,11,[2, 2, 2, 3, 47]),
    (1151,17,11,[2, 5, 5, 23]),
    (1163,5,11,[2, 7, 83]),
    (1201,11,11,[2, 2, 2, 2, 3, 5, 5]),
    (1223,5,11,[2, 13, 47]),
    (1231,3,11,[2, 3, 5, 41]),
    (1249,7,11,[2, 2, 2, 2, 2, 3, 13]),
    (1259,2,11,[2, 17, 37])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 83, 89] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 83, 89] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1033, 1051, 1061, 1063, 1069, 1093, 1103, 1123, 1129, 1151, 1163, 1201, 1223, 1231, 1249, 1259] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table9 : ∀ p ∈ ([1279, 1289, 1291, 1297, 1303, 1321, 1327, 1361, 1373, 1381, 1409, 1423, 1427, 1429, 1451, 1453] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1279,3,11,[2, 3, 3, 71]),
    (1289,6,11,[2, 2, 2, 7, 23]),
    (1291,2,11,[2, 3, 5, 43]),
    (1297,10,11,[2, 2, 2, 2, 3, 3, 3, 3]),
    (1303,6,11,[2, 3, 7, 31]),
    (1321,13,11,[2, 2, 2, 3, 5, 11]),
    (1327,3,11,[2, 3, 13, 17]),
    (1361,3,11,[2, 2, 2, 2, 5, 17]),
    (1373,2,11,[2, 2, 7, 7, 7]),
    (1381,2,11,[2, 2, 3, 5, 23]),
    (1409,3,11,[2, 2, 2, 2, 2, 2, 2, 11]),
    (1423,3,11,[2, 3, 3, 79]),
    (1427,2,11,[2, 23, 31]),
    (1429,6,11,[2, 2, 3, 7, 17]),
    (1451,2,11,[2, 5, 5, 29]),
    (1453,2,11,[2, 2, 3, 11, 11])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 23, 29, 31, 43, 71, 79] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 23, 29, 31, 43, 71, 79] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1279, 1289, 1291, 1297, 1303, 1321, 1327, 1361, 1373, 1381, 1409, 1423, 1427, 1429, 1451, 1453] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table10 : ∀ p ∈ ([1471, 1483, 1549, 1553, 1559, 1567, 1597, 1601, 1607, 1609, 1613, 1657, 1709, 1741, 1753, 1777] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1471,6,11,[2, 3, 5, 7, 7]),
    (1483,2,11,[2, 3, 13, 19]),
    (1549,2,11,[2, 2, 3, 3, 43]),
    (1553,3,11,[2, 2, 2, 2, 97]),
    (1559,19,11,[2, 19, 41]),
    (1567,3,11,[2, 3, 3, 3, 29]),
    (1597,11,11,[2, 2, 3, 7, 19]),
    (1601,3,11,[2, 2, 2, 2, 2, 2, 5, 5]),
    (1607,5,11,[2, 11, 73]),
    (1609,7,11,[2, 2, 2, 3, 67]),
    (1613,3,11,[2, 2, 13, 31]),
    (1657,11,11,[2, 2, 2, 3, 3, 23]),
    (1709,3,11,[2, 2, 7, 61]),
    (1741,2,11,[2, 2, 3, 5, 29]),
    (1753,7,11,[2, 2, 2, 3, 73]),
    (1777,5,11,[2, 2, 2, 2, 3, 37])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 61, 67, 73, 97] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 61, 67, 73, 97] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1471, 1483, 1549, 1553, 1559, 1567, 1597, 1601, 1607, 1609, 1613, 1657, 1709, 1741, 1753, 1777] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table11 : ∀ p ∈ ([1847, 1877, 1889, 1901, 1933, 1951, 1973, 1999, 2017, 2029, 2081, 2089, 2129, 2143, 2161, 2179] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1847,5,11,[2, 13, 71]),
    (1877,2,11,[2, 2, 7, 67]),
    (1889,3,11,[2, 2, 2, 2, 2, 59]),
    (1901,2,11,[2, 2, 5, 5, 19]),
    (1933,5,11,[2, 2, 3, 7, 23]),
    (1951,3,11,[2, 3, 5, 5, 13]),
    (1973,2,11,[2, 2, 17, 29]),
    (1999,3,11,[2, 3, 3, 3, 37]),
    (2017,5,11,[2, 2, 2, 2, 2, 3, 3, 7]),
    (2029,2,11,[2, 2, 3, 13, 13]),
    (2081,3,12,[2, 2, 2, 2, 2, 5, 13]),
    (2089,7,12,[2, 2, 2, 3, 3, 29]),
    (2129,3,12,[2, 2, 2, 2, 7, 19]),
    (2143,3,12,[2, 3, 3, 7, 17]),
    (2161,23,12,[2, 2, 2, 2, 3, 3, 3, 5]),
    (2179,7,12,[2, 3, 3, 11, 11])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 59, 67, 71] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 59, 67, 71] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1847, 1877, 1889, 1901, 1933, 1951, 1973, 1999, 2017, 2029, 2081, 2089, 2129, 2143, 2161, 2179] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table12 : ∀ p ∈ ([2213, 2221, 2269, 2297, 2347, 2357, 2371, 2521, 2543, 2557, 2657, 2671, 2699, 2707, 2729, 2789] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (2213,2,12,[2, 2, 7, 79]),
    (2221,2,12,[2, 2, 3, 5, 37]),
    (2269,2,12,[2, 2, 3, 3, 3, 3, 7]),
    (2297,5,12,[2, 2, 2, 7, 41]),
    (2347,3,12,[2, 3, 17, 23]),
    (2357,2,12,[2, 2, 19, 31]),
    (2371,2,12,[2, 3, 5, 79]),
    (2521,17,12,[2, 2, 2, 3, 3, 5, 7]),
    (2543,5,12,[2, 31, 41]),
    (2557,2,12,[2, 2, 3, 3, 71]),
    (2657,3,12,[2, 2, 2, 2, 2, 83]),
    (2671,7,12,[2, 3, 5, 89]),
    (2699,2,12,[2, 19, 71]),
    (2707,2,12,[2, 3, 11, 41]),
    (2729,3,12,[2, 2, 2, 11, 31]),
    (2789,2,12,[2, 2, 17, 41])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 41, 71, 79, 83, 89] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 41, 71, 79, 83, 89] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [2213, 2221, 2269, 2297, 2347, 2357, 2371, 2521, 2543, 2557, 2657, 2671, 2699, 2707, 2729, 2789] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table13 : ∀ p ∈ ([2791, 2843, 2887, 2953, 3001, 3041, 3067, 3191, 3221, 3313, 3319, 3329, 3457, 3469, 3571, 3701] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (2791,6,12,[2, 3, 3, 5, 31]),
    (2843,2,12,[2, 7, 7, 29]),
    (2887,5,12,[2, 3, 13, 37]),
    (2953,13,12,[2, 2, 2, 3, 3, 41]),
    (3001,14,12,[2, 2, 2, 3, 5, 5, 5]),
    (3041,3,12,[2, 2, 2, 2, 2, 5, 19]),
    (3067,2,12,[2, 3, 7, 73]),
    (3191,11,12,[2, 5, 11, 29]),
    (3221,10,12,[2, 2, 5, 7, 23]),
    (3313,10,12,[2, 2, 2, 2, 3, 3, 23]),
    (3319,6,12,[2, 3, 7, 79]),
    (3329,3,12,[2, 2, 2, 2, 2, 2, 2, 2, 13]),
    (3457,7,12,[2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
    (3469,2,12,[2, 2, 3, 17, 17]),
    (3571,2,12,[2, 3, 5, 7, 17]),
    (3701,2,12,[2, 2, 5, 5, 37])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 73, 79] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 73, 79] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [2791, 2843, 2887, 2953, 3001, 3041, 3067, 3191, 3221, 3313, 3319, 3329, 3457, 3469, 3571, 3701] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table14 : ∀ p ∈ ([3797, 3851, 3889, 3943, 4001, 4093, 4129, 4177, 4357, 4447, 4481, 4483, 4513, 4561, 4583, 4721] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (3797,2,12,[2, 2, 13, 73]),
    (3851,2,12,[2, 5, 5, 7, 11]),
    (3889,11,12,[2, 2, 2, 2, 3, 3, 3, 3, 3]),
    (3943,3,12,[2, 3, 3, 3, 73]),
    (4001,3,12,[2, 2, 2, 2, 2, 5, 5, 5]),
    (4093,2,12,[2, 2, 3, 11, 31]),
    (4129,13,13,[2, 2, 2, 2, 2, 3, 43]),
    (4177,5,13,[2, 2, 2, 2, 3, 3, 29]),
    (4357,2,13,[2, 2, 3, 3, 11, 11]),
    (4447,3,13,[2, 3, 3, 13, 19]),
    (4481,3,13,[2, 2, 2, 2, 2, 2, 2, 5, 7]),
    (4483,2,13,[2, 3, 3, 3, 83]),
    (4513,7,13,[2, 2, 2, 2, 2, 3, 47]),
    (4561,11,13,[2, 2, 2, 2, 3, 5, 19]),
    (4583,5,13,[2, 29, 79]),
    (4721,6,13,[2, 2, 2, 2, 5, 59])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 19, 29, 31, 43, 47, 59, 73, 79, 83] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 19, 29, 31, 43, 47, 59, 73, 79, 83] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [3797, 3851, 3889, 3943, 4001, 4093, 4129, 4177, 4357, 4447, 4481, 4483, 4513, 4561, 4583, 4721] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table15 : ∀ p ∈ ([4759, 4831, 4969, 5153, 5209, 5227, 5333, 5407, 5441, 5519, 5521, 5689, 5857, 6151, 6427, 6709] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (4759,3,13,[2, 3, 13, 61]),
    (4831,3,13,[2, 3, 5, 7, 23]),
    (4969,11,13,[2, 2, 2, 3, 3, 3, 23]),
    (5153,5,13,[2, 2, 2, 2, 2, 7, 23]),
    (5209,17,13,[2, 2, 2, 3, 7, 31]),
    (5227,2,13,[2, 3, 13, 67]),
    (5333,2,13,[2, 2, 31, 43]),
    (5407,3,13,[2, 3, 17, 53]),
    (5441,3,13,[2, 2, 2, 2, 2, 2, 5, 17]),
    (5519,13,13,[2, 31, 89]),
    (5521,11,13,[2, 2, 2, 2, 3, 5, 23]),
    (5689,11,13,[2, 2, 2, 3, 3, 79]),
    (5857,7,13,[2, 2, 2, 2, 2, 3, 61]),
    (6151,3,13,[2, 3, 5, 5, 41]),
    (6427,3,13,[2, 3, 3, 3, 7, 17]),
    (6709,2,13,[2, 2, 3, 13, 43])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 17, 23, 31, 41, 43, 53, 61, 67, 79, 89] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 17, 23, 31, 41, 43, 53, 61, 67, 79, 89] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [4759, 4831, 4969, 5153, 5209, 5227, 5333, 5407, 5441, 5519, 5521, 5689, 5857, 6151, 6427, 6709] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table16 : ∀ p ∈ ([6763, 6863, 6883, 7193, 7297, 7591, 7741, 8053, 8209, 8419, 8501, 8521, 8713, 8929, 9241, 9349] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (6763,2,13,[2, 3, 7, 7, 23]),
    (6863,5,13,[2, 47, 73]),
    (6883,2,13,[2, 3, 31, 37]),
    (7193,3,13,[2, 2, 2, 29, 31]),
    (7297,5,13,[2, 2, 2, 2, 2, 2, 2, 3, 19]),
    (7591,6,13,[2, 3, 5, 11, 23]),
    (7741,7,13,[2, 2, 3, 3, 5, 43]),
    (8053,2,13,[2, 2, 3, 11, 61]),
    (8209,7,14,[2, 2, 2, 2, 3, 3, 3, 19]),
    (8419,3,14,[2, 3, 23, 61]),
    (8501,7,14,[2, 2, 5, 5, 5, 17]),
    (8521,13,14,[2, 2, 2, 3, 5, 71]),
    (8713,5,14,[2, 2, 2, 3, 3, 11, 11]),
    (8929,11,14,[2, 2, 2, 2, 2, 3, 3, 31]),
    (9241,13,14,[2, 2, 2, 3, 5, 7, 11]),
    (9349,2,14,[2, 2, 3, 19, 41])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 61, 71, 73] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 61, 71, 73] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [6763, 6863, 6883, 7193, 7297, 7591, 7741, 8053, 8209, 8419, 8501, 8521, 8713, 8929, 9241, 9349] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table17 : ∀ p ∈ ([9859, 9901, 10369, 10891, 10957, 11393, 11617, 11833, 12041, 12391, 12451, 12799, 13001, 13177, 14327, 14401] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (9859,2,14,[2, 3, 31, 53]),
    (9901,2,14,[2, 2, 3, 3, 5, 5, 11]),
    (10369,13,14,[2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
    (10891,2,14,[2, 3, 3, 5, 11, 11]),
    (10957,5,14,[2, 2, 3, 11, 83]),
    (11393,3,14,[2, 2, 2, 2, 2, 2, 2, 89]),
    (11617,10,14,[2, 2, 2, 2, 2, 3, 11, 11]),
    (11833,5,14,[2, 2, 2, 3, 17, 29]),
    (12041,3,14,[2, 2, 2, 5, 7, 43]),
    (12391,26,14,[2, 3, 5, 7, 59]),
    (12451,3,14,[2, 3, 5, 5, 83]),
    (12799,13,14,[2, 3, 3, 3, 3, 79]),
    (13001,3,14,[2, 2, 2, 5, 5, 5, 13]),
    (13177,5,14,[2, 2, 2, 3, 3, 3, 61]),
    (14327,5,14,[2, 13, 19, 29]),
    (14401,11,14,[2, 2, 2, 2, 2, 2, 3, 3, 5, 5])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 43, 53, 59, 61, 79, 83, 89] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 43, 53, 59, 61, 79, 83, 89] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [9859, 9901, 10369, 10891, 10957, 11393, 11617, 11833, 12041, 12391, 12451, 12799, 13001, 13177, 14327, 14401] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table18 : ∀ p ∈ ([15439, 15581, 17569, 17749, 17929, 18793, 19441, 19489, 19531, 19801, 20089, 20641, 21121, 21317, 21871, 22073] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (15439,3,14,[2, 3, 31, 83]),
    (15581,2,14,[2, 2, 5, 19, 41]),
    (17569,11,15,[2, 2, 2, 2, 2, 3, 3, 61]),
    (17749,2,15,[2, 2, 3, 3, 17, 29]),
    (17929,11,15,[2, 2, 2, 3, 3, 3, 83]),
    (18793,5,15,[2, 2, 2, 3, 3, 3, 3, 29]),
    (19441,13,15,[2, 2, 2, 2, 3, 3, 3, 3, 3, 5]),
    (19489,19,15,[2, 2, 2, 2, 2, 3, 7, 29]),
    (19531,13,15,[2, 3, 3, 5, 7, 31]),
    (19801,13,15,[2, 2, 2, 3, 3, 5, 5, 11]),
    (20089,7,15,[2, 2, 2, 3, 3, 3, 3, 31]),
    (20641,7,15,[2, 2, 2, 2, 2, 3, 5, 43]),
    (21121,19,15,[2, 2, 2, 2, 2, 2, 2, 3, 5, 11]),
    (21317,2,15,[2, 2, 73, 73]),
    (21871,6,15,[2, 3, 3, 3, 3, 3, 3, 3, 5]),
    (22073,3,15,[2, 2, 2, 31, 89])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 17, 19, 29, 31, 41, 43, 61, 73, 83, 89] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 17, 19, 29, 31, 41, 43, 61, 73, 83, 89] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [15439, 15581, 17569, 17749, 17929, 18793, 19441, 19489, 19531, 19801, 20089, 20641, 21121, 21317, 21871, 22073] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table19 : ∀ p ∈ ([22639, 23167, 23297, 23497, 25913, 26731, 27011, 28387, 28513, 29683, 31391, 31721, 33181, 37511, 41903, 42187] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (22639,6,15,[2, 3, 7, 7, 7, 11]),
    (23167,3,15,[2, 3, 3, 3, 3, 11, 13]),
    (23297,3,15,[2, 2, 2, 2, 2, 2, 2, 2, 7, 13]),
    (23497,5,15,[2, 2, 2, 3, 11, 89]),
    (25913,3,15,[2, 2, 2, 41, 79]),
    (26731,3,15,[2, 3, 3, 3, 3, 3, 5, 11]),
    (27011,2,15,[2, 5, 37, 73]),
    (28387,2,15,[2, 3, 3, 19, 83]),
    (28513,5,15,[2, 2, 2, 2, 2, 3, 3, 3, 3, 11]),
    (29683,11,15,[2, 3, 3, 17, 97]),
    (31391,31,15,[2, 5, 43, 73]),
    (31721,11,15,[2, 2, 2, 5, 13, 61]),
    (33181,6,16,[2, 2, 3, 5, 7, 79]),
    (37511,11,16,[2, 5, 11, 11, 31]),
    (41903,5,16,[2, 7, 41, 73]),
    (42187,13,16,[2, 3, 79, 89])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 41, 43, 61, 73, 79, 83, 89, 97] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 41, 43, 61, 73, 79, 83, 89, 97] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [22639, 23167, 23297, 23497, 25913, 26731, 27011, 28387, 28513, 29683, 31391, 31721, 33181, 37511, 41903, 42187] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table20 : ∀ p ∈ ([42433, 43051, 43793, 44623, 44771, 45319, 50741, 51517, 58901, 69389, 72689, 73471, 81131, 90481, 103681, 107071] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (42433,10,16,[2, 2, 2, 2, 2, 2, 3, 13, 17]),
    (43051,2,16,[2, 3, 5, 5, 7, 41]),
    (43793,3,16,[2, 2, 2, 2, 7, 17, 23]),
    (44623,5,16,[2, 3, 3, 37, 67]),
    (44771,6,16,[2, 5, 11, 11, 37]),
    (45319,3,16,[2, 3, 7, 13, 83]),
    (50741,2,16,[2, 2, 5, 43, 59]),
    (51517,6,16,[2, 2, 3, 3, 3, 3, 3, 53]),
    (58901,2,16,[2, 2, 5, 5, 19, 31]),
    (69389,2,17,[2, 2, 11, 19, 83]),
    (72689,3,17,[2, 2, 2, 2, 7, 11, 59]),
    (73471,3,17,[2, 3, 5, 31, 79]),
    (81131,2,17,[2, 5, 7, 19, 61]),
    (90481,14,17,[2, 2, 2, 2, 3, 5, 13, 29]),
    (103681,11,17,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5]),
    (107071,3,17,[2, 3, 5, 43, 83])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 79, 83] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 79, 83] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [42433, 43051, 43793, 44623, 44771, 45319, 50741, 51517, 58901, 69389, 72689, 73471, 81131, 90481, 103681, 107071] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table21 : ∀ p ∈ ([109441, 135721, 141961, 144481, 145501, 148249, 167443, 183611, 200597, 205327, 269341, 286381, 425443, 514229, 632473, 665677] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (109441,14,17,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 19]),
    (135721,7,18,[2, 2, 2, 3, 3, 5, 13, 29]),
    (141961,31,18,[2, 2, 2, 3, 5, 7, 13, 13]),
    (144481,11,18,[2, 2, 2, 2, 2, 3, 5, 7, 43]),
    (145501,10,18,[2, 2, 3, 5, 5, 5, 97]),
    (148249,11,18,[2, 2, 2, 3, 3, 29, 71]),
    (167443,2,18,[2, 3, 11, 43, 59]),
    (183611,2,18,[2, 5, 7, 43, 61]),
    (200597,2,18,[2, 2, 11, 47, 97]),
    (205327,3,18,[2, 3, 3, 11, 17, 61]),
    (269341,2,19,[2, 2, 3, 5, 67, 67]),
    (286381,2,19,[2, 2, 3, 3, 5, 37, 43]),
    (425443,5,19,[2, 3, 17, 43, 97]),
    (514229,2,19,[2, 2, 11, 13, 29, 31]),
    (632473,5,20,[2, 2, 2, 3, 19, 19, 73]),
    (665677,2,20,[2, 2, 3, 3, 11, 41, 41])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 97] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 97] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [109441, 135721, 141961, 144481, 145501, 148249, 167443, 183611, 200597, 205327, 269341, 286381, 425443, 514229, 632473, 665677] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table22 : ∀ p ∈ ([922741, 1028773, 1302869, 2040193, 2454643, 4030993, 5918111, 6376021, 7464799, 7540453, 21532501, 24155233, 29134601, 35239681, 51166279, 230686501] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (922741,14,20,[2, 2, 3, 5, 7, 13, 13, 13]),
    (1028773,2,20,[2, 2, 3, 3, 17, 41, 41]),
    (1302869,2,21,[2, 2, 7, 19, 31, 79]),
    (2040193,10,21,[2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 23]),
    (2454643,2,22,[2, 3, 3, 31, 53, 83]),
    (4030993,10,22,[2, 2, 2, 2, 3, 3, 3, 7, 31, 43]),
    (5918111,17,23,[2, 5, 11, 11, 67, 73]),
    (6376021,2,23,[2, 2, 3, 5, 7, 17, 19, 47]),
    (7464799,3,23,[2, 3, 3, 3, 3, 11, 59, 71]),
    (7540453,6,23,[2, 2, 3, 3, 3, 3, 17, 37, 37]),
    (21532501,6,25,[2, 2, 3, 3, 3, 5, 5, 5, 5, 11, 29]),
    (24155233,10,25,[2, 2, 2, 2, 2, 3, 17, 19, 19, 41]),
    (29134601,3,25,[2, 2, 2, 5, 5, 11, 17, 19, 41]),
    (35239681,17,26,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 19, 23]),
    (51166279,3,26,[2, 3, 3, 19, 41, 41, 89]),
    (230686501,7,28,[2, 2, 3, 5, 5, 5, 11, 11, 31, 41])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [922741, 1028773, 1302869, 2040193, 2454643, 4030993, 5918111, 6376021, 7464799, 7540453, 21532501, 24155233, 29134601, 35239681, 51166279, 230686501] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table23 : ∀ p ∈ ([261399601, 10749957121] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (261399601,31,28,[2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 23, 41]),
    (10749957121,13,34,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 7, 23, 23])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 23, 41] : List ℕ),p.Prime := by
    exact prime_subset _ table0 (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 23, 41] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [261399601, 10749957121] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table24 : ∀ p ∈ ([227, 263, 347, 359, 383, 467, 479, 503, 509, 557, 563, 587, 607, 619, 653, 773] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (227,2,8,[2, 113]),
    (263,5,9,[2, 131]),
    (347,2,9,[2, 173]),
    (359,7,9,[2, 179]),
    (383,5,9,[2, 191]),
    (467,2,9,[2, 233]),
    (479,13,9,[2, 239]),
    (503,5,9,[2, 251]),
    (509,2,9,[2, 2, 127]),
    (557,2,10,[2, 2, 139]),
    (563,2,10,[2, 281]),
    (587,2,10,[2, 293]),
    (607,3,10,[2, 3, 101]),
    (619,2,10,[2, 3, 103]),
    (653,2,10,[2, 2, 163]),
    (773,2,10,[2, 2, 193])]
  have prev : ∀ p ∈ ([2, 3, 101, 103, 113, 127, 131, 139, 163, 173, 179, 191, 193, 233, 239, 251, 281, 293] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 table3))) (by decide +kernel)
  have cert := extend_table [2, 3, 101, 103, 113, 127, 131, 139, 163, 173, 179, 191, 193, 233, 239, 251, 281, 293] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [227, 263, 347, 359, 383, 467, 479, 503, 509, 557, 563, 587, 607, 619, 653, 773] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table25 : ∀ p ∈ ([787, 797, 823, 839, 863, 907, 983, 1031, 1087, 1091, 1097, 1109, 1187, 1193, 1213, 1229] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (787,2,10,[2, 3, 131]),
    (797,2,10,[2, 2, 199]),
    (823,3,10,[2, 3, 137]),
    (839,11,10,[2, 419]),
    (863,5,10,[2, 431]),
    (907,2,10,[2, 3, 151]),
    (983,5,10,[2, 491]),
    (1031,14,11,[2, 5, 103]),
    (1087,3,11,[2, 3, 181]),
    (1091,2,11,[2, 5, 109]),
    (1097,3,11,[2, 2, 2, 137]),
    (1109,2,11,[2, 2, 277]),
    (1187,2,11,[2, 593]),
    (1193,3,11,[2, 2, 2, 149]),
    (1213,2,11,[2, 2, 3, 101]),
    (1229,2,11,[2, 2, 307])]
  have prev : ∀ p ∈ ([2, 3, 5, 101, 103, 109, 131, 137, 149, 151, 181, 199, 277, 307, 419, 431, 491, 593] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 table5))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 101, 103, 109, 131, 137, 149, 151, 181, 199, 277, 307, 419, 431, 491, 593] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [787, 797, 823, 839, 863, 907, 983, 1031, 1087, 1091, 1097, 1109, 1187, 1193, 1213, 1229] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table26 : ∀ p ∈ ([1237, 1319, 1447, 1493, 1543, 1583, 1627, 1637, 1663, 1669, 1699, 1733, 1811, 1823, 1867, 1907] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1237,2,11,[2, 2, 3, 103]),
    (1319,13,11,[2, 659]),
    (1447,3,11,[2, 3, 241]),
    (1493,2,11,[2, 2, 373]),
    (1543,5,11,[2, 3, 257]),
    (1583,5,11,[2, 7, 113]),
    (1627,3,11,[2, 3, 271]),
    (1637,2,11,[2, 2, 409]),
    (1663,3,11,[2, 3, 277]),
    (1669,2,11,[2, 2, 3, 139]),
    (1699,3,11,[2, 3, 283]),
    (1733,2,11,[2, 2, 433]),
    (1811,6,11,[2, 5, 181]),
    (1823,5,11,[2, 911]),
    (1867,2,11,[2, 3, 311]),
    (1907,2,11,[2, 953])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 103, 113, 139, 181, 241, 257, 271, 277, 283, 311, 373, 409, 433, 659, 911, 953] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 table7)))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 103, 113, 139, 181, 241, 257, 271, 277, 283, 311, 373, 409, 433, 659, 911, 953] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1237, 1319, 1447, 1493, 1543, 1583, 1627, 1637, 1663, 1669, 1699, 1733, 1811, 1823, 1867, 1907] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table27 : ∀ p ∈ ([1913, 1931, 1949, 2027, 2111, 2141, 2153, 2207, 2287, 2293, 2383, 2399, 2411, 2417, 2447, 2579] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1913,3,11,[2, 2, 2, 239]),
    (1931,2,11,[2, 5, 193]),
    (1949,2,11,[2, 2, 487]),
    (2027,2,11,[2, 1013]),
    (2111,7,12,[2, 5, 211]),
    (2141,2,12,[2, 2, 5, 107]),
    (2153,3,12,[2, 2, 2, 269]),
    (2207,5,12,[2, 1103]),
    (2287,19,12,[2, 3, 3, 127]),
    (2293,2,12,[2, 2, 3, 191]),
    (2383,5,12,[2, 3, 397]),
    (2399,11,12,[2, 11, 109]),
    (2411,6,12,[2, 5, 241]),
    (2417,3,12,[2, 2, 2, 2, 151]),
    (2447,5,12,[2, 1223]),
    (2579,2,12,[2, 1289])]
  have prev : ∀ p ∈ ([2, 3, 5, 11, 107, 109, 127, 151, 191, 193, 211, 239, 241, 269, 397, 487, 1013, 1103, 1223, 1289] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table7 (prime_append table8 table9))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 11, 107, 109, 127, 151, 191, 193, 211, 239, 241, 269, 397, 487, 1013, 1103, 1223, 1289] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1913, 1931, 1949, 2027, 2111, 2141, 2153, 2207, 2287, 2293, 2383, 2399, 2411, 2417, 2447, 2579] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table28 : ∀ p ∈ ([2617, 2677, 2693, 2713, 2767, 2819, 2897, 2957, 3253, 3323, 3347, 3463, 3491, 3533, 3557, 3581] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (2617,5,12,[2, 2, 2, 3, 109]),
    (2677,2,12,[2, 2, 3, 223]),
    (2693,2,12,[2, 2, 673]),
    (2713,5,12,[2, 2, 2, 3, 113]),
    (2767,3,12,[2, 3, 461]),
    (2819,2,12,[2, 1409]),
    (2897,3,12,[2, 2, 2, 2, 181]),
    (2957,2,12,[2, 2, 739]),
    (3253,2,12,[2, 2, 3, 271]),
    (3323,2,12,[2, 11, 151]),
    (3347,2,12,[2, 7, 239]),
    (3463,3,12,[2, 3, 577]),
    (3491,2,12,[2, 5, 349]),
    (3533,2,12,[2, 2, 883]),
    (3557,2,12,[2, 2, 7, 127]),
    (3581,2,12,[2, 2, 5, 179])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 109, 113, 127, 151, 179, 181, 223, 239, 271, 349, 461, 577, 673, 739, 883, 1409] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table6 (prime_append table7 table9)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 109, 113, 127, 151, 179, 181, 223, 239, 271, 349, 461, 577, 673, 739, 883, 1409] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [2617, 2677, 2693, 2713, 2767, 2819, 2897, 2957, 3253, 3323, 3347, 3463, 3491, 3533, 3557, 3581] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table29 : ∀ p ∈ ([3583, 3671, 3677, 3733, 3769, 3779, 3803, 3947, 3967, 4243, 4253, 4297, 4363, 4373, 4519, 4793] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (3583,3,12,[2, 3, 3, 199]),
    (3671,13,12,[2, 5, 367]),
    (3677,2,12,[2, 2, 919]),
    (3733,2,12,[2, 2, 3, 311]),
    (3769,7,12,[2, 2, 2, 3, 157]),
    (3779,2,12,[2, 1889]),
    (3803,2,12,[2, 1901]),
    (3947,2,12,[2, 1973]),
    (3967,6,12,[2, 3, 661]),
    (4243,2,13,[2, 3, 7, 101]),
    (4253,2,13,[2, 2, 1063]),
    (4297,5,13,[2, 2, 2, 3, 179]),
    (4363,2,13,[2, 3, 727]),
    (4373,2,13,[2, 2, 1093]),
    (4519,3,13,[2, 3, 3, 251]),
    (4793,3,13,[2, 2, 2, 599])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 101, 157, 179, 199, 251, 311, 367, 599, 661, 727, 919, 1063, 1093, 1889, 1901, 1973] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table5 (prime_append table6 (prime_append table7 (prime_append table8 table11)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 101, 157, 179, 199, 251, 311, 367, 599, 661, 727, 919, 1063, 1093, 1889, 1901, 1973] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [3583, 3671, 3677, 3733, 3769, 3779, 3803, 3947, 3967, 4243, 4253, 4297, 4363, 4373, 4519, 4793] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table30 : ∀ p ∈ ([4871, 4933, 4943, 5197, 5417, 5431, 5557, 5651, 5683, 5693, 5779, 5791, 5843, 5867, 6131, 6199] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (4871,11,13,[2, 5, 487]),
    (4933,2,13,[2, 2, 3, 3, 137]),
    (4943,7,13,[2, 7, 353]),
    (5197,7,13,[2, 2, 3, 433]),
    (5417,3,13,[2, 2, 2, 677]),
    (5431,3,13,[2, 3, 5, 181]),
    (5557,2,13,[2, 2, 3, 463]),
    (5651,2,13,[2, 5, 5, 113]),
    (5683,2,13,[2, 3, 947]),
    (5693,2,13,[2, 2, 1423]),
    (5779,2,13,[2, 3, 3, 3, 107]),
    (5791,6,13,[2, 3, 5, 193]),
    (5843,2,13,[2, 23, 127]),
    (5867,5,13,[2, 7, 419]),
    (6131,2,13,[2, 5, 613]),
    (6199,3,13,[2, 3, 1033])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 23, 107, 113, 127, 137, 181, 193, 353, 419, 433, 463, 487, 613, 677, 947, 1033, 1423] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table7 (prime_append table8 table9)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 23, 107, 113, 127, 137, 181, 193, 353, 419, 433, 463, 487, 613, 677, 947, 1033, 1423] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [4871, 4933, 4943, 5197, 5417, 5431, 5557, 5651, 5683, 5693, 5779, 5791, 5843, 5867, 6131, 6199] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table31 : ∀ p ∈ ([6311, 6379, 6389, 6673, 6737, 6781, 6823, 6869, 6907, 6911, 6949, 6991, 7219, 7487, 7589, 7691] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (6311,7,13,[2, 5, 631]),
    (6379,2,13,[2, 3, 1063]),
    (6389,2,13,[2, 2, 1597]),
    (6673,5,13,[2, 2, 2, 2, 3, 139]),
    (6737,3,13,[2, 2, 2, 2, 421]),
    (6781,2,13,[2, 2, 3, 5, 113]),
    (6823,3,13,[2, 3, 3, 379]),
    (6869,2,13,[2, 2, 17, 101]),
    (6907,2,13,[2, 3, 1151]),
    (6911,7,13,[2, 5, 691]),
    (6949,2,13,[2, 2, 3, 3, 193]),
    (6991,6,13,[2, 3, 5, 233]),
    (7219,2,13,[2, 3, 3, 401]),
    (7487,5,13,[2, 19, 197]),
    (7589,2,13,[2, 2, 7, 271]),
    (7691,2,13,[2, 5, 769])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 17, 19, 101, 113, 139, 193, 197, 233, 271, 379, 401, 421, 631, 691, 769, 1063, 1151, 1597] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table6 (prime_append table8 table10)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 17, 19, 101, 113, 139, 193, 197, 233, 271, 379, 401, 421, 631, 691, 769, 1063, 1151, 1597] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [6311, 6379, 6389, 6673, 6737, 6781, 6823, 6869, 6907, 6911, 6949, 6991, 7219, 7487, 7589, 7691] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table32 : ∀ p ∈ ([8081, 8089, 8117, 8573, 8647, 8803, 8941, 8951, 9041, 9091, 9221, 9377, 9391, 9851, 9907, 10037] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (8081,3,13,[2, 2, 2, 2, 5, 101]),
    (8089,17,13,[2, 2, 2, 3, 337]),
    (8117,2,13,[2, 2, 2029]),
    (8573,2,14,[2, 2, 2143]),
    (8647,3,14,[2, 3, 11, 131]),
    (8803,2,14,[2, 3, 3, 3, 163]),
    (8941,6,14,[2, 2, 3, 5, 149]),
    (8951,13,14,[2, 5, 5, 179]),
    (9041,3,14,[2, 2, 2, 2, 5, 113]),
    (9091,3,14,[2, 3, 3, 5, 101]),
    (9221,2,14,[2, 2, 5, 461]),
    (9377,3,14,[2, 2, 2, 2, 2, 293]),
    (9391,3,14,[2, 3, 5, 313]),
    (9851,2,14,[2, 5, 5, 197]),
    (9907,2,14,[2, 3, 13, 127]),
    (10037,2,14,[2, 2, 13, 193])]
  have prev : ∀ p ∈ ([2, 3, 5, 11, 13, 101, 113, 127, 131, 149, 163, 179, 193, 197, 293, 313, 337, 461, 2029, 2143] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 table11))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 11, 13, 101, 113, 127, 131, 149, 163, 179, 193, 197, 293, 313, 337, 461, 2029, 2143] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [8081, 8089, 8117, 8573, 8647, 8803, 8941, 8951, 9041, 9091, 9221, 9377, 9391, 9851, 9907, 10037] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table33 : ∀ p ∈ ([10111, 10883, 10889, 11057, 11549, 11987, 12049, 12491, 12671, 12893, 12911, 13291, 13591, 13829, 13841, 13883] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (10111,12,14,[2, 3, 5, 337]),
    (10883,2,14,[2, 5441]),
    (10889,3,14,[2, 2, 2, 1361]),
    (11057,3,14,[2, 2, 2, 2, 691]),
    (11549,2,14,[2, 2, 2887]),
    (11987,2,14,[2, 13, 461]),
    (12049,13,14,[2, 2, 2, 2, 3, 251]),
    (12491,2,14,[2, 5, 1249]),
    (12671,14,14,[2, 5, 7, 181]),
    (12893,3,14,[2, 2, 11, 293]),
    (12911,23,14,[2, 5, 1291]),
    (13291,2,14,[2, 3, 5, 443]),
    (13591,3,14,[2, 3, 3, 5, 151]),
    (13829,2,14,[2, 2, 3457]),
    (13841,6,14,[2, 2, 2, 2, 5, 173]),
    (13883,2,14,[2, 11, 631])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 151, 173, 181, 251, 293, 337, 443, 461, 631, 691, 1249, 1291, 1361, 2887, 3457, 5441] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table6 (prime_append table8 (prime_append table9 (prime_append table13 table15)))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 151, 173, 181, 251, 293, 337, 443, 461, 631, 691, 1249, 1291, 1361, 2887, 3457, 5441] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [10111, 10883, 10889, 11057, 11549, 11987, 12049, 12491, 12671, 12893, 12911, 13291, 13591, 13829, 13841, 13883] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table34 : ∀ p ∈ ([13907, 13963, 14461, 15013, 15031, 15349, 16249, 16573, 16787, 17627, 17669, 17683, 19031, 19861, 19913, 20509] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (13907,2,14,[2, 17, 409]),
    (13963,3,14,[2, 3, 13, 179]),
    (14461,2,14,[2, 2, 3, 5, 241]),
    (15013,2,14,[2, 2, 3, 3, 3, 139]),
    (15031,3,14,[2, 3, 3, 5, 167]),
    (15349,2,14,[2, 2, 3, 1279]),
    (16249,17,14,[2, 2, 2, 3, 677]),
    (16573,2,15,[2, 2, 3, 1381]),
    (16787,2,15,[2, 7, 11, 109]),
    (17627,2,15,[2, 7, 1259]),
    (17669,2,15,[2, 2, 7, 631]),
    (17683,5,15,[2, 3, 7, 421]),
    (19031,11,15,[2, 5, 11, 173]),
    (19861,11,15,[2, 2, 3, 5, 331]),
    (19913,3,15,[2, 2, 2, 19, 131]),
    (20509,2,15,[2, 2, 3, 1709])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 109, 131, 139, 167, 173, 179, 241, 331, 409, 421, 631, 677, 1259, 1279, 1381, 1709] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table8 (prime_append table9 table10)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 109, 131, 139, 167, 173, 179, 241, 331, 409, 421, 631, 677, 1259, 1279, 1381, 1709] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [13907, 13963, 14461, 15013, 15031, 15349, 16249, 16573, 16787, 17627, 17669, 17683, 19031, 19861, 19913, 20509] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table35 : ∀ p ∈ ([21481, 23473, 23677, 24083, 24793, 25657, 26003, 26111, 26431, 26669, 28657, 29063, 29437, 32443, 33179, 33247] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (21481,13,15,[2, 2, 2, 3, 5, 179]),
    (23473,5,15,[2, 2, 2, 2, 3, 3, 163]),
    (23677,5,15,[2, 2, 3, 1973]),
    (24083,2,15,[2, 12041]),
    (24793,5,15,[2, 2, 2, 3, 1033]),
    (25657,5,15,[2, 2, 2, 3, 1069]),
    (26003,2,15,[2, 13001]),
    (26111,7,15,[2, 5, 7, 373]),
    (26431,3,15,[2, 3, 5, 881]),
    (26669,2,15,[2, 2, 59, 113]),
    (28657,5,15,[2, 2, 2, 2, 3, 3, 199]),
    (29063,10,15,[2, 11, 1321]),
    (29437,2,15,[2, 2, 3, 11, 223]),
    (32443,2,15,[2, 3, 5407]),
    (33179,2,16,[2, 53, 313]),
    (33247,5,16,[2, 3, 3, 1847])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 53, 59, 113, 163, 179, 199, 223, 313, 373, 881, 1033, 1069, 1321, 1847, 1973, 5407, 12041, 13001] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table7 (prime_append table8 (prime_append table9 (prime_append table11 (prime_append table15 table17))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 53, 59, 113, 163, 179, 199, 223, 313, 373, 881, 1033, 1069, 1321, 1847, 1973, 5407, 12041, 13001] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [21481, 23473, 23677, 24083, 24793, 25657, 26003, 26111, 26431, 26669, 28657, 29063, 29437, 32443, 33179, 33247] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table36 : ∀ p ∈ ([35527, 35863, 37561, 38653, 38791, 39043, 39239, 40763, 42101, 46447, 47681, 51721, 52709, 54503, 54833, 57973] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (35527,3,16,[2, 3, 31, 191]),
    (35863,3,16,[2, 3, 43, 139]),
    (37561,11,16,[2, 2, 2, 3, 5, 313]),
    (38653,2,16,[2, 2, 3, 3221]),
    (38791,6,16,[2, 3, 3, 5, 431]),
    (39043,2,16,[2, 3, 3, 3, 3, 241]),
    (39239,7,16,[2, 23, 853]),
    (40763,2,16,[2, 89, 229]),
    (42101,2,16,[2, 2, 5, 5, 421]),
    (46447,3,16,[2, 3, 7741]),
    (47681,3,16,[2, 2, 2, 2, 2, 2, 5, 149]),
    (51721,7,16,[2, 2, 2, 3, 5, 431]),
    (52709,2,16,[2, 2, 13177]),
    (54503,7,16,[2, 7, 17, 229]),
    (54833,3,16,[2, 2, 2, 2, 23, 149]),
    (57973,5,16,[2, 2, 3, 4831])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 17, 23, 31, 43, 89, 139, 149, 191, 229, 241, 313, 421, 431, 853, 3221, 4831, 7741, 13177] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table6 (prime_append table13 (prime_append table15 (prime_append table16 table17))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 17, 23, 31, 43, 89, 139, 149, 191, 229, 241, 313, 421, 431, 853, 3221, 4831, 7741, 13177] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [35527, 35863, 37561, 38653, 38791, 39043, 39239, 40763, 42101, 46447, 47681, 51721, 52709, 54503, 54833, 57973] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table37 : ∀ p ∈ ([58109, 58537, 59369, 60497, 63443, 65633, 67589, 71143, 71287, 72313, 72977, 74779, 76259, 77263, 80849, 81817] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (58109,2,16,[2, 2, 73, 199]),
    (58537,7,16,[2, 2, 2, 3, 3, 3, 271]),
    (59369,3,16,[2, 2, 2, 41, 181]),
    (60497,3,16,[2, 2, 2, 2, 19, 199]),
    (63443,2,16,[2, 31721]),
    (65633,3,17,[2, 2, 2, 2, 2, 7, 293]),
    (67589,2,17,[2, 2, 61, 277]),
    (71143,6,17,[2, 3, 71, 167]),
    (71287,3,17,[2, 3, 109, 109]),
    (72313,5,17,[2, 2, 2, 3, 23, 131]),
    (72977,3,17,[2, 2, 2, 2, 4561]),
    (74779,2,17,[2, 3, 11, 11, 103]),
    (76259,2,17,[2, 7, 13, 419]),
    (77263,5,17,[2, 3, 79, 163]),
    (80849,3,17,[2, 2, 2, 2, 31, 163]),
    (81817,5,17,[2, 2, 2, 3, 7, 487])]
  have prev : ∀ p ∈ ([2, 3, 7, 11, 13, 19, 23, 31, 41, 61, 71, 73, 79, 103, 109, 131, 163, 167, 181, 199, 271, 277, 293, 419, 487, 4561, 31721] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table14 table19)))))) (by decide +kernel)
  have cert := extend_table [2, 3, 7, 11, 13, 19, 23, 31, 41, 61, 71, 73, 79, 103, 109, 131, 163, 167, 181, 199, 271, 277, 293, 419, 487, 4561, 31721] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [58109, 58537, 59369, 60497, 63443, 65633, 67589, 71143, 71287, 72313, 72977, 74779, 76259, 77263, 80849, 81817] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table38 : ∀ p ∈ ([83557, 86729, 91373, 93487, 96851, 97843, 100787, 102013, 102539, 103919, 106213, 106993, 107857, 116687, 116849, 124673] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (83557,2,17,[2, 2, 3, 3, 11, 211]),
    (86729,3,17,[2, 2, 2, 37, 293]),
    (91373,3,17,[2, 2, 53, 431]),
    (93487,6,17,[2, 3, 15581]),
    (96851,2,17,[2, 5, 5, 13, 149]),
    (97843,2,17,[2, 3, 23, 709]),
    (100787,2,17,[2, 7, 23, 313]),
    (102013,5,17,[2, 2, 3, 8501]),
    (102539,2,17,[2, 167, 307]),
    (103919,7,17,[2, 223, 233]),
    (106213,2,17,[2, 2, 3, 53, 167]),
    (106993,5,17,[2, 2, 2, 2, 3, 3, 743]),
    (107857,5,17,[2, 2, 2, 2, 3, 3, 7, 107]),
    (116687,5,17,[2, 41, 1423]),
    (116849,3,17,[2, 2, 2, 2, 67, 109]),
    (124673,3,17,[2, 2, 2, 2, 2, 2, 2, 2, 487])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 23, 37, 41, 53, 67, 107, 109, 149, 167, 211, 223, 233, 293, 307, 313, 431, 487, 709, 743, 1423, 8501, 15581] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table6 (prime_append table9 (prime_append table16 table18)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 23, 37, 41, 53, 67, 107, 109, 149, 167, 211, 223, 233, 293, 307, 313, 431, 487, 709, 743, 1423, 8501, 15581] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [83557, 86729, 91373, 93487, 96851, 97843, 100787, 102013, 102539, 103919, 106213, 106993, 107857, 116687, 116849, 124673] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table39 : ∀ p ∈ ([125659, 128159, 131317, 132439, 134353, 140983, 144577, 147253, 148693, 151247, 153589, 155009, 158407, 160387, 162263, 177209] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (125659,10,17,[2, 3, 3, 3, 13, 179]),
    (128159,11,17,[2, 139, 461]),
    (131317,6,18,[2, 2, 3, 31, 353]),
    (132439,3,18,[2, 3, 22073]),
    (134353,10,18,[2, 2, 2, 2, 3, 3, 3, 311]),
    (140983,5,18,[2, 3, 23497]),
    (144577,5,18,[2, 2, 2, 2, 2, 2, 3, 3, 251]),
    (147253,2,18,[2, 2, 3, 7, 1753]),
    (148693,5,18,[2, 2, 3, 12391]),
    (151247,5,18,[2, 47, 1609]),
    (153589,2,18,[2, 2, 3, 12799]),
    (155009,3,18,[2, 2, 2, 2, 2, 2, 2, 7, 173]),
    (158407,3,18,[2, 3, 17, 1553]),
    (160387,2,18,[2, 3, 26731]),
    (162263,5,18,[2, 81131]),
    (177209,6,18,[2, 2, 2, 17, 1303])]
  have prev : ∀ p ∈ ([2, 3, 7, 13, 17, 31, 47, 139, 173, 179, 251, 311, 353, 461, 1303, 1553, 1609, 1753, 12391, 12799, 22073, 23497, 26731, 81131] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table9 (prime_append table10 (prime_append table17 (prime_append table18 (prime_append table19 table20)))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 7, 13, 17, 31, 47, 139, 173, 179, 251, 311, 353, 461, 1303, 1553, 1609, 1753, 12391, 12799, 22073, 23497, 26731, 81131] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [125659, 128159, 131317, 132439, 134353, 140983, 144577, 147253, 148693, 151247, 153589, 155009, 158407, 160387, 162263, 177209] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table40 : ∀ p ∈ ([179957, 181031, 186377, 187763, 187907, 192323, 206477, 216899, 219311, 243587, 244567, 251437, 258949, 265241, 273433, 274349] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (179957,2,18,[2, 2, 7, 6427]),
    (181031,14,18,[2, 5, 43, 421]),
    (186377,3,18,[2, 2, 2, 23297]),
    (187763,2,18,[2, 269, 349]),
    (187907,2,18,[2, 47, 1999]),
    (192323,2,18,[2, 13, 13, 569]),
    (206477,2,18,[2, 2, 41, 1259]),
    (216899,2,18,[2, 11, 9859]),
    (219311,11,18,[2, 5, 7, 13, 241]),
    (243587,2,18,[2, 7, 127, 137]),
    (244567,5,18,[2, 3, 3, 3, 7, 647]),
    (251437,2,18,[2, 2, 3, 23, 911]),
    (258949,6,18,[2, 2, 3, 3, 7193]),
    (265241,3,19,[2, 2, 2, 5, 19, 349]),
    (273433,5,19,[2, 2, 2, 3, 11393]),
    (274349,2,19,[2, 2, 107, 641])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 19, 23, 41, 43, 47, 107, 127, 137, 241, 269, 349, 421, 569, 641, 647, 911, 1259, 1999, 6427, 7193, 9859, 11393, 23297] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table7 (prime_append table8 (prime_append table11 (prime_append table15 (prime_append table16 (prime_append table17 table19)))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 19, 23, 41, 43, 47, 107, 127, 137, 241, 269, 349, 421, 569, 641, 647, 911, 1259, 1999, 6427, 7193, 9859, 11393, 23297] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [179957, 181031, 186377, 187763, 187907, 192323, 206477, 216899, 219311, 243587, 244567, 251437, 258949, 265241, 273433, 274349] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table41 : ∀ p ∈ ([275449, 277891, 281797, 298607, 313777, 328837, 342679, 345889, 365567, 368077, 390479, 411241, 423557, 471193, 495323, 512593] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (275449,7,19,[2, 2, 2, 3, 23, 499]),
    (277891,2,19,[2, 3, 5, 59, 157]),
    (281797,5,19,[2, 2, 3, 23, 1021]),
    (298607,5,19,[2, 7, 7, 11, 277]),
    (313777,5,19,[2, 2, 2, 2, 3, 3, 2179]),
    (328837,2,19,[2, 2, 3, 67, 409]),
    (342679,3,19,[2, 3, 7, 41, 199]),
    (345889,14,19,[2, 2, 2, 2, 2, 3, 3, 1201]),
    (365567,5,19,[2, 47, 3889]),
    (368077,2,19,[2, 2, 3, 37, 829]),
    (390479,11,19,[2, 11, 17749]),
    (411241,7,19,[2, 2, 2, 3, 5, 23, 149]),
    (423557,2,19,[2, 2, 7, 7, 2161]),
    (471193,5,19,[2, 2, 2, 3, 29, 677]),
    (495323,2,19,[2, 167, 1483]),
    (512593,15,19,[2, 2, 2, 2, 3, 59, 181])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 23, 29, 37, 41, 47, 59, 67, 149, 157, 167, 181, 199, 277, 409, 499, 677, 829, 1021, 1201, 1483, 2161, 2179, 3889, 17749] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table4 (prime_append table5 (prime_append table6 (prime_append table7 (prime_append table8 (prime_append table10 (prime_append table11 (prime_append table14 table18))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 23, 29, 37, 41, 47, 59, 67, 149, 157, 167, 181, 199, 277, 409, 499, 677, 829, 1021, 1201, 1483, 2161, 2179, 3889, 17749] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [275449, 277891, 281797, 298607, 313777, 328837, 342679, 345889, 365567, 368077, 390479, 411241, 423557, 471193, 495323, 512593] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table42 : ∀ p ∈ ([517717, 518261, 546017, 546869, 570601, 581393, 624737, 638023, 639679, 696533, 787357, 801989, 830003, 854039, 863179, 865121] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (517717,2,19,[2, 2, 3, 3, 73, 197]),
    (518261,2,19,[2, 2, 5, 25913]),
    (546017,3,20,[2, 2, 2, 2, 2, 113, 151]),
    (546869,2,20,[2, 2, 7, 19531]),
    (570601,14,20,[2, 2, 2, 3, 3, 5, 5, 317]),
    (581393,3,20,[2, 2, 2, 2, 7, 29, 179]),
    (624737,5,20,[2, 2, 2, 2, 2, 7, 2789]),
    (638023,3,20,[2, 3, 7, 11, 1381]),
    (639679,3,20,[2, 3, 13, 59, 139]),
    (696533,2,20,[2, 2, 23, 67, 113]),
    (787357,2,20,[2, 2, 3, 3, 21871]),
    (801989,2,20,[2, 2, 11, 11, 1657]),
    (830003,2,20,[2, 613, 677]),
    (854039,7,20,[2, 167, 2557]),
    (863179,11,20,[2, 3, 293, 491]),
    (865121,3,20,[2, 2, 2, 2, 2, 5, 5407])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 23, 29, 59, 67, 73, 113, 139, 151, 167, 179, 197, 293, 317, 491, 613, 677, 1381, 1657, 2557, 2789, 5407, 19531, 21871, 25913] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table9 (prime_append table10 (prime_append table12 (prime_append table15 (prime_append table18 table19))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 23, 29, 59, 67, 73, 113, 139, 151, 167, 179, 197, 293, 317, 491, 613, 677, 1381, 1657, 2557, 2789, 5407, 19531, 21871, 25913] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [517717, 518261, 546017, 546869, 570601, 581393, 624737, 638023, 639679, 696533, 787357, 801989, 830003, 854039, 863179, 865121] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table43 : ∀ p ∈ ([950479, 988681, 993397, 1004659, 1136869, 1140577, 1188263, 1475137, 1550819, 1980941, 2233951, 2268221, 2492821, 2517127, 2529893, 2552659] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (950479,6,20,[2, 3, 157, 1009]),
    (988681,13,20,[2, 2, 2, 3, 5, 7, 11, 107]),
    (993397,2,20,[2, 2, 3, 19, 4357]),
    (1004659,3,20,[2, 3, 167443]),
    (1136869,2,21,[2, 2, 3, 211, 449]),
    (1140577,5,21,[2, 2, 2, 2, 2, 3, 109, 109]),
    (1188263,5,21,[2, 41, 43, 337]),
    (1475137,7,21,[2, 2, 2, 2, 2, 2, 3, 3, 13, 197]),
    (1550819,2,21,[2, 19, 37, 1103]),
    (1980941,3,21,[2, 2, 5, 13, 19, 401]),
    (2233951,12,22,[2, 3, 5, 5, 53, 281]),
    (2268221,2,22,[2, 2, 5, 19, 47, 127]),
    (2492821,2,22,[2, 2, 3, 3, 5, 11, 1259]),
    (2517127,3,22,[2, 3, 443, 947]),
    (2529893,2,22,[2, 2, 632473]),
    (2552659,2,22,[2, 3, 425443])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 19, 37, 41, 43, 47, 53, 107, 109, 127, 157, 197, 211, 281, 337, 401, 443, 449, 947, 1009, 1103, 1259, 4357, 167443, 425443, 632473] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table7 (prime_append table8 (prime_append table14 table21)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 19, 37, 41, 43, 47, 53, 107, 109, 127, 157, 197, 211, 281, 337, 401, 443, 449, 947, 1009, 1103, 1259, 4357, 167443, 425443, 632473] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [950479, 988681, 993397, 1004659, 1136869, 1140577, 1188263, 1475137, 1550819, 1980941, 2233951, 2268221, 2492821, 2517127, 2529893, 2552659] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table44 : ∀ p ∈ ([2568509, 2851399, 2851441, 2892403, 2985751, 3011711, 3382991, 3400123, 3531233, 3603659, 3759433, 4111487, 4832521, 4991123, 5000423, 5234213] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (2568509,2,22,[2, 2, 283, 2269]),
    (2851399,3,22,[2, 3, 3, 11, 14401]),
    (2851441,7,22,[2, 2, 2, 2, 3, 5, 109, 109]),
    (2892403,2,22,[2, 3, 3, 3, 29, 1847]),
    (2985751,6,22,[2, 3, 3, 5, 5, 5, 1327]),
    (3011711,29,22,[2, 5, 13, 23167]),
    (3382991,23,22,[2, 5, 13, 53, 491]),
    (3400123,11,22,[2, 3, 11, 51517]),
    (3531233,3,22,[2, 2, 2, 2, 2, 163, 677]),
    (3603659,2,22,[2, 43, 41903]),
    (3759433,10,22,[2, 2, 2, 3, 31, 31, 163]),
    (4111487,5,22,[2, 19, 257, 421]),
    (4832521,23,23,[2, 2, 2, 3, 5, 7, 11, 523]),
    (4991123,2,23,[2, 83, 107, 281]),
    (5000423,7,23,[2, 7, 251, 1423]),
    (5234213,2,23,[2, 2, 1063, 1231])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 19, 29, 31, 43, 53, 83, 107, 109, 163, 251, 257, 281, 283, 421, 491, 523, 677, 1063, 1231, 1327, 1423, 1847, 2269, 14401, 23167, 41903, 51517] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table8 (prime_append table9 (prime_append table11 (prime_append table12 (prime_append table17 (prime_append table19 table20)))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 19, 29, 31, 43, 53, 83, 107, 109, 163, 251, 257, 281, 283, 421, 491, 523, 677, 1063, 1231, 1327, 1423, 1847, 2269, 14401, 23167, 41903, 51517] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [2568509, 2851399, 2851441, 2892403, 2985751, 3011711, 3382991, 3400123, 3531233, 3603659, 3759433, 4111487, 4832521, 4991123, 5000423, 5234213] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table45 : ∀ p ∈ ([5442109, 6168709, 6222049, 6637447, 6933893, 7361423, 8159747, 8555831, 8590391, 9375829, 9445043, 10707187, 10956541, 11201059, 12078881, 12154117] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (5442109,6,23,[2, 2, 3, 7, 17, 37, 103]),
    (6168709,6,23,[2, 2, 3, 3, 7, 7, 13, 269]),
    (6222049,13,23,[2, 2, 2, 2, 2, 3, 7, 47, 197]),
    (6637447,6,23,[2, 3, 3, 17, 109, 199]),
    (6933893,2,23,[2, 2, 7, 7, 17, 2081]),
    (7361423,5,23,[2, 47, 71, 1103]),
    (8159747,2,23,[2, 7, 71, 8209]),
    (8555831,11,24,[2, 5, 317, 2699]),
    (8590391,38,24,[2, 5, 151, 5689]),
    (9375829,2,24,[2, 2, 3, 7, 11, 73, 139]),
    (9445043,2,24,[2, 23, 205327]),
    (10707187,2,24,[2, 3, 7, 7, 79, 461]),
    (10956541,10,24,[2, 2, 3, 5, 7, 19, 1373]),
    (11201059,2,24,[2, 3, 3, 3, 11, 109, 173]),
    (12078881,3,24,[2, 2, 2, 2, 2, 5, 11, 6863]),
    (12154117,5,24,[2, 2, 3, 13, 17, 4583])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 47, 71, 73, 79, 103, 109, 139, 151, 173, 197, 199, 269, 317, 461, 1103, 1373, 2081, 2699, 4583, 5689, 6863, 8209, 205327] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table8 (prime_append table9 (prime_append table11 (prime_append table12 (prime_append table14 (prime_append table15 (prime_append table16 table21)))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 47, 71, 73, 79, 103, 109, 139, 151, 173, 197, 199, 269, 317, 461, 1103, 1373, 2081, 2699, 4583, 5689, 6863, 8209, 205327] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [5442109, 6168709, 6222049, 6637447, 6933893, 7361423, 8159747, 8555831, 8590391, 9375829, 9445043, 10707187, 10956541, 11201059, 12078881, 12154117] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table46 : ∀ p ∈ ([12740489, 12959543, 13051873, 14889869, 14930263, 15176501, 15968159, 17032201, 18120287, 18810403, 27649073, 28540411, 32585593, 35081611, 38627653, 39087703] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (12740489,3,24,[2, 2, 2, 19, 79, 1061]),
    (12959543,5,24,[2, 17, 67, 5689]),
    (13051873,5,24,[2, 2, 2, 2, 2, 3, 3, 45319]),
    (14889869,10,24,[2, 2, 7, 43, 83, 149]),
    (14930263,3,24,[2, 3, 3, 103, 8053]),
    (15176501,3,24,[2, 2, 5, 5, 5, 127, 239]),
    (15968159,7,24,[2, 53, 199, 757]),
    (17032201,17,25,[2, 2, 2, 3, 5, 5, 28387]),
    (18120287,5,25,[2, 43, 47, 4483]),
    (18810403,2,25,[2, 3, 13, 349, 691]),
    (27649073,3,25,[2, 2, 2, 2, 11, 17, 9241]),
    (28540411,2,25,[2, 3, 5, 113, 8419]),
    (32585593,5,25,[2, 2, 2, 3, 13, 71, 1471]),
    (35081611,10,26,[2, 3, 5, 73, 83, 193]),
    (38627653,5,26,[2, 2, 3, 7, 29, 101, 157]),
    (39087703,3,26,[2, 3, 3, 61, 97, 367])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 29, 43, 47, 53, 61, 67, 71, 73, 79, 83, 97, 101, 103, 113, 127, 149, 157, 193, 199, 239, 349, 367, 691, 757, 1061, 1471, 4483, 5689, 8053, 8419, 9241, 28387, 45319] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table6 (prime_append table8 (prime_append table10 (prime_append table14 (prime_append table15 (prime_append table16 (prime_append table19 table20))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 29, 43, 47, 53, 61, 67, 71, 73, 79, 83, 97, 101, 103, 113, 127, 149, 157, 193, 199, 239, 349, 367, 691, 757, 1061, 1471, 4483, 5689, 8053, 8419, 9241, 28387, 45319] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [12740489, 12959543, 13051873, 14889869, 14930263, 15176501, 15968159, 17032201, 18120287, 18810403, 27649073, 28540411, 32585593, 35081611, 38627653, 39087703] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table47 : ∀ p ∈ ([41818241, 44514133, 54018521, 55945741, 67469977, 83875303, 86963021, 105515581, 108355853, 115080881, 121768597, 127697369, 153025991, 170847349, 207083491, 209611637] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (41818241,3,26,[2, 2, 2, 2, 2, 2, 2, 5, 19, 19, 181]),
    (44514133,5,26,[2, 2, 3, 13, 433, 659]),
    (54018521,6,26,[2, 2, 2, 5, 17, 19, 37, 113]),
    (55945741,6,26,[2, 2, 3, 5, 53, 73, 241]),
    (67469977,15,27,[2, 2, 2, 3, 3, 3, 7, 44623]),
    (83875303,3,27,[2, 3, 3, 7, 665677]),
    (86963021,2,27,[2, 2, 5, 101, 43051]),
    (105515581,6,27,[2, 2, 3, 5, 53, 33181]),
    (108355853,2,27,[2, 2, 11, 23, 107071]),
    (115080881,3,27,[2, 2, 2, 2, 5, 79, 131, 139]),
    (121768597,5,27,[2, 2, 3, 3, 3, 3, 233, 1613]),
    (127697369,3,27,[2, 2, 2, 271, 58901]),
    (153025991,47,28,[2, 5, 13, 67, 17569]),
    (170847349,2,28,[2, 2, 3, 7, 17, 181, 661]),
    (207083491,10,28,[2, 3, 5, 23, 29, 79, 131]),
    (209611637,2,28,[2, 2, 13, 4030993])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 53, 67, 73, 79, 101, 113, 131, 139, 181, 233, 241, 271, 433, 659, 661, 1613, 17569, 33181, 43051, 44623, 58901, 107071, 665677, 4030993] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table4 (prime_append table5 (prime_append table10 (prime_append table18 (prime_append table19 (prime_append table20 (prime_append table21 table22)))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 53, 67, 73, 79, 101, 113, 131, 139, 181, 233, 241, 271, 433, 659, 661, 1613, 17569, 33181, 43051, 44623, 58901, 107071, 665677, 4030993] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [41818241, 44514133, 54018521, 55945741, 67469977, 83875303, 86963021, 105515581, 108355853, 115080881, 121768597, 127697369, 153025991, 170847349, 207083491, 209611637] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table48 : ∀ p ∈ ([235782991, 370248451, 433494437, 605548343, 831986411, 843961423, 893490053, 1031273827, 1140655501, 1311047681, 1580171221, 2403665279, 2971215073, 3745077701, 4364395417, 4807451951] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (235782991,11,28,[2, 3, 3, 5, 821, 3191]),
    (370248451,3,29,[2, 3, 5, 5, 11, 13, 41, 421]),
    (433494437,2,29,[2, 2, 29, 89, 199, 211]),
    (605548343,7,30,[2, 7, 61, 373, 1901]),
    (831986411,2,30,[2, 5, 173, 181, 2657]),
    (843961423,3,30,[2, 3, 29, 31, 47, 3329]),
    (893490053,2,30,[2, 2, 7, 13, 2454643]),
    (1031273827,2,30,[2, 3, 11, 733, 21317]),
    (1140655501,2,31,[2, 2, 3, 3, 3, 5, 5, 5, 19, 4447]),
    (1311047681,3,31,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 4001]),
    (1580171221,2,31,[2, 2, 3, 3, 3, 5, 1559, 1877]),
    (2403665279,7,32,[2, 7, 23, 7464799]),
    (2971215073,5,32,[2, 2, 2, 2, 2, 3, 3, 7, 23, 139, 461]),
    (3745077701,2,32,[2, 2, 5, 5, 7, 13, 443, 929]),
    (4364395417,11,33,[2, 2, 2, 3, 3, 163, 373, 997]),
    (4807451951,11,33,[2, 5, 5, 7, 23, 199, 3001])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 41, 47, 61, 89, 139, 163, 173, 181, 199, 211, 373, 421, 443, 461, 733, 821, 929, 997, 1559, 1877, 1901, 2657, 3001, 3191, 3329, 4001, 4447, 21317, 2454643, 7464799] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table6 (prime_append table7 (prime_append table10 (prime_append table11 (prime_append table12 (prime_append table13 (prime_append table14 (prime_append table18 table22))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 41, 47, 61, 89, 139, 163, 173, 181, 199, 211, 373, 421, 443, 461, 733, 821, 929, 997, 1559, 1877, 1901, 2657, 3001, 3191, 3329, 4001, 4447, 21317, 2454643, 7464799] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [235782991, 370248451, 433494437, 605548343, 831986411, 843961423, 893490053, 1031273827, 1140655501, 1311047681, 1580171221, 2403665279, 2971215073, 3745077701, 4364395417, 4807451951] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table49 : ∀ p ∈ ([5391352997, 6643838879, 12280217041, 14736206161] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (5391352997,2,33,[2, 2, 23, 29, 61, 157, 211]),
    (6643838879,13,33,[2, 47, 139, 461, 1103]),
    (12280217041,19,34,[2, 2, 2, 2, 3, 3, 5, 7, 13, 23, 29, 281]),
    (14736206161,7,34,[2, 2, 2, 2, 3, 3, 5, 13, 29, 233, 233])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 23, 29, 47, 61, 139, 157, 211, 233, 281, 461, 1103] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 table8))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 23, 29, 47, 61, 139, 157, 211, 233, 281, 461, 1103] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [5391352997, 6643838879, 12280217041, 14736206161] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table50 : ∀ p ∈ ([15226470673, 16475625721, 41201035193, 42986035177] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (15226470673,5,34,[2, 2, 2, 2, 3, 7, 23, 199, 9901]),
    (16475625721,17,34,[2, 2, 2, 3, 3, 3, 5, 233, 233, 281]),
    (41201035193,3,36,[2, 2, 2, 683, 7540453]),
    (42986035177,11,36,[2, 2, 2, 3, 7, 7, 19, 31, 229, 271])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 19, 23, 31, 199, 229, 233, 271, 281, 683, 9901, 7540453] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table3 (prime_append table6 (prime_append table17 table22))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 19, 23, 31, 199, 229, 233, 271, 281, 683, 9901, 7540453] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [15226470673, 16475625721, 41201035193, 42986035177] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table51 : ∀ p ∈ ([52525791233, 137799161977, 23725145626561, 1091346396980401] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (52525791233,3,36,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 59, 137, 167]),
    (137799161977,10,38,[2, 2, 2, 3, 7, 23, 4093, 8713]),
    (23725145626561,29,45,[2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 23, 47, 47, 1103]),
    (1091346396980401,23,50,[2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 17, 19, 41, 107, 2161])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 17, 19, 23, 41, 47, 59, 107, 137, 167, 1103, 2161, 4093, 8713] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table8 (prime_append table11 (prime_append table14 table16))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 17, 19, 23, 41, 47, 59, 107, 137, 167, 1103, 2161, 4093, 8713] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [52525791233, 137799161977, 23725145626561, 1091346396980401] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table52 : ∀ p ∈ ([3416454559660721] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (3416454559660721,3,52,[2, 2, 2, 2, 5, 17, 19, 37, 113, 233, 135721])]
  have prev : ∀ p ∈ ([2, 5, 17, 19, 37, 113, 233, 135721] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 table21))) (by decide +kernel)
  have cert := extend_table [2, 5, 17, 19, 37, 113, 233, 135721] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [3416454559660721] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table53 : ∀ p ∈ ([719, 1019, 1307, 2063, 2459, 2477, 2777, 3019, 3167, 3467, 3623, 3863, 4283, 4597, 4783, 5639] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (719,11,10,[2, 359]),
    (1019,2,10,[2, 509]),
    (1307,2,11,[2, 653]),
    (2063,5,12,[2, 1031]),
    (2459,2,12,[2, 1229]),
    (2477,2,12,[2, 2, 619]),
    (2777,3,12,[2, 2, 2, 347]),
    (3019,2,12,[2, 3, 503]),
    (3167,5,12,[2, 1583]),
    (3467,2,12,[2, 1733]),
    (3623,5,12,[2, 1811]),
    (3863,5,12,[2, 1931]),
    (4283,2,13,[2, 2141]),
    (4597,5,13,[2, 2, 3, 383]),
    (4783,6,13,[2, 3, 797]),
    (5639,7,13,[2, 2819])]
  have prev : ∀ p ∈ ([2, 3, 347, 359, 383, 503, 509, 619, 653, 797, 1031, 1229, 1583, 1733, 1811, 1931, 2141, 2819] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table24 (prime_append table25 (prime_append table26 (prime_append table27 table28))))) (by decide +kernel)
  have cert := extend_table [2, 3, 347, 359, 383, 503, 509, 619, 653, 797, 1031, 1229, 1583, 1733, 1811, 1931, 2141, 2819] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [719, 1019, 1307, 2063, 2459, 2477, 2777, 3019, 3167, 3467, 3623, 3863, 4283, 4597, 4783, 5639] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table54 : ∀ p ∈ ([5903, 6173, 6547, 7159, 7559, 8231, 10399, 11443, 12373, 13513, 13789, 14503, 14557, 16097, 16691, 17333] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (5903,5,13,[2, 13, 227]),
    (6173,2,13,[2, 2, 1543]),
    (6547,2,13,[2, 3, 1091]),
    (7159,3,13,[2, 3, 1193]),
    (7559,13,13,[2, 3779]),
    (8231,11,14,[2, 5, 823]),
    (10399,6,14,[2, 3, 1733]),
    (11443,2,14,[2, 3, 1907]),
    (12373,2,14,[2, 2, 3, 1031]),
    (13513,5,14,[2, 2, 2, 3, 563]),
    (13789,7,14,[2, 2, 3, 3, 383]),
    (14503,3,14,[2, 3, 2417]),
    (14557,2,14,[2, 2, 3, 1213]),
    (16097,3,14,[2, 2, 2, 2, 2, 503]),
    (16691,6,15,[2, 5, 1669]),
    (17333,2,15,[2, 2, 7, 619])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 227, 383, 503, 563, 619, 823, 1031, 1091, 1193, 1213, 1543, 1669, 1733, 1907, 2417, 3779] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table24 (prime_append table25 (prime_append table26 (prime_append table27 table29))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 227, 383, 503, 563, 619, 823, 1031, 1091, 1193, 1213, 1543, 1669, 1733, 1907, 2417, 3779] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [5903, 6173, 6547, 7159, 7559, 8231, 10399, 11443, 12373, 13513, 13789, 14503, 14557, 16097, 16691, 17333] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table55 : ∀ p ∈ ([17351, 18077, 20389, 20789, 22229, 23911, 25999, 26737, 28649, 29287, 32587, 34747, 40241, 42209, 42221, 46523] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (17351,11,15,[2, 5, 5, 347]),
    (18077,2,15,[2, 2, 4519]),
    (20389,6,15,[2, 2, 3, 1699]),
    (20789,2,15,[2, 2, 5197]),
    (22229,2,15,[2, 2, 5557]),
    (23911,6,15,[2, 3, 5, 797]),
    (25999,7,15,[2, 3, 7, 619]),
    (26737,10,15,[2, 2, 2, 2, 3, 557]),
    (28649,3,15,[2, 2, 2, 3581]),
    (29287,5,15,[2, 3, 3, 1627]),
    (32587,2,15,[2, 3, 5431]),
    (34747,2,16,[2, 3, 5791]),
    (40241,3,16,[2, 2, 2, 2, 5, 503]),
    (42209,3,16,[2, 2, 2, 2, 2, 1319]),
    (42221,2,16,[2, 2, 5, 2111]),
    (46523,5,16,[2, 7, 3323])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 347, 503, 557, 619, 797, 1319, 1627, 1699, 2111, 3323, 3581, 4519, 5197, 5431, 5557, 5791] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table24 (prime_append table25 (prime_append table26 (prime_append table27 (prime_append table28 (prime_append table29 table30))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 347, 503, 557, 619, 797, 1319, 1627, 1699, 2111, 3323, 3581, 4519, 5197, 5431, 5557, 5791] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [17351, 18077, 20389, 20789, 22229, 23911, 25999, 26737, 28649, 29287, 32587, 34747, 40241, 42209, 42221, 46523] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table56 : ∀ p ∈ ([47777, 49481, 49891, 50207, 66343, 69463, 70117, 75017, 78479, 81197, 93911, 94709, 95651, 100213, 106349, 114769] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (47777,3,16,[2, 2, 2, 2, 2, 1493]),
    (49481,3,16,[2, 2, 2, 5, 1237]),
    (49891,2,16,[2, 3, 5, 1663]),
    (50207,5,16,[2, 13, 1931]),
    (66343,5,17,[2, 3, 11057]),
    (69463,6,17,[2, 3, 3, 17, 227]),
    (70117,2,17,[2, 2, 3, 5843]),
    (75017,3,17,[2, 2, 2, 9377]),
    (78479,7,17,[2, 39239]),
    (81197,2,17,[2, 2, 53, 383]),
    (93911,11,17,[2, 5, 9391]),
    (94709,2,17,[2, 2, 23677]),
    (95651,2,17,[2, 5, 5, 1913]),
    (100213,2,17,[2, 2, 3, 7, 1193]),
    (106349,2,17,[2, 2, 11, 2417]),
    (114769,11,17,[2, 2, 2, 2, 3, 3, 797])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 53, 227, 383, 797, 1193, 1237, 1493, 1663, 1913, 1931, 2417, 5843, 9377, 9391, 11057, 23677, 39239] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table24 (prime_append table25 (prime_append table26 (prime_append table27 (prime_append table30 (prime_append table32 (prime_append table33 (prime_append table35 table36))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 53, 227, 383, 797, 1193, 1237, 1493, 1663, 1913, 1931, 2417, 5843, 9377, 9391, 11057, 23677, 39239] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [47777, 49481, 49891, 50207, 66343, 69463, 70117, 75017, 78479, 81197, 93911, 94709, 95651, 100213, 106349, 114769] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table57 : ∀ p ∈ ([140839, 142099, 152249, 152519, 182747, 184463, 193607, 219829, 220783, 239713, 280699, 284507, 284573, 284651, 307079, 307187] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (140839,6,18,[2, 3, 23473]),
    (142099,2,18,[2, 3, 11, 2153]),
    (152249,3,18,[2, 2, 2, 19031]),
    (152519,11,18,[2, 76259]),
    (182747,2,18,[2, 91373]),
    (184463,5,18,[2, 149, 619]),
    (193607,5,18,[2, 7, 13829]),
    (219829,2,18,[2, 2, 3, 7, 2617]),
    (220783,5,18,[2, 3, 31, 1187]),
    (239713,13,18,[2, 2, 2, 2, 2, 3, 11, 227]),
    (280699,2,19,[2, 3, 11, 4253]),
    (284507,2,19,[2, 19, 7487]),
    (284573,2,19,[2, 2, 71143]),
    (284651,2,19,[2, 5, 5, 5693]),
    (307079,11,19,[2, 19, 8081]),
    (307187,2,19,[2, 11, 13963])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 19, 31, 149, 227, 619, 1187, 2153, 2617, 4253, 5693, 7487, 8081, 13829, 13963, 19031, 23473, 71143, 76259, 91373] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table24 (prime_append table25 (prime_append table27 (prime_append table28 (prime_append table29 (prime_append table30 (prime_append table31 (prime_append table32 (prime_append table33 (prime_append table34 (prime_append table35 (prime_append table37 table38)))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 19, 31, 149, 227, 619, 1187, 2153, 2617, 4253, 5693, 7487, 8081, 13829, 13963, 19031, 23473, 71143, 76259, 91373] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [140839, 142099, 152249, 152519, 182747, 184463, 193607, 219829, 220783, 239713, 280699, 284507, 284573, 284651, 307079, 307187] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table58 : ∀ p ∈ ([309059, 317777, 325607, 345311, 353069, 375569, 384331, 400291, 438623, 488233, 537413, 558769, 594773, 634573, 661603, 662149] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (309059,2,19,[2, 41, 3769]),
    (317777,3,19,[2, 2, 2, 2, 19861]),
    (325607,5,19,[2, 71, 2293]),
    (345311,13,19,[2, 5, 7, 4933]),
    (353069,2,19,[2, 2, 61, 1447]),
    (375569,3,19,[2, 2, 2, 2, 23473]),
    (384331,2,19,[2, 3, 5, 23, 557]),
    (400291,2,19,[2, 3, 5, 11, 1213]),
    (438623,5,19,[2, 219311]),
    (488233,5,19,[2, 2, 2, 3, 3, 6781]),
    (537413,2,20,[2, 2, 134353]),
    (558769,11,20,[2, 2, 2, 2, 3, 7, 1663]),
    (594773,2,20,[2, 2, 148693]),
    (634573,5,20,[2, 2, 3, 3, 17627]),
    (661603,2,20,[2, 3, 31, 3557]),
    (662149,2,20,[2, 2, 3, 3, 3, 6131])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 23, 31, 41, 61, 71, 557, 1213, 1447, 1663, 2293, 3557, 3769, 4933, 6131, 6781, 17627, 19861, 23473, 134353, 148693, 219311] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table24 (prime_append table25 (prime_append table26 (prime_append table27 (prime_append table28 (prime_append table29 (prime_append table30 (prime_append table31 (prime_append table34 (prime_append table35 (prime_append table39 table40)))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 23, 31, 41, 61, 71, 557, 1213, 1447, 1663, 2293, 3557, 3769, 4933, 6131, 6781, 17627, 19861, 23473, 134353, 148693, 219311] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [309059, 317777, 325607, 345311, 353069, 375569, 384331, 400291, 438623, 488233, 537413, 558769, 594773, 634573, 661603, 662149] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table59 : ∀ p ∈ ([719419, 758003, 772631, 784009, 800483, 825889, 887827, 1025273, 1091137, 1126519, 1429913, 1485373, 1708079, 1711889, 1744097, 1767037] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (719419,2,20,[2, 3, 7, 7, 2447]),
    (758003,2,20,[2, 7, 29, 1867]),
    (772631,13,20,[2, 5, 77263]),
    (784009,13,20,[2, 2, 2, 3, 3, 10889]),
    (800483,2,20,[2, 31, 12911]),
    (825889,17,20,[2, 2, 2, 2, 2, 3, 7, 1229]),
    (887827,2,20,[2, 3, 73, 2027]),
    (1025273,3,20,[2, 2, 2, 128159]),
    (1091137,5,21,[2, 2, 2, 2, 2, 2, 3, 5683]),
    (1126519,6,21,[2, 3, 191, 983]),
    (1429913,3,21,[2, 2, 2, 11, 16249]),
    (1485373,2,21,[2, 2, 3, 7, 17683]),
    (1708079,7,21,[2, 854039]),
    (1711889,3,21,[2, 2, 2, 2, 106993]),
    (1744097,3,21,[2, 2, 2, 2, 2, 54503]),
    (1767037,2,21,[2, 2, 3, 147253])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 29, 31, 73, 191, 983, 1229, 1867, 2027, 2447, 5683, 10889, 12911, 16249, 17683, 54503, 77263, 106993, 128159, 147253, 854039] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table25 (prime_append table26 (prime_append table27 (prime_append table30 (prime_append table33 (prime_append table34 (prime_append table36 (prime_append table37 (prime_append table38 (prime_append table39 table42)))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 29, 31, 73, 191, 983, 1229, 1867, 2027, 2447, 5683, 10889, 12911, 16249, 17683, 54503, 77263, 106993, 128159, 147253, 854039] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [719419, 758003, 772631, 784009, 800483, 825889, 887827, 1025273, 1091137, 1126519, 1429913, 1485373, 1708079, 1711889, 1744097, 1767037] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table60 : ∀ p ∈ ([2024599, 2119319, 2271683, 2418077, 2447633, 2494057, 2778911, 2827159, 2851327, 3010349, 3075881, 3206767, 3527549, 4194601, 4574149, 4839761] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (2024599,3,21,[2, 3, 17, 23, 863]),
    (2119319,11,22,[2, 131, 8089]),
    (2271683,2,22,[2, 7, 162263]),
    (2418077,2,22,[2, 2, 317, 1907]),
    (2447633,3,22,[2, 2, 2, 2, 11, 13907]),
    (2494057,10,22,[2, 2, 2, 3, 103919]),
    (2778911,7,22,[2, 5, 277891]),
    (2827159,6,22,[2, 3, 471193]),
    (2851327,3,22,[2, 3, 3, 158407]),
    (3010349,2,22,[2, 2, 11, 31, 2207]),
    (3075881,3,22,[2, 2, 2, 5, 131, 587]),
    (3206767,3,22,[2, 3, 197, 2713]),
    (3527549,2,22,[2, 2, 43, 20509]),
    (4194601,13,23,[2, 2, 2, 3, 5, 5, 6991]),
    (4574149,2,23,[2, 2, 3, 23, 16573]),
    (4839761,3,23,[2, 2, 2, 2, 5, 60497])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 17, 23, 31, 43, 131, 197, 317, 587, 863, 1907, 2207, 2713, 6991, 8089, 13907, 16573, 20509, 60497, 103919, 158407, 162263, 277891, 471193] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table24 (prime_append table25 (prime_append table26 (prime_append table27 (prime_append table28 (prime_append table31 (prime_append table32 (prime_append table34 (prime_append table37 (prime_append table38 (prime_append table39 table41))))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 17, 23, 31, 43, 131, 197, 317, 587, 863, 1907, 2207, 2713, 6991, 8089, 13907, 16573, 20509, 60497, 103919, 158407, 162263, 277891, 471193] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [2024599, 2119319, 2271683, 2418077, 2447633, 2494057, 2778911, 2827159, 2851327, 3010349, 3075881, 3206767, 3527549, 4194601, 4574149, 4839761] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table61 : ∀ p ∈ ([6001019, 6625387, 7300571, 7751789, 8109853, 10210637, 10425263, 11128427, 11258579, 13766891, 15054329, 16104281, 17180783, 18149641, 19113527, 19520911] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (6001019,2,23,[2, 347, 8647]),
    (6625387,2,23,[2, 3, 3, 368077]),
    (7300571,2,23,[2, 5, 439, 1663]),
    (7751789,2,23,[2, 2, 11, 41, 4297]),
    (8109853,2,23,[2, 2, 3, 137, 4933]),
    (10210637,2,24,[2, 2, 2552659]),
    (10425263,5,24,[2, 19, 274349]),
    (11128427,2,24,[2, 653, 8521]),
    (11258579,2,24,[2, 53, 106213]),
    (13766891,2,24,[2, 5, 179, 7691]),
    (15054329,3,24,[2, 2, 2, 23, 81817]),
    (16104281,11,24,[2, 2, 2, 5, 29, 13883]),
    (17180783,5,25,[2, 8590391]),
    (18149641,14,25,[2, 2, 2, 3, 5, 151247]),
    (19113527,5,25,[2, 269, 35527]),
    (19520911,7,25,[2, 3, 3, 5, 216899])]
  have prev : ∀ p ∈ ([2, 3, 5, 11, 19, 23, 29, 41, 53, 137, 179, 269, 347, 439, 653, 1663, 4297, 4933, 7691, 8521, 8647, 13883, 35527, 81817, 106213, 151247, 216899, 274349, 368077, 2552659, 8590391] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table4 (prime_append table16 (prime_append table24 (prime_append table26 (prime_append table29 (prime_append table30 (prime_append table31 (prime_append table32 (prime_append table33 (prime_append table36 (prime_append table37 (prime_append table38 (prime_append table39 (prime_append table40 (prime_append table41 (prime_append table43 table45))))))))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 11, 19, 23, 29, 41, 53, 137, 179, 269, 347, 439, 653, 1663, 4297, 4933, 7691, 8521, 8647, 13883, 35527, 81817, 106213, 151247, 216899, 274349, 368077, 2552659, 8590391] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [6001019, 6625387, 7300571, 7751789, 8109853, 10210637, 10425263, 11128427, 11258579, 13766891, 15054329, 16104281, 17180783, 18149641, 19113527, 19520911] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table62 : ∀ p ∈ ([20370877, 23261759, 26608727, 34933727, 37313509, 49414397, 49437263, 65019209, 65740583, 71944913, 74928559, 78547163, 89741557, 102193207, 112350353, 118856461] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (20370877,6,25,[2, 2, 3, 29, 58537]),
    (23261759,11,25,[2, 13, 181, 4943]),
    (26608727,5,25,[2, 31, 467, 919]),
    (34933727,5,26,[2, 601, 29063]),
    (37313509,11,26,[2, 2, 3, 43, 72313]),
    (49414397,2,26,[2, 2, 23, 43, 12491]),
    (49437263,7,26,[2, 7, 3531233]),
    (65019209,3,26,[2, 2, 2, 359, 22639]),
    (65740583,5,26,[2, 379, 86729]),
    (71944913,3,27,[2, 2, 2, 2, 13, 345889]),
    (74928559,3,27,[2, 3, 167, 74779]),
    (78547163,2,27,[2, 23, 449, 3803]),
    (89741557,5,27,[2, 2, 3, 3, 2492821]),
    (102193207,3,27,[2, 3, 17032201]),
    (112350353,3,27,[2, 2, 2, 2, 37, 173, 1097]),
    (118856461,2,27,[2, 2, 3, 5, 1980941])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 23, 29, 31, 37, 43, 167, 173, 181, 359, 379, 449, 467, 601, 919, 1097, 3803, 4943, 12491, 22639, 29063, 58537, 72313, 74779, 86729, 345889, 1980941, 2492821, 3531233, 17032201] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table5 (prime_append table7 (prime_append table19 (prime_append table24 (prime_append table25 (prime_append table29 (prime_append table30 (prime_append table33 (prime_append table35 (prime_append table37 (prime_append table38 (prime_append table41 (prime_append table43 (prime_append table44 table46))))))))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 23, 29, 31, 37, 43, 167, 173, 181, 359, 379, 449, 467, 601, 919, 1097, 3803, 4943, 12491, 22639, 29063, 58537, 72313, 74779, 86729, 345889, 1980941, 2492821, 3531233, 17032201] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [20370877, 23261759, 26608727, 34933727, 37313509, 49414397, 49437263, 65019209, 65740583, 71944913, 74928559, 78547163, 89741557, 102193207, 112350353, 118856461] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table63 : ∀ p ∈ ([124177637, 130010999, 135947789, 136885079, 152983139, 199652773, 203307361, 237214049, 270737149, 298251973, 306051983, 350207569, 423822689, 428999827, 463531837, 532510471] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (124177637,2,27,[2, 2, 11, 43, 65633]),
    (130010999,17,27,[2, 13, 5000423]),
    (135947789,2,28,[2, 2, 3797, 8951]),
    (136885079,7,28,[2, 11, 6222049]),
    (152983139,6,28,[2, 7, 11, 993397]),
    (199652773,2,28,[2, 2, 3, 11, 31, 97, 503]),
    (203307361,7,28,[2, 2, 2, 2, 2, 3, 5, 423557]),
    (237214049,3,28,[2, 2, 2, 2, 2, 2417, 3067]),
    (270737149,6,29,[2, 2, 3, 11, 103, 19913]),
    (298251973,2,29,[2, 2, 3, 3, 71, 116687]),
    (306051983,5,29,[2, 153025991]),
    (350207569,7,29,[2, 2, 2, 2, 3, 3, 23, 41, 2579]),
    (423822689,3,29,[2, 2, 2, 2, 2, 47, 281797]),
    (428999827,2,29,[2, 3, 569, 125659]),
    (463531837,2,29,[2, 2, 3, 38627653]),
    (532510471,3,29,[2, 3, 3, 3, 5, 29, 47, 1447])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 23, 29, 31, 41, 43, 47, 71, 97, 103, 503, 569, 1447, 2417, 2579, 3067, 3797, 8951, 19913, 65633, 116687, 125659, 281797, 423557, 993397, 5000423, 6222049, 38627653, 153025991] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table5 (prime_append table13 (prime_append table14 (prime_append table24 (prime_append table26 (prime_append table27 (prime_append table32 (prime_append table34 (prime_append table37 (prime_append table38 (prime_append table39 (prime_append table41 (prime_append table43 (prime_append table44 (prime_append table45 (prime_append table46 table47)))))))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 23, 29, 31, 41, 43, 47, 71, 97, 103, 503, 569, 1447, 2417, 2579, 3067, 3797, 8951, 19913, 65633, 116687, 125659, 281797, 423557, 993397, 5000423, 6222049, 38627653, 153025991] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [124177637, 130010999, 135947789, 136885079, 152983139, 199652773, 203307361, 237214049, 270737149, 298251973, 306051983, 350207569, 423822689, 428999827, 463531837, 532510471] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table64 : ∀ p ∈ ([616009679, 690485287, 961504559, 967422947, 968444773, 1157678377, 1294002317, 1516327711, 1570263901, 1591232711, 2403763183, 2710260697, 2838533623, 2875585709, 2918680697, 3672838373] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (616009679,19,30,[2, 19, 19, 59, 14461]),
    (690485287,3,30,[2, 3, 115080881]),
    (961504559,7,30,[2, 7, 7, 23, 89, 4793]),
    (967422947,2,30,[2, 7, 827, 83557]),
    (968444773,6,30,[2, 2, 3, 1913, 42187]),
    (1157678377,5,31,[2, 2, 2, 3, 17, 29, 97843]),
    (1294002317,2,31,[2, 2, 2017, 160387]),
    (1516327711,13,31,[2, 3, 5, 37, 89, 15349]),
    (1570263901,6,31,[2, 2, 3, 5, 5, 5234213]),
    (1591232711,17,31,[2, 5, 19, 2399, 3491]),
    (2403763183,5,32,[2, 3, 3, 3, 44514133]),
    (2710260697,5,32,[2, 2, 2, 3, 11, 13, 181, 4363]),
    (2838533623,3,32,[2, 3, 17, 661, 42101]),
    (2875585709,2,32,[2, 2, 9851, 72977]),
    (2918680697,3,32,[2, 2, 2, 1451, 251437]),
    (3672838373,3,32,[2, 2, 7, 17, 709, 10883])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 59, 89, 181, 661, 709, 827, 1451, 1913, 2017, 2399, 3491, 4363, 4793, 9851, 10883, 14461, 15349, 42101, 42187, 72977, 83557, 97843, 160387, 251437, 5234213, 44514133, 115080881] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table5 (prime_append table6 (prime_append table9 (prime_append table11 (prime_append table19 (prime_append table27 (prime_append table28 (prime_append table29 (prime_append table32 (prime_append table33 (prime_append table34 (prime_append table36 (prime_append table37 (prime_append table38 (prime_append table39 (prime_append table40 (prime_append table44 table47))))))))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 59, 89, 181, 661, 709, 827, 1451, 1913, 2017, 2399, 3491, 4363, 4793, 9851, 10883, 14461, 15349, 42101, 42187, 72977, 83557, 97843, 160387, 251437, 5234213, 44514133, 115080881] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [616009679, 690485287, 961504559, 967422947, 968444773, 1157678377, 1294002317, 1516327711, 1570263901, 1591232711, 2403763183, 2710260697, 2838533623, 2875585709, 2918680697, 3672838373] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table65 : ∀ p ∈ ([3881495897, 4125095309, 4233357211, 4692751597] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (3881495897,3,32,[2, 2, 2, 17, 28540411]),
    (4125095309,2,32,[2, 2, 1031273827]),
    (4233357211,10,32,[2, 3, 5, 31, 47, 96851]),
    (4692751597,2,33,[2, 2, 3, 3, 13, 41, 244567])]
  have prev : ∀ p ∈ ([2, 3, 5, 13, 17, 31, 41, 47, 96851, 244567, 28540411, 1031273827] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table38 (prime_append table40 (prime_append table46 table48)))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 13, 17, 31, 41, 47, 96851, 244567, 28540411, 1031273827] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [3881495897, 4125095309, 4233357211, 4692751597] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table66 : ∀ p ∈ ([10745088481, 15137814733, 16300189663, 17253508523] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (10745088481,11,34,[2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 23, 2207]),
    (15137814733,2,34,[2, 2, 3, 79, 15968159]),
    (16300189663,5,34,[2, 3, 17, 47, 3400123]),
    (17253508523,2,35,[2, 17, 47, 61, 263, 673])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 17, 23, 47, 61, 79, 263, 673, 2207, 3400123, 15968159] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table5 (prime_append table24 (prime_append table27 (prime_append table44 table46))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 17, 23, 47, 61, 79, 263, 673, 2207, 3400123, 15968159] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [10745088481, 15137814733, 16300189663, 17253508523] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table67 : ∀ p ∈ ([33107814709, 34298998297, 45170286743, 46165371073] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (33107814709,6,35,[2, 2, 3, 227, 12154117]),
    (34298998297,5,35,[2, 2, 2, 3, 5867, 243587]),
    (45170286743,7,36,[2, 7, 17929, 179957]),
    (46165371073,7,36,[2, 2, 2, 2, 2, 2, 3, 2357, 102013])]
  have prev : ∀ p ∈ ([2, 3, 7, 227, 2357, 5867, 17929, 102013, 179957, 243587, 12154117] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table12 (prime_append table18 (prime_append table24 (prime_append table30 (prime_append table38 (prime_append table40 table45))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 7, 227, 2357, 5867, 17929, 102013, 179957, 243587, 12154117] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [33107814709, 34298998297, 45170286743, 46165371073] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table68 : ∀ p ∈ ([48976845557, 69791772317, 75116950693, 81143477963] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (48976845557,2,36,[2, 2, 113, 108355853]),
    (69791772317,2,37,[2, 2, 7, 7, 3533, 100787]),
    (75116950693,2,37,[2, 2, 3, 7, 4759, 187907]),
    (81143477963,2,37,[2, 67, 605548343])]
  have prev : ∀ p ∈ ([2, 3, 7, 67, 113, 3533, 4759, 100787, 187907, 108355853, 605548343] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table15 (prime_append table28 (prime_append table38 (prime_append table40 (prime_append table47 table48))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 7, 67, 113, 3533, 4759, 100787, 187907, 108355853, 605548343] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [48976845557, 69791772317, 75116950693, 81143477963] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table69 : ∀ p ∈ ([149958898987, 182717648077, 186812208641, 215796617947] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (149958898987,2,38,[2, 3, 13, 59, 32585593]),
    (182717648077,2,38,[2, 2, 3, 15226470673]),
    (186812208641,3,38,[2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 67, 773, 1409]),
    (215796617947,5,38,[2, 3, 3, 7, 13, 19, 6933893])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 19, 59, 67, 773, 1409, 6933893, 32585593, 15226470673] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table9 (prime_append table24 (prime_append table45 (prime_append table46 table50))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 19, 59, 67, 773, 1409, 6933893, 32585593, 15226470673] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [149958898987, 182717648077, 186812208641, 215796617947] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table70 : ∀ p ∈ ([215840520101, 247175128267, 264471696253, 440795417353] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (215840520101,3,38,[2, 2, 5, 5, 59, 67, 546017]),
    (247175128267,5,38,[2, 3, 11, 3745077701]),
    (264471696253,6,38,[2, 2, 3, 3, 43, 170847349]),
    (440795417353,5,39,[2, 2, 2, 3, 19, 3733, 258949])]
  have prev : ∀ p ∈ ([2, 3, 5, 11, 19, 43, 59, 67, 3733, 258949, 546017, 170847349, 3745077701] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table29 (prime_append table40 (prime_append table42 (prime_append table47 table48))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 11, 19, 43, 59, 67, 3733, 258949, 546017, 170847349, 3745077701] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [215840520101, 247175128267, 264471696253, 440795417353] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table71 : ∀ p ∈ ([468390737131, 541454972119, 597304721539, 956707095833] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (468390737131,7,39,[2, 3, 5, 137, 7591, 15013]),
    (541454972119,6,39,[2, 3, 101, 893490053]),
    (597304721539,3,40,[2, 3, 3, 3, 7, 1580171221]),
    (956707095833,3,40,[2, 2, 2, 37, 2843, 1136869])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 37, 101, 137, 2843, 7591, 15013, 1136869, 893490053, 1580171221] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table13 (prime_append table16 (prime_append table34 (prime_append table43 table48)))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 37, 101, 137, 2843, 7591, 15013, 1136869, 893490053, 1580171221] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [468390737131, 541454972119, 597304721539, 956707095833] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table72 : ∀ p ∈ ([1071226915019, 1180835615699, 1548008727263, 3020733700601] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1071226915019,6,40,[2, 13, 41201035193]),
    (1180835615699,2,41,[2, 2143, 5227, 52709]),
    (1548008727263,5,41,[2, 227, 10369, 328837]),
    (3020733700601,13,42,[2, 2, 2, 5, 5, 7, 11, 31, 47, 61, 2207])]
  have prev : ∀ p ∈ ([2, 5, 7, 11, 13, 31, 47, 61, 227, 2143, 2207, 5227, 10369, 52709, 328837, 41201035193] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table11 (prime_append table15 (prime_append table17 (prime_append table24 (prime_append table27 (prime_append table36 (prime_append table41 table50)))))))) (by decide +kernel)
  have cert := extend_table [2, 5, 7, 11, 13, 31, 47, 61, 227, 2143, 2207, 5227, 10369, 52709, 328837, 41201035193] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1071226915019, 1180835615699, 1548008727263, 3020733700601] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table73 : ∀ p ∈ ([3751235037439, 5414347841527, 5600744572807, 14854150429343] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (3751235037439,3,42,[2, 3, 7, 191, 317, 1475137]),
    (5414347841527,3,43,[2, 3, 3, 3, 13, 43, 1663, 107857]),
    (5600744572807,3,43,[2, 3, 3, 3, 3, 41, 53, 2521, 6311]),
    (14854150429343,5,44,[2, 7, 19, 31, 139, 12959543])]
  have prev : ∀ p ∈ ([2, 3, 7, 13, 19, 31, 41, 43, 53, 139, 191, 317, 1663, 2521, 6311, 107857, 1475137, 12959543] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table12 (prime_append table26 (prime_append table31 (prime_append table38 (prime_append table43 table46))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 7, 13, 19, 31, 41, 43, 53, 139, 191, 317, 1663, 2521, 6311, 107857, 1475137, 12959543] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [3751235037439, 5414347841527, 5600744572807, 14854150429343] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table74 : ∀ p ∈ ([23230657239121, 37393665869051, 58832111467009, 67726144892411] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (23230657239121,7,45,[2, 2, 2, 2, 3, 3, 3, 3, 5, 17, 19, 47, 107, 2207]),
    (37393665869051,2,46,[2, 5, 5, 487, 9907, 155009]),
    (58832111467009,7,46,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 11, 105515581]),
    (67726144892411,2,46,[2, 5, 830003, 8159747])]
  have prev : ∀ p ∈ ([2, 3, 5, 11, 17, 19, 47, 107, 487, 2207, 9907, 155009, 830003, 8159747, 105515581] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table4 (prime_append table27 (prime_append table32 (prime_append table39 (prime_append table42 (prime_append table45 table47)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 11, 17, 19, 47, 107, 487, 2207, 9907, 155009, 830003, 8159747, 105515581] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [23230657239121, 37393665869051, 58832111467009, 67726144892411] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table75 : ∀ p ∈ ([92180471494753, 262804201490933, 295353755605637, 451060266346951] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (92180471494753,5,47,[2, 2, 2, 2, 2, 3, 3, 137, 179, 13051873]),
    (262804201490933,2,48,[2, 2, 61, 421, 773, 1741, 1901]),
    (295353755605637,2,49,[2, 2, 7, 13, 167, 13291, 365567]),
    (451060266346951,3,49,[2, 3, 5, 5, 13, 53, 4364395417])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 53, 61, 137, 167, 179, 421, 773, 1741, 1901, 13291, 365567, 13051873, 4364395417] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table4 (prime_append table10 (prime_append table11 (prime_append table24 (prime_append table33 (prime_append table41 (prime_append table46 table48))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 53, 61, 137, 167, 179, 421, 773, 1741, 1901, 13291, 365567, 13051873, 4364395417] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [92180471494753, 262804201490933, 295353755605637, 451060266346951] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table76 : ∀ p ∈ ([1708157519522131, 2111485077660239] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1708157519522131,3,51,[2, 3, 5, 19, 41, 647, 853, 132439]),
    (2111485077660239,7,51,[2, 7, 23, 521, 941, 3583, 3733])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 19, 23, 41, 521, 647, 853, 941, 3583, 3733, 132439] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table4 (prime_append table5 (prime_append table6 (prime_append table7 (prime_append table29 table39)))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 19, 23, 41, 521, 647, 853, 941, 3583, 3733, 132439] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1708157519522131, 2111485077660239] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table77 : ∀ p ∈ ([68329344668531057, 99194853094755497] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (68329344668531057,3,56,[2, 2, 2, 2, 11, 29, 211, 421, 5651, 26669]),
    (99194853094755497,3,57,[2, 2, 2, 13, 29, 211, 421, 370248451])]
  have prev : ∀ p ∈ ([2, 11, 13, 29, 211, 421, 5651, 26669, 370248451] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table4 (prime_append table30 (prime_append table35 table48))))) (by decide +kernel)
  have cert := extend_table [2, 11, 13, 29, 211, 421, 5651, 26669, 370248451] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [68329344668531057, 99194853094755497] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table78 : ∀ p ∈ ([4919, 34679, 34703, 37039, 41579, 44579, 54083, 57397, 73553, 93047, 106949, 123731, 165469, 259991, 301243, 400853] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (4919,13,13,[2, 2459]),
    (34679,7,16,[2, 7, 2477]),
    (34703,5,16,[2, 17351]),
    (37039,3,16,[2, 3, 6173]),
    (41579,2,16,[2, 20789]),
    (44579,2,16,[2, 31, 719]),
    (54083,2,16,[2, 7, 3863]),
    (57397,2,16,[2, 2, 3, 4783]),
    (73553,3,17,[2, 2, 2, 2, 4597]),
    (93047,5,17,[2, 46523]),
    (106949,2,17,[2, 2, 26737]),
    (123731,2,17,[2, 5, 12373]),
    (165469,6,18,[2, 2, 3, 13789]),
    (259991,7,18,[2, 5, 25999]),
    (301243,2,19,[2, 3, 50207]),
    (400853,2,19,[2, 2, 100213])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 31, 719, 2459, 2477, 3863, 4597, 4783, 6173, 12373, 13789, 17351, 20789, 25999, 26737, 46523, 50207, 100213] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table53 (prime_append table54 (prime_append table55 table56)))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 31, 719, 2459, 2477, 3863, 4597, 4783, 6173, 12373, 13789, 17351, 20789, 25999, 26737, 46523, 50207, 100213] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [4919, 34679, 34703, 37039, 41579, 44579, 54083, 57397, 73553, 93047, 106949, 123731, 165469, 259991, 301243, 400853] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table79 : ∀ p ∈ ([474541, 521393, 563357, 618119, 765209, 1222789, 1624223, 1867237, 2207831, 2538293, 2736491, 3004553, 3111319, 3136037, 3303557, 4342031] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (474541,13,19,[2, 2, 3, 5, 11, 719]),
    (521393,3,19,[2, 2, 2, 2, 32587]),
    (563357,2,20,[2, 2, 140839]),
    (618119,13,20,[2, 309059]),
    (765209,3,20,[2, 2, 2, 95651]),
    (1222789,2,21,[2, 2, 3, 7, 14557]),
    (1624223,5,21,[2, 269, 3019]),
    (1867237,6,21,[2, 2, 3, 7, 22229]),
    (2207831,13,22,[2, 5, 220783]),
    (2538293,2,22,[2, 2, 634573]),
    (2736491,2,22,[2, 5, 17, 16097]),
    (3004553,3,22,[2, 2, 2, 375569]),
    (3111319,3,22,[2, 3, 3, 3, 7, 8231]),
    (3136037,2,22,[2, 2, 784009]),
    (3303557,2,22,[2, 2, 825889]),
    (4342031,11,23,[2, 5, 7, 11, 5639])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 17, 269, 719, 3019, 5639, 8231, 14557, 16097, 22229, 32587, 95651, 140839, 220783, 309059, 375569, 634573, 784009, 825889] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table53 (prime_append table54 (prime_append table55 (prime_append table56 (prime_append table57 (prime_append table58 table59)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 17, 269, 719, 3019, 5639, 8231, 14557, 16097, 22229, 32587, 95651, 140839, 220783, 309059, 375569, 634573, 784009, 825889] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [474541, 521393, 563357, 618119, 765209, 1222789, 1624223, 1867237, 2207831, 2538293, 2736491, 3004553, 3111319, 3136037, 3303557, 4342031] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table80 : ∀ p ∈ ([6297059, 7945789, 8771857, 9994799, 26501549, 27041953, 48203609, 69375437, 84661177, 84668659, 86020717, 87672509, 145953683, 161464627, 305966279, 325664627] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (6297059,2,23,[2, 233, 13513]),
    (7945789,6,23,[2, 2, 3, 662149]),
    (8771857,5,24,[2, 2, 2, 2, 3, 182747]),
    (9994799,11,24,[2, 11, 19, 23911]),
    (26501549,2,25,[2, 2, 6625387]),
    (27041953,10,25,[2, 2, 2, 2, 2, 3, 7, 40241]),
    (48203609,3,26,[2, 2, 2, 19, 19, 16691]),
    (69375437,2,27,[2, 2, 13, 17, 78479]),
    (84661177,5,27,[2, 2, 2, 3, 3527549]),
    (84668659,11,27,[2, 3, 23, 59, 10399]),
    (86020717,6,27,[2, 2, 3, 47, 152519]),
    (87672509,3,27,[2, 2, 7, 11, 284651]),
    (145953683,2,28,[2, 7, 10425263]),
    (161464627,3,28,[2, 3, 3, 1019, 8803]),
    (305966279,11,29,[2, 152983139]),
    (325664627,5,29,[2, 7, 23261759])]
  have prev : ∀ p ∈ ([2, 3, 7, 11, 13, 17, 19, 23, 47, 59, 233, 1019, 8803, 10399, 13513, 16691, 23911, 40241, 78479, 152519, 182747, 284651, 662149, 3527549, 6625387, 10425263, 23261759, 152983139] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table32 (prime_append table53 (prime_append table54 (prime_append table55 (prime_append table56 (prime_append table57 (prime_append table58 (prime_append table60 (prime_append table61 (prime_append table62 table63)))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 7, 11, 13, 17, 19, 23, 47, 59, 233, 1019, 8803, 10399, 13513, 16691, 23911, 40241, 78479, 152519, 182747, 284651, 662149, 3527549, 6625387, 10425263, 23261759, 152983139] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [6297059, 7945789, 8771857, 9994799, 26501549, 27041953, 48203609, 69375437, 84661177, 84668659, 86020717, 87672509, 145953683, 161464627, 305966279, 325664627] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table81 : ∀ p ∈ ([343615661, 474428099, 599786069, 612103967, 720809339, 899564581, 918155153, 960266563, 1134585359, 1438898261, 1715999309, 1905820769, 2403763487, 3285158759, 3394168511, 4312988389] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (343615661,3,29,[2, 2, 5, 17180783]),
    (474428099,2,29,[2, 237214049]),
    (599786069,2,30,[2, 2, 7, 7, 211, 14503]),
    (612103967,5,30,[2, 306051983]),
    (720809339,2,30,[2, 211, 1708079]),
    (899564581,7,30,[2, 2, 3, 3, 5, 101, 49481]),
    (918155153,3,30,[2, 2, 2, 2, 47, 337, 3623]),
    (960266563,3,30,[2, 3, 521, 307187]),
    (1134585359,13,31,[2, 43, 47, 280699]),
    (1438898261,2,31,[2, 2, 5, 71944913]),
    (1715999309,2,31,[2, 2, 428999827]),
    (1905820769,3,31,[2, 2, 2, 2, 2, 17, 83, 42209]),
    (2403763487,5,32,[2, 59, 20370877]),
    (3285158759,7,32,[2, 7, 83, 2827159]),
    (3394168511,13,32,[2, 5, 1193, 284507]),
    (4312988389,2,33,[2, 2, 3, 3, 421, 284573])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 17, 43, 47, 59, 83, 101, 211, 337, 421, 521, 1193, 3623, 14503, 42209, 49481, 280699, 284507, 284573, 307187, 1708079, 2827159, 17180783, 20370877, 71944913, 237214049, 306051983, 428999827] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table4 (prime_append table25 (prime_append table53 (prime_append table54 (prime_append table55 (prime_append table56 (prime_append table57 (prime_append table59 (prime_append table60 (prime_append table61 (prime_append table62 table63))))))))))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 17, 43, 47, 59, 83, 101, 211, 337, 421, 521, 1193, 3623, 14503, 42209, 49481, 280699, 284507, 284573, 307187, 1708079, 2827159, 17180783, 20370877, 71944913, 237214049, 306051983, 428999827] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [343615661, 474428099, 599786069, 612103967, 720809339, 899564581, 918155153, 960266563, 1134585359, 1438898261, 1715999309, 1905820769, 2403763487, 3285158759, 3394168511, 4312988389] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table82 : ∀ p ∈ ([4807012747, 4872394577, 9839110753, 12317523121] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (4807012747,2,33,[2, 3, 191, 4194601]),
    (4872394577,3,33,[2, 2, 2, 2, 7, 7, 7, 887827]),
    (9839110753,5,34,[2, 2, 2, 2, 2, 3, 3, 23, 1485373]),
    (12317523121,39,34,[2, 2, 2, 2, 3, 3, 3, 5, 7, 47, 17333])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 23, 47, 191, 17333, 887827, 1485373, 4194601] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table54 (prime_append table59 table60)))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 23, 47, 191, 17333, 887827, 1485373, 4194601] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [4807012747, 4872394577, 9839110753, 12317523121] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table83 : ∀ p ∈ ([12443785631, 17393788859, 37036682381, 41999048677] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (12443785631,14,34,[2, 5, 17, 131, 558769]),
    (17393788859,2,35,[2, 47, 379, 488233]),
    (37036682381,3,36,[2, 2, 5, 241, 2767, 2777]),
    (41999048677,2,36,[2, 2, 3, 3, 13, 89741557])]
  have prev : ∀ p ∈ ([2, 3, 5, 13, 17, 47, 131, 241, 379, 2767, 2777, 488233, 558769, 89741557] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table3 (prime_append table28 (prime_append table53 (prime_append table58 table62))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 13, 17, 47, 131, 241, 379, 2767, 2777, 488233, 558769, 89741557] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [12443785631, 17393788859, 37036682381, 41999048677] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table84 : ∀ p ∈ ([82374531191, 83417087107, 94327913063, 95609287049] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (82374531191,7,37,[2, 5, 7, 103, 229, 49891]),
    (83417087107,3,37,[2, 3, 3, 59, 78547163]),
    (94327913063,5,37,[2, 153589, 307079]),
    (95609287049,3,37,[2, 2, 2, 11, 2477, 438623])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 59, 103, 229, 2477, 49891, 153589, 307079, 438623, 78547163] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table39 (prime_append table53 (prime_append table56 (prime_append table57 (prime_append table58 table62)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 59, 103, 229, 2477, 49891, 153589, 307079, 438623, 78547163] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [82374531191, 83417087107, 94327913063, 95609287049] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table85 : ∀ p ∈ ([137195993189, 222589376879, 240465256453, 255755909159] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (137195993189,2,37,[2, 2, 34298998297]),
    (222589376879,7,38,[2, 11, 19, 532510471]),
    (240465256453,2,38,[2, 2, 3, 3, 2729, 2447633]),
    (255755909159,7,38,[2, 31, 4125095309])]
  have prev : ∀ p ∈ ([2, 3, 11, 19, 31, 2729, 2447633, 532510471, 4125095309, 34298998297] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table12 (prime_append table60 (prime_append table63 (prime_append table65 table67))))) (by decide +kernel)
  have cert := extend_table [2, 3, 11, 19, 31, 2729, 2447633, 532510471, 4125095309, 34298998297] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [137195993189, 222589376879, 240465256453, 255755909159] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table86 : ∀ p ∈ ([258283240147, 260376637387, 300467802773, 402598942129] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (258283240147,2,38,[2, 3, 3, 53, 270737149]),
    (260376637387,5,38,[2, 3, 69463, 624737]),
    (300467802773,2,39,[2, 2, 75116950693]),
    (402598942129,13,39,[2, 2, 2, 2, 3, 3, 43, 65019209])]
  have prev : ∀ p ∈ ([2, 3, 43, 53, 69463, 624737, 65019209, 270737149, 75116950693] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table42 (prime_append table56 (prime_append table62 (prime_append table63 table68))))) (by decide +kernel)
  have cert := extend_table [2, 3, 43, 53, 69463, 624737, 65019209, 270737149, 75116950693] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [258283240147, 260376637387, 300467802773, 402598942129] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table87 : ∀ p ∈ ([680014498441, 750620537411, 1127908305677, 2314824169607] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (680014498441,7,40,[2, 2, 2, 3, 5, 19, 298251973]),
    (750620537411,2,40,[2, 5, 59, 79, 16104281]),
    (1127908305677,2,41,[2, 2, 541, 2371, 219829]),
    (2314824169607,5,42,[2, 13, 273433, 325607])]
  have prev : ∀ p ∈ ([2, 3, 5, 13, 19, 59, 79, 541, 2371, 219829, 273433, 325607, 16104281, 298251973] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table5 (prime_append table12 (prime_append table40 (prime_append table57 (prime_append table58 (prime_append table61 table63))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 13, 19, 59, 79, 541, 2371, 219829, 273433, 325607, 16104281, 298251973] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [680014498441, 750620537411, 1127908305677, 2314824169607] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table88 : ∀ p ∈ ([5795976882317, 10479921648241, 26821168009247, 112216581515869] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (5795976882317,2,43,[2, 2, 29, 3319, 15054329]),
    (10479921648241,7,44,[2, 2, 2, 2, 3, 5, 11, 29, 136885079]),
    (26821168009247,5,45,[2, 13, 342679, 3010349]),
    (112216581515869,2,47,[2, 2, 3, 821, 10111, 1126519])]
  have prev : ∀ p ∈ ([2, 3, 5, 11, 13, 29, 821, 3319, 10111, 342679, 1126519, 3010349, 15054329, 136885079] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table6 (prime_append table13 (prime_append table33 (prime_append table41 (prime_append table59 (prime_append table60 (prime_append table61 table63)))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 11, 13, 29, 821, 3319, 10111, 342679, 1126519, 3010349, 15054329, 136885079] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [5795976882317, 10479921648241, 26821168009247, 112216581515869] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table89 : ∀ p ∈ ([126604070716681, 149837114264909] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (126604070716681,14,47,[2, 2, 2, 3, 3, 5, 29, 20389, 594773]),
    (149837114264909,3,48,[2, 2, 7, 31, 47, 3672838373])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 29, 31, 47, 20389, 594773, 3672838373] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table55 (prime_append table58 table64))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 29, 31, 47, 20389, 594773, 3672838373] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [126604070716681, 149837114264909] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table90 : ∀ p ∈ ([403257766365791, 1708227311415841] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (403257766365791,7,49,[2, 5, 7, 23, 29, 3463, 2494057]),
    (1708227311415841,7,51,[2, 2, 2, 2, 2, 3, 3, 5, 41, 233, 124177637])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 23, 29, 41, 233, 3463, 2494057, 124177637] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table28 (prime_append table60 table63)))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 23, 29, 41, 233, 3463, 2494057, 124177637] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [403257766365791, 1708227311415841] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table91 : ∀ p ∈ ([1918703838938309, 2706361598081707] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1918703838938309,2,51,[2, 2, 23, 1091137, 19113527]),
    (2706361598081707,2,52,[2, 3, 451060266346951])]
  have prev : ∀ p ∈ ([2, 3, 23, 1091137, 19113527, 451060266346951] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table59 (prime_append table61 table75))) (by decide +kernel)
  have cert := extend_table [2, 3, 23, 1091137, 19113527, 451060266346951] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1918703838938309, 2706361598081707] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table92 : ∀ p ∈ ([3505052761739407, 14427527504156149] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (3505052761739407,5,52,[2, 3, 3, 31, 79, 46447, 1711889]),
    (14427527504156149,7,54,[2, 2, 3, 37, 499, 81197, 801989])]
  have prev : ∀ p ∈ ([2, 3, 31, 37, 79, 499, 46447, 81197, 801989, 1711889] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table4 (prime_append table36 (prime_append table42 (prime_append table56 table59))))) (by decide +kernel)
  have cert := extend_table [2, 3, 31, 37, 79, 499, 46447, 81197, 801989, 1711889] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [3505052761739407, 14427527504156149] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table93 : ∀ p ∈ ([2328315077876311801] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (2328315077876311801,11,62,[2, 2, 2, 3, 3, 5, 5, 47, 487, 503, 112350353])]
  have prev : ∀ p ∈ ([2, 3, 5, 47, 487, 503, 112350353] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table4 (prime_append table24 table62))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 47, 487, 503, 112350353] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [2328315077876311801] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table94 : ∀ p ∈ ([441319, 4074743, 5472983, 7560023, 68299513, 88449133, 96407219, 145356509, 151528081, 175345019, 319920067, 324503437, 378013247, 555003497, 654187969, 1751444197] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (441319,7,19,[2, 3, 73553]),
    (4074743,5,22,[2, 7, 7, 41579]),
    (5472983,5,23,[2, 2736491]),
    (7560023,5,23,[2, 109, 34679]),
    (68299513,5,27,[2, 2, 2, 3, 23, 123731]),
    (88449133,2,27,[2, 2, 3, 199, 37039]),
    (96407219,2,27,[2, 48203609]),
    (145356509,2,28,[2, 2, 11, 3303557]),
    (151528081,14,28,[2, 2, 2, 2, 3, 5, 11, 57397]),
    (175345019,2,28,[2, 87672509]),
    (319920067,2,29,[2, 3, 3, 59, 301243]),
    (324503437,6,29,[2, 2, 3, 27041953]),
    (378013247,5,29,[2, 13, 19, 765209]),
    (555003497,3,30,[2, 2, 2, 69375437]),
    (654187969,13,30,[2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 54083]),
    (1751444197,2,31,[2, 2, 3, 145953683])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 19, 23, 59, 109, 199, 34679, 37039, 41579, 54083, 57397, 73553, 123731, 301243, 765209, 2736491, 3303557, 27041953, 48203609, 69375437, 87672509, 145953683] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table2 (prime_append table78 (prime_append table79 table80))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 19, 23, 59, 109, 199, 34679, 37039, 41579, 54083, 57397, 73553, 123731, 301243, 765209, 2736491, 3303557, 27041953, 48203609, 69375437, 87672509, 145953683] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [441319, 4074743, 5472983, 7560023, 68299513, 88449133, 96407219, 145356509, 151528081, 175345019, 319920067, 324503437, 378013247, 555003497, 654187969, 1751444197] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table95 : ∀ p ∈ ([2605317017, 4346254037, 6570317519, 38460357769] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (2605317017,3,32,[2, 2, 2, 325664627]),
    (4346254037,2,33,[2, 2, 41, 26501549]),
    (6570317519,17,33,[2, 3285158759]),
    (38460357769,23,36,[2, 2, 2, 3, 7, 73, 3136037])]
  have prev : ∀ p ∈ ([2, 3, 7, 41, 73, 3136037, 26501549, 325664627, 3285158759] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table79 (prime_append table80 table81))) (by decide +kernel)
  have cert := extend_table [2, 3, 7, 41, 73, 3136037, 26501549, 325664627, 3285158759] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [2605317017, 4346254037, 6570317519, 38460357769] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table96 : ∀ p ∈ ([60570491713, 94885744559, 129679161617, 188655826127] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (60570491713,5,36,[2, 2, 2, 2, 2, 2, 3, 787, 400853]),
    (94885744559,7,37,[2, 11, 4312988389]),
    (129679161617,3,37,[2, 2, 2, 2, 3671, 2207831]),
    (188655826127,5,38,[2, 94327913063])]
  have prev : ∀ p ∈ ([2, 3, 11, 787, 3671, 400853, 2207831, 4312988389, 94327913063] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table25 (prime_append table29 (prime_append table78 (prime_append table79 (prime_append table81 table84)))))) (by decide +kernel)
  have cert := extend_table [2, 3, 11, 787, 3671, 400853, 2207831, 4312988389, 94327913063] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [60570491713, 94885744559, 129679161617, 188655826127] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table97 : ∀ p ∈ ([364869548993, 645997442681, 4503723224467, 13888945017643] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (364869548993,3,39,[2, 2, 2, 2, 2, 2, 13, 101, 4342031]),
    (645997442681,3,40,[2, 2, 2, 5, 47, 343615661]),
    (4503723224467,3,43,[2, 3, 750620537411]),
    (13888945017643,2,44,[2, 3, 2314824169607])]
  have prev : ∀ p ∈ ([2, 3, 5, 13, 47, 101, 4342031, 343615661, 750620537411, 2314824169607] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table1 (prime_append table79 (prime_append table81 table87)))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 13, 47, 101, 4342031, 343615661, 750620537411, 2314824169607] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [364869548993, 645997442681, 4503723224467, 13888945017643] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table98 : ∀ p ∈ ([74270752671883, 14517279160048381, 17281353553443827, 259695492103595609] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (74270752671883,2,47,[2, 3, 13, 1321, 720809339]),
    (14517279160048381,2,54,[2, 2, 3, 5, 1087, 222589376879]),
    (17281353553443827,2,54,[2, 7, 11, 112216581515869]),
    (259695492103595609,3,58,[2, 2, 2, 124673, 260376637387])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 1087, 1321, 124673, 720809339, 222589376879, 260376637387, 112216581515869] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table9 (prime_append table25 (prime_append table38 (prime_append table81 (prime_append table85 (prime_append table86 table88))))))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 11, 13, 1087, 1321, 124673, 720809339, 222589376879, 260376637387, 112216581515869] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [74270752671883, 14517279160048381, 17281353553443827, 259695492103595609] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table99 : ∀ p ∈ ([8149487, 105840323, 884491331, 1239223753, 2996371347523, 6346416356971, 776674434756536401] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (8149487,5,23,[2, 4074743]),
    (105840323,2,27,[2, 7, 7560023]),
    (884491331,11,30,[2, 5, 88449133]),
    (1239223753,7,31,[2, 2, 2, 3, 3, 3, 13, 441319]),
    (2996371347523,2,42,[2, 3, 7, 223, 319920067]),
    (6346416356971,3,43,[2, 3, 5, 38653, 5472983]),
    (776674434756536401,22,60,[2, 2, 2, 2, 3, 5, 5, 7, 23, 31, 129679161617])]
  have prev : ∀ p ∈ ([2, 3, 5, 7, 13, 23, 31, 223, 38653, 441319, 4074743, 5472983, 7560023, 88449133, 319920067, 129679161617] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table2 (prime_append table36 (prime_append table94 table96)))) (by decide +kernel)
  have cert := extend_table [2, 3, 5, 7, 13, 23, 31, 223, 38653, 441319, 4074743, 5472983, 7560023, 88449133, 319920067, 129679161617] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [8149487, 105840323, 884491331, 1239223753, 2996371347523, 6346416356971, 776674434756536401] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table100 : ∀ p ∈ ([211680647, 7075930649, 63464163569711, 37889060536832003] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (211680647,5,28,[2, 105840323]),
    (7075930649,3,33,[2, 2, 2, 884491331]),
    (63464163569711,7,46,[2, 5, 6346416356971]),
    (37889060536832003,2,56,[2, 487, 31391, 1239223753])]
  have prev : ∀ p ∈ ([2, 5, 487, 31391, 105840323, 884491331, 1239223753, 6346416356971] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 (prime_append table4 (prime_append table19 table99))) (by decide +kernel)
  have cert := extend_table [2, 5, 487, 31391, 105840323, 884491331, 1239223753, 6346416356971] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [211680647, 7075930649, 63464163569711, 37889060536832003] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem table101 : ∀ p ∈ ([1270083883] : List ℕ), p.Prime := by
  let rows : List (ℕ × ℕ × ℕ × List ℕ) := [
    (1270083883,2,31,[2, 3, 211680647])]
  have prev : ∀ p ∈ ([2, 3, 211680647] : List ℕ),p.Prime := by
    exact prime_subset _ (prime_append table0 table100) (by decide +kernel)
  have cert := extend_table [2, 3, 211680647] rows prev (by decide +kernel)
  rw [show rows.map Prod.fst = [1270083883] from by decide] at cert
  exact fun p hp => cert p (List.mem_append_left _ hp)

theorem factorBlock0 : Squarefree (113184485220693098907859702863611 : ℕ) := by
  apply squarefree_sublist [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] _ _ (by decide +kernel)
  exact prime_subset _ table0 (by decide +kernel)

theorem factorBlock1 : Squarefree (8370757579822998129617898625035293856715117 : ℕ) := by
  apply squarefree_sublist [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table0 (prime_append table1 table2)) (by decide +kernel)

theorem factorBlock2 : Squarefree (1366374117860670933492901270243460473942353776489 : ℕ) := by
  apply squarefree_sublist [197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317] [197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table2 (prime_append table3 table24)) (by decide +kernel)

theorem factorBlock3 : Squarefree (23008722572010342666173531899956252616916735971132913 : ℕ) := by
  apply squarefree_sublist [331, 337, 347, 353, 367, 379, 383, 389, 397, 401, 421, 433, 449, 457, 461, 467, 479, 499, 509, 521] [331, 337, 347, 353, 367, 379, 383, 389, 397, 401, 421, 433, 449, 457, 461, 467, 479, 499, 509, 521] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table3 (prime_append table4 table24)) (by decide +kernel)

theorem factorBlock4 : Squarefree (116413024979745549084607642876783770248275926116763826621 : ℕ) := by
  apply squarefree_sublist [523, 541, 547, 557, 563, 569, 601, 607, 619, 631, 661, 673, 677, 683, 701, 709, 719, 733, 739, 743] [523, 541, 547, 557, 563, 569, 601, 607, 619, 631, 661, 673, 677, 683, 701, 709, 719, 733, 739, 743] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table5 (prime_append table6 (prime_append table24 table53))) (by decide +kernel)

theorem factorBlock5 : Squarefree (50845968256822365705032302146830846949897490211195617636889 : ℕ) := by
  apply squarefree_sublist [751, 757, 769, 773, 797, 811, 829, 839, 859, 863, 877, 881, 907, 911, 919, 937, 941, 947, 953, 967] [751, 757, 769, 773, 797, 811, 829, 839, 859, 863, 877, 881, 907, 911, 919, 937, 941, 947, 953, 967] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table6 (prime_append table7 (prime_append table24 table25))) (by decide +kernel)

theorem factorBlock6 : Squarefree (10616208396324859869733938589552936514400416034878580117104293 : ℕ) := by
  apply squarefree_sublist [983, 1009, 1019, 1031, 1051, 1087, 1091, 1093, 1097, 1103, 1109, 1123, 1129, 1151, 1163, 1213, 1237, 1291, 1297, 1307] [983, 1009, 1019, 1031, 1051, 1087, 1091, 1093, 1097, 1103, 1109, 1123, 1129, 1151, 1163, 1213, 1237, 1291, 1297, 1307] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table7 (prime_append table8 (prime_append table9 (prime_append table25 (prime_append table26 table53))))) (by decide +kernel)

theorem factorBlock7 : Squarefree (17153490074670729936308777600603571435304800010391247096183417229 : ℕ) := by
  apply squarefree_sublist [1373, 1427, 1429, 1453, 1471, 1493, 1543, 1549, 1567, 1597, 1601, 1607, 1637, 1733, 1777, 1823, 1847, 1933, 1949, 1951] [1373, 1427, 1429, 1453, 1471, 1493, 1543, 1549, 1567, 1597, 1601, 1607, 1637, 1733, 1777, 1823, 1847, 1933, 1949, 1951] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table9 (prime_append table10 (prime_append table11 (prime_append table26 table27)))) (by decide +kernel)

theorem factorBlock8 : Squarefree (20672726179259711111456262461644026059347821205774781706386119189943 : ℕ) := by
  apply squarefree_sublist [2063, 2089, 2129, 2161, 2179, 2207, 2213, 2221, 2269, 2287, 2297, 2347, 2383, 2411, 2417, 2477, 2521, 2543, 2671, 2677] [2063, 2089, 2129, 2161, 2179, 2207, 2213, 2221, 2269, 2287, 2297, 2347, 2383, 2411, 2417, 2477, 2521, 2543, 2671, 2677] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table11 (prime_append table12 (prime_append table27 (prime_append table28 table53)))) (by decide +kernel)

theorem factorBlock9 : Squarefree (6824132624004462048655531669229941381112848840949908791101805510640381 : ℕ) := by
  apply squarefree_sublist [2693, 2707, 2767, 2789, 2791, 2897, 2953, 2957, 3001, 3041, 3167, 3191, 3253, 3313, 3319, 3347, 3467, 3469, 3571, 3623] [2693, 2707, 2767, 2789, 2791, 2897, 2953, 2957, 3001, 3041, 3167, 3191, 3253, 3313, 3319, 3347, 3467, 3469, 3571, 3623] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table12 (prime_append table13 (prime_append table28 table53))) (by decide +kernel)

theorem factorBlock10 : Squarefree (6687990018577708065695160144402256688364225357015521709141883448922266827 : ℕ) := by
  apply squarefree_sublist [3677, 3701, 3851, 3943, 3947, 3967, 4129, 4177, 4243, 4283, 4373, 4481, 4513, 4721, 4871, 4919, 4943, 4969, 5153, 5209] [3677, 3701, 3851, 3943, 3947, 3967, 4129, 4177, 4243, 4283, 4373, 4481, 4513, 4721, 4871, 4919, 4943, 4969, 5153, 5209] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table13 (prime_append table14 (prime_append table15 (prime_append table29 (prime_append table30 (prime_append table53 table78)))))) (by decide +kernel)

theorem factorBlock11 : Squarefree (7430775588015094376983918678819160273679878473385110414098564845788383816811 : ℕ) := by
  apply squarefree_sublist [5333, 5417, 5519, 5521, 5779, 5857, 5903, 6151, 6199, 6311, 6379, 6389, 6547, 6673, 6709, 6737, 6763, 6823, 6869, 6883] [5333, 5417, 5519, 5521, 5779, 5857, 5903, 6151, 6199, 6311, 6379, 6389, 6547, 6673, 6709, 6737, 6763, 6823, 6869, 6883] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table15 (prime_append table16 (prime_append table30 (prime_append table31 table54)))) (by decide +kernel)

theorem factorBlock12 : Squarefree (1745912239664105929700833974340284879352665850383502932829736010686171255780327 : ℕ) := by
  apply squarefree_sublist [6907, 6911, 6949, 7159, 7193, 7219, 7297, 7559, 7589, 8117, 8573, 8647, 8929, 8941, 9041, 9091, 9221, 9349, 9901, 10037] [6907, 6911, 6949, 7159, 7193, 7219, 7297, 7559, 7589, 8117, 8573, 8647, 8929, 8941, 9041, 9091, 9221, 9349, 9901, 10037] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table16 (prime_append table17 (prime_append table31 (prime_append table32 table54)))) (by decide +kernel)

theorem factorBlock13 : Squarefree (17325324268511965302087786090308980539215237461803321045087405274193589807730710037 : ℕ) := by
  apply squarefree_sublist [10111, 10891, 10957, 11443, 11549, 11617, 11833, 11987, 12049, 12451, 12671, 12893, 13591, 13841, 14327, 14503, 15031, 15439, 16787, 17669] [10111, 10891, 10957, 11443, 11549, 11617, 11833, 11987, 12049, 12451, 12671, 12893, 13591, 13841, 14327, 14503, 15031, 15439, 16787, 17669] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table17 (prime_append table18 (prime_append table33 (prime_append table34 table54)))) (by decide +kernel)

theorem factorBlock14 : Squarefree (1472031457019338888909043103167973934611439152748944699672440936432609239623658015158629 : ℕ) := by
  apply squarefree_sublist [18077, 18793, 19441, 19489, 19531, 19801, 20089, 20641, 21121, 21481, 24083, 24793, 25657, 25913, 26003, 26111, 26431, 27011, 28513, 28649] [18077, 18793, 19441, 19489, 19531, 19801, 20089, 20641, 21121, 21481, 24083, 24793, 25657, 25913, 26003, 26111, 26431, 27011, 28513, 28649] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table18 (prime_append table19 (prime_append table35 table55))) (by decide +kernel)

theorem factorBlock15 : Squarefree (15458765673026537166673105563581143024287898756454355499358557686714491508089782986892161697 : ℕ) := by
  apply squarefree_sublist [28657, 29287, 29437, 29683, 32443, 33179, 33247, 34703, 34747, 35863, 37511, 37561, 38791, 39043, 40763, 42221, 42433, 43793, 44579, 44771] [28657, 29287, 29437, 29683, 32443, 33179, 33247, 34703, 34747, 35863, 37511, 37561, 38791, 39043, 40763, 42221, 42433, 43793, 44579, 44771] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table19 (prime_append table20 (prime_append table35 (prime_append table36 (prime_append table55 table78))))) (by decide +kernel)

theorem factorBlock16 : Squarefree (1764082831518565698970320177786528055332305380032875572175711358664236222271286806110757234910027 : ℕ) := by
  apply squarefree_sublist [47681, 47777, 50741, 51721, 54833, 57973, 58109, 59369, 63443, 66343, 67589, 69389, 70117, 71287, 72689, 73471, 75017, 80849, 90481, 93047] [47681, 47777, 50741, 51721, 54833, 57973, 58109, 59369, 63443, 66343, 67589, 69389, 70117, 71287, 72689, 73471, 75017, 80849, 90481, 93047] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table20 (prime_append table36 (prime_append table37 (prime_append table56 table78)))) (by decide +kernel)

theorem factorBlock17 : Squarefree (513102290846129426389831534343187641537271993324836778002636453528272905315064450025366811735761907131 : ℕ) := by
  apply squarefree_sublist [93487, 93911, 94709, 102539, 103681, 106349, 106949, 109441, 114769, 116849, 131317, 135721, 140983, 141961, 142099, 144481, 144577, 145501, 148249, 152249] [93487, 93911, 94709, 102539, 103681, 106349, 106949, 109441, 114769, 116849, 131317, 135721, 140983, 141961, 142099, 144481, 144577, 145501, 148249, 152249] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table20 (prime_append table21 (prime_append table38 (prime_append table39 (prime_append table56 (prime_append table57 table78)))))) (by decide +kernel)

theorem factorBlock18 : Squarefree (101469620967682855528861311234831512422401369700068784047762386397229832749848435585830631630385412557086457 : ℕ) := by
  apply squarefree_sublist [165469, 177209, 181031, 183611, 184463, 186377, 187763, 192323, 193607, 200597, 206477, 239713, 259991, 265241, 269341, 275449, 286381, 298607, 313777, 317777] [165469, 177209, 181031, 183611, 184463, 186377, 187763, 192323, 193607, 200597, 206477, 239713, 259991, 265241, 269341, 275449, 286381, 298607, 313777, 317777] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table21 (prime_append table39 (prime_append table40 (prime_append table41 (prime_append table57 (prime_append table58 table78)))))) (by decide +kernel)

theorem factorBlock19 : Squarefree (303724645303898161138754141664721230902194176809658207741532666369420917812600792451453314860626302495299843758307 : ℕ) := by
  apply squarefree_sublist [342679, 345311, 353069, 384331, 390479, 400291, 411241, 474541, 495323, 512593, 514229, 517717, 518261, 521393, 537413, 546869, 563357, 570601, 581393, 618119] [342679, 345311, 353069, 384331, 390479, 400291, 411241, 474541, 495323, 512593, 514229, 517717, 518261, 521393, 537413, 546869, 563357, 570601, 581393, 618119] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table21 (prime_append table41 (prime_append table42 (prime_append table58 table79)))) (by decide +kernel)

theorem factorBlock20 : Squarefree (56794864986023508409359365344661275342438067787954203589227059123582438312227897689209050994454599641926892316152377459 : ℕ) := by
  apply squarefree_sublist [638023, 639679, 661603, 696533, 719419, 758003, 772631, 787357, 800483, 863179, 865121, 922741, 950479, 988681, 1004659, 1025273, 1028773, 1140577, 1188263, 1222789] [638023, 639679, 661603, 696533, 719419, 758003, 772631, 787357, 800483, 863179, 865121, 922741, 950479, 988681, 1004659, 1025273, 1028773, 1140577, 1188263, 1222789] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table22 (prime_append table42 (prime_append table43 (prime_append table58 (prime_append table59 table79))))) (by decide +kernel)

theorem factorBlock21 : Squarefree (2164552452248678559444663975753814703575475492780988278318223880306808730022755565526236718285985930909299515157023220842193879 : ℕ) := by
  apply squarefree_sublist [1302869, 1429913, 1550819, 1624223, 1744097, 1767037, 1867237, 2024599, 2040193, 2119319, 2233951, 2268221, 2271683, 2418077, 2517127, 2529893, 2538293, 2568509, 2778911, 2851327] [1302869, 1429913, 1550819, 1624223, 1744097, 1767037, 1867237, 2024599, 2040193, 2119319, 2233951, 2268221, 2271683, 2418077, 2517127, 2529893, 2538293, 2568509, 2778911, 2851327] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table22 (prime_append table43 (prime_append table44 (prime_append table59 (prime_append table60 table79))))) (by decide +kernel)

theorem factorBlock22 : Squarefree (190216703518043603398951007047671840093767957706964391102198513441728243469345132215298830411847772733104934323478757160706158643279 : ℕ) := by
  apply squarefree_sublist [2851399, 2851441, 2892403, 2985751, 3004553, 3010349, 3011711, 3075881, 3111319, 3206767, 3382991, 3603659, 3759433, 4111487, 4574149, 4832521, 4839761, 4991123, 5442109, 5918111] [2851399, 2851441, 2892403, 2985751, 3004553, 3010349, 3011711, 3075881, 3111319, 3206767, 3382991, 3603659, 3759433, 4111487, 4574149, 4832521, 4839761, 4991123, 5442109, 5918111] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table22 (prime_append table44 (prime_append table45 (prime_append table60 table79)))) (by decide +kernel)

theorem factorBlock23 : Squarefree (1911109523929039285566066484739077014322950336277568589390352721473080791310373296415927390000491319300445334088972673683944103334456841287 : ℕ) := by
  apply squarefree_sublist [6001019, 6168709, 6297059, 6376021, 6637447, 7300571, 7361423, 7751789, 7945789, 8109853, 8149487, 8555831, 8771857, 9375829, 9445043, 9994799, 10210637, 10707187, 10956541, 11128427] [6001019, 6168709, 6297059, 6376021, 6637447, 7300571, 7361423, 7751789, 7945789, 8109853, 8149487, 8555831, 8771857, 9375829, 9445043, 9994799, 10210637, 10707187, 10956541, 11128427] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table22 (prime_append table45 (prime_append table61 (prime_append table80 table99)))) (by decide +kernel)

theorem factorBlock24 : Squarefree (52411729905355978506176376240323022345478908796073946116286053857682314629908785215170808772038057363233223529666616430347724365695949926236642953 : ℕ) := by
  apply squarefree_sublist [11201059, 11258579, 12078881, 12740489, 13766891, 14889869, 14930263, 15176501, 18120287, 18149641, 18810403, 19520911, 21532501, 24155233, 26608727, 27649073, 29134601, 34933727, 35081611, 35239681] [11201059, 11258579, 12078881, 12740489, 13766891, 14889869, 14930263, 15176501, 18120287, 18149641, 18810403, 19520911, 21532501, 24155233, 26608727, 27649073, 29134601, 34933727, 35081611, 35239681] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table22 (prime_append table45 (prime_append table46 (prime_append table61 table62)))) (by decide +kernel)

theorem factorBlock25 : Squarefree (2754328383056698149646836472115775317174208083410350061700280166488211862266442338227210264431021930007614605363547606232953887249152645269373293901889022879 : ℕ) := by
  apply squarefree_sublist [37313509, 39087703, 41818241, 49414397, 49437263, 51166279, 54018521, 55945741, 65740583, 67469977, 68299513, 74928559, 83875303, 84661177, 84668659, 86020717, 86963021, 96407219, 102193207, 118856461] [37313509, 39087703, 41818241, 49414397, 49437263, 51166279, 54018521, 55945741, 65740583, 67469977, 68299513, 74928559, 83875303, 84661177, 84668659, 86020717, 86963021, 96407219, 102193207, 118856461] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table22 (prime_append table46 (prime_append table47 (prime_append table62 (prime_append table80 table94))))) (by decide +kernel)

theorem factorBlock26 : Squarefree (16916233221130155946865118835567360160174640547797420675281794242268725244842995869679323241765198439006838556386815511233587488602058646624132626061478706313564929381 : ℕ) := by
  apply squarefree_sublist [121768597, 127697369, 130010999, 135947789, 145356509, 151528081, 161464627, 175345019, 199652773, 203307361, 207083491, 209611637, 230686501, 235782991, 261399601, 305966279, 306051983, 324503437, 350207569, 370248451] [121768597, 127697369, 130010999, 135947789, 145356509, 151528081, 161464627, 175345019, 199652773, 203307361, 207083491, 209611637, 230686501, 235782991, 261399601, 305966279, 306051983, 324503437, 350207569, 370248451] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table22 (prime_append table23 (prime_append table47 (prime_append table48 (prime_append table63 (prime_append table80 table94)))))) (by decide +kernel)

theorem factorBlock27 : Squarefree (492884718726249376831499565758984883664295400706286105959621669400553459472051203627989782691482592050028905778744813257448664422137990636519179764284567686259533807055086523307 : ℕ) := by
  apply squarefree_sublist [378013247, 423822689, 433494437, 463531837, 474428099, 555003497, 599786069, 612103967, 616009679, 654187969, 690485287, 831986411, 843961423, 899564581, 918155153, 960266563, 961504559, 967422947, 968444773, 1134585359] [378013247, 423822689, 433494437, 463531837, 474428099, 555003497, 599786069, 612103967, 616009679, 654187969, 690485287, 831986411, 843961423, 899564581, 918155153, 960266563, 961504559, 967422947, 968444773, 1134585359] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table48 (prime_append table63 (prime_append table64 (prime_append table81 table94)))) (by decide +kernel)

theorem factorBlock28 : Squarefree (207581827731495122800181370277684704293323706458566314111808696031881003155352075383989299859483603121961653537901933044426709490562817821488830372115035233124604384403957030785958845031 : ℕ) := by
  apply squarefree_sublist [1140655501, 1157678377, 1270083883, 1294002317, 1311047681, 1438898261, 1516327711, 1570263901, 1591232711, 1715999309, 1751444197, 1905820769, 2403665279, 2403763183, 2403763487, 2605317017, 2710260697, 2838533623, 2875585709, 2918680697] [1140655501, 1157678377, 1270083883, 1294002317, 1311047681, 1438898261, 1516327711, 1570263901, 1591232711, 1715999309, 1751444197, 1905820769, 2403665279, 2403763183, 2403763487, 2605317017, 2710260697, 2838533623, 2875585709, 2918680697] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table48 (prime_append table64 (prime_append table81 (prime_append table94 (prime_append table95 table101))))) (by decide +kernel)

theorem factorBlock29 : Squarefree (19978086462621867885641110390384208703807214770697576906520780807190426837153959302780065094703935059798067144577557344908234425892749581994684419917871426986172137253784559993678986835124193970419 : ℕ) := by
  apply squarefree_sublist [2971215073, 3394168511, 3881495897, 4233357211, 4346254037, 4692751597, 4807012747, 4807451951, 4872394577, 5391352997, 6570317519, 6643838879, 7075930649, 9839110753, 10745088481, 10749957121, 12280217041, 12317523121, 12443785631, 14736206161] [2971215073, 3394168511, 3881495897, 4233357211, 4346254037, 4692751597, 4807012747, 4807451951, 4872394577, 5391352997, 6570317519, 6643838879, 7075930649, 9839110753, 10745088481, 10749957121, 12280217041, 12317523121, 12443785631, 14736206161] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table23 (prime_append table48 (prime_append table49 (prime_append table65 (prime_append table66 (prime_append table81 (prime_append table82 (prime_append table83 (prime_append table95 table100))))))))) (by decide +kernel)

theorem factorBlock30 : Squarefree (124627136382979170986339214812748357905463466268779912162029834364123588783062364784565558836996752020734927675994770105790061669310833826992900664203680643914519980485102421866754853131935619993675910928411218337 : ℕ) := by
  apply squarefree_sublist [15137814733, 16300189663, 16475625721, 17253508523, 17393788859, 33107814709, 37036682381, 38460357769, 41999048677, 42986035177, 45170286743, 46165371073, 48976845557, 52525791233, 60570491713, 69791772317, 81143477963, 82374531191, 83417087107, 94885744559] [15137814733, 16300189663, 16475625721, 17253508523, 17393788859, 33107814709, 37036682381, 38460357769, 41999048677, 42986035177, 45170286743, 46165371073, 48976845557, 52525791233, 60570491713, 69791772317, 81143477963, 82374531191, 83417087107, 94885744559] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table50 (prime_append table51 (prime_append table66 (prime_append table67 (prime_append table68 (prime_append table83 (prime_append table84 (prime_append table95 table96)))))))) (by decide +kernel)

theorem factorBlock31 : Squarefree (416550851338438986986856087535362173751155619629798342255281472366682739487667598953655865453598413809995114886303721259803845515921633786675983863290762113183316014422020434259050739056583677172289781723337704107189319175989581 : ℕ) := by
  apply squarefree_sublist [95609287049, 137195993189, 137799161977, 149958898987, 182717648077, 186812208641, 188655826127, 215796617947, 215840520101, 240465256453, 247175128267, 255755909159, 258283240147, 264471696253, 300467802773, 364869548993, 402598942129, 440795417353, 468390737131, 541454972119] [95609287049, 137195993189, 137799161977, 149958898987, 182717648077, 186812208641, 188655826127, 215796617947, 215840520101, 240465256453, 247175128267, 255755909159, 258283240147, 264471696253, 300467802773, 364869548993, 402598942129, 440795417353, 468390737131, 541454972119] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table51 (prime_append table69 (prime_append table70 (prime_append table71 (prime_append table84 (prime_append table85 (prime_append table86 (prime_append table96 table97)))))))) (by decide +kernel)

theorem factorBlock32 : Squarefree (17756613398092395014770091603707705106797102923307088134461011840648475869048195737662714850664160808968388521526419901573475512948490369811409759294556380127890111704134022432141290519933651968358728941055824875116244254261725011785377173991810653951 : ℕ) := by
  apply squarefree_sublist [597304721539, 645997442681, 680014498441, 956707095833, 1071226915019, 1127908305677, 1180835615699, 1548008727263, 2996371347523, 3020733700601, 3751235037439, 4503723224467, 5414347841527, 5600744572807, 5795976882317, 10479921648241, 13888945017643, 14854150429343, 23230657239121, 23725145626561] [597304721539, 645997442681, 680014498441, 956707095833, 1071226915019, 1127908305677, 1180835615699, 1548008727263, 2996371347523, 3020733700601, 3751235037439, 4503723224467, 5414347841527, 5600744572807, 5795976882317, 10479921648241, 13888945017643, 14854150429343, 23230657239121, 23725145626561] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table51 (prime_append table71 (prime_append table72 (prime_append table73 (prime_append table74 (prime_append table87 (prime_append table88 (prime_append table97 table99)))))))) (by decide +kernel)

theorem factorBlock33 : Squarefree (431066856676711169273450020136823235910538357469745929315360290737165528523228377170121645114156975677154371289262381288806682815749866981530699219094949590845975909702282833289361392306349215671961363192700579217809855437965486044973322528914369577485590893754022433973127449038083780544957 : ℕ) := by
  apply squarefree_sublist [26821168009247, 37393665869051, 58832111467009, 63464163569711, 67726144892411, 74270752671883, 92180471494753, 126604070716681, 149837114264909, 262804201490933, 295353755605637, 403257766365791, 1091346396980401, 1708157519522131, 1708227311415841, 1918703838938309, 2111485077660239, 2706361598081707, 3416454559660721, 3505052761739407] [26821168009247, 37393665869051, 58832111467009, 63464163569711, 67726144892411, 74270752671883, 92180471494753, 126604070716681, 149837114264909, 262804201490933, 295353755605637, 403257766365791, 1091346396980401, 1708157519522131, 1708227311415841, 1918703838938309, 2111485077660239, 2706361598081707, 3416454559660721, 3505052761739407] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table51 (prime_append table52 (prime_append table74 (prime_append table75 (prime_append table76 (prime_append table88 (prime_append table89 (prime_append table90 (prime_append table91 (prime_append table92 (prime_append table98 table100))))))))))) (by decide +kernel)

theorem factorBlock34 : Squarefree (436526182288704050190432163252178867421231071040773380365267843109232363842362262131739077036095691070378841893040687853814815471385231747284720991511729 : ℕ) := by
  apply squarefree_sublist [14427527504156149, 14517279160048381, 17281353553443827, 37889060536832003, 68329344668531057, 99194853094755497, 259695492103595609, 776674434756536401, 2328315077876311801] [14427527504156149, 14517279160048381, 17281353553443827, 37889060536832003, 68329344668531057, 99194853094755497, 259695492103595609, 776674434756536401, 2328315077876311801] _ _ (by decide +kernel)
  exact prime_subset _ (prime_append table77 (prime_append table92 (prime_append table93 (prime_append table98 (prime_append table99 table100))))) (by decide +kernel)

theorem join_factors (a b c : ℕ) (ha : Squarefree a) (hb : Squarefree b)
    (h : a*b = c ∧ a.Coprime b) : Squarefree c := h.1 ▸ (Nat.squarefree_mul h.2).mpr ⟨ha,hb⟩

theorem factorJoin0 : Squarefree (947439887579480864954358340691834064774925727246766943867637981406732907487 : ℕ) := join_factors _ _ _ factorBlock0 factorBlock1 (by decide +kernel)
theorem factorJoin1 : Squarefree (31438523007431539609891615309142617103791046082258572917601059705505047485087618494512260453313482457 : ℕ) := join_factors _ _ _ factorBlock2 factorBlock3 (by decide +kernel)
theorem factorJoin2 : Squarefree (5919132972800811311075661517747426364804732580475946611563135104889026393889098430020973248213638005082716929822069 : ℕ) := join_factors _ _ _ factorBlock4 factorBlock5 (by decide +kernel)
theorem factorJoin3 : Squarefree (182105025356994550636429731868582148754695888916170245111060616413331700771994539478598550658271966766427921081916892926064097 : ℕ) := join_factors _ _ _ factorBlock6 factorBlock7 (by decide +kernel)
theorem factorJoin4 : Squarefree (141073425146997309474558320948880624917683574128053915455418336058460521561887264084693890400388932240125896363353224093883183378904888283 : ℕ) := join_factors _ _ _ factorBlock8 factorBlock9 (by decide +kernel)
theorem factorJoin5 : Squarefree (49696952962935850618163393464571388994861561368077382912648467801165110495882385290913078978670289805168671875760468168539233289854542100516430228697 : ℕ) := join_factors _ _ _ factorBlock10 factorBlock11 (by decide +kernel)
theorem factorJoin6 : Squarefree (30248495696544613119566958015878612823755327419623189032928255726999619304210092493924086977065908107433611570757485297166661753111429311288783732026468206042099 : ℕ) := join_factors _ _ _ factorBlock12 factorBlock13 (by decide +kernel)
theorem factorJoin7 : Squarefree (22755789357385794457144052567321881066546042385898155087099223357601643720527384992090427853823418262805954902109293680891249989676823575615418800184057011626829351437768172833413 : ℕ) := join_factors _ _ _ factorBlock14 factorBlock15 (by decide +kernel)
theorem factorJoin8 : Squarefree (905154942094502631994075745387877921741616980056325781713315921476209139728923311491157229850181980873220155121977443878403312216370894331561501297351571006548070938101477010523824885854636714702537 : ℕ) := join_factors _ _ _ factorBlock16 factorBlock17 (by decide +kernel)
theorem factorJoin9 : Squarefree (30818824637530462991614879397898782381772372915389934381646291140194588184235173982422154655476270699736076849732295670847885185981003117410046534994523955697433217957137310965958067707510155823377030949835729452810948299 : ℕ) := join_factors _ _ _ factorBlock18 factorBlock19 (by decide +kernel)
theorem factorJoin10 : Squarefree (122935464280629796065699945684400594745786489239333353265106424233057793351099064100896328370944584861984437345079476370002399650539020523876354342397422783525813825856499947811958459219764345249809999072898578372469757467557178423263107267373461 : ℕ) := join_factors _ _ _ factorBlock20 factorBlock21 (by decide +kernel)
theorem factorJoin11 : Squarefree (363524953703719523124105952378944948364936319897783933424400476761819643590222135538384869484384481947385069527168329700689034837073938850911454961663501043910796441308199524659804340597578714767093639716204495663494465094474467889977147818880036034467087935607752260073 : ℕ) := join_factors _ _ _ factorBlock22 factorBlock23 (by decide +kernel)
theorem factorJoin12 : Squarefree (144359115283423523423722981519657854829334157595435038782269351625203805799839728758074095345291800588429199625037747402225371621899140636606689892864305085590174188580850698440381706887753780623955769635185232204291668271012195774018053442498148526554300329290774078173157432772640296132267606371121687 : ℕ) := join_factors _ _ _ factorBlock24 factorBlock25 (by decide +kernel)
theorem factorJoin13 : Squarefree (8337752853104372390348723430146027174626824350068978783145493063086201371690862857381450916351542200230940413479196475708712759973604770563299567057102293727953876528052588446527612469900731572791794024090424182157244247862832111572721231681528876862340774373639125604707535487703136462822646312629254544713151921893786600163485999604265582967 : ℕ) := join_factors _ _ _ factorBlock26 factorBlock27 (by decide +kernel)
theorem factorJoin14 : Squarefree (4147087702488887356142233051206392436326081727963892284893929923428823349657345149430813438854033106332565033732333324817124276136531643011572074664188624177396890466734461371683218418402887083940602389459508128436570744632358824788717207190627799819135805231438814221542759665667386874397750257416855190844275471469696572642426250063800370167807727465907947838832612005331419137989 : ℕ) := join_factors _ _ _ factorBlock28 factorBlock29 (by decide +kernel)
theorem factorJoin15 : Squarefree (51913539760201717378162335804302210572092229576550708222751426782031656185400360924548913278225472184058686048822364950883622477922841892454885118429809300293487076742675068026264483530874523952126538216321283718801520497102447539018376983810306280987212725623402967265136365282144811297279351593399138794203476644874805986067747754420699251597695180863398683086924027078740535213691147714869479003409256661185917511580707587753813828146797 : ℕ) := join_factors _ _ _ factorBlock30 factorBlock31 (by decide +kernel)
theorem factorJoin16 : Squarefree (7654287522739263731486730242167270021320501001165086872879106353000154585797692702190290614400444533127110936952893500496659769205247509216230494406398135420967882927038035935160353407962902877543433903810853372692518020863999834659040230633506750037900141303514682511164427498064505018684678932945924655076503559871643212104514316521389714865916629294901608989829289807889392039152474965820413550210693212284035789391618144208680935430574765345692366107091485152898761720216249931546355073166245554439202278972520112208028352781173325175107 : ℕ) := join_factors _ _ _ factorBlock32 factorBlock33 (by decide +kernel)
theorem factorJoin17 : Squarefree (29786110703825860553465659735906180369889440951851194267503465153136952340738125412166340848425247574944862102004982308899588335900264850016995110274679078215200659792778455559 : ℕ) := join_factors _ _ _ factorJoin0 factorJoin1 (by decide +kernel)
theorem factorJoin18 : Squarefree (1077903860103314279606016201987402716898724601072250320004273686888885140930596115769044560724012107287143185819653613155131536938666584712478124498046389340744268098956357093185241962019701733070466547837619930261159657162669411834699156693 : ℕ) := join_factors _ _ _ factorJoin2 factorJoin3 (by decide +kernel)
theorem factorJoin19 : Squarefree (7010919373850576876627926460532042685214486596559621168371523064640095394771677113888567995620648860690102519229069776301665068318326677371004443981333069981474372512628611013353750110455479192047132219170070038754511195628278729846877252659744956970850478910514711790454961400925657251 : ℕ) := join_factors _ _ _ factorJoin4 factorJoin5 (by decide +kernel)
theorem factorJoin20 : Squarefree (688328396448359910878596990924046907947725534857789197124469131715014243010944747932769328619689141531315866713754885547163709144902819496225259139260995311715149336007698668084880684224482056322390218185560791800592021096372305386492087375984859895726347447812069670169567498208279337607623673713100833315317603276153482292981275191853887 : ℕ) := join_factors _ _ _ factorJoin6 factorJoin7 (by decide +kernel)
theorem factorJoin21 : Squarefree (27895811430204517295618808816629195940002073076683317041533996933020203459819764978872187307516379702357133845822972479548032512742268665541155179283465513127817995584540278597837781968887500235483693236429735100987635478318995078239837590960333011597279655122351142540147379884999016050626754324838991219597491277667722021162942697510897933161162417928109177483571706816361037431739795888649761212731395070694671134563 : ℕ) := join_factors _ _ _ factorJoin8 factorJoin9 (by decide +kernel)
theorem factorJoin22 : Squarefree (44690108961161211723788518769661250640628653226561440782804471646979983831284613590592221467559717793336137703717283673743554278797149058442266157495273057575489179113099001832298373221373541238985761281881314771216828109737418446214344410486143245716183984599059511164840777536559049637483137184702692629792383118006267641586894189681908873349947030326166604438420139044542121115619562799711880488506622099186180554292741276919806364087245065647687931681902503241412843795912333252581111587700813559887017290122653 : ℕ) := join_factors _ _ _ factorJoin10 factorJoin11 (by decide +kernel)
theorem factorJoin23 : Squarefree (1203630625325987491964216463423629731933745599142616265585596911512883245741442005621777391617842414989462254866518705104573884830849409759837444313433521132067295004003725171999190568084677870504314287378900039559516865258922414577302476321457456785323003572242290247326853096976087934069816696808165781652621619480916209607568005330228541363531776967245697241939354626729098008275830736278614946337945345430154727599583202077892795760557162157002064035174295082072311904843977740768860249179229493869930412067940467862202398070097615543272057666175478862809124428813400893847484578032275891254674677491057363662123283075994253255842548751505329 : ℕ) := join_factors _ _ _ factorJoin12 factorJoin13 (by decide +kernel)
theorem factorJoin24 : Squarefree (215290002332200444379606418968302873232642205683743229509030478572426116318886602268802371144720928565055032701935042347866356294965761787274746348409101787253347243620680773377122026525467460225657677658047511502151449883260049751243547509647686094297395877134621611176521954916205823375065435653637315101463135085547603097918149938619401304537483050259276976695048940587048482804399961760843467878869241559085780115178482675570579674590149259097085992225460982348349695824349966734230765235073424932586480810365463332382275667863746261938657980225585004140626983535190888885544350694854455953996681156204348763963395591936891812011946073471948762271148544088560753688759781618954474950899524417479478629962142545255887221098095228193855345595256828488417461769342839652711811622644210312547294160956636169584647091371233 : ℕ) := join_factors _ _ _ factorJoin14 factorJoin15 (by decide +kernel)
theorem factorJoin25 : Squarefree (3341296910441432787333890600684944565756585774256018899306531380213552854465987743840785508780230311828875249023165199786137275899833913850171935675539217307290165214102869577610390591624719218663623108875356784306298597440777552875698963473113512041209845608122952142051067330871259764372827183934376141938787346887545929141136516872052265037559355748965851588174656089509408368499201686563990226465948335608487059085409049758557804013510248278353635567486009314003928688348521092067826600108700990652131893053082611727777978479201994556074031454224557192726938577141935399324745966012468079754020444685216971361344277665510056477591754249011167297210576659515451707457966748907758089569330003 : ℕ) := join_factors _ _ _ factorJoin16 factorBlock34 (by decide +kernel)
theorem factorJoin26 : Squarefree (32106563705118542428033188012124568818405386870233121433781420890450409240623694819592172161452690189712544605011796750393707855544678361352928106355079625734786866161915698539787650753410519862400612662843874046310647151894435933340982170477796264158127867909899716241170761248577109070573003218052279138157988559928628901345277079894063642226648626158744749466104332372604852962192153519414985081574735476277906387 : ℕ) := join_factors _ _ _ factorJoin17 factorJoin18 (by decide +kernel)
theorem factorJoin27 : Squarefree (4825814890231307110800664176713176382294312780038245743191477413739970414308146280391547998069137245106137152022304910055786201759169137459309909020681736764700432081507109454862422600570070128312181618815322544095444270573620231306402843713110489855490517766587096078475181943582916836542259856575660121826318124399689496633906157929946532455282576772660764926862868786595926889992968120611272623527616397689519118379843794254382918563226016264586232975407720550142623748306711295748438367740496385302633816909646337077396999079509079401269627024653335383017174761167543076006430387203505044907675004697066813527766634084637 : ℕ) := join_factors _ _ _ factorJoin19 factorJoin20 (by decide +kernel)
theorem factorJoin28 : Squarefree (1246666852375846256302756349319443362388307244569555682583433956970355435799086173327794170908301757187570579839930676661928794045630136955033808038879185038333898899853997530698538333862446717444010079575359993220999940520814601706923772065805645433886965358265120711600022824171010160792291452474516440663836058639471544709755666842135250406953159633666090410593396792867031700838044533068051995511636473009488347127519791552832250261315967279910339429697268754159072944748543544999261090239698032411050244467106356631323328703013096467187327794312104413192507709251502717214371941304362826270265049620057858854042810082612360434263312056268230492540246382740470464914729551192393339723349334168392447652787678933532704801860465074235891377902885188324799843917369672228327599457069396488097452281491400712727149294416206102540830707506811253728287839871343362518789481834572988093700314519628150048259277180753346544211092937555639 : ℕ) := join_factors _ _ _ factorJoin21 factorJoin22 (by decide +kernel)
theorem factorJoin29 : Squarefree (259129640133539726399147747348442500048010640339124499375387936484933722330689527067901143234840896123537696856664428891863079670168916965118715707011419315782579282363216275739002546878845033684619500384218653051364925347707326887391527928895815450388061907239038942949497841795582677675764879869747939525844046648688679903865667593690768473897124972643409036235083505795822967087807570393397247072685932480951848257030685808597402844644236628343059063537279712794379283290084945601161682608433393610963971361216647720458362640031010285349960609165502490221707762539122221539888919885463685697076629637204981240566274404103510774032013809542340993149844687471696577366017949011279172155224328543121601183707248711964825497046199938579722849178046472087030532251152362048342814172865548481837108361756126104282560313698957892869760655188821171994408616262028633485995465511403454896947565055042463099544430637922288761503268237092348107210904350109424043603037882074720332111881900695013785939374422648230571986254217719323020582943248599656564019133188563291580603509963592772236257428089170731841820319429709671455481275473574873048607000364239143239492837399314902192819428408736193103596662663964510222741837329601752144089348263133966154071896536060308668179942856339215292481470471130002275152578466897999243229686042455528142917796965380560938239123866831668550982159114348352647232134767736345362466119230364987448570194782383320310630418164070371515516800657 : ℕ) := join_factors _ _ _ factorJoin23 factorJoin24 (by decide +kernel)
theorem factorJoin30 : Squarefree (154940333202321107752667749775568872148442161759810438178231883955938379944735426248949699378708782906425290173794332966666968200300595315213202079844678484498350012850023330628022255620577303183211731715259590448467810465677461187816671749071178752290339008297951195511681766387639386721397153852518906789503391090572488620273116384458045171881618277144851696548896181202536148150412997465709358779810137681607645813354000625625880781149489440176140199562947757457223817892027731203862565639963107865093439922757542672904697510438291019274184961909265146024676950405594473934153341270336247639389306501322506616821235761062989742081159877880532099690799867671469296809758355246578922069286453696120686103129586006627454885228512344068997191803068680273009231058421967424635665166104970078407190463275460720413926872140989744689182563708133938270405077121295143658885345924991807703891306750308517975918580977875222938929015011691295898217289112814234996261663847675086202894505592600406849911342753813610115784567509603253019939824520876519 : ℕ) := join_factors _ _ _ factorJoin26 factorJoin27 (by decide +kernel)
theorem factorJoin31 : Squarefree (323048332822565735468238207711449804619404179335253326177119369302266619253491394250430972328625249871872056583529097108898039307672448647800438524564702200896113784692754576721535054681514918123233235169382173335961512458367373631562170993997796448987484038726956277389097645227387985075021684522434539491444622353301222577793618672477343411881786297644452463649062501804447290168457919737745679350260082304188178154956900231555515119929413548210893635350047360119177437935799903876617759532827369449644343245644944758797125264907780190198013414481400141426939667363979247782656985128738978322134413736479393790092197907865066636235584242708087553182260817498441020343649095835643152742584040559154579252799721597016725778995381923089316086094347955786223947684183299111306290124118414566915784269579895582053277242133588297947997115603298302925169103868612040117412750951220129226466456453841314696371897956195753966834671550788964946075699399818601867619300352919705398423889700499007038534452176172122710682448190924339649125550873419415417840901215013469648672480185998120450424010423318810371640993706250757366427662452126552507636454188286626699517396759666719327010519658764129425040451853786658164089449801734675020947614071562936499646371974865673292455082700551200833089470034028715379626025164735724346300866047394687365415730136613373511879763051278784092916814514099874006706019055644328032357984309565555014975303654923882495324567626890993356523414980094026268139422788577603624847994608169759330242709965407014479688643483610306971847590088637041302034048197953663486533799668708083706587139491523694782988751174503663977403656518130262115528065962899636124130659071692879781790563918856454675882345151815150940246233146085956578782429696308637534337684035257213649403908477258120317163953150812876783021766858783768746546080040647380747065075382347909464375085501776853903554595307187790629262738027712632879585882793652120356398202272109407957014381197238373498555816257757939524959975186891005105293580920676628833232969215399967093102254378013703642296159083650052451442042496051875801420869444197662306309824033753763066888004850883152503117371317814326888219150703183915107928484459220012102277299919567397057385106651547913077289622133149088830626036393985781096807103208202586620693025923514027423639521110235965601396777543646390696645156212849868925045359090039899209254823 : ℕ) := join_factors _ _ _ factorJoin28 factorJoin29 (by decide +kernel)
theorem factorJoin32 : Squarefree (50053216327982661522152734740647917820432072127335083444343628105938739524258874290170136590633499788976614247537064798927765569817204178833261746199160082689554846119029528512762092981730338815682918263646874049227576771747998908774740632036755120770468451019368764531369999802838455547961444206228553177303272480824766430021239183772331393907676777553551201630675041657428614994923462316547930985318006453904266852202454335435491669095541248958322717156277714564822620379970192754514334438393447247360669923103012853147911494393137194482444066880946668863529295582996712575064639391198109020812575727293263407784811304899580986602406657175268957587374257526292327980434714227143593884445791391877981720233450498678842638781582079592412051984508774046889341840798311454802263168371463804654498466317922733651229444817172815853971813202169496577780219835362859789189433927339699320167979033568595176083479886873098714207163591972596341950172804305834289423403440868363161366392024843100206739393633261290441234824425361805817142364823177086120071079157578933409665830735079523287143585730205413547482602675256762331903800469828282080306069630690444349147247347515377172578964117689862947343694241548730468036377077483342818903736672537907191077601568955440164004138678301219486231871535974972086217471774739765196981586198354543294042851830849559580143272837321074895160272941740477098177273920410392483816657626348284749774493643137283973169661976653551609153031895886901263993583707336515754981179818350143019410331278787111719307224899378203898430099748511893357036810637691884949578439922419880587134167700643981255079436015754824585180137841666838449196401687518562703098466752014625064703311104393362219500500453580798269780248270940804088224346273269557126698015118085506283275966413829756897262256551759476369716415235476093855451168584240003781135373179315410422205694879738925306213217526798142438942413281861109984362269802621507804791308846377217063261860463911017914791667136590894406902547844268050162761325828750055285253601561845660887225961949152741835972434625171479133936829670620010256540678653337246841837581234053842938362448959617849184473790941721017997400256566322415597645438058417522774415419943530606399235868563884620930195288226275309538655824042714464456126140608095269745548916407620706879479987924987594820138896678061928243784816559060953923147127443095848429436357403858300994298376922393252995784700678899308293337182904680699344754101340050516668302114510946276916932799683114560148204811325318719436311411162311189024316965300945639550189103819415940335263958321409698480261705791591021958172050889005478029053161942099123359710060286716317906535602990299236396324642472833852564300363536045379184354219622858568202221225865014296109414471069485062475347450753700344051216246783069806546133585229816205502090827151268777069509593760704662435714894285848549481615382971972622978997678047512061398610146944024947405804134377583861762021474381321121309930830556701006334735869604330860655323591233077299316297847884706303412331176761480275253304840651082325327128120517002933090617377259669693275396297186740926359342627509640429306458696478491372949880238903206159737639397826582313738797717999961511879523838202929814569301839083090831665734953664959435699434359607045322031532000267697583690428606485892709279195678340594011528617071472319262882765223612748314194631058101120809874489612998656788201137 : ℕ) := join_factors _ _ _ factorJoin30 factorJoin31 (by decide +kernel)
theorem factorJoin33 : Squarefree (167242657074345144276232419966341689315298572760721825598200069386892277828087613580738962807563496053872121878399494691432243373079912179064087496070663254963163157934349816503812138469586870478028255106690673879388543130539152567972389544607231493447664027062765406667980699076939075442614081628435004911338678675159508692374874557032845062093900378043969584238405671552164362265545845923597701764916810270798802562972203259733593987730966412522093234914205904415246429754825907211550235501161326213334849855677623556066238859467492140794737660875358271253374615092061732186762706408312363238985152499330669710660420331826952646089909425322032036461744676609427131892864769762560392445750158427422384742866711370818057349695287183185864841889026327472226883445094092249977392875662531468011163295357864277878289229388961927144119674300025168197778527654464526466719746235112315399692437011528398953170797393673771798363050277834461365091201946680786060246440151008710856143681883664542991888356751290647933166219101260977490536021534701648353623867970015877986965244090292018457981644284814046025227152820942904658497979169676782924602488810365678733167141961869845680437053858043798789179188139676527885050021238589550210564648283993260052916408657131359649862917982904435854532986995436777935422553687431770362549101760231746377957864099915757800349376512864257545293731026154246198783232856357725814338424851775688388601134237119698290488488493316516628884432231407044105145917273950534612556702945715741650261803476479166854583434937659771747281187652468140634474828320333071074912114365126200419572712034251242192602447757754250935411959362839362201860586050941758097730878784765347003554750491200859218552307462908764839616855828222467000842900175709031000431719664941275140045439912701880015989617900114525571144381523180422196246641773555672326554634000353809487434830815816107395896562810914352256344966271319807353611878252460085997941822463485513459313468597796293674201559084538611755230368338391156058210587961499255267622445393036862031694249027933886874846060529774567071878477662301095563604837839969953357734885517965503478074074710268328830095653819440077961538456517568440901772334505488158769320855213041115710932314093970641401223012746931011398739522680554657457500639583670171809348369772656755364885936481546859971389904395303800102462721621403523582799528643952089404262450585201427493474159915605570366008263879124474705167411435570059344247767002763013727218833676800828555930145940298208375876634642482302154335360702775842071883534088862641168478647040412049645510214867139168933147453963770438002354465288385289260363874202806976568401910783677370909477987646024827790511631495338438124337965919817221044036174265639277462800273951180399802207749341749641895722193015958902869431104583896834376136024681651515929805662796749726922497906256266870630971501121045117080182008408225857698165348657912687043754406405621360594957829904065028466948395775077549819067217252360635097348669915437054989394085113402830570302047634210879940083198710849085485028663120830629068924872804679185255177090539791543991509933775471430818505633095356637372985628801903338742216802650917020809674648146421128185125159901987798028013059731736640361936935848918150244608099430966629797118087501908004812117247791534572061351235556406796485144874590002619906437881616200049985287690490341555638499750336538652009629435707359341395102930638419990623016099239638175707994462716600808838064340359605582059450230555641756456630463598614186749488034219253994009482915425362781149322276250548138557390657170512018322956414879359303886474804925332966080384432647650217929836150931882613060172597516071602767367174386083172039462118337172423815421699970884764616962189370918345775811785934276267013450150360909745475538641925570682281278550929153031820205607956701953818957616580685144638109302399109540790216167418027773939599907486525977925012385010115992656451143213736151531663068676199425611534154120335241930279747138648458598914509558623474992173287672703150559585103311910321711624013893873209586674328408811978969716692813411 : ℕ) := join_factors _ _ _ factorJoin32 factorJoin25 (by decide +kernel)

theorem envelope_squarefree : Squarefree (167242657074345144276232419966341689315298572760721825598200069386892277828087613580738962807563496053872121878399494691432243373079912179064087496070663254963163157934349816503812138469586870478028255106690673879388543130539152567972389544607231493447664027062765406667980699076939075442614081628435004911338678675159508692374874557032845062093900378043969584238405671552164362265545845923597701764916810270798802562972203259733593987730966412522093234914205904415246429754825907211550235501161326213334849855677623556066238859467492140794737660875358271253374615092061732186762706408312363238985152499330669710660420331826952646089909425322032036461744676609427131892864769762560392445750158427422384742866711370818057349695287183185864841889026327472226883445094092249977392875662531468011163295357864277878289229388961927144119674300025168197778527654464526466719746235112315399692437011528398953170797393673771798363050277834461365091201946680786060246440151008710856143681883664542991888356751290647933166219101260977490536021534701648353623867970015877986965244090292018457981644284814046025227152820942904658497979169676782924602488810365678733167141961869845680437053858043798789179188139676527885050021238589550210564648283993260052916408657131359649862917982904435854532986995436777935422553687431770362549101760231746377957864099915757800349376512864257545293731026154246198783232856357725814338424851775688388601134237119698290488488493316516628884432231407044105145917273950534612556702945715741650261803476479166854583434937659771747281187652468140634474828320333071074912114365126200419572712034251242192602447757754250935411959362839362201860586050941758097730878784765347003554750491200859218552307462908764839616855828222467000842900175709031000431719664941275140045439912701880015989617900114525571144381523180422196246641773555672326554634000353809487434830815816107395896562810914352256344966271319807353611878252460085997941822463485513459313468597796293674201559084538611755230368338391156058210587961499255267622445393036862031694249027933886874846060529774567071878477662301095563604837839969953357734885517965503478074074710268328830095653819440077961538456517568440901772334505488158769320855213041115710932314093970641401223012746931011398739522680554657457500639583670171809348369772656755364885936481546859971389904395303800102462721621403523582799528643952089404262450585201427493474159915605570366008263879124474705167411435570059344247767002763013727218833676800828555930145940298208375876634642482302154335360702775842071883534088862641168478647040412049645510214867139168933147453963770438002354465288385289260363874202806976568401910783677370909477987646024827790511631495338438124337965919817221044036174265639277462800273951180399802207749341749641895722193015958902869431104583896834376136024681651515929805662796749726922497906256266870630971501121045117080182008408225857698165348657912687043754406405621360594957829904065028466948395775077549819067217252360635097348669915437054989394085113402830570302047634210879940083198710849085485028663120830629068924872804679185255177090539791543991509933775471430818505633095356637372985628801903338742216802650917020809674648146421128185125159901987798028013059731736640361936935848918150244608099430966629797118087501908004812117247791534572061351235556406796485144874590002619906437881616200049985287690490341555638499750336538652009629435707359341395102930638419990623016099239638175707994462716600808838064340359605582059450230555641756456630463598614186749488034219253994009482915425362781149322276250548138557390657170512018322956414879359303886474804925332966080384432647650217929836150931882613060172597516071602767367174386083172039462118337172423815421699970884764616962189370918345775811785934276267013450150360909745475538641925570682281278550929153031820205607956701953818957616580685144638109302399109540790216167418027773939599907486525977925012385010115992656451143213736151531663068676199425611534154120335241930279747138648458598914509558623474992173287672703150559585103311910321711624013893873209586674328408811978969716692813411 : ℕ) := factorJoin33

open Finset
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem exclude24 (m n : ℕ) (hl : 13 ≤ m) (hu : m ≤ 24)
    (hc : ∀ i ∈ Icc 2 m, ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] ∧
      ∃ j ∈ Icc 2 m, j ≠ i ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) : False := by
  let A : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 3), (6, 8), (8, 21), (10, 55)]
  refine obstructed_band 13 24 _ A hl hu envelope_squarefree ?_ ?_ ?_ hc
  · decide +kernel
  · decide +kernel
  · apply wheel_table A n [((2, 1), (3, 2), (4, 3)), ((2, 1), (3, 2), (6, 8)), ((2, 1), (3, 2), (8, 21)), ((2, 1), (3, 2), (10, 55)), ((2, 1), (4, 3), (6, 8)), ((2, 1), (4, 3), (8, 21)), ((2, 1), (6, 8), (8, 21)), ((2, 1), (6, 8), (10, 55)), ((3, 2), (4, 3), (6, 8)), ((3, 2), (4, 3), (8, 21)), ((3, 2), (4, 3), (10, 55)), ((3, 2), (6, 8), (8, 21)), ((3, 2), (6, 8), (10, 55)), ((4, 3), (6, 8), (8, 21)), ((4, 3), (6, 8), (10, 55))]
    decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem exclude40 (m n : ℕ) (hl : 25 ≤ m) (hu : m ≤ 40)
    (hc : ∀ i ∈ Icc 2 m, ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] ∧
      ∃ j ∈ Icc 2 m, j ≠ i ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) : False := by
  let A : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 3), (6, 8), (10, 55), (17, 1597)]
  refine obstructed_band 25 40 _ A hl hu envelope_squarefree ?_ ?_ ?_ hc
  · decide +kernel
  · decide +kernel
  · apply wheel_table A n [((2, 1), (3, 2), (4, 3)), ((2, 1), (3, 2), (6, 8)), ((2, 1), (3, 2), (10, 55)), ((2, 1), (3, 2), (17, 1597)), ((2, 1), (4, 3), (6, 8)), ((2, 1), (4, 3), (10, 55)), ((2, 1), (6, 8), (10, 55)), ((2, 1), (6, 8), (17, 1597)), ((3, 2), (4, 3), (6, 8)), ((3, 2), (4, 3), (10, 55)), ((3, 2), (4, 3), (17, 1597)), ((3, 2), (6, 8), (10, 55)), ((3, 2), (6, 8), (17, 1597)), ((4, 3), (6, 8), (10, 55)), ((4, 3), (6, 8), (17, 1597))]
    decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem exclude65 (m n : ℕ) (hl : 41 ≤ m) (hu : m ≤ 65)
    (hc : ∀ i ∈ Icc 2 m, ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] ∧
      ∃ j ∈ Icc 2 m, j ≠ i ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) : False := by
  let A : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 3), (6, 8), (23, 28657), (34, 5702887), (37, 24157817)]
  refine obstructed_band 41 65 _ A hl hu envelope_squarefree ?_ ?_ ?_ hc
  · decide +kernel
  · decide +kernel
  · apply wheel_table A n [((2, 1), (3, 2), (4, 3)), ((2, 1), (3, 2), (6, 8)), ((2, 1), (3, 2), (23, 28657)), ((2, 1), (4, 3), (6, 8)), ((2, 1), (4, 3), (23, 28657)), ((2, 1), (6, 8), (23, 28657)), ((3, 2), (4, 3), (6, 8)), ((3, 2), (4, 3), (34, 5702887)), ((3, 2), (4, 3), (37, 24157817)), ((3, 2), (6, 8), (34, 5702887)), ((3, 2), (6, 8), (37, 24157817)), ((4, 3), (6, 8), (34, 5702887)), ((4, 3), (6, 8), (37, 24157817))]
    decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem exclude76 (m n : ℕ) (hl : 66 ≤ m) (hu : m ≤ 76)
    (hc : ∀ i ∈ Icc 2 m, ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] ∧
      ∃ j ∈ Icc 2 m, j ≠ i ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) : False := by
  let A : List (ℕ × ℕ) := [(2, 1), (3, 2), (6, 8), (28, 317811), (46, 1836311903), (48, 4807526976), (66, 27777890035288)]
  refine obstructed_band 66 76 _ A hl hu envelope_squarefree ?_ ?_ ?_ hc
  · decide +kernel
  · decide +kernel
  · apply wheel_table A n [((2, 1), (3, 2), (6, 8)), ((2, 1), (3, 2), (28, 317811)), ((2, 1), (3, 2), (46, 1836311903)), ((2, 1), (3, 2), (66, 27777890035288)), ((2, 1), (6, 8), (28, 317811)), ((2, 1), (6, 8), (46, 1836311903)), ((2, 1), (6, 8), (66, 27777890035288)), ((2, 1), (28, 317811), (46, 1836311903)), ((2, 1), (28, 317811), (66, 27777890035288)), ((3, 2), (6, 8), (28, 317811)), ((3, 2), (6, 8), (46, 1836311903)), ((3, 2), (6, 8), (48, 4807526976)), ((3, 2), (28, 317811), (46, 1836311903)), ((3, 2), (28, 317811), (48, 4807526976)), ((6, 8), (28, 317811), (46, 1836311903))]
    decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem exclude92 (m n : ℕ) (hl : 77 ≤ m) (hu : m ≤ 92)
    (hc : ∀ i ∈ Icc 2 m, ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] ∧
      ∃ j ∈ Icc 2 m, j ≠ i ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) : False := by
  let A : List (ℕ × ℕ) := [(2, 1), (3, 2), (6, 8), (46, 1836311903), (48, 4807526976), (66, 27777890035288), (76, 3416454622906707)]
  refine obstructed_band 77 92 _ A hl hu envelope_squarefree ?_ ?_ ?_ hc
  · decide +kernel
  · decide +kernel
  · apply wheel_table A n [((2, 1), (3, 2), (6, 8)), ((2, 1), (3, 2), (46, 1836311903)), ((2, 1), (3, 2), (66, 27777890035288)), ((2, 1), (3, 2), (76, 3416454622906707)), ((2, 1), (6, 8), (46, 1836311903)), ((2, 1), (6, 8), (66, 27777890035288)), ((2, 1), (46, 1836311903), (76, 3416454622906707)), ((2, 1), (66, 27777890035288), (76, 3416454622906707)), ((3, 2), (6, 8), (46, 1836311903)), ((3, 2), (6, 8), (48, 4807526976)), ((3, 2), (46, 1836311903), (76, 3416454622906707)), ((3, 2), (48, 4807526976), (66, 27777890035288)), ((6, 8), (46, 1836311903), (48, 4807526976))]
    decide +kernel

set_option maxHeartbeats 1000000 in
theorem exclude_least (h1 : H1) (h2 : H2) (n : ℕ) (hn : 300 < n)
    (hbad : ¬ ∃ k s : ℕ, 1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = n)
    (hmin : ∀ x, 1 < x → x < n → ∃ k s : ℕ,
      1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = x) : False := by
  classical
  let m := Nat.greatestFib (n-1)
  have h13 : 13 ≤ m := Nat.le_greatestFib.mpr (by
    have h : Nat.fib 13 = 233 := by decide
    omega)
  have hstart : Nat.fib m < n := by
    have hf := Nat.fib_greatestFib_le (n-1)
    change Nat.fib (Nat.greatestFib (n-1)) < n
    omega
  have hstop : n ≤ Nat.fib (m+1) := by
    have := Nat.lt_fib_greatestFib_add_one (n-1)
    dsimp [m]
    omega
  let I := Icc 2 m
  have hbelow (i : ℕ) (hi : i ∈ I) : Nat.fib i < n := by
    have hh := Nat.le_greatestFib.mp (mem_Icc.mp hi).2
    omega
  have hblocks (i : ℕ) (hi : i ∈ I) : ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] := by
    have hi2 := (mem_Icc.mp hi).1
    have hb := hbelow i hi
    have hf : ¬ Squarefree (n-Nat.fib i) := by
      intro hs
      exact hbad ⟨i,n-Nat.fib i,by omega,by omega,hs,by omega⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,hd⟩ := hf
    exact ⟨p,hp,((Nat.modEq_iff_dvd' hb.le).mpr hd).symm⟩
  obtain ⟨q,hq⟩ : ∃ q : ℕ → ℕ, ∀ i ∈ I,
      (q i).Prime ∧ n ≡ Nat.fib i [MOD q i*q i] := by
    refine ⟨fun i => if hi : i ∈ I then (hblocks i hi).choose else 2, ?_⟩
    intro i hi
    simpa only [dif_pos hi] using (hblocks i hi).choose_spec
  let A := (range (Nat.sqrt n+1)).filter fun p =>
    p.Prime ∧ ∃ i ∈ I, n ≡ Nat.fib i [MOD p*p]
  have into {p i : ℕ} (hp : p.Prime) (hi : i ∈ I) (hit : n ≡ Nat.fib i [MOD p*p]) : p ∈ A := by
    have hb := hbelow i hi
    have hd := (Nat.modEq_iff_dvd' hb.le).mp hit.symm
    have hle := Nat.le_of_dvd (by omega : 0 < n-Nat.fib i) hd
    have hpp : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (hle.trans (Nat.sub_le _ _))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,i,hi,hit⟩
  have hqa (k : ℕ) (hk : k ∈ I) : q k ∈ A := into (hq k hk).1 hk (hq k hk).2
  obtain ⟨a,ha⟩ : ∃ a : ℕ → ℕ, ∀ p ∈ A, a p ∈ I ∧ n ≡ Nat.fib (a p) [MOD p*p] := by
    refine ⟨fun p => if hp : p ∈ A then (mem_filter.mp hp).2.2.choose else 2, ?_⟩
    intro p hp
    simpa only [dif_pos hp] using (mem_filter.mp hp).2.2.choose_spec
  have hres (p : ℕ) (hp : p ∈ A) : p.Prime ∧ n ≡ Nat.fib (a p) [MOD p*p] :=
    ⟨(mem_filter.mp hp).2.1,(ha p hp).2⟩
  let P := A.filter fun p => ∃ j ∈ I, j ≠ a p ∧ Nat.fib j ≡ Nat.fib (a p) [MOD p*p]
  have hc (p : ℕ) (hp : p ∈ P) : p.Prime ∧ a p ∈ I ∧
      ∃ j ∈ I, j ≠ a p ∧ Nat.fib j ≡ Nat.fib (a p) [MOD p*p] := by
    have ⟨hA,hj⟩ := mem_filter.mp hp
    exact ⟨(hres p hA).1,(ha p hA).1,hj⟩
  have complete (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : i ∈ I) (hit : n ≡ Nat.fib i [MOD p*p])
      (j : ℕ) (hj : j ∈ I) (hne : j ≠ i) (hji : Nat.fib j ≡ Nat.fib i [MOD p*p]) : p ∈ P := by
    have hA := into hp hi hit
    have hia := hit.symm.trans (hres p hA).2
    apply mem_filter.mpr
    refine ⟨hA,?_⟩
    by_cases he : i = a p
    · exact ⟨j,hj,fun hh => hne (hh.trans he.symm),hji.trans hia⟩
    · exact ⟨i,hi,he,hia⟩
  have force (p : ℕ) (hp : p.Prime)
      (test : ∃ i ∈ I, ∃ j ∈ I, j ≠ i ∧ n ≡ Nat.fib i [MOD p*p] ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) :
      p ∈ P := by
    obtain ⟨i,hi,j,hj,hne,hit,hji⟩ := test
    exact complete p hp i hi hit j hj hne hji
  have h2mem : 2 ∈ P := force 2 (by decide) (pair2 n m (by omega))
  have h3mem (hm : 24 ≤ m) : 3 ∈ P := force 3 (by decide) (pair3 n m hm)
  have h5mem (hm : 74 ≤ m) : 5 ∈ P := force 5 (by decide) (pair5 n m hm)
  let U := I.filter fun k => ∀ p ∈ P, ¬ Nat.fib k ≡ Nat.fib (a p) [MOD p*p]
  by_cases hU : U.Nonempty
  · have hfresh (k : ℕ) (hk : k ∈ U) : (q k).Prime ∧ q k ∉ P ∧
        a (q k) = k ∧ max (k-2) (m-k) ≤
        (if q k%5=1 ∨ q k%5=4 then q k*(q k-1)-1 else 2*q k*(q k+1)) ∧
        q k*q k ≤ Nat.fib (m+1)-Nat.fib k ∧
        ∀ j ∈ I, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD q k*q k] := by
      obtain ⟨hi,hh⟩ := mem_filter.mp hk
      have hA : q k ∈ A := hqa k hi
      have hka := (hq k hi).2.symm.trans (hres _ hA).2
      have hnP : q k ∉ P := fun h => hh _ h hka
      have huniq (i : ℕ) (his : i ∈ I)
          (hif : Nat.fib i ≡ Nat.fib (a (q k)) [MOD q k*q k]) : i = a (q k) := by
        by_contra hne
        exact hnP (mem_filter.mpr ⟨hA,i,his,hne,hif⟩)
      have hdiv := (Nat.modEq_iff_dvd' (hbelow k hi).le).mp (hq k hi).2.symm
      have hpos := hbelow k hi
      have single : ∀ j ∈ I, j ≠ k → ¬ Nat.fib j ≡ Nat.fib k [MOD q k*q k] :=
        fun j hj hjk hjkres => hjk ((huniq j hj (hjkres.trans hka)).trans (huniq k hi hka).symm)
      exact ⟨(hq k hi).1,hnP,(huniq k hi hka).symm,singleton_residue_bound (hq k hi).1 hi single,
        (Nat.le_of_dvd (by omega : 0 < n-Nat.fib k) hdiv).trans (by omega),single⟩
    have hinj : Set.InjOn q (U : Set ℕ) := by
      intro i hi j hj hqij
      by_contra hij
      apply (hfresh j hj).2.2.2.2.2 i (mem_filter.mp hi).1 hij
      have hcon := (hq i (mem_filter.mp hi).1).2
      rw [hqij] at hcon
      exact hcon.symm.trans (hq j (mem_filter.mp hj).1).2
    let Q := P ∪ U.image q
    have subsetA (p : ℕ) (hp : p ∈ Q) : p ∈ A := by
      rcases mem_union.mp hp with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
        exact hqa k (mem_filter.mp hk).1
    have prime (p : ℕ) (hp : p ∈ Q) : p.Prime := (hres p (subsetA p hp)).1
    have cover (k : ℕ) (hk : k ∈ I) : ∃ p ∈ Q, Nat.fib k ≡ Nat.fib (a p) [MOD p*p] := by
      by_cases hku : k ∈ U
      · refine ⟨q k,mem_union_right _ (mem_image_of_mem _ hku),?_⟩
        rw [(hfresh k hku).2.2.1]
      · have hit : ∃ p ∈ P, Nat.fib k ≡ Nat.fib (a p) [MOD p*p] := by
          by_contra! none
          exact hku (mem_filter.mpr ⟨hk,none⟩)
        obtain ⟨p,hp,hcon⟩ := hit
        exact ⟨p,mem_union_left _ hp,hcon⟩
    have he := least_crt hn hmin Q a prime (fun p hp => (hres p (subsetA p hp)).2) cover
    have height := h2 m h13 P a ⟨h2mem,h3mem,h5mem⟩ hc hU q hinj hfresh prime
    dsimp only at height
    rw [he] at height
    exact (not_lt_of_ge hstop) (height complete hstart hn)
  · have hcovered (k : ℕ) (hk : k ∈ I) :
        ∃ p ∈ P, Nat.fib k ≡ Nat.fib (a p) [MOD p*p] := by
      by_contra! h
      exact hU ⟨k,mem_filter.mpr ⟨hk,h⟩⟩
    have hall (i : ℕ) (hi : i ∈ I) : ∃ p : ℕ, p.Prime ∧ n ≡ Nat.fib i [MOD p*p] ∧
        ∃ j ∈ Icc 2 m, j ≠ i ∧ Nat.fib j ≡ Nat.fib i [MOD p*p] := by
      obtain ⟨p,hp,hpi⟩ := hcovered i hi
      obtain ⟨hpr,hap,j,hj,hne,hja⟩ := hc p hp
      refine ⟨p,hpr,((hres p (mem_filter.mp hp).1).2).trans hpi.symm,?_⟩
      by_cases hie : i = a p
      · subst i
        exact ⟨j,hj,hne,hja⟩
      · exact ⟨a p,hap,Ne.symm hie,hpi.symm⟩
    have hlarge : 93 ≤ m := by
      by_contra hm
      by_cases hm24 : m ≤ 24
      · exact exclude24 m n (by omega) hm24 hall
      by_cases hm40 : m ≤ 40
      · exact exclude40 m n (by omega) hm40 hall
      by_cases hm65 : m ≤ 65
      · exact exclude65 m n (by omega) hm65 hall
      by_cases hm76 : m ≤ 76
      · exact exclude76 m n (by omega) hm76 hall
      exact exclude92 m n (by omega) (by omega) hall
    have prime (p : ℕ) (hp : p ∈ P) : p.Prime := (hc p hp).1
    have he := least_crt hn hmin P a prime (fun p hp => (hres p (mem_filter.mp hp).1).2) hcovered
    have height := h1 m hlarge P a prime ⟨h2mem,h3mem (by omega),h5mem (by omega)⟩ (fun p hp => (hc p hp).2) hcovered
    dsimp only at height
    rw [he] at height
    exact (not_lt_of_ge hstop) (height complete hstart)

theorem main : H1 → H2 → OMA.R_oeis_a304331_R1.H2 := by
  classical
  intro h1 h2 N hN hN1
  by_contra hbadN
  let bad (x : ℕ) := 1 < x ∧ ¬ ∃ k s : ℕ,
    1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = x
  have existsBad : ∃ x, bad x := ⟨N,hN1,hbadN⟩
  let n := Nat.find existsBad
  obtain ⟨hn1,hbad⟩ := Nat.find_spec existsBad
  have hn : 300 < n := by
    by_contra hx
    exact hbad (represented_small n hn1 (by omega))
  have hmin (x : ℕ) (hx1 : 1 < x) (hx : x < n) :
      ∃ k s : ℕ, 1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = x := by
    by_contra hh
    exact Nat.find_min existsBad hx ⟨hx1,hh⟩
  exact exclude_least h1 h2 n hn hbad hmin

end OMA.R_oeis_a304331_R1_H2_R2
