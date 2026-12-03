import OMAStatements.S_oeis_a365619

/-!
# Two nonzero entries in Marcus's inverse aliquot sum sequence

STATUS: NEW. Two zeros conjectured by Michel Marcus in OEIS A365619 are
positive. Among the preimages of 1107058 under the sum of proper divisors,
the least and greatest are 2200742 and 2200766. For 1207558 they are
1610042 and 1610068. Thus spreads 24 and 26 both occur.

For an even preimage m the divisor m/2 bounds the search. Splitting off the
least prime power gives a multiplicative certificate for this range. An odd
preimage of an even sum must be a square; a large prime square and a large
composite square root are excluded separately. The two finite checks cover
the remaining possibilities. The result gives upper bounds on the first
occurrences, as opposed to identifying the least realizing sums.

Primary sources: https://oeis.org/A365619 and https://oeis.org/A366110.
Sudharsan Rajendiran contributed the registered statement.
-/

namespace AliquotSearch
def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo p e + p^(e+1)

theorem geo_eq (p e : ℕ) : geo p e = ∑ j ∈ Finset.range (e+1), p^j := by
  induction e with
  | zero => simp [geo]
  | succ e ih => rw [geo,ih,Finset.sum_range_succ (n:=e+1)]

def scan (lo hi : ℕ) (f : ℕ → Bool) := (List.range' lo (hi+1-lo)).all f

theorem scan_spec {lo hi n : ℕ} {f : ℕ → Bool} (h : scan lo hi f = true)
    (hl : lo ≤ n) (hu : n ≤ hi) : f n = true :=
  List.all_eq_true.mp h _ (List.mem_range'.mpr ⟨n-lo,by omega,by simp; omega⟩)

def primeTest (n : ℕ) := decide (2 ≤ n) && scan 2 n.sqrt (fun d => decide (n%d ≠ 0))

theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ n.Prime := by
  constructor
  · intro h
    obtain ⟨nn,test⟩ := Bool.and_eq_true_iff.mp h
    have h2 : 2 ≤ n := of_decide_eq_true nn
    by_contra composite
    have pp := Nat.minFac_prime (show n ≠ 1 by omega)
    have small := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < n) composite)
    exact (of_decide_eq_true (scan_spec test pp.two_le small)) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true hp.two_le,List.all_eq_true.mpr ?_⟩
    intro d hd
    obtain ⟨i,hi,h⟩ := List.mem_range'.mp hd
    apply decide_eq_true
    intro eqn
    have l := hp.minFac_eq ▸ Nat.minFac_le_of_dvd (by omega : 2 ≤ d) (Nat.dvd_of_mod_eq_zero eqn)
    have b : d ≤ n.sqrt := by omega
    exact (Nat.sqrt_lt_self hp.one_lt).not_ge (l.trans b)

/-- Split off the entire least prime power when the residual integer is composite.
For a prime residual, the divisor-sum equation determines it linearly. -/
def audit (k : ℕ) (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,a,s,lo,cap =>
    (s != k+a || ok a) &&
    (if s ≤ a then decide (s=a ∧ s ≠ k) else
      let x := (k-s)/(s-a)
      decide (s+(s-a)*x ≠ k ∨ cap < x ∨ x < lo) || !primeTest x || ok (a*x)) &&
    (decide (cap < lo*lo) || scan lo cap.sqrt (fun p => !primeTest p ||
      scan 1 (Nat.log p cap) (fun e =>
        audit k ok fuel (a*p^e) (s*geo p e) (p+1) (cap/p^e))))

theorem audit_spec {k : ℕ} {ok : ℕ → Bool} (fuel : ℕ) {a s lo cap m : ℕ}
    (checked : audit k ok fuel a s lo cap = true)
    (pos : 0 < m) (bound : m ≤ cap) (small : m < 2^fuel)
    (rough : m ≠ 1 → lo ≤ m.minFac) (hs : s*sigma m = k+a*m) : ok (a*m) = true := by
  induction fuel generalizing a s lo cap m with
  | zero => simp [audit] at checked
  | succ fuel ih =>
    rw [audit] at checked
    obtain ⟨⟨hone,hprime⟩,hcomp⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
    by_cases one : m=1
    · subst m
      simp [sigma] at hs
      simpa [hs] using hone
    by_cases pm : m.Prime
    · have sig : sigma m = m+1 := by rw [sigma,Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.sum_properDivisors_eq_one_iff_prime.mpr pm,add_comm]
      rw [sig,mul_add,mul_one] at hs
      split at hprime
      · simp only [decide_eq_true_eq] at hprime
        rw [hprime.1] at hs
        omega
      · rename_i gt
        have sub : (s-a)*m+s=k := by
          rw [Nat.sub_mul]
          have := Nat.mul_le_mul_right m (show a ≤ s by omega)
          omega
        have quotient : (k-s)/(s-a)=m := by
          rw [←sub,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
        simp only [quotient, (primeTest_iff m).mpr pm, Bool.not_true, Bool.or_false, Bool.or_eq_true,decide_eq_true_eq] at hprime
        rcases hprime with (bad|bad|bad)|good
        · omega
        · omega
        · have := rough one
          rw [pm.minFac_eq] at this
          omega
        · exact good
    · let p := m.minFac
      let e := m.factorization p
      let b := m / p^e
      have hp : p.Prime := Nat.minFac_prime one
      have he : 0 < e := hp.factorization_pos_of_dvd pos.ne' (Nat.minFac_dvd m)
      have mult : p^e*b=m := Nat.ordProj_mul_ordCompl_eq_self m p
      have cpr : p.Coprime b := Nat.coprime_ordCompl hp pos.ne'
      have bp : 0 < b := Nat.ordCompl_pos p pos.ne'
      have pw : 0 < p^e := pow_pos hp.pos _
      have pw2 : 2 ≤ p^e := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
        rw [hj,pow_succ]; exact le_trans hp.two_le (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
      have lea : p^e ≤ m := mult ▸ Nat.le_mul_of_pos_right _ bp
      have ps : p ≤ cap.sqrt := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self pos pm).trans bound)
      have possible := Nat.le_sqrt.mp ((rough one).trans ps)
      simp only [show ¬cap < lo*lo by omega,decide_false,Bool.false_or] at hcomp
      have h := scan_spec (n:=p) hcomp (rough one) ps
      simp only [(primeTest_iff p).mpr hp,Bool.not_true,Bool.false_or] at h
      have hx := scan_spec h he (Nat.le_log_of_pow_le hp.one_lt (lea.trans bound))
      rw [←mult,←mul_assoc]
      apply ih hx bp ((Nat.le_div_iff_mul_le pw).mpr (by simpa [Nat.mul_comm] using (mult.le.trans bound)))
      · rw [pow_succ] at small
        have v := Nat.mul_le_mul_right b pw2
        omega
      · intro bn
        have hmin := (Nat.minFac_prime bn)
        have pd : b.minFac ∣ m := (Nat.minFac_dvd b).trans (Nat.ordCompl_dvd m p)
        have ple : p ≤ b.minFac := Nat.minFac_le_of_dvd hmin.two_le pd
        have nd : ¬ p ∣ b := Nat.not_dvd_ordCompl hp pos.ne'
        have ne : p ≠ b.minFac := fun h => nd (h.symm ▸ Nat.minFac_dvd b)
        omega
      · have e1 : sigma (p^e*b) = geo p e * sigma b := by
          rw [sigma,(cpr.pow_left e).sum_divisors_mul,Nat.sum_divisors_prime_pow hp,geo_eq,sigma]
        rw [←mult,e1] at hs
        simpa only [Nat.mul_assoc] using hs
end AliquotSearch

namespace AliquotSearch

def evenRoots (k : ℕ) (ok : ℕ → Bool) (fuel B : ℕ) :=
  scan 1 (Nat.log 2 B) (fun e =>
    audit k ok fuel (2^e) (geo 2 e) 3 (B/2^e))

theorem even_spec {n B k fuel : ℕ} {ok : ℕ → Bool}
    (checked : evenRoots k ok fuel B = true) (pos : 0 < n)
    (evenN : Even n) (bound : n ≤ B) (small : n < 2^fuel)
    (s : sigma n = k+n) : ok n = true := by
  let e := n.factorization 2
  let b := n/2^e
  have posb : 0 < b := Nat.ordCompl_pos 2 pos.ne'
  have E : 0 < e := Nat.prime_two.factorization_pos_of_dvd pos.ne' evenN.two_dvd
  have m : 2^e*b=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have pw : 0 < 2^e := by positivity
  have cp : Nat.Coprime 2 b := Nat.coprime_ordCompl Nat.prime_two pos.ne'
  have le : 2^e ≤ n := m ▸ Nat.le_mul_of_pos_right _ posb
  have loc := scan_spec checked E (Nat.le_log_of_pow_le (by decide) (le.trans bound))
  rw [←m]
  apply audit_spec fuel loc posb
  · exact (Nat.le_div_iff_mul_le pw).mpr (by simpa [Nat.mul_comm] using m.le.trans bound)
  · exact (Nat.ordCompl_le n 2).trans_lt small
  · intro h
    have h2 := (Nat.minFac_prime h).two_le
    have nd : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
    have ne : b.minFac ≠ 2 := fun eqn => nd (eqn ▸ Nat.minFac_dvd b)
    omega
  · have eq : sigma (2^e*b) = geo 2 e * sigma b := by
      rw [sigma,(cp.pow_left e).sum_divisors_mul,Nat.sum_divisors_prime_pow Nat.prime_two,geo_eq,sigma]
    rw [←m,eq] at s
    exact s
end AliquotSearch

namespace AliquotSearch
def inside (l u n : ℕ) := decide (l ≤ n ∧ n ≤ u)

private theorem bounds {n k B fuel l u : ℕ} (evenN : Even n) (h : n ≤ B)
    (s : (∑ d ∈ n.properDivisors, d) = k) (kpos : 0 < k)
    (lim : B < 2^fuel) (checked : evenRoots k (inside l u) fuel B = true) : l ≤ n ∧ n ≤ u := by
  have pos : 0 < n := by by_contra! hn; have := Nat.eq_zero_of_le_zero hn; simp_all
  apply of_decide_eq_true
  apply even_spec checked pos evenN h (h.trans_lt lim)
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self,s]

set_option maxRecDepth 100000 in
private theorem cert24 : evenRoots 1107058 (inside 2200742 2200766) 22 2214116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in

theorem even24 {n : ℕ} (ev : Even n) (h : n ≤ 2214116)
    (s : (∑ d ∈ n.properDivisors, d) = 1107058) : 2200742 ≤ n ∧ n ≤ 2200766 :=
  bounds ev h s (by decide) (by decide) cert24

end AliquotSearch

open Finset
namespace Marcus

def aliquot (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem odd_preimage {n : ℕ} (odd : Odd n) (ev : Even (aliquot n)) :
    ∃ r : ℕ, n = r*r := by
  by_contra missing
  have nz : n ≠ 0 := by intro h; simp [h] at odd
  have castodd {v : ℕ} (hv : Odd v) : (v : ZMod 2) = 1 := by
    obtain ⟨b,hb⟩ := hv
    rw [hb]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide]; simp
  have zero : (∑ d ∈ n.divisors, (d : ZMod 2)) = 0 := by
    apply Finset.sum_involution (fun d _ => n/d)
    · intro d hd
      obtain ⟨dvd,_⟩ := Nat.mem_divisors.mp hd
      rw [castodd (odd.of_dvd_nat dvd),castodd (odd.of_dvd_nat (Nat.div_dvd_of_dvd dvd))]
      decide
    · intro d hd _ hd'
      have q := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [hd'] at q
      exact missing ⟨d,q.symm⟩
    · exact fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,nz⟩
    · exact fun d hd => Nat.div_div_self (Nat.mem_divisors.mp hd).1 nz
  rw [← Nat.cast_sum, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.cast_add, castodd odd] at zero
  obtain ⟨a,ha⟩:=ev
  change aliquot n = _ at ha
  change (aliquot n : ZMod 2)+1=0 at zero
  rw [ha,Nat.cast_add] at zero
  have all (w : ZMod 2) : w+w+1 ≠ 0 := by revert w; decide
  exact all _ zero

private theorem divisor_bound {n d : ℕ} (dvd : d ∣ n) (lt : d < n) : d ≤ aliquot n :=
  Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)

theorem classify_even {k n : ℕ} (positive : k>0) (small : k≤1250000)
    (evenK : Even k) (composite : ¬ Nat.Prime (k-1)) (h : aliquot n=k) :
    (Even n ∧ n ≤ 2*k) ∨ ∃ r ≤ 12000, n = r*r := by
  have nz : n ≠ 0 := by rintro rfl; simp [aliquot] at h; omega
  rcases Nat.even_or_odd n with even|odd
  · left; refine ⟨even,?_⟩
    obtain ⟨s,hs⟩:=even
    have d : s ∣ n := ⟨2,by omega⟩
    have bd:=divisor_bound d (by omega)
    omega
  · obtain ⟨r,hr⟩:=odd_preimage odd (h.symm ▸ evenK)
    right; refine ⟨r,?_,hr⟩
    by_contra! large
    by_cases prime : r.Prime
    · have hs:=Nat.sum_divisors_prime_pow (f:=id) (k:=2) prime
      simp only [Finset.sum_range_succ,Finset.sum_range_zero, zero_add, id_eq,pow_zero,pow_one] at hs
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
      change aliquot (r^2) + r^2 = _ at hs
      rw [←sq] at hr
      rw [←hr,h] at hs
      have eq : r =k-1 := by omega
      exact composite (eq ▸ prime)
    · let p:=r.minFac
      have hp : p.Prime:=Nat.minFac_prime (by omega)
      obtain ⟨b,hb⟩:=Nat.minFac_dvd r
      change r=p*b at hb
      have pp:=Nat.minFac_sq_le_self (by omega : r>0) prime
      change p^2≤r at pp
      have pb : p≤b := by by_contra! short; nlinarith [Nat.mul_le_mul_left p (show b+1≤p by omega), hp.two_le]
      have bl : 109 ≤ b := by
        by_contra! short
        have x:=Nat.mul_le_mul pb (show b≤108 by omega)
        nlinarith
      have dl : r*b ∣ n := ⟨p,by rw [hr];nth_rw 1 [hb];ring⟩
      have lt : r*b<n := by rw [hr];exact Nat.mul_lt_mul_of_pos_left (by nlinarith [hp.two_le]) (by omega)
      have bound:=divisor_bound dl lt
      have q:=Nat.mul_le_mul_left r bl
      omega

theorem classify (n : ℕ) (h : (∑ d ∈ n.properDivisors, d) = 1107058) :
    (Even n ∧ n ≤ 2214116) ∨ ∃ r ≤ 12000, n = r*r :=
  classify_even (by decide : 0<1107058) (by decide) (by decide) (by norm_num1) h


end Marcus

open Finset
namespace Marcus
namespace Square

def trial (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | s+1 => if n < d*d then n else if n % d = 0 then d else trial n (d+1) s

theorem trial_eq {n d s : ℕ} (hn : 2≤n) (hd : 2≤d) (low : d≤n.minFac)
    (length : n<(d+s)*(d+s)) : trial n d s = n.minFac := by
  have prime_end {k : ℕ} (bound : n<k*k) (small : k≤n.minFac) : n = n.minFac := by
    by_cases hprime : n.Prime
    · exact hprime.minFac_eq.symm
    · have sqb:=Nat.minFac_sq_le_self (by omega : n>0) hprime
      have mx:=Nat.mul_le_mul small small
      nlinarith
  induction s generalizing d with
  | zero => exact prime_end (by simpa using length) low
  | succ s ih =>
    rw [trial]
    split
    · exact prime_end ‹_› low
    · split
      · apply Nat.le_antisymm low
        exact Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero ‹_›)
      · apply ih (by omega)
        · have ne : d ≠ n.minFac := by
            intro e
            exact ‹¬ n % d = 0› (Nat.mod_eq_zero_of_dvd (e ▸ Nat.minFac_dvd n))
          omega
        · simpa only [show d+1+s=d+(s+1) by omega] using length

def factors (n : ℕ) : ℕ → List ℕ
 | 0 => []
 | s+1 =>
   if n<2 then [] else
   let p:=trial n 2 112
   p :: factors (n/p) s

theorem factors_eq {n s : ℕ} (hn : n ≤ 12500) (hf : n ≤ s) : factors n s=n.primeFactorsList := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    simp [factors]
  | succ s ih =>
    rw [factors]
    split
    · obtain rfl|rfl : n=0∨n=1 := by omega
      all_goals simp
    · have h2 : 2≤n := by omega
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h2
      let n:=2+m
      have hp : n.minFac.Prime := Nat.minFac_prime (by dsimp [n];omega)
      have htrial : trial n 2 112=n.minFac := trial_eq h2 (by decide) hp.two_le (by omega)
      change trial n 2 112 :: factors (n / trial n 2 112) s = n.primeFactorsList
      rw [htrial,ih (by exact (Nat.div_le_self _ _).trans hn) (by
        have lt:=Nat.div_lt_self (by dsimp [n];omega : 0<n) hp.one_lt
        dsimp [n] at *;omega)]
      simpa only [n,Nat.add_comm 2 m] using (Nat.primeFactorsList_add_two m).symm

def sig (r : ℕ) : ℕ :=
  let f := factors r r
  ∏ p ∈ f.toFinset, ∑ i ∈ Finset.range (2*f.count p+1), p^i

theorem sig_eq {r : ℕ} (nz : r≠0) (small : r≤12500) :
    sig r = (∑ d ∈ (r*r).divisors, d) := by
  rw [←sq, ←ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 nz),
      Nat.primeFactors_pow r (by decide : 2 ≠ 0),Nat.factorization_pow]
  simp [sig, factors_eq small le_rfl, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]

end Square
end Marcus

namespace Marcus.Square

def ok (r : ℕ) : Bool :=
  let n := r*r
  let a := sig r
  (a != 1107058+n) && (a != 1207558+n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem blocks : ∀ j : Fin 25, (List.range' (500*j.val+1) 500).all ok = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem checked (r : ℕ) (hr : 0<r) (bound : r ≤ 12500) :
    aliquot (r*r) ≠ 1107058 ∧ aliquot (r*r) ≠ 1207558 := by
  let j : Fin 25 := ⟨(r-1)/500, by omega⟩
  have pass := List.all_eq_true.mp (blocks j) r
    (List.mem_range'_1.mpr (by dsimp [j];omega))
  simp only [ok, Bool.and_eq_true,bne_iff_ne] at pass
  rw [sig_eq (by omega) bound,Nat.sum_divisors_eq_sum_properDivisors_add_self] at pass
  change aliquot (r*r) + r*r ≠ 1107058+r*r ∧ aliquot (r*r) + r*r ≠ 1207558+r*r at pass
  exact ⟨fun e=>pass.1 (congrArg (·+r*r) e),fun e=>pass.2 (congrArg (·+r*r) e)⟩
end Marcus.Square

open Finset OMA.S_oeis_a365619
namespace Marcus

private theorem aliquot_2pq {p q : ℕ} (hp:p.Prime) (hq:q.Prime)
    (h2 : Nat.Coprime 2 (p*q)) (hpq : Nat.Coprime p q) :
    aliquot (2*(p*q)) + (2*(p*q)) = 3 * ((1+p)*(1+q)) := by
  have primeSum {r : ℕ} (h:r.Prime) : (∑ d ∈ r.divisors, d) = 1+r := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.sum_properDivisors_eq_one_iff_prime.mpr h]
  change (∑ d ∈ (2*(p*q)).properDivisors, d)+_ = _
  rw [←Nat.sum_divisors_eq_sum_properDivisors_add_self,h2.sum_divisors_mul,
      hpq.sum_divisors_mul,primeSum hp,primeSum hq,primeSum Nat.prime_two]

private theorem value_2pq {p q k v : ℕ} (hp:p.Prime) (hq:q.Prime)
    (h2 : Nat.Coprime 2 (p*q)) (hpq : Nat.Coprime p q)
    (hk : 2*(p*q) = k) (hv : 3 * ((1+p)*(1+q)) = v+k) : aliquot k = v := by
  have h := aliquot_2pq hp hq h2 hpq
  rw [hk,hv] at h
  exact Nat.add_right_cancel h

theorem lowerWitness : aliquot 2200742 = 1107058 :=
  value_2pq (p:=739) (q:=1489) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)

theorem upperWitness : aliquot 2200766 = 1107058 :=
  value_2pq (p:=743) (q:=1481) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)

private theorem ps {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d)=1+p := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]




theorem extrema {k lo hi j : ℕ} (hk : 2≤k) (hj : hi-lo=j)
    (ld : aliquot lo=k) (hd : aliquot hi=k)
    (bounds : ∀ n, aliquot n=k → lo≤n ∧ n≤hi) : a366110 k=j ∧ 2 ≤ a j ∧ a j≤k := by
  let T := {n : ℕ | aliquot n = k}
  have lmem : lo ∈ T := ld
  have hmem : hi ∈ T := hd
  have ne : T.Nonempty := ⟨_,lmem⟩
  have ub : BddAbove T := ⟨hi,fun n h => (bounds _ h).2⟩
  have loeq : sInf T=lo :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) lmem) (le_csInf ne (fun n h=>(bounds n h).1))
  have hieq : sSup T=hi :=
    le_antisymm (csSup_le ne (fun n h=>(bounds n h).2)) (le_csSup ub hmem)
  have span : a366110 k=j := by
    change sSup T - sInf T=j
    rwa [loeq,hieq]
  have w : ∃ m, 2 ≤ m ∧ a366110 m=j := ⟨k,hk,span⟩
  refine ⟨span,?_⟩
  unfold a
  rw [if_pos w]
  exact ⟨(Nat.sInf_mem (show {m : ℕ | 2 ≤ m ∧ a366110 m = j}.Nonempty from w)).1,
    csInf_le (OrderBot.bddBelow _) (show k ∈ {m : ℕ | 2 ≤ m ∧ a366110 m = j} from ⟨hk,span⟩)⟩

theorem bounds24 (n : ℕ) (s : aliquot n = 1107058) : 2200742 ≤ n ∧ n ≤ 2200766 := by
  rcases classify n s with ⟨evenN, bound⟩ | ⟨r,bound,rfl⟩
  · exact AliquotSearch.even24 evenN bound s
  · have pos : 0<r := by
      by_contra! h
      have z : r=0 := by omega
      simp [z,aliquot] at s
    exact ((Square.checked r pos (by omega)).1 s).elim


theorem source24 : a366110 1107058 = 24 ∧ 2 ≤ a 24 ∧ a 24 ≤ 1107058 :=
  extrema (by decide) (by decide) lowerWitness upperWitness bounds24

end Marcus

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365619.main) := by
  intro h
  have bad:=h 24 (by decide)
  have ge:=Marcus.source24.2.1
  omega
