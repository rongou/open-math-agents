import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

/-! The q177 second factorial moment in @CodeWhale44's reduction #87292.
The exact cofactor count and endpoint bound extend the argument in #113404.
Moving-q142 Mertens estimates and finite quadrature evaluate the prime-pair
weight. A reduced Dirichlet approximant controls both digit rotations on short
translated intervals. A dyadic count of all exceptional integers and narrow
prime-q142 estimates remove the resonant, diagonal, product-edge and
square-q158 bands. The argument gives the integral explicitly. -/

namespace w3
private def q1 (p : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => m/p+1
private def q2 (b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun p => Nat.Prime p ∧ 34 < p)
private def q3 (m : ℕ) := m.primeFactors.filter
  (fun p => 34 < p ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p)
end w3

namespace w4
open w3 Finset

def q4 (b : ℕ) : Finset (ℕ × ℕ) :=
  ((q2 b).product (q2 b)).filter (fun x => x.1 < x.2)

def q5 (a b p q : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun m => p ∈ q3 m ∧ q ∈ q3 m)

private theorem q6 {m p b : ℕ} (hm : m<b) (found : p∈q3 m) :
    p∈q2 b := by
  obtain ⟨fp,big,_,_⟩ := Finset.mem_filter.mp found
  obtain ⟨prime,divides,nonzero⟩ := Nat.mem_primeFactors.mp fp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides).trans_lt hm), prime, big⟩

private theorem q7 {m b : ℕ} (hm : m<b) :
    ((q3 m).product (q3 m)).filter (fun x => x.1 < x.2) =
      (q4 b).filter (fun x => x.1 ∈ q3 m ∧ x.2 ∈ q3 m) := by
  apply Finset.ext
  intro x
  constructor
  · intro found
    obtain ⟨both,order⟩ := Finset.mem_filter.mp found
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨q6 hm hp,q6 hm hq⟩,order⟩,hp,hq⟩
  · intro found
    obtain ⟨pair,hp,hq⟩ := Finset.mem_filter.mp found
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,(Finset.mem_filter.mp pair).2⟩

theorem q8 (a b : ℕ) :
    (∑ m ∈ Ico a b, (q3 m).card.choose 2) =
      ∑ x ∈ q4 b, (q5 a b x.1 x.2).card := by
  calc
    _ = ∑ m ∈ Ico a b, ∑ x ∈ q4 b,
          if x.1 ∈ q3 m ∧ x.2 ∈ q3 m then 1 else 0 := by
      apply sum_congr rfl
      intro m hm
      calc
        _ = (((q3 m).product (q3 m)).filter (fun x => x.1 < x.2)).card :=
          (Finset.card_product_filter_lt (s:=q3 m)).symm
        _ = _ := by rw [q7 (mem_Ico.mp hm).2,card_filter]
    _ = ∑ x ∈ q4 b, ∑ m ∈ Ico a b,
          if x.1 ∈ q3 m ∧ x.2 ∈ q3 m then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [q5, card_filter]

theorem q9 {d r x : ℕ} (hd : 0<d) :
    r<q1 d x ↔ r*d<x := by
  cases x with
  | zero => simp [q1]
  | succ k =>
    simp only [q1, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]

/-- At fixed primes the interval endpoints and the smaller prime's cubic q159
leave a single interval of admissible common cofactors. -/
def q10 (a b p q : ℕ) : Finset ℕ :=
  Ico (q1 (p*q) a) (min (q1 (p*q) b) (q1 (2*q) (p^2)))

def q11 (a b p q : ℕ) : Finset ℕ :=
  (q10 a b p q).filter
    (fun r => 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q)

private theorem q12 {a b p q r : ℕ} (hp : 0<p) (hq : 0<q) :
    r∈q10 a b p q ↔ a≤r*p*q ∧ r*p*q<b ∧ 2*r*q<p^2 := by
  have hpq := Nat.mul_pos hp hq
  have hqq := Nat.mul_pos (show 0<2 by decide) hq
  have lower := not_congr (q9 (r:=r) (x:=a) hpq)
  rw [not_lt,not_lt] at lower
  rw [q10,mem_Ico,lt_min_iff,lower,q9 hpq,q9 hqq]
  rw [Nat.mul_assoc r p q,show 2*r*q=r*(2*q) by ac_rfl]

private theorem q13 {a b p q r : ℕ} (ha : 0<a)
    (primeP : p.Prime) (primeQ : q.Prime) (big : 34<p) (pq : p<q)
    (found : r∈q11 a b p q) : r*p*q∈q5 a b p q := by
  obtain ⟨interval,digitP,digitQ⟩ := Finset.mem_filter.mp found
  obtain ⟨lo,hi,cube⟩ := (q12 primeP.pos primeQ.pos).mp interval
  have mpos := ha.trans_le lo
  have mP : r*p*q = p*(r*q) := by ac_rfl
  have mQ : r*p*q = q*(r*p) := by ac_rfl
  have twice : 2*(r*p*q) = p*(2*r*q) := by ac_rfl
  have cp : 2*(r*p*q)<p^3 := by
    rw [twice,Nat.pow_succ',Nat.mul_lt_mul_left primeP.pos]
    exact cube
  have cq : 2*(r*p*q)<q^3 := cp.trans (Nat.pow_lt_pow_left pq (by decide))
  apply Finset.mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨lo,hi⟩, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨primeP, ⟨r*q,mP⟩,Nat.ne_of_gt mpos⟩,big,cp,?_⟩,
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨primeQ,⟨r*p,mQ⟩,Nat.ne_of_gt mpos⟩,big.trans pq,cq,?_⟩⟩
  · rwa [mP,Nat.mul_div_cancel_left _ primeP.pos]
  · rwa [mQ,Nat.mul_div_cancel_left _ primeQ.pos]

theorem q14 {a b p q : ℕ} (ha : 0<a) (primeP : p.Prime) (primeQ : q.Prime)
    (big : 34<p) (pq : p<q) :
    (q5 a b p q).card = (q11 a b p q).card := by
  symm
  apply Finset.card_bij (fun r _ => r*p*q)
  · exact fun _ found => q13 ha primeP primeQ big pq found
  · intro r _ s _ equal
    exact Nat.eq_of_mul_eq_mul_right primeP.pos (Nat.eq_of_mul_eq_mul_right primeQ.pos equal)
  · intro m found
    obtain ⟨interval,hp,hq⟩ := Finset.mem_filter.mp found
    obtain ⟨lo,hi⟩ := mem_Ico.mp interval
    have cop := (Nat.coprime_primes primeP primeQ).mpr (Nat.ne_of_lt pq)
    have divP := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
    have divQ := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
    obtain ⟨r,fac⟩ := cop.mul_dvd_of_dvd_of_dvd divP divQ
    have repr : m=r*p*q := by rw [fac]; ac_rfl
    have cube := (Finset.mem_filter.mp hp).2.2.1
    rw [show 2*m=p*(2*r*q) by rw [repr]; ac_rfl,
      Nat.pow_succ',Nat.mul_lt_mul_left primeP.pos] at cube
    refine ⟨r,Finset.mem_filter.mpr ⟨(q12 primeP.pos primeQ.pos).mpr
      ⟨repr ▸ lo,repr ▸ hi,cube⟩,?_,?_⟩,repr.symm⟩
    · have digit := (Finset.mem_filter.mp hp).2.2.2
      rwa [show m=p*(r*q) by rw [repr]; ac_rfl,Nat.mul_div_cancel_left _ primeP.pos] at digit
    · have digit := (Finset.mem_filter.mp hq).2.2.2
      rwa [show m=q*(r*p) by rw [repr]; ac_rfl,Nat.mul_div_cancel_left _ primeQ.pos] at digit

/-- Exact two-dimensional rotation formula for the q177 factorial moment. -/
theorem q15 (a b : ℕ) (ha : 0<a) :
    (∑ m ∈ Ico a b, (q3 m).card.choose 2) =
      ∑ x ∈ q4 b, (q11 a b x.1 x.2).card := by
  rw [q8]
  apply sum_congr rfl
  intro x found
  obtain ⟨both,order⟩ := Finset.mem_filter.mp found
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
  obtain ⟨_,primeP,big⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,primeQ,_⟩ := Finset.mem_filter.mp hq
  exact q14 ha primeP primeQ big order

theorem q16 {a b p q r : ℕ} (hp : 0<p) (hq : 0<q) (high : 2*b≤q^2)
    (hr : r∈q10 a b p q) : 2*((r*p)%q)<q := by
  obtain ⟨_,bound,_⟩ := (q12 hp hq).mp hr
  have twice := (Nat.mul_lt_mul_left (show 0<2 by decide)).mpr bound
  have prod : (2*(r*p))*q < q*q := by
    rw [Nat.mul_assoc 2 (r*p) q,← Nat.pow_two]
    exact twice.trans_le high
  have small := (Nat.mul_lt_mul_right hq).mp prod
  rw [Nat.mod_eq_of_lt (show r*p<q by omega)]
  exact small

def q17 (a b p q : ℕ) : Finset ℕ :=
  (q10 a b p q).filter (fun r => 2*((r*q)%p)<p)

theorem q18 {a b p q : ℕ} (hp : 0<p) (hq : 0<q) (high : 2*b≤q^2) :
    q11 a b p q = q17 a b p q := by
  apply Finset.ext
  intro r
  constructor
  · intro hit
    obtain ⟨interval,digit,_⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨interval,digit⟩
  · intro hit
    obtain ⟨interval,digit⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨interval,digit,q16 hp hq high interval⟩

private theorem q19 {a b p q r : ℕ} (ha : 0<a) (hp : 0<p) (hq : 0<q)
    (hr : r ∈ q10 a b p q) : 2*a<p^3 ∧ p*q<b := by
  obtain ⟨lo,hi,cube⟩ := (q12 hp hq).mp hr
  have rp : 0<r := by
    cases r with
    | zero => simp_all
    | succ r => omega
  constructor
  · apply (Nat.mul_le_mul_left 2 lo).trans_lt
    rw [show 2*(r*p*q)=p*(2*r*q) by ac_rfl,Nat.pow_succ',Nat.mul_lt_mul_left hp]
    exact cube
  · rw [Nat.mul_assoc] at hi
    exact (Nat.le_mul_of_pos_left (p*q) rp).trans_lt hi

def q20 (a b : ℕ) : Finset (ℕ × ℕ) :=
  (q4 b).filter (fun x => 2*a<x.1^3 ∧ x.1*x.2<b)

def q21 (a b : ℕ) : ℕ :=
  ∑ x ∈ (q20 a b).filter (fun x => x.2^2<2*b), (q11 a b x.1 x.2).card

def q22 (a b : ℕ) : ℕ :=
  ∑ x ∈ (q20 a b).filter (fun x => 2*b≤x.2^2), (q17 a b x.1 x.2).card

/-- In the upper square-q158 q60 only one rotation survives. Both bands are
restricted to the finite prime-pair support forced by the product and cube. -/
theorem q23 (a b : ℕ) (ha : 0<a) :
    (∑ m ∈ Ico a b, (q3 m).card.choose 2) = q21 a b + q22 a b := by
  rw [q15 a b ha]
  have trim : (∑ x ∈ q4 b, (q11 a b x.1 x.2).card) =
      ∑ x ∈ q20 a b, (q11 a b x.1 x.2).card := by
    rw [q20,sum_filter]
    apply sum_congr rfl
    intro x hx
    obtain ⟨both,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
    split
    · rfl
    · rename_i outside
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hit
      exact outside (q19 ha (mem_filter.mp hp).2.1.pos
        (mem_filter.mp hq).2.1.pos (mem_filter.mp hit).1)
  rw [trim,q21,q22,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨pair,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨both,_⟩ := Finset.mem_filter.mp pair
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp both
  by_cases high : 2*b≤x.2^2
  · simp [high,Nat.not_lt.mpr high,q18 (a:=a) (mem_filter.mp hp).2.1.pos
      (mem_filter.mp hq).2.1.pos high]
  · simp [high,Nat.lt_of_not_ge high]

end w4

namespace w4
open Finset w3 Filter Real
open scoped Topology

def q24 (a b : ℕ) : Finset ℕ :=
  (q2 b).filter (fun p => 2*a<p^3 ∧ p≤b/p)

private theorem q25 {a b : ℕ} {x : ℕ × ℕ} (hx : x∈q20 a b) :
    x.1∈q24 a b ∧ x.2∈Nat.primesLE (b/x.1) := by
  obtain ⟨pair,cube,prod⟩ := mem_filter.mp hx
  obtain ⟨both,order⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp both
  have pp := (mem_filter.mp hp).2.1
  have qp := (mem_filter.mp hq).2.1
  have qsmall : x.2≤b/x.1 := (Nat.le_div_iff_mul_le pp.pos).mpr
    (by rw [Nat.mul_comm]; exact prod.le)
  exact ⟨mem_filter.mpr ⟨hp,cube,order.le.trans qsmall⟩,Nat.mem_primesLE.mpr ⟨qsmall,qp⟩⟩

theorem q26 (a b : ℕ) :
    (q20 a b).card ≤ ∑ p ∈ q24 a b, (b/p).primeCounting := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=q24 a b)
    (fun _ hx => (q25 hx).1)]
  apply sum_le_sum
  intro p _
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    exact eq ▸ (q25 mem).2
  · intro x hx y hy same
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) same

private theorem q27 {a b m : ℕ} (scale : b≤4*a) (hm : 0 < m) (hm' : m≤b) :
    ((q24 a b).filter (fun p=> p∣m)).card ≤ 3 := by
  let F := (q24 a b).filter (fun p=>p∣m)
  by_contra! fail
  have four : 4≤F.card := fail
  have ne : F.Nonempty := card_pos.mp (by omega)
  let q := F.min' ne
  have hq : q∈F := min'_mem F ne
  obtain ⟨first,_⟩ := mem_filter.mp hq
  obtain ⟨prime,cube,_⟩ := mem_filter.mp first
  obtain ⟨_,qp,big⟩ := mem_filter.mp prime
  have sub : F⊆m.primeFactors := by
    intro p hp
    obtain ⟨firstp,dvd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp firstp).1).2.1,
      dvd,Nat.ne_of_gt hm⟩
  have div : (∏ p∈F,p)∣m := (prod_dvd_prod_of_subset F m.primeFactors id sub).trans m.prod_primeFactors_dvd
  have lower : q^F.card ≤ ∏ p∈F,p := by
    simpa using prod_le_prod (f:=fun _ : ℕ => q) (s:=F) (fun _ _=> Nat.zero_le _)
      (fun p hp => min'_le F p hp)
  have fourth := ((Nat.pow_le_pow_right qp.pos four).trans lower).trans (Nat.le_of_dvd hm div)
  have cmp : 2*q^3 ≤ q^4 := by
    calc
      2*q^3 ≤ q*q^3 := Nat.mul_le_mul_right _ (show 2≤q by omega)
      _ = q^4 := Nat.pow_succ'.symm
  omega

/-- Counting multiples by integer instead of by prime bounds the total of the
individual cofactor populations, without a prime reciprocal asymptotic. -/
theorem q28 {a b : ℕ} (scale : b≤4*a) :
    (∑ p ∈ q24 a b, b/p) ≤ 3*b := by
  calc
    _ = ∑ p ∈ q24 a b, ∑ i ∈ range b, if p∣i+1 then 1 else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← Nat.card_multiples b p,card_filter]
    _ = ∑ i ∈ range b, ∑ p ∈ q24 a b, if p∣i+1 then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ range b, 3 := by
      apply sum_le_sum
      intro i hi
      rw [← card_filter]
      exact q27 scale (Nat.zero_lt_succ i) (mem_range.mp hi)
    _ = 3*b := by simp [Nat.mul_comm]

private theorem q29 (e : ℝ) (he : 0<e) :
    ∀ᶠ t : ℕ in atTop, ((t.primeCounting : ℕ) : ℝ) ≤ e*t := by
  let C : ℝ := log 4 + 1
  have hnat : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have size := hnat.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have logsize := (tendsto_log_atTop.comp hnat).eventually (eventually_ge_atTop (C/e))
  filter_upwards [size,logsize,eventually_ge_atTop 2] with t bound far large
  change C/e ≤ log (t:ℝ) at far
  have hlog : 0<log (t:ℝ) := log_pos (by exact_mod_cast (show 1<t by omega))
  have far' : C ≤ e*log (t:ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ he).mp far
  change (⌊(t:ℝ)⌋₊.primeCounting:ℝ) ≤ C*t/log t at bound
  rw [Nat.floor_natCast] at bound
  apply bound.trans
  apply (div_le_iff₀ hlog).mpr
  calc
    C*(t:ℝ) ≤ (e*log t)*t := mul_le_mul_of_nonneg_right far' (by positivity)
    _ = (e*t)*log t := by ring

/-- Endpoint rounding costs at most one unit per supported prime pair. The
number of all such pairs, divided by the dyadic length, tends to zero. -/
theorem q30 :
    Tendsto (fun k : ℕ => ((q20 (2^k-17) (2*2^k)).card:ℝ)/(2:ℝ)^k)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let d := e/7
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp (q29 d hd)
  have hn : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hn.eventually (eventually_ge_atTop (T^3+34))] with k hk
  change T^3+34≤2^k at hk
  let a := 2^k-17
  let b := 2*2^k
  have scale : b≤4*a := by dsimp [a,b]; omega
  have enough : T^3≤2*a := by dsimp [a]; omega
  have q135 (p : ℕ) (hp : p∈q24 a b) : ((b/p).primeCounting:ℝ) ≤ d*(b/p:ℕ) := by
    obtain ⟨_,cube,lim⟩ := mem_filter.mp hp
    have large : T≤p := by
      by_contra! small
      have := Nat.pow_le_pow_left small.le 3
      omega
    exact hT _ (large.trans lim)
  have sumBound : ((q20 a b).card:ℝ) ≤ d*(3*b) := by
    calc
      _ ≤ ((∑ p ∈ q24 a b, (b/p).primeCounting : ℕ):ℝ) := by
        exact_mod_cast q26 a b
      _ = ∑ p ∈ q24 a b, ((b/p).primeCounting : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ q24 a b, d*(b/p:ℕ) := sum_le_sum q135
      _ = d*↑(∑ p ∈ q24 a b,b/p : ℕ) := by push_cast; exact (mul_sum ..).symm
      _ ≤ d*(3*b) := mul_le_mul_of_nonneg_left (by exact_mod_cast q28 scale) hd.le
  have hnpos : 0<(2:ℝ)^k := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hnpos).mpr
  change ((q20 a b).card:ℝ) < e*2^k
  apply sumBound.trans_lt
  dsimp [d,b]
  push_cast
  nlinarith

end w4

namespace w4
open Finset w3 Filter
open scoped Topology

private theorem q31 {d : ℕ} (hd : 0<d) (x : ℕ) :
    (x:ℝ)/d ≤ q1 d x ∧ (q1 d x:ℝ) ≤ x/d+1 := by
  have rates : x≤q1 d x*d ∧ q1 d x*d≤x+d := by
    cases x with
    | zero => simp [q1]
    | succ x =>
      change x+1≤(x/d+1)*d ∧ (x/d+1)*d≤x+1+d
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/d) d]
      have := Nat.div_add_mod x d
      have := Nat.mod_lt x hd
      omega
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · exact (div_le_iff₀ pos).mpr (by exact_mod_cast rates.1)
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [add_mul,one_mul,div_mul_cancel₀ _ pos.ne']
    exact_mod_cast rates.2

/-- Real interval length before rounding the two endpoints to integers. -/
noncomputable def q32 (a b p q : ℕ) : ℝ :=
  max 0 (min ((b:ℝ)/(p*q:ℕ)) ((p^2:ℕ)/(2*q:ℕ)) - (a:ℝ)/(p*q:ℕ))

theorem q33 {a b p q : ℕ} (hp : 0<p) (hq : 0<q) :
    |((q10 a b p q).card:ℝ)-q32 a b p q|≤1 := by
  let d := p*q
  let e := 2*q
  let L := q1 d a
  let U := min (q1 d b) (q1 e (p^2))
  let l : ℝ := (a:ℝ)/d
  let u : ℝ := min ((b:ℝ)/d) ((p^2:ℕ)/e)
  have hd := Nat.mul_pos hp hq
  have he := Nat.mul_pos (show 0<2 by decide) hq
  obtain ⟨ll,lu⟩ := q31 hd a
  obtain ⟨ba,bb⟩ := q31 hd b
  obtain ⟨pa,pb⟩ := q31 he (p^2)
  change l≤(L:ℝ) at ll
  change (L:ℝ)≤l+1 at lu
  have ul : u≤(U:ℝ) := by
    dsimp [U,u]
    exact_mod_cast min_le_min ba pa
  have uu : (U:ℝ)≤u+1 := by
    dsimp [U,u]
    rw [Nat.cast_min,←min_add_add_right]
    exact min_le_min bb pb
  rw [q10,Nat.card_Ico]
  change |((U-L:ℕ):ℝ)-max 0 (u-l)|≤1
  rw [abs_le]
  by_cases q163 : L≤U
  · rw [Nat.cast_sub q163]
    have vle : (L:ℝ)≤U := by exact_mod_cast q163
    by_cases order : 0≤u-l
    · rw [max_eq_right order]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : u-l≤0)]
      constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    have vle : (U:ℝ)≤L := by exact_mod_cast (show U≤L by omega)
    by_cases order : 0≤u-l
    · rw [max_eq_right order]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : u-l≤0)]
      norm_num

noncomputable def q34 (b q : ℕ) : ℝ := if q^2<2*b then 1/4 else 1/2

noncomputable def q35 (a b : ℕ) : ℝ :=
  ∑ x ∈ q20 a b, q34 b x.2 * (q10 a b x.1 x.2).card

noncomputable def q36 (a b : ℕ) : ℝ :=
  ∑ x ∈ q20 a b, q34 b x.2 * q32 a b x.1 x.2

theorem q37 (a b : ℕ) :
    |q35 a b - q36 a b| ≤ (q20 a b).card := by
  rw [q35,q36,←sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ q20 a b, |q34 b x.2*(q10 a b x.1 x.2).card -
          q34 b x.2*q32 a b x.1 x.2| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x ∈ q20 a b, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨pair,_⟩ := mem_filter.mp hx
      obtain ⟨both,_⟩ := mem_filter.mp pair
      obtain ⟨hp,hq⟩ := mem_product.mp both
      have err := q33 (a:=a) (b:=b) (mem_filter.mp hp).2.1.pos (mem_filter.mp hq).2.1.pos
      rw [←mul_sub,abs_mul]
      have bounds : 0≤q34 b x.2 ∧ q34 b x.2≤1 := by
        unfold q34
        split <;> norm_num
      rw [abs_of_nonneg bounds.1]
      exact (mul_le_mul_of_nonneg_left err bounds.1).trans (by simpa using bounds.2)
    _ = _ := by simp

theorem q38 :
    Tendsto (fun k : ℕ => (q35 (2^k-17) (2*2^k) -
      q36 (2^k-17) (2*2^k))/(2:ℝ)^k) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [(Metric.tendsto_nhds.mp q30) e he] with k bound
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at bound
  exact ((div_le_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^k)).mpr
    (q37 _ _)).trans_lt bound

end w4

namespace w5
open Finset Real ArithmeticFunction

noncomputable def q39 (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, vonMangoldt d/(d:ℝ)

private theorem q40 (n : ℕ) :
    (∑ i ∈ range n, Real.log (i+1:ℕ))= Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul]
    · exact add_comm ..
    · positivity
    · positivity

theorem q41 (n : ℕ) :
    (∑ d ∈ Ioc 0 n, vonMangoldt d * (n/d:ℕ))=Real.log n.factorial := by
  calc
    _ = ∑ d ∈ Ioc 0 n, ∑ i ∈ range n, if d∣i+1 then vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [Nat.card_multiples,nsmul_eq_mul,mul_comm]
    _ = ∑ i ∈ range n, ∑ d ∈ Ioc 0 n, if d∣i+1 then vonMangoldt d else 0 := sum_comm
    _ = ∑ i ∈ range n, Real.log (i+1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter,←vonMangoldt_sum]
      congr 1
      apply Finset.ext
      intro d
      constructor
      · intro hit
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hit).2,by omega⟩
      · intro hit
        have div := (Nat.mem_divisors.mp hit).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos div (by omega),
          (Nat.le_of_dvd (by omega) div).trans (mem_range.mp hi)⟩,div⟩
    _ = _ := q40 n

private theorem q42 (n d : ℕ) (hd : 0<d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  · apply (div_le_iff₀ pos).mpr
    have bound : n≤(n/d+1)*d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d) d]
      omega
    exact_mod_cast bound

private theorem q43 (n : ℕ) :
    Real.log n.factorial ≤ n*q39 n ∧
      n*q39 n ≤ Real.log n.factorial + Chebyshev.psi n := by
  have rewrite_sum : (n:ℝ)*q39 n =
      ∑ d ∈ Ioc 0 n, vonMangoldt d*((n:ℝ)/d) := by
    rw [q39,mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [rewrite_sum,←q41,Chebyshev.psi,Nat.floor_natCast,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (q42 n d (mem_Ioc.mp hd).1).1 vonMangoldt_nonneg
  · apply sum_le_sum
    intro d hd
    have b := mul_le_mul_of_nonneg_left (q42 n d (mem_Ioc.mp hd).1).2
      (vonMangoldt_nonneg (n:=d))
    simpa [mul_add] using b

/-- The harmonic von Mangoldt sum differs from log n by an absolute constant.
This is the weighted form needed for moving-q142 Mertens estimates. -/
theorem q44 (n : ℕ) (hn : 0<n) :
    Real.log n-1 ≤ q39 n ∧
      q39 n ≤ Real.log n+(Real.log 4+4) := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have ln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have lp : 0≤Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have stir := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have lower : (n:ℝ)*Real.log n-n≤Real.log n.factorial := by linarith
  have upper : Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
    rw [←q40]
    calc
      _ ≤ ∑ _i ∈ range n, Real.log n := by
        apply sum_le_sum
        intro i hi
        exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hi))
      _ = _ := by simp
  obtain ⟨lo,hi⟩ := q43 n
  have psi := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤n by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      (n:ℝ)*(Real.log n-1) = n*Real.log n-n := by ring
      _ ≤ _ := lower.trans lo
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      _ ≤ _ := hi
      _ ≤ (n:ℝ)*Real.log n + (Real.log 4+4)*n := add_le_add upper psi
      _ = (n:ℝ)*(Real.log n+(Real.log 4+4)) := by ring

noncomputable def q45 (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)

private theorem q46 (a b : ℕ) (hab : a≤b) :
    q39 b - q39 a =
      q45 a b + ∑ n ∈ (Ioc a b).filter (fun n => ¬n.Prime), vonMangoldt n/(n:ℝ) := by
  have split : q39 a + (∑ d ∈ Ioc a b, vonMangoldt d/(d:ℝ)) =
      q39 b := by
    rw [q39,q39,←sum_union (Ioc_disjoint_Ioc_of_le (le_refl a)),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]
  rw [←split,add_sub_cancel_left]
  unfold q45
  have prime : (∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)) =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, vonMangoldt p/(p:ℝ) := by
    apply sum_congr rfl
    intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [prime,sum_filter_add_sum_filter_not]

/-- Weighted Mertens interval q174 using only Chebyshev's elementary
square-q158 bound for the prime-power remainder. The constant is uniform in
both endpoints while the upper endpoint stays below the square of the lower. -/
theorem q47 :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 0<a → a≤b → b≤a^2 →
      |q45 a b-(Real.log b-Real.log a)|≤C := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max 0 c
  have Kpos : 0≤K := le_max_left _ _
  have logpos : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨K+Real.log 4+5,by linarith,?_⟩
  intro a b ha hab hsq
  let F := (Ioc a b).filter (fun n => ¬n.Prime)
  let G := (Ioc 0 b).filter (fun n => ¬n.Prime)
  have pos : 0<(a:ℝ) := by exact_mod_cast ha
  have sub : F⊆G := by
    intro n hn
    have h := mem_filter.mp hn
    exact mem_filter.mpr ⟨Ioc_subset_Ioc_left (Nat.zero_le _) h.1,h.2⟩
  have hb : Real.sqrt (b:ℝ) ≤ a := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨pos.le,by exact_mod_cast hsq⟩
  have bound : ∑ n ∈ F, vonMangoldt n/(n:ℝ) ≤ K := by
    calc
      _ ≤ ∑ n ∈ F, vonMangoldt n/(a:ℝ) := by
        apply sum_le_sum
        intro n hn
        have more := (mem_Ioc.mp (mem_filter.mp hn).1).1
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg pos (by exact_mod_cast more.le)
      _ ≤ ∑ n ∈ G, vonMangoldt n/(a:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg vonMangoldt_nonneg pos.le)
      _ = (Chebyshev.psi b-Chebyshev.theta b)/(a:ℝ) := by
        rw [←Finset.sum_div,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      _ ≤ (K*a)/(a:ℝ) := by
        apply (div_le_div_iff_of_pos_right pos).mpr
        calc
          _ ≤ c*Real.sqrt b := hc b
          _ ≤ K*Real.sqrt b := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hb Kpos
      _ = _ := mul_div_cancel_right₀ _ pos.ne'
  have nonneg : 0≤∑ n ∈ F, vonMangoldt n/(n:ℝ) :=
    sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have eq := q46 a b hab
  change q39 b - q39 a =
    q45 a b + ∑ n ∈ F, vonMangoldt n/(n:ℝ) at eq
  obtain ⟨loa,hia⟩ := q44 a ha
  obtain ⟨lob,hib⟩ := q44 b (ha.trans_le hab)
  rw [abs_le]
  constructor <;> linarith

end w5

namespace w5
open Finset Real

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem q48 (E w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (E (i+1)-E i)*w (i+1)) =
      E n*w n-E 0*w 0+∑ i ∈ range n, E i*(w i-w (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; ring

private theorem q49 (E w : ℕ → ℝ) (n : ℕ) (C : ℝ) (e0 : E 0=0)
    (bounded : ∀ i≤n, |E i|≤C) (positive : ∀ i, 0≤w i)
    (decreases : ∀ i, w (i+1)≤w i) :
    |∑ i ∈ range n, (E (i+1)-E i)*w (i+1)| ≤ C*w 0 := by
  rw [q48,e0,zero_mul,sub_zero]
  have second : |∑ i ∈ range n, E i*(w i-w (i+1))|≤C*(w 0-w n) := by
    calc
      _ ≤ ∑ i ∈ range n, |E i*(w i-w (i+1))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, C*(w i-w (i+1)) := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (decreases i))]
        exact mul_le_mul_of_nonneg_right (bounded i (mem_range.mp hi).le) (sub_nonneg.mpr (decreases i))
      _ = _ := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  calc
    _ ≤ |E n*w n| + |∑ i ∈ range n,E i*(w i-w (i+1))| := abs_add_le ..
    _ ≤ C*w n + C*(w 0-w n) := by
      rw [abs_mul,abs_of_nonneg (positive n)]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounded n le_rfl) (positive n)) second
    _ = _ := by ring

noncomputable def q50 (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, (p:ℝ)⁻¹

private theorem q51 {a x : ℕ} (h : a≤x) (f : ℕ → ℝ) :
    (∑ p ∈ (Ioc a (x+1)).filter Nat.Prime, f p) =
      (∑ p ∈ (Ioc a x).filter Nat.Prime, f p) + if (x+1).Prime then f (x+1) else 0 := by
  have split := Ioc_union_Ioc_eq_Ioc h (Nat.le_succ x)
  rw [←split,filter_union,sum_union, Nat.Ioc_succ_singleton]
  · by_cases prime : (x+1).Prime <;> simp [sum_filter,prime]
  · apply Disjoint.mono (filter_subset ..) (filter_subset ..)
    exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem q52 {y z : ℝ} (hy : 0<y) (hz : 0<z) :
    (z-y)*z⁻¹ ≤ Real.log z-Real.log y ∧
      Real.log z-Real.log y ≤ (z-y)*y⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hy)
  have l := Real.one_sub_inv_le_log_of_pos (div_pos hz hy)
  rw [Real.log_div hz.ne' hy.ne'] at h l
  constructor
  · calc
      _ = 1-(z/y)⁻¹ := by field_simp
      _ ≤ _ := l
  · calc
      _ ≤ _ := h
      _ = _ := by field_simp

/-- A discrete Abel q174 on the integer log grid. It converts the
uniformly bounded weighted Mertens error into a reciprocal-prime q174
with an explicit vanishing factor 1/log a. -/
theorem q53 :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 1<a → a≤b → b≤a^2 →
      |q50 a b-(Real.log (Real.log b)-Real.log (Real.log a))|≤C/Real.log a := by
  obtain ⟨C,hC,uniform⟩ := q47
  refine ⟨C+Real.log 2,by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)],?_⟩
  intro a b ha hab hsq
  let n := b-a
  let y (i : ℕ) := Real.log (a+i:ℕ)
  let w (i : ℕ) := (y i)⁻¹
  let E (i : ℕ) := q45 a (a+i)-(y i-y 0)
  let A (i : ℕ) := q50 a (a+i)
  let L (i : ℕ) := Real.log (y i)
  have endpt : a+n=b := by dsimp [n]; omega
  have ypos (i : ℕ) : 0<y i := Real.log_pos (by exact_mod_cast (show 1<a+i by omega))
  have increasing (i : ℕ) : y i≤y (i+1) :=
    Real.log_le_log (by exact_mod_cast (show 0<a+i by omega)) (by exact_mod_cast (show a+i≤a+(i+1) by omega))
  have decreasing (i : ℕ) : w (i+1)≤w i := inv_anti₀ (ypos i) (increasing i)
  have ydiff (i : ℕ) : y (i+1)-y i≤Real.log 2 := by
    have lower : (0:ℝ)<(a+i:ℕ) := by exact_mod_cast (show 0<a+i by omega)
    have cmp : (a+(i+1):ℕ)≤2*(a+i) := by omega
    have bound : ((a+(i+1):ℕ):ℝ)≤2*(a+i:ℕ) := by exact_mod_cast cmp
    have logbound := Real.log_le_log (by positivity) bound
    rw [Real.log_mul (by norm_num) lower.ne'] at logbound
    change Real.log (a+(i+1):ℕ)-Real.log (a+i:ℕ)≤Real.log 2
    linarith
  have Ezero : E 0 = 0 := by simp [E,q45]
  have Ebound (i : ℕ) (hi : i≤n) : |E i|≤C := by
    simpa [E,y] using uniform a (a+i) (by omega) (by omega) (by omega)
  have abel := q49 E w n C Ezero Ebound (fun i => (inv_pos.mpr (ypos i)).le) decreasing
  have relation (i : ℕ) : A (i+1)-A i =
      (E (i+1)-E i)*w (i+1)+(y (i+1)-y i)*w (i+1) := by
    have w1 := q51 (a:=a) (x:=a+i) (by omega) (fun d => Real.log d/(d:ℝ))
    have w2 := q51 (a:=a) (x:=a+i) (by omega) (fun d => (d:ℝ)⁻¹)
    change q45 a (a+i+1) = q45 a (a+i) + _ at w1
    change q50 a (a+i+1) = q50 a (a+i) + _ at w2
    change q50 a (a+i+1)-q50 a (a+i) = _
    rw [w2]
    dsimp only [E]
    rw [show a+(i+1)=a+i+1 by omega,w1]
    by_cases prime : (a+i+1).Prime
    · rw [if_pos prime,if_pos prime]
      have nz := (ypos (i+1)).ne'
      change _ = (_+y (i+1)/(_ : ℝ)-_-_)* (y (i+1))⁻¹+_* (y (i+1))⁻¹
      field_simp
      ring
    · rw [if_neg prime,if_neg prime]
      ring
  let W := ∑ i ∈ range n, (y (i+1)-y i)*w (i+1)
  have q84 : A n-A 0 = (∑ i ∈ range n, (E (i+1)-E i)*w (i+1))+W := by
    rw [←telescope A n,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => relation i)
  have gap (i : ℕ) : 0≤L (i+1)-L i-(y (i+1)-y i)*w (i+1) ∧
      L (i+1)-L i-(y (i+1)-y i)*w (i+1) ≤ Real.log 2*(w i-w (i+1)) := by
    obtain ⟨lo,hi⟩ := q52 (ypos i) (ypos (i+1))
    change (y (i+1)-y i)*w (i+1) ≤ L (i+1)-L i at lo
    change L (i+1)-L i≤(y (i+1)-y i)*w i at hi
    refine ⟨sub_nonneg.mpr lo,?_⟩
    calc
      _ ≤ (y (i+1)-y i)*(w i-w (i+1)) := by linarith only [hi]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ydiff i) (sub_nonneg.mpr (decreasing i))
  have err0 : 0≤L n-L 0-W := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    exact sum_nonneg (fun i _ => (gap i).1)
  have err1 : L n-L 0-W≤Real.log 2*w 0 := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range n, Real.log 2*(w i-w (i+1)) :=
        sum_le_sum (fun i _ => (gap i).2)
      _ = Real.log 2*(w 0-w n) := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(inv_pos.mpr (ypos n)).le] :
        w 0-w n≤w 0) (Real.log_nonneg (by norm_num))
  have A0 : A 0=0 := by simp [A,q50]
  have wanted : |A n-(L n-L 0)| ≤ (C+Real.log 2)*w 0 := by
    rw [abs_le] at abel ⊢
    rw [A0,sub_zero] at q84
    constructor <;> linarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (inv_pos.mpr (ypos 0)).le]
  simpa only [A,L,w,y,endpt,Nat.add_zero,div_eq_mul_inv] using wanted

end w5

namespace w6
open Filter Real w5
open scoped Topology

private theorem q54 (c j : ℕ) (hc : 0<c) :
    Tendsto (fun r : ℕ => Real.log (c*r^j:ℕ)/Real.log r) atTop (𝓝 (j:ℝ)) := by
  have loggrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Tendsto (fun r : ℕ => Real.log c/Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop loggrow
  apply (show Tendsto (fun r : ℕ => Real.log c/Real.log r+j) atTop (𝓝 (j:ℝ))
    by simpa using small.add (tendsto_const_nhds (x:=(j:ℝ)))).congr'
  filter_upwards [eventually_ge_atTop 2] with r hr
  have rpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have cpos : 0<(c:ℝ) := by exact_mod_cast hc
  have lr : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul cpos.ne' (pow_pos rpos _).ne',Real.log_pow,add_div]
  field_simp

theorem q55 (c d u v : ℕ) (hc : 0<c) (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (bounds : ∀ᶠ r : ℕ in atTop, c*r^u≤d*r^v ∧ d*r^v≤(c*r^u)^2) :
    Tendsto (fun r : ℕ => q50 (c*r^u) (d*r^v)) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
  let A (r : ℕ) := c*r^u
  let B (r : ℕ) := d*r^v
  have a_grow : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (max t 1)] with r hr
    have rr : 0<r := by omega
    calc
      _ ≤ r := by omega
      _ ≤ r^u := by simpa using Nat.pow_le_pow_right rr (show 1≤u by omega)
      _ ≤ A r := Nat.le_mul_of_pos_left _ hc
  have lga := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp a_grow)
  have ratio0 := (q54 d v hd).div (q54 c u hc)
    (show (u:ℝ)≠0 by exact_mod_cast hu.ne')
  have ratio : Tendsto (fun r : ℕ => Real.log (B r)/Real.log (A r)) atTop (𝓝 ((v:ℝ)/u)) := by
    apply ratio0.congr'
    filter_upwards [eventually_ge_atTop 2] with r hr
    have nz : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
    change (_ / Real.log r)/(_/Real.log r)=_
    field_simp
    rfl
  have val : (v:ℝ)/u≠0 := div_ne_zero (by exact_mod_cast hv.ne') (by exact_mod_cast hu.ne')
  have main : Tendsto (fun r : ℕ => Real.log (Real.log (B r))-Real.log (Real.log (A r))) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
    apply (ratio.log val).congr'
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    change A r≤B r ∧ _ at h
    exact Real.log_div (Real.log_pos (by exact_mod_cast (show 1<B r by omega))).ne'
      (Real.log_pos (by exact_mod_cast (show 1<A r by omega))).ne'
  obtain ⟨C,_,hC⟩ := q53
  have small : Tendsto (fun r : ℕ => C/Real.log (A r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lga
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using main.sub small) (by simpa only [add_zero] using main.add small)
  all_goals
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    obtain ⟨lo,hi⟩ := abs_le.mp (hC (A r) (B r) (by omega) h.1 h.2)
    linarith

theorem q56 :
    Tendsto (fun r : ℕ => q50 (8*r^2) (r^3)) atTop (𝓝 (Real.log (3/2))) ∧
    Tendsto (fun r : ℕ => q50 (r^2) (8*r^2)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℕ => q50 (r^3) (16*r^3)) atTop (𝓝 0) := by
  constructor
  · have h := q55 8 1 2 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      constructor
      · calc
          8*r^2 ≤ r*r^2 := Nat.mul_le_mul_right _ (show 8≤r by omega)
          _ = 1*r^3 := by ring
      · simp only [one_mul]
        calc
          r^3 ≤ r^4 := Nat.pow_le_pow_right (by omega) (by decide)
          _ ≤ _ := by nlinarith [Nat.zero_le (r^4)])
    simpa using h
  constructor
  · have h := q55 1 8 2 2 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · omega
      · have big : 8≤r^2 := by nlinarith
        calc
          8*r^2 ≤ r^2*r^2 := Nat.mul_le_mul_right _ big
          _ = (r^2)^2 := by ring)
    simpa using h
  · have h := q55 1 16 3 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · omega
      · have big : 16≤r^3 := hr.trans (by simpa using Nat.pow_le_pow_right (show 0<r by omega) (show 1≤3 by decide))
        simpa [pow_two] using Nat.mul_le_mul_right (r^3) big)
    simpa using h

end w6

namespace w7
open Finset Real Filter w5
open scoped Topology

/-- Mertens' interval q174 with a real upper endpoint. The constant is
uniform when the upper endpoint varies continuously. -/
theorem q57 :
    ∃ C : ℝ, 0≤C ∧ ∀ a : ℕ, ∀ z : ℝ, 1<a → (a:ℝ)≤z → z≤(a:ℝ)^2 →
    |q50 a ⌊z⌋₊-(Real.log (Real.log z)-Real.log (Real.log a))|≤C/Real.log a := by
  obtain ⟨K,hK,uniform⟩ := q53
  refine ⟨K+Real.log 2,add_nonneg hK (Real.log_nonneg (by norm_num)),?_⟩
  intro a z ha haz hsq
  let m := ⌊z⌋₊
  have pos : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have zm : (m:ℝ)≤z := Nat.floor_le (pos.le.trans haz)
  have am : a ≤ m := Nat.le_floor haz
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have m1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have a1 : (1:ℝ)<a := by exact_mod_cast ha
  have msq : m≤a^2 := by exact_mod_cast zm.trans hsq
  have diff := uniform a m ha am msq
  have ly := Real.log_pos a1
  have lm := Real.log_pos m1
  have lz := Real.log_pos (m1.trans_le zm)
  have la : Real.log a≤Real.log m := Real.log_le_log pos (by exact_mod_cast am)
  have l1 : Real.log m≤Real.log z := Real.log_le_log mp zm
  have l2 : Real.log z≤Real.log m+Real.log 2 := by
    have bound := Nat.lt_floor_add_one z
    have two : z≤(m:ℝ)*2 := by change z<(m:ℝ)+1 at bound; linarith
    simpa [Real.log_mul mp.ne' (by norm_num : (2:ℝ)≠0)] using Real.log_le_log (mp.trans_le zm) two
  have ll1 := Real.log_le_log lm l1
  have ll2 : Real.log (Real.log z)-Real.log (Real.log m) ≤ Real.log 2/Real.log a := by
    have u := Real.log_le_sub_one_of_pos (div_pos lz lm)
    rw [Real.log_div lz.ne' lm.ne'] at u
    calc
      _ ≤ _ := u
      _ = (Real.log z-Real.log m)/Real.log m := by field_simp
      _ ≤ Real.log 2/Real.log m := (div_le_div_iff_of_pos_right lm).mpr (by linarith)
      _ ≤ Real.log 2/Real.log a := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) ly la
  rw [abs_le] at diff ⊢
  rw [add_div]
  change -_≤q50 a m-_ ∧ q50 a m-_≤_
  have non := div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) ly.le
  constructor <;> linarith


end w7

namespace w7
open Finset Real MeasureTheory

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem q58 (E w : ℕ → ℝ) (n : ℕ) (C : ℝ) (zero : E 0=0)
    (bounded : ∀ i≤n, |E i|≤C) (last : 0≤w n) (fall : ∀ i<n,w (i+1)≤w i) :
    |∑ i ∈ range n,(E (i+1)-E i)*w (i+1)| ≤ C*w 0 := by
  have abel (m : ℕ) : (∑ i ∈ range m,(E (i+1)-E i)*w (i+1)) =
      E m*w m-E 0*w 0+∑ i ∈ range m,E i*(w i-w (i+1)) := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,sum_range_succ]; ring
  rw [abel,zero,zero_mul,sub_zero]
  have second : |∑ i ∈ range n,E i*(w i-w (i+1))| ≤ C*(w 0-w n) := by
    calc
      _ ≤ ∑ i ∈ range n, |E i*(w i-w (i+1))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, C*(w i-w (i+1)) := by
        apply sum_le_sum
        intro i hi
        have ge := sub_nonneg.mpr (fall _ (mem_range.mp hi))
        rw [abs_mul,abs_of_nonneg ge]
        exact mul_le_mul_of_nonneg_right (bounded _ (mem_range.mp hi).le) ge
      _ = _ := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  calc
    _ ≤ |E n*w n|+|∑ i∈range n,E i*(w i-w (i+1))| := abs_add_le ..
    _ ≤ C*w n+C*(w 0-w n) := by
      rw [abs_mul,abs_of_nonneg last]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounded _ le_rfl) last) second
    _ = _ := by ring

/-- A weighted discrete CDF approximating log on a positive interval can be
integrated against a decreasing continuous test function. The error is uniform
in the number of intervals and depends only on the maximum log-mesh and the
uniform CDF discrepancy. -/
theorem q59 (F z : ℕ → ℝ) (g : ℝ → ℝ) (n : ℕ) (δ η : ℝ)
    (zpos : 0<z 0) (zmono : Monotone z) (initial : F 0=0)
    (density : ∀ i≤n, |F i-(Real.log (z i)-Real.log (z 0))|≤δ)
    (mesh : ∀ i<n, Real.log (z (i+1))-Real.log (z i)≤η)
    (cont : ContinuousOn g (Set.Icc (z 0) (z n)))
    (anti : AntitoneOn g (Set.Icc (z 0) (z n))) (positive : 0≤g (z n)) :
    |(∑ i ∈ range n,(F (i+1)-F i)*g (z (i+1)))-(∫ t in z 0..z n,g t/t)| ≤
      δ*g (z 0)+η*(g (z 0)-g (z n)) := by
  let L i := Real.log (z i)
  let G i := g (z i)
  let E i := F i-(L i-L 0)
  let area i := ∫ t in z i..z (i+1),g t/t
  have sz (i : ℕ) (hi : i≤n) : z i∈Set.Icc (z 0) (z n) := ⟨zmono (Nat.zero_le i),zmono hi⟩
  have zp (i : ℕ) : 0<z i := zpos.trans_le (zmono (Nat.zero_le i))
  have fall (i : ℕ) (hi : i<n) : G (i+1)≤G i :=
    anti (sz i hi.le) (sz (i+1) hi) (zmono (Nat.le_succ i))
  have ab := q58 E G n δ (by simp [E,initial]) density positive fall
  have splits (i : ℕ) : (F (i+1)-F i)*G (i+1) =
      (E (i+1)-E i)*G (i+1)+(L (i+1)-L i)*G (i+1) := by dsimp [E]; ring
  have interval (i : ℕ) (hi : i<n) :
      IntervalIntegrable (fun t => g t/t) volume (z i) (z (i+1)) := by
    have order := zmono (Nat.le_succ i)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le order]
    have sub : Set.Icc (z i) (z (i+1))⊆Set.Icc (z 0) (z n) :=
      Set.Icc_subset_Icc (zmono (Nat.zero_le i)) (zmono hi)
    exact (cont.mono sub).div continuousOn_id (fun t ht => (lt_of_lt_of_le (zp i) ht.1).ne')
  have gap (i : ℕ) (hi : i<n) :
      0≤area i-(L (i+1)-L i)*G (i+1) ∧
        area i-(L (i+1)-L i)*G (i+1) ≤ η*(G i-G (i+1)) := by
    have order := zmono (Nat.le_succ i)
    have const_int (c : ℝ) : (∫ t in z i..z (i+1), c*t⁻¹)=(L (i+1)-L i)*c := by
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos (zp i) (zp _),
        Real.log_div (zp _).ne' (zp _).ne']
      exact mul_comm ..
    have cint (c : ℝ) : IntervalIntegrable (fun t : ℝ => c*t⁻¹) volume (z i) (z (i+1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le order]
      exact continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (lt_of_lt_of_le (zp i) ht.1).ne'))
    have low : (L (i+1)-L i)*G (i+1) ≤ area i := by
      rw [←const_int]
      apply intervalIntegral.integral_mono_on order (cint _) (interval i hi)
      intro t ht
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (anti ⟨(sz i hi.le).1.trans ht.1,ht.2.trans (sz _ hi).2⟩
        (sz _ hi) ht.2) (inv_nonneg.mpr ((zp i).le.trans ht.1))
    have up : area i≤(L (i+1)-L i)*G i := by
      rw [←const_int]
      apply intervalIntegral.integral_mono_on order (interval i hi) (cint _)
      intro t ht
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (anti (sz i hi.le)
        ⟨(sz i hi.le).1.trans ht.1,ht.2.trans (sz _ hi).2⟩ ht.1)
        (inv_nonneg.mpr ((zp i).le.trans ht.1))
    refine ⟨sub_nonneg.mpr low,?_⟩
    calc
      _ ≤ (L (i+1)-L i)*(G i-G (i+1)) := by linarith only [up]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mesh i hi) (sub_nonneg.mpr (fall i hi))
  let W := ∑ i∈range n,(L (i+1)-L i)*G (i+1)
  have integralSum : (∑ i∈range n,area i)=(∫ t in z 0..z n,g t/t) :=
    intervalIntegral.sum_integral_adjacent_intervals interval
  have lerr : 0≤(∑ i∈range n,area i)-W := by
    dsimp only [W]
    rw [←sum_sub_distrib]
    exact sum_nonneg (fun i hi => (gap i (mem_range.mp hi)).1)
  have uerr : (∑ i∈range n,area i)-W ≤ η*(G 0-G n) := by
    dsimp only [W]
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ i∈range n,η*(G i-G (i+1)) := sum_le_sum (fun i hi => (gap i (mem_range.mp hi)).2)
      _ = _ := by
        have tel := telescope (fun i => -G i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  have decomp : (∑ i∈range n,(F (i+1)-F i)*G (i+1))=
      (∑ i∈range n,(E (i+1)-E i)*G (i+1))+W := by
    dsimp only [W]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i _ => splits i)
  change |(∑ i∈range n,(F (i+1)-F i)*G (i+1))-(∫ t in z 0..z n,g t/t)| ≤ δ*G 0+η*(G 0-G n)
  rw [decomp,←integralSum,abs_le]
  rw [abs_le] at ab
  constructor <;> linarith

end w7

namespace w7
open Finset Real Filter w5
open scoped Topology

def q60 (a b : ℕ) := (Ioc a b).filter Nat.Prime
noncomputable def q61 (r q : ℕ) : ℝ := Real.log q/(6*Real.log r)
noncomputable def q62 (x : ℝ) := Real.log (3*(1-x))
noncomputable def q63 (r : ℕ) :=
  ∑ q∈q60 (r^3) (r^4), (q:ℝ)⁻¹*q62 (q61 r q)
noncomputable def q64 (r : ℕ) :=
  ∑ q∈q60 (r^3) (r^4), (q:ℝ)⁻¹*q50 (r^2) (r^6/q)
noncomputable def q65 := ∫ t in (1/2:ℝ)..(2/3:ℝ), q62 t/t

private theorem q66 (f : ℕ → ℝ) {a b : ℕ} (hab : a≤b) :
    (∑ q∈q60 a (b+1), f q) = (∑ q∈q60 a b,f q) + if (b+1).Prime then f (b+1) else 0 := by
  unfold q60
  rw [←Ioc_union_Ioc_eq_Ioc hab (Nat.le_succ b),filter_union,sum_union,Nat.Ioc_succ_singleton]
  · simp [sum_filter]
  · apply Disjoint.mono (filter_subset ..) (filter_subset ..)
    exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem q67 {r : ℕ} (hr : 1<r) (j : ℕ) :
    q61 r (r^j) = (j:ℝ)/6 := by
  have pos := Real.log_pos (by exact_mod_cast hr : (1:ℝ)<r)
  rw [q61,Nat.cast_pow,Real.log_pow]
  field_simp

private theorem q68 (C : ℝ) (hC : ∀ a b : ℕ, 1<a → a≤b → b≤a^2 →
    |q50 a b-(Real.log (Real.log b)-Real.log (Real.log a))|≤C/Real.log a)
    (r : ℕ) (hr : 1<r) :
    |q63 r-q65| ≤ (C/3+Real.log 2/3)*q62 (1/2)/Real.log r := by
  let A := r^3
  let B := r^4
  let n := B-A
  let z i := q61 r (A+i)
  let F i := q50 A (A+i)
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have rpN : 0<r := by omega
  have lr := Real.log_pos (by exact_mod_cast hr : (1:ℝ)<r)
  have Ap : 0<A := pow_pos rpN _
  have Abig : 1<A := Nat.one_lt_pow (by decide) hr
  have AB : A≤B := Nat.pow_le_pow_right rpN (by decide)
  have An : A+n=B := by dsimp [n]; omega
  have Az : z 0=1/2 := by
    dsimp [z,A]
    rw [q67 hr 3]
    norm_num
  have Bz : z n=2/3 := by
    dsimp only [z]
    rw [An,show B=r^4 by rfl,q67 hr 4]
    norm_num
  have mono : Monotone z := by
    intro i j ij
    apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<6*Real.log r)).mpr
    exact Real.log_le_log (by exact_mod_cast (show 0<A+i by omega))
      (by exact_mod_cast (show A+i≤A+j by omega))
  have f0 : F 0=0 := by simp [F,q50]
  have density (i : ℕ) (hi : i≤n) :
      |F i-(Real.log (z i)-Real.log (z 0))|≤ C/(3*Real.log r) := by
    have size : A+i≤A^2 := by
      calc
        _ ≤ B := by omega
        _ ≤ r^6 := Nat.pow_le_pow_right rpN (by decide)
        _ = A^2 := by dsimp [A]; ring
    have bound := hC A (A+i) Abig (by omega) size
    have L : Real.log (A:ℝ)=3*Real.log r := by simp [A,Real.log_pow]
    have qlog := Real.log_pos (by exact_mod_cast (show 1<A+i by omega) : (1:ℝ)<(A+i:ℕ))
    have plog := Real.log_pos (by exact_mod_cast Abig : (1:ℝ)<A)
    dsimp only [z,q61]
    rw [Nat.add_zero,Real.log_div qlog.ne' (by positivity),Real.log_div plog.ne' (by positivity)]
    rw [L] at bound
    convert bound using 2
    dsimp [F]
    rw [L]
    ring
  have mesh (i : ℕ) (_ : i<n) :
      Real.log (z (i+1))-Real.log (z i)≤Real.log 2/(3*Real.log r) := by
    let x := A+i
    have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by dsimp [x]; omega)
    have x1 : (1:ℝ)<x := by exact_mod_cast (show 1<x by dsimp [x]; omega)
    have xplus : (0:ℝ)<(x+1:ℕ) := by positivity
    have lx := Real.log_pos x1
    have lx' := Real.log_pos (by exact_mod_cast (show 1<x+1 by dsimp [x]; omega) : (1:ℝ)<(x+1:ℕ))
    have lA : 3*Real.log r ≤ Real.log (x:ℝ) := by
      simpa [A,Real.log_pow] using Real.log_le_log (show (0:ℝ)<A by exact_mod_cast Ap)
        (show (A:ℝ)≤x by exact_mod_cast (show A≤x by dsimp [x]; omega))
    have inc : Real.log (x+1:ℕ)≤Real.log x+Real.log 2 := by
      have le : ((x+1:ℕ):ℝ)≤(x:ℝ)*2 := by push_cast; linarith
      simpa [Real.log_mul xp.ne' (by norm_num : (2:ℝ)≠0)] using Real.log_le_log xplus le
    have u := Real.log_le_sub_one_of_pos (div_pos lx' lx)
    rw [Real.log_div lx'.ne' lx.ne'] at u
    change Real.log (Real.log (x+1:ℕ)/(6*Real.log r))-Real.log (Real.log x/(6*Real.log r))≤_
    rw [Real.log_div lx'.ne' (by positivity),Real.log_div lx.ne' (by positivity)]
    calc
      _ ≤ Real.log (x+1:ℕ)/Real.log x-1 := by linarith only [u]
      _ = (Real.log (x+1:ℕ)-Real.log x)/Real.log x := by field_simp
      _ ≤ Real.log 2/Real.log x := (div_le_div_iff_of_pos_right lx).mpr (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity) lA
  have continuous : ContinuousOn q62 (Set.Icc (z 0) (z n)) := by
    rw [Az,Bz]
    intro x hx
    have nz : 3*(1-x)≠0 := by obtain ⟨_,h⟩ := hx; linarith
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun t : ℝ => Real.log (3*(1-t))) x
    fun_prop
  have anti : AntitoneOn q62 (Set.Icc (z 0) (z n)) := by
    rw [Az,Bz]
    intro x hx y hy xy
    exact Real.log_le_log (by obtain ⟨_,h⟩ := hy; linarith) (by linarith)
  have last : q62 (z n)=0 := by rw [Bz]; norm_num [q62]
  have q := q59 F z q62 n (C/(3*Real.log r)) (Real.log 2/(3*Real.log r))
    (by rw [Az]; norm_num) mono f0 density mesh continuous anti (by rw [last])
  have sum_ident (m : ℕ) : (∑ i∈range m,(F (i+1)-F i)*q62 (z (i+1))) =
      ∑ q∈q60 A (A+m),(q:ℝ)⁻¹*q62 (q61 r q) := by
    induction m with
    | zero => simp [q60]
    | succ m ih =>
      rw [sum_range_succ,ih,show A+(m+1)=A+m+1 by omega,q66 _ (by omega)]
      have step := q66 (fun q : ℕ => (q:ℝ)⁻¹) (show A≤A+m by omega)
      change F (m+1)=F m+_ at step
      rw [step]
      split <;> simp_all only [add_sub_cancel_left,sub_self,zero_mul,add_zero,z,Nat.add_assoc]
  rw [sum_ident n,An,last,Az,Bz,sub_zero] at q
  change |q63 r-q65|≤_ at q
  calc
    _ ≤ _ := q
    _ = _ := by ring

theorem q69 :
    Tendsto q63 atTop (𝓝 q65) := by
  obtain ⟨C,_,hC⟩ := q53
  have small : Tendsto (fun r : ℕ => ((C/3+Real.log 2/3)*q62 (1/2))/Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [(Metric.tendsto_nhds.mp small) e he,eventually_ge_atTop 2] with r close hr
  rw [Real.dist_eq]
  rw [Real.dist_eq,sub_zero] at close
  exact ((q68 C hC r (by omega)).trans (le_abs_self _)).trans_lt close

end w7

namespace w7
open Finset Real Filter w5 w6
open scoped Topology

private theorem q70 :
    Tendsto (fun r : ℕ => q50 (r^3) (r^4)) atTop (𝓝 (Real.log (4/3))) := by
  have h := q55 1 1 3 4 (by decide) (by decide) (by decide) (by decide) (by
    filter_upwards [eventually_ge_atTop 1] with r hr
    simp only [one_mul]
    constructor
    · exact Nat.pow_le_pow_right hr (by decide)
    · rw [←pow_mul]
      exact Nat.pow_le_pow_right hr (by decide))
  simpa using h

private theorem q71 {r q : ℕ} (hr : 1<r) (hq : q∈q60 (r^3) (r^4))
    (C : ℝ) (hC : ∀ a : ℕ, ∀ z : ℝ, 1<a → (a:ℝ)≤z → z≤(a:ℝ)^2 →
    |q50 a ⌊z⌋₊-(Real.log (Real.log z)-Real.log (Real.log a))|≤C/Real.log a) :
    |q50 (r^2) (r^6/q)-q62 (q61 r q)|≤C/(2*Real.log r) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have r1 : 1≤(r:ℝ) := by exact_mod_cast (show 1≤r by omega)
  have lr := Real.log_pos (by exact_mod_cast hr : (1:ℝ)<r)
  let a := r^2
  let z : ℝ := (r^6:ℕ)/(q:ℝ)
  have apos : 1<a := Nat.one_lt_pow (by decide) hr
  have low : (a:ℝ)≤z := by
    apply (le_div_iff₀ qp).mpr
    dsimp [a]
    push_cast
    calc
      _ ≤ (r:ℝ)^2*r^4 := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
      _ = _ := by ring
  have high : z≤(a:ℝ)^2 := by
    apply (div_le_iff₀ qp).mpr
    dsimp [a]
    push_cast
    have rq : (r:ℝ)^2≤q := by
      exact_mod_cast (Nat.pow_le_pow_right (show 0<r by omega) (show 2≤3 by decide)).trans lo.le
    calc
      _ = ((r:ℝ)^2)^2*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rq (by positivity)
  have est := hC a z apos low high
  have floor : ⌊z⌋₊=r^6/q := by rw [show z=((r^6:ℕ):ℝ)/q by rfl,Nat.floor_div_natCast,Nat.floor_natCast]
  have loga : Real.log (a:ℝ)=2*Real.log r := by simp [a,Real.log_pow]
  have lz := Real.log_pos (lt_of_lt_of_le (show (1:ℝ)<a by exact_mod_cast apos) low)
  have lzval : Real.log z=6*Real.log r-Real.log q := by
    change Real.log (((r^6:ℕ):ℝ)/q)=_
    rw [Real.log_div (by positivity) qp.ne',Nat.cast_pow,Real.log_pow]
    norm_num
  have eq : Real.log (Real.log z)-Real.log (Real.log a)=q62 (q61 r q) := by
    rw [←Real.log_div lz.ne' (Real.log_pos (by exact_mod_cast apos)).ne',loga,lzval,
      q62,q61]
    congr 1
    field_simp
    ring
  rwa [floor,eq,loga] at est

theorem q72 : Tendsto q64 atTop (𝓝 q65) := by
  obtain ⟨C,hC,uniform⟩ := q57
  have lr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tiny : Tendsto (fun r : ℕ => C/(2*Real.log r)) atTop (𝓝 0) := by
    have t : Tendsto (fun r : ℕ => (C/2)/Real.log r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop lr
    exact t.congr (fun r => by ring)
  have error : Tendsto (fun r : ℕ => q64 r-q63 r) atTop (𝓝 0) := by
    have small := q70.mul tiny
    rw [mul_zero] at small
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [(Metric.tendsto_nhds.mp small) e he,eventually_ge_atTop 2] with r near hr
    rw [Real.dist_eq,sub_zero] at near ⊢
    apply lt_of_le_of_lt _ near
    apply le_trans _ (le_abs_self _)
    rw [q64,q63,←sum_sub_distrib]
    calc
      _ ≤ ∑ q∈q60 (r^3) (r^4), |(q:ℝ)⁻¹*q50 (r^2) (r^6/q)-
        (q:ℝ)⁻¹*q62 (q61 r q)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ q∈q60 (r^3) (r^4),(q:ℝ)⁻¹*(C/(2*Real.log r)) := by
        apply sum_le_sum
        intro q hq
        rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤(q:ℝ)⁻¹ by positivity)]
        exact mul_le_mul_of_nonneg_left (q71 (by omega) hq C uniform) (by positivity)
      _ = _ := (sum_mul ..).symm
  have h := error.add q69
  rw [zero_add] at h
  exact h.congr (fun r => sub_add_cancel ..)

noncomputable def q73 (r : ℕ) : ℝ :=
  let P := q60 (r^2) (r^3)
  ∑ p∈P, ∑ q∈P, if p<q then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0

private theorem q74 (r : ℕ) :
    (q50 (r^2) (r^3))^2=2*q73 r+
      ∑ p∈q60 (r^2) (r^3),((p:ℝ)⁻¹)^2 := by
  let P := q60 (r^2) (r^3)
  have mirror : (∑ p∈P, ∑ q∈P, if q<p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)=q73 r := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    split <;> simp [mul_comm]
  have diag : (∑ p∈P, ∑ q∈P, if q=p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)=
      ∑ p∈P,((p:ℝ)⁻¹)^2 := by
    apply sum_congr rfl
    intro p hp
    simp [hp,pow_two]
  calc
    _ = ∑ p∈P, ∑ q∈P,(p:ℝ)⁻¹*(q:ℝ)⁻¹ := by
      rw [pow_two]
      change (∑ p∈P,(p:ℝ)⁻¹)*(∑ q∈P,(q:ℝ)⁻¹)=_
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
    _ = (q73 r + (∑ p∈P, ∑ q∈P, if q<p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)) +
        (∑ p∈P, ∑ q∈P, if q=p then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0) := by
      unfold q73
      change _=(∑ p∈P, ∑ q∈P, if p<q then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)+_+_
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro q _
      rcases lt_trichotomy p q with h | h | h
      · simp [h,show ¬q<p by omega,show ¬q=p by omega]
      · simp [h]
      · simp [h,show ¬p<q by omega,show ¬q=p by omega]
    _ = _ := by rw [mirror,diag]; ring

theorem q75 :
    Tendsto q73 atTop (𝓝 (Real.log (3/2)^2/2)) := by
  have recip : Tendsto (fun r : ℕ => q50 (r^2) (r^3)) atTop (𝓝 (Real.log (3/2))) := by
    have h := q55 1 1 2 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 1] with r hr
      simp only [one_mul]
      constructor
      · exact Nat.pow_le_pow_right hr (by decide)
      · rw [←pow_mul]; exact Nat.pow_le_pow_right hr (by decide))
    simpa using h
  have sq_grow : Tendsto (fun r : ℕ => (r:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  have invlim : Tendsto (fun r : ℕ => ((r:ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sq_grow
  have small := invlim.mul recip
  rw [zero_mul] at small
  have diag : Tendsto (fun r : ℕ => ∑ p∈q60 (r^2) (r^3),((p:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun r => sum_nonneg (fun _ _ => sq_nonneg _))) _ small
    filter_upwards [eventually_ge_atTop 1] with r hr
    change _≤((r:ℝ)^2)⁻¹*(∑ p∈q60 (r^2) (r^3),(p:ℝ)⁻¹)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have order := (mem_Ioc.mp (mem_filter.mp hp).1).1
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity : (0:ℝ)<r^2) (by exact_mod_cast order.le))
      (by positivity)
  have h := ((recip.pow 2).sub diag).div_const 2
  rw [sub_zero] at h
  apply h.congr
  intro r
  have eq := q74 r
  linarith

end w7

namespace w7
open Finset Real Filter w5
open scoped Topology

def q76 (r : ℕ) : Finset (ℕ × ℕ) :=
  let P := q60 (r^2) (r^4)
  (P.product P).filter (fun x => x.1<x.2 ∧ x.1*x.2≤r^6)

noncomputable def q77 (r q : ℕ) : ℝ := if q≤r^3 then 1/4 else 1/2
noncomputable def q78 (p q : ℕ) : ℝ := (p:ℝ)⁻¹*(q:ℝ)⁻¹
noncomputable def q79 (r : ℕ) : ℝ :=
  ∑ x∈q76 r, q77 r x.2*q78 x.1 x.2

private theorem q80 (P Q : Finset ℕ) (test : ℕ→ℕ→Prop) [DecidableRel test]
    (f : ℕ→ℕ→ℝ) :
    (∑ x∈(P.product Q).filter (fun x => test x.1 x.2),f x.1 x.2) =
      ∑ q∈Q, ∑ p∈P.filter (fun p => test p q), f p q := by
  rw [sum_filter]
  calc
    _ = ∑ q∈Q, ∑ p∈P, if test p q then f p q else 0 :=
      Finset.sum_product_right' P Q (fun p q => if test p q then f p q else 0)
    _ = _ := by
      apply sum_congr rfl
      intro q _
      rw [sum_filter]

theorem q81 {r : ℕ} (hr : 0<r) :
    q79 r=q73 r/4+q64 r/2 := by
  let L := q60 (r^2) (r^3)
  let H := q60 (r^3) (r^4)
  let P := q60 (r^2) (r^4)
  let row (q : ℕ) := P.filter (fun p =>p<q ∧ p*q≤r^6)
  have r23 : r^2≤r^3 := Nat.pow_le_pow_right hr (by decide)
  have r34 : r^3≤r^4 := Nat.pow_le_pow_right hr (by decide)
  have total : P=L∪H := by dsimp [P,L,H,q60]; rw [←filter_union,Ioc_union_Ioc_eq_Ioc r23 r34]
  have disj : Disjoint L H := Disjoint.mono (filter_subset ..) (filter_subset ..) (Ioc_disjoint_Ioc_of_le le_rfl)
  have lo {q : ℕ} (hq : q∈L) : row q=L.filter (fun p => p<q) := by
    obtain ⟨_,bound⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨inP,lt,_⟩ := mem_filter.mp hp
      obtain ⟨interval,prime⟩ := mem_filter.mp inP
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp interval).1,
        lt.le.trans bound⟩,prime⟩,lt⟩
    · intro hp
      obtain ⟨inL,lt⟩ := mem_filter.mp hp
      obtain ⟨iv,prime⟩ := mem_filter.mp inL
      obtain ⟨left,right⟩ := mem_Ioc.mp iv
      have prod : p*q≤r^6 := by
        calc _ ≤ r^3*r^3 := Nat.mul_le_mul right bound
             _ = _ := by ring
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,right.trans r34⟩,prime⟩,lt,prod⟩
  have hi {q : ℕ} (hq : q∈H) : row q=q60 (r^2) (r^6/q) := by
    obtain ⟨edge,_⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    have qp : 0<q := by omega
    have ceiling : r^6/q≤r^3 := by
      apply Nat.div_le_of_le_mul
      calc r^6 = q*0+r^3*r^3 := by ring
           _ ≤ q*r^3 := by simpa using Nat.mul_le_mul_right (r^3) edge.le
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨inP,_,prod⟩ := mem_filter.mp hp
      obtain ⟨iv,prime⟩ := mem_filter.mp inP
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp iv).1,(Nat.le_div_iff_mul_le qp).mpr prod⟩,prime⟩
    · intro hp
      obtain ⟨iv,prime⟩ := mem_filter.mp hp
      obtain ⟨left,right⟩ := mem_Ioc.mp iv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,(right.trans ceiling).trans r34⟩,prime⟩,
        (right.trans ceiling).trans_lt edge,(Nat.le_div_iff_mul_le qp).mp right⟩
  have rows : q79 r = ∑ q∈P,∑ p∈row q,q77 r q*q78 p q :=
    q80 P P (fun p q => p<q ∧ p*q≤r^6) (fun p q => q77 r q*q78 p q)
  rw [rows,total,sum_union disj]
  congr 1
  · change _=(∑ p∈L,∑ q∈L,if p<q then (p:ℝ)⁻¹*(q:ℝ)⁻¹ else 0)/4
    rw [sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro q hq
    rw [lo hq,sum_filter,Finset.sum_div]
    apply sum_congr rfl
    intro p _
    have edge := (mem_Ioc.mp (mem_filter.mp hq).1).2
    by_cases lt : p<q
    · simp [lt,q77,edge,q78]
      ring
    · simp [lt]
  · change _=(∑ q∈H,(q:ℝ)⁻¹*q50 (r^2) (r^6/q))/2
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro q hq
    have edge := (mem_Ioc.mp (mem_filter.mp hq).1).1
    rw [hi hq]
    change _= ((q:ℝ)⁻¹*∑ p∈q60 (r^2) (r^6/q),(p:ℝ)⁻¹)/2
    rw [mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro p _
    simp [q77,Nat.not_le.mpr edge,q78]
    ring

theorem q82 :
    Tendsto q79 atTop (𝓝 (Real.log (3/2)^2/8+q65/2)) := by
  have h := (q75.div_const 4).add (q72.div_const 2)
  rw [show Real.log (3/2)^2/2/4=Real.log (3/2)^2/8 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (q81 hr).symm

end w7

namespace w7
open Finset Real Filter w4 w3 w5
open scoped Topology

noncomputable def q83 (a b : ℕ) : ℝ := (b:ℝ)-a
private noncomputable def q84 (a b : ℕ) (x : ℕ×ℕ) : ℝ :=
  if x∈q20 a b then q34 b x.2*q32 a b x.1 x.2 else 0
private noncomputable def q85 (r : ℕ) (x : ℕ×ℕ) : ℝ :=
  if x∈q76 r then q77 r x.2*q78 x.1 x.2 else 0
def q86 (r : ℕ) := q60 (r^2) (64*r^4)
def box (r : ℕ) := (q86 r).product (q86 r)
private noncomputable def q87 (r : ℕ) (x : ℕ×ℕ) : ℝ :=
  (if x.1≤8*r^2 then q78 x.1 x.2 else 0) +
  (if r^3<x.2 ∧ x.2≤16*r^3 then q78 x.1 x.2 else 0)

private theorem q88 (r q : ℕ) : 0≤q77 r q ∧ q77 r q≤1 := by
  unfold q77
  split <;> norm_num

private theorem q89 {a b p q : ℕ} (ha : a≤b) (hp : 0<p) (hq : 0<q) :
    0≤q32 a b p q ∧ q32 a b p q≤q83 a b*q78 p q := by
  refine ⟨le_max_left _ _,?_⟩
  have span : 0≤q83 a b := sub_nonneg.mpr (by exact_mod_cast ha)
  have d : ((b:ℝ)/(p*q:ℕ)-(a:ℝ)/(p*q:ℕ))=q83 a b*q78 p q := by
    dsimp [q78,q83]
    push_cast
    ring
  apply max_le (mul_nonneg span (by dsimp [q78]; positivity))
  exact (sub_le_sub_right (min_le_left _ _) _).trans d.le

private theorem q90 {a b p q : ℕ} (ha : a≤b) (hp : 0<p) (hq : 0<q)
    (cube : 2*b≤p^3) : q32 a b p q=q83 a b*q78 p q := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have qq : (0:ℝ)<q := by exact_mod_cast hq
  have minbound : (b:ℝ)/(p*q:ℕ)≤((p^2:ℕ):ℝ)/(2*q:ℕ) := by
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have cast : 2*(b:ℝ)≤(p:ℝ)^3 := by exact_mod_cast cube
    nlinarith only [mul_le_mul_of_nonneg_right cast qq.le]
  unfold q32
  rw [min_eq_left minbound,max_eq_right]
  · dsimp [q83,q78]; push_cast; ring
  · exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast ha))

private theorem q91 {r : ℕ} {x : ℕ×ℕ} (h : x∈q76 r) :
    r^2<x.1 ∧ x.1<x.2 ∧ x.1*x.2≤r^6 ∧ x.1.Prime ∧ x.2.Prime ∧ x.2≤r^4 := by
  obtain ⟨both,order,prod⟩ := mem_filter.mp h
  obtain ⟨p,q⟩ := mem_product.mp both
  obtain ⟨pi,prime⟩ := mem_filter.mp p
  obtain ⟨qi,qprime⟩ := mem_filter.mp q
  exact ⟨(mem_Ioc.mp pi).1,order,prod,prime,qprime,(mem_Ioc.mp qi).2⟩

private theorem q92 {r : ℕ} {x : ℕ×ℕ} (hr : 0<r) (hp : r^2<x.1)
    (pq : x.1<x.2) (prod : x.1*x.2≤r^6) (pprime : x.1.Prime) (qprime : x.2.Prime) :
    x∈q76 r := by
  have bound : x.2≤r^4 := by
    apply (Nat.mul_le_mul_left_iff (pow_pos hr 2)).mp
    calc
      _ ≤ x.1*x.2 := Nat.mul_le_mul_right _ hp.le
      _ ≤ r^6 := prod
      _ = r^2*r^4 := by ring
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,pq.le.trans bound⟩,pprime⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.trans pq,bound⟩,qprime⟩⟩,pq,prod⟩

private theorem q93 {a b : ℕ} {x : ℕ×ℕ} (h : x∈q20 a b) :
    2*a<x.1^3 ∧ x.1*x.2<b ∧ x.1<x.2 ∧ x.1.Prime ∧ x.2.Prime := by
  obtain ⟨pair,cube,prod⟩ := mem_filter.mp h
  obtain ⟨both,order⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp both
  exact ⟨cube,prod,order,(mem_filter.mp hp).2.1,(mem_filter.mp hq).2.1⟩

private theorem q94 {a b : ℕ} {x : ℕ×ℕ} (pbig : 34<x.1) (cube : 2*a<x.1^3)
    (pq : x.1<x.2) (prod : x.1*x.2<b) (pprime : x.1.Prime) (qprime : x.2.Prime) :
    x∈q20 a b := by
  have qlt : x.2<b := (Nat.le_mul_of_pos_left x.2 pprime.pos).trans_lt prod
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (pq.trans qlt),pprime,pbig⟩,mem_filter.mpr ⟨mem_range.mpr qlt,qprime,pbig.trans pq⟩⟩,pq⟩,cube,prod⟩

private theorem q95 {r : ℕ} {x : ℕ×ℕ} (bottom : r^2<x.1) (order : x.1<x.2)
    (top : x.2≤64*r^4) (pprime : x.1.Prime) (qprime : x.2.Prime) :
    x∈box r :=
  mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨bottom,order.le.trans top⟩,pprime⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨bottom.trans order,top⟩,qprime⟩⟩

private theorem q96 {r a b : ℕ} (hr : 0<r) (bot : r^6≤2*a) (top : b≤64*r^6) :
    q20 a b⊆box r ∧ q76 r⊆box r ∧ q76 (2*r)⊆box r := by
  constructor
  · intro x hx
    obtain ⟨cube,prod,order,pprime,qprime⟩ := q93 hx
    have big : r^2<x.1 := by
      by_contra! h
      have small := Nat.pow_le_pow_left h 3
      rw [←pow_mul] at small
      change x.1^3≤r^6 at small
      omega
    apply q95 big order _ pprime qprime
    apply (Nat.mul_le_mul_left_iff (pow_pos hr 2)).mp
    calc
      _ ≤ x.1*x.2 := Nat.mul_le_mul_right _ big.le
      _ ≤ 64*r^6 := prod.le.trans top
      _ = _ := by ring
  constructor
  · intro x hx
    obtain ⟨lo,order,_,pp,qp,hi⟩ := q91 hx
    exact q95 lo order (by omega) pp qp
  · intro x hx
    obtain ⟨lo,order,_,pp,qp,hi⟩ := q91 hx
    apply q95 _ order _ pp qp <;> nlinarith only [lo,hi,Nat.zero_le (r^2),Nat.zero_le (r^4)]

private theorem q97 {a b r : ℕ} (sub : q20 a b⊆box r) :
    (∑ x∈box r, q84 a b x)=q36 a b := by
  dsimp [q84]
  rw [←sum_filter]
  change _=∑ x∈q20 a b, _
  congr 1
  exact filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr sub)

private theorem q98 {s r : ℕ} (sub : q76 s⊆box r) :
    (∑ x∈box r,q85 s x)=q79 s := by
  dsimp [q85]
  rw [←sum_filter]
  change _=∑ x∈q76 s, _
  congr 1
  exact filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr sub)

private theorem pointwise {a b r : ℕ} (hr : 16≤r) (hab : a<b) (lower : r^6<b)
    (top : b≤64*r^6) (square : r^6<2*b) {x : ℕ×ℕ} (hx : x∈box r) :
    q83 a b*q85 r x ≤ q84 a b x+q83 a b*q87 r x ∧
    q84 a b x ≤ q83 a b*q85 (2*r) x+q83 a b*q87 r x := by
  obtain ⟨xp,xq⟩ := mem_product.mp hx
  have pp := (mem_filter.mp xp).2
  have qp := (mem_filter.mp xq).2
  have span : 0≤q83 a b := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have two : 0≤q78 x.1 x.2 := by dsimp [q78]; positivity
  have actual_bounds : 0≤q84 a b x ∧ q84 a b x≤q83 a b*q78 x.1 x.2 := by
    obtain ⟨ln,le⟩ := q89 hab.le pp.pos qp.pos
    have w : 0≤q34 b x.2 ∧ q34 b x.2≤1 := by unfold q34; split <;> norm_num
    unfold q84
    split
    · exact ⟨mul_nonneg w.1 ln,(mul_le_of_le_one_left ln w.2).trans le⟩
    · exact ⟨le_rfl,mul_nonneg span two⟩
  have model_bounds (s : ℕ) : 0 ≤ q85 s x ∧ q85 s x ≤ q78 x.1 x.2 := by
    unfold q85
    split
    · exact ⟨mul_nonneg (q88 ..).1 two,mul_le_of_le_one_left two (q88 ..).2⟩
    · exact ⟨le_rfl,two⟩
  have edgecase (h : q78 x.1 x.2≤q87 r x) :
      q83 a b*q85 r x ≤ q84 a b x+q83 a b*q87 r x ∧
      q84 a b x ≤ q83 a b*q85 (2*r) x+q83 a b*q87 r x := by
    have m := mul_le_mul_of_nonneg_left ((model_bounds r).2.trans h) span
    have a := actual_bounds.2.trans (mul_le_mul_of_nonneg_left h span)
    exact And.intro (m.trans (le_add_of_nonneg_left actual_bounds.1))
      (a.trans (le_add_of_nonneg_left (mul_nonneg span (model_bounds (2*r)).1)))
  by_cases tiny : x.1≤8*r^2
  · apply edgecase
    unfold q87
    rw [if_pos tiny]
    split <;> linarith
  by_cases mid : r^3<x.2 ∧ x.2≤16*r^3
  · apply edgecase
    simp [q87,tiny,mid]
  have zero : q87 r x=0 := by simp [q87,tiny,mid]
  rw [zero,mul_zero,add_zero,add_zero]
  have cube : 2*b≤x.1^3 := by
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_of_not_ge tiny) 3)
    nlinarith only [top,Nat.zero_le (r^6)]
  have weights : q34 b x.2=q77 r x.2 ∧ q34 b x.2=q77 (2*r) x.2 := by
    by_cases low : x.2≤r^3
    · have qq : x.2^2<2*b := by
        apply lt_of_le_of_lt (Nat.pow_le_pow_left low 2)
        simpa [←pow_mul] using square
      have other : x.2≤(2*r)^3 := by nlinarith only [low,Nat.zero_le (r^3)]
      simp [q77,q34,low,other,qq]
    · have high : 16*r^3<x.2 := by omega
      have qq : 2*b≤x.2^2 := by
        apply le_trans _ (Nat.pow_le_pow_left high.le 2)
        nlinarith only [top,Nat.zero_le (r^6)]
      have other : ¬x.2≤(2*r)^3 := by nlinarith only [high,Nat.zero_le (r^3)]
      simp [q77,q34,low,other,Nat.not_lt.mpr qq]
  have length := q90 hab.le pp.pos qp.pos cube
  constructor
  · by_cases h : x∈q76 r
    · obtain ⟨_,order,prod,pr,qr,_⟩ := q91 h
      have big : 34<x.1 := by nlinarith only [hr,tiny]
      have yes := q94 big (lt_of_lt_of_le (by omega : 2*a<2*b) cube) order (prod.trans_lt lower) pr qr
      rw [q84,if_pos yes,q85,if_pos h,weights.1,length]
      exact le_of_eq (by ring)
    · simpa [q85,h] using actual_bounds.1
  · by_cases yes : x∈q20 a b
    · obtain ⟨_,prod,order,pr,qr⟩ := q93 yes
      have big : (2*r)^2<x.1 := by nlinarith only [tiny,Nat.zero_le (r^2)]
      have prod' : x.1*x.2≤(2*r)^6 := by nlinarith only [prod,top]
      have h := q92 (r:=2*r) (by omega) big order prod' pr qr
      rw [q84,if_pos yes,q85,if_pos h,weights.2,length]
      exact le_of_eq (by ring)
    · simpa [q84,yes] using mul_nonneg span (model_bounds (2*r)).1

noncomputable def q99 (r : ℕ) := ∑ x∈box r,q87 r x

private theorem q100 (P Q : Finset ℕ) :
    (∑ x∈P.product Q,q78 x.1 x.2)=(∑ p∈P,(p:ℝ)⁻¹)*(∑ q∈Q,(q:ℝ)⁻¹) := by
  calc
    _ = ∑ p∈P, ∑ q∈Q,(p:ℝ)⁻¹*(q:ℝ)⁻¹ := Finset.sum_product' P Q _
    _ = _ := by simp_rw [←mul_sum]; rw [←sum_mul]

theorem q101 {r : ℕ} (hr : 0<r) :
    q99 r = (q50 (r^2) (8*r^2)+q50 (r^3) (16*r^3))*
      q50 (r^2) (64*r^4) := by
  have cmp := Nat.pow_le_pow_right hr (show 2≤3 by decide)
  have cmp' := Nat.pow_le_pow_right hr (show 3≤4 by decide)
  let P := q86 r
  let L := q60 (r^2) (8*r^2)
  let H := q60 (r^3) (16*r^3)
  have small {p : ℕ} : p∈P ∧ p≤8*r^2 ↔ p∈L := by
    constructor
    · rintro ⟨h,upper⟩
      obtain ⟨iv,prime⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp iv).1,upper⟩,prime⟩
    · intro h
      obtain ⟨iv,prime⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,by omega⟩,prime⟩,hi⟩
  have middle {q : ℕ} : q∈P ∧ (r^3<q ∧ q≤16*r^3) ↔ q∈H := by
    constructor
    · rintro ⟨h,lo,hi⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨iv,prime⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨cmp.trans_lt lo,by omega⟩,prime⟩,lo,hi⟩
  have left : (box r).filter (fun x => x.1≤8*r^2)=L.product P := by
    apply Finset.ext
    intro x
    change ((x∈(P.product P).filter _) ↔ _)
    constructor
    · intro hit
      obtain ⟨both,lo⟩ := mem_filter.mp hit
      obtain ⟨p,q⟩ := mem_product.mp both
      exact mem_product.mpr ⟨small.mp ⟨p,lo⟩,q⟩
    · intro hit
      obtain ⟨l,q⟩ := mem_product.mp hit
      obtain ⟨p,lo⟩ := small.mpr l
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p,q⟩,lo⟩
  have right : (box r).filter (fun x => r^3<x.2 ∧ x.2≤16*r^3)=P.product H := by
    apply Finset.ext
    intro x
    change ((x∈(P.product P).filter _) ↔ _)
    constructor
    · intro hit
      obtain ⟨both,lo⟩ := mem_filter.mp hit
      obtain ⟨p,q⟩ := mem_product.mp both
      exact mem_product.mpr ⟨p,middle.mp ⟨q,lo⟩⟩
    · intro hit
      obtain ⟨p,h⟩ := mem_product.mp hit
      obtain ⟨q,lo⟩ := middle.mpr h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p,q⟩,lo⟩
  rw [q99]
  unfold q87
  rw [sum_add_distrib,←sum_filter,←sum_filter,left,right,q100,q100]
  change (q50 (r^2) (8*r^2))*q50 (r^2) (64*r^4)+
    q50 (r^2) (64*r^4)*q50 (r^3) (16*r^3)=_
  ring

theorem q102 : Tendsto q99 atTop (𝓝 0) := by
  have one := w6.q56.2.1
  have two := w6.q56.2.2
  have wideA : Tendsto (fun r : ℕ => q50 (r^2) (r^3)) atTop (𝓝 (Real.log (3/2))) := by
    have h := w6.q55 1 1 2 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 1] with r hr
      simp only [one_mul]
      exact ⟨Nat.pow_le_pow_right hr (by decide),by rw [←pow_mul]; exact Nat.pow_le_pow_right hr (by decide)⟩)
    simpa using h
  have wideB : Tendsto (fun r : ℕ => q50 (r^3) (64*r^4)) atTop (𝓝 (Real.log (4/3))) := by
    have h := w6.q55 1 64 3 4 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · have cmp := Nat.pow_le_pow_right (show 0<r by omega) (show 3≤4 by decide)
        omega
      · have b : 64≤r^2 := by nlinarith
        calc
          64*r^4 ≤ r^2*r^4 := Nat.mul_le_mul_right _ b
          _ = _ := by ring)
    simpa using h
  have result := (one.add two).mul (wideA.add wideB)
  rw [zero_add,zero_mul] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [q101 hr]
  congr 1
  change _ = ∑ p∈q60 (r^2) (64*r^4),(p:ℝ)⁻¹
  have cmp := Nat.pow_le_pow_right hr (show 2≤3 by decide)
  have cmp' := Nat.pow_le_pow_right hr (show 3≤4 by decide)
  have split := Ioc_union_Ioc_eq_Ioc cmp (show r^3≤64*r^4 by omega)
  simp only [q60,q50]
  rw [←split,filter_union,sum_union]
  exact Disjoint.mono (filter_subset ..) (filter_subset ..) (Ioc_disjoint_Ioc_of_le le_rfl)

theorem q103 {a b r : ℕ} (hr : 16≤r) (hab : a<b) (lower : r^6<b)
    (bot : r^6≤2*a) (top : b≤64*r^6) :
    q83 a b*(q79 r-q99 r) ≤ q36 a b ∧
    q36 a b ≤ q83 a b*(q79 (2*r)+q99 r) := by
  have sq : r^6<2*b := by omega
  obtain ⟨S,R,T⟩ := q96 (by omega : 0<r) bot top
  have lo := sum_le_sum (s:=box r)
    (fun x hx => (pointwise hr hab lower top sq hx).1)
  have hi := sum_le_sum (s:=box r)
    (fun x hx => (pointwise hr hab lower top sq hx).2)
  rw [←mul_sum,sum_add_distrib,←mul_sum,q98 R,q97 S] at lo
  rw [sum_add_distrib,←mul_sum,←mul_sum,q98 T,q97 S] at hi
  change _ ≤ _+q83 a b*q99 r at lo hi
  constructor <;> linarith

end w7

namespace w7
open Filter w4
open scoped Topology

/-- The complete geometric prime-pair limit, including the clipped cube
threshold, the dyadic shift, and the change of weight across the square q158. -/
theorem q104 :
    Tendsto (fun k : ℕ => q36 (2^k-17) (2*2^k)/(2:ℝ)^k) atTop
      (𝓝 (Real.log (3/2)^2/8 + (∫ v in (1/2:ℝ)..(2/3:ℝ),Real.log (3*(1-v))/v)/2)) := by
  let n (k : ℕ) := (2:ℕ)^k
  let a (k : ℕ) := n k-17
  let b (k : ℕ) := 2*n k
  let r (k : ℕ) := (2:ℕ)^(k/6)
  let v := Real.log (3/2)^2/8 + q65/2
  have growN : Tendsto n atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have div_grows : Tendsto (fun k : ℕ => k/6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (t*6)] with k hk
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hk
  have growR : Tendsto r atTop atTop := growN.comp div_grows
  have growS : Tendsto (fun k => 2*r k) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega) growR
  have denom : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ratio : Tendsto (fun k : ℕ => q83 (a k) (b k)/(2:ℝ)^k) atTop (𝓝 1) := by
    have tiny : Tendsto (fun k : ℕ => 17/(2:ℝ)^k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop denom
    apply (show Tendsto (fun k : ℕ => 1+17/(2:ℝ)^k) atTop (𝓝 1)
      by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add tiny).congr'
    filter_upwards [growN.eventually (eventually_ge_atTop 17)] with k hk
    dsimp only [q83,a,b]
    rw [Nat.cast_sub hk]
    simp only [n,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
    field_simp
    ring
  have lo := ratio.mul ((q82.comp growR).sub (q102.comp growR))
  have hi := ratio.mul ((q82.comp growS).add (q102.comp growR))
  rw [sub_zero,one_mul] at lo
  rw [add_zero,one_mul] at hi
  change Tendsto (fun k : ℕ => q36 (a k) (b k)/(2:ℝ)^k) atTop (𝓝 v)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [growN.eventually (eventually_ge_atTop 34),growR.eventually (eventually_ge_atTop 16)]
      with k hn hr
    have split : n k=(r k)^6*2^(k%6) := by
      dsimp [n,r]
      rw [←pow_mul,←pow_add,Nat.mul_comm (k/6) 6,Nat.div_add_mod]
    have lower : (r k)^6≤n k := by rw [split]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have upper : n k≤32*(r k)^6 := by
      rw [split,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show k%6≤5 by omega))
    have small : a k<b k := by dsimp [a,b]; omega
    have lt : (r k)^6<b k := by dsimp [b]; omega
    have bot : (r k)^6≤2*a k := by dsimp [a]; omega
    have top : b k≤64*(r k)^6 := by dsimp [b]; omega
    obtain ⟨lo',hi'⟩ := q103 hr small lt bot top
    have pos : 0<(2:ℝ)^k := by positivity
  · calc
      _ = (q83 (a k) (b k)*(q79 (r k)-q99 (r k)))/(2:ℝ)^k := by
        change (q83 (a k) (b k)/(2:ℝ)^k)*(q79 (r k)-q99 (r k))=_
        ring
      _ ≤ _ := (div_le_div_iff_of_pos_right pos).mpr lo'
  · calc
      _ ≤ (q83 (a k) (b k)*(q79 (2*r k)+q99 (r k)))/(2:ℝ)^k :=
        (div_le_div_iff_of_pos_right pos).mpr hi'
      _ = _ := by
        change _=(q83 (a k) (b k)/(2:ℝ)^k)*(q79 (2*r k)+q99 (r k))
        ring

end w7

namespace w8

private def q105 (rows cols : List Nat) :=
  rows.flatMap (fun i => cols.map (fun j => (i,j)))

private theorem q106 (rows cols : List Nat) :
    (q105 rows cols).length = rows.length*cols.length := by
  induction rows with
  | nil => simp [q105]
  | cons a rows ih =>
    change ((cols.map (fun j => (a,j))) ++ q105 rows cols).length = (rows.length+1)*cols.length
    simp [ih,Nat.add_mul,Nat.add_comm]

private def q107 (p h x : Nat) := (h*x/p,h*x%p)

private theorem q108 (p h a b : Nat) (hh : 0<h)
    (eq : q107 p h a = q107 p h b) : a=b := by
  have q := congrArg Prod.fst eq
  have r := congrArg Prod.snd eq
  change h*a/p=h*b/p at q
  change h*a%p=h*b%p at r
  have base := Nat.div_add_mod (h*a) p
  rw [q,r,Nat.div_add_mod] at base
  exact Nat.eq_of_mul_eq_mul_left hh base.symm

/-- The number of integers with a near-integral rotation is bounded by counting
the quotient strips and the two endpoint intervals of admissible remainders.
This bound does not assume that the values being counted are primes. -/
theorem q109 (p h X w : Nat) (hp : 0<p) (hh : 0<h) :
    ((List.range X).filter (fun x => decide (h*x%p≤w ∨ p≤h*x%p+w))).length ≤
      (h*X/p+1)*(2*(w+1)) := by
  let good := (List.range X).filter (fun x => decide (h*x%p≤w ∨ p≤h*x%p+w))
  let cols := List.range (w+1) ++ List.range' (p-w) (w+1)
  let box := q105 (List.range (h*X/p+1)) cols
  have unique : (good.map (q107 p h)).Nodup := by
    apply List.pairwise_map.mpr
    have nodup : good.Nodup := (List.nodup_range (n:=X)).filter _
    exact nodup.imp (fun ab eq => ab (q108 p h _ _ hh eq))
  have subset : good.map (q107 p h) ⊆ box := by
    intro pair member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    obtain ⟨xin, condition⟩ := List.mem_filter.mp hx
    have lt := List.mem_range.mp xin
    have xu := Nat.div_le_div_right (c:=p) (Nat.mul_le_mul_left h (Nat.le_of_lt lt))
    have residue := Nat.mod_lt (h*x) hp
    have inCols : h*x%p ∈ cols := by
      apply List.mem_append.mpr
      rcases of_decide_eq_true condition with low | high
      · exact Or.inl (List.mem_range.mpr (by omega))
      · apply Or.inr
        rw [List.mem_range'_1]
        omega
    apply List.mem_flatMap.mpr
    exact ⟨h*x/p, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨h*x%p,inCols,rfl⟩⟩
  have count := unique.length_le_of_subset subset
  have dim : box.length = (h*X/p+1)*(2*(w+1)) := by
    simp only [box, q106, List.length_range, cols, List.length_append, List.length_range']
    congr 1
    omega
  rw [dim,List.length_map] at count
  exact count

end w8

namespace w9
open Finset

def q110 (s L p q : ℕ) :=
  ((range L).filter (fun i => 2*(((s+i)*q)%p) < p)).card

private theorem q111 (r p q d : ℕ) (hp : 0 < p) (hd : 0 < d) :
    (d*(r*q)/p)%d = (d*((r*q)%p))/p := by
  have decomp := Nat.div_add_mod (r*q) p
  have small : d*((r*q)%p)/p < d := (Nat.div_lt_iff_lt_mul hp).mpr
    ((Nat.mul_lt_mul_left hd).mpr (Nat.mod_lt _ hp))
  have repr : d*(r*q) = d*(r*q/p)*p + d*((r*q)%p) := by
    calc
      _ = d*(p*((r*q)/p)+(r*q)%p) := congrArg (d*·) decomp.symm
      _ = _ := by ring
  rw [repr,Nat.mul_comm (d*(r*q/p)) p,Nat.mul_add_div hp,Nat.mul_comm d (r*q/p),Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt small]

private theorem q112 {p q d a s i : ℕ} (hp : 0 < p) (hi : i ≤ d)
    (close : d * Nat.dist (d*q) (a*p) ≤ p) :
    let j := d*((s+i)*q)/p
    let l := d*(s*q)/p+i*a
    j ≤ l+1 ∧ l ≤ j+1 := by
  have scaled := (Nat.mul_le_mul_right (Nat.dist (d*q) (a*p)) hi).trans close
  rw [←Nat.dist_mul_left] at scaled
  have asym : i*(d*q) ≤ i*(a*p)+p ∧ i*(a*p) ≤ i*(d*q)+p := by
    unfold Nat.dist at scaled
    omega
  let B := d*(s*q)
  have realnum : d*((s+i)*q)=B+i*(d*q) := by dsimp [B]; ring
  have ideal : (B+i*(a*p))/p=B/p+i*a := by
    rw [←Nat.mul_assoc,Nat.add_mul_div_right _ _ hp]
  change d*((s+i)*q)/p ≤ B/p+i*a+1 ∧ B/p+i*a ≤ d*((s+i)*q)/p+1
  rw [realnum,←ideal]
  constructor
  · have h : B+i*(d*q) ≤ (B+i*(a*p))+p := by omega
    simpa only [Nat.add_div_right _ hp] using Nat.div_le_div_right (c:=p) h
  · have h : B+i*(a*p) ≤ (B+i*(d*q))+p := by omega
    simpa only [Nat.add_div_right _ hp] using Nat.div_le_div_right (c:=p) h

private theorem q113 {j l d : ℕ} (hd : 0 < d) (jl : j ≤ l+1) (lj : l ≤ j+1)
    (safelo : 1 ≤ l%d) (safehi : l%d+1 < d) :
    j%d ≤ l%d+1 ∧ l%d ≤ j%d+1 := by
  have dl := Nat.div_add_mod l d
  have lower : l/d ≤ j/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  have upper : j/d < l/d+1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (l/d) d]; omega)
  have identical : j/d=l/d := by omega
  have dj := Nat.div_add_mod j d
  rw [identical] at dj
  omega

private theorem q114 {d a w : ℕ} (cop : d.Coprime a) {i j : ℕ} (hi : i < d) (hj : j < d)
    (h : (w+i*a)%d=(w+j*a)%d) : i=j := by
  have m : i*a ≡ j*a [MOD d] := Nat.ModEq.add_left_cancel' w h
  have result := Nat.ModEq.cancel_right_of_coprime cop m
  change i%d=j%d at result
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at result

/-- A reduced Dirichlet approximant whose drift across one q177 period is at
most one grid cell gives an absolute, translation-independent q137 error. -/
theorem q115 {s p q d a : ℕ} (hp : 0 < p) (hd : 0 < d) (cop : d.Coprime a)
    (close : d*Nat.dist (d*q) (a*p) ≤ p) :
    2*q110 s d p q ≤ d+10 ∧ d ≤ 2*q110 s d p q+11 := by
  let good := (range d).filter (fun i => 2*(((s+i)*q)%p) < p)
  let bad := (range d).filter (fun i => ¬2*(((s+i)*q)%p) < p)
  let w := d*(s*q)/p
  let tag i := (w+i*a)%d
  let lows := range (d/2+3) ∪ Ico (d-2) d
  let highs := Ico (d/2-3) d ∪ range 2
  have total : good.card+bad.card=d := by
    rw [←card_range (n:=d)]
    exact card_filter_add_card_filter_not ..
  have pass : good.card ≤ lows.card := by
    apply card_le_card_of_injOn tag
    · intro i hit
      obtain ⟨hi,test⟩ := mem_filter.mp hit
      let j := d*((s+i)*q)/p
      let l := w+i*a
      have grid := q112 (s:=s) hp (mem_range.mp hi).le close
      change j ≤ l+1 ∧ l ≤ j+1 at grid
      have val : j%d=d*(((s+i)*q)%p)/p := q111 _ _ _ _ hp hd
      have did : 2*(j%d) < d := by
        have rounded := Nat.div_mul_le_self (d*(((s+i)*q)%p)) p
        have prod := (Nat.mul_lt_mul_left hd).mpr test
        rw [val]
        apply (Nat.mul_lt_mul_right hp).mp
        nlinarith only [rounded,prod]
      have lm := Nat.mod_lt l hd
      change l%d∈lows
      apply mem_union.mpr
      by_cases low : l%d < 1
      · exact Or.inl (mem_range.mpr (by omega))
      by_cases high : d ≤ l%d+1
      · exact Or.inr (mem_Ico.mpr ⟨by omega,lm⟩)
      have near := q113 hd grid.1 grid.2 (by omega) (by omega)
      exact Or.inl (mem_range.mpr (by omega))
    · intro i hi j hj eq
      exact q114 cop (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) eq
  have fail : bad.card ≤ highs.card := by
    apply card_le_card_of_injOn tag
    · intro i hit
      obtain ⟨hi,test⟩ := mem_filter.mp hit
      let j := d*((s+i)*q)/p
      let l := w+i*a
      have grid := q112 (s:=s) hp (mem_range.mp hi).le close
      change j ≤ l+1 ∧ l ≤ j+1 at grid
      have val : j%d=d*(((s+i)*q)%p)/p := q111 _ _ _ _ hp hd
      have did : d < 2*(j%d+1) := by
        have b := (Nat.div_lt_iff_lt_mul hp).mp
          (show d*(((s+i)*q)%p)/p < d*(((s+i)*q)%p)/p+1 by omega)
        have prod := Nat.mul_le_mul_left d (show p ≤ 2*(((s+i)*q)%p) by omega)
        rw [val]
        apply (Nat.mul_lt_mul_right hp).mp
        nlinarith only [b,prod]
      have lm := Nat.mod_lt l hd
      change l%d∈highs
      apply mem_union.mpr
      by_cases low : l%d < 1
      · exact Or.inr (mem_range.mpr (by omega))
      by_cases high : d ≤ l%d+1
      · exact Or.inl (mem_Ico.mpr ⟨by omega,lm⟩)
      have near := q113 hd grid.1 grid.2 (by omega) (by omega)
      exact Or.inl (mem_Ico.mpr ⟨by omega,lm⟩)
    · intro i hi j hj eq
      exact q114 cop (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) eq
  have countL : lows.card ≤ d/2+5 := by
    apply (card_union_le ..).trans
    rw [card_range,Nat.card_Ico]
    omega
  have countH : highs.card ≤ d-d/2+5 := by
    apply (card_union_le ..).trans
    rw [card_range,Nat.card_Ico]
    omega
  change 2*good.card ≤ d+10 ∧ d ≤ 2*good.card+11
  omega

theorem q116 (s L p q : ℕ) : q110 s L p q ≤ L :=
  (card_filter_le ..).trans_eq (card_range L)

theorem q117 (s L M p q : ℕ) :
    q110 s (L+M) p q = q110 s L p q + q110 (s+L) M p q := by
  classical
  simp only [q110,card_filter,sum_range_add,Nat.add_assoc]

private theorem q118 {p q d a : ℕ} (hp : 0 < p) (hd : 0 < d) (cop : d.Coprime a)
    (close : d*Nat.dist (d*q) (a*p) ≤ p) (s u : ℕ) :
    2*q110 s (u*d) p q ≤ u*d+10*u ∧ u*d ≤ 2*q110 s (u*d) p q+11*u := by
  induction u with
  | zero => simp [q110]
  | succ u ih =>
    rw [Nat.succ_mul u d,q117]
    have q137 := q115 (s:=s+u*d) hp hd cop close
    omega

/-- Uniform half-interval discrepancy for arbitrary translates and lengths. -/
theorem q119 {p q d a H Q : ℕ} (hp : 0 < p) (hd : 0 < d) (hH : 0 < H)
    (Hle : H ≤ d) (dle : d ≤ Q) (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p)
    (s L : ℕ) :
    2*q110 s L p q ≤ L+11*(L/H)+2*Q ∧ L ≤ 2*q110 s L p q+11*(L/H)+2*Q := by
  have blocks := q118 hp hd cop close s (L/d)
  have q131 : L/d*d+L%d=L := by rw [Nat.mul_comm]; exact Nat.div_add_mod L d
  have tail := q116 (s+L/d*d) (L%d) p q
  have split : q110 s (L/d*d) p q + q110 (s+L/d*d) (L%d) p q = q110 s L p q := by
    rw [←q117,q131]
  have tailLen := Nat.mod_lt L hd
  have q156 : L/d ≤ L/H := Nat.div_le_div_left Hle hH
  omega

end w9

namespace w10

/-- A natural numerator and a reduced small denominator for a rational rotation.
The q174 is stated in the integer units used by the cofactor digit test. -/
theorem q120 {p q Q : ℕ} (hp : 0 < p) (pq : p ≤ q) (hQ : 0 < Q) :
    ∃ d a : ℕ, 0 < d ∧ d ≤ Q ∧ d.Coprime a ∧ Q*Nat.dist (d*q) (a*p) ≤ p := by
  obtain ⟨v,err,den⟩ := Real.exists_rat_abs_sub_le_and_den_le ((q:ℝ)/p) hQ
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have dd : 0 < (v.den:ℝ) := by exact_mod_cast v.pos
  have qq : 0 < (Q:ℝ)+1 := by positivity
  rw [Rat.cast_def,le_div_iff₀ (mul_pos qq dd)] at err
  have diff : (v.den:ℝ)*q-(v.num:ℝ)*p = ((q:ℝ)/p-(v.num:ℝ)/v.den)*(p*v.den) := by
    field_simp
  have cross : |(v.den:ℝ)*q-(v.num:ℝ)*p| * ((Q:ℝ)+1) ≤ p := by
    rw [diff,abs_mul,abs_of_pos (mul_pos pp dd)]
    linarith only [mul_le_mul_of_nonneg_right err pp.le]
  have cross1 : (v.den:ℝ)*q-(v.num:ℝ)*p ≤ p := by
    have ea : |(v.den:ℝ)*q-(v.num:ℝ)*p| ≤ |(v.den:ℝ)*q-(v.num:ℝ)*p| * ((Q:ℝ)+1) := by
      nlinarith only [mul_nonneg (abs_nonneg ((v.den:ℝ)*q-(v.num:ℝ)*p)) (Nat.cast_nonneg (α:=ℝ) Q)]
    exact (le_abs_self _).trans (ea.trans cross)
  have posNum : 0 ≤ v.num := by
    by_contra! neg
    have negR : (v.num:ℝ) < 0 := by exact_mod_cast neg
    have hd1 : 1 ≤ (v.den:ℝ) := by exact_mod_cast v.pos
    have pqR : (p:ℝ) ≤ q := by exact_mod_cast pq
    nlinarith only [cross1,mul_lt_mul_of_pos_right negR pp,
      mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg (α:=ℝ) q),pqR]
  have nc : (v.num.natAbs:ℝ) = (v.num:ℝ) := by rw [Nat.cast_natAbs,abs_of_nonneg posNum]
  have castDist (x y : ℕ) : (Nat.dist x y : ℝ) = |(x:ℝ)-y| := by
    by_cases h : x ≤ y
    · have xy : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast h
      simp only [Nat.dist,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr xy)]
      ring
    · have h' : y ≤ x := by omega
      have yx : (y:ℝ) ≤ (x:ℝ) := by exact_mod_cast h'
      simp only [Nat.dist,Nat.sub_eq_zero_of_le h',Nat.add_zero,Nat.cast_sub h',
        abs_of_nonneg (sub_nonneg.mpr yx)]
  refine ⟨v.den,v.num.natAbs,v.pos,den,v.reduced.symm,?_⟩
  have crossQ : (Q:ℝ)* |(v.den:ℝ)*q-(v.num:ℝ)*p| ≤ p := by
    nlinarith only [cross,abs_nonneg ((v.den:ℝ)*q-(v.num:ℝ)*p)]
  exact_mod_cast (show (Q:ℝ)*(Nat.dist (v.den*q) (v.num.natAbs*p):ℝ) ≤ (p:ℝ) by
    rw [castDist,Nat.cast_mul,Nat.cast_mul,nc]
    exact crossQ)

/-- A nearby integer multiple forces the residue into one of the two edge arcs. -/
theorem q121 {n a p w : ℕ} (_hp : 0 < p) (bound : Nat.dist n (a*p) ≤ w) :
    n%p ≤ w ∨ p ≤ n%p+w := by
  have dec := Nat.div_add_mod n p
  unfold Nat.dist at bound
  by_cases h : a ≤ n/p
  · have order := Nat.mul_le_mul_right p h
    rw [Nat.mul_comm (n/p) p] at order
    omega
  · have order := Nat.mul_le_mul_right p (show n/p+1 ≤ a by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/p) p] at order
    omega

def q122 (p q H Q : ℕ) : Prop := ∀ h, 0 < h → h ≤ H →
  ¬(h*q%p ≤ p/Q ∨ p ≤ h*q%p+p/Q)

/-- Excluding just the first H resonances gives uniform cancellation for every
translated interval of cofactors. -/
theorem q123 {p q H Q : ℕ} (hp : 0 < p) (pq : p ≤ q)
    (hH : 0 < H) (hQ : 0 < Q) (reg : q122 p q H Q) (s L : ℕ) :
    2*w9.q110 s L p q ≤ L+11*(L/H)+2*Q ∧
    L ≤ 2*w9.q110 s L p q+11*(L/H)+2*Q := by
  obtain ⟨d,a,hd,dQ,cop,est⟩ := q120 hp pq hQ
  have large : H < d := by
    by_contra! small
    have b : Nat.dist (d*q) (a*p) ≤ p/Q := (Nat.le_div_iff_mul_le hQ).mpr
      (by simpa only [Nat.mul_comm Q] using est)
    exact reg d hd small (q121 hp b)
  exact w9.q119 hp hd hH large.le dQ cop
    ((Nat.mul_le_mul_right _ dQ).trans est) s L

end w10

namespace w11
open Finset w9

def q124 (s L p q : ℕ) : ℕ :=
  ((range L).filter (fun i => 2*(((s+i)*q)%p) < p ∧ 2*(((s+i)*p)%q) < q)).card

def idx (r p q : ℕ) : ℕ := (2*(r*p))/q

private theorem q125 {r t : ℕ} (p q : ℕ) (h : r ≤ t) : idx r p q ≤ idx t p q :=
  Nat.div_le_div_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p h))

private theorem q126 {r p q : ℕ} (hq : 0 < q) : 2*((r*p)%q) < q ↔ idx r p q%2=0 := by
  have dec := Nat.div_add_mod (r*p) q
  have eqn : 2*(r*p) = q*(2*((r*p)/q))+2*((r*p)%q) := by
    calc
      _ = 2*(q*((r*p)/q)+(r*p)%q) := congrArg (2*·) dec.symm
      _ = _ := by ring
  have small : 2*((r*p)%q)/q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr
    ((Nat.mul_lt_mul_left (by decide : 0 < 2)).mpr (Nat.mod_lt _ hq))
  rw [idx,eqn,Nat.mul_add_div hq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small,
    Nat.div_eq_zero_iff_lt hq]

theorem q127 (s L p q : ℕ) : q124 s L p q ≤ L := (card_filter_le ..).trans_eq (card_range L)

private theorem q128 (s L M p q : ℕ) :
    q124 s (L+M) p q = q124 s L p q+q124 (s+L) M p q := by
  classical
  simp only [q124,card_filter,sum_range_add,Nat.add_assoc]

private theorem q129 {s L p q : ℕ} (hq : 0 < q) (he : idx s p q = idx (s+L) p q) :
    (q124 s L p q = q110 s L p q ∧ q110 s L q p = L) ∨
    (q124 s L p q = 0 ∧ q110 s L q p = 0) := by
  have idxeq (i : ℕ) (hi : i ∈ range L) : idx (s+i) p q = idx s p q := by
    have h1 := q125 p q (show s ≤ s+i by omega)
    have h2 := q125 p q (Nat.add_le_add_left (mem_range.mp hi).le s)
    omega
  by_cases pass : idx s p q%2=0
  · left
    have allPass (i : ℕ) (hi : i ∈ range L) : 2*(((s+i)*p)%q) < q :=
      (q126 hq).mpr (by rw [idxeq i hi]; exact pass)
    constructor
    · unfold q124 q110
      congr 1
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,allPass i h.1⟩⟩
    · unfold q110
      rw [filter_true_of_mem allPass,card_range]
  · right
    have noPass (i : ℕ) (hi : i ∈ range L) : ¬2*(((s+i)*p)%q) < q := by
      rw [q126 hq,idxeq i hi]
      exact pass
    constructor
    · unfold q124
      rw [card_eq_zero,filter_eq_empty_iff]
      exact fun i hi h => noPass i hi h.2
    · unfold q110
      rw [card_eq_zero,filter_eq_empty_iff]
      exact noPass

private theorem q130 {s p q d a : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p) :
    let E := 11+2*d*(idx (s+d) p q-idx s p q)
    2*q124 s d p q ≤ q110 s d q p+E ∧ q110 s d q p ≤ 2*q124 s d p q+E := by
  dsimp only
  by_cases flat : idx s p q = idx (s+d) p q
  · rcases q129 hq flat with pass | fail
    · rw [pass.1,pass.2,←flat,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      have b := q115 (s:=s) hp hd cop close
      omega
    · rw [fail.1,fail.2]
      omega
  · have mon := q125 p q (show s ≤ s+d by omega)
    have diff : 1 ≤ idx (s+d) p q-idx s p q := by omega
    have major := Nat.mul_le_mul_left (2*d) diff
    rw [Nat.mul_one] at major
    have j := q127 s d p q
    have h := q116 s d q p
    omega

private theorem q131 {p q d a : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p) (s u : ℕ) :
    let E := 11*u+2*d*(idx (s+u*d) p q-idx s p q)
    2*q124 s (u*d) p q ≤ q110 s (u*d) q p+E ∧ q110 s (u*d) q p ≤ 2*q124 s (u*d) p q+E := by
  dsimp only
  induction u with
  | zero => simp [q124,q110]
  | succ u ih =>
    rw [Nat.succ_mul u d,q128,q117,←Nat.add_assoc s]
    have h := q130 (s:=s+u*d) hp hq hd cop close
    dsimp only at h
    have mon := q125 p q (show s ≤ s+u*d by omega)
    have more := q125 p q (show s+u*d ≤ s+u*d+d by omega)
    have telesc : 2*d*(idx (s+u*d) p q-idx s p q) + 2*d*(idx (s+u*d+d) p q-idx (s+u*d) p q) =
        2*d*(idx (s+u*d+d) p q-idx s p q) := by
      rw [←Nat.mul_add]
      congr 1
      omega
    omega

theorem q132 {p q d a H Q : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hH : 0 < H) (Hle : H ≤ d) (dQ : d ≤ Q)
    (cop : d.Coprime a) (close : d*Nat.dist (d*q) (a*p) ≤ p) (s L : ℕ) :
    let E := 11*(L/H)+2*Q*((2*L*p)/q+1)+2*Q
    2*q124 s L p q ≤ q110 s L q p+E ∧ q110 s L q p ≤ 2*q124 s L p q+E := by
  dsimp only
  have b := q131 hp hq hd cop close s (L/d)
  dsimp only at b
  have total : L/d*d+L%d=L := by rw [Nat.mul_comm]; exact Nat.div_add_mod L d
  have small := Nat.mod_lt L hd
  have jtail := q127 (s+L/d*d) (L%d) p q
  have htail := q116 (s+L/d*d) (L%d) q p
  have js : q124 s (L/d*d) p q + q124 (s+L/d*d) (L%d) p q = q124 s L p q := by
    rw [←q128,total]
  have hs : q110 s (L/d*d) q p + q110 (s+L/d*d) (L%d) q p = q110 s L q p := by
    rw [←q117,total]
  have order := q125 p q (show s+L/d*d ≤ s+L by omega)
  have adv : idx (s+L) p q ≤ idx s p q+(2*L*p)/q+1 := by
    have eqn : 2*((s+L)*p)=2*(s*p)+2*L*p := by ring
    rw [idx,idx,eqn,Nat.add_div hq]
    split <;> omega
  have diffBound : idx (s+(L/d)*d) p q-idx s p q ≤ (2*L*p)/q+1 :=
    Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using order.trans adv)
  have coeff := Nat.mul_le_mul (Nat.mul_le_mul_left 2 dQ) diffBound
  have q156 : L/d ≤ L/H := Nat.div_le_div_left Hle hH
  omega

theorem q133 {p q : ℕ} (hp : 0 < p) (pq : p ≤ q) (s L : ℕ) :
    let D := q/p
    2*q110 s L q p ≤ L+11*(L/D)+2*D ∧ L ≤ 2*q110 s L q p+11*(L/D)+2*D := by
  have hd := Nat.div_pos pq hp
  have le := Nat.div_mul_le_self q p
  have dist : Nat.dist (q/p*p) (1*q) = q%p := by
    have du := Nat.div_add_mod q p
    rw [Nat.mul_comm p (q/p)] at du
    unfold Nat.dist
    rw [Nat.one_mul]
    omega
  have close : q/p*Nat.dist (q/p*p) (1*q) ≤ q := by
    rw [dist]
    exact (Nat.mul_le_mul_left _ (Nat.mod_lt q hp).le).trans le
  exact q119 (hp.trans_le pq) hd hd le_rfl le_rfl (Nat.coprime_one_right _) close s L

/-- Simultaneous digit tests over a translated interval. Every q135 in the
error bound is uniform in the starting cofactor. -/
theorem q134 {p q H Q : ℕ} (hp : 0 < p) (pq : p ≤ q)
    (hH : 0 < H) (hQ : 0 < Q) (reg : w10.q122 p q H Q) (s L : ℕ) :
    let E := 2*(11*(L/H)+2*Q*((2*L*p)/q+1)+2*Q)+11*(L/(q/p))+2*(q/p)
    4*q124 s L p q ≤ L+E ∧ L ≤ 4*q124 s L p q+E := by
  obtain ⟨d,a,hd,dQ,cop,est⟩ := w10.q120 hp pq hQ
  have large : H < d := by
    by_contra! small
    have b : Nat.dist (d*q) (a*p) ≤ p/Q := (Nat.le_div_iff_mul_le hQ).mpr
      (by simpa only [Nat.mul_comm Q] using est)
    exact reg d hd small (w10.q121 hp b)
  have j := q132 hp (hp.trans_le pq) hd hH large.le dQ cop
    ((Nat.mul_le_mul_right _ dQ).trans est) s L
  have d := q133 hp pq s L
  dsimp only at j d ⊢
  omega

end w11

namespace w12
open Finset

def bad (p h Q x : ℕ) : Prop := p ≤ x ∧ (h*x%p ≤ p/Q ∨ p ≤ h*x%p+p/Q)
instance (p h Q x : ℕ) : Decidable (bad p h Q x) := by unfold bad; infer_instance
noncomputable def q135 (p h Q x : ℕ) : ℝ := if bad p h Q x then (x:ℝ)⁻¹ else 0

private theorem q136 (p h Q T : ℕ) (hp : 0 < p) (hh : 0 < h) :
    ((Ico T (2*T)).filter (bad p h Q)).card ≤ (h*(2*T)/p+1)*(2*(p/Q+1)) := by
  let q110 := (List.range (2*T)).filter (fun x => decide (h*x%p ≤ p/Q ∨ p ≤ h*x%p+p/Q))
  have sub : ((Ico T (2*T)).filter (bad p h Q)) ⊆ q110.toFinset := by
    intro x hx
    obtain ⟨mem,hit⟩ := mem_filter.mp hx
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_Ico.mp mem).2,decide_eq_true hit.2⟩
  exact (card_le_card sub).trans ((List.toFinset_card_le (l:=q110)).trans
    (w8.q109 p h (2*T) (p/Q) hp hh))

private theorem q137 {p h Q T : ℕ} (hp : 0 < p) (hh : 0 < h) (hQ : 0 < Q) (hT : 0 < T) :
    ∑ x ∈ Ico T (2*T), q135 p h Q x ≤ 4*((h:ℝ)+1)*((Q:ℝ)⁻¹+(p:ℝ)⁻¹) := by
  classical
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have qq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have tt : 0 < (T:ℝ) := by exact_mod_cast hT
  by_cases possible : p ≤ 2*T
  · let ds := (Ico T (2*T)).filter (bad p h Q)
    have count : (ds.card:ℝ) ≤ (↑(h*(2*T)/p)+1)*(2*(↑(p/Q)+1)) := by
      exact_mod_cast q136 p h Q T hp hh
    have row : (↑(h*(2*T)/p):ℝ)*(p:ℝ) ≤ (h:ℝ)*(2*T) := by exact_mod_cast Nat.div_mul_le_self (h*(2*T)) p
    have col : (↑(p/Q):ℝ)*(Q:ℝ) ≤ p := by exact_mod_cast Nat.div_mul_le_self p Q
    have can : (p:ℝ) ≤ 2*T := by exact_mod_cast possible
    have est1 : (↑(h*(2*T)/p):ℝ)+1 ≤ 2*((h:ℝ)+1)*T/p := by
      apply (le_div_iff₀ pp).mpr
      linarith only [row,can]
    have est2 : 2*((↑(p/Q):ℝ)+1) ≤ 2*((p:ℝ)/Q+1) := by
      have y := (le_div_iff₀ qq).mpr col
      linarith
    have invBound : ∑ x ∈ ds, (x:ℝ)⁻¹ ≤ ∑ _x ∈ ds, (T:ℝ)⁻¹ := by
      apply sum_le_sum
      intro x hx
      exact inv_anti₀ tt (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hx).1).1)
    calc
      _ = ∑ x∈ds, (x:ℝ)⁻¹ := by rw [sum_filter]; rfl
      _ ≤ (ds.card:ℝ)*(T:ℝ)⁻¹ := by simpa using invBound
      _ ≤ (2*((h:ℝ)+1)*T/p)*(2*((p:ℝ)/Q+1))*(T:ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr tt.le)
        exact count.trans (mul_le_mul est1 est2 (by positivity) (by positivity))
      _ = _ := by field_simp; ring
  · have zero : ∑ x ∈ Ico T (2*T), q135 p h Q x = 0 := by
      apply sum_eq_zero
      intro x hx
      have no : ¬bad p h Q x := fun h => possible (h.1.trans (mem_Ico.mp hx).2.le)
      simp [q135,no]
    rw [zero]
    positivity

/-- Uniformly over a prime p, the reciprocal q141 of all resonant larger
integers in the first k dyadic bands costs O_h(k/Q+k/p). -/
theorem q138 {p h Q : ℕ} (hp : 0 < p) (hh : 0 < h) (hQ : 0 < Q) (k : ℕ) :
    ∑ x ∈ Ico 1 (2^k), q135 p h Q x ≤ (k:ℝ)*(4*((h:ℝ)+1)*((Q:ℝ)⁻¹+(p:ℝ)⁻¹)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos : 1 ≤ (2:ℕ)^k := Nat.one_le_pow k 2 (by decide)
    have ext : (2:ℕ)^k ≤ 2*(2^k) := by omega
    rw [pow_succ, Nat.mul_comm (2^k) 2, ←sum_Ico_consecutive _ pos ext, Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (q137 hp hh hQ (by positivity))

end w12

namespace w12
open Finset w10

noncomputable def q139 (p H Q : ℕ) (S : Finset ℕ) : ℝ := by
  classical
  exact ∑ x∈S, if q122 p x H Q then 0 else (x:ℝ)⁻¹

/-- Union of all resonances of order at most H. It is enough to sum over
arbitrary integers, so no distribution theorem for primes in progressions
enters this bound. -/
theorem q140 {p H Q k : ℕ} {S : Finset ℕ} (hp : 0 < p) (hQ : 0 < Q)
    (support : ∀ q ∈ S, p ≤ q ∧ q < 2^k) :
    q139 p H Q S ≤ (4*(H:ℝ)*(H+1))*k*((Q:ℝ)⁻¹+(p:ℝ)⁻¹) := by
  classical
  have tn (q h : ℕ) : 0 ≤ q135 p h Q q := by unfold q135; split <;> positivity
  unfold q139
  calc
    _ ≤ ∑ q∈S, ∑ h∈Icc 1 H, q135 p h Q q := by
      apply sum_le_sum
      intro q hq
      by_cases good : q122 p q H Q
      · rw [if_pos good]
        exact sum_nonneg (fun h _ => tn q h)
      · rw [if_neg good]
        unfold q122 at good
        push Not at good
        obtain ⟨h,pos,le,hit⟩ := good
        have b : bad p h Q q := ⟨(support q hq).1,hit⟩
        have more := single_le_sum (f:=fun h => q135 p h Q q) (fun h _ => tn q h)
          (mem_Icc.mpr ⟨pos,le⟩)
        simpa only [q135,if_pos b] using more
    _ = ∑ h∈Icc 1 H, ∑ q∈S, q135 p h Q q := sum_comm
    _ ≤ ∑ h∈Icc 1 H, ∑ q∈Ico 1 (2^k), q135 p h Q q := by
      apply sum_le_sum
      intro h hh
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        exact mem_Ico.mpr ⟨hp.trans_le (support q hq).1,(support q hq).2⟩
      · exact fun q _ _ => tn q h
    _ ≤ ∑ _h∈Icc 1 H, (k:ℝ)*(4*((H:ℝ)+1)*((Q:ℝ)⁻¹+(p:ℝ)⁻¹)) := by
      apply sum_le_sum
      intro h hh
      obtain ⟨lo,hi⟩ := mem_Icc.mp hh
      have realHi : (h:ℝ) ≤ H := by exact_mod_cast hi
      apply (q138 hp lo hQ k).trans
      gcongr
    _ = _ := by simp [Nat.card_Icc]; ring

end w12

namespace w13
open Finset Real w5

noncomputable def q141 (S : Finset ℕ) : ℝ := ∑ q∈S, (q:ℝ)⁻¹

private theorem q142 {C : ℝ} (unif : ∀ a b : ℕ, 1 < a → a ≤ b → b ≤ a^2 →
    |q50 a b-(Real.log (Real.log b)-Real.log (Real.log a))| ≤ C/Real.log a)
    {F a b : ℕ} (ha : 1 < a) (hab : a ≤ b) (haF : b ≤ F*a) (hF : 0 < F)
    (sq : b ≤ a^2) : q50 a b ≤ (C+Real.log F)/Real.log a := by
  have A : (1:ℝ) < a := by exact_mod_cast ha
  have ap : (0:ℝ) < a := zero_lt_one.trans A
  have fpos : (0:ℝ) < F := by exact_mod_cast hF
  have ab : (a:ℝ) ≤ b := by exact_mod_cast hab
  have bp := ap.trans_le ab
  have lga := Real.log_pos A
  have lgb := Real.log_pos (A.trans_le ab)
  have logbound := Real.log_le_log bp (show (b:ℝ) ≤ F*a by exact_mod_cast haF)
  rw [Real.log_mul fpos.ne' ap.ne'] at logbound
  have l := Real.log_le_sub_one_of_pos (div_pos lgb lga)
  rw [Real.log_div lgb.ne' lga.ne'] at l
  have d : Real.log (Real.log b)-Real.log (Real.log a) ≤ Real.log F/Real.log a := by
    apply l.trans
    apply (le_div_iff₀ lga).mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ lga.ne']
    linarith
  have w := (abs_le.mp (unif a b ha hab sq)).2
  rw [add_div]
  linarith

/-- Every collection of primes contained in a multiplicatively narrow
interval has uniformly vanishing q141 as its left endpoint tends to infinity. -/
theorem q143 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (A F : ℕ), 1 < A → 0 < F → 2*F ≤ A →
      (∀ q∈S, A < q ∧ q.Prime) → (∀ x∈S, ∀ y∈S, x ≤ F*y) →
      q141 S ≤ (C+Real.log (2*F:ℕ))/Real.log A := by
  obtain ⟨C,hC,unif⟩ := q53
  refine ⟨C,hC,?_⟩
  intro S A F ha hF fA spec diam
  have aa : (1:ℝ) < A := by exact_mod_cast ha
  have posF : 0 ≤ Real.log (2*F:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*F by omega))
  by_cases non : S.Nonempty
  · let m := S.min' non
    let a := m-1
    let b := S.max' non
    have hm := spec m (min'_mem S non)
    have am : A ≤ a := by dsimp [a]; omega
    have ma : m ≤ 2*a := by dsimp [a]; omega
    have mn : a < m := by dsimp [a]; omega
    have mb : m ≤ b := le_max' S m (min'_mem S non)
    have ba : b ≤ (2*F)*a := by
      calc
        b ≤ F*m := diam b (max'_mem S non) m (min'_mem S non)
        _ ≤ F*(2*a) := Nat.mul_le_mul_left F ma
        _ = _ := by ring
    have sub : S ⊆ (Ioc a b).filter Nat.Prime := by
      intro q hq
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mn.trans_le (min'_le S q hq),le_max' S q hq⟩,(spec q hq).2⟩
    have subsum : q141 S ≤ q50 a b :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)
    have h := q142 unif (ha.trans_le am) (mn.le.trans mb) ba (by omega)
      (ba.trans (by simpa [pow_two] using Nat.mul_le_mul_right a (fA.trans am)))
    exact (subsum.trans h).trans (div_le_div_of_nonneg_left (add_nonneg hC posF) (Real.log_pos aa)
      (Real.log_le_log (zero_lt_one.trans aa) (by exact_mod_cast am)))
  · rw [not_nonempty_iff_eq_empty.mp non]
    simp only [q141,sum_empty]
    exact div_nonneg (add_nonneg hC posF) (Real.log_pos aa).le

end w13

namespace w14
open Finset w13 w7 w4 Real

def q144 (p q Q : ℕ) : Prop := q < Q^2*p
def q145 (p q Q N : ℕ) : Prop := N < Q^2*(p*q)
def q146 (q Q N : ℕ) : Prop := q^2 < 2*(2*N) ∧ N < Q*q^2
instance (p q Q : ℕ) : Decidable (q144 p q Q) := by unfold q144; infer_instance
instance (p q Q N : ℕ) : Decidable (q145 p q Q N) := by unfold q145; infer_instance
instance (q Q N : ℕ) : Decidable (q146 q Q N) := by unfold q146; infer_instance

def row (N p r : ℕ) : Finset ℕ :=
  (q86 r).filter (fun q => (p,q)∈q20 (N-17) (2*N))

theorem q147 {a b : ℕ} {x : ℕ×ℕ} (h : x∈q20 a b) :
    2*a < x.1^3 ∧ x.1*x.2 < b ∧ x.1 < x.2 ∧ x.1.Prime ∧ x.2.Prime := by
  obtain ⟨pair,cube,prod⟩ := mem_filter.mp h
  obtain ⟨both,order⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp both
  exact ⟨cube,prod,order,(mem_filter.mp hp).2.1,(mem_filter.mp hq).2.1⟩

theorem q148 {r N : ℕ} (hr : 0 < r) (bot : r^6 ≤ 2*(N-17)) (top : 2*N ≤ 64*r^6)
    {x : ℕ×ℕ} (hx : x∈q20 (N-17) (2*N)) : x.1∈q86 r ∧ x.2∈q86 r := by
  obtain ⟨cube,prod,order,pp,qp⟩ := q147 hx
  have rb : r^2 < x.1 := by
    by_contra! h
    have sq := Nat.pow_le_pow_left h 3
    rw [←pow_mul] at sq
    change x.1^3 ≤ r^6 at sq
    omega
  have hi : x.2 ≤ 64*r^4 := by
    apply (Nat.mul_le_mul_left_iff (pow_pos hr 2)).mp
    calc
      _ ≤ x.1*x.2 := Nat.mul_le_mul_right _ rb.le
      _ ≤ 64*r^6 := prod.le.trans top
      _ = _ := by ring
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨rb,order.le.trans hi⟩,pp⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨rb.trans order,hi⟩,qp⟩⟩

private theorem q149 (C : ℝ) (nn : 0 ≤ C)
    (narrow : ∀ (S : Finset ℕ) (A F : ℕ), 1 < A → 0 < F → 2*F ≤ A →
      (∀ q∈S, A < q ∧ q.Prime) → (∀ x∈S, ∀ y∈S, x ≤ F*y) →
      q141 S ≤ (C+Real.log (2*F:ℕ))/Real.log A)
    (r : ℕ) (hr : 128 ≤ r) : q141 (q86 r) ≤ 2*(C+1) := by
  let P := q86 r
  have rp : 0 < r := by omega
  have a : 1 < r^2 := by nlinarith
  have f : 2*(64*r) ≤ r^2 := by nlinarith only [Nat.mul_le_mul_right r hr]
  have al : 1 ≤ Real.log (r^2:ℕ) := by
    have b : Real.exp 1 ≤ (r^2:ℕ) := by
      apply Real.exp_one_lt_three.le.trans
      exact_mod_cast (show 3 ≤ r^2 by nlinarith)
    simpa using Real.log_le_log (Real.exp_pos 1) b
  have posLog : 0 < Real.log (r^2:ℕ) := by linarith
  have size : (C+Real.log (2*(64*r):ℕ))/Real.log (r^2:ℕ) ≤ C+1 := by
    have b := Real.log_le_log (show (0:ℝ)<(2*(64*r):ℕ) by positivity)
      (show ((2*(64*r):ℕ):ℝ) ≤ (r^2:ℕ) by exact_mod_cast f)
    apply (div_le_iff₀ posLog).mpr
    nlinarith only [b,mul_le_mul_of_nonneg_left al nn]
  have spec {q : ℕ} (hq : q∈P) : r^2 < q ∧ q.Prime :=
    ⟨(mem_Ioc.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have left := narrow (P.filter (fun q => q ≤ r^3)) (r^2) (64*r) a (by omega) f
    (fun q hq => spec (mem_filter.mp hq).1) (by
      intro x hx y hy
      obtain ⟨_,up⟩ := mem_filter.mp hx
      have bot := (spec (mem_filter.mp hy).1).1.le
      have h := Nat.mul_le_mul_left r bot
      nlinarith only [h,up,Nat.zero_le (r*y)])
  have right := narrow (P.filter (fun q => ¬q ≤ r^3)) (r^2) (64*r) a (by omega) f
    (fun q hq => spec (mem_filter.mp hq).1) (by
      intro x hx y hy
      have up := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
      have bot := Nat.le_of_not_ge (mem_filter.mp hy).2
      have h := Nat.mul_le_mul_left (64*r) bot
      nlinarith only [h,up])
  have split : q141 P = q141 (P.filter (fun q => q ≤ r^3)) + q141 (P.filter (fun q => ¬q ≤ r^3)) := by
    rw [q141,q141,q141,sum_filter_add_sum_filter_not]
  change q141 P ≤ _
  rw [split]
  linarith

/-- Uniform bounds for the q177 prime square and for each of the three
geometric strips in a fixed outer row. -/
theorem q150 :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ r : ℕ, 128 ≤ r → q141 (q86 r) ≤ 2*(C+1)) ∧
    ∀ {N p r Q : ℕ}, 128 ≤ r → 0 < p → 0 < Q → 8*Q^2 ≤ r^2 →
    let S := row N p r
    let e := (C+Real.log (8*Q^2:ℕ))/Real.log (r^2:ℕ)
    q141 (S.filter (fun q => q144 p q Q)) ≤ e ∧
    q141 (S.filter (fun q => q145 p q Q N)) ≤ e ∧
    q141 (S.filter (fun q => q146 q Q N)) ≤ e := by
  obtain ⟨C,nn,narrow⟩ := q143
  refine ⟨C,nn,q149 C nn narrow,?_⟩
  intro N p r Q hr pp qq bound
  dsimp only
  have a : 1 < r^2 := by nlinarith
  have qq1 : 1 ≤ Q^2 := Nat.one_le_pow 2 Q qq
  have Qsq : Q ≤ Q^2 := by nlinarith only [Nat.mul_le_mul_left Q qq]
  have fac : 2*(4*Q^2)=8*Q^2 := by ring
  have typeB (P : ℕ→Prop) [DecidablePred P]
      (diam : ∀ x∈(row N p r).filter P, ∀ y∈(row N p r).filter P, x ≤ (4*Q^2)*y) :
      q141 ((row N p r).filter P) ≤ (C+Real.log (8*Q^2:ℕ))/Real.log (r^2:ℕ) := by
    rw [←fac]
    apply narrow _ _ _ a (by positivity) (by rwa [fac]) _ diam
    intro q h
    have mem := (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨(mem_Ioc.mp (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
  refine ⟨typeB _ ?_,typeB _ ?_,typeB _ ?_⟩
  · intro x hx y hy
    have hi : x < Q^2*p := (mem_filter.mp hx).2
    have lo := (q147 (mem_filter.mp (mem_filter.mp hy).1).2).2.2.1
    change p < y at lo
    nlinarith only [hi,Nat.mul_le_mul_left (Q^2) lo.le,Nat.zero_le (Q^2*y)]
  · intro x hx y hy
    have cap : N < Q^2*(p*y) := (mem_filter.mp hy).2
    have prod := (q147 (mem_filter.mp (mem_filter.mp hx).1).2).2.1
    change p*x < 2*N at prod
    apply (Nat.mul_le_mul_left_iff pp).mp
    nlinarith only [cap,prod,Nat.zero_le (Q^2*(p*y))]
  · intro x hx y hy
    have xs : x^2 < 2*(2*N) := (mem_filter.mp hx).2.1
    have ys : N < Q*y^2 := (mem_filter.mp hy).2.2
    have co : 4*Q ≤ (4*Q^2)^2 := by nlinarith only [Qsq,qq1,Nat.mul_le_mul_left (Q^2) qq1]
    have enlarged := Nat.mul_le_mul_right (y^2) co
    by_contra! big
    have major := Nat.pow_le_pow_left big.le 2
    nlinarith only [xs,ys,enlarged,major]

end w14

namespace w15
open Finset w4 w3 w9 w11

private theorem q151 (s t : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Ico s t).filter P).card = ((range (t-s)).filter (fun i => P (s+i))).card := by
  apply card_bij (fun r _ => r-s)
  · intro r hr
    obtain ⟨iv,test⟩ := mem_filter.mp hr
    obtain ⟨lo,hi⟩ := mem_Ico.mp iv
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [Nat.add_sub_of_le lo] using test⟩
  · intro r hr u hu eqn
    have := (mem_Ico.mp (mem_filter.mp hr).1).1
    have := (mem_Ico.mp (mem_filter.mp hu).1).1
    omega
  · intro i hi
    obtain ⟨iv,test⟩ := mem_filter.mp hi
    have := mem_range.mp iv
    exact ⟨s+i,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,test⟩,by omega⟩

def q152 (a b p q : ℕ) :=
  if q^2 < 2*b then (q11 a b p q).card else (q17 a b p q).card
noncomputable def err (a b p q : ℕ) : ℝ :=
  (q152 a b p q:ℝ)-q34 b q*((q10 a b p q).card:ℝ)
noncomputable def q153 (N p q : ℕ) : ℝ := (N:ℝ)/((p:ℝ)*q)

private theorem q154 {N p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < N)
    (prod : p*q ≤ 2*N) :
    ((q10 (N-17) (2*N) p q).card:ℝ) ≤ 4*q153 N p q := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have qq : 0 < (q:ℝ) := by exact_mod_cast hq
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  have den := mul_pos pp qq
  have twoR : 1 ≤ 2*q153 N p q := by
    unfold q153
    rw [←mul_div_assoc]
    apply (le_div_iff₀ den).mpr
    simpa using (show (p:ℝ)*q ≤ 2*N by exact_mod_cast prod)
  have upper : q32 (N-17) (2*N) p q ≤ 2*q153 N p q := by
    unfold q32 q153
    push_cast
    apply max_le (by positivity)
    have bound := min_le_left ((2:ℝ)*N/(p*q)) (((p:ℝ)^2)/(2*q))
    have lower : 0 ≤ ((N-17:ℕ):ℝ)/(p*q) := by positivity
    rw [←mul_div_assoc]
    linarith only [bound,lower]
  have near := (abs_le.mp (q33 (a:=N-17) (b:=2*N) hp hq)).2
  linarith

theorem q155 {N p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < N) (prod : p*q ≤ 2*N) :
    |err (N-17) (2*N) p q| ≤ 4*q153 N p q := by
  let L := (q10 (N-17) (2*N) p q).card
  have vbound : q152 (N-17) (2*N) p q ≤ L := by
    unfold q152
    split <;> apply card_filter_le
  have w : 0 ≤ q34 (2*N) q ∧ q34 (2*N) q ≤ 1 := by
    unfold q34; split <;> norm_num
  have cl : ((q152 (N-17) (2*N) p q):ℝ) ≤ L := by exact_mod_cast vbound
  have cn := Nat.cast_nonneg (α:=ℝ) (q152 (N-17) (2*N) p q)
  have cm := Nat.cast_nonneg (α:=ℝ) L
  have wl := mul_nonneg w.1 cm
  have wu := mul_le_of_le_one_left cm w.2
  have lu := q154 hp hq hn prod
  change (L:ℝ) ≤ 4*q153 N p q at lu
  unfold err
  change |(q152 (N-17) (2*N) p q:ℝ)-q34 (2*N) q*(L:ℝ)| ≤ _
  rw [abs_le]; constructor <;> linarith

private theorem q156 (x y : ℕ) (hy : 0 < y) : (↑(x/y):ℝ) ≤ (x:ℝ)/y := by
  apply (le_div_iff₀ (by exact_mod_cast hy)).mpr
  exact_mod_cast Nat.div_mul_le_self x y

theorem q157 {N p q H Q : ℕ} (hp : 0 < p) (pq : p ≤ q) (hn : 0 < N) (hH : 0 < H)
    (hQ : 0 < Q) (reg : w10.q122 p q H Q) (big : Q^2*(p*q) ≤ N)
    (sep : Q^2*p ≤ q) (lowSquare : q^2 < 2*(2*N) → Q*q^2 ≤ N) :
    |err (N-17) (2*N) p q| ≤ 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*q153 N p q := by
  let s := q1 (p*q) (N-17)
  let L := (q10 (N-17) (2*N) p q).card
  let R := q153 N p q
  have hq := hp.trans_le pq
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have qq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have rp : 0 < R := by dsimp [R,q153]; positivity
  have qone : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have denom := mul_pos pp qp
  have qpow : Q ≤ Q^2 := by nlinarith only [Nat.mul_le_mul_left Q hQ]
  have prod : p*q ≤ 2*N := by
    have b := Nat.mul_le_mul_right (p*q) (show 1 ≤ Q^2 by omega)
    rw [Nat.one_mul] at b
    omega
  have len : (L:ℝ) ≤ 4*R := q154 hp hq hn prod
  have lH : (↑(L/H):ℝ) ≤ 4*(R/H) := by
    exact (q156 L H hH).trans (by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right len hh.le)
  have qR : (Q:ℝ) ≤ R/Q := by
    apply (le_div_iff₀ qq).mpr
    apply (le_div_iff₀ denom).mpr
    have realbig : (Q:ℝ)^2*(p*q) ≤ N := by exact_mod_cast big
    nlinarith only [realbig]
  have indexSlow : Q ≤ q/p := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_right p qpow).trans sep)
  have lhq : (↑(L/(q/p)):ℝ) ≤ 4*(R/Q) := by
    have order := Nat.div_le_div_left (a:=L) indexSlow hQ
    have c : (↑(L/(q/p)):ℝ) ≤ ↑(L/Q) := by exact_mod_cast order
    exact c.trans ((q156 L Q hQ).trans (by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right len qq.le))
  have mixed : (Q:ℝ)*(↑((2*L*p)/q):ℝ) ≤ 8*(R/Q) := by
    have order := mul_le_mul_of_nonneg_left (q156 (2*L*p) q hq) qq.le
    push_cast at order
    apply order.trans
    have realSep : (Q:ℝ)^2*p ≤ q := by exact_mod_cast sep
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right len
      (mul_nonneg (sq_nonneg (Q:ℝ)) pp.le),mul_le_mul_of_nonneg_left realSep rp.le]
  have pairForm : (q11 (N-17) (2*N) p q).card = q124 s L p q := by
    simp only [q11,q124,s,L,q10,Nat.card_Ico]
    exact q151 .. 
  have singleForm : (q17 (N-17) (2*N) p q).card = q110 s L p q := by
    simp only [q17,q110,s,L,q10,Nat.card_Ico]
    exact q151 ..
  have scale : 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*R = 100*(R/H)+100*(R/Q) := by ring
  rw [show q153 N p q=R by rfl,scale]
  unfold err q152 q34
  rw [show (q10 (N-17) (2*N) p q).card=L by rfl]
  by_cases low : q^2 < 2*(2*N)
  · rw [if_pos low,if_pos low,pairForm,abs_le]
    have ds : (↑(q/p):ℝ) ≤ R/Q := by
      apply (q156 q p hp).trans
      apply (le_div_iff₀ qq).mpr
      apply (le_div_iff₀ denom).mpr
      have nz : (p:ℝ) ≠ 0 := pp.ne'
      have eql : (q/p:ℝ)*Q*((p:ℝ)*q)=(Q:ℝ)*q^2 := by field_simp
      rw [eql]
      exact_mod_cast lowSquare low
    have bounds := q134 hp pq hH hQ reg s L
    dsimp only at bounds
    obtain ⟨a,b⟩ := bounds
    have aa := (Nat.cast_le (α:=ℝ)).mpr a
    have bb := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at aa bb
    constructor <;> nlinarith only [aa,bb,lH,mixed,qR,lhq,ds,div_nonneg rp.le hh.le,div_nonneg rp.le qq.le]
  · rw [if_neg low,if_neg low,singleForm,abs_le]
    obtain ⟨a,b⟩ := w10.q123 hp pq hH hQ reg s L
    have aa := (Nat.cast_le (α:=ℝ)).mpr a
    have bb := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at aa bb
    constructor <;> nlinarith only [aa,bb,lH,qR,div_nonneg rp.le hh.le,div_nonneg rp.le qq.le]

end w15

namespace w16
open Filter Real
open scoped Topology

def q158 (t : ℕ) := (2:ℕ)^t
def q159 (t : ℕ) := t^2
noncomputable def q160 (C : ℝ) (t : ℕ) : ℝ :=
  (C+Real.log (8*(q159 t)^2:ℕ))/Real.log ((q158 t)^2:ℕ)
noncomputable def q161 (t : ℕ) : ℝ :=
  (13:ℝ)*t*((q159 t:ℝ)⁻¹+(((q158 t)^2:ℕ):ℝ)⁻¹)

theorem q162 : Tendsto (fun k : ℕ => k/6) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [eventually_ge_atTop (t*6)] with k hk
  exact (Nat.le_div_iff_mul_le (by decide)).mpr hk

theorem q163 : ∀ᶠ t : ℕ in atTop,
    0 < q159 t ∧ 128 ≤ q158 t ∧ 8*(q159 t)^2 ≤ (q158 t)^2 := by
  have poly := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<4)
  have near : ∀ᶠ t : ℕ in atTop, (t:ℝ)^4/(4:ℝ)^t < 1/8 :=
    poly.eventually_lt_const (by norm_num)
  have grows : Tendsto q158 atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [near,grows.eventually (eventually_ge_atTop 128),eventually_ge_atTop 1] with t h hr ht
  refine ⟨by dsimp [q159]; positivity,hr,?_⟩
  have pos : 0 < (4:ℝ)^t := by positivity
  have bl := (div_lt_iff₀ pos).mp h
  have lit : 8*t^4 ≤ (4:ℕ)^t := by exact_mod_cast (show 8*(t:ℝ)^4 ≤ (4:ℝ)^t by linarith)
  have expo : ((2:ℕ)^t)^2=4^t := by rw [←pow_mul,Nat.mul_comm t 2,pow_mul]; rfl
  simpa only [q159,q158,expo,←pow_mul] using lit

theorem q164 : Tendsto (fun t : ℕ => (q159 t:ℝ)⁻¹) atTop (𝓝 0) := by
  have gr : Tendsto (fun t : ℕ => (q159 t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2≠0))
  exact tendsto_inv_atTop_zero.comp gr

theorem q165 (C : ℝ) : Tendsto (q160 C) atTop (𝓝 0) := by
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have A : Tendsto (fun t : ℕ => (C+Real.log 8)/(t:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop natTop
  have B : Tendsto (fun t : ℕ => Real.log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natTop
  have result := (A.add (B.const_mul 4)).div_const (2*Real.log 2)
  simp only [mul_zero,zero_add,zero_div] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  dsimp only [q160,q159,q158]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity)]
  repeat rw [Real.log_pow]
  push_cast
  field_simp
  ring

theorem q166 : Tendsto q161 atTop (𝓝 0) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have exp := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<4)
  simp only [pow_one] at exp
  have result := (inv.add exp).const_mul 13
  simp only [add_zero,mul_zero] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  dsimp [q161,q159,q158]
  push_cast
  rw [←pow_mul, Nat.mul_comm t 2, pow_mul]
  norm_num
  field_simp

end w16

namespace w17
open Finset w13 w14 w7 w4 w15
  w10 w12

noncomputable def q167 (P : Prop) (q : ℕ) : ℝ := by
  classical
  exact if P then (q:ℝ)⁻¹ else 0

private theorem q168 (P : Prop) (q : ℕ) : 0 ≤ q167 P q := by
  unfold q167; split <;> positivity

noncomputable def q169 (N p q H Q : ℕ) : ℝ :=
  100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*(q:ℝ)⁻¹ + 4*(q167 (¬q122 p q H Q) q +
    q167 (q144 p q Q) q + q167 (q145 p q Q N) q + q167 (q146 q Q N) q)

private theorem pointwise {N p q H Q : ℕ} (hn : 0 < N) (hH : 0 < H) (hQ : 0 < Q)
    (hx : (p,q) ∈ q20 (N-17) (2*N)) :
    |err (N-17) (2*N) p q| ≤ ((N:ℝ)*(p:ℝ)⁻¹)*q169 N p q H Q := by
  classical
  obtain ⟨_,prod,order,pp,qp⟩ := q147 hx
  have hp := pp.pos
  have hq := qp.pos
  change p < q at order
  let B := q167 (¬q122 p q H Q) q + q167 (q144 p q Q) q +
    q167 (q145 p q Q N) q + q167 (q146 q Q N) q
  have r := q168 (¬q122 p q H Q) q
  have g := q168 (q144 p q Q) q
  have c := q168 (q145 p q Q N) q
  have s := q168 (q146 q Q N) q
  have non : 0 ≤ B := by dsimp [B]; linarith
  have nq : 0 ≤ (N:ℝ)*(p:ℝ)⁻¹ := by positivity
  let A : ℝ := 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)
  have aq : 0 ≤ A*(q:ℝ)⁻¹ := by dsimp [A]; positivity
  change _ ≤ ((N:ℝ)*(p:ℝ)⁻¹)*(A*(q:ℝ)⁻¹+4*B)
  have re : q153 N p q=((N:ℝ)*(p:ℝ)⁻¹)*(q:ℝ)⁻¹ := by
    unfold q153; rw [div_eq_mul_inv,mul_inv_rev]; ring
  by_cases good : q122 p q H Q ∧ ¬q144 p q Q ∧ ¬q145 p q Q N ∧ ¬q146 q Q N
  · obtain ⟨reg,ga,ca,sq⟩ := good
    have low : q^2 < 2*(2*N) → Q*q^2 ≤ N := fun hh => by
      by_contra! no
      exact sq ⟨hh,no⟩
    have columnBound := q157 hp order.le hn hH hQ reg (Nat.le_of_not_gt ca) (Nat.le_of_not_gt ga) low
    change _ ≤ A*q153 N p q at columnBound
    rw [re] at columnBound
    calc
      _ ≤ A*(((N:ℝ)*(p:ℝ)⁻¹)*(q:ℝ)⁻¹) := columnBound
      _ = ((N:ℝ)*(p:ℝ)⁻¹)*(A*(q:ℝ)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) nq
  · have inv : (q:ℝ)⁻¹ ≤ B := by
      dsimp only [B]
      by_cases a : q122 p q H Q
      · by_cases b : q144 p q Q
        · rw [show q167 (q144 p q Q) q=(q:ℝ)⁻¹ by simp [q167,b]]; linarith
        by_cases d : q145 p q Q N
        · rw [show q167 (q145 p q Q N) q=(q:ℝ)⁻¹ by simp [q167,d]]; linarith
        have e : q146 q Q N := by by_contra! u; exact good ⟨a,b,d,u⟩
        rw [show q167 (q146 q Q N) q=(q:ℝ)⁻¹ by simp [q167,e]]; linarith
      · rw [show q167 (¬q122 p q H Q) q=(q:ℝ)⁻¹ by simp [q167,a]]; linarith
    have columnBound := q155 hp hq hn prod.le
    rw [re] at columnBound
    calc
      _ ≤ 4*(((N:ℝ)*(p:ℝ)⁻¹)*(q:ℝ)⁻¹) := columnBound
      _ = ((N:ℝ)*(p:ℝ)⁻¹)*(4*(q:ℝ)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) nq

private theorem q170 (T : Finset ℕ) (P : ℕ→Prop) [DecidablePred P] :
    (∑ q∈T,q167 (P q) q) = q141 (T.filter P) := by
  classical
  unfold q141 q167; rw [sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : P q <;> simp [h]

private theorem q171 (N p r H Q : ℕ) :
    (∑ q∈row N p r,q169 N p q H Q) =
    100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*q141 (row N p r) +
      4*(q139 p H Q (row N p r) + q141 ((row N p r).filter (fun q => q144 p q Q)) +
      q141 ((row N p r).filter (fun q => q145 p q Q N)) +
      q141 ((row N p r).filter (fun q => q146 q Q N))) := by
  classical
  unfold q169
  have resonant : (∑ q∈row N p r,q167 (¬q122 p q H Q) q)=q139 p H Q (row N p r) := by
    unfold q167 q139
    apply sum_congr rfl
    intro q _
    by_cases h : q122 p q H Q <;> simp [h]
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    resonant,q170 _ (fun q => q144 p q Q),q170 _ (fun q => q145 p q Q N),
    q170 _ (fun q => q146 q Q N)]
  rfl

noncomputable def q172 (N : ℕ) : ℝ :=
  (q21 (N-17) (2*N):ℝ)+(q22 (N-17) (2*N):ℝ)-q35 (N-17) (2*N)

private theorem q173 (N : ℕ) :
    q172 N=∑ x∈q20 (N-17) (2*N),err (N-17) (2*N) x.1 x.2 := by
  unfold q172 q21 q22 q35 err q152
  push_cast
  rw [sum_filter,sum_filter,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases low : x.2^2 < 2*(2*N)
  · simp [low,Nat.not_le.mpr low]
  · simp [low,Nat.le_of_not_gt low]

theorem q174 {N r H Q k : ℕ} {C e : ℝ} (hn : 0 < N) (hr : 0 < r) (hH : 0 < H)
    (hQ : 0 < Q) (bot : r^6 ≤ 2*(N-17)) (top : 2*N ≤ 64*r^6) (dyad : 2*N ≤ 2^k)
    (wide : q141 (q86 r) ≤ C) (cn : 0 ≤ C) (en : 0 ≤ e)
    (bands : ∀ p∈q86 r,
      q141 ((row N p r).filter (fun q => q144 p q Q)) ≤ e ∧
      q141 ((row N p r).filter (fun q => q145 p q Q N)) ≤ e ∧
      q141 ((row N p r).filter (fun q => q146 q Q N)) ≤ e) :
    |q172 N/(N:ℝ)| ≤ C*(100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*C +
      4*(4*(H:ℝ)*(H+1)*k*((Q:ℝ)⁻¹+((r^2:ℕ):ℝ)⁻¹)+3*e)) := by
  classical
  let A := 100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)
  let J := 4*(H:ℝ)*(H+1)*k*((Q:ℝ)⁻¹+((r^2:ℕ):ℝ)⁻¹)
  let U := A*C+4*(J+3*e)
  have upos : 0 ≤ U := by dsimp [U,A,J]; positivity
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  have boundRow (p : ℕ) (hp : p∈q86 r) : (∑ q∈row N p r,q169 N p q H Q) ≤ U := by
    have prime := (mem_filter.mp hp).2
    have ppos := prime.pos
    have rb := (mem_Ioc.mp (mem_filter.mp hp).1).1
    obtain ⟨g,c,s⟩ := bands p hp
    have mw : q141 (row N p r) ≤ C :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => by positivity)).trans wide
    have res := q140 (p:=p) (H:=H) (Q:=Q) (k:=k) (S:=row N p r) ppos hQ (by
      intro q hq
      obtain ⟨_,prod,ord,_,_⟩ := q147 (mem_filter.mp hq).2
      exact ⟨ord.le,((Nat.le_mul_of_pos_left q ppos).trans_lt prod).trans_le dyad⟩)
    have vp : (p:ℝ)⁻¹ ≤ ((r^2:ℕ):ℝ)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast rb.le)
    have Jbd : q139 p H Q (row N p r) ≤ J := res.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right vp _) (by positivity))
    rw [q171]
    dsimp only [U]
    change A*q141 (row N p r)+4*(_+_+_+_) ≤ _
    linarith only [mul_le_mul_of_nonneg_left mw ap,Jbd,g,c,s]
  have rearrange : (∑ x∈q20 (N-17) (2*N),|err (N-17) (2*N) x.1 x.2|) =
      ∑ p∈q86 r,∑ q∈row N p r,|err (N-17) (2*N) p q| := by
    let S := q20 (N-17) (2*N)
    have sub : S ⊆ (q86 r).product (q86 r) :=
      fun x hx => mem_product.mpr (q148 hr bot top hx)
    have id : ((q86 r).product (q86 r)).filter (fun x => x∈S)=S :=
      (filter_mem_eq_inter ..).trans (inter_eq_right.mpr sub)
    change (∑ x∈S,_) = _
    conv_lhs => rw [←id]
    rw [sum_filter]
    calc
      _ = ∑ p∈q86 r,∑ q∈q86 r,
          if (p,q)∈S then |err (N-17) (2*N) p q| else 0 :=
        Finset.sum_product' _ _ _
      _ = _ := by
        apply sum_congr rfl
        intro p hp
        rw [row,sum_filter]
  rw [abs_div,abs_of_pos nn]
  apply (div_le_iff₀ nn).mpr
  rw [q173]
  change _ ≤ (C*U)*(N:ℝ)
  calc
    _ ≤ ∑ x∈q20 (N-17) (2*N),|err (N-17) (2*N) x.1 x.2| := abs_sum_le_sum_abs ..
    _ = _ := rearrange
    _ ≤ ∑ p∈q86 r, ((N:ℝ)*(p:ℝ)⁻¹)*U := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ q∈row N p r,((N:ℝ)*(p:ℝ)⁻¹)*q169 N p q H Q :=
          sum_le_sum (fun q hq => pointwise hn hH hQ (mem_filter.mp hq).2)
        _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (boundRow p hp) (by positivity)
    _ = ((N:ℝ)*U)*q141 (q86 r) := by
      rw [q141,mul_sum]
      apply sum_congr rfl
      intro p hp; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left wide (mul_nonneg nn.le upos)]

end w17

namespace w18
open Filter Finset w17 w16 w14
  w13 w7 w4
open scoped Topology

/-- The signed discrepancy of the original pair-of-faults cofactor columns
vanishes after normalization by the dyadic interval length. -/
theorem q175 :
    Tendsto (fun k : ℕ => q172 (2^k)/(2:ℝ)^k) atTop (𝓝 0) := by
  obtain ⟨C,cpos,wide,bands⟩ := q150
  let D := 2*(C+1)
  have dp : 0 ≤ D := by dsimp [D]; linarith
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Tendsto (fun H : ℕ => D*(100*(H:ℝ)⁻¹*D)) atTop (𝓝 0) := by
    simpa using (((inv.const_mul 100).mul_const D).const_mul D)
  obtain ⟨H,hH,smallH⟩ := ((eventually_ge_atTop 1).and (small.eventually_lt_const pos)).exists
  let V := 4*(H:ℝ)*(H+1)
  have vp : 0 ≤ V := by dsimp [V]; positivity
  let f (t : ℕ) := D*(100*((H:ℝ)⁻¹+(q159 t:ℝ)⁻¹)*D +
    4*(V*q161 t+3*q160 C t))
  have lim : Tendsto f atTop (𝓝 (D*(100*(H:ℝ)⁻¹*D))) := by
    have j := (q166.const_mul V).add ((q165 C).const_mul 3)
    have a := (((tendsto_const_nhds (x:=(H:ℝ)⁻¹)).add q164).const_mul 100).mul_const D
    simpa [f] using (a.add (j.const_mul 4)).const_mul D
  have smallf := q162.eventually (lim.eventually_lt_const smallH)
  filter_upwards [smallf,q162.eventually q163,eventually_ge_atTop 12] with k smallK validK hk
  let t := k/6
  let r := q158 t
  let Q := q159 t
  let N := (2:ℕ)^k
  obtain ⟨qq,hr,bnd⟩ := validK
  change 0 < Q at qq
  change 128 ≤ r at hr
  change 8*Q^2 ≤ r^2 at bnd
  have tn : 1 ≤ t := by dsimp [t]; omega
  have rr : 0 < r := by omega
  have npos : 0 < N := by dsimp [N]; positivity
  have nbig : 34 ≤ N := (by decide : 34 ≤ (2:ℕ)^12).trans (Nat.pow_le_pow_right (by decide) hk)
  have split : N=r^6*2^(k%6) := by
    dsimp [N,r,t,q158]
    rw [←pow_mul,←pow_add,Nat.mul_comm (k/6) 6,Nat.div_add_mod]
  have lower : r^6 ≤ N := by rw [split]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have upper : N ≤ 32*r^6 := by
    rw [split,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show k%6 ≤ 5 by omega))
  have expo : 2*N ≤ 2^(k+1) := by dsimp [N]; rw [pow_succ,Nat.mul_comm]
  have en : 0 ≤ q160 C t := by
    have Qone : 1 ≤ 8*Q^2 := by nlinarith only [Nat.one_le_pow 2 Q qq]
    have rt : 1 ≤ r^2 := Nat.one_le_pow 2 r rr
    exact div_nonneg (add_nonneg cpos (Real.log_nonneg (by exact_mod_cast Qone)))
      (Real.log_nonneg (by exact_mod_cast rt))
  have bound := q174 (N:=N) (k:=k+1) npos rr hH qq (by omega) (by omega) expo (wide r hr) dp en (by
    intro p hp
    exact bands hr (mem_filter.mp hp).2.pos qq bnd)
  have natbound : k+1 ≤ 13*t := by dsimp [t]; omega
  have castbound : ((k+1:ℕ):ℝ) ≤ 13*t := by exact_mod_cast natbound
  have resonant : V*((k+1:ℕ):ℝ)*((Q:ℝ)⁻¹+((r^2:ℕ):ℝ)⁻¹) ≤ V*q161 t := by
    unfold q161
    change V*((k+1:ℕ):ℝ)*_ ≤ V*((13:ℝ)*t*_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right castbound (by positivity)) vp
  have final : |q172 N/(N:ℝ)| ≤ f t := by
    change _ ≤ D*(100*((H:ℝ)⁻¹+(Q:ℝ)⁻¹)*D +4*(V*q161 t+3*q160 C t))
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ dp
    linarith only [resonant]
  rw [Real.dist_eq,sub_zero]
  have e : (N:ℝ) = (2:ℝ)^k := by simp [N]
  rw [←e]
  exact final.trans_lt smallK

/-- The second factorial moment of the organizer's dyadic fault set. -/
theorem q176 :
    Tendsto (fun k : ℕ =>
      ((∑ m∈Ico (2^k-17) (2*2^k), (w3.q3 m).card.choose 2:ℕ):ℝ)/(2:ℝ)^k)
      atTop (𝓝 (Real.log (3/2)^2/8 + (∫ v in (1/2:ℝ)..(2/3:ℝ), Real.log (3*(1-v))/v)/2)) := by
  have all := q175.add (q38.add q104)
  rw [zero_add,zero_add] at all
  apply all.congr'
  filter_upwards [eventually_ge_atTop 5] with k hk
  have h : 17<2^k := (by decide : 17<(2:ℕ)^5).trans_le (Nat.pow_le_pow_right (by decide) hk)
  change q172 (2^k)/(2:ℝ)^k + _ = _
  rw [q172,q23 _ _ (by omega),Nat.cast_add]
  ring

theorem q177 :
    ∃ b : ℝ, Tendsto (fun k : ℕ =>
      ((∑ m∈Ico (2^k-17) (2*2^k), (w3.q3 m).card.choose 2:ℕ):ℝ)/(2:ℝ)^k)
      atTop (𝓝 b) := ⟨_,q176⟩

end w18

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1.H2 := w18.q177
