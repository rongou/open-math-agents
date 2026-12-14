import OMAReductions.R_oeis_a354385_R1

-- Reduction of oeis-a354385.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a354385_R1_H2_R1

open OMA.S_oeis_a354385 OMA.R_oeis_a354385_R1

private lemma odd_pos {s : ℕ} (h : Odd s) : 0 < s := by
  obtain ⟨k,hk⟩ := h
  omega

private lemma swap {n d : ℕ} (o : Odd n)
    (hd : d ∈ n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n)) :
    n/d ∈ n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n) ∧ n/(n/d) = d := by
  obtain ⟨dv,lo,hi⟩ := Finset.mem_filter.mp hd
  obtain ⟨b,eq⟩ := (Nat.mem_divisors.mp dv).1
  have pos := odd_pos o
  rw [eq] at o lo hi ⊢
  obtain ⟨od,ob⟩ := Nat.odd_mul.mp o
  have dp := odd_pos od
  have bp := odd_pos ob
  rw [Nat.mul_div_cancel_left _ dp, Nat.mul_div_cancel _ bp]
  refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, by positivity⟩, ?_⟩, rfl⟩
  have h₁ : b ≤ 2*d := Nat.le_of_mul_le_mul_left (by nlinarith : d*b ≤ d*(2*d)) dp
  have h₂ : d < 2*b := Nat.lt_of_mul_lt_mul_left (by nlinarith : d*d < d*(2*b))
  obtain ⟨k,hk⟩ := ob
  constructor
  · nlinarith [Nat.mul_le_mul_right b h₂.le]
  · nlinarith [Nat.mul_lt_mul_of_pos_left (show b < 2*d by omega) bp]


-- The two outer layers of the divisor lattice are interchanged by complement.
-- Inside both layers we can cancel p from both factors.
theorem square_step {p s : ℕ} (hp : p.Prime) (op : Odd p) (os : Odd s) :
    midCount (p^2*s) = midCount s + 2 * (s.divisors.filter
      (fun d => ¬ p ∣ d ∧ p^2*s ≤ 2*d^2 ∧ d^2 < 2*(p^2*s))).card := by
  classical
  let N := p^2*s
  let D (n : ℕ) := n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n)
  let A := (D N).filter (fun d => p ∣ d)
  let F := (D N).filter (fun d => ¬ p ∣ d)
  let B := A.filter (fun d => p ∣ N/d)
  let G := A.filter (fun d => ¬ p ∣ N/d)
  have onum : Odd N := op.pow.mul os
  have sp := odd_pos os
  have pp := hp.pos
  have free : F = s.divisors.filter
      (fun d => ¬ p ∣ d ∧ p^2*s ≤ 2*d^2 ∧ d^2 < 2*(p^2*s)) := by
    ext d
    simp only [F,D,Finset.mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨dv,_⟩,bal⟩,nd⟩
      exact ⟨⟨((hp.coprime_iff_not_dvd.mpr nd).symm.pow_right 2).dvd_of_dvd_mul_left dv,
        sp.ne'⟩, nd, bal⟩
    · rintro ⟨⟨dv,_⟩,nd,bal⟩
      exact ⟨⟨⟨dvd_mul_of_dvd_right dv _,(odd_pos onum).ne'⟩,bal⟩,nd⟩
  have outer : F.card = G.card := by
    apply Finset.card_bij' (fun d _ => N/d) (fun d _ => N/d)
    · intro d hd
      obtain ⟨mem,nd⟩ := Finset.mem_filter.mp hd
      obtain ⟨other,inv⟩ := swap onum mem
      have prod := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp mem).1).1
      have div : p ∣ d * (N/d) := by
        rw [prod]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨other,(hp.dvd_mul.mp div).resolve_left nd⟩,
        by rwa [inv]⟩
    · intro d hd
      obtain ⟨mem,nd⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(swap onum (Finset.mem_filter.mp mem).1).1,nd⟩
    · intro d hd
      exact (swap onum (Finset.mem_filter.mp hd).1).2
    · intro d hd
      exact (swap onum (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).2
  have inside : B = (D s).image (fun d => p*d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨mem,dv⟩ := Finset.mem_filter.mp hd
      obtain ⟨md,⟨u,eu⟩⟩ := Finset.mem_filter.mp mem
      obtain ⟨dd,lo,hi⟩ := Finset.mem_filter.mp md
      have prod := (Nat.dvd_div_iff_mul_dvd (Nat.mem_divisors.mp dd).1).mp dv
      rw [eu,show p*u*p = p^2*u by ring] at prod
      have du := Nat.dvd_of_mul_dvd_mul_left (pow_pos pp 2) prod
      rw [eu,mul_pow] at lo hi
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨du,sp.ne'⟩, ?_⟩,eu.symm⟩
      exact ⟨Nat.le_of_mul_le_mul_left (by simpa only [N,mul_left_comm 2] using lo) (pow_pos pp 2),
        Nat.lt_of_mul_lt_mul_left (by simpa only [N,mul_left_comm 2] using hi :
          p^2*u^2 < p^2*(2*s))⟩
    · intro hd
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hu
      have dv : p*u*p ∣ N := by
        rw [show p*u*p=p^2*u by ring]
        exact mul_dvd_mul_left _ (Nat.mem_divisors.mp mem).1
      have dd := dvd_trans (dvd_mul_right (p*u) p) dv
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dd,(odd_pos onum).ne'⟩,?_⟩,dvd_mul_right _ _⟩,
        (Nat.dvd_div_iff_mul_dvd dd).mpr dv⟩
      rw [mul_pow]
      exact ⟨by simpa only [N,mul_left_comm 2] using Nat.mul_le_mul_left (p^2) lo,
        by simpa only [N,mul_left_comm 2] using Nat.mul_lt_mul_of_pos_left hi (pow_pos pp 2)⟩
  have one : A.card + F.card = (D N).card := Finset.card_filter_add_card_filter_not _
  have two : B.card + G.card = A.card := Finset.card_filter_add_card_filter_not _
  rw [inside,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pp h)] at two
  rw [← free]
  change (D N).card = (D s).card + 2 * F.card
  omega


-- A window t/2 < d ≤ t gains at most one divisor when t increases by one.
-- Even if many divisors drop out, the first passage through k is exact.
private lemma window {s p k : ℕ} (os : Odd s) (hk : 0 < k)
    (bound : k ≤ (s.divisors.filter
      (fun d => ¬ p ∣ d ∧ p^2*s ≤ 2*d^2 ∧ d^2 < 2*(p^2*s))).card) :
    ∃ t : ℕ, 0 < t ∧ t < 2*s ∧
      (s.divisors.filter (fun d => t < 2*d ∧ d ≤ t)).card = k := by
  let W (t : ℕ) := s.divisors.filter (fun d => t < 2*d ∧ d ≤ t)
  have ex : ∃ t, k ≤ (W t).card := by
    refine ⟨Nat.sqrt (2*(p^2*s)-1), bound.trans (Finset.card_le_card ?_)⟩
    intro d hd
    obtain ⟨mem,_,lo,hi⟩ := Finset.mem_filter.mp hd
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 (odd_pos os)
    refine Finset.mem_filter.mpr ⟨mem, ?_, Nat.le_sqrt.mpr (by rw [← pow_two]; omega)⟩
    by_contra! h
    have e := Nat.le_sqrt.mp h
    have g : 2*(p^2*s) ≤ 2*d*(2*d) := by nlinarith
    omega
  let t := Nat.find ex
  have reached : k ≤ (W t).card := Nat.find_spec ex
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (hk.trans_le reached)
  obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hd
  have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 (odd_pos os)
  have cap := Nat.le_of_dvd (odd_pos os) (Nat.mem_divisors.mp mem).1
  have prev : (W (t-1)).card < k := lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
  have sub : W t ⊆ insert t (W (t-1)) := by
    intro u hu
    obtain ⟨du,low,high⟩ := Finset.mem_filter.mp hu
    by_cases h : u = t
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨du,by omega,by omega⟩))
  have jump := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  exact ⟨t,by omega,by omega,show (W t).card = k by omega⟩


-- A weak form of the short interval theorem for primes. Two disjoint
-- subintervals suffice to avoid the one excluded value. See Baker, Harman
-- and Pintz, The difference between consecutive primes, II (2001).
def H1 : Prop := ∃ K : ℕ, 1 ≤ K ∧ ∀ D : ℕ, 2 ≤ D → ∀ x : ℕ, D^K ≤ x →
  ∀ b : ℕ, ∃ a : ℕ, a.Prime ∧ a ≠ b ∧ x < a ∧ D*a ≤ (D+1)*x

-- Choose a/b so that the right endpoint of the moving divisor interval
-- lies strictly between t and t+1. All estimates use integer squares.
lemma choose_ratio {K D s t : ℕ} (hK : 1 ≤ K)
    (short : ∀ x : ℕ, D^K ≤ x → ∀ b : ℕ, ∃ a : ℕ,
      a.Prime ∧ a ≠ b ∧ x < a ∧ D*a ≤ (D+1)*x)
    (sp : 0 < s) (sd : 2*s ≤ D) (tp : 0 < t) (td : t < D) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ D < a ∧ D < b ∧
      a ≤ D^(K+3) ∧ b ≤ D^(K+2) ∧
      (b*t)^2 < 2*s*a^2 ∧ 2*s*a^2 < (b*(t+1))^2 := by
  have dp : 0 < D := by omega
  have big : D ≤ D^K := Nat.le_pow (by omega)
  obtain ⟨b,hb,bl,bu⟩ := Nat.exists_prime_lt_and_le_two_mul (D^(K+1)) (by positivity)
  have bd : D < b := (Nat.le_pow (by omega : 0 < K+1)).trans_lt bl
  have cap : b ≤ D^(K+2) := by
    rw [pow_succ D (K+1),Nat.mul_comm]
    exact bu.trans (Nat.mul_le_mul_right _ (by omega))
  let x := Nat.sqrt ((b*t)^2 / (2*s))
  have sx : ∀ y : ℕ, y ≤ x ↔ 2*s*y^2 ≤ (b*t)^2 := by
    intro y
    rw [show x = Nat.sqrt ((b*t)^2 / (2*s)) from rfl, Nat.le_sqrt,
      Nat.le_div_iff_mul_le (by omega : 0 < 2*s), pow_two y, Nat.mul_comm (y*y)]
  have bx : D^K ≤ x := by
    apply (sx _).mpr
    calc
      _ ≤ D^2*(D^K)^2 := Nat.mul_le_mul_right _ (sd.trans (Nat.le_pow (by decide)))
      _ = (D^(K+1))^2 := by rw [pow_succ D K,mul_pow,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (bl.le.trans (Nat.le_mul_of_pos_right _ tp)) _
  obtain ⟨a,ha,ne,ax,capA⟩ := short x bx b
  have right : a < (t+1)*b := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    have low := (sx x).mp le_rfl
    have small : x ≤ b*t := by
      have := (Nat.le_mul_of_pos_left (x^2) (by omega : 0 < 2*s)).trans low
      exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge this
    calc
      D*a ≤ (D+1)*x := capA
      _ ≤ (D+1)*(b*t) := Nat.mul_le_mul_left _ small
      _ < D*((t+1)*b) := by nlinarith only [Nat.mul_lt_mul_of_pos_left td hb.pos]
  have amax : a ≤ D^(K+3) := by
    rw [pow_succ D (K+2), Nat.mul_comm]
    exact right.le.trans (Nat.mul_le_mul td cap)
  refine ⟨a,b,ha,hb,ne,(big.trans bx).trans_lt ax,bd,amax,cap,
    lt_of_not_ge (fun h => ax.not_ge ((sx a).mpr h)),?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := D^2)
  calc
    D^2 * (2*s*a^2) = 2*s*(D*a)^2 := by ring
    _ ≤ 2*s*((D+1)*x)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left capA 2)
    _ = (D+1)^2 * (2*s*x^2) := by ring
    _ ≤ (D+1)^2 * (b*t)^2 := Nat.mul_le_mul_left _ ((sx x).mp le_rfl)
    _ = ((D+1)*(b*t))^2 := (mul_pow _ _ _).symm
    _ < (D*(b*(t+1)))^2 := Nat.pow_lt_pow_left (by nlinarith only [Nat.mul_lt_mul_of_pos_left td hb.pos]) (by decide)
    _ = _ := mul_pow _ _ _


private lemma locate {a b s t : ℕ} (bp : 0 < b)
    (lo : (b*t)^2 < 2*s*a^2) (hi : 2*s*a^2 < (b*(t+1))^2) (u : ℕ) :
    (a^2*(b^2*s) ≤ 2*(b^2*u)^2 ∧ (b^2*u)^2 < 2*(a^2*(b^2*s))) ↔
      (t < 2*u ∧ u ≤ t) := by
  have above (d : ℕ) (h : t < d) : 2*s*a^2 < (b*d)^2 :=
    hi.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left b h) 2)
  have below (d : ℕ) (h : d ≤ t) : (b*d)^2 < 2*s*a^2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left b h) 2) lo
  have pos := pow_pos bp 2
  constructor
  · rintro ⟨hl,hh⟩
    constructor
    · by_contra! h
      nlinarith only [hl,Nat.mul_lt_mul_of_pos_left (below _ h) pos]
    · by_contra! h
      nlinarith only [hh,Nat.mul_lt_mul_of_pos_left (above _ h) pos]
  · rintro ⟨hl,hh⟩
    constructor
    · nlinarith only [Nat.mul_lt_mul_of_pos_left (above _ hl) pos]
    · nlinarith only [Nat.mul_lt_mul_of_pos_left (below _ hh) pos]

-- In a² b² s the divisors free of a that can be middle divisors must
-- contain b². Thus the extra pairs count exactly the chosen window of s.
theorem ratio_count {a b s t : ℕ} (os : Odd s) (ha : a.Prime) (hb : b.Prime)
    (ne : a ≠ b) (sa : 2*s < a) (sb : 2*s < b)
    (lo : (b*t)^2 < 2*s*a^2) (hi : 2*s*a^2 < (b*(t+1))^2) :
    midCount (a^2*(b^2*s)) = midCount s +
      2 * (s.divisors.filter (fun d => t < 2*d ∧ d ≤ t)).card := by
  have sp := odd_pos os
  have bp := hb.pos
  have oa := ha.odd_of_ne_two (by omega)
  have ob := hb.odd_of_ne_two (by omega)
  have drop : midCount (b^2*s) = midCount s := by
    simpa using strip_square (t:=0) hb sp (sb.trans_le (Nat.le_pow (by decide)))
  rw [square_step ha oa (ob.pow.mul os),drop]
  let W := s.divisors.filter (fun d => t < 2*d ∧ d ≤ t)
  let F := (b^2*s).divisors.filter (fun d => ¬ a ∣ d ∧
    a^2*(b^2*s) ≤ 2*d^2 ∧ d^2 < 2*(a^2*(b^2*s)))
  have eq : F = W.image (fun u => b^2*u) := by
    ext d
    constructor
    · intro hd
      obtain ⟨mem,_,low,high⟩ := Finset.mem_filter.mp hd
      obtain ⟨v,u,hv,hu,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp mem).1
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hb).mp hv
      have j2 : j = 2 := by
        by_contra h
        have le : b^j ≤ b := by
          simpa using Nat.pow_le_pow_right bp (show j ≤ 1 by omega)
        have cap := Nat.pow_le_pow_left (Nat.mul_le_mul le (Nat.le_of_dvd sp hu)) 2
        have large := Nat.mul_lt_mul_of_pos_right (sa.trans_le (Nat.le_pow (by decide : 0 < 2)))
          (show 0 < b^2*s by positivity)
        rw [eq] at low
        nlinarith only [low,cap,large]
      subst j
      rw [eq] at low high
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hu,sp.ne'⟩,(locate bp lo hi u).mp ⟨low,high⟩⟩,eq.symm⟩
    · intro hd
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨mem,win⟩ := Finset.mem_filter.mp hu
      have dv := (Nat.mem_divisors.mp mem).1
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left _ dv,by positivity⟩,
        ?_,(locate bp lo hi u).mpr win⟩
      intro div
      rcases ha.dvd_mul.mp div with h|h
      · exact ne ((hb.dvd_iff_eq ha.ne_one).mp (ha.dvd_of_dvd_pow h)).symm
      · have := Nat.le_of_dvd sp (dvd_trans h dv)
        omega
  change _ + 2 * F.card = _ + 2 * W.card
  rw [eq,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos bp 2) h)]


-- Follow a sequence of prime-square multiplications up to the first
-- crossing. The previous count has the right parity by square_step.
private lemma crossing {v m : ℕ} (ov : Odd v) (start : midCount v < m)
    (par : Odd m ↔ Odd (midCount v)) (x : ℕ) (ox : Odd x)
    (stop : m ≤ midCount (v*x^2)) :
    ∃ s p k : ℕ, Odd s ∧ s ≤ v*x^2 ∧ 0 < k ∧ m = midCount s + 2*k ∧
      k ≤ (s.divisors.filter
        (fun d => ¬ p ∣ d ∧ p^2*s ≤ 2*d^2 ∧ d^2 < 2*(p^2*s))).card := by
  induction x using Nat.strong_induction_on generalizing v with
  | h x ih =>
    have xp := odd_pos ox
    have ne : x ≠ 1 := by
      intro hx
      simp only [hx,one_pow,mul_one] at stop
      omega
    obtain ⟨p,hp,u,eq⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨op,ou⟩ := Nat.odd_mul.mp (eq ▸ ox : Odd (p*u))
    have less : u < x := by
      rw [eq]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (odd_pos ou)
    have decomp : v*x^2 = (p^2*v)*u^2 := by rw [eq]; ring
    rw [decomp] at stop ⊢
    have step := square_step hp op ov
    by_cases h : m ≤ midCount (p^2*v)
    · have parity := par
      simp only [Nat.odd_iff] at parity
      refine ⟨v,p,(m-midCount v)/2,ov,?_,by omega,by omega,by omega⟩
      exact (Nat.le_mul_of_pos_left _ (pow_pos hp.pos 2)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (odd_pos ou) 2))
    · have parity : Odd m ↔ Odd (midCount (p^2*v)) := by
        simp only [Nat.odd_iff] at par ⊢
        omega
      exact ih u less (op.pow.mul ov) (lt_of_not_ge h) parity ou stop

theorem interpolate {K D v x m : ℕ} (hK : 1 ≤ K)
    (short : ∀ y : ℕ, D^K ≤ y → ∀ b : ℕ, ∃ a : ℕ,
      a.Prime ∧ a ≠ b ∧ y < a ∧ D*a ≤ (D+1)*y)
    (ov : Odd v) (ox : Odd x) (start : midCount v < m)
    (par : Odd m ↔ Odd (midCount v)) (stop : m ≤ midCount (v*x^2))
    (size : 2*(v*x^2) ≤ D) :
    ∃ y : ℕ, Odd y ∧ midCount y = m ∧ y ≤ D^(4*K+11) := by
  obtain ⟨s,p,k,os,small,hk,eq,h⟩ := crossing ov start par x ox stop
  have sp := odd_pos os
  have sd : 2*s ≤ D := by omega
  obtain ⟨t,tp,ts,count⟩ := window os hk h
  obtain ⟨a,b,ha,hb,ne,da,db,ac,bc,lo,hi⟩ :=
    choose_ratio hK short sp sd tp (ts.trans_le sd)
  have oa := ha.odd_of_ne_two (by omega)
  have ob := hb.odd_of_ne_two (by omega)
  refine ⟨a^2*(b^2*s),oa.pow.mul (ob.pow.mul os),?_,?_⟩
  · rw [ratio_count os ha hb ne (sd.trans_lt da) (sd.trans_lt db) lo hi,count,eq]
  · calc
      _ ≤ (D^(K+3))^2*((D^(K+2))^2*D) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ac 2)
          (Nat.mul_le_mul (Nat.pow_le_pow_left bc 2) (by omega))
      _ = _ := by
        rw [← pow_mul,← pow_mul,← pow_succ,← pow_add]
        congr 1
        omega


-- Disjoint intervals supply r distinct odd primes at polynomial cost.
private lemma seed {K r : ℕ} (hr : 2 ≤ r)
    (short : ∀ x : ℕ, (2*r)^K ≤ x → ∀ b : ℕ, ∃ a : ℕ,
      a.Prime ∧ a ≠ b ∧ x < a ∧ 2*r*a ≤ (2*r+1)*x) :
    ∃ x : ℕ, Odd x ∧ 2^r ≤ x.divisors.card ∧ x ≤ (2*r)^((K+1)*r) := by
  let L := (2*r)^K
  have lp : 0 < L := by dsimp [L]; positivity
  have pick (i : Fin r) : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      (r+i.val)*L < p ∧ p ≤ (r+i.val+1)*L := by
    obtain ⟨p,hp,ne,lo,hi⟩ := short ((r+i.val)*L) (Nat.le_mul_of_pos_left L (by omega)) 2
    refine ⟨p,hp,ne,lo,Nat.le_of_mul_le_mul_left ?_ (show 0 < 2*r by omega)⟩
    have cap := Nat.mul_le_mul_right L (show r+i.val ≤ 2*r by omega)
    nlinarith only [cap,hi]
  choose f spec using pick
  have strict : StrictMono f := by
    intro i j ij
    have ord : i.val < j.val := ij
    exact (spec i).2.2.2.trans_lt ((Nat.mul_le_mul_right L
      (show r+i.val+1 ≤ r+j.val by omega)).trans_lt (spec j).2.2.1)
  let S := Finset.univ.image f
  have size : S.card = r := by simp [S,Finset.card_image_of_injective _ strict.injective]
  have primes (p : ℕ) (h : p ∈ S) : p.Prime ∧ Odd p ∧ p ≤ (2*r)^(K+1) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp,ne,_,cap⟩ := spec i
    rw [pow_succ',show (2*r)^K = L from rfl]
    exact ⟨hp,hp.odd_of_ne_two ne,cap.trans (Nat.mul_le_mul_right _ (by omega))⟩
  let x := ∏ p ∈ S, p
  have ox : Odd x := by
    apply Finset.prod_induction (s:=S) (fun p : ℕ => p) (fun z : ℕ => Odd z) (fun _ _ => Odd.mul) (by decide)
    exact fun p hp => (primes p hp).2.1
  have fac : x.primeFactors = S := Nat.primeFactors_prod fun p hp => (primes p hp).1
  refine ⟨x,ox,?_,?_⟩
  · rw [Nat.card_divisors (odd_pos ox).ne',fac]
    calc
      _ = ∏ _p ∈ S, 2 := by simp [size]
      _ ≤ _ := by
        apply Finset.prod_le_prod'
        intro p hp
        have dvd := (Nat.mem_primeFactors.mp (show p ∈ x.primeFactors by rwa [fac])).2.1
        have pos := (primes p hp).1.factorization_pos_of_dvd (odd_pos ox).ne' dvd
        omega
  · calc
      x ≤ ∏ _p ∈ S, (2*r)^(K+1) := Finset.prod_le_prod' fun p hp => (primes p hp).2.2
      _ = _ := by simp [size,pow_mul]

private lemma eight_lt_pow {k : ℕ} (hk : 8 ≤ k) : 8*k < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega


-- A witness of size exp(O(log m * log log m)) for EVERY sufficiently
-- large m. The seed has many divisors, translated_bound puts enough of
-- them near the middle, and interpolation makes the count exact.
theorem small_witness (shortIntervals : H1) :
    ∃ C M : ℕ, 1 ≤ C ∧ ∀ m : ℕ, M ≤ m →
      ∃ y : ℕ, Odd y ∧ midCount y = m ∧
        y ≤ (8*(Nat.log 2 m + 1))^(C*(Nat.log 2 m + 1)) := by
  obtain ⟨K,hK,short⟩ := shortIntervals
  refine ⟨(8*(K+1)+1)*(4*K+11),2^(K+8),by nlinarith,?_⟩
  intro m hm
  let k := Nat.log 2 m + 1
  have large : K+8 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm
  have hk : K+1 ≤ k := by dsimp [k]; omega
  have k8 : 8 ≤ k := by dsimp [k]; omega
  have m3 : 3 ≤ m := le_trans (by decide : 3 ≤ 2^8)
    ((Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ K+8)).trans hm)
  have ceiling : m < 2^k := Nat.lt_pow_succ_log_self (by decide) m
  have base : ∃ u v : ℕ, 0 < u ∧ u ∣ v ∧ u^2 ≤ v ∧ v ≤ 2*u^2 ∧ Odd v ∧
      2*v ≤ 8*k ∧ midCount v < m ∧ (Odd m ↔ Odd (midCount v)) := by
    by_cases h : Odd m
    · refine ⟨1,1,by decide,by decide,by decide,by decide,by decide,by omega,?_,?_⟩
      · rw [show midCount 1 = 1 by decide]; omega
      · exact iff_of_true h (by decide)
    · refine ⟨3,15,by decide,by decide,by decide,by decide,by decide,by omega,?_,?_⟩
      · rw [show midCount 15 = 2 by decide]; omega
      · exact iff_of_false h (by decide)
  obtain ⟨u,v,up,uv,lower,upper,ov,vc,start,par⟩ := base
  obtain ⟨x,ox,many,xc⟩ := seed (r:=4*k) (by omega) (short (2*(4*k)) (by omega))
  rw [show 2*(4*k) = 8*k by omega] at xc
  have xp := odd_pos ox
  have sq : x^2 ≤ (8*k)^((K+1)*(8*k)) := by
    have := Nat.pow_le_pow_left xc 2
    rwa [← pow_mul,show (K+1)*(4*k)*2 = (K+1)*(8*k) by ring] at this
  let h := (8*k)^3
  have top : x^2 ≤ 2^h := by
    calc
      _ ≤ (2^(8*k))^((K+1)*(8*k)) := sq.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(8*k*((K+1)*(8*k))) := (pow_mul _ _ _).symm
      _ ≤ 2^h := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show h = 8*k*(8*k*(8*k)) by dsimp [h];ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have mass := many.trans (translated_bound up uv lower upper xp top)
  have cost : h+1 ≤ 2^(3*k) := by
    rw [Nat.mul_comm 3 k,pow_mul]
    exact Nat.pow_lt_pow_left (eight_lt_pow k8) (by decide)
  have stop : m ≤ midCount (v*x^2) := by
    by_contra! bad
    have impossible := mass.trans_lt ((Nat.mul_lt_mul_of_pos_left
      (bad.trans ceiling) (by omega : 0 < h+1)).trans_le (Nat.mul_le_mul_right _ cost))
    rw [← pow_add,show 3*k+k = 4*k by omega] at impossible
    exact (lt_irrefl _) impossible
  let D := (8*k)^((8*(K+1)+1)*k)
  have size : 2*(v*x^2) ≤ D := by
    rw [← Nat.mul_assoc]
    calc
      _ ≤ 8*k*(8*k)^((K+1)*(8*k)) := Nat.mul_le_mul vc sq
      _ = (8*k)^((K+1)*(8*k)+1) := (pow_succ' _ _).symm
      _ ≤ D := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have d2 : 2 ≤ D := (Nat.le_mul_of_pos_right _ (odd_pos (ov.mul (ox.pow (n:=2))))).trans size
  obtain ⟨y,oy,cy,ys⟩ := interpolate hK (short D d2) ov ox start par stop size
  refine ⟨y,oy,cy,?_⟩
  dsimp only [D] at ys
  rw [← pow_mul,show (8*(K+1)+1)*k*(4*K+11) = (8*(K+1)+1)*(4*K+11)*k by ring] at ys
  exact ys


-- The small primes below 2^j account for at most k/4 bits of the
-- divisor count, where 2^(2*j) ≤ k < 2^(2*j+2).
private lemma tiny_budget {j : ℕ} (hj : 10 ≤ j) : 40*j ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

private lemma prime_product_le {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ≤ n := by
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hs
      intro p hp _
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

private lemma exponent_bits {L : ℕ} (hl : 0 < L) (e : ℕ) :
    e+1 ≤ 2^(L+e/L) := by
  have div := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (e/L))
  rw [pow_add]
  exact (show e+1 ≤ (e/L+1)*L from div).trans (by
    rw [Nat.mul_comm (e/L+1)]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self)


-- A large divisor count with this size bound requires many distinct
-- primes above the cutoff. Small primes and high exponents cannot by
-- themselves supply enough divisors.
lemma large_support {n C k j : ℕ} (hn : 0 < n) (hc : 1 ≤ C) (ck : C ≤ k)
    (hj : 10 ≤ j) (low : 2^j * 2^j ≤ k) (high : 8*k ≤ (2^j)^3)
    (sz : n ≤ (8*k)^(C*k)) (mass : 2^k ≤ 2*n.divisors.card) :
    k ≤ 4*(12*C)*(n.primeFactors.filter (fun p => ¬ p < 2^j)).card := by
  let A := n.primeFactors.filter (fun p => p < 2^j)
  let B := n.primeFactors.filter (fun p => ¬ p < 2^j)
  let L := 12*C
  have lp : 0 < L := by dsimp [L]; omega
  have kp : 0 < k := by omega
  have cut : 1 < 2^j := one_lt_pow₀ (by decide) (by omega)
  have k4 : 4 ≤ k := le_trans (Nat.mul_le_mul cut cut) low
  have ac : A.card ≤ 2^j := by
    have sub : A ⊆ Finset.range (2^j) := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card sub
  have small : 4*(10*j*A.card) ≤ k := by
    rw [show 4*(10*j*A.card) = 40*j*A.card by ring]
    exact (Nat.mul_le_mul (tiny_budget hj) ac).trans low
  have norm : n ≤ (2^j)^(3*(C*k)) := by
    rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left high _)
  have upper : n ≤ 2^(8*k*(C*k)) := by
    rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have bits : 8*k*(C*k) < 2^(10*j) := by
    have kk : k ≤ (2^j)^3 := by omega
    calc
      _ ≤ (2^j)^3*((2^j)^3*(2^j)^3) := Nat.mul_le_mul high (Nat.mul_le_mul (ck.trans kk) kk)
      _ < 2^(10*j) := by
        rw [←pow_add,←pow_add,←pow_mul]
        apply Nat.pow_lt_pow_right (by decide)
        omega
  have left : (∏ p ∈ A, (n.factorization p+1)) ≤ 2^(10*j*A.card) := by
    rw [pow_mul,← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have eb := (Nat.pow_le_pow_left pp.two_le (n.factorization p)).trans
      ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans upper)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp eb
    omega
  have budget : (∑ p ∈ B, n.factorization p) ≤ 3*(C*k) := by
    apply (Nat.pow_le_pow_iff_right cut).mp
    rw [← Finset.prod_pow_eq_pow_sum]
    refine le_trans ?_ ((prime_product_le hn B (show B ⊆ n.primeFactors from
      Finset.filter_subset _ _)).trans norm)
    apply Finset.prod_le_prod'
    intro p hp
    exact Nat.pow_le_pow_left (le_of_not_gt (Finset.mem_filter.mp hp).2) _
  let Q := ∑ p ∈ B, n.factorization p / L
  have qb : 4*Q ≤ k := by
    have h : L*Q ≤ 3*(C*k) := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum (fun p _ => Nat.mul_div_le (n.factorization p) L)) budget
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*C by omega)
    dsimp only [L] at h
    nlinarith only [h]
  have right : (∏ p ∈ B, (n.factorization p+1)) ≤ 2^(L*B.card + Q) := by
    calc
      _ ≤ ∏ p ∈ B, 2^(L+n.factorization p/L) :=
        Finset.prod_le_prod' fun p _ => exponent_bits lp _
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,Finset.sum_const,
          smul_eq_mul,Nat.mul_comm B.card]
  have total : n.divisors.card ≤ 2^(10*j*A.card + (L*B.card+Q)) := by
    rw [Nat.card_divisors hn.ne',← Finset.prod_filter_mul_prod_filter_not
      n.primeFactors (fun p => p < 2^j),pow_add]
    exact Nat.mul_le_mul left right
  have endpt := mass.trans (Nat.mul_le_mul_left 2 total)
  rw [← pow_succ'] at endpt
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp endpt
  change k ≤ 4*L*B.card
  rw [Nat.mul_assoc]
  omega


-- Discard the few prime powers that are too expensive. Among the
-- remaining primes a single bounded exponent occurs many times.
private lemma moderate {n C k j : ℕ} (hn : 0 < n) (hc : 1 ≤ C) (ck : C ≤ k)
    (hj : 10 ≤ j) (low : 2^j * 2^j ≤ k) (high : 8*k ≤ (2^j)^3)
    (sz : n ≤ (8*k)^(C*k)) (mass : 2^k ≤ 2*n.divisors.card) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 3*(96*C*C) ∧
      k ≤ 96*C*(3*(96*C*C)+1)*(n.primeFactors.filter (fun p =>
        8*k ≤ p^3 ∧ p^e ≤ (8*k)^(96*C*C) ∧ n.factorization p = e)).card := by
  classical
  let R := 96*C*C
  let B := n.primeFactors.filter (fun p => ¬ p < 2^j)
  let cheap (p : ℕ) := p^n.factorization p ≤ (8*k)^R
  let U := B.filter cheap
  let V := B.filter (fun p => ¬ cheap p)
  have kp : 0 < k := by omega
  have b1 : 1 < 8*k := by omega
  have almost : R*V.card ≤ C*k := by
    apply (Nat.pow_le_pow_iff_right b1).mp
    calc
      _ = ∏ _p ∈ V, (8*k)^R := by rw [Finset.prod_const,pow_mul]
      _ ≤ ∏ p ∈ V, p^n.factorization p := by
        apply Finset.prod_le_prod'
        exact fun p hp => (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _ ≤ n := prime_product_le hn V (fun _ hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      _ ≤ _ := sz
  have few : 96*C*V.card ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C by omega)
    dsimp [R] at almost
    nlinarith only [almost]
  have many : k ≤ 96*C*U.card := by
    have parts : U.card + V.card = B.card := Finset.card_filter_add_card_filter_not _
    have mainbound : k ≤ 4*(12*C)*B.card := large_support hn hc ck hj low high sz mass
    rw [← parts] at mainbound
    nlinarith only [mainbound,few]
  have good (p : ℕ) (hp : p ∈ U) :
      p ∈ n.primeFactors ∧ 8*k ≤ p^3 ∧ p^n.factorization p ≤ (8*k)^R ∧
        0 < n.factorization p ∧ n.factorization p ≤ 3*R := by
    obtain ⟨hb,cost⟩ := Finset.mem_filter.mp hp
    obtain ⟨mem,cut⟩ := Finset.mem_filter.mp hb
    have pp := Nat.prime_of_mem_primeFactors mem
    have lower := high.trans (Nat.pow_le_pow_left (le_of_not_gt cut) 3)
    refine ⟨mem,lower,cost,pp.factorization_pos_of_dvd hn.ne' (Nat.mem_primeFactors.mp mem).2.1,?_⟩
    apply (Nat.pow_le_pow_iff_right pp.one_lt).mp
    rw [pow_mul]
    exact le_trans cost (Nat.pow_le_pow_left lower R)
  let T := Finset.range (3*R+1)
  let F (e : ℕ) := U.filter (fun p => n.factorization p = e)
  have decomp : U.card = ∑ e ∈ T, (F e).card :=
    Finset.card_eq_sum_card_fiberwise (f:=fun p => n.factorization p)
      (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (good p hp).2.2.2.2))
  obtain ⟨e,he,best⟩ := Finset.exists_max_image T (fun e => (F e).card)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have cover : U.card ≤ (3*R+1)*(F e).card := by
    rw [decomp]
    exact (Finset.sum_le_sum (s:=T) (fun i hi => best i hi)).trans
      (by simp [T])
  have lots := many.trans (Nat.mul_le_mul_left _ cover)
  rw [← Nat.mul_assoc] at lots
  have nonempty : 0 < (F e).card := by
    by_contra! h
    rw [show (F e).card = 0 by omega, Nat.mul_zero] at lots
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp nonempty
  obtain ⟨hu,ep⟩ := Finset.mem_filter.mp hp
  refine ⟨e,ep ▸ (good p hu).2.2.2.1,ep ▸ (good p hu).2.2.2.2,
    lots.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro q hq
  obtain ⟨uq,eq⟩ := Finset.mem_filter.mp hq
  obtain ⟨mem,lower,cost,_⟩ := good q uq
  exact Finset.mem_filter.mpr ⟨mem,lower,by rwa [← eq],eq⟩


-- In a minimum with positive count, no prime divides every middle
-- divisor. Otherwise it divides both members of each pair, and removing
-- its square loses no pairs.
theorem avoids_each_prime {n : ℕ} (onum : Odd n) (pos : 0 < midCount n)
    (least : ∀ y, Odd y → midCount y = midCount n → n ≤ y)
    (p : ℕ) (hp : p ∈ n.primeFactors) :
    ∃ d ∈ n.divisors, ¬ p ∣ d ∧ n ≤ 2*d^2 ∧ d^2 < 2*n := by
  by_contra miss
  let D := n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n)
  have forced (d : ℕ) (hd : d ∈ D) : p ∣ d := by
    obtain ⟨mem,bal⟩ := Finset.mem_filter.mp hd
    exact Classical.byContradiction fun h => miss ⟨d,mem,h,bal⟩
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < D.card from pos)
  have div := Nat.mul_dvd_mul (forced d hd) (forced (n/d) (swap onum hd).1)
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1,← pow_two] at div
  obtain ⟨s,eq⟩ := div
  have pp := Nat.prime_of_mem_primeFactors hp
  have os := (Nat.odd_mul.mp (eq ▸ onum : Odd (p^2*s))).2
  have op : Odd p := by
    have := (Nat.odd_mul.mp (eq ▸ onum : Odd (p^2*s))).1
    rw [pow_two] at this
    exact (Nat.odd_mul.mp this).1
  have same : midCount s = midCount n := by
    rw [eq,square_step pp op os]
    suffices (s.divisors.filter (fun d => ¬ p ∣ d ∧ p^2*s ≤ 2*d^2 ∧ d^2 < 2*(p^2*s))).card = 0 by
      omega
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨mem,nd,bal⟩ := Finset.mem_filter.mp hu
    apply nd
    apply forced
    unfold D
    rw [eq]
    exact Finset.mem_filter.mpr ⟨Nat.divisors_subset_of_dvd
      (Nat.mul_pos (pow_pos pp.pos 2) (odd_pos os)).ne' (dvd_mul_left _ _) mem,bal⟩
  have lt := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ pp.one_lt (by decide : 2 ≠ 0)) (odd_pos os)
  rw [one_mul,←eq] at lt
  exact lt.not_ge (least s os same)


-- The remaining problem may be treated separately for each fixed
-- exponent e. With k the bit length of the count, at least k/A prime
-- factors have that exponent and lie in a polynomial range in k.
def H2 : Prop :=
  ∀ i A e : ℕ, 0 < e → ∃ B : ℕ, ∀ n k : ℕ,
    Odd n → 4 ≤ n.primeFactors.card → B ≤ midCount n →
    k = Nat.log 2 (midCount n) + 1 → n ≤ (8*k)^(A*k) →
    k ≤ A*(n.primeFactors.filter (fun p =>
      8*k ≤ p^3 ∧ p^e ≤ (8*k)^A ∧ n.factorization p = e)).card →
    (∀ p ∈ n.primeFactors, ∃ d ∈ n.divisors, ¬ p ∣ d ∧ n ≤ 2*d^2 ∧ d^2 < 2*n) →
    n < 15^(midCount n-1) →
    (∀ p f s : ℕ, p.Prime → 0 < f → n = p^f*s → p^f ≤ 2*s ∧ midCount n ≤ s.divisors.card) →
    (∀ j < i, Nat.nth Nat.Prime (j+1) ∣ n) → ¬ Nat.nth Nat.Prime (i+1) ∣ n →
    ∃ y < n, Odd y ∧ midCount y = midCount n

theorem main : H1 → H2 → OMA.R_oeis_a354385_R1.H2 := by
  intro short dense i
  obtain ⟨C,M,hc,witness⟩ := small_witness short
  let R := 96*C*C
  let A := max (max C R) (96*C*(3*R+1))
  have ca : C ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have ra : R ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have fa : 96*C*(3*R+1) ≤ A := le_max_right _ _
  choose threshold denseCase using fun t : ℕ => dense i A (t+1) (Nat.succ_pos t)
  let bound := (Finset.range (3*R)).sup threshold
  refine ⟨max bound (max M (2^(C+2^20))),?_⟩
  intro n onum support big top balanced prev miss
  by_contra fail
  have least (y : ℕ) (oy : Odd y) (eq : midCount y = midCount n) : n ≤ y :=
    le_of_not_gt fun h => fail ⟨y,h,oy,eq⟩
  let k := Nat.log 2 (midCount n)+1
  have start : 2^(C+2^20) ≤ midCount n := by omega
  have pos : 0 < midCount n := lt_of_lt_of_le (by positivity) start
  have lg := Nat.le_log_of_pow_le (by decide : 1 < 2) start
  have ck : C ≤ k := by dsimp [k]; omega
  have large : 2^20 ≤ k := by dsimp [k]; omega
  have kp : 0 < k := by omega
  obtain ⟨y,oy,eq,ys⟩ := witness (midCount n) (by omega)
  have sz : n ≤ (8*k)^(C*k) := (least y oy eq).trans ys
  have mass : 2^k ≤ 2*n.divisors.card := by
    dsimp only [k]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self 2 pos.ne').trans
      (show midCount n ≤ n.divisors.card from Finset.card_le_card (Finset.filter_subset _ _)))
  let j := Nat.log 2 k / 2
  have lgk := Nat.le_log_of_pow_le (by decide : 1 < 2) large
  have hj : 10 ≤ j := by dsimp [j]; omega
  have low : 2^j * 2^j ≤ k := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [j];omega)).trans
      (Nat.pow_log_le_self 2 kp.ne')
  have high : 8*k ≤ (2^j)^3 := by
    calc
      _ ≤ 2^3 * 2^(Nat.log 2 k + 1) :=
        Nat.mul_le_mul_left 8 (Nat.lt_pow_succ_log_self (by decide) k).le
      _ ≤ _ := by
        rw [←pow_add,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by dsimp [j];omega)
  obtain ⟨e,ep,eb,freq⟩ := moderate (odd_pos onum) hc ck hj low high sz mass
  have compact : n ≤ (8*k)^(A*k) :=
    sz.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ ca))
  have common : k ≤ A*(n.primeFactors.filter (fun p =>
      8*k ≤ p^3 ∧ p^e ≤ (8*k)^A ∧ n.factorization p = e)).card := by
    refine freq.trans (Nat.mul_le_mul fa (Finset.card_le_card ?_))
    intro p hp
    obtain ⟨mem,lo,hi,ex⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨mem,lo,hi.trans (Nat.pow_le_pow_right (by omega) ra),ex⟩
  cases e with
  | zero => omega
  | succ t =>
    have et : t ∈ Finset.range (3*R) := Finset.mem_range.mpr eb
    have th : threshold t ≤ bound := Finset.le_sup et
    exact fail (denseCase t n k onum support (by omega) rfl compact common
      (avoids_each_prime onum pos least) top balanced prev miss)

end OMA.R_oeis_a354385_R1_H2_R1

