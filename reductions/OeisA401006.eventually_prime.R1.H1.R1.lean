import OMAReductions.R_OeisA401006_eventually_prime_R1

/-! Every orbit enters the integers coprime to 30 in at most five steps unless it
hits a prime first. An orbit stays coprime to 10 after first entering that set.
From the smaller set, count prime factors with multiplicity as a return rank. -/

namespace OMA.R_OeisA401006_eventually_prime_R1_H1_R1
open OeisA401006 Function

/-- A prime or a point coprime to 30 is visited within five steps. -/
def H1 : Prop := ∀ n : ℕ, 2≤n → ∃ t≤5,
  ((a^[t]) n).Prime ∨ ((a^[t]) n).Coprime 30

/-- Before reaching a prime or a semiprime, find a return with fewer prime factors.
A terminal point can lie outside the integers coprime to 30. -/
def H2 : Prop := ∀ n : ℕ, 2≤n → n.Coprime 30 → 3≤n.primeFactorsList.length →
  ∃ t : ℕ, let m := (a^[t]) n
           m.primeFactorsList.length < n.primeFactorsList.length ∧
           (m.Coprime 30 ∨ m.primeFactorsList.length ≤ 2)

theorem digit_pos {p : ℕ} (hp : p≠0) : 0<decimalDigitCount p := by
  have h := Nat.lt_base_pow_length_digits (b:=10) (m:=p) (by decide)
  simp only [decimalDigitCount,if_neg hp]
  by_contra! z
  simp [Nat.eq_zero_of_le_zero z] at h
  omega

theorem at_prime {n p m : ℕ} (hn : 1<n) (np : ¬n.Prime) (eqp : n.maxPrimeFac=p)
    (eqn : n=m*p) : a n = m * 10^decimalDigitCount p + p := by
  have pp : p.Prime := eqp ▸ Nat.prime_maxPrimeFac_of_one_lt n hn
  rw [a,if_neg (not_le.mpr hn),if_neg np,eqp,decimalAppend,eqn,Nat.mul_div_cancel _ pp.pos]

lemma cop10 {n : ℕ} : n.Coprime 10 ↔ ¬2∣n ∧ ¬5∣n := by
  rw [show 10=2*5 by decide,Nat.coprime_mul_iff_right,Nat.coprime_comm (n:=n) (m:=2),
    Nat.coprime_comm (n:=n) (m:=5),Nat.prime_two.coprime_iff_not_dvd,
    (by decide : Nat.Prime 5).coprime_iff_not_dvd]

theorem good_max {n : ℕ} (hn : 1<n) (n2 : n.maxPrimeFac≠2) (n5 : n.maxPrimeFac≠5) :
    (a n).Coprime 10 := by
  have pp := Nat.prime_maxPrimeFac_of_one_lt n hn
  have elim (p : ℕ) (pr : p.Prime) (small : p∣10) (ne : n.maxPrimeFac≠p) : ¬p∣a n := by
    by_cases pn : n.Prime
    · rw [a_prime pn,←pn.maxPrimeFac_eq_self]
      exact fun d=>ne ((Nat.prime_dvd_prime_iff_eq pr pp).mp d).symm
    let m := n/n.maxPrimeFac
    have b := at_prime hn pn rfl (Nat.div_mul_cancel Nat.maxPrimeFac_dvd).symm
    rw [b]
    have d : p ∣ n/n.maxPrimeFac * 10^decimalDigitCount n.maxPrimeFac :=
      dvd_mul_of_dvd_right (small.trans (dvd_pow_self _ (digit_pos pp.ne_zero).ne')) _
    exact fun h=>ne ((Nat.prime_dvd_prime_iff_eq pr pp).mp ((Nat.dvd_add_right d).mp h)).symm
  exact cop10.mpr ⟨elim 2 (by decide) (by decide) n2,elim 5 (by decide) (by decide) n5⟩

theorem invariant {n : ℕ} (hn : 1<n) (unit : n.Coprime 10) : (a n).Coprime 10 := by
  obtain ⟨n2,n5⟩ := cop10.mp unit
  apply good_max hn
  · intro h; exact n2 (h ▸ Nat.maxPrimeFac_dvd (n:=n))
  · intro h; exact n5 (h ▸ Nat.maxPrimeFac_dvd (n:=n))

theorem step_ge {n : ℕ} (hn : 1<n) : n≤a n := by
  by_cases p : n.Prime
  · rw [a_prime p]
  · exact (lt_a_of_not_prime hn p).le

theorem iter_ge {n : ℕ} (hn : 1<n) (t : ℕ) : n≤(a^[t]) n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (step_ge (hn.trans_le ih))

theorem smooth_factors {v : ℕ} (hv : 1<v) (odd : ¬2∣v) (cap : v.maxPrimeFac≤5)
    {p : ℕ} (hp : p.Prime) (pd : p∣v) : p=3 ∨ p=5 := by
  have le := (Nat.le_maxPrimeFac (show v≠0 by omega) hp pd).trans cap
  have n2 : p≠2 := fun h=>odd (h ▸ pd)
  have n4 : p≠4 := fun h=>(by decide : ¬Nat.Prime 4) (h ▸ hp)
  have := hp.two_le
  omega

theorem three_powers (k : ℕ) : 3^k%20=1 ∨ 3^k%20=3 ∨ 3^k%20=9 ∨ 3^k%20=7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

/-- An odd 5-smooth number above one and its double plus one cannot both be 5-smooth. -/
theorem smooth_pair {x : ℕ} (hx : 1<x) (odd : ¬2∣x) :
    5<x.maxPrimeFac ∨ 5<(2*x+1).maxPrimeFac := by
  by_contra! caps
  let y := 2*x+1
  have hy : 1<y := by dsimp [y]; omega
  have ymod : y%4=3 := by dsimp [y]; omega
  have yf := @smooth_factors y hy (by dsimp [y]; omega) caps.2
  have three : 3∣y := by
    by_contra n3
    have pow := Nat.eq_prime_pow_of_unique_prime_dvd (show y≠0 by omega)
      (fun h d => (yf h d).resolve_left (fun e=>n3 (e ▸ d)))
    have md : 5 ^ y.primeFactorsList.length ≡ 1 [MOD 4] := by
      simpa using (show 5 ≡ 1 [MOD 4] by decide).pow y.primeFactorsList.length
    change 5 ^ y.primeFactorsList.length % 4 = 1 at md
    rw [←pow] at md
    omega
  have n3x : ¬3∣x := by dsimp [y] at three; omega
  have dp := Nat.minFac_dvd x
  have d5 : 5∣x := by
    have eq := (smooth_factors hx odd caps.1 (Nat.minFac_prime (by omega)) dp).resolve_left
      (fun e=>n3x (e ▸ dp))
    exact eq ▸ dp
  have n5y : ¬5∣y := by dsimp [y]; omega
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd (show y≠0 by omega)
    (fun h d => (yf h d).resolve_right (fun e=>n5y (e ▸ d)))
  have res := three_powers y.primeFactorsList.length
  rw [←pow] at res
  dsimp [y] at res
  omega

theorem five_run {m : ℕ} (hm : 1 < m) :
    ∃ t≤3, ((a^[t]) (5*m)).Prime ∨ ((a^[t]) (5*m)).Coprime 10 := by
  by_contra! fail
  let g := fun b : ℕ => 2*b+1
  let u := fun i : ℕ => (g^[i]) m
  have step (i : ℕ) : u (i+1)=2*u i+1 := iterate_succ_apply' _ _ _
  have gt (i : ℕ) : 1<u i := by
    induction i with
    | zero => exact hm
    | succ j ih => rw [step]; omega
  have controls (j : ℕ) (hj : j≤2) (e : (a^[j]) (5*m)=5*u j) : (5*u j).maxPrimeFac=5 := by
    have nd := (fail (j+1) (by omega)).2
    rw [iterate_succ_apply',e] at nd
    have pos : 1<5*u j := by have := gt j; omega
    have le := Nat.le_maxPrimeFac (by omega : 5*u j≠0) (by decide : Nat.Prime 5) (dvd_mul_right 5 _)
    by_contra ne
    exact nd (good_max pos (by omega) ne)
  have orbit (j : ℕ) (hj : j≤2) : (a^[j]) (5*m)=5*u j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have e := ih (by omega)
      have np := (fail j (by omega)).1
      rw [e] at np
      rw [iterate_succ_apply', e, step,
        at_prime (by have := gt j; omega) np (controls j (by omega) e) (Nat.mul_comm 5 _)]
      change u j*10+5=5*(2*u j+1)
      omega
  have cap (j : ℕ) (hj : j≤2) : (u j).maxPrimeFac≤5 := by
    have h := controls j hj (orbit j hj)
    rw [Nat.maxPrimeFac_mul (by decide) (by have := gt j; omega)] at h
    exact (le_max_right _ _).trans h.le
  have odd : ¬2∣u 1 := by rw [step]; omega
  rcases smooth_pair (gt 1) odd with h|h
  · exact (Nat.not_lt_of_ge (cap 1 (by decide))) h
  · rw [←step] at h
    exact (Nat.not_lt_of_ge (cap 2 (by decide))) h

theorem ten_entry {n : ℕ} (hn : 1<n) :
    ∃ t≤3, ((a^[t]) n).Prime ∨ ((a^[t]) n).Coprime 10 := by
  by_cases pr : n.Prime
  · exact ⟨0,by decide,Or.inl pr⟩
  let p := n.maxPrimeFac
  let m := n/p
  have pp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt n hn
  have e : n=m*p := (Nat.div_mul_cancel Nat.maxPrimeFac_dvd).symm
  have hm : 1 < m := by
    have pos : 0 < m := Nat.div_pos Nat.maxPrimeFac_le pp.pos
    apply lt_of_le_of_ne (Nat.succ_le_of_lt pos)
    intro one
    change 1=m at one
    rw [←one,one_mul] at e
    exact pr (e ▸ pp)
  by_cases p5 : p=5
  · have ne : n=5*m := by rw [e,p5,Nat.mul_comm]
    rw [ne]
    exact five_run hm
  by_cases p2 : p=2
  · have q := Nat.minFac_prime (show m≠1 by omega)
    have d := Nat.minFac_dvd m
    have bound := Nat.le_maxPrimeFac (show n≠0 by omega) q
      (show m.minFac∣n by rw [e]; exact dvd_mul_of_dvd_left d p)
    change m.minFac≤p at bound
    have val : m.minFac=2 := by have := q.two_le; omega
    have dm : 2∣m := val ▸ d
    have even : ¬ 2∣5*m+1 := by omega
    have neq5 : ¬5∣5*m+1 := by omega
    have q' := Nat.minFac_prime (show 5*m+1≠1 by omega)
    have dv := Nat.minFac_dvd (5*m+1)
    have big : 2<(5*m+1).minFac := by
      have := q'.two_le
      by_contra! h
      rw [show (5*m+1).minFac=2 by omega] at dv
      exact even dv
    have step : a n=2*(5*m+1) := by
      rw [at_prime hn pr (show n.maxPrimeFac=2 from p2) (e.trans (by rw [p2]))]
      change m*10+2=2*(5*m+1)
      omega
    have la := Nat.le_maxPrimeFac (show 2*(5*m+1)≠0 by omega) q' (dvd_mul_of_dvd_right dv 2)
    have n5 : (2*(5*m+1)).maxPrimeFac ≠5 := by
      intro h
      have hd := Nat.maxPrimeFac_dvd (n:=2*(5*m+1))
      rw [h] at hd
      omega
    refine ⟨2,by decide,Or.inr ?_⟩
    change (a (a n)).Coprime 10
    rw [step]
    exact good_max (by omega) (by omega) n5
  exact ⟨1,by decide,Or.inr (good_max hn p2 p5)⟩

theorem three_factor {n : ℕ} (hn : 1<n) (np : ¬n.Prime) (three : 3∣n)
    (not3 : n.maxPrimeFac≠3) : ¬3∣a n := by
  let p := n.maxPrimeFac
  let m := n/p
  have pp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt n hn
  have e : n=m*p := (Nat.div_mul_cancel Nat.maxPrimeFac_dvd).symm
  have nd : ¬3∣p := fun d=>not3 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d).symm
  have dm : 3∣m := ((by decide : Nat.Prime 3).dvd_mul.mp (e ▸ three)).resolve_right nd
  rw [at_prime hn np rfl e]
  exact fun d=>nd ((Nat.dvd_add_right (dvd_mul_of_dvd_left dm _)).mp d)

theorem three_block {n : ℕ} (hn : 1<n) (unit : n.Coprime 10) (three : 3∣n)
    (np : ¬n.Prime) (p3 : n.maxPrimeFac=3) : (a n).maxPrimeFac≠3 := by
  have all3 (d : ℕ) (hd : d∣n) (big : 1<d) : 3∣d := by
    have pr := Nat.minFac_prime (show d≠1 by omega)
    have dp := Nat.minFac_dvd d
    have le := Nat.le_maxPrimeFac (show n≠0 by omega) pr (dp.trans hd)
    have ne : d.minFac≠2 := by
      intro h
      rw [h] at dp
      exact (cop10.mp unit).1 (dp.trans hd)
    have := pr.two_le
    rw [show d.minFac=3 by omega] at dp
    exact dp
  obtain ⟨m,hm⟩ := three
  have nm : n=m*3 := hm.trans (Nat.mul_comm 3 m)
  have mbig : 1 < m := by
    by_contra! h
    rcases (show m=0 ∨ m=1 by omega) with h|h <;> rw [h] at hm <;> norm_num at hm
    · omega
    · exact np (hm ▸ (by decide : Nat.Prime 3))
  obtain ⟨b,mb⟩ := all3 m (by rw [nm]; exact dvd_mul_right _ _) mbig
  have bx : b∣n := by rw [nm,mb]; exact (dvd_mul_left b 3).trans (dvd_mul_right _ 3)
  have bn : 0<b := by omega
  have nr : ¬3∣10*b+1 := by
    by_cases bo : b=1
    · rw [bo]; decide
    · have := all3 b bx (by omega)
      omega
  have newv : a n=3*(10*b+1) := by
    rw [at_prime hn np p3 nm,mb]
    change 3*b*10+3=3*(10*b+1)
    omega
  intro p
  have qr := Nat.minFac_prime (show 10*b+1≠1 by omega)
  have qd := Nat.minFac_dvd (10*b+1)
  have hi := Nat.le_maxPrimeFac (show a n≠0 by omega) qr
    (show (10*b+1).minFac∣a n by rw [newv]; exact dvd_mul_of_dvd_right qd 3)
  rw [p] at hi
  have := qr.two_le
  rcases (show (10*b+1).minFac=2 ∨ (10*b+1).minFac=3 by omega) with h|h
  · rw [h] at qd; omega
  · rw [h] at qd; exact nr qd

theorem unit30 {n : ℕ} (hn : 1<n) (unit : n.Coprime 10) :
    ∃ t≤2, ((a^[t]) n).Prime ∨ ((a^[t]) n).Coprime 30 := by
  have mk {k : ℕ} (h : k.Coprime 10) (d : ¬3∣k) : k.Coprime 30 := by
    rw [show 30=3*10 by decide,Nat.coprime_mul_iff_right,Nat.coprime_comm (n:=k) (m:=3)]
    exact ⟨(by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr d,h⟩
  by_cases np : n.Prime
  · exact ⟨0,by decide,Or.inl np⟩
  by_cases dn : 3∣n
  · have h1 := invariant hn unit
    by_cases nd : 3∣a n
    · have p3 : n.maxPrimeFac=3 := by by_contra ne; exact three_factor hn np dn ne nd
      have one := hn.trans_le (step_ge hn)
      by_cases bp : (a n).Prime
      · exact ⟨1,by decide,Or.inl bp⟩
      exact ⟨2,by decide, Or.inr (mk (invariant one h1)
        (three_factor one bp nd (three_block hn unit dn np p3)))⟩
    · exact ⟨1,by decide,Or.inr (mk h1 nd)⟩
  · exact ⟨0,by decide,Or.inr (mk unit dn)⟩

theorem bounded_entry : H1 := by
  intro n hn
  obtain ⟨t,ht,pr|unit⟩ := ten_entry hn
  · exact ⟨t,by omega,Or.inl pr⟩
  obtain ⟨j,hj,claim⟩ := unit30 (lt_of_lt_of_le hn (iter_ge hn t)) unit
  exact ⟨j+t,by omega,by simpa only [iterate_add_apply] using claim⟩

theorem low_rank {n : ℕ} (hn : 1<n) (len : n.primeFactorsList.length ≤ 2) :
    n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≤q ∧ n=p*q := by
  have prod := Nat.prod_primeFactorsList (show n≠0 by omega)
  have pr (p : ℕ) (h : p∈n.primeFactorsList) := Nat.prime_of_mem_primeFactorsList h
  cases h : n.primeFactorsList with
  | nil => exact ((Nat.primeFactorsList_ne_nil n).mpr hn h).elim
  | cons p s =>
    have pp := pr p (by simp [h])
    cases hs : s with
    | nil =>
      simp [h,hs] at prod
      exact Or.inl (prod ▸ pp)
    | cons q r =>
      have qr := pr q (by simp [h,hs])
      have : r=[] := by simpa [h,hs] using len
      simp [h,hs,this] at prod
      rcases le_total p q with le|le
      · exact Or.inr ⟨p,q,pp,qr,le,prod.symm⟩
      · exact Or.inr ⟨q,p,qr,pp,le,prod.symm.trans (Nat.mul_comm p q)⟩

theorem main : H1 → H2 → OMA.R_OeisA401006_eventually_prime_R1.H1 := by
  intro entry descent
  let target := fun m : ℕ => m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≤q ∧ m=p*q
  have section_hit (r : ℕ) : ∀ n : ℕ, n.primeFactorsList.length=r → 2≤n →
      n.Coprime 30 → ∃ j : ℕ, target ((a^[j]) n) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro n rk hn unit
      by_cases low : n.primeFactorsList.length≤2
      · exact ⟨0,low_rank hn low⟩
      obtain ⟨t,smaller,section_or_low⟩ := descent n hn unit (by omega)
      let m := (a^[t]) n
      have hm := hn.trans (iter_ge hn t)
      rcases section_or_low with next|done'
      · obtain ⟨j,hit⟩ := ih m.primeFactorsList.length (rk ▸ smaller) m rfl hm next
        exact ⟨j+t,by simpa only [iterate_add_apply] using hit⟩
      · exact ⟨t,low_rank hm done'⟩
  intro n hn
  obtain ⟨t,_,prime|unit⟩ := entry n hn
  · exact ⟨t,Or.inl prime⟩
  obtain ⟨j,hit⟩ := section_hit _ _ rfl (hn.trans (iter_ge hn t)) unit
  exact ⟨j+t,by simpa only [iterate_add_apply,target] using hit⟩

end OMA.R_OeisA401006_eventually_prime_R1_H1_R1
