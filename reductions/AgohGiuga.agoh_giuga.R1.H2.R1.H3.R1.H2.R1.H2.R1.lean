import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1

/-! Arithmetic for the last two primes in the all-three-mod-four Giuga branch. -/

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- In the all-three-mod-four case the cofactor condition has an additional factor of two. -/
theorem double_cofactor {D q r : ℕ} (hD : D%4=3) (hq : q%4=3) (hr : r%4=3)
    (h : r*(r-1) ∣ D*q-1) : r*(2*(r-1)) ∣ D*q-1 := by
  obtain ⟨a,ha⟩ := h
  have hdq := Nat.mul_mod D q 4
  rw [hD,hq] at hdq
  norm_num at hdq
  have hd : (D*q-1)%4=0 := by omega
  have hr1 : (r-1)%4=2 := by omega
  have hrr := Nat.mul_mod r (r-1) 4
  rw [hr,hr1] at hrr
  norm_num at hrr
  have hm := Nat.mul_mod (r*(r-1)) a 4
  rw [←ha,hd,hrr] at hm
  have hae : a%2=0 := by omega
  obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero hae
  exact ⟨b,by rw [ha,hb]; ring⟩

/-- The doubled cofactor condition puts the larger missing prime below D/2. -/
theorem largest_lt_half {D q r : ℕ} (hD : D%4=3) (hq : q%4=3) (hr : r%4=3)
    (hqr : q<r) (h : r*(r-1) ∣ D*q-1) : 2*r<D := by
  have hdq : 1 < D*q := by
    have := Nat.mul_le_mul (show 3≤D by omega) (show 3≤q by omega)
    omega
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hdq) (double_cofactor hD hq hr h)
  by_contra! hle
  have hh' := Nat.mul_le_mul hle (show q≤r-1 by omega)
  rw [show 2*r*(r-1) = r*(2*(r-1)) by ring] at hh'
  omega

private theorem side_factor {D q r k : ℕ} (hr : 0<r) (hpos : 1<D*q)
    (heq : k*q*r+1=D*q+D*r) :
    0 < k*q-D ∧ (k*q-D)*r=D*q-1 := by
  have hle : D ≤ k*q := by
    apply Nat.le_of_mul_le_mul_right _ hr
    omega
  have hprod : (k*q-D)*r=D*q-1 := by
    rw [Nat.sub_mul]
    omega
  have hsub : 0<D*q-1 := Nat.sub_pos_of_lt hpos
  have hmul : 0<(k*q-D)*r := by rw [hprod]; exact hsub
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hmul.ne'),hprod⟩

private theorem factor_divisibility {D q r k : ℕ} (hr : 0<r)
    (heq : (k*q-D)*r=D*q-1) (hd : r*(2*(r-1))∣D*q-1) :
    2*(r-1) ∣ k*q-D := by
  obtain ⟨t,ht⟩ := hd
  refine ⟨t,Nat.eq_of_mul_eq_mul_left hr ?_⟩
  calc
    r*(k*q-D) = (k*q-D)*r := by ring
    _ = D*q-1 := heq
    _ = r*(2*(r-1)*t) := by rw [ht]; ring

private theorem square_mod_sixteen {D : ℕ} (hD : D%4=3) :
    D^2%16=1 ∨ D^2%16=9 := by
  have hrD : D%16=3 ∨ D%16=7 ∨ D%16=11 ∨ D%16=15 := by omega
  rw [pow_two,Nat.mul_mod]
  rcases hrD with h | h | h | h <;> simp [h]

/-- For the two largest factors, the reciprocal-sum equation reduces the
completion to one divisor pair, with additional Carmichael constraints. -/
theorem last_two_factor_pair {D q r k : ℕ} (hD : D%4=3) (hq : q%4=3) (hr : r%4=3)
    (hqr : q<r) (hqdiv : q*(q-1)∣D*r-1) (hrdiv : r*(r-1)∣D*q-1)
    (heq : k*q*r+1=D*q+D*r) :
    2*r<D ∧ 9≤k ∧ k<D ∧ k%16=D^2%16 ∧
    ∃ x y : ℕ, 0<x ∧ x<y ∧ x*y+k=D^2 ∧
      D+x=k*q ∧ D+y=k*r ∧ 2*(r-1)∣x ∧ 2*(q-1)∣y := by
  have hp := largest_lt_half hD hq hr hqr hrdiv
  have hqpos : 0<q := by omega
  have hrpos : 0<r := by omega
  have hDpos : 0<D := by omega
  have hqrpos : 0<q*r := Nat.mul_pos hqpos hrpos
  have hdq : 1<D*q := by
    have := Nat.mul_le_mul (show 3≤D by omega) (show 3≤q by omega)
    omega
  have hdr : 1<D*r := by
    have := Nat.mul_le_mul (show 3≤D by omega) (show 3≤r by omega)
    omega
  have hsym : k*r*q+1=D*r+D*q := by
    rw [show k*r*q = k*q*r by ac_rfl]
    omega
  obtain ⟨hx, hxprod⟩ := side_factor hrpos hdq heq
  obtain ⟨hy, hyprod⟩ := side_factor hqpos hdr hsym
  let x := k*q-D
  let y := k*r-D
  have hx0 : 0<x := hx
  have hy0 : 0<y := hy
  have hxadd : D+x=k*q := Nat.add_sub_of_le (by omega)
  have hyadd : D+y=k*r := Nat.add_sub_of_le (by omega)
  have hkpos : 0<k := by
    by_contra! h
    have hz : k=0 := by omega
    simp [x,hz] at hx0
  have hlt : x<y := by
    have hh := Nat.mul_lt_mul_of_pos_left hqr hkpos
    rw [←hxadd,←hyadd] at hh
    omega
  have hxdiv : 2*(r-1) ∣ x :=
    factor_divisibility hrpos hxprod (double_cofactor hD hq hr hrdiv)
  have hydiv : 2*(q-1) ∣ y :=
    factor_divisibility hqpos hyprod (double_cofactor hD hr hq hqdiv)
  have hfac : x*y+k=D^2 := by
    have hxz : (x:ℤ) = (k:ℤ)*q-D := by
      have h : (D:ℤ)+x=(k:ℤ)*q := by exact_mod_cast hxadd
      omega
    have hyz : (y:ℤ) = (k:ℤ)*r-D := by
      have h : (D:ℤ)+y=(k:ℤ)*r := by exact_mod_cast hyadd
      omega
    have h : (k:ℤ)*q*r+1=(D:ℤ)*q+(D:ℤ)*r := by exact_mod_cast heq
    exact_mod_cast (show (x:ℤ)*y+k=(D:ℤ)^2 by
      rw [hxz,hyz]
      linear_combination (k:ℤ)*h)
  have hkD : k<D := by
    have hs : q+r ≤ q*r := by
      have h := Nat.mul_le_mul_right r (show 2≤q by omega)
      omega
    have hh := Nat.mul_le_mul_left D hs
    rw [Nat.mul_add] at hh
    have hlt : k*(q*r) < D*(q*r) := by
      rw [← mul_assoc k]
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hk5 : 5≤k := by
    by_contra! hl
    have h₁ := Nat.mul_le_mul_right q (show 2*r+1≤D by omega)
    have h₂ := Nat.mul_le_mul_right r (show 2*q+1≤D by omega)
    rw [Nat.add_mul,one_mul] at h₁ h₂
    have h₃ := Nat.mul_le_mul_right (q*r) (show k≤4 by omega)
    rw [show 2*r*q = 2*(q*r) by ring] at h₁
    rw [show 2*q*r = 2*(q*r) by ring] at h₂
    rw [← mul_assoc k] at h₃
    omega
  have h4x : 4 ∣ x := by
    have h2r : 2 ∣ r-1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact (show 4 ∣ 2*(r-1) by
      simpa using mul_dvd_mul (show 2 ∣ (2:ℕ) from dvd_rfl) h2r).trans hxdiv
  have h4y : 4 ∣ y := by
    have h2q : 2 ∣ q-1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact (show 4 ∣ 2*(q-1) by
      simpa using mul_dvd_mul (show 2 ∣ (2:ℕ) from dvd_rfl) h2q).trans hydiv
  have h16 : 16∣x*y := mul_dvd_mul h4x h4y
  have hmod : k%16=D^2%16 := by
    rw [←hfac,Nat.add_mod,Nat.mod_eq_zero_of_dvd h16,zero_add,Nat.mod_mod]
  have hsD := square_mod_sixteen hD
  have hk9 : 9≤k := by omega
  exact ⟨hp,hk9,hkD,hmod,x,y,hx0,hlt,hfac,hxadd,hyadd,hxdiv,hydiv⟩





open Finset

/-- Peel the two largest factors off a squarefree number and keep
the exact factor set and cardinality of the prefix. -/
theorem largest_two {n : ℕ} (hsq : Squarefree n) (hc : 3 ≤ n.primeFactors.card) :
    ∃ D q r : ℕ, Squarefree D ∧ 0 < D ∧ q.Prime ∧ r.Prime ∧ q < r ∧
      (∀ p ∈ D.primeFactors, p < q) ∧
      n = D*q*r ∧ n.primeFactors = insert r (insert q D.primeFactors) ∧
      D.primeFactors.card + 2 = n.primeFactors.card := by
  let S := n.primeFactors
  have hS : S.Nonempty := card_pos.mp (by simpa [S] using (show 0<n.primeFactors.card by omega))
  let r := S.max' hS
  have hr : r ∈ S := max'_mem _ _
  let T := S.erase r
  have hTc : T.card = S.card-1 := card_erase_of_mem hr
  have hT : T.Nonempty := card_pos.mp (by
    rw [hTc]
    change 0 < n.primeFactors.card-1
    omega)
  let q := T.max' hT
  have hq : q ∈ T := max'_mem _ _
  have hqs := mem_erase.mp hq
  have hqr : q < r := lt_of_le_of_ne (le_max' _ _ hqs.2) hqs.1
  let P := T.erase q
  let D := ∏ p ∈ P, p
  have hprimes : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hp).2).2
  have hset : D.primeFactors = P := Nat.primeFactors_prod hprimes
  have hD : 0 < D := prod_pos (fun p hp ↦ (hprimes p hp).pos)
  have hN : n = D*q*r := by
    calc
      n = ∏ p ∈ S, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ = (∏ p ∈ T, p)*r := (prod_erase_mul _ _ hr).symm
      _ = D*q*r := by rw [prod_erase_mul _ _ hq]
  have hsqD : Squarefree D := Squarefree.squarefree_of_dvd ⟨q*r,by simpa [mul_assoc] using hN⟩ hsq
  have hqP {p : ℕ} (hp : p ∈ D.primeFactors) : p < q := by
    rw [hset] at hp
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    exact lt_of_le_of_ne (le_max' _ _ hm) hne
  have hs : n.primeFactors = insert r (insert q D.primeFactors) := by
    rw [hset, show insert q P = T from insert_erase hq]
    exact (insert_erase hr).symm
  have hPc : P.card=T.card-1 := card_erase_of_mem hq
  have hcard : D.primeFactors.card+2=n.primeFactors.card := by
    rw [hset,hPc,hTc]
    change n.primeFactors.card - 1 - 1 + 2 = n.primeFactors.card
    omega
  exact ⟨D,q,r,hsqD,hD,Nat.prime_of_mem_primeFactors hqs.2,Nat.prime_of_mem_primeFactors hr,
    hqr,fun _ ↦ hqP,hN,hs,hcard⟩

/-- Divide a product by a prime of its prefix. -/
private theorem prefix_quotient {D q r p : ℕ} (hp : p ∣ D) (hpos : 0<p) :
    (D*q*r)/p = (D/p)*q*r := by
  have h := Nat.div_mul_cancel hp
  calc
    (D*q*r)/p = (((D/p)*q*r)*p)/p := by rw [show ((D/p)*q*r)*p=(D/p*p)*q*r by ac_rfl,h]
    _ = (D/p)*q*r := Nat.mul_div_cancel _ hpos

/-- The reciprocal-sum numerator separates at the two largest primes. -/
theorem weighted_prefix_sum {n D q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q<r)
    (horder : ∀ p ∈ D.primeFactors, p<q)
    (hn : n=D*q*r) (hs : n.primeFactors=insert r (insert q D.primeFactors)) :
    (∑ p ∈ n.primeFactors, n/p) =
      (∑ p ∈ D.primeFactors, D/p)*q*r+D*q+D*r := by
  have hqout : q ∉ D.primeFactors := fun h ↦ (lt_irrefl q) (horder q h)
  have hrout : r ∉ insert q D.primeFactors :=
    fun h ↦ (mem_insert.mp h).elim (fun hn ↦ hqr.ne hn.symm)
      (fun h ↦ (lt_asymm hqr) (horder r h))
  have hnr : n/r=D*q := by rw [hn,Nat.mul_div_cancel _ hr.pos]
  have hnq : n/q=D*r := by
    rw [hn,show D*q*r=D*r*q by ac_rfl,Nat.mul_div_cancel _ hq.pos]
  rw [hs,sum_insert hrout,sum_insert hqout,hnr,hnq]
  have he : ∑ p ∈ D.primeFactors, n/p = ∑ p ∈ D.primeFactors, (D/p)*q*r := by
    apply sum_congr rfl
    intro p hp
    rw [hn,prefix_quotient (Nat.dvd_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hp).pos]
  rw [he,←sum_mul,←sum_mul]
  ring



/-- A positive reciprocal-sum correction smaller than the prefix is
fixed by the residue of the prefix numerator. -/
theorem fixed_correction {D E K k : ℕ} (hD : 0<D) (hk : 0<k) (hkD : k<D)
    (h : k+E=D*K) : k = D-E%D := by
  have hmod : (k+E%D)%D=0 := by
    have h0 : (k+E)%D=0 := by rw [h,Nat.mul_mod_right]
    simpa only [Nat.add_mod,Nat.mod_mod] using h0
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero hmod
  have ht0 : 0<t := by
    by_contra! hn
    have hz : t=0 := by omega
    rw [hz,mul_zero] at ht
    omega
  have ht1 : t<2 := by
    by_contra! hn
    have hb := Nat.mul_le_mul_left D hn
    have hh := Nat.mod_lt E hD
    omega
  have ht' : t=1 := by omega
  rw [ht',mul_one] at ht
  omega

/-- The correction is a unit modulo the squarefree prefix. -/
theorem correction_coprime {D k K : ℕ} (hD : 0<D) (hsq : Squarefree D)
    (h : k+(∑ p ∈ D.primeFactors, D/p)=D*K) : Nat.Coprime D k := by
  by_contra hnc
  obtain ⟨p,hp,hpD,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpD,hD.ne'⟩
  have hpSum : p ∣ k+(∑ q ∈ D.primeFactors, D/q) := by
    rw [h]
    exact dvd_mul_of_dvd_left hpD _
  have hpE : p ∣ ∑ q ∈ D.primeFactors, D/q := by
    have h := Nat.dvd_sub hpSum hpk
    rwa [Nat.add_sub_cancel_left] at h
  have hpErase : p ∣ ∑ q ∈ D.primeFactors.erase p, D/q := by
    apply dvd_sum
    intro q hq
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    have hqD := Nat.dvd_of_mem_primeFactors hm
    have hql : p ∣ q*(D/q) := by rwa [Nat.mul_div_cancel' hqD]
    rcases hp.dvd_mul.mp hql with hc | hc
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hm)).mp hc).symm).elim
    · exact hc
  rw [← sum_erase_add _ _ hmem] at hpE
  have hpQ := Nat.dvd_sub hpE hpErase
  rw [Nat.add_sub_cancel_left] at hpQ
  apply (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp
  rw [← Nat.mul_div_cancel' hpD]
  exact mul_dvd_mul dvd_rfl hpQ

/-- If three is a factor, every other prime factor is two modulo three. -/
theorem other_factor_mod_three {n p : ℕ} (hn : 0<n) (h3 : 3∣n)
    (hp : p.Prime) (hne : p ≠ 3) (hpd : p∣n)
    (hdiv : p*(p-1)∣n/p-1) : p%3=2 := by
  have h3p : ¬3∣p :=
    fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have h3m : 3∣n/p := by
    have h : 3∣p*(n/p) := by rwa [Nat.mul_div_cancel' hpd]
    exact (Nat.prime_three.dvd_mul.mp h).resolve_left h3p
  have hm : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
  have hm0 := Nat.mod_eq_zero_of_dvd h3m
  have hp0 : p%3≠0 := fun h ↦ h3p (Nat.dvd_of_mod_eq_zero h)
  by_contra! hh
  have h1 : p%3=1 := by omega
  have h3pm : 3∣p-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3m1 := (h3pm.trans (dvd_mul_left (p-1) p)).trans hdiv
  have hm1 := Nat.mod_eq_zero_of_dvd h3m1
  omega

/-- Complete a prefix containing three by two admissible divisor factors. -/
def H1 : Prop :=
  ¬ ∃ D K x y : ℕ, 0 < D ∧ Squarefree D ∧ D % 4 = 3 ∧
    D.primeFactors.card % 4 = 3 ∧ 0 < K ∧ 4 ∣ K ∧
    let E := ∑ p ∈ D.primeFactors, D / p
    let k := D - E % D
    let q := (D+x)/k
    let r := (D+y)/k
    17 ≤ k ∧ k < D ∧ Nat.Coprime D k ∧ k % 16 = D^2 % 16 ∧ (E+k)/D = K ∧
    0 < x ∧ x < y ∧ x*y+k = D^2 ∧ D+x = k*q ∧ D+y = k*r ∧
    q.Prime ∧ r.Prime ∧ q < r ∧ q%4=3 ∧ r%4=3 ∧ 2*r<D ∧
    2*(r-1) ∣ x ∧ 2*(q-1) ∣ y ∧
    (∀ p ∈ D.primeFactors, p < q ∧ p%4=3 ∧ p*(p-1) ∣ (D/p)*q*r-1) ∧
    3 ∣ D ∧ q%3=2 ∧ r%3=2 ∧ (∀ p ∈ D.primeFactors, p ≠ 3 → p%3=2)

/-- Complete a prefix without three by two admissible divisor factors. -/
def H2 : Prop :=
  ¬ ∃ D K x y : ℕ, 0 < D ∧ Squarefree D ∧ D % 4 = 3 ∧
    D.primeFactors.card % 4 = 3 ∧ 0 < K ∧ 4 ∣ K ∧
    let E := ∑ p ∈ D.primeFactors, D / p
    let k := D - E % D
    let q := (D+x)/k
    let r := (D+y)/k
    9 ≤ k ∧ k < D ∧ Nat.Coprime D k ∧ k % 16 = D^2 % 16 ∧ (E+k)/D = K ∧
    0 < x ∧ x < y ∧ x*y+k = D^2 ∧ D+x = k*q ∧ D+y = k*r ∧
    q.Prime ∧ r.Prime ∧ q < r ∧ q%4=3 ∧ r%4=3 ∧ 2*r<D ∧
    2*(r-1) ∣ x ∧ 2*(q-1) ∣ y ∧
    (∀ p ∈ D.primeFactors, p < q ∧ p%4=3 ∧ p*(p-1) ∣ (D/p)*q*r-1) ∧
    ¬ 3 ∣ D

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hthree hother n K hOdd hsq hcard hdiv hn4 hall hncard hK h4K hsum
  obtain ⟨D,q,r,hDsf,hDpos,hq,hr,hqr,hprefix,hn,hset,hsize⟩ := largest_two hsq hcard
  have hqm : q ∈ n.primeFactors := by rw [hset]; simp
  have hrm : r ∈ n.primeFactors := by rw [hset]; simp
  have hpm {p : ℕ} (hp : p ∈ D.primeFactors) : p ∈ n.primeFactors := by
    rw [hset]
    simp [hp]
  have hq3 := hall q hqm
  have hr3 := hall r hrm
  have hD3 : D%4=3 := by
    rw [hn, Nat.mul_mod _ r, Nat.mul_mod D q, hq3,hr3] at hn4
    have hdlt := Nat.mod_lt D (by decide : 0 < 4)
    omega
  have hDcard : D.primeFactors.card%4=3 := by omega
  have hnq : n/q=D*r := by rw [hn,show D*q*r=D*r*q by ac_rfl,Nat.mul_div_cancel _ hq.pos]
  have hnr : n/r=D*q := by rw [hn,Nat.mul_div_cancel _ hr.pos]
  have hqdiv := hdiv q hqm
  have hrdiv := hdiv r hrm
  rw [hnq] at hqdiv
  rw [hnr] at hrdiv
  let E := ∑ p ∈ D.primeFactors, D/p
  have hweight := weighted_prefix_sum hq hr hqr hprefix hn hset
  change (∑ p ∈ n.primeFactors, n/p) = E*q*r+D*q+D*r at hweight
  have hs : E*q*r + (D*q+D*r) = D*K*q*r+1 := by
    calc
      _ = E*q*r+D*q+D*r := by ring
      _ = n*K+1 := hweight.symm.trans hsum
      _ = _ := by rw [hn]; ring
  have hED : E ≤ D*K := by
    have hz : 1 ≤ D*q+D*r := by
      have hqpos := Nat.mul_pos hDpos hq.pos
      omega
    have hh : E*(q*r) ≤ (D*K)*(q*r) := by
      simp only [← mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right hh (mul_pos hq.pos hr.pos)
  let k := D*K-E
  have hkE : k+E=D*K := Nat.sub_add_cancel hED
  have hk_eq : k*q*r+1=D*q+D*r := by
    have h := congrArg (fun z : ℕ ↦ z*q*r) hkE
    simp only [add_mul] at h
    omega
  obtain ⟨hhalf,hk9,hkD,hkmod,x,y,hx,hxy,hfac,hxadd,hyadd,hxdiv,hydiv⟩ :=
    last_two_factor_pair hD3 hq3 hr3 hqr hqdiv hrdiv hk_eq
  have hfix : k=D-E%D := fixed_correction hDpos (by omega) hkD hkE
  have hcop : Nat.Coprime D k := correction_coprime hDpos hDsf hkE
  have hKfix : (E+k)/D=K := by rw [add_comm E k,hkE,Nat.mul_div_cancel_left _ hDpos]
  have hqx : (D+x)/k=q := by rw [hxadd,Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  have hry : (D+y)/k=r := by rw [hyadd,Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  have hrest (p : ℕ) (hp : p∈D.primeFactors) :
      p<q ∧ p%4=3 ∧ p*(p-1)∣(D/p)*q*r-1 := by
    refine ⟨hprefix p hp,hall p (hpm hp),?_⟩
    have hdiv' := hdiv p (hpm hp)
    rw [hn,prefix_quotient (Nat.dvd_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hp).pos] at hdiv'
    exact hdiv'
  by_cases hd3 : 3∣D
  · have hn3 : 3∣n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd3 q) r
    have hne (p : ℕ) (hl : p∈n.primeFactors) (h : p≠3) : p%3=2 :=
      other_factor_mod_three hOdd.pos hn3 (Nat.prime_of_mem_primeFactors hl) h
        (Nat.dvd_of_mem_primeFactors hl) (hdiv p hl)
    have hqne : q≠3 := by
      have hh : 3∈D.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd3,hDpos.ne'⟩
      exact (hprefix 3 hh).ne'
    have hk17 : 17≤k := by
      by_contra! hlt
      have hdmod := square_mod_sixteen hD3
      have hkEq : k=9 := by omega
      have h3k : 3∣k := by rw [hkEq]; decide
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,Nat.prime_three,hd3,h3k⟩) hcop
    apply hthree
    refine ⟨D,K,x,y,hDpos,hDsf,hD3,hDcard,hK,h4K,?_⟩
    dsimp only
    rw [← show k=D-(∑ p ∈ D.primeFactors, D/p)%D from hfix, hqx,hry]
    exact ⟨hk17,hkD,hcop,hkmod,hKfix,hx,hxy,hfac,hxadd,hyadd,hq,hr,hqr,hq3,hr3,hhalf,hxdiv,hydiv,
      hrest,hd3,hne q hqm hqne,hne r hrm (by omega),
      fun p hp hp3 ↦ hne p (hpm hp) hp3⟩
  · apply hother
    refine ⟨D,K,x,y,hDpos,hDsf,hD3,hDcard,hK,h4K,?_⟩
    dsimp only
    rw [← show k=D-(∑ p ∈ D.primeFactors, D/p)%D from hfix, hqx,hry]
    exact ⟨hk9,hkD,hcop,hkmod,hKfix,hx,hxy,hfac,hxadd,hyadd,hq,hr,hqr,hq3,hr3,hhalf,hxdiv,hydiv,
      hrest,hd3⟩

end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R1
