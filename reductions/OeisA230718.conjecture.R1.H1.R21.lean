import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! For even exponents, the block power-sum congruence lifts one
prime-power digit further. This forbids a prime dividing either consecutive
suffix length when the complete power sum has valuation one at that prime. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R21

open Finset

-- Basic block helpers follow the R20 development of @damred (PR #260360).
private def span (n x l : ℕ) : ℕ := ∑ i ∈ range l, (x+i)^n

private theorem span_add (n x l m : ℕ) :
    span n x (l+m) = span n x l + span n (x+l) m := by
  simp only [span,sum_range_add,add_assoc]

private theorem span_chunks (n x b q : ℕ) :
    span n x (b*q) = ∑ j ∈ range q, span n (x+b*j) b := by
  induction q with
  | zero => simp [span]
  | succ q ih => rw [Nat.mul_succ,span_add,ih,sum_range_succ]

private def window (p n x l : ℕ) : ZMod p :=
  ∑ i ∈ range l, ((x+i : ℕ) : ZMod p)^n

private theorem span_cast (p n x l : ℕ) : (span n x l : ZMod p) = window p n x l := by
  simp only [span,window,Nat.cast_sum,Nat.cast_pow]

private theorem window_add (p e x l m : ℕ) :
    window p e x (l+m) = window p e x l + window p e (x+l) m := by
  simp only [window,sum_range_add,add_assoc]

private theorem window_step (p e x l : ℕ) :
    window p e (x+1) l =
      window p e x l - (x : ZMod p)^e + ((x+l : ℕ) : ZMod p)^e := by
  have ha := window_add p e x 1 l
  have hb := window_add p e x l 1
  rw [Nat.add_comm 1 l] at ha
  simp only [window,sum_range_one,add_zero] at ha hb
  unfold window
  linear_combination hb - ha

private theorem prime_window (p n x : ℕ) :
    window p n x p = window p n 0 p := by
  induction x with
  | zero => rfl
  | succ x ih =>
      rw [window_step,Nat.cast_add,ZMod.natCast_self,add_zero,sub_add_cancel,ih]

private theorem block_start (p n x : ℕ) :
    span n x p ≡ span n 0 p [MOD p] := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by rw [span_cast,span_cast,prime_window])

private theorem dvd_sum_indices {p : ℕ} (ho : Odd p) :
    p ∣ ∑ i ∈ range p, i := by
  obtain ⟨t,ht⟩ := ho
  have h2 : 2 ∣ p-1 := ⟨t,by omega⟩
  rw [sum_range_id,Nat.mul_div_assoc _ h2]
  exact dvd_mul_right _ _

private theorem full_field_sum {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    (∑ z : ZMod p, z^n) = if (p-1) ∣ n then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun z => z,Units.val_injective⟩
  have hm : univ.map φ = univ \ ({0} : Finset (ZMod p)) := by
    ext z
    simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_sdiff,
      mem_singleton,φ] using! (isUnit_iff_ne_zero (a := z))
  calc
    _ = ∑ z ∈ univ \ ({0} : Finset (ZMod p)), z^n := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ,sum_singleton,zero_pow hn.ne',add_zero]
    _ = ∑ z : (ZMod p)ˣ, (z^n : ZMod p) := by simp [φ,← hm,univ.sum_map φ]
    _ = _ := by simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) n

private theorem base_sum {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (span n 0 p : ZMod p) = if (p-1) ∣ n then -1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [← full_field_sum hn,span_cast]
  simp only [window,zero_add]
  rw [← Fin.sum_univ_eq_sum_range]
  have h := Equiv.sum_comp (ZMod.finEquiv p).toEquiv (fun z : ZMod p => z^n)
  rw [← h]
  apply sum_congr rfl
  intro i _
  congr 1
  have hh := ZMod.natCast_zmod_val ((ZMod.finEquiv p) i)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  exact hh

private def quad (n : ℕ) : ℕ := ∑ i ∈ range n, i

private theorem pow_shift_cubezero {R : Type*} [CommRing R] (x y : R)
    (hy : y^3 = 0) (n : ℕ) :
    (x+y)^n = x^n + (n : R)*x^(n-1)*y + (quad n : R)*x^(n-2)*y^2 := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    rcases n with _|n
    · simp [quad]
    rcases n with _|n
    · norm_num [quad, sum_range_succ]
      ring
    have hc : quad (n+2+1) = quad (n+2) + (n+2) := sum_range_succ ..
    have h1 : x^(n+1)*x = x^(n+2) := (pow_succ x (n+1)).symm
    have h2 : x^n*x = x^(n+1) := (pow_succ x n).symm
    have hi : (x+y)^(n+2) = x^(n+2) + ((n+2 : ℕ) : R)*x^(n+1)*y +
        (quad (n+2) : R)*x^n*y^2 := by
      have hh1 : n+1+1-1=n+1 := by omega
      have hh2 : n+1+1-2=n := by omega
      simpa only [hh1,hh2] using ih
    change (x+y)^(n+2+1) = _
    rw [pow_succ (x+y) (n+2),hi,hc]
    simp only [show n+2+1-1=n+2 by omega, show n+2+1-2=n+1 by omega]
    calc
      _ = x^(n+2)*x + (n+2:R)*(x^(n+1)*x)*y + x^(n+2)*y +
          (quad (n+2):R)*(x^n*x)*y^2 + (n+2:R)*x^(n+1)*y^2 +
          (quad (n+2):R)*x^n*y^3 := by push_cast; ring
      _ = _ := by rw [hy,h1,h2,pow_succ x (n+2)]; push_cast; ring

private theorem derivative_zero {p n x b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (hb : p ∣ b) :
    p ∣ span (n-1) x b := by
  have hno : ¬ (p-1) ∣ (n-1) := by
    intro hd
    have h2 : 2 ∣ p-1 := by
      obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨j,by omega⟩
    obtain ⟨j,hj⟩ := he
    obtain ⟨u,hu⟩ := h2.trans hd
    omega
  obtain ⟨q,rfl⟩ := hb
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [span_chunks,Nat.cast_sum]
  apply sum_eq_zero
  intro j _
  rw [span_cast,prime_window,← span_cast,base_sum hp (by omega),if_neg hno]

private theorem window_shift {m n x b l : ℕ} (hy : (b : ZMod m)^3 = 0) :
    window m n (x+b) l = window m n x l +
      (n : ZMod m)*window m (n-1) x l*(b : ZMod m) +
      (quad n : ZMod m)*window m (n-2) x l*(b : ZMod m)^2 := by
  simp only [window, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show x+b+i=x+i+b by omega,Nat.cast_add,pow_shift_cubezero _ _ hy]

private theorem cast_pow_mul_zero {p a b j : ℕ} (hab : a ≤ b) :
    ((p^b*j : ℕ) : ZMod (p^a)) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr
    ((pow_dvd_pow p hab).trans (dvd_mul_right _ _))

private theorem window_modp_shift {p n x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (j : ℕ) :
    window (p^2) n (x+p*j) p = window (p^2) n x p := by
  have hsq : ((p*j : ℕ) : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow,mul_pow]
    exact cast_pow_mul_zero le_rfl
  have hcu : ((p*j : ℕ) : ZMod (p^2))^3 = 0 := by rw [pow_succ _ 2,hsq,zero_mul]
  have hz : window (p^2) (n-1) x p * ((p*j : ℕ) : ZMod (p^2)) = 0 := by
    obtain ⟨q,hq⟩ := derivative_zero hp hp5 hn he (dvd_refl p)
      (x := x)
    rw [← span_cast,hq,← Nat.cast_mul]
    rw [show p*q*(p*j)=p^2*(q*j) by ring]
    exact cast_pow_mul_zero le_rfl
  rw [window_shift hcu,mul_assoc _ _ _,hz,mul_zero,add_zero,hsq,mul_zero,add_zero]

private theorem sum_sq_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ ∑ i ∈ range p, i^2 := by
  have h (m : ℕ) : 6*(∑ i ∈ range m, i^2) + 3*m^2 = 2*m^3 + m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      nlinarith
  have hh : 6*(∑ i ∈ range p, i^2)+3*p^2 = p*(2*p^2+1) := by
    rw [h]; ring
  have hp2 : p ∣ p^2 := by rw [pow_succ]; exact dvd_mul_left _ _
  have hd : p ∣ 6*(∑ i ∈ range p, i^2) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hp2 3)).mpr
    rw [hh]
    exact dvd_mul_right _ _
  have hc : ¬ p ∣ 6 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    have hprime := hp
    interval_cases p <;> norm_num at *
  exact (hp.dvd_mul.mp hd).resolve_left hc

private theorem next_block_sq {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (x a : ℕ) :
    span n x (p^(a+2)) ≡ p*span n x (p^(a+1)) [MOD p^(a+3)] := by
  let m := p^(a+3)
  let b := p^(a+1)
  have hm : p^(a+2)=b*p := by dsimp [b]; rw [pow_succ]
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  change (span n x (p^(a+2)) : ZMod m) = (p*span n x b : ℕ)
  have hc (j : ℕ) : ((b*j : ℕ) : ZMod m)^3=0 := by
    rw [← Nat.cast_pow,mul_pow]
    dsimp [b,m]
    rw [← pow_mul]
    exact cast_pow_mul_zero (by omega)
  have h1 : window m (n-1) x b * (b : ZMod m) *
      (∑ j ∈ range p, (j : ZMod m)) = 0 := by
    have hb : p ∣ b := by dsimp [b]; rw [pow_succ]; exact dvd_mul_left _ _
    obtain ⟨q,hq⟩ := derivative_zero hp hp5 hn he hb (x := x)
    obtain ⟨t,ht⟩ := dvd_sum_indices (hp.odd_of_ne_two (by omega))
    rw [← span_cast,hq,← Nat.cast_sum,ht,← Nat.cast_mul,← Nat.cast_mul]
    have hfactor : p*q*b*(p*t)=p^(a+3)*(q*t) := by
      dsimp [b]
      rw [pow_succ p (a+2),pow_succ p (a+1)]
      ring
    rw [hfactor]
    exact cast_pow_mul_zero le_rfl
  have h2 : (b : ZMod m)^2*(∑ j ∈ range p, (j : ZMod m)^2)=0 := by
    obtain ⟨t,ht⟩ := sum_sq_dvd hp hp5
    simp only [← Nat.cast_pow,← Nat.cast_sum,ht,← Nat.cast_mul]
    dsimp [b,m]
    rw [← pow_mul,show p^((a+1)*2)*(p*t)=p^((a+1)*2+1)*t by rw [pow_succ,mul_assoc]]
    exact cast_pow_mul_zero (by omega)
  rw [hm,span_chunks]
  change ((∑ j ∈ range p, span n (x+b*j) b : ℕ) : ZMod m) =
    ((p*span n x b : ℕ) : ZMod m)
  simp only [Nat.cast_sum,Nat.cast_mul,span_cast,window_shift (hc _),mul_pow,
    sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [mul_assoc (n : ZMod m) _ _,← mul_assoc (window m (n-1) x b) _ _,h1,h2]
  simp

private theorem lift_block {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (x a : ℕ) :
    span n x (p^(a+1)) ≡ p^a*span n x p [MOD p^(a+2)] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    refine (next_block_sq hp hp5 hn he x a).trans ?_
    simpa only [pow_succ',mul_assoc] using ih.mul_left' p

private theorem span_shift_lift {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (x a j : ℕ) :
    span n (x+p^(a+1)*j) (p^(a+1)) ≡ span n x (p^(a+1)) [MOD p^(a+2)] := by
  let b := p^(a+1)
  let m := p^(a+2)
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  change (span n (x+b*j) b : ZMod m) = (span n x b : ZMod m)
  have hsq : ((b*j : ℕ) : ZMod m)^2=0 := by
    rw [← Nat.cast_pow,mul_pow]
    dsimp [b,m]
    rw [← pow_mul]
    exact cast_pow_mul_zero (by omega)
  have hcu : ((b*j : ℕ) : ZMod m)^3=0 := by rw [pow_succ _ 2,hsq,zero_mul]
  have h0 : window m (n-1) x b * ((b*j : ℕ) : ZMod m) = 0 := by
    have hb : p ∣ b := by dsimp [b]; rw [pow_succ]; exact dvd_mul_left _ _
    obtain ⟨q,hq⟩ := derivative_zero hp hp5 hn he hb (x := x)
    rw [← span_cast,hq,← Nat.cast_mul]
    rw [show p*q*(b*j)=p^(a+2)*(q*j) by dsimp [b]; rw [pow_succ']; ring]
    exact cast_pow_mul_zero le_rfl
  rw [span_cast,span_cast,window_shift hcu,mul_assoc _ _ _,h0,mul_zero,add_zero,
    hsq,mul_zero,add_zero]

/-- One more digit of precision than the ordinary block sum congruence, for
even exponents and primes at least five. -/
theorem even_block_congruence {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (x a q : ℕ) :
    span n x (p^(a+1)*q) ≡ p^a*q*span n x p [MOD p^(a+2)] := by
  induction q with
  | zero => simp [span,Nat.ModEq]
  | succ q ih =>
    rw [Nat.mul_succ,span_add]
    have hh := (span_shift_lift hp hp5 hn he x a q).trans (lift_block hp hp5 hn he x a)
    simpa only [Nat.mul_succ,add_mul] using ih.add hh

private theorem span_base_sq {p n x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (d : ℕ) (hd : d ≤ 1) (hx : p ∣ x-d)
    (hdx : d ≤ x) : span n x p ≡ span n 0 p [MOD p^2] := by
  obtain ⟨j,hj⟩ := hx
  have hx' : x=d+p*j := by omega
  apply (ZMod.natCast_eq_natCast_iff _ _ (p^2)).mp
  rw [span_cast,span_cast,hx',window_modp_shift hp hp5 hn he]
  interval_cases d
  · rfl
  · rw [show (1:ℕ)=0+1 by rfl,window_step, Nat.cast_zero, zero_pow (by omega),
      sub_zero,zero_add]
    have h : (p : ZMod (p^2))^n = 0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow _ hn
    rw [h,add_zero]

private theorem high_step {p n x N M c a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (hs : span n x M = c*N^n) (hN : p ∣ N)
    (hbase : span n x p ≡ span n 0 p [MOD p^2]) (hp0 : p ∣ span n 0 p)
    (hp1 : ¬ p^2 ∣ span n 0 p) (ha : a+2 ≤ n) (hm : p^(a+1) ∣ M) :
    p^(a+2) ∣ M := by
  obtain ⟨q,rfl⟩ := hm
  obtain ⟨r,hr⟩ := hp0
  have hqr : ¬ p ∣ r := by
    rintro ⟨t,ht⟩
    apply hp1
    rw [hr,ht,pow_succ,pow_one,← Nat.mul_assoc]
    exact dvd_mul_right _ _
  have hz : p^(a+2) ∣ span n x (p^(a+1)*q) := by
    rw [hs]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ ha).trans (pow_dvd_pow_of_dvd hN _)) _
  have h := (even_block_congruence hp hp5 hn he x a q).trans
    (by simpa only [← mul_assoc, ← pow_add] using (hbase.mul_left q).mul_left' (p^a))
  have hd : p^(a+2) ∣ p^a*q*span n 0 p :=
    Nat.modEq_zero_iff_dvd.mp (h.symm.trans hz.modEq_zero_nat)
  rw [hr,show p^a*q*(p*r)=p^(a+1)*(q*r) by rw [pow_succ]; ring,
    pow_succ p (a+1)] at hd
  have hq : p ∣ q := by
    apply (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hd)).resolve_right hqr
  obtain ⟨t,rfl⟩ := hq
  rw [← Nat.mul_assoc,← pow_succ]
  exact dvd_mul_right _ _

private theorem lin_lt_pow (n : ℕ) (hn : 2 ≤ n) : 3*n+1 < (5:ℕ)^n := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+2 := ⟨n-2,by omega⟩
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+2=t+2+1 by omega,pow_succ]
    omega

private theorem obstruction {p n x N d c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (hd : d ≤ 1) (hdx : d ≤ x) (hxN : x < N+d)
    (hbound : N+d-x ≤ 3*n+1) (hc : ¬ p ∣ c)
    (hexp : ¬ (p-1) ∣ n) (hsq : ¬ p^2 ∣ span n 0 p)
    (hs : span n x (N+d-x) = c*N^n) : ¬ p ∣ N+d-x := by
  intro hl
  have hp0 : p ∣ span n 0 p := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [base_sum hp (by omega),if_neg hexp]
  have hN : p ∣ N := by
    obtain ⟨q,hq⟩ := hl
    have hh := even_block_congruence hp hp5 hn he x 0 q
    simp only [zero_add,pow_one,pow_zero,one_mul] at hh
    rw [← hq,hs] at hh
    have hd' : p ∣ span n x p := Nat.modEq_zero_iff_dvd.mp
      ((block_start p n x).trans hp0.modEq_zero_nat)
    have hzero := (dvd_mul_of_dvd_right hd' q).modEq_zero_nat
    have hp2 : p ∣ p^2 := by rw [pow_succ]; exact dvd_mul_left _ _
    have hN' := Nat.modEq_zero_iff_dvd.mp ((hh.of_dvd hp2).trans hzero)
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hN').resolve_left hc)
  have hx : p ∣ x-d := by
    have hs' := Nat.dvd_sub hN hl
    convert hs' using 1
    omega
  have hb := span_base_sq hp hp5 hn he d hd hx hdx
  have hall (a : ℕ) (ha : a+1 ≤ n) : p^(a+1) ∣ N+d-x := by
    induction a with
    | zero => simpa only [zero_add,pow_one] using hl
    | succ a ih =>
      exact high_step hp hp5 hn he hs hN hb hp0 hsq ha (ih (by omega))
  have htop : p^n ≤ N+d-x := Nat.le_of_dvd (by omega)
    (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hall (n-1) (by omega))
  exact (lin_lt_pow n hn).not_ge ((Nat.pow_le_pow_left hp5 n).trans (htop.trans hbound))

/-- If the complete power sum has exactly one factor of p, then p cannot
divide either of the consecutive suffix lengths. -/
theorem prime_square_length_sieve {p n k N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ≤ n) (he : Even n) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hpair : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (hexp : ¬ (p-1) ∣ n) (hsq : ¬ p^2 ∣ span n 0 p) :
    ¬ p ∣ (N-k)*(N-k+1) := by
  have htop := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  have h1 : span n k (N-k) = 1*N^n := by
    rw [one_mul]
    rw [sum_Ico_eq_sum_range] at hs
    exact hs
  have h2 : span n k (N-k+1) = 2*N^n := by
    have h := span_add n k (N-k) 1
    rw [show k+(N-k)=N by omega] at h
    rw [h1,one_mul] at h
    simpa [span,two_mul] using h
  have hf : ¬ p ∣ N+0-k :=
    obstruction hp hp5 hn he (by omega) (by omega) (by omega) (by omega)
      hp.not_dvd_one hexp hsq h1
  have ht : ¬ p ∣ N+1-k :=
    obstruction hp hp5 hn he le_rfl hk0 (by omega) (by omega)
      (fun hh => by have := Nat.le_of_dvd (by decide : 0 < 2) hh; omega)
      hexp hsq (by rwa [show N+1-k=N-k+1 by omega])
  intro hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact hf h
  · exact ht (by rwa [show N+1-k=N-k+1 by omega])

private theorem base_period_sq {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hr : 0 < n % (p*(p-1))) :
    span n 0 p ≡ span (n % (p*(p-1))) 0 p [MOD p^2] := by
  let T := p*(p-1)
  apply (ZMod.natCast_eq_natCast_iff _ _ (p^2)).mp
  simp only [span_cast,window,zero_add]
  apply sum_congr rfl
  intro i hi
  by_cases hz : i = 0
  · subst i
    rw [Nat.cast_zero,zero_pow hn.ne',zero_pow hr.ne']
  have hc : i.Coprime (p^2) := by
    refine Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr ?_).symm)
    intro h
    exact (mem_range.mp hi).not_ge (Nat.le_of_dvd (by omega) h)
  have he := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2)] at he
  have het : i^T ≡ 1 [MOD p^2] := by simpa only [T,show 2-1=1 by decide,pow_one] using he
  have he' : (i : ZMod (p^2))^T=1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ (p^2)).mpr het
  change (i : ZMod (p^2))^n = (i : ZMod (p^2))^(n%T)
  nth_rw 1 [← Nat.mod_add_div n T]
  rw [pow_add,pow_mul,he',one_pow,mul_one]

private def screened (p : ℕ) : Prop :=
  ∀ r : Fin (p*(p-1)),
    (r.val%2=0 ∧ r.val%(p-1)≠0 ∧ r.val%p≠0) → (span r.val 0 p)%(p^2)≠0

private theorem small_prime_certificate (p : ℕ) (hp : p ∈ ({5,7,11,13,17,19,23,29,31} : Finset ℕ)) :
    screened p := by
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold screened <;> decide +kernel

/-- At each of these nine primes, the complete sum has exactly one factor
of p whenever both p and p−1 fail to divide the even exponent. -/
theorem small_prime_sieve {p n k N : ℕ} (hp : p ∈ ({5,7,11,13,17,19,23,29,31} : Finset ℕ))
    (hn : 2 ≤ n) (he : Even n) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hpair : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (hexp : ¬ (p-1) ∣ n) (hnp : ¬ p ∣ n) :
    ¬ p ∣ (N-k)*(N-k+1) := by
  have hp5 : 5 ≤ p := by simpa using
    (show ∀ x ∈ ({5,7,11,13,17,19,23,29,31} : Finset ℕ), 5 ≤ x by decide) p hp
  have hpr : p.Prime := by
    have hh := hp
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  apply prime_square_length_sieve hpr hp5 hn he hk0 hk hpair hs hexp
  let T := p*(p-1)
  have hpos : 0 < T := Nat.mul_pos hpr.pos (by omega)
  have hm1 : n%T%(p-1) ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
    exact fun h => hexp (Nat.dvd_of_mod_eq_zero h)
  have hm2 : n%T%p ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    exact fun h => hnp (Nat.dvd_of_mod_eq_zero h)
  have hm0 : n%T%2 = 0 := by
    have ht : 2 ∣ T := by
      obtain ⟨j,hj⟩ := hpr.odd_of_ne_two (by omega)
      exact dvd_mul_of_dvd_right (show 2 ∣ p-1 from ⟨j,by omega⟩) p
    rw [Nat.mod_mod_of_dvd _ ht]
    exact Nat.even_iff.mp he
  have hh := small_prime_certificate p hp ⟨n%T,Nat.mod_lt _ hpos⟩ ⟨hm0,hm1,hm2⟩
  have hper := base_period_sq hpr (by omega : 0 < n) (show 0 < n%T by
    by_contra ht
    have hh : n%T=0 := by omega
    exact hm2 (by simp [hh]))
  intro h
  exact hh (hper.symm.trans h.modEq_zero_nat)

-- CRT counting pattern adapted from @damred (PR #260084).
private def combine (m p : ℕ) (s t : Finset ℕ) : Finset ℕ :=
  (range (m*p)).filter fun l => l%m ∈ s ∧ l%p ∈ t

private theorem combine_mem {m p l : ℕ} (hm : 0 < m) (hp : 0 < p) {s t : Finset ℕ}
    (hs : l%m ∈ s) (ht : l%p ∈ t) : l%(m*p) ∈ combine m p s t := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hp)), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m p), Nat.mod_mod_of_dvd _ (dvd_mul_left p m)]
  exact ⟨hs,ht⟩

private theorem combine_card {m p : ℕ} (h : m.Coprime p) (s t : Finset ℕ) :
    (combine m p s t).card ≤ s.card*t.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun l : ℕ => (l%m,l%p))
  · intro l hl
    exact mem_product.mpr (mem_filter.mp hl).2
  · intro a ha b hb hab
    obtain ⟨ha',_⟩ := mem_filter.mp ha
    obtain ⟨hb',_⟩ := mem_filter.mp hb
    have hm : a ≡ b [MOD m] := congrArg Prod.fst hab
    have hp : a ≡ b [MOD p] := congrArg Prod.snd hab
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨hm,hp⟩).eq_of_lt_of_lt
      (mem_range.mp ha') (mem_range.mp hb')


private def residue (p : ℕ) : Finset ℕ :=
  (range p).filter fun l => l ≠ 0 ∧ l+1 ≠ p

private theorem residue_mem {p L : ℕ} (hp : Nat.Prime p)
    (hd : ¬ p ∣ L*(L+1)) : L%p ∈ residue p := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_, ?_⟩
  · intro h
    exact hd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
  · intro h
    apply hd
    apply dvd_mul_of_dvd_right
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod L 1, Nat.mod_eq_of_lt hp.one_lt, h, Nat.mod_self]

private def sieve0 : Finset ℕ := residue 5

private theorem sieve0_card : sieve0.card ≤ 3 := by decide +kernel

private def sieve1 : Finset ℕ := combine 5 7 sieve0 (residue 7)

private theorem sieve1_card : sieve1.card ≤ 15 := by
  unfold sieve1
  have localCard : (residue 7).card = 5 := by decide +kernel
  exact (combine_card (m := 5) (p := 7) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve0_card)

private def sieve2 : Finset ℕ := combine 35 11 sieve1 (residue 11)

private theorem sieve2_card : sieve2.card ≤ 135 := by
  unfold sieve2
  have localCard : (residue 11).card = 9 := by decide +kernel
  exact (combine_card (m := 35) (p := 11) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve1_card)

private def sieve3 : Finset ℕ := combine 385 13 sieve2 (residue 13)

private theorem sieve3_card : sieve3.card ≤ 1485 := by
  unfold sieve3
  have localCard : (residue 13).card = 11 := by decide +kernel
  exact (combine_card (m := 385) (p := 13) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve2_card)

private def sieve4 : Finset ℕ := combine 5005 17 sieve3 (residue 17)

private theorem sieve4_card : sieve4.card ≤ 22275 := by
  unfold sieve4
  have localCard : (residue 17).card = 15 := by decide +kernel
  exact (combine_card (m := 5005) (p := 17) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve3_card)

private def sieve5 : Finset ℕ := combine 85085 19 sieve4 (residue 19)

private theorem sieve5_card : sieve5.card ≤ 378675 := by
  unfold sieve5
  have localCard : (residue 19).card = 17 := by decide +kernel
  exact (combine_card (m := 85085) (p := 19) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve4_card)

private def sieve6 : Finset ℕ := combine 1616615 23 sieve5 (residue 23)

private theorem sieve6_card : sieve6.card ≤ 7952175 := by
  unfold sieve6
  have localCard : (residue 23).card = 21 := by decide +kernel
  exact (combine_card (m := 1616615) (p := 23) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve5_card)

private def sieve7 : Finset ℕ := combine 37182145 29 sieve6 (residue 29)

private theorem sieve7_card : sieve7.card ≤ 214708725 := by
  unfold sieve7
  have localCard : (residue 29).card = 27 := by decide +kernel
  exact (combine_card (m := 37182145) (p := 29) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve6_card)

private def sieve8 : Finset ℕ := combine 1078282205 31 sieve7 (residue 31)

private theorem sieve8_card : sieve8.card ≤ 6226553025 := by
  unfold sieve8
  have localCard : (residue 31).card = 29 := by decide +kernel
  exact (combine_card (m := 1078282205) (p := 31) (by decide) _ _).trans
    (by rw [localCard]; exact Nat.mul_le_mul_right _ sieve7_card)

/-- The nine-prime sieve retains fewer than 19% of length residues. -/
theorem nine_prime_residue_bound : sieve8.card ≤ 6226553025 := sieve8_card

/-- All nine sieves apply simultaneously in this exponent progression. -/
theorem nine_prime_length_mem {n k N : ℕ} (hn : 2 ≤ n)
    (hclass : n ≡ 2 [MOD 4813451763120]) (hk0 : 1 ≤ k) (hk : k+2 ≤ N)
    (hpair : (N-1)^n+(N-2)^n ≤ N^n) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (N-k)%33426748355 ∈ sieve8 := by
  have he : Even n := Nat.even_iff.mpr (hclass.of_dvd (by decide : 2 ∣ 4813451763120))
  have pass5 : (N-k)%5 ∈ residue 5 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(5-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 5-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%5 ≠ 0) <|
        (hclass.of_dvd (by decide : 5 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass7 : (N-k)%7 ∈ residue 7 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(7-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 7-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%7 ≠ 0) <|
        (hclass.of_dvd (by decide : 7 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass11 : (N-k)%11 ∈ residue 11 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(11-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 11-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%11 ≠ 0) <|
        (hclass.of_dvd (by decide : 11 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass13 : (N-k)%13 ∈ residue 13 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(13-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 13-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%13 ≠ 0) <|
        (hclass.of_dvd (by decide : 13 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass17 : (N-k)%17 ∈ residue 17 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(17-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 17-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%17 ≠ 0) <|
        (hclass.of_dvd (by decide : 17 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass19 : (N-k)%19 ∈ residue 19 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(19-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 19-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%19 ≠ 0) <|
        (hclass.of_dvd (by decide : 19 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass23 : (N-k)%23 ∈ residue 23 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(23-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 23-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%23 ≠ 0) <|
        (hclass.of_dvd (by decide : 23 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass29 : (N-k)%29 ∈ residue 29 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(29-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 29-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%29 ≠ 0) <|
        (hclass.of_dvd (by decide : 29 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have pass31 : (N-k)%31 ∈ residue 31 := by
    apply residue_mem (by decide)
    exact small_prime_sieve (by decide) hn he hk0 hk hpair hs
      (fun h => (by decide : 2%(31-1) ≠ 0) <|
        (hclass.of_dvd (by decide : 31-1 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
      (fun h => (by decide : 2%31 ≠ 0) <|
        (hclass.of_dvd (by decide : 31 ∣ 4813451763120)).symm.trans h.modEq_zero_nat)
  have step1 : (N-k)%35 ∈ sieve1 :=
    combine_mem (m := 5) (p := 7) (by decide) (by decide) pass5 pass7
  have step2 : (N-k)%385 ∈ sieve2 :=
    combine_mem (m := 35) (p := 11) (by decide) (by decide) step1 pass11
  have step3 : (N-k)%5005 ∈ sieve3 :=
    combine_mem (m := 385) (p := 13) (by decide) (by decide) step2 pass13
  have step4 : (N-k)%85085 ∈ sieve4 :=
    combine_mem (m := 5005) (p := 17) (by decide) (by decide) step3 pass17
  have step5 : (N-k)%1616615 ∈ sieve5 :=
    combine_mem (m := 85085) (p := 19) (by decide) (by decide) step4 pass19
  have step6 : (N-k)%37182145 ∈ sieve6 :=
    combine_mem (m := 1616615) (p := 23) (by decide) (by decide) step5 pass23
  have step7 : (N-k)%1078282205 ∈ sieve7 :=
    combine_mem (m := 37182145) (p := 29) (by decide) (by decide) step6 pass29
  exact combine_mem (m := 1078282205) (p := 31) (by decide) (by decide) step7 pass31

private def PrimeSquareTests (n k N : ℕ) : Prop :=
  (Even n → ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p-1) ∣ n →
    ¬ p^2 ∣ span n 0 p → ¬ p ∣ (N-k)*(N-k+1)) ∧
  (Even n → ∀ p ∈ ({5,7,11,13,17,19,23,29,31} : Finset ℕ),
    ¬ (p-1) ∣ n → ¬ p ∣ n → ¬ p ∣ (N-k)*(N-k+1)) ∧
  (n ≡ 2 [MOD 4813451763120] → (N-k)%33426748355 ∈ sieve8)

private def PrimeObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    PrimeSquareTests n k N

def H1 : Prop := PrimeObstruction

theorem prime_obstruction : H1 := by
  intro n k N hn hN hk hp hs
  obtain ⟨hl,hh⟩ := mem_Icc.mp hk
  have hk' : k+2 ≤ N := by omega
  refine ⟨?_,?_,?_⟩
  · intro he p hpr hp5 hnd hq
    exact prime_square_length_sieve hpr hp5 (by omega) he hl hk' hp hs hnd hq
  · intro he p hm hnd hnp
    exact small_prime_sieve hm (by omega) he hl hk' hp hs hnd hnp
  · intro hc
    exact nine_prime_length_mem (by omega) hc hl hk' hp hs
def H2 : Prop :=
  PrimeObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    PrimeSquareTests n k N

-- Parent endpoint bound and divisibility reduction: @ArtemCherbaev.
theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1.H1 := by
  intro htest hsearch
  obtain ⟨n,N,k,hn,hN,hk,hp,he,_⟩ := hsearch htest
  refine ⟨n,N,k,hn,hN,hk,hp,?_⟩
  intro p hmem
  obtain ⟨hp',_,hN0⟩ := Nat.mem_primeFactors.mp hmem
  rw [he]
  apply (hp'.pow_dvd_iff_le_factorization (pow_ne_zero _ hN0)).mpr
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- With the parent prefix bound, already proved separately, the restriction
does not discard any possible solution. -/
theorem restricted_witness_iff (hprefix : OMA.R_OeisA230718_conjecture_R1.H2) :
    H2 ↔ OMA.R_OeisA230718_conjecture_R1.H1 := by
  refine ⟨main prime_obstruction, ?_⟩
  rintro ⟨n,N,k,hn,hN,hk,hpair,hd⟩ htest
  let S := ∑ i ∈ Ico k N, i^n
  have ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hpos : 0 < S := lt_of_lt_of_le (pow_pos (by omega : 0 < k) n)
    (single_le_sum (fun i _ => Nat.zero_le (i^n)) (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  have hpre : S ≤ ∑ i ∈ range N, i^n := by
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => Nat.zero_le (i^n))
  have hslt := hpre.trans_lt (hprefix n N hn hN hbound hpair)
  have hdiv : N^n ∣ S := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero n (by omega)) hpos.ne').mp
    intro p hp
    by_cases hpd : p ∣ N
    · have h := hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)
      simpa [Nat.factorization_pow,S] using (hp.pow_dvd_iff_le_factorization hpos.ne').mp h
    · simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpd]
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hq1
    have hq0 : q ≠ 0 := by intro hh; simp [hh] at hq; omega
    have hh := Nat.mul_le_mul_left (N^n) (show 2 ≤ q by omega)
    rw [Nat.mul_comm (N^n) 2] at hh
    omega
  have he : S = N^n := by simpa [hq1] using hq
  exact ⟨n,N,k,hn,hN,hk,hpair,he,htest n k N hn hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R21
