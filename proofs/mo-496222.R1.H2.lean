import OMAReductions.R_mo_496222_R1
import Mathlib

/-!
The odd-prime Franel valuation. Polynomial Frobenius gives a block
congruence for signed binomial rows. First-order power lifting then
reduces the difference between successive Franel sums to a difference
of alternating binomial sums, which vanishes exactly.
-/

/- First-order power congruences for the odd-prime Franel sum. -/

open Finset
open scoped BigOperators

namespace FranelOdd

private theorem binomial_split {R : Type*} [CommRing R] (x y : R) (p : ℕ)
    (hp : 2 ≤ p) :
    (x+y)^p - y^p - (p:R)*x*y^(p-1) =
      x^p + ∑ j ∈ Ico 2 p, x^j*y^(p-j)*(p.choose j : R) := by
  have rng : range (p+1) = insert 0 (insert 1 (insert p (Ico 2 p))) := by
    ext k
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  rw [add_pow,rng,sum_insert (by simp [show 0≠p by omega]),
    sum_insert (by simp [show 1≠p by omega]),sum_insert (by simp)]
  simp [Nat.choose_one_right]
  ring

private theorem choose_cast_dvd {R : Type*} [CommRing R] {p j : ℕ}
    (hp : p.Prime) (hj : j ≠ 0) (hjp : j < p) :
    (p:R) ∣ (p.choose j:R) := by
  obtain ⟨t,ht⟩ := hp.dvd_choose_self hj hjp
  exact ⟨(t:R),by rw [ht,Nat.cast_mul]⟩

theorem frobenius_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (x y : R) :
    (p:R) ∣ (x+y)^p - x^p - y^p := by
  have hsum : (p:R) ∣ ∑ j ∈ Ico 2 p, x^j*y^(p-j)*(p.choose j:R) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hj2,hjp⟩ := mem_Ico.mp hj
    exact dvd_mul_of_dvd_right (choose_cast_dvd hp (by omega) hjp) _
  have hl : (p:R) ∣ (p:R)*x*y^(p-1) :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have eq := binomial_split x y p hp.two_le
  have e : (x+y)^p-x^p-y^p =
      (p:R)*x*y^(p-1)+∑ j ∈ Ico 2 p,x^j*y^(p-j)*(p.choose j:R) := by
    linear_combination eq
  rw [e]
  exact dvd_add hl hsum

private theorem step_linear_delta {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    (x y : ℤ) (hx : (p:ℤ)^s ∣ x) (hy : (p:ℤ) ∣ y-1) :
    (p:ℤ)^(s+2) ∣ (x+y)^p - y^p - (p:ℤ)*x := by
  have high : (p:ℤ)^(s+2) ∣ x^p := by
    have hmul := Nat.mul_le_mul_left s hp3
    refine (pow_dvd_pow _ (show s+2 ≤ s*p by omega)).trans ?_
    simpa only [pow_mul] using pow_dvd_pow_of_dvd hx p
  have mids : (p:ℤ)^(s+2) ∣ ∑ j ∈ Ico 2 p,x^j*y^(p-j)*(p.choose j:ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hj2,hjp⟩ := mem_Ico.mp hj
    have hmul := Nat.mul_le_mul_left s hj2
    have hc := choose_cast_dvd (R := ℤ) hp (show j≠0 by omega) hjp
    have hxj : (p:ℤ)^(s*j) ∣ x^j := by simpa only [pow_mul] using pow_dvd_pow_of_dvd hx j
    have hm := mul_dvd_mul hxj hc
    have hweak : (p:ℤ)^(s+2) ∣ (p:ℤ)^(s*j)*(p:ℤ) := by
      rw [←pow_succ]
      exact pow_dvd_pow _ (by omega)
    rw [show x^j*y^(p-j)*(p.choose j:ℤ) = (x^j*(p.choose j:ℤ))*y^(p-j) by ring]
    exact dvd_mul_of_dvd_left (hweak.trans hm) _
  have hyv : (p:ℤ) ∣ y^(p-1)-1 := hy.trans (by
    simpa only [one_pow] using sub_dvd_pow_sub_pow y 1 (p-1))
  have hl : (p:ℤ)^(s+2) ∣ (p:ℤ)*x*(y^(p-1)-1) := by
    have hm := mul_dvd_mul (mul_dvd_mul (dvd_refl (p:ℤ)) hx) hyv
    simpa only [← pow_succ',← pow_succ, Nat.add_assoc] using hm
  have eq := binomial_split x y p hp.two_le
  have e : (x+y)^p - y^p - (p:ℤ)*x =
      (x^p+∑ j ∈ Ico 2 p,x^j*y^(p-j)*(p.choose j:ℤ)) + (p:ℤ)*x*(y^(p-1)-1) := by
    linear_combination eq
  rw [e]
  exact dvd_add (dvd_add high mids) hl

private theorem step_linear {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    {x y : ℤ} (hx : (p:ℤ)^s ∣ x-y) (hy : (p:ℤ) ∣ y-1) :
    (p:ℤ)^(s+2) ∣ x^p - y^p - (p:ℤ)*(x-y) := by
  simpa only [sub_add_cancel] using step_linear_delta hp hp3 hs (x-y) y hx hy

theorem power_linear {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    {x y : ℤ} (hx : (p:ℤ)^s ∣ x-y) (hy : (p:ℤ) ∣ y-1) (m : ℕ) :
    (p:ℤ)^(s+m+1) ∣ x^(p^m) - y^(p^m) - (p:ℤ)^m*(x-y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u := x^(p^m)
    let v := y^(p^m)
    have small : (p:ℤ)^(s+m) ∣ u-v := by
      have p1 : (p:ℤ)^(s+m) ∣ (p:ℤ)^m*(x-y) := by
        rw [Nat.add_comm s m,pow_add]
        exact mul_dvd_mul_left _ hx
      have p2 : (p:ℤ)^(s+m) ∣ u-v-(p:ℤ)^m*(x-y) :=
        (pow_dvd_pow _ (by omega)).trans ih
      rw [show u-v=(p:ℤ)^m*(x-y)+(u-v-(p:ℤ)^m*(x-y)) by ring]
      exact dvd_add p1 p2
    have ones : (p:ℤ) ∣ v-1 := hy.trans (by
      simpa only [v,one_pow] using sub_dvd_pow_sub_pow y 1 (p^m))
    have h1 := step_linear hp hp3 (s := s+m) (by omega) small ones
    have h2 : (p:ℤ)^(s+(m+1)+1) ∣ (p:ℤ)*(u-v-(p:ℤ)^m*(x-y)) := by
      rw [show s+(m+1)+1=(s+m+1)+1 by omega,pow_succ']
      exact mul_dvd_mul_left _ ih
    have e := dvd_add (show (p:ℤ)^(s+(m+1)+1) ∣ u^p-v^p-(p:ℤ)*(u-v) by
      simpa only [show s+(m+1)+1=s+m+2 by omega] using h1) h2
    rw [pow_succ p m,pow_mul x,pow_mul y,pow_succ' (p:ℤ) m]
    change (p:ℤ)^(s+(m+1)+1) ∣ u^p-v^p-((p:ℤ)*(p:ℤ)^m)*(x-y)
    rw [show u^p-v^p-((p:ℤ)*(p:ℤ)^m)*(x-y) =
      (u^p-v^p-(p:ℤ)*(u-v))+(p:ℤ)*(u-v-(p:ℤ)^m*(x-y)) by ring]
    exact e

end FranelOdd

/- Block congruences for the signed binomial row of prime-power length. -/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FranelOdd

def signed (Q k : ℕ) : ℤ := (-1:ℤ)^k * ((Q-1).choose k:ℤ)

private theorem coeff_signedPoly {R : Type*} [CommRing R] (n k : ℕ) :
    ((1-X : R[X])^n).coeff k = (-1:R)^k*(n.choose k:R) := by
  rw [show (1-X:R[X]) = -X+1 by ring, add_pow,finsetSum_coeff]
  have e (i : ℕ) :
      ((-X:R[X])^i * (1:R[X])^(n-i)*(n.choose i:R[X])).coeff k =
        if i=k then (-1:R)^i*(n.choose i:R) else 0 := by
    rw [show (-X:R[X])=C (-1:R)*X by simp, mul_pow,
      ← map_pow C,one_pow,mul_one,← C_eq_natCast,coeff_mul_C,coeff_C_mul,coeff_X_pow]
    split_ifs <;> simp_all
  rw [sum_congr rfl (fun i _ => e i),sum_ite_eq']
  split_ifs with hk
  · rfl
  · have hz : n.choose k=0 := Nat.choose_eq_zero_of_lt (by simpa using hk)
    simp [hz]

private theorem frobenius_row {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (q : ℕ) :
    ((1-X : (ZMod (p^(q+1)))[X]))^(p^(q+1)) = (1-X^p)^(p^q) := by
  have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have base : (p:ℤ[X]) ∣ (1-X)^p-(1-X^p) := by
    rw [show (1-X:ℤ[X])^p-(1-X^p) = ((-X)+1)^p-(-X)^p-1^p by
      rw [hodd.neg_pow,one_pow]
      ring]
    exact frobenius_dvd hp (-X) 1
  obtain ⟨U,hU⟩ := dvd_sub_pow_of_dvd_sub base q
  have e := congrArg (Polynomial.mapRingHom (Int.castRingHom (ZMod (p^(q+1))))) hU
  simp only [map_sub,map_mul,map_pow,map_one,map_natCast] at e
  have hz : (p:(ZMod (p^(q+1)))[X])^(q+1)=0 := by
    rw [← Nat.cast_pow,← C_eq_natCast,ZMod.natCast_self,map_zero]
  rw [hz,zero_mul,sub_eq_zero] at e
  simpa only [←pow_mul, ←pow_succ' p q,Polynomial.coe_mapRingHom,map_X] using e

private theorem coeff_geometric {R : Type*} [CommRing R] (p r : ℕ) :
    ((∑ j ∈ range p,(X:R[X])^j)).coeff r = if r<p then 1 else 0 := by
  rw [finsetSum_coeff]
  simp [coeff_X_pow,mem_range]

private theorem block_poly {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (q : ℕ) :
    ((1-X : (ZMod (p^(q+1)))[X]))^(p^(q+1)-1) =
      expand _ p ((1-X)^(p^q-1)) * (∑ r ∈ range p, X^r) := by
  let R := ZMod (p^(q+1))
  let S : R[X] := ∑ r ∈ range p,X^r
  have h1 : 0<p^(q+1) := Nat.pow_pos hp.pos
  have h2 : 0<p^q := Nat.pow_pos hp.pos
  have geo : (1-X:R[X])*S = 1-X^p := by
    have he := geom_sum_mul (X:R[X]) p
    dsimp [S]
    linear_combination -he
  change ((1-X:R[X]))^(p^(q+1)-1) = expand R p ((1-X)^(p^q-1))*S
  simp only [map_pow,map_sub,map_one,expand_X]
  have reg : (X-C (1:R)).Monic := monic_X_sub_C _
  apply reg.isRegular.left
  rw [C_1]
  have H :
      (1-X:R[X])*((1-X)^(p^(q+1)-1)) =
        (1-X)*((1-X^p)^(p^q-1)*S) := by
    calc
     _ = (1-X)^(p^(q+1)) := by
       rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤p^(q+1))]
     _ = (1-X^p)^(p^q) := frobenius_row hp hp3 q
     _ = _ := by
       rw [show (1-X:R[X])*((1-X^p)^(p^q-1)*S)=
         (1-X^p)^(p^q-1)*((1-X)*S) by ring,geo,← pow_succ,
         Nat.sub_add_cancel (by omega : 1≤p^q)]
  linear_combination -H

private theorem coeff_block {R : Type*} [CommRing R] {p : ℕ} (hp : 0<p) (k : ℕ) (f : R[X]) :
    (expand R p f * (∑ j ∈ range p,X^j)).coeff k = f.coeff (k/p) := by
  rw [coeff_mul,sum_eq_single (p*(k/p),k%p)]
  · rw [coeff_expand_mul' hp,coeff_geometric,if_pos (Nat.mod_lt _ hp),mul_one]
  · intro ij hm hne
    obtain ⟨u,v⟩ := ij
    have huv : u+v=k := HasAntidiagonal.mem_antidiagonal.mp hm
    rw [coeff_geometric,coeff_expand hp]
    split_ifs with hdiv hv
    · obtain ⟨a,ha⟩ := hdiv
      have ke : k=v+p*a := by omega
      have divk : k/p=a := by
        rw [ke,Nat.add_mul_div_left v a hp,Nat.div_eq_of_lt hv,zero_add]
      have modk : k%p=v := by
        rw [ke,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
      exact (hne (Prod.ext (ha.trans (congrArg (p*·) divk.symm)) modk.symm)).elim
    · simp
    · simp
    · simp
  · intro h
    exact (h (HasAntidiagonal.mem_antidiagonal.mpr (by
      have e := Nat.mod_add_div k p
      omega))).elim

theorem signed_block {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (q k : ℕ) :
    signed (p^(q+1)) k ≡ signed (p^q) (k/p) [ZMOD (p:ℤ)^(q+1)] := by
  have eq := congrArg (fun f : (ZMod (p^(q+1)))[X] => f.coeff k) (block_poly hp hp3 q)
  simp only [coeff_signedPoly,coeff_block hp.pos] at eq
  have cast : (signed (p^(q+1)) k : ZMod (p^(q+1))) =
      (signed (p^q) (k/p) : ZMod (p^(q+1))) := by
    simpa only [signed,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] using eq
  simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff _ _ _).mp cast

end FranelOdd

/- Sum the linearized signed binomial rows, using exact alternating
cancellation to remove the first-order change between adjacent rows. -/

open Finset OMA.S_mo_496222
open scoped BigOperators

namespace FranelOdd

private def weight (p m : ℕ) (x : ℤ) : ℤ := x * (x^(p^m)-1)

private theorem weight_linear {p s m : ℕ} (hp : p.Prime) (hp3 : 3≤p) (hs : 1≤ s)
    {x y : ℤ} (hx : (p:ℤ)^s ∣ x-y) (hy : (p:ℤ) ∣ y-1) :
    (p:ℤ)^(m+s+1) ∣ weight p m x - weight p m y - (p:ℤ)^m*(x-y) := by
  have hv : (p:ℤ)^(m+1) ∣ y^(p^m)-1 := by
    simpa only [one_pow] using dvd_sub_pow_of_dvd_sub hy m
  have h1 : (p:ℤ)^(m+s+1) ∣ (x-y)*(y^(p^m)-1) := by
    rw [show m+s+1=s+(m+1) by omega,pow_add]
    exact mul_dvd_mul hx hv
  have h2 : (p:ℤ)^(m+s+1) ∣ x*(x^(p^m)-y^(p^m)-(p:ℤ)^m*(x-y)) := by
    rw [Nat.add_comm m s]
    exact dvd_mul_of_dvd_right (power_linear hp hp3 hs hx hy m) _
  have unit : (p:ℤ) ∣ x-1 := by
    rw [show x-1=(x-y)+(y-1) by ring]
    have hpdiv : (p:ℤ) ∣ (p:ℤ)^s := by
      simpa only [pow_one] using pow_dvd_pow (p:ℤ) hs
    exact dvd_add (hpdiv.trans hx) hy
  have h3 : (p:ℤ)^(m+s+1) ∣ (x-1)*((p:ℤ)^m*(x-y)) := by
    rw [show m+s+1=1+(m+s) by omega,pow_add,pow_one,pow_add]
    exact mul_dvd_mul unit (mul_dvd_mul_left _ hx)
  rw [show weight p m x-weight p m y-(p:ℤ)^m*(x-y) =
      (x-y)*(y^(p^m)-1)+x*(x^(p^m)-y^(p^m)-(p:ℤ)^m*(x-y))+
      (x-1)*((p:ℤ)^m*(x-y)) by unfold weight; ring]
  exact dvd_add (dvd_add h1 h2) h3

private theorem signed_sum (Q : ℕ) (hQ : 1 < Q) :
    ∑ k ∈ range Q, signed Q k = 0 := by
  have e := add_pow (-1:ℤ) 1 (Q-1)
  rw [show (-1:ℤ)+1=0 by decide,zero_pow (by omega : Q-1≠0),
    Nat.sub_add_cancel (by omega : 1≤Q)] at e
  simpa only [signed,one_pow,mul_one] using e.symm

private theorem signed_ones {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (q k : ℕ) (hk : k < p^q) :
    signed (p^q) k ≡ 1 [ZMOD (p:ℤ)] := by
  induction q generalizing k with
  | zero =>
    have e : k=0 := by simpa using hk
    simp [e,signed]
  | succ q ih =>
    have hdiv : k/p < p^q := by
      apply (Nat.div_lt_iff_lt_mul hp.pos).2
      simpa only [pow_succ] using hk
    have hd : (p:ℤ) ∣ (p:ℤ)^(q+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    exact ((signed_block hp hp3 q k).of_dvd hd).trans (ih _ hdiv)

private theorem row_weight_sum (p m Q : ℕ) (hp : p.Prime) (hp3 : 3≤p) (hQ : 1<Q) :
    ∑ k ∈ range Q, weight p m (signed Q k) = (franel (Q-1) (p^m+1):ℤ) := by
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have he : Even (p^m+1) := (ho.pow).add_odd odd_one
  have hpow (k : ℕ) : signed Q k^(p^m+1) = (((Q-1).choose k:ℤ))^(p^m+1) := by
    rw [signed,mul_pow,←pow_mul,Nat.mul_comm k,pow_mul,he.neg_one_pow,one_pow,one_mul]
  calc
    _ = ∑ k ∈ range Q, (signed Q k^(p^m+1)-signed Q k) := by
      apply sum_congr rfl
      intro k _
      rw [weight,pow_succ',mul_sub,mul_one]
    _ = _ := by
      rw [sum_sub_distrib,signed_sum Q hQ,sub_zero]
      simp only [hpow,franel,Nat.cast_sum,Nat.cast_pow,Nat.sub_add_cancel (by omega : 1≤Q)]

private theorem sum_blocks (p N : ℕ) (hp : 0<p) (f : ℕ→ℤ) :
    ∑ k ∈ range (p*N), f (k/p) = (p:ℤ)*∑ j ∈ range N,f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    calc
      _ = ∑ _j ∈ range p,f N := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.add_comm (p*N) j,Nat.add_mul_div_left j N hp,
          Nat.div_eq_of_lt (mem_range.mp hj),zero_add]
      _ = _ := by simp [sum_const]

private theorem residue_one {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (m : ℕ) :
    (p:ℤ)^(m+2) ∣ (franel (p-1) (p^m+1):ℤ)+(p:ℤ)^(m+1) := by
  have step (k : ℕ) (hk : k∈range p) :
      (p:ℤ)^(m+2) ∣ weight p m (signed p k) - (p:ℤ)^m*(signed p k-1) := by
    have eq := signed_ones hp hp3 1 k (by simpa using mem_range.mp hk)
    have hx : (p:ℤ)^1 ∣ signed p k-1 := by simpa only [pow_one] using eq.symm.dvd
    simpa only [weight,one_pow,sub_self,mul_zero,sub_zero,Nat.add_comm 1 m,Nat.add_assoc]
      using (weight_linear (m := m) hp hp3 le_rfl hx (by simp : (p:ℤ) ∣ (1:ℤ)-1))
  have total := Finset.dvd_sum step
  simp only [sum_sub_distrib,← mul_sum] at total
  rw [row_weight_sum p m p hp hp3 (by omega),signed_sum p (by omega)] at total
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,zero_sub,mul_neg,sub_neg_eq_add] at total
  rwa [←pow_succ] at total

private theorem residue_step {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (m q : ℕ) (hq : 1≤q) :
    (p:ℤ)^(m+q+2) ∣ (franel (p^(q+1)-1) (p^m+1):ℤ) -
      (p:ℤ)*(franel (p^q-1) (p^m+1):ℤ) := by
  let Q := p^(q+1)
  let N := p^q
  let x := signed Q
  let y : ℕ→ℤ := fun k => signed N (k/p)
  have eqQ : Q=p*N := pow_succ' p q
  have n1 : 1<N := by
    exact one_lt_pow₀ (by omega : 1<p) (by omega : q≠0)
  have q1 : 1<Q := by rw [eqQ]; nlinarith
  have step (k : ℕ) (hk : k∈range Q) :
      (p:ℤ)^(m+q+2) ∣ weight p m (x k) - weight p m (y k) - (p:ℤ)^m*(x k-y k) := by
    have hx : (p:ℤ)^(q+1) ∣ x k-y k := (signed_block hp hp3 q k).symm.dvd
    have hi : k/p<N := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa only [Q,N,pow_succ] using mem_range.mp hk)
    have hy : (p:ℤ) ∣ y k-1 := (signed_ones hp hp3 q (k/p) hi).symm.dvd
    simpa only [show m+(q+1)+1=m+q+2 by omega] using weight_linear (m := m) hp hp3 (by omega) hx hy
  have total := Finset.dvd_sum step
  simp only [sum_sub_distrib,← mul_sum] at total
  have sumx : ∑ k ∈ range Q,x k = 0 := signed_sum Q q1
  have sumy : ∑ k ∈ range Q,y k = 0 := by
    rw [eqQ]
    change (∑ k ∈ range (p*N),signed N (k/p)) = 0
    rw [sum_blocks p N hp.pos (signed N),signed_sum N n1,mul_zero]
  have xw : ∑ k ∈ range Q,weight p m (x k) = (franel (Q-1) (p^m+1):ℤ) :=
    row_weight_sum p m Q hp hp3 q1
  have yw : ∑ k ∈ range Q,weight p m (y k) = (p:ℤ)*(franel (N-1) (p^m+1):ℤ) := by
    rw [eqQ]
    change (∑ k ∈ range (p*N),weight p m (signed N (k/p))) = _
    rw [sum_blocks p N hp.pos (fun j => weight p m (signed N j)),row_weight_sum p m N hp hp3 n1]
  rw [xw,yw,sumx,sumy,sub_self,mul_zero,sub_zero] at total
  exact total

/-- The full signed residue, one power beyond the claimed valuation. -/
theorem franel_residue {p : ℕ} (hp : p.Prime) (hp3 : 3≤p) (m q : ℕ) (hq : 1≤q) :
    (p:ℤ)^(m+q+1) ∣ (franel (p^q-1) (p^m+1):ℤ)+(p:ℤ)^(m+q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases q0 : q=0
    · subst q
      simpa only [zero_add,pow_one,show m+1+1=m+2 by omega] using residue_one hp hp3 m
    · have diff := residue_step hp hp3 m q (by omega)
      have prev := mul_dvd_mul_left (p:ℤ) (ih (by omega))
      have prev' : (p:ℤ)^(m+q+2) ∣
          (p:ℤ)*(franel (p^q-1) (p^m+1):ℤ)+(p:ℤ)^(m+q+1) := by
        rw [pow_succ' (p:ℤ) (m+q+1)]
        simpa only [mul_add,← pow_succ'] using prev
      have eq : (franel (p^(q+1)-1) (p^m+1):ℤ)+(p:ℤ)^(m+(q+1)) =
          ((franel (p^(q+1)-1) (p^m+1):ℤ)-(p:ℤ)*(franel (p^q-1) (p^m+1):ℤ))+
          ((p:ℤ)*(franel (p^q-1) (p^m+1):ℤ)+(p:ℤ)^(m+q+1)) := by
        rw [show m+(q+1)=m+q+1 by omega]
        ring
      rw [eq,show m+(q+1)+1=m+q+2 by omega]
      exact dvd_add diff prev'

end FranelOdd

/-
For an odd prime p, the Franel sum with row p^q-1 and exponent p^m+1
is congruent to -p^(m+q) modulo p^(m+q+1). This is the odd-prime
case of the question at https://mathoverflow.net/questions/496222.
-/
open OMA.S_mo_496222

theorem OMA.solution : OMA.R_mo_496222_R1.H2 := by
  intro p m q hp hp2 _ hq
  let k := m+q
  let F := franel (p^q-1) (p^m+1)
  have hp3 : 3≤p := hp2
  have e : (p:ℤ)^(k+1) ∣ (F:ℤ)+(p:ℤ)^k := FranelOdd.franel_residue hp hp3 m q hq
  have ndPow : ¬ (p:ℤ)^(k+1) ∣ (p:ℤ)^k := by
    intro h
    have hn : p^(k+1) ∣ p^k := by exact_mod_cast h
    have le := Nat.le_of_dvd (Nat.pow_pos hp.pos) hn
    have lt := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    exact (Nat.not_lt_of_ge le) lt
  have hUpper : ¬ (p:ℤ)^(k+1) ∣ (F:ℤ) := by
    intro h
    apply ndPow
    simpa only [add_sub_cancel_left] using dvd_sub e h
  have hLower : (p:ℤ)^k ∣ (F:ℤ) := by
    have z := dvd_sub ((pow_dvd_pow (p:ℤ) (Nat.le_succ k)).trans e)
      (dvd_refl ((p:ℤ)^k))
    simpa only [add_sub_cancel_right] using z
  have lo : p^k ∣ F := by exact_mod_cast hLower
  have hi : ¬ p^(k+1) ∣ F := by exact_mod_cast hUpper
  have hF : F ≠ 0 := by
    intro h
    exact hi (h ▸ dvd_zero _)
  have hlo := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hF).mp lo
  have hhi : ¬ k+1 ≤ padicValNat p F := fun h =>
    hi ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one hF).mpr h)
  change padicValNat p F = k
  omega
