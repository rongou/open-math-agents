import OMAReductions.R_mo_491655_R1
import Mathlib

-- Reduction mo-491655.R1.H2.R1 of step mo-491655.R1.H2 (Sun's weighted congruence for a_n(2), MathOverflow 491655)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. H1 is an exact identity (a telescoping certificate);
-- H2 is the remaining open congruence, stated with binomial coefficients only.
--
-- Notation: X(n,i,j) = C(n,i)^2 C(n,j)^2 C(i+j,i) 2^(i+j), so a_n(2) = sum_{i,j<=n} X(n,i,j) and
-- sum_{i,j} (i+j) X(n,i,j) = 2 a_n'(2), where a_n(x) = sum C(n,i)^2 C(n,j)^2 C(i+j,i) x^(i+j).
-- * H1 (provable): N divides sum_{n<N} ((40n+14) a_n(2) - 20 a_n'(2)) for every N >= 1. This is Theorem R at x = 2:
--   with Lam = (1+u)(1+2(1+z)/u)(1+v)(1+2(1+1/z)/v) there is an explicit Laurent polynomial R with
--   sum_{n<N} ((40n+14) a_n(2) - 20 a_n'(2)) = -N CT(R Lam^(N-1)).
-- * H2 (open): p divides sum_{n<p} (11 a_n(2) + 20 a_n'(2)) for the primes p = 1, 3, 7, 9 mod 20, i.e.
--   11 S_p(2) + 20 S_p'(2) = 0 mod p for S_p(x) = sum_{n<p} a_n(x).
-- Since (40n+14-10(i+j)) + (11+10(i+j)) = 5(8n+5) and p <> 5, H1 and H2 give sum_{n<p} (8n+5) a_n(2) = 0 mod p, and
-- R1's moment computation (repeated below, verbatim from R1's main) identifies that sum with the discriminant period W.

noncomputable section
namespace OMA.R_mo_491655_R1_H2_R1
open Finset LaurentPolynomial AddMonoidAlgebra
open OMA.R_mo_491655_R1 (geom_newton geom_weighted choose_top choose_second central_half central_lower)
open scoped BigOperators

/-- Theorem R at x = 2: N divides the partial sums of (40n+14) a_n(2) - 20 a_n'(2), written with binomials. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) * ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)

/-- The open congruence 11 S_p(2) + 20 S_p'(2) = 0 mod p for p = 1, 3, 7, 9 mod 20, written with binomials. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9) →
    (p : ℤ) ∣ ∑ n ∈ Finset.range p, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (11 + 10 * ((i : ℤ) + j)) * ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)

/-- H1 at N = p plus H2 give p | 5 sum_{n<p} (8n+5) a_n(2), hence p | sum (8n+5) a_n(2). -/
theorem weighted_dvd (h1 : H1) (h2 : H2) (p : ℕ) (pp : p.Prime)
    (hp : p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9) :
    (p : ℤ) ∣ ∑ n ∈ range p, (8 * (n : ℤ) + 5) * OMA.S_mo_491655.a n := by
  have e : 5 * ∑ n ∈ range p, (8 * (n : ℤ) + 5) * OMA.S_mo_491655.a n =
      (∑ n ∈ Finset.range p, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) * ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)) +
      ∑ n ∈ Finset.range p, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (11 + 10 * ((i : ℤ) + j)) * ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ) := by
    simp only [OMA.S_mo_491655.a, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
    ring
  have h5 : (p : ℤ) ∣ 5 * ∑ n ∈ range p, (8 * (n : ℤ) + 5) * OMA.S_mo_491655.a n := by
    rw [e]; exact dvd_add (h1 p pp.pos) (h2 p pp hp)
  rcases (Nat.prime_iff_prime_int.mp pp).dvd_or_dvd h5 with h | h
  · exfalso
    have h' : p ∣ 5 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp h'
    subst this
    omega
  · exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_mo_491655_R1.H2 := by
  intro h1 h2 p m pp hm hp
  let _ : Fact p.Prime := ⟨pp⟩
  -- Constant-term extraction in one Laurent variable.
  let ct {R : Type} [CommRing R]  : LaurentPolynomial R →+ R := (Finsupp.applyAddHom (0:ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have ct_apply {R : Type} [CommRing R]  (f : LaurentPolynomial R) : ct f = f.coeff 0 := rfl
  have ct_C_right {R : Type} [CommRing R]  (f : LaurentPolynomial R) (r : R) : ct (f * C r) = ct f * r := by
    rw [← single_eq_C]
    exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _
  have ct_C_left {R : Type} [CommRing R]  (r : R) (f : LaurentPolynomial R) : ct (C r * f) = r * ct f := by
    rw [mul_comm,ct_C_right,mul_comm]
  have coeff_pos {R : Type} [CommRing R]  (n i : ℕ) :
      (((1+T 1 : LaurentPolynomial R)^n).coeff (i:ℤ)) = (n.choose i:R) := by
    let p : Polynomial R := (1+Polynomial.X)^n
    have h : (Polynomial.toLaurent p : LaurentPolynomial R) = (1+T 1)^n := by simp [p]
    rw [← h,coeff_toLaurent]
    change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) p.toFinsupp.coeff) (Nat.castEmbedding i) = _
    rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
    exact Polynomial.coeff_one_add_X_pow R n i
  have shift {R : Type} [CommRing R]  (f : LaurentPolynomial R) (r : R) (i : ℕ) :
      ct (f * (C r * T (-(i:ℤ)))) = f.coeff i * r := by
    rw [← single_eq_C_mul_T,ct_apply,AddMonoidAlgebra.coeff_mul_single_apply]
    simp
  let binBlock {R : Type} [CommRing R]  (u : R) : LaurentPolynomial R := (1+T 1)*(1+C u*T (-1))
  have block_ct {R : Type} [CommRing R]  (u : R) (n : ℕ) :
      ct ((binBlock u)^n) = ∑ i ∈ range (n+1), (n.choose i:R)^2*u^i := by
    classical
    dsimp only [binBlock]; rw [mul_pow,add_comm (1:LaurentPolynomial R) (C u*T (-1)),add_pow (C u*T (-1)) 1,Finset.mul_sum,map_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_pow,T_pow,mul_neg_one,one_pow,mul_one]
    have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
    rw [hc]
    rw [show C u ^ i * T (-(i:ℤ)) * C (n.choose i:R) =
        C (u^i*(n.choose i:R))*T (-(i:ℤ)) by rw [map_mul,map_pow]; ring,shift,coeff_pos]
    ring
  have mixed_ct {R : Type} [CommRing R]  (i j : ℕ) :
      ct ((1+T 1 : LaurentPolynomial R)^i * (1+T (-1))^j) = ((i+j).choose i : R) := by
    have hm : (1+T (-1) : LaurentPolynomial R) = (1+T 1)*T (-1) := by
      rw [add_mul,one_mul,← T_add]
      norm_num [T_zero,add_comm]
    rw [hm,mul_pow,T_pow,mul_neg_one,← mul_assoc,← pow_add]
    have hh := shift (R:=R) ((1+T 1)^ (i+j)) 1 j
    simp only [map_one,one_mul,mul_one] at hh
    rw [hh,coeff_pos]
    rw [Nat.choose_symm_add (a:=i) (b:=j)]
  let zp  : LaurentPolynomial ℤ := 2*(1+T 1)
  let zm  : LaurentPolynomial ℤ := 2*(1+T (-1))
  -- The coefficient of x⁰y⁰z⁰ in this Laurent polynomial to the n-th power is the original aₙ(2).
  let lambda  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) := binBlock (C zp) * C (binBlock zm)
  let period  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+ ℤ := ct.comp (ct.comp ct)
  have scalar_ct  {R : Type} [CommRing R] (c : ℕ) (u : LaurentPolynomial R) :
      ct ((c:LaurentPolynomial R)*u) = (c:R)*ct u := by
    rw [show (c:LaurentPolynomial R)=C (c:R) by simp,ct_C_left]
  have oneLayer  (n : ℕ) :
    ct (lambda^n) = ∑ i ∈ range (n+1),
      C ((n.choose i:LaurentPolynomial ℤ)^2*zp^i) * (binBlock zm)^n := by
    dsimp only [lambda]; rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n,← map_pow,ct_C_right,block_ct,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    simp
  have period_eq  (n : ℕ) : period (lambda^n) = OMA.S_mo_491655.a n := by
    change ct (ct (ct (lambda^n))) = _
    rw [oneLayer,map_sum,map_sum,OMA.S_mo_491655.a]
    apply sum_congr rfl
    intro i _
    rw [ct_C_left,block_ct,Finset.mul_sum,map_sum]
    apply sum_congr rfl
    intro j _
    let m := n.choose i^2 * n.choose j^2 * 2^(i+j)
    have hm : ((n.choose i:LaurentPolynomial ℤ)^2*zp^i)*((n.choose j:LaurentPolynomial ℤ)^2*zm^j) =
        (m:LaurentPolynomial ℤ)*((1+T 1)^i * (1+T (-1))^j) := by
      simp only [m,zp,zm,mul_pow,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
    rw [hm,scalar_ct,mixed_ct]
    simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  let moment  (k : ℕ) : ℤ := period ((lambda-1)^k)
  have sum_exact  (p : ℕ) :
      ∑ n ∈ range p, OMA.S_mo_491655.a n =
      ∑ k ∈ range p, (p.choose (k+1):ℤ)*moment k := by
    simp_rw [← period_eq]
    rw [← map_sum,geom_newton lambda p,map_sum]
    apply sum_congr rfl
    intro k _
    simpa only [moment,nsmul_eq_mul,Nat.cast_mul] using
      period.map_nsmul (p.choose (k+1)) ((lambda-1)^k)
  -- Swap two Laurent variables while preserving their joint constant coefficient.
  let swapL {R : Type} [CommRing R]  : LaurentPolynomial (LaurentPolynomial R) ≃+* LaurentPolynomial (LaurentPolynomial R) :=
    (AddMonoidAlgebra.curryRingEquiv (R:=R) (M:=ℤ) (N:=ℤ)).symm.trans
      ((AddMonoidAlgebra.domCongr R R (AddEquiv.prodComm : (ℤ×ℤ) ≃+ (ℤ×ℤ))).toRingEquiv.trans
        AddMonoidAlgebra.curryRingEquiv)
  have swap_single {R : Type} [CommRing R]  (i j : ℤ) (v : R) :
      swapL (single i (single j v)) = single j (single i v) := by
    simp [swapL,-single_eq_C_mul_T]
  have at_swap {R : Type} [CommRing R]  (f : LaurentPolynomial (LaurentPolynomial R)) (i j : ℤ) :
      (((swapL f).coeff i).coeff j) = (f.coeff j).coeff i := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single a u =>
      induction u using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g h hg hh => simpa only [AddMonoidAlgebra.single_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using congrArg₂ (·+·) hg hh
      | single b r =>
        rw [swap_single]
        simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
        by_cases bi : b=i <;> by_cases aj : a=j <;> simp [bi,aj,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single]
  have swap_T {R : Type} [CommRing R]  (i : ℤ) : swapL (T i : LaurentPolynomial (LaurentPolynomial R)) = C (T i) := by
    change swapL (single i (single 0 1)) = single 0 (single i 1)
    exact swap_single ..
  have swap_CT {R : Type} [CommRing R]  (i : ℤ) : swapL (C (T i) : LaurentPolynomial (LaurentPolynomial R)) = T i := by
    change swapL (single 0 (single i 1)) = single i (single 0 1)
    exact swap_single ..
  have swap_CC {R : Type} [CommRing R]  (r : R) : swapL (C (C r)) = C (C r) := swap_single 0 0 r
  let innerSwap  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+* LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) :=
    AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom
  have inner_C  (f : LaurentPolynomial (LaurentPolynomial ℤ)) : innerSwap (C f) = C (swapL f) := by
    exact AddMonoidAlgebra.mapRingHom_single ..
  have inner_T  (i : ℤ) : innerSwap (T i) = T i := by
    simp [innerSwap,T,-single_eq_C_mul_T]
  let rotateV  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+* LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) := swapL.toRingHom.comp innerSwap
  have rotate_period  (f) : period (rotateV f) = period f := by
    change ((((swapL (innerSwap f)).coeff 0).coeff 0).coeff 0) = _
    rw [at_swap]
    change (((AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom f).coeff 0).coeff 0).coeff 0 = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact at_swap _ _ _
  -- In the outer variable z only the exponents −1, 0 and 1 occur.
  let tri {R : Type} [CommRing R]  (a b c : R) : LaurentPolynomial R := C a + (C b*T 1 + C c*T (-1))
  have ct_mono {R : Type} [CommRing R]  (r : R) (v : ℤ) :
      ct (C r*T v) = if v=0 then r else 0 := by
    rw [← single_eq_C_mul_T,ct_apply]
    exact Finsupp.single_apply
  have pairTerm {R : Type} [CommRing R]  (b c : R) (m i : ℕ) (hi : i ≤ m) :
      ct ((C b*T 1)^i * (C c*T (-1))^(m-i) * (m.choose i : LaurentPolynomial R)) =
      if 2*i=m then (m.choose i:R)*(b*c)^i else 0 := by
    have hc : ((m.choose i : ℕ) : LaurentPolynomial R) = C (m.choose i : R) := by simp
    have z : ((m-i : ℕ):ℤ) = (m:ℤ)-i := Nat.cast_sub hi
    rw [hc]
    have he : (C b*T 1)^i * (C c*T (-1))^(m-i)*C (m.choose i:R) =
        C ((m.choose i:R)*b^i*c^(m-i))*T ((i:ℤ)-(m-i:ℕ)) := by
      simp only [mul_pow,T_pow,mul_one,mul_neg_one,T_sub,map_mul,map_pow]
      ring
    rw [he,ct_mono]
    by_cases hm : 2*i=m
    · have hzero : (i:ℤ)-(m-i:ℕ)=0 := by omega
      rw [if_pos hzero,if_pos hm,show m-i=i by omega,mul_pow]
      ring
    · rw [if_neg (by omega),if_neg hm]
  have sided {R : Type} [CommRing R]  (b c : R) (m : ℕ) :
      ct ((C b*T 1+C c*T (-1))^m) =
        if 2*(m/2)=m then (m.choose (m/2):R)*(b*c)^(m/2) else 0 := by
    rw [add_pow,map_sum]
    rw [sum_eq_single (m/2)]
    · exact pairTerm _ _ _ _ (Nat.div_le_self _ _)
    · intro i hi hne
      rw [pairTerm _ _ _ _ (by simpa using hi),if_neg (by omega)]
    · simp [Nat.lt_succ_of_le (Nat.div_le_self m 2)]
  have tri_ct {R : Type} [CommRing R]  (a b c : R) (n : ℕ) :
      ct ((tri a b c)^n) =
        ∑ j ∈ range (n/2+1),
          (n.choose (2*j):R)*(Nat.centralBinom j:R)*(b*c)^j*a^(n-2*j) := by
    dsimp only [tri]; rw [add_comm,add_pow,map_sum]
    let f (m : ℕ) : R := (if 2*(m/2)=m then (m.choose (m/2):R)*(b*c)^(m/2) else 0)*a^(n-m)*(n.choose m:R)
    trans ∑ m ∈ range (n+1), f m
    · apply sum_congr rfl
      intro m _
      have hc : ((n.choose m:ℕ):LaurentPolynomial R)=C (n.choose m:R) := by simp
      rw [hc,ct_C_right,← map_pow,ct_C_right,sided]
    · symm
      apply Finset.sum_bij_ne_zero (fun j _ _ => 2*j)
      · intro j hj _; simp only [mem_range] at *; omega
      · intro i _ _ j _ _ e; omega
      · intro m hm hn
        have he : 2*(m/2)=m := by
          by_contra h
          simp [f,h] at hn
        exact ⟨m/2,by simp only [mem_range] at *; omega,by
          intro h
          apply hn
          simp only [f,if_pos he]
          rw [← he] at *
          simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)] at *
          simpa [Nat.centralBinom,mul_assoc,mul_comm,mul_left_comm] using h,he⟩
      · intro j hj _
        dsimp [f]
        simp [Nat.centralBinom,mul_comm,mul_left_comm]
  -- Collect the z-coefficients of Λ−1 in the remaining variables x and y.
  let xU  : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*(1+2*T (-1))
  let xV  : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*2*T (-1)
  let yU  : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*(1+2*T (-1)))
  let yV  : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*2*T (-1))
  let mid  : LaurentPolynomial (LaurentPolynomial ℤ) := xU*yU+xV*yV-1
  let high  : LaurentPolynomial (LaurentPolynomial ℤ) := xV*yU
  let low  : LaurentPolynomial (LaurentPolynomial ℤ) := xU*yV
  have cross  {R : Type} [CommRing R] (A B D E : R) :
      (C A+C B*T 1)*(C D+C E*T (-1))-1 =
        tri (A*D+B*E-1) (B*D) (A*E) := by
    have h : (T 1:LaurentPolynomial R)*T (-1)=1 := by rw [← T_add]; norm_num [T_zero]
    have hb : C B*T 1*(C E*T (-1)) = C B*C E := by
      calc
        _ = C B*C E*(T 1*T (-1)) := by ring
        _ = _ := by rw [h,mul_one]
    rw [add_mul,mul_add,mul_add,hb]
    simp only [tri,map_sub,map_add,map_mul,map_one]
    ring
  have rotate_lambda  : rotateV (lambda-1) = tri mid high low := by
    have hrot : rotateV (lambda-1) =
        (C xU+C xV*T 1)*(C yU+C yV*T (-1))-1 := by
      simp only [rotateV,RingHom.comp_apply,lambda,map_sub,map_mul,map_one,binBlock,map_add,inner_C,inner_T,
         zp,zm,map_ofNat,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,swap_T,swap_CT,swap_CC,
         xU,xV,yU,yV]
      ring
    rw [hrot,cross]
  let m2  (n : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) :=
    ∑ j ∈ Finset.range (n/2+1),
      (n.choose (2*j):LaurentPolynomial (LaurentPolynomial ℤ))*(Nat.centralBinom j:LaurentPolynomial (LaurentPolynomial ℤ))*(high*low)^j*mid^(n-2*j)
  have moment_plane  (n : ℕ) :
      period ((lambda-1)^n) = ct (ct (m2 n)) := by
    rw [← rotate_period, map_pow,rotate_lambda]
    change ct (ct (ct ((tri mid high low)^n))) = _
    rw [tri_ct]
  -- The moments at p−1 and p−2 collapse to powers of the trinomial discriminant.
  have disc_top  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
      (m : ℕ) (hm : 2*m+1=p) (a b c : R) :
      ct ((tri a b c)^(p-1)) = (a^2-4*b*c)^m := by
    rw [tri_ct,show p-1=2*m by omega]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [show a^2-4*b*c=(-4*(b*c))+a^2 by ring,add_pow]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by simpa using hj
    have ht := congrArg (algebraMap (ZMod p) R) (choose_top (p:=p) (2*j) (by omega))
    have hc := congrArg (algebraMap (ZMod p) R) (central_half m hm j hjm)
    rw [show p-1=2*m by omega] at ht
    simp only [map_natCast,map_mul,map_pow,map_neg,map_one,map_ofNat,pow_mul,neg_one_sq,one_pow] at ht hc
    rw [ht,hc]
    rw [show 2*m-2*j=2*(m-j) by omega,pow_mul,mul_pow]
    ring
  have disc_second  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
      (m : ℕ) (hm : 2*m+1=p) (a b c : R) :
      ct ((tri a b c)^(p-2)) = a*(a^2-4*b*c)^(m-1) := by
    have hp := (Fact.out : p.Prime).two_le
    have hh : (p-2)/2=m-1 := by omega
    rw [tri_ct,hh,show a^2-4*b*c=(-4*(b*c))+a^2 by ring,add_pow,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j < m := by simp only [mem_range] at hj; omega
    have ht := congrArg (algebraMap (ZMod p) R) (choose_second (p:=p) (2*j) (by omega))
    have hc := congrArg (algebraMap (ZMod p) R) (central_lower m hm j hjm)
    simp only [map_natCast,map_pow,map_neg,map_one,map_ofNat,map_mul,map_add,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,Nat.cast_ofNat,pow_mul,neg_one_sq,one_pow,one_mul] at ht hc
    rw [ht,hc,show p-2-2*j=2*(m-1-j)+1 by omega,pow_succ,pow_mul,mul_pow]
    ring
  let Lmap  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
      LaurentPolynomial R →+* LaurentPolynomial S := AddMonoidAlgebra.mapRingHom ℤ f
  have ct_map  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : LaurentPolynomial R) :
      ct (Lmap f v) = f (ct v) := AddMonoidAlgebra.coeff_mapRingHom ..
  have map_tri  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b c : R) :
      Lmap f (tri a b c) = tri (f a) (f b) (f c) := by
    have hc (v : R) : Lmap f (C v)=C (f v) := AddMonoidAlgebra.mapRingHom_single ..
    have ht (i : ℤ) : Lmap f (T i)=T i := by simp [Lmap,T,-single_eq_C_mul_T]
    simp [tri,map_add,map_mul,hc,ht]
  -- Reduce the integer coefficients modulo p before extracting the constant term.
  let red  (p : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial (ZMod p)) := Lmap (Lmap (Int.castRingHom _))
  have plane_ct_red  (p : ℕ) (v : LaurentPolynomial (LaurentPolynomial ℤ)) :
      ct (ct (red p v)) = ((ct (ct v):ℤ):ZMod p) := by
    dsimp only [red]; rw [ct_map,ct_map]; rfl
  have period_eval  (p : ℕ) (n : ℕ) :
      ((OMA.S_mo_491655.a n:ℤ):ZMod p) =
        ct (ct (ct ((tri (red p mid) (red p high) (red p low)+1)^n))) := by
    rw [← period_eq,← rotate_period,map_pow]
    have he : rotateV lambda = tri mid high low+1 := by
      have hh := rotate_lambda
      rw [map_sub,map_one] at hh
      linear_combination hh
    rw [he]
    let v := (tri mid high low+1)^n
    change ((ct (ct (ct v)):ℤ):ZMod p) = _
    rw [← plane_ct_red,← ct_map (red p) v]
    simp only [v,map_pow,map_add,map_one,map_tri]
  let delta  : LaurentPolynomial (LaurentPolynomial ℤ) := mid^2-4*high*low
  have weighted_exact  (p m : ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
      (∑ n ∈ range p, (8*(n:ℤ)+5)*OMA.S_mo_491655.a n : ℤ) ≡
        -3*ct (ct (delta^m))-8*ct (ct (mid*delta^(m-1))) [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    let R := LaurentPolynomial (LaurentPolynomial (LaurentPolynomial (ZMod p)))
    let U : R := tri (red p mid) (red p high) (red p low)
    let eval := Polynomial.eval₂RingHom (algebraMap (ZMod p) R) (U+1)
    let ctt : R →+ ZMod p := ct.comp (ct.comp ct)
    have ex : eval Polynomial.X = U+1 := Polynomial.eval₂_X ..
    have hu : U+1-1=U := by abel
    have eq := congrArg eval (geom_weighted p)
    change eval _ = eval _ at eq
    simp only [map_sum,map_mul,map_add,map_natCast,map_ofNat,map_sub,map_one,map_neg,map_pow,ex,hu] at eq
    have transfer (n : ℕ) :
        ctt ((8*(n:R)+5)*(U+1)^n) = (8*(n:ZMod p)+5) * (OMA.S_mo_491655.a n:ZMod p) := by
      have hct : (OMA.S_mo_491655.a n : ZMod p) = ctt ((U+1)^n) := period_eval p n
      rw [hct]
      have hs := ctt.map_nsmul (8*n+5) ((U+1)^n)
      simpa only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hs
    have hw := congrArg ctt eq
    simp only [map_sum,transfer,map_sub] at hw
    have sz (k : ℤ) (v : R) : ctt ((k:R)*v) = (k:ZMod p) * ctt v := by
      simpa only [zsmul_eq_mul] using ctt.map_zsmul k v
    have top : ctt (U^(p-1)) = ((ct (ct (delta^m)):ℤ):ZMod p) := by
      change ct (ct (ct ((tri _ _ _)^(p-1)))) = _
      rw [disc_top m hm,← plane_ct_red]
      simp [delta,map_ofNat]
    have lower : ctt (U^(p-2)) = ((ct (ct (mid*delta^(m-1))):ℤ):ZMod p) := by
      change ct (ct (ct ((tri _ _ _)^(p-2)))) = _
      rw [disc_second m hm,← plane_ct_red]
      simp [delta,map_ofNat]
    have s3 := sz (-3) (U^(p-1))
    have s8 := sz 8 (U^(p-2))
    norm_num only [Int.cast_neg,Int.cast_ofNat] at s3 s8
    rw [s3,s8,top,lower] at hw
    exact hw

  have w := weighted_exact p m hm
  exact w.symm.trans ((Int.modEq_zero_iff_dvd).2 (weighted_dvd h1 h2 p pp hp))

end OMA.R_mo_491655_R1_H2_R1
