import OMAReductions.R_oeis_a329073_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction oeis-a329073.R1.H2.R1 of step oeis-a329073.R1.H2
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step asks: every odd m dividing n divides B(n) = sum_{k<n} (40k+27)(-6)^(n-1-k) U_k,
-- U_k = T_k(4,1) T_k(1,-1)^2. This file proves the 3-adic part and the assembly over prime powers.
-- At p = 3 the divisibility holds term by term: completing the square,
--   4^k T_k(4,1) = sum_j C(k,j) (-12)^j 2^k 4^(2(k-j)-k) C(2(k-j),k),
-- and for 3^r | n, k < n, Kummer's theorem gives 3^(r-(n-1-k)-j) | C(2(k-j),k), while
-- (-6)^(n-1-k) and (-12)^j supply the remaining factors (the argument of A328786 for its base primes).
-- What is left: the prime 5 (H1; 5 does not divide 6; the first Cartier functional
-- CT(F^3 H) vanishes mod 5 on the line spanned by F = Lambda - 6, which is invariant under the
-- Cartier step, so the A329105 pole-two certificate should apply) and the primes p >= 7 (H2).
-- Here Lambda = (x-4+1/x)(y-1-1/y)(z-1-1/z) and 6 = 300/50 is the image of the point of a(n)
-- under the involution mu -> 300/mu of the family Lambda = mu.

namespace OMA.R_oeis_a329073_R1_H2_R1

open OMA.S_oeis_a329073 Polynomial


/-! ## Primes dividing the base: termwise divisibility (Kummer carries, as in A328786) -/

private lemma residue_close {m n e k : ℕ} (hm : m∣n) (hn : 0<n) (he : 0<e)
    (hem : e ≤ m) (hk : k+e=n) : k%m=m-e := by
  obtain ⟨q,hq⟩ := hm
  cases q with
  | zero => simp at hq; omega
  | succ q =>
    rw [Nat.mul_succ] at hq
    have H : k = (m-e)+m*q := by omega
    rw [H,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

private lemma twice_le_pow {p i : ℕ} (hp : 2 ≤ p) : 2*i ≤ p^i := by
  calc
    2*i ≤ 2^i := by
      cases i with
      | zero => simp
      | succ j => have := Nat.lt_pow_self (n:=j) (by decide : 1<2); rw [pow_succ]; omega
    _ ≤ p^i := Nat.pow_le_pow_left hp _

private lemma carries {p r n k j : ℕ} [hp : Fact p.Prime] (hn : p^r∣n) (hk : k<n)
    (hj : 2*j ≤ k) : p^(r-((n-1-k)+j)) ∣ (2*(k-j)).choose k := by
  let l := n-1-k
  let b := Nat.log p (2*(k-j))+r+2
  have hsplit : k+(k-2*j)=2*(k-j) := by omega
  rw [← hsplit,Nat.add_comm k, Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one (Nat.choose_ne_zero (Nat.le_add_left _ _)),
    padicValNat_choose' (b:=b) (by rw [Nat.add_comm,hsplit]; dsimp [b]; omega)]
  have sub : Finset.Ico (l+j+1) (r+1) ⊆
      (Finset.Ico 1 b).filter (fun i => p^i ≤ k%p^i+(k-2*j)%p^i) := by
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
    have hi' : i ≤ r := by omega
    have hnd := (pow_dvd_pow p hi').trans hn
    have hs : 2*(l+j+1) ≤ p^i := (Nat.mul_le_mul_left 2 ha).trans (twice_le_pow hp.out.two_le)
    have he : k+l+1=n := by dsimp [l]; omega
    have he' : k-2*j+(l+1+2*j)=n := by omega
    have h1 := residue_close hnd (by omega : 0<n) (by omega : 0<l+1) (by omega : l+1 ≤ p^i) (by omega : k+(l+1)=n)
    have h2 := residue_close hnd (by omega : 0<n) (by omega : 0<l+1+2*j) (by omega : l+1+2*j ≤ p^i) he'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,?_⟩
    rw [h1,h2]
    omega
  have ht := Finset.card_le_card sub
  rw [Nat.card_Ico] at ht
  dsimp only [l] at ht
  omega

private lemma scaled_coeff (b c : ℤ) (n k : ℕ) :
    (((C b*X+C c:ℤ[X])^n).coeff k) = b^k*c^(n-k)*(n.choose k:ℤ) := by
  rw [add_pow,finsetSum_coeff]
  have hf (j : ℕ) : (C b*X)^j*(C c)^(n-j)*(n.choose j:ℤ[X]) =
      C (b^j*c^(n-j)*(n.choose j:ℤ))*X^j := by
    rw [mul_pow,←C_pow,←C_pow,←C_eq_natCast]; simp only [map_mul]; ring
  simp_rw [hf,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj), mul_zero]
  · intro hk
    simp only [Finset.mem_range,not_lt] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : n<k)]

/-- Completing the square: `4^k T_k(b,c) = Σ_j C(k,j) (4c-b^2)^j 2^k b^(2(k-j)-k) C(2(k-j),k)`. -/
lemma square_gen (b c : ℤ) (k : ℕ) : (4:ℤ)^k*T k b c =
    ∑ j ∈ Finset.range (k+1), (k.choose j:ℤ)*(4*c-b^2)^j*2^k*
      b^(2*(k-j)-k)*((2*(k-j)).choose k:ℤ) := by
  let Q : ℤ[X] := X^2+C b*X+C c
  have h : C 4*Q = C (4*c-b^2)+(C 2*X+C b)^2 := by
    dsimp [Q]; simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
  have he : ((C 4*Q)^k).coeff k = (4:ℤ)^k*T k b c := by rw [mul_pow,←C_pow,coeff_C_mul]; rfl
  rw [← he,h,add_pow,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_pow,← pow_mul,← C_eq_natCast]
  rw [show C ((4*c-b^2)^j)*(C 2*X+C b)^(2*(k-j))*C (k.choose j:ℤ) =
    C ((k.choose j:ℤ)*(4*c-b^2)^j)*(C 2*X+C b)^(2*(k-j)) by simp only [map_mul]; ring]
  rw [coeff_C_mul,scaled_coeff]
  ring

/-- If `p` divides the base `g` and the discriminant `4c-b^2`, then `p^r` divides
`g^(n-1-k) T_k(b,c)` for `p^r ∣ n`, `k < n`, `p` odd. -/
lemma base_term {p r n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (b c g : ℤ)
    (hd : (p:ℤ) ∣ 4*c-b^2) (hg : (p:ℤ) ∣ g) (hn : p^r∣n) (hk : k<n) :
    (p:ℤ)^r ∣ g^(n-1-k)*T k b c := by
  haveI : Fact p.Prime := ⟨hp⟩
  have ht : (p:ℤ)^r ∣ (4:ℤ)^k*(g^(n-1-k)*T k b c) := by
    rw [← mul_left_comm, square_gen, Finset.mul_sum]
    apply Finset.dvd_sum
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    by_cases hh : 2*j ≤ k
    · have hc : (p:ℤ)^(r-((n-1-k)+j)) ∣ ((2*(k-j)).choose k:ℤ) := by
        exact_mod_cast carries hn hk hh
      have h1 := pow_dvd_pow_of_dvd hg (n-1-k)
      have h2 := pow_dvd_pow_of_dvd hd j
      have hh := mul_dvd_mul (mul_dvd_mul h1 h2) hc
      rw [←pow_add,←pow_add] at hh
      have hl : r ≤ (n-1-k)+j+(r-((n-1-k)+j)) := by omega
      apply (pow_dvd_pow (p:ℤ) hl).trans
      convert dvd_mul_of_dvd_left hh ((k.choose j:ℤ)*2^k*b^(2*(k-j)-k)) using 1
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*(k-j)<k),Nat.cast_zero,mul_zero,mul_zero]
      exact dvd_zero _
  have hc : IsCoprime (p:ℤ) (4:ℤ) := by
    rw [show (4:ℤ) = 2^2 by norm_num]
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact_mod_cast this
  exact ((hc.pow_left (m:=r)).pow_right (n:=k)).dvd_of_dvd_mul_left ht

/-- Combine prime powers: an odd `m ∣ n` divides `S` if every odd prime power dividing `n` does. -/
lemma odd_dvd_of_prime_powers (S : ℤ) (n m : ℕ) (hm : Odd m) (hmn : m ∣ n)
    (h : ∀ p r : ℕ, p.Prime → p ≠ 2 → p^r ∣ n → (p:ℤ)^r ∣ S) : (m:ℤ) ∣ S := by
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp hpr
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hpm : p ∣ m := (dvd_pow_self p hr.ne').trans hpr
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
  have := h p r hp hp2 (hpr.trans hmn)
  rw [← Int.natCast_dvd]
  exact_mod_cast this

lemma prime_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p = 3 ∨ p = 5 ∨ 7 ≤ p := by
  have h2 := hp.two_le
  by_contra hc
  push Not at hc
  obtain ⟨h3, h5, h7⟩ := hc
  interval_cases p <;> first | omega | exact absurd hp (by decide)

/-- The 3-adic part: `3 ∣ -6` and `3 ∣ 4·1 - 4^2`, so every term is divisible. -/
theorem three_part (n r : ℕ) (hn : 3^r ∣ n) : (3 : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
    (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k := by
  apply Finset.dvd_sum
  intro k hk
  have h := base_term (p := 3) (by norm_num) (by norm_num) 4 1 (-6) (by norm_num) (by norm_num) hn
    (Finset.mem_range.mp hk)
  rw [Nat.cast_ofNat] at h
  rw [U]
  exact h.trans (Dvd.intro ((40 * (k : ℤ) + 27) * T k 1 (-1) ^ 2) (by ring))

/-- Integrality of `b(n)` at the prime 5. -/
def H1 : Prop :=
  ∀ n r : ℕ, 5 ^ r ∣ n → (5 : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
    (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k

/-- Integrality of `b(n)` at the primes `p ≥ 7`. -/
def H2 : Prop :=
  ∀ n p r : ℕ, p.Prime → 7 ≤ p → p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
    (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1.H2 := by
  intro h5 h7 n m _ hm hmn
  apply odd_dvd_of_prime_powers _ n m hm hmn
  intro p r hp hp2 hpr
  rcases prime_cases hp hp2 with rfl | rfl | h
  · exact_mod_cast three_part n r hpr
  · exact_mod_cast h5 n r hpr
  · exact h7 n p r hp h hpr

end OMA.R_oeis_a329073_R1_H2_R1


namespace OMACombCase1

-- Credit: @yuka30240
-- The generic Cartier lifting and coefficient machinery below is adapted from MK-Henry,
-- https://github.com/lefttosolve2/open-math-agents/pull/188530
-- at head 04fff53c7ab994730470abd12d0a5e27a9e897c7.
-- The prime-five certificate and weighted binomial assembly are for this step.

section
namespace A329105.CartierResidue
open scoped BigOperators
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
abbrev Laurent (G:Type*):=AddMonoidAlgebra ℤ G
noncomputable def act (f:Laurent G) (v:G → ℤ) (e:G):ℤ :=
 f.coeff.sum fun a c => c*v (e - a)
@[simp] lemma act_single (a:G) (c:ℤ) (v:G → ℤ) (e:G) :
   act (single a c:Laurent G) v e=c*v (e - a):=by
 simp [act,Finsupp.sum_single_index]
@[simp] lemma act_add (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f+g) v e=act f v e+act g v e:=by
 classical
 simp only [act,coeff_add]
 exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)
@[simp] lemma act_add_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v+w) e=act f v e+act f w e:=by
 simp only [act,Finsupp.sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]
@[simp] lemma act_one (v:G → ℤ) (e:G):act (1:Laurent G) v e=v e:=by
 change act (single 0 1:Laurent G) v e=_
 simp
lemma induction_single_add {R:Type*} [Semiring R] {P:AddMonoidAlgebra R G → Prop} (f:AddMonoidAlgebra R G)
   (hs:∀ a c,P (single a c))
   (ha:∀ a b,P a → P b → P (a+b)):P f:=by
 have h:∀ fc:G →₀ R,P (ofCoeff fc):=by
   intro fc
   induction fc using Finsupp.induction_linear with
   | zero => simpa using hs 0 0
   | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
   | single a c => exact hs a c
 exact h f.coeff
lemma act_mul (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f*g) v e=act f (act g v) e:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp [single_mul_single,mul_assoc,sub_sub]
   | ha f g hf hg => simp [mul_add,hf,hg,mul_add]
 | ha f g hf hg => simp [add_mul,hf,hg]
lemma act_coeff (f g:Laurent G) (e:G):act f g.coeff e=(f*g).coeff e:=by
 rw [coeff_mul_apply_left]
 simp only [act,sub_eq_add_neg,add_comm e]
@[simp] lemma act_zsmul_left (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act (k • f) v e=k*act f v e:=by
 induction f using induction_single_add with
 | hs a c => simp [smul_single,mul_assoc]
 | ha f g hf hg => simp only [smul_add,act_add,hf,hg,mul_add]
lemma coeff_int_mul (f:Laurent G) (z:ℤ) (a:G) :
   ((z:Laurent G)*f).coeff a=z*f.coeff a:=by
 have hz:(z:Laurent G)=z • (1:Laurent G):=by simp [zsmul_eq_mul]
 rw [hz, ← act_coeff,act_zsmul_left,act_one]
@[simp] lemma act_int_mul (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act f (fun a => k*v a) e=k*act f v e:=by
 simp only [act,Finsupp.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a _
 ring
noncomputable def logPolyOver {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G):AddMonoidAlgebra R G :=
 ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a:R)*f.coeff a) (by
   intro a ha
   exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h,mul_zero]))))
@[simp] lemma logPolyOver_coeff {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G) (a:G) :
   (logPolyOver w f).coeff a=(w a:R)*f.coeff a:=rfl
lemma logPolyOver_add {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f+g)=logPolyOver w f+logPolyOver w g:=by
 ext e
 simp [mul_add]
lemma logPolyOver_single {R:Type*} [CommRing R] (w:G →+ ℤ) (a:G) (c:R) :
   logPolyOver w (single a c)=single a ((w a:R)*c):=by
 classical
 ext e
 by_cases h:a=e
 · subst e; simp
 · simp [coeff_single,h]
lemma logPolyOver_mul {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f*g)=logPolyOver w f*g+f*logPolyOver w g:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp only [single_mul_single,logPolyOver_single,map_add,Int.cast_add, ← single_add]; congr 1; ring
   | ha f g hf hg => simp only [mul_add,logPolyOver_add,hf,hg]; abel
 | ha f g hf hg => simp only [add_mul,logPolyOver_add,hf,hg]; abel
noncomputable abbrev logPoly (w:G →+ ℤ) (f:Laurent G):Laurent G:=logPolyOver w f
@[simp] lemma logPoly_coeff (w:G →+ ℤ) (f:Laurent G) (a:G) :
   (logPoly w f).coeff a=w a*f.coeff a:=by
 simpa only [Int.cast_id] using logPolyOver_coeff w f a
lemma logPoly_add (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f+g)=logPoly w f+logPoly w g:=logPolyOver_add w f g
lemma logPoly_single (w:G →+ ℤ) (a:G) (c:ℤ) :
   logPoly w (single a c)=single a (w a*c):=by
 simpa only [Int.cast_id] using logPolyOver_single w a c
lemma logPoly_mul (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f*g)=logPoly w f*g+f*logPoly w g:=logPolyOver_mul w f g
lemma logPoly_pow_succ (w:G →+ ℤ) (f:Laurent G) (n:ℕ) :
   logPoly w (f^(n+1))=(n+1:ℤ) • (f^n*logPoly w f):=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ f (n+1),logPoly_mul,ih,smul_mul_assoc,Nat.cast_succ,add_smul,one_smul]
   have h:f^n*logPoly w f*f=f^(n+1)*logPoly w f:=by
     rw [mul_assoc,mul_comm (logPoly w f) f, ← mul_assoc, ← pow_succ]
   rw [h,add_smul,add_smul,one_smul]
lemma act_log_zero (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) :
   act f (fun a => w a*v a) 0=-act (logPoly w f) v 0:=by
 classical
 induction f using induction_single_add with
 | hs a c => simp [logPoly_single]; ring
 | ha f g hf hg => simp only [act_add,logPoly_add,hf,hg]; ring
lemma dvd_act_log (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) (n:ℕ) :
   (n+1:ℤ) ∣ act (f^(n+1)) (fun a => w a*v a) 0:=by
 rw [act_log_zero,logPoly_pow_succ]
 refine ⟨-act (f^n*logPoly w f) v 0, ?_⟩
 rw [act_zsmul_left,mul_neg]
@[simp] lemma act_sub_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v - w) e=act f v e - act f w e:=by
 simp only [act,Finsupp.sum,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma dvd_act_of_pointwise (f:Laurent G) (v:G → ℤ) (e:G) (m:ℤ)
   (h:∀ a,m ∣ v a):m ∣ act f v e:=by
 exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (h (e-a)) _
abbrev XYZ:=ℤ × ℤ × ℤ
def xExp:XYZ →+ ℤ where
 toFun:=Prod.fst
 map_zero':=rfl
 map_add' _ _:=rfl
def yExp:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def zExp:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
def CartierCondition (p r:ℕ) (W:XYZ → ℤ):Prop :=
 ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ e.1 → (p:ℤ)^s ∣ e.2.1 →
   (p:ℤ)^s ∣ e.2.2 → (p:ℤ)^s ∣ W e
lemma cartier_decompose (p r:ℕ) (hp:p.Prime) (W:XYZ → ℤ)
   (hw:CartierCondition p r W) :
   ∃ Vx Vy Vz R:XYZ → ℤ,
     ∀ e,W e=e.1*Vx e+e.2.1*Vy e+e.2.2*Vz e+(p:ℤ)^r*R e:=by
 have hv:∀ e:XYZ, ∃ vx vy vz R:ℤ,
     W e=e.1*vx+e.2.1*vy+e.2.2*vz+(p:ℤ)^r*R:=by
   intro e
   let m:ℤ:=(p:ℤ)^r
   let g₁:=Int.gcd e.2.2 m
   let g₂:=Int.gcd e.2.1 (g₁:ℤ)
   let g:=Int.gcd e.1 (g₂:ℤ)
   have hg₁z:(g₁:ℤ) ∣ e.2.2:=Int.gcd_dvd_left _ _
   have hg₁m:(g₁:ℤ) ∣ m:=Int.gcd_dvd_right _ _
   have hg₂y:(g₂:ℤ) ∣ e.2.1:=Int.gcd_dvd_left _ _
   have hg₂₁:(g₂:ℤ) ∣ (g₁:ℤ):=Int.gcd_dvd_right _ _
   have hgx:(g:ℤ) ∣ e.1:=Int.gcd_dvd_left _ _
   have hg₂:(g:ℤ) ∣ (g₂:ℤ):=Int.gcd_dvd_right _ _
   have hgm:g ∣ p^r:=by
     have hd:(g:ℤ) ∣ (p:ℤ)^r:=hg₂.trans (hg₂₁.trans hg₁m)
     exact_mod_cast hd
   obtain ⟨s,hs,he⟩:=(Nat.dvd_prime_pow hp).1 hgm
   have hg':(g:ℤ)=(p:ℤ)^s:=by exact_mod_cast he
   have hf:(g:ℤ) ∣ W e:=by
     rw [hg'] at hgx hg₂ ⊢
     exact hw s hs e hgx (hg₂.trans hg₂y) (hg₂.trans (hg₂₁.trans hg₁z))
   obtain ⟨k,hk⟩:=hf
   refine ⟨Int.gcdA e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdB e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k, ?_⟩
   change W e=_+m*_
   rw [hk]
   have h₀:(g:ℤ)=_:=Int.gcd_eq_gcd_ab e.1 (g₂:ℤ)
   have h₁:(g₂:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.1 (g₁:ℤ)
   have h₂:(g₁:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.2 m
   linear_combination k*h₀+k*(Int.gcdB e.1 (g₂:ℤ))*h₁ +
     k*(Int.gcdB e.1 (g₂:ℤ))*(Int.gcdB e.2.1 (g₁:ℤ))*h₂
 choose vx vy vz rem h using hv
 exact ⟨vx,vy,vz,rem,h⟩
theorem dvd_const_of_cartier (p r k:ℕ) (hp:p.Prime) (hn:p^r ∣ k+2)
   (F H:Laurent XYZ) (W:XYZ → ℤ) (hw:CartierCondition p r W)
   (hW:∀ e,(p:ℤ)^r ∣ act (F^2) W e - H.coeff e) :
   (p:ℤ)^r ∣ (F^k*H).coeff 0:=by
 have hn':(p:ℤ)^r ∣ (k:ℤ)+1+1:=by
   exact_mod_cast hn
 obtain ⟨vx,vy,vz,rem,h⟩:=cartier_decompose p r hp W hw
 let vx':XYZ → ℤ:=fun e => xExp e*vx e
 let vy':XYZ → ℤ:=fun e => yExp e*vy e
 let vz':XYZ → ℤ:=fun e => zExp e*vz e
 have he:W=vx'+vy'+vz'+fun e => (p:ℤ)^r*rem e:=funext h
 have d1:=hn'.trans (dvd_act_log xExp F vx (k+1))
 have d2:=hn'.trans (dvd_act_log yExp F vy (k+1))
 have d3:=hn'.trans (dvd_act_log zExp F vz (k+1))
 have dW:(p:ℤ)^r ∣ act (F^(k+2)) W 0:=by
   rw [he,act_add_right,act_add_right,act_add_right,act_int_mul]
   exact dvd_add (dvd_add (dvd_add d1 d2) d3) (dvd_mul_right _ _)
 have hd:=dvd_act_of_pointwise (F^k) (act (F^2) W - H.coeff) 0 ((p:ℤ)^r) hW
 rw [act_sub_right, ← act_mul, ← pow_add,act_coeff] at hd
 exact (dvd_sub dW hd).trans (by rw [sub_sub_cancel])
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
noncomputable def dilate {R:Type*} [CommSemiring R] (p:ℕ) :
   AddMonoidAlgebra R G →+* AddMonoidAlgebra R G :=
 AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom p)
def select (p:ℕ) (v:G → ℤ) (e:G):ℤ:=v (p • e)
lemma select_comp (p q:ℕ) (v:G → ℤ) :
   select p (select q v)=select (p*q) v:=by
 funext e
 simp only [select,smul_smul,Nat.mul_comm q p]
theorem cartierCondition_iff_select (p r:ℕ) (W:XYZ → ℤ) :
   CartierCondition p r W ↔ ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ select (p^s) W e:=by
 constructor
 · intro h s hs e
   apply h s hs (p^s • e)
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.2
     simp
 · intro h s hs e hx hy hz
   obtain ⟨x,hx⟩:=hx
   obtain ⟨y,hy⟩:=hy
   obtain ⟨z,hz⟩:=hz
   have he:e=(p^s:ℕ) • (x,y,z):=by
     apply Prod.ext
     · change e.1=(p^s:ℕ) • x
       simpa only [nsmul_eq_mul,Nat.cast_pow] using hx
     · apply Prod.ext
       · change e.2.1=(p^s:ℕ) • y
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hy
       · change e.2.2=(p^s:ℕ) • z
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hz
   rw [he]
   exact h s hs (x,y,z)
lemma select_act (p:ℕ) (f:Laurent G) (v:G → ℤ) (e:G) :
   select p (act (dilate p f) v) e=act f (select p v) e:=by
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,select,smul_sub]
 | ha f g hf hg => simp only [map_add,select,act_add] at hf hg ⊢; rw [hf,hg]
lemma dilate_frobenius_zmod (p:ℕ) [Fact p.Prime] (f:Laurent G) :
   AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (f^p) =
     AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (dilate p f):=by
 have:CharP (AddMonoidAlgebra (ZMod p) G) p :=
   charP_of_injective_algebraMap' (ZMod p) p
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,single_pow,ZMod.pow_card]
 | ha f g hf hg =>
   simp only [map_add,map_pow] at hf hg ⊢
   rw [add_pow_char,hf,hg]
lemma dvd_frobenius_coeff (p:ℕ) (hp:p.Prime) (f:Laurent G) (e:G) :
   (p:ℤ) ∣ (dilate p f - f^p).coeff e:=by
 have:Fact p.Prime:=⟨hp⟩
 have he:=congrArg (fun f:AddMonoidAlgebra (ZMod p) G => f.coeff e)
   (dilate_frobenius_zmod p f)
 simp only [coeff_mapRingHom,Int.coe_castRingHom] at he
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
 simpa only [coeff_sub,Finsupp.sub_apply,Int.cast_sub,sub_eq_zero] using he.symm
@[simp] lemma act_sub_left (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f-g) v e=act f v e - act g v e:=by
 have h:=act_add (f-g) g v e
 rw [sub_add_cancel] at h
 omega
private lemma dvd_act_left (m:ℤ) (f:Laurent G) (v:G → ℤ) (e:G)
   (h:∀ a,m ∣ f.coeff a):m ∣ act f v e :=
 Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (h a) _
private lemma dvd_act_sq (m:ℤ) (f:Laurent G) (v:G → ℤ) (e:G)
   (h:∀ a,m ∣ f.coeff a):m^2 ∣ act (f^2) v e:=by
 rw [pow_two f,act_mul]
 apply Finset.dvd_sum
 intro a _
 simpa only [pow_two] using mul_dvd_mul (h a) (dvd_act_left m f v (e-a) h)
theorem select_pole_two (p:ℕ) (hp:p.Prime) (F H:Laurent G) (W:G → ℤ)
   (hW:∀ e,(p:ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e:G) :
   (p:ℤ)^2 ∣ act (F^2) (select p W) e -
     (2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e):=by
 let D:=dilate p F
 let P:=F^p
 let L:=(2*D-P)*F^(p-2)
 have hF:D^2=L*F^2+(D-P)^2:=by
   have hpow:F^(p-2)*F^2=P:=by
     rw [← pow_add,Nat.sub_add_cancel hp.two_le]
   rw [show L*F^2=(2*D-P)*P from calc
     L*F^2=(2*D-P)*(F^(p-2)*F^2):=mul_assoc _ _ _
     _=(2*D-P)*P:=congrArg (fun Q => (2*D-P)*Q) hpow]
   ring
 have hl:(p:ℤ)^2 ∣ act (L*F^2) W (p • e) - (L*H).coeff (p • e):=by
   have hh:=dvd_act_of_pointwise L (act (F^2) W - H.coeff) (p • e) ((p:ℤ)^2) hW
   rwa [act_sub_right, ← act_mul,act_coeff] at hh
 have herr:=dvd_act_sq ((p:ℤ)) (D-P) W (p • e) (dvd_frobenius_coeff p hp F)
 have hh:(p:ℤ)^2 ∣ act (D^2) W (p • e) - (L*H).coeff (p • e):=by
   rw [hF,act_add,add_sub_right_comm]
   exact dvd_add hl herr
 have hL:L*H=2*(D*(F^(p-2)*H)) - F^(2*p-2)*H:=by
   have hpow:F^p*F^(p-2)=F^(2*p-2):=by
     rw [← pow_add,show p+(p-2)=2*p-2 by have:=hp.two_le; omega]
   rw [← hpow]
   dsimp [L,P]
   ring
 have hselect:(L*H).coeff (p • e) =
     2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e:=by
   rw [hL,coeff_sub,Finsupp.sub_apply]
   change (((2:ℤ):Laurent G)*(D*(F^(p-2)*H))).coeff (p • e) - _=_
   rw [coeff_int_mul, ← act_coeff]
   change 2*select p (act (dilate p F) (F^(p-2)*H).coeff) e - _=_
   rw [select_act]
   rfl
 rw [hselect] at hh
 change (p:ℤ)^2 ∣ select p (act ((dilate p F)^2) W) e - _ at hh
 rwa [← map_pow,select_act] at hh
open scoped Pointwise
def InBox (f:Laurent XYZ) (r:ℕ):Prop :=
 ∀ e,f.coeff e ≠ 0 → e.1.natAbs ≤ r ∧ e.2.1.natAbs ≤ r ∧ e.2.2.natAbs ≤ r
lemma InBox.mul {f g:Laurent XYZ} {r s:ℕ} (hf:InBox f r) (hg:InBox g s) :
   InBox (f*g) (r+s):=by
 intro e hne
 have h:=support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hne)
 obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.1 h
 obtain ⟨a₁,a₂,a₃⟩:=hf a (Finsupp.mem_support_iff.mp ha)
 obtain ⟨b₁,b₂,b₃⟩:=hg b (Finsupp.mem_support_iff.mp hb)
 exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add a₁ b₁),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₂ b₂),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₃ b₃)⟩
lemma InBox.pow {f:Laurent XYZ} (h:InBox f 1) (k:ℕ):InBox (f^k) k:=by
 induction k with
 | zero =>
   intro e hn
   by_cases hz:e=0
   · subst e; simp
   · exfalso
     apply hn
     rw [pow_zero]
     change (single (0:XYZ) 1:Laurent XYZ).coeff e=0
     simp [coeff_single,Ne.symm hz]
 | succ k ih => simpa only [pow_succ] using ih.mul h
lemma select_scalar_of_box {f:Laurent XYZ} {k p:ℕ} (hb:InBox f k) (hk:k < p) :
   select p f.coeff=(single (0:XYZ) (f.coeff 0):Laurent XYZ).coeff:=by
 classical
 funext e
 by_cases he:e=0
 · subst e; simp [select]
 · have hh:f.coeff (p • e)=0:=by
     by_contra hn
     have h:=hb (p • e) hn
     change (p • e.1).natAbs ≤ k ∧ (p • e.2.1).natAbs ≤ k ∧ (p • e.2.2).natAbs ≤ k at h
     simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
     have hvan:∀ a:ℤ,p*a.natAbs ≤ k → a=0:=by
       intro a ha
       by_contra hne
       have h₀:1 ≤ a.natAbs:=by
         have h₀:a.natAbs ≠ 0:=fun h₀ => hne (Int.natAbs_eq_zero.mp h₀)
         omega
       have h₁:=Nat.mul_le_mul_left p h₀
       omega
     exact he (Prod.ext (hvan _ h.1) (Prod.ext (hvan _ h.2.1) (hvan _ h.2.2)))
   rw [select,hh]
   simp [coeff_single,Ne.symm he]
theorem select_pole_two_box (p:ℕ) (hp:p.Prime) (F H:Laurent XYZ) (W:XYZ → ℤ)
   (hf:InBox F 1) (hh:InBox H 1)
   (hW:∀ e,(p:ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e:XYZ) :
   (p:ℤ)^2 ∣ act (F^2) (select p W) e -
     (2*(F^(p-2)*H).coeff 0*F.coeff e - select p (F^(2*p-2)*H).coeff e):=by
 have hb:InBox (F^(p-2)*H) (p-2+1):=(hf.pow _).mul hh
 have hs:=select_scalar_of_box hb (show p-2+1 < p by have:=hp.two_le; omega)
 have ht:=select_pole_two p hp F H W hW e
 rw [hs,act_coeff,coeff_mul_single_apply,neg_zero,add_zero] at ht
 convert ht using 1
 ring
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
def AtMost (w:G →+ ℤ) (b:ℤ) (v:G → ℤ):Prop :=
 ∀ e,b < w e → v e=0
lemma AtMost.mono {w:G →+ ℤ} {b c:ℤ} {v:G → ℤ}
   (h:AtMost w b v) (hbc:b ≤ c):AtMost w c v :=
 fun e he => h e (hbc.trans_lt he)
lemma AtMost.sub {w:G →+ ℤ} {b:ℤ} {v v':G → ℤ}
   (h:AtMost w b v) (h':AtMost w b v'):AtMost w b (v-v'):=by
 intro e he
 simp [h e he,h' e he]
lemma AtMost.act {w:G →+ ℤ} {a b:ℤ} {f:Laurent G} {v:G → ℤ}
   (hf:AtMost w a f.coeff) (hv:AtMost w b v):AtMost w (a+b) (act f v):=by
 classical
 intro e he
 apply Finset.sum_eq_zero
 intro t ht
 have hta:w t ≤ a:=by
   by_contra! h
   exact (Finsupp.mem_support_iff.mp ht) (hf t h)
 have het:b < w (e-t):=by rw [map_sub]; omega
 change f.coeff t*v (e-t)=0
 rw [hv _ het,mul_zero]
lemma AtMost.single (w:G →+ ℤ) (t:G) (c:ℤ) :
   AtMost w (w t) (single t c:Laurent G).coeff:=by
 classical
 intro e he
 have ht:t ≠ e:=by intro h; rw [h] at he; exact (lt_irrefl _ he)
 simp only [coeff_single,Finsupp.single_apply,ht,if_false]
lemma AtMost.one (w:G →+ ℤ):AtMost w 0 (1:Laurent G).coeff:=by
 change AtMost w 0 (AddMonoidAlgebra.single 0 1:Laurent G).coeff
 simpa only [map_zero] using AtMost.single w 0 1
lemma AtMost.pow {w:G →+ ℤ} {a:ℤ} {f:Laurent G}
   (hf:AtMost w a f.coeff) (n:ℕ):AtMost w ((n:ℤ)*a) (f^n).coeff:=by
 induction n with
 | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero] using AtMost.one w
 | succ n ih =>
   have h:=ih.act hf
   simp only [Nat.cast_succ,add_mul,one_mul,pow_succ]
   exact fun e he => (act_coeff (f^n) f e).symm.trans (h e he)
lemma act_sum_left {ι:Type*} (s:Finset ι) (f:ι → Laurent G) (v:G → ℤ) (e:G) :
   act (∑ i ∈ s,f i) v e=∑ i ∈ s,act (f i) v e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp [ha,ih]
noncomputable def geomInverse (w:G →+ ℤ) (R:Laurent G) (b:ℤ)
   (v:G → ℤ) (e:G):ℤ :=
 ∑ i ∈ Finset.range ((b-w e).toNat+1),act (R^i) v e
private lemma geom_term_vanish {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {i:ℕ}
   (hi:b - w e < i):act (R^i) v e=0:=by
 apply (hR.pow i).act hv
 omega
lemma geomInverse_truncate {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {n:ℕ}
   (hn:b - w e < n) :
   geomInverse w R b v e=act (∑ i ∈ Finset.range n,R^i) v e:=by
 rw [act_sum_left,geomInverse]
 let m:=(b-w e).toNat+1
 have hm:b-w e < m:=by dsimp [m]; omega
 rcases le_total m n with h | h
 · apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':m ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
 · symm
   apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':n ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
lemma geomInverse_bound {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   AtMost w b (geomInverse w R b v):=by
 intro e he
 rw [geomInverse_truncate hR hv (n:=1) (by omega)]
 simp [hv _ he]
theorem act_geomInverse {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   act (1-R) (geomInverse w R b v)=v:=by
 classical
 funext e
 let n:=(b-w e).toNat+1
 let S:Laurent G:=∑ i ∈ Finset.range n,R^i
 have hn:b-w e < n:=by dsimp [n]; omega
 have h0:=(AtMost.one w).sub (hR.mono (by decide:(-1:ℤ) ≤ 0))
 have htr:act (1-R) (geomInverse w R b v) e=act (1-R) (act S v) e:=by
   change (1-R).coeff.sum (fun a c => c*geomInverse w R b v (e-a)) =
     (1-R).coeff.sum (fun a c => c*act S v (e-a))
   apply Finset.sum_congr rfl
   intro a ha
   change (1-R).coeff a*geomInverse w R b v (e-a)=(1-R).coeff a*act S v (e-a)
   congr 1
   have ha':w a ≤ 0:=by
     by_contra! hh
     exact (Finsupp.mem_support_iff.mp ha) (h0 a hh)
   exact geomInverse_truncate hR hv (show b-w (e-a) < n by rw [map_sub]; omega)
 rw [htr, ← act_mul,mul_comm (1-R) S,show S*(1-R)=1-R^n from geom_sum_mul_neg R n,
   act_sub_left,act_one,geom_term_vanish hR hv hn,sub_zero]
lemma bounded_solution_unique {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v)
   (h0:act (1-R) v=0):v=0:=by
 have h:∀ e,v e=act R v e:=by
   intro e
   have he:=congrFun h0 e
   rw [act_sub_left,act_one,Pi.zero_apply] at he
   omega
 have hn:∀ n:ℕ, ∀ e,v e=act (R^n) v e:=by
   intro n
   induction n with
   | zero => simp
   | succ n ih =>
     intro e
     rw [pow_succ,act_mul,show act R v=v from (funext h).symm]
     exact ih e
 funext e
 let n:=(b-w e).toNat+1
 rw [hn n e,geom_term_vanish hR hv (show b-w e < n by dsimp [n]; omega)]
 rfl
def Bounded (w:G →+ ℤ) (v:G → ℤ):Prop:=∃ b,AtMost w b v
lemma Bounded.sub {w:G →+ ℤ} {v v':G → ℤ}
   (hv:Bounded w v) (hv':Bounded w v'):Bounded w (v-v'):=by
 obtain ⟨a,ha⟩:=hv
 obtain ⟨b,hb⟩:=hv'
 exact ⟨max a b,(ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩
structure MonicVertex (w:G →+ ℤ) (F:Laurent G) where
 u:G
 R:Laurent G
 lower:AtMost w (-1) R.coeff
 factor:F=single u 1*(1-R)
noncomputable def MonicVertex.of_top (w:G →+ ℤ) (F:Laurent G) (u:G)
   (hu:F.coeff u=1) (htop:∀ e,w u ≤ w e → e ≠ u → F.coeff e=0) :
   MonicVertex w F:=by
 classical
 let R:Laurent G:=1 - single (-u) 1*F
 refine ⟨u,R, ?_, ?_⟩
 · intro e he
   have hprod:(single (-u) 1*F).coeff e=F.coeff (u+e):=by
     rw [coeff_single_mul_apply,neg_neg,one_mul]
   change (1 - single (-u) 1*F).coeff e=0
   rw [coeff_sub,Finsupp.sub_apply,hprod]
   change (single 0 1:Laurent G).coeff e - _=0
   by_cases hz:e=0
   · subst e; simp [hu]
   · rw [show F.coeff (u+e)=0 from htop _ (by rw [map_add]; omega) (by simpa using hz)]
     simp [coeff_single,Ne.symm hz]
 · dsimp [R]
   rw [sub_sub_cancel, ← mul_assoc,single_mul_single,add_neg_cancel,one_mul]
   change F=1*F
   rw [one_mul]
lemma Bounded.coeff (w:G →+ ℤ) (F:Laurent G):Bounded w F.coeff:=by
 classical
 refine ⟨(∑ e ∈ F.coeff.support,(w e).natAbs:ℕ), ?_⟩
 intro e he
 by_contra hn
 have h:=Finset.single_le_sum (f:=fun a => (w a).natAbs)
   (fun a _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
 omega
lemma Bounded.act {w:G →+ ℤ} {v:G → ℤ} (f:Laurent G) (hv:Bounded w v) :
   Bounded w (act f v):=by
 obtain ⟨a,ha⟩:=Bounded.coeff w f
 obtain ⟨b,hb⟩:=hv
 exact ⟨a+b,ha.act hb⟩
theorem MonicVertex.solve {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) :
   ∃ V,Bounded w V ∧ act F V=v:=by
 let T:Laurent G:=single (-hF.u) 1
 obtain ⟨b,hb⟩:=hv.act T
 refine ⟨geomInverse w hF.R b (act T v),⟨b,geomInverse_bound hF.lower hb⟩, ?_⟩
 funext e
 calc
   act F (geomInverse w hF.R b (act T v)) e =
       act (single hF.u 1*(1-hF.R)) (geomInverse w hF.R b (act T v)) e :=
     congrArg (fun Q => act Q (geomInverse w hF.R b (act T v)) e) hF.factor
   _=v e:=by
     rw [act_mul,act_geomInverse hF.lower hb, ← act_mul]
     simp [T,single_mul_single]
theorem MonicVertex.cancel_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ)
   (hd:∀ e,m ∣ act F v e):∀ e,m ∣ v e:=by
 let S:=act (1-hF.R) v
 have hS:∀ e,m ∣ S e:=by
   intro e
   have h:=hd (e+hF.u)
   have he:=congrArg (fun Q => act Q v (e+hF.u)) hF.factor
   rw [act_mul,act_single,one_mul,add_sub_cancel_right] at he
   rw [he] at h
   exact h
 obtain ⟨a,ha⟩:=hv.act (1-hF.R)
 let V:=geomInverse w hF.R a S
 have hV:Bounded w V:=⟨a,geomInverse_bound hF.lower ha⟩
 have hvV:Bounded w (v-V):=hv.sub hV
 have hV0:act (1-hF.R) (v-V)=0:=by
   funext e
   rw [act_sub_right,show act (1-hF.R) V=S from act_geomInverse hF.lower ha]
   exact sub_self _
 obtain ⟨b,hb⟩:=hvV
 have hv':v=V:=sub_eq_zero.mp (bounded_solution_unique hF.lower hb hV0)
 intro e
 rw [hv',show V e=geomInverse w hF.R a S e from rfl,geomInverse]
 exact Finset.dvd_sum fun n _ => dvd_act_of_pointwise (hF.R^n) S e m hS
theorem MonicVertex.solve_pow {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (k:ℕ) :
   ∃ V,Bounded w V ∧ act (F^k) V=v:=by
 induction k with
 | zero => exact ⟨v,hv,by funext e; simp⟩
 | succ k ih =>
   obtain ⟨V,hV,hk⟩:=ih
   obtain ⟨Z,hZ,hz⟩:=hF.solve hV
   exact ⟨Z,hZ,by funext e; rw [pow_succ,act_mul,hz,hk]⟩
theorem MonicVertex.cancel_pow_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ) (k:ℕ)
   (hd:∀ e,m ∣ act (F^k) v e):∀ e,m ∣ v e:=by
 induction k with
 | zero => simpa only [pow_zero,act_one] using hd
 | succ k ih =>
   have h:∀ e,m ∣ act F (act (F^k) v) e:=by
     intro e
     rw [← act_mul, ← pow_succ']
     exact hd e
   exact ih (hF.cancel_dvd (hv.act _) m h)
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {G:Type*} [AddCommGroup G]
noncomputable def pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):G → ℤ :=
 Classical.choose (hF.solve_pow (Bounded.coeff w H) k)
lemma pole_bounded {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):Bounded w (pole hF k H) :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).1
@[simp] lemma act_pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):act (F^k) (pole hF k H)=H.coeff :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).2
lemma act_pole_of_le {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   {k n:ℕ} (hkn:k ≤ n) (H:Laurent G) :
   act (F^n) (pole hF k H)=(F^(n-k)*H).coeff:=by
 funext e
 have he:F^n=F^(n-k)*F^k:=by rw [← pow_add,Nat.sub_add_cancel hkn]
 rw [he,act_mul,act_pole,act_coeff]
lemma Bounded.select {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) {p:ℕ} (hp:0 < p) :
   Bounded w (select p v):=by
 obtain ⟨b,hb⟩:=h
 refine ⟨max b 0,fun e he => hb _ ?_⟩
 rw [map_nsmul,nsmul_eq_mul]
 have he0:0 ≤ w e:=(le_max_right b 0).trans he.le
 have hep:1 ≤ (p:ℤ):=by exact_mod_cast hp
 exact ((le_max_left b 0).trans_lt he).trans_le (by
   simpa using mul_le_mul_of_nonneg_right hep he0)
lemma Bounded.sum {ι:Type*} (s:Finset ι) {w:G →+ ℤ} (f:ι → G → ℤ)
   (hf:∀ i ∈ s,Bounded w (f i)):Bounded w (∑ i ∈ s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨0,by simp [AtMost]⟩
 | @insert a s ha ih =>
   rw [Finset.sum_insert ha]
   obtain ⟨b,hb⟩:=hf a (Finset.mem_insert_self _ _)
   obtain ⟨c,hc⟩:=ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
   refine ⟨max b c,fun e he => ?_⟩
   simp only [Pi.add_apply,hb e ((le_max_left b c).trans_lt he),
     hc e ((le_max_right b c).trans_lt he),zero_add]
lemma Bounded.const_mul {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) (c:ℤ) :
   Bounded w (fun e => c*v e):=by
 obtain ⟨b,hb⟩:=h
 exact ⟨b,fun e he => by change c*v e=0; rw [hb e he,mul_zero]⟩
lemma act_sum_right {ι:Type*} (s:Finset ι) (f:Laurent G) (v:ι → G → ℤ) (e:G) :
   act f (∑ i ∈ s,v i) e=∑ i ∈ s,act f (v i) e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp only [Finset.sum_insert ha,act_add_right,ih]
lemma coeff_select_poly (p:ℕ) (hp:p ≠ 0):Function.Injective (fun e:XYZ => p • e):=by
 intro a b hab
 rcases a with ⟨a₁,a₂,a₃⟩
 rcases b with ⟨b₁,b₂,b₃⟩
 have hx:p • a₁=p • b₁:=congrArg Prod.fst hab
 have hy:p • a₂=p • b₂:=congrArg (fun e:XYZ => e.2.1) hab
 have hz:p • a₃=p • b₃:=congrArg (fun e:XYZ => e.2.2) hab
 simp only [nsmul_eq_mul] at hx hy hz
 have hpn:(p:ℤ) ≠ 0:=by exact_mod_cast hp
 exact Prod.ext (mul_left_cancel₀ hpn hx) (Prod.ext (mul_left_cancel₀ hpn hy) (mul_left_cancel₀ hpn hz))
noncomputable def stride (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ):Laurent XYZ :=
 ofCoeff (Finsupp.comapDomain (fun e => p • e) f.coeff (coeff_select_poly p hp).injOn)
@[simp] lemma stride_coeff (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ) :
   (stride p hp f).coeff=select p f.coeff:=rfl
lemma InBox.stride {p m:ℕ} (hp:0 < p) (hm:0 < m) {F:Laurent XYZ}
   (hb:InBox F (p*m-1)):InBox (stride p hp.ne' F) (m-1):=by
 intro e he
 have hh:=hb (p • e) he
 change (p • e.1).natAbs ≤ p*m-1 ∧ (p • e.2.1).natAbs ≤ p*m-1 ∧
   (p • e.2.2).natAbs ≤ p*m-1 at hh
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at hh
 have bound:∀ a:ℕ,p*a ≤ p*m-1 → a ≤ m-1:=by
   intro a ha
   by_contra! h
   have hl:=Nat.mul_le_mul_left p (show m ≤ a by omega)
   have hp0:0 < p*m:=Nat.mul_pos hp hm
   omega
 exact ⟨bound _ hh.1,bound _ hh.2.1,bound _ hh.2.2⟩
noncomputable def correction (p:ℕ) (F:Laurent G):Laurent G :=
 ofCoeff ((dilate p F - F^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
lemma correction_eq (p:ℕ) (hp:p.Prime) (F:Laurent G) :
   F^p=dilate p F - ((p:ℤ):Laurent G)*correction p F:=by
 ext e
 have hd:=dvd_frobenius_coeff p hp F e
 have hh:(correction p F).coeff e=(dilate p F - F^p).coeff e / (p:ℤ) :=
   Finsupp.mapRange_apply (hf:=by simp)
 simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul,hh] at hd ⊢
 rw [Int.mul_ediv_cancel' hd]
 ring
lemma select_sub (p:ℕ) (v v':G → ℤ) (e:G):select p (v-v') e =
   select p v e - select p v' e:=rfl
def shiftSum {l r:ℕ} (a:Fin l → Fin r):ℕ:=∑ i,(a i).val
lemma shiftSum_le {l r:ℕ} (a:Fin l → Fin r):shiftSum a ≤ l*(r-1):=by
 unfold shiftSum
 simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _:Fin l => r-1)
   (fun i _ => show (a i).val ≤ r-1 by have:=(a i).isLt; omega)
lemma homogeneous_geom_pow {R:Type*} [CommRing R] (T D:R) (l r:ℕ) :
   (∑ i:Fin r,T^(i.val)*D^(r-1-i.val))^l =
     ∑ a:Fin l → Fin r,T^(shiftSum a)*D^(l*(r-1)-shiftSum a):=by
 rw [Fintype.sum_pow]
 apply Finset.sum_congr rfl
 intro a _
 simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,shiftSum]
 have hsum:(∑ i,(r-1-(a i).val))=l*(r-1) - (∑ i,(a i).val):=by
   rw [Finset.sum_tsub_distrib]
   · simp
   · intro i _; have:=(a i).isLt; omega
 rw [hsum]
lemma dvd_act_polynomial (m:ℤ) (R:Laurent G) (V:G → ℤ) (e:G)
   (h:(m:Laurent G) ∣ R):m ∣ act R V e:=by
 obtain ⟨Q,hQ⟩:=h
 rw [hQ, ← zsmul_eq_mul,act_zsmul_left]
 exact dvd_mul_right _ _
theorem pole_cartier_expansion {w:XYZ →+ ℤ} {F:Laurent XYZ} (hF:MonicVertex w F)
   (p:ℕ) (hp:p.Prime) (k l r:ℕ) (hkl:k ≤ p*l) (hr:0 < r)
   (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select p (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^(shiftSum a) *
       pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H))) e:=by
 classical
 let D:=dilate p F
 let E:=correction p F
 let T:Laurent XYZ:=((p:ℤ):Laurent XYZ)*E
 let A:=F^(p*l-k)*H
 let n:=l*(r-1)
 let N:=l+n
 let S:Laurent XYZ:=∑ i:Fin r,T^(i.val)*D^(r-1-i.val)
 let V:=pole hF k H
 let term (a:Fin l → Fin r):XYZ → ℤ :=
   fun e => (p:ℤ)^shiftSum a*pole hF (l+shiftSum a)
     (stride p hp.ne_zero (E^shiftSum a*A)) e
 let W:XYZ → ℤ:=∑ a,term a
 have hDN:N=r*l:=by
   dsimp [N,n]
   rw [Nat.add_comm l, ← Nat.mul_succ,show (r-1).succ=r by omega,Nat.mul_comm]
 have hSt:(D-T)*S=D^r-T^r:=by
   dsimp only [S]
   rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => T^i*D^(r-1-i))]
   exact (Commute.all T D).mul_neg_geom_sum₂ r
 have hfd:((↑((p:ℤ)^r)):Laurent XYZ) ∣ D^N - (F^(p*l))*S^l:=by
   rw [hDN,pow_mul D,pow_mul F p l,correction_eq p hp F, ← mul_pow,hSt]
   apply Dvd.dvd.trans _ ((Commute.all (D^r) (D^r-T^r)).sub_dvd_pow_sub_pow l)
   rw [sub_sub_cancel,show T^r=((↑((p:ℤ)^r)):Laurent XYZ)*E^r from by
     simp [T,mul_pow]]
   exact dvd_mul_right _ _
 have hnum:∀ x,(p:ℤ)^r ∣ act (D^N) V x - (S^l*A).coeff x:=by
   intro x
   have hh:=dvd_act_polynomial _ _ V x hfd
   rw [act_sub_left,mul_comm (F^(p*l)) (S^l),act_mul,act_pole_of_le hF hkl H,
     act_coeff] at hh
   exact hh
 have hb:Bounded w (select p V - W) :=
   ((pole_bounded hF k H).select hp.pos).sub (Bounded.sum Finset.univ term (fun a _ =>
     (pole_bounded hF _ _).const_mul _))
 have hd:∀ x,(p:ℤ)^r ∣ act (F^N) (select p V - W) x:=by
   intro x
   have h:=hnum (p • x)
   have hL:act (D^N) V (p • x)=act (F^N) (select p V) x:=by
     change select p (act ((dilate p F)^N) V) x=_
     rw [← map_pow,select_act]
   have hR:(S^l*A).coeff (p • x)=act (F^N) W x:=by
     change (S^l*A).coeff (p • x)=act (F^N) (∑ a,term a) x
     have hS:S^l=∑ a:Fin l → Fin r,T^(shiftSum a)*D^(n-shiftSum a) :=
       homogeneous_geom_pow T D l r
     rw [hS,Finset.sum_mul,coeff_sum,
       Finsupp.finsetSum_apply,act_sum_right]
     apply Finset.sum_congr rfl
     intro a _
     let j:=shiftSum a
     have hj:j ≤ n:=shiftSum_le a
     have hjN:l+j ≤ N:=by dsimp [N]; omega
     have heN:N-(l+j)=n-j:=by dsimp [N]; omega
     have hrearrange:T^j*D^(n-j)*A =
         ((↑((p:ℤ)^j)):Laurent XYZ)*(D^(n-j)*(E^j*A)):=by
       simp only [T,mul_pow,Int.cast_pow]
       ring
     change (T^j*D^(n-j)*A).coeff (p • x) =
       act (F^N) (fun y => (p:ℤ)^j*pole hF (l+j) (stride p hp.ne_zero (E^j*A)) y) x
     rw [hrearrange,coeff_int_mul, ← act_coeff,act_int_mul,act_pole_of_le hF hjN,
       heN, ← act_coeff,stride_coeff]
     congr 1
     change select p (act ((dilate p F)^(n-j)) (E^j*A).coeff) x=_
     rw [← map_pow,select_act]
   rwa [hL,hR, ← act_sub_right] at h
 have h:=hF.cancel_pow_dvd hb ((p:ℤ)^r) N hd e
 simpa only [Pi.sub_apply,V,W,Finset.sum_apply,term,E,A] using h
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma InBox.mono {f:Laurent XYZ} {a b:ℕ} (h:InBox f a) (hab:a ≤ b):InBox f b:=by
 intro e he
 obtain ⟨h₁,h₂,h₃⟩:=h e he
 exact ⟨h₁.trans hab,h₂.trans hab,h₃.trans hab⟩
lemma InBox.pow_support {f:Laurent XYZ} {a:ℕ} (h:InBox f a) (k:ℕ) :
   InBox (f^k) (k*a):=by
 induction k with
 | zero => simpa only [zero_mul,pow_zero] using InBox.pow (f:=(0:Laurent XYZ)) (by
     intro e he
     exact (he (by rfl)).elim) 0
 | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h
lemma InBox.sub {f g:Laurent XYZ} {r:ℕ} (hf:InBox f r) (hg:InBox g r) :
   InBox (f-g) r:=by
 intro e he
 by_cases h:f.coeff e=0
 · apply hg
   intro h'
   apply he
   rw [coeff_sub,Finsupp.sub_apply,h,h',sub_zero]
 · exact hf e h
lemma InBox.dilate {f:Laurent XYZ} {p a:ℕ} (hp:p ≠ 0) (h:InBox f a) :
   InBox (dilate p f) (p*a):=by
 intro e he
 let E:XYZ ↪ XYZ:=⟨fun e => p • e,coeff_select_poly p hp⟩
 have he':e ∈ (f.coeff.mapDomain E).support:=Finsupp.mem_support_iff.mpr he
 rw [Finsupp.support_mapDomain_embedding] at he'
 obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp he'
 obtain ⟨h₁,h₂,h₃⟩:=h u (Finsupp.mem_support_iff.mp hu)
 change (p • u.1).natAbs ≤ p*a ∧ (p • u.2.1).natAbs ≤ p*a ∧ (p • u.2.2).natAbs ≤ p*a
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
 exact ⟨Nat.mul_le_mul_left p h₁,Nat.mul_le_mul_left p h₂,Nat.mul_le_mul_left p h₃⟩
lemma InBox.correction {f:Laurent XYZ} {p:ℕ} (hp:p ≠ 0) (h:InBox f 1) :
   InBox (correction p f) p:=by
 intro e he
 have hD:InBox (CartierResidue.dilate p f) p:=by simpa only [mul_one] using h.dilate hp
 have hd:=hD.sub (h.pow p)
 apply hd
 intro he'
 apply he
 change ((CartierResidue.dilate p f - f^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp):XYZ →₀ ℤ) e=0
 rw [Finsupp.mapRange_apply,he',Int.zero_ediv]
lemma lift_numerator_box {p k l j:ℕ} (hp:p.Prime) (hk:0 < k) (hl:0 < l)
   (hkl:k ≤ p*l) (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   InBox (stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))) (l+j-1):=by
 apply InBox.stride hp.pos (by omega)
 have hb:=((hf.correction hp.ne_zero).pow_support j).mul ((hf.pow (p*l-k)).mul hH)
 rw [Nat.mul_add]
 have he:j*p+(p*l-k+(k-1))=p*l+p*j-1:=by
   rw [Nat.mul_comm j p]
   omega
 rwa [← he]
def poleWeight (k:ℕ):ℕ:=(k-1)/3
def firstPole (p k:ℕ):ℕ:=(k-1)/p+1
lemma firstPole_bound {p k:ℕ} (hp:0 < p) (hk:0 < k):k ≤ p*firstPole p k:=by
 have hd:=Nat.mod_add_div (k-1) p
 have hm:=Nat.mod_lt (k-1) hp
 unfold firstPole
 rw [Nat.mul_add,mul_one]
 omega
lemma firstPole_pos (p k:ℕ):0 < firstPole p k:=Nat.succ_pos _
lemma firstPole_one_of_le {p k:ℕ} (hk:0 < k) (h:k ≤ p):firstPole p k=1:=by
 unfold firstPole
 rw [Nat.div_eq_of_lt (by omega),zero_add]
lemma weight_large_pole {p k:ℕ} (hp:5 ≤ p) (hl:1 < firstPole p k) :
   poleWeight (firstPole p k)+1 ≤ poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 unfold firstPole at hl ⊢
 unfold poleWeight
 omega
lemma weight_correction {p k j:ℕ} (hp:5 ≤ p) (hk:0 < k) (hj:0 < j) :
   poleWeight (firstPole p k+j)+1 ≤ j+poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 rcases Nat.eq_or_lt_of_le hk with h₁ | h₂
 · subst k
   simp [firstPole,poleWeight]
   omega
 · have hl:firstPole p k+1 ≤ k:=by unfold firstPole; omega
   unfold poleWeight
   omega
lemma weight_low_remainder {j:ℕ} (hj:2 ≤ j):poleWeight (1+j)+2 ≤ j:=by
 unfold poleWeight
 omega
lemma pole_eq {hF:MonicVertex w F} {k:ℕ} {H:Laurent XYZ} {V:XYZ → ℤ}
   (hV:Bounded w V) (he:act (F^k) V=H.coeff):V=pole hF k H:=by
 have hb:=hV.sub (pole_bounded hF k H)
 have hd:∀ e,(0:ℤ) ∣ act (F^k) (V-pole hF k H) e:=by
   intro e
   rw [act_sub_right,he,act_pole,sub_self]
 funext e
 exact sub_eq_zero.mp (zero_dvd_iff.mp (hF.cancel_pow_dvd hb 0 k hd e))
lemma pole_const_mul (hF:MonicVertex w F) (k:ℕ) (H:Laurent XYZ) (z:ℤ) :
   pole hF k ((z:Laurent XYZ)*H)=fun e => z*pole hF k H e:=by
 symm
 apply pole_eq ((pole_bounded hF k H).const_mul z)
 funext e
 rw [act_int_mul,act_pole,coeff_int_mul]
lemma pole_over_one (hF:MonicVertex w F):pole hF 2 F=pole hF 1 1:=by
 symm
 apply pole_eq (pole_bounded hF 1 1)
 simpa using act_pole_of_le hF (by decide:1≤2) (1:Laurent XYZ)
end A329105.CartierResidue
end
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma pole_add (hF:MonicVertex w F) (k:ℕ) (H J:Laurent XYZ) :
   pole hF k (H+J)=pole hF k H+pole hF k J:=by
 symm
 apply pole_eq
 · obtain ⟨a,ha⟩:=pole_bounded hF k H
   obtain ⟨b,hb⟩:=pole_bounded hF k J
   refine ⟨max a b,fun e he => ?_⟩
   simp only [Pi.add_apply,ha e ((le_max_left a b).trans_lt he),
     hb e ((le_max_right a b).trans_lt he),add_zero]
 · funext e
   rw [act_add_right,act_pole,act_pole,coeff_add,Finsupp.add_apply]
lemma InBox.zero_eq_cast {H:Laurent XYZ} (h:InBox H 0) :
   H=((H.coeff 0:ℤ):Laurent XYZ):=by
 classical
 ext e
 change H.coeff e=(single (0:XYZ) (H.coeff 0):Laurent XYZ).coeff e
 by_cases he:e=0
 · subst e; simp
 · rw [coeff_single,Finsupp.single_apply,if_neg (Ne.symm he)]
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=h e hn
   exact he (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
     (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hy))
       (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz))))
lemma cube_first_term {p k:ℕ} (hp:p.Prime) (hk:0 < k) (hkp:k ≤ p)
   (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   stride p hp.ne_zero (F^(p-k)*H) =
     ((F^(p-k)*H).coeff 0:Laurent XYZ):=by
 have hb:=(hf.pow (p-k)).mul hH
 have hb':InBox (F^(p-k)*H) (p*1-1):=by
   simpa only [mul_one,show p-k+(k-1)=p-1 by omega] using hb
 have hs:=(InBox.stride hp.pos (by decide:0<1) hb').zero_eq_cast
 simpa only [stride_coeff,select,smul_zero] using hs
lemma pow_dvd_mul_of_weighted (P:ℤ) {u v s t:ℕ} {x:ℤ}
   (huv:u ≤ v) (hst:t ≤ (v-u)+s) (h:P^s ∣ P^u*x):P^t ∣ P^v*x:=by
 apply (pow_dvd_pow P hst).trans
 have hh:=mul_dvd_mul (dvd_refl (P^(v-u))) h
 rw [← pow_add, ← mul_assoc, ← pow_add,Nat.sub_add_cancel huv] at hh
 exact hh
lemma pole_iterate_expansion (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (k l r n:ℕ) (hkl:k ≤ p*l) (hr:0<r) (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select (p^(n+1)) (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^shiftSum a *
       select (p^n) (pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e:=by
 simpa only [select,smul_smul,pow_succ' p n] using
   pole_cartier_expansion hF p hp k l r hkl hr H ((p^n) • e)
theorem iterates_of_pole_two_certificate (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1) (S:Laurent XYZ → Prop)
   (hseed:S F) (hS:∀ H,S H → InBox H 1)
   (hzero:∀ H,S H → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (hstep:∀ H,S H → ∃ J Q:Laurent XYZ,S J ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H))=J+((p:ℤ):Laurent XYZ)*Q)
   (n:ℕ) :
   (∀ H,S H → ∀ e,(p:ℤ)^n ∣ select (p^n) (pole hF 2 H) e) ∧
   (∀ k:ℕ,0<k → ∀ H,InBox H (k-1) → ∀ e,
     (p:ℤ)^(n-1) ∣ (p:ℤ)^poleWeight k*select (p^n) (pole hF k H) e):=by
 induction n with
 | zero => simp
 | succ n ih =>
   constructor
   · intro H hH e
     have hex:=pole_iterate_expansion hF p hp 2 1 (n+1) n (by omega) (by omega) H e
     refine dvd_add hex (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*1-2)*H))
     have hK:InBox K (1+j-1):=lift_numerator_box hp (by decide) (by decide)
       (by omega) hbox (hS H hH)
     change (p:ℤ)^(n+1) ∣ (p:ℤ)^j*select (p^n) (pole hF (1+j) K) e
     by_cases hj:j=0
     · have hb:=cube_first_term hp (by decide:0<2) (by omega:2≤p) hbox (hS H hH)
       obtain ⟨b,hb0⟩:=hzero H hH
       have hK0:K=((F^(p-2)*H).coeff 0:Laurent XYZ):=by
         simpa only [K,hj,pow_zero,one_mul,mul_one] using hb
       rw [hj,pow_zero,one_mul,add_zero,hK0]
       rw [← mul_one ((F^(p-2)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
       change (p:ℤ)^(n+1) ∣ (F^(p-2)*H).coeff 0*select (p^n) (pole hF 2 F) e
       rw [hb0,mul_assoc,pow_succ']
       exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih.1 F hseed e) _)
     by_cases hj1:j=1
     · obtain ⟨J,Q,hJ,hQ,hK1⟩:=hstep H hH
       have heK:K=J+((p:ℤ):Laurent XYZ)*Q:=by
         simpa only [K,hj1,pow_one,mul_one] using hK1
       rw [hj1,pow_one,heK,pole_add,pole_const_mul]
       change (p:ℤ)^(n+1) ∣ (p:ℤ)*(select (p^n) (pole hF 2 J) e +
         (p:ℤ)*select (p^n) (pole hF 2 Q) e)
       rw [mul_add]
       apply dvd_add
       · rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) (ih.1 J hJ e)
       · rw [← mul_assoc, ← pow_two]
         apply pow_dvd_mul_of_weighted (u:=poleWeight 2) (s:=n-1)
         · decide
         · have:poleWeight 2=0:=rfl
           omega
         · exact ih.2 2 (by decide) Q hQ e
     · apply pow_dvd_mul_of_weighted (u:=poleWeight (1+j)) (s:=n-1)
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · exact ih.2 _ (by omega) K hK e
   · intro k hk H hH e
     by_cases hn:n=0
     · simp [hn]
     let l:=firstPole p k
     have hl:0<l:=firstPole_pos p k
     have hkl:k≤p*l:=firstPole_bound hp.pos hk
     have hex:=pole_iterate_expansion hF p hp k l (n+1) n hkl (by omega) H e
     have hex':(p:ℤ)^n ∣ (p:ℤ)^poleWeight k *
         (select (p^(n+1)) (pole hF k H) e -
           ∑ a:Fin l → Fin (n+1),(p:ℤ)^shiftSum a *
             select (p^n) (pole hF (l+shiftSum a)
               (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e) :=
       dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans hex) _
     rw [mul_sub,Finset.mul_sum] at hex'
     refine dvd_add hex' (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))
     have hK:InBox K (l+j-1):=lift_numerator_box hp hk hl hkl hbox hH
     change (p:ℤ)^n ∣ (p:ℤ)^poleWeight k*((p:ℤ)^j*select (p^n) (pole hF (l+j) K) e)
     by_cases hj:j=0
     · by_cases hl1:l=1
       · have hb:=cube_first_term hp hk (by simpa only [hl1,mul_one] using hkl) hbox hH
         have heK:K=((F^(p-k)*H).coeff 0:Laurent XYZ):=by
           simpa only [K,hj,hl1,pow_zero,one_mul,mul_one] using hb
         rw [hj,hl1,add_zero,pow_zero,one_mul,heK,
           ← mul_one ((F^(p-k)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
         exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (ih.1 F hseed e) _) _
       · rw [← mul_assoc, ← pow_add]
         have hh:=weight_large_pole hp5 (show 1 < firstPole p k by change 1<l; omega)
         apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
         · simpa only [hj,add_zero] using (Nat.le_of_succ_le hh)
         · simp only [hj,add_zero]; change poleWeight l+1 ≤ poleWeight k at hh; omega
         · exact ih.2 _ (by omega) K hK e
     · rw [← mul_assoc, ← pow_add]
       have hh:=weight_correction hp5 hk (show 0<j by omega)
       change poleWeight (l+j)+1≤j+poleWeight k at hh
       apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
       · omega
       · omega
       · exact ih.2 _ (by omega) K hK e
theorem cartier_of_cube_vanishing (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1)
   (hzero:∀ H,InBox H 1 → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (H:Laurent XYZ) (hH:InBox H 1) (r:ℕ) :
   CartierCondition p r (pole hF 2 H):=by
 apply (cartierCondition_iff_select ..).2
 intro s _ e
 have hstep:∀ A,InBox A 1 → ∃ J Q:Laurent XYZ,InBox J 1 ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*A))=J+((p:ℤ):Laurent XYZ)*Q:=by
   intro A hA
   have hb:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1) hp
     (by decide) (by decide) (by omega) hbox hA
   refine ⟨stride p hp.ne_zero (correction p F*(F^(p-2)*A)),0,?_,?_,by rw [mul_zero,add_zero]⟩
   · simpa only [pow_one,mul_one] using hb
   · intro a ha; exact (ha (by rfl)).elim
 exact (iterates_of_pole_two_certificate hF p hp hp5 hbox (fun A => InBox A 1)
   hbox (fun _ h => h) hzero hstep s).1 H hH e
private lemma stride_dilate_mul (p:ℕ) (hp:p ≠ 0) (f g:Laurent XYZ) :
   stride p hp (dilate p f*g)=f*stride p hp g:=by
 ext e
 simp only [stride_coeff, ← act_coeff]
 have h:(dilate p f*g).coeff=act (dilate p f) g.coeff :=
   funext fun a => (act_coeff (dilate p f) g a).symm
 rw [h,select_act]
lemma stride_const_mul (p:ℕ) (hp:p ≠ 0) (c:ℤ) (f:Laurent XYZ) :
   stride p hp ((c:Laurent XYZ)*f)=(c:Laurent XYZ)*stride p hp f:=by
 ext e
 rw [coeff_int_mul]
 change (((c:Laurent XYZ)*f).coeff (p • e))=c*f.coeff (p • e)
 exact coeff_int_mul _ _ _
theorem correction_balance (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H:Laurent XYZ) (hH:InBox H 1) :
   ((p:ℤ):Laurent XYZ)*stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
     (((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F - stride p hp.ne_zero (F^(2*p-2)*H):=by
 have hP:F^p*(F^(p-2)*H)=F^(2*p-2)*H:=by
   rw [← mul_assoc, ← pow_add,show p+(p-2)=2*p-2 by have:=hp.two_le; omega]
 have heq:((p:ℤ):Laurent XYZ)*(correction p F*(F^(p-2)*H)) =
     dilate p F*(F^(p-2)*H)-F^(2*p-2)*H:=by
   rw [← hP, ← sub_mul,correction_eq p hp F,sub_sub_cancel,mul_assoc]
 have hs:∀ A B:Laurent XYZ,
     stride p hp.ne_zero (A-B)=stride p hp.ne_zero A-stride p hp.ne_zero B:=by
   intro A B
   ext e
   rfl
 rw [← stride_const_mul,heq,hs,stride_dilate_mul,
   cube_first_term hp (by decide:0<2) hp.two_le hbox hH,mul_comm F]
lemma InBox.const_mul {H:Laurent XYZ} {r:ℕ} (h:InBox H r) (z:ℤ) :
   InBox ((z:Laurent XYZ)*H) r:=by
 intro e he
 apply h
 intro hh
 exact he (by rw [coeff_int_mul,hh,mul_zero])
theorem correction_of_mod_square (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H J:Laurent XYZ) (hH:InBox H 1) (hJ:InBox J 1) (b:ℤ)
   (hb:(F^(p-2)*H).coeff 0=(p:ℤ)*b)
   (hN:∀ e,(p:ℤ)^2 ∣
     (2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
       stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J).coeff e) :
   ∃ Q:Laurent XYZ,InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
       (J-(b:Laurent XYZ)*F)+((p:ℤ):Laurent XYZ)*Q:=by
 let K:=stride p hp.ne_zero (correction p F*(F^(p-2)*H))
 let J':=J-(b:Laurent XYZ)*F
 let R:=K-J'
 have hK:InBox K 1:=by
   have h:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1)
     hp (by decide) (by decide) (by simpa using hp.two_le) hbox hH
   simpa only [K,pow_one,mul_one] using h
 have hR:InBox R 1:=hK.sub (hJ.sub (hbox.const_mul b))
 have hd:∀ e,(p:ℤ) ∣ R.coeff e:=by
   intro e
   have heq:((p:ℤ):Laurent XYZ)*R =
       2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
         stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J:=by
     have h:=correction_balance p hp hbox H hH
     change ((p:ℤ):Laurent XYZ)*K=_ at h
     dsimp only [R,J']
     rw [mul_sub,h,hb,Int.cast_mul,mul_sub]
     ring
   have h:=hN e
   rw [← heq,coeff_int_mul,pow_two] at h
   have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp.ne_zero
   exact (mul_dvd_mul_iff_left hp0).mp h
 let Q:Laurent XYZ:=ofCoeff (R.coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
 have hq:∀ e,Q.coeff e=R.coeff e/(p:ℤ) :=
   fun _ => Finsupp.mapRange_apply (hf:=by simp)
 refine ⟨Q, ?_, ?_⟩
 · intro e he
   apply hR
   intro hr
   exact he (by rw [hq,hr,Int.zero_ediv])
 · have hqeq:((p:ℤ):Laurent XYZ)*Q=R:=by
     ext e
     rw [coeff_int_mul,hq,Int.mul_ediv_cancel' (hd e)]
   rw [hqeq]
   change K=J'+R
   dsimp only [R]
   abel
end A329105.CartierResidue

namespace A329105
open OMA.S_oeis_a329073 CartierResidue AddMonoidAlgebra
section Tensor
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B]
private noncomputable def leftEmbed:Laurent A →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inl A B)
private noncomputable def rightEmbed:Laurent B →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr A B)
noncomputable def tensor (f:Laurent A) (g:Laurent B):Laurent (A × B) :=
 leftEmbed f*rightEmbed g
lemma tensor_pow (f:Laurent A) (g:Laurent B) (k:ℕ) :
   tensor f g^k=tensor (f^k) (g^k):=by
 simp [tensor,mul_pow]
lemma tensor_mul (f h:Laurent A) (g j:Laurent B) :
   tensor f g*tensor h j=tensor (f*h) (g*j):=by
 simp only [tensor,map_mul]
 ring
@[simp] lemma tensor_add_left (f g:Laurent A) (h:Laurent B) :
   tensor (f+g) h=tensor f h+tensor g h:=by simp [tensor,add_mul]
@[simp] lemma tensor_add_right (f:Laurent A) (g h:Laurent B) :
   tensor f (g+h)=tensor f g+tensor f h:=by simp [tensor,mul_add]
lemma tensor_coeff (f:Laurent A) (g:Laurent B) (a:A) (b:B) :
   (tensor f g).coeff (a,b)=f.coeff a*g.coeff b:=by
 classical
 induction f using induction_single_add with
 | hs i c =>
   induction g using induction_single_add with
   | hs j d =>
     by_cases hi:i=a <;> by_cases hj:j=b <;>
       simp [tensor,leftEmbed,rightEmbed,mapDomain_single,single_mul_single,
         coeff_single,hi,hj]
   | ha f g hf hg => simp only [tensor_add_right,coeff_add,Finsupp.add_apply,hf,hg,mul_add]
 | ha f g hf hg => simp only [tensor_add_left,coeff_add,Finsupp.add_apply,hf,hg,add_mul]
end Tensor
noncomputable def shiftedTri (b c:ℤ):Laurent ℤ :=
 LaurentPolynomial.T (-1)*(Polynomial.toLaurent
   (Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c))
lemma shiftedTri_explicit (b c:ℤ):shiftedTri b c =
   single 1 1+single 0 b+single (-1) c:=by
 simp only [shiftedTri,map_add,map_mul,Polynomial.toLaurent_X_pow,
   Polynomial.toLaurent_X,Polynomial.toLaurent_C,LaurentPolynomial.T,LaurentPolynomial.C,
   mul_add,single_mul_single]
 norm_num
lemma shiftedTri_moment (b c:ℤ) (k:ℕ):(shiftedTri b c^k).coeff 0=T k b c:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_zero,LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ k
lemma shiftedTri_bound (b c e:ℤ) (h:(shiftedTri b c).coeff e ≠ 0) :
   e.natAbs ≤ 1:=by
 classical
 by_contra! hne
 have h1:(1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have h0:(0:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have hm:(-1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 exact h (by simp only [shiftedTri_explicit,coeff_add,Finsupp.add_apply,
   coeff_single,Finsupp.single_apply,h1,h0,hm,if_false,add_zero])
@[simp] lemma const_coeff_off_zero {A:Type*} [AddCommGroup A] (z:ℤ) (e:A) (he:e ≠ 0) :
   (z:Laurent A).coeff e=0:=by
 have h:((1:Laurent A).coeff e)=0:=by
   change (single (0:A) 1:Laurent A).coeff e=0
   simp [coeff_single,Ne.symm he]
 simpa only [mul_one,h,mul_zero] using coeff_int_mul (1:Laurent A) z e
def vertexWeight:XYZ →+ ℤ:=xExp+yExp+zExp
noncomputable def cubeVertex (F:Laurent XYZ) (hF:InBox F 1)
   (hTop:F.coeff (1,1,1)=1):MonicVertex vertexWeight F :=
 MonicVertex.of_top vertexWeight F (1,1,1) hTop (by
   intro e he ht
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=hF e hn
   change 3 ≤ e.1+e.2.1+e.2.2 at he
   have hx':e.1 ≤ (e.1.natAbs:ℤ):=Int.le_natAbs
   have hy':e.2.1 ≤ (e.2.1.natAbs:ℤ):=Int.le_natAbs
   have hz':e.2.2 ≤ (e.2.2.natAbs:ℤ):=Int.le_natAbs
   exact ht (Prod.ext (by change e.1=(1:ℤ); omega)
     (Prod.ext (by change e.2.1=(1:ℤ); omega) (by change e.2.2=(1:ℤ); omega))))
lemma boxedAdd {H J:Laurent XYZ} (hH:InBox H 1) (hJ:InBox J 1) :
   InBox (H+J) 1:=by
 intro e he
 by_cases hh:H.coeff e=0
 · apply hJ
   intro hj
   exact he (by simp only [coeff_add,Finsupp.add_apply,hh,hj,add_zero])
 · exact hH e hh
lemma boxedZero:InBox (0:Laurent XYZ) 1:=by
 intro e he
 exact (he (by rfl)).elim
lemma boxedScalar (c:ℤ):InBox (c:Laurent XYZ) 1:=by
 classical
 intro e he
 change (single (0:XYZ) c:Laurent XYZ).coeff e ≠ 0 at he
 have h:e=0:=by
   by_contra hn
   exact he (by simp only [coeff_single,Finsupp.single_apply,Ne.symm hn,if_false])
 subst e
 decide

section
open Polynomial
private noncomputable def triP (b c:ℤ):ℤ[X]:=X^2+C b*X+C c
private lemma triP_coeff_succ (b c:ℤ) (n k:ℕ) :
   ((triP b c)^(n+1)).coeff k =
     (if 2≤k then ((triP b c)^n).coeff (k-2) else 0)+
     b*(if 1≤k then ((triP b c)^n).coeff (k-1) else 0)+c*((triP b c)^n).coeff k:=by
 rw [pow_succ',triP,add_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add,mul_assoc,
   coeff_C_mul,coeff_C_mul,coeff_X_pow_mul', ← pow_one X,coeff_X_pow_mul']
def denseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 List.ofFn fun k:Fin (xs.length+2) =>
   (if 2≤k.val then xs[k.val-2]?.getD 0 else 0)+
   b*(if 1≤k.val then xs[k.val-1]?.getD 0 else 0)+c*xs[k.val]?.getD 0
def denseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => denseStep b c (denseRow b c n)
lemma denseRow_length (b c:ℤ) (n:ℕ):(denseRow b c n).length=2*n+1:=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [denseRow,denseStep,List.length_ofFn,ih]; omega
private lemma denseRow_eq (b c:ℤ) (n k:ℕ) :
   (denseRow b c n)[k]?.getD 0=((triP b c)^n).coeff k:=by
 induction n generalizing k with
 | zero => cases k <;> simp [denseRow,Polynomial.coeff_one]
 | succ n ih =>
   by_cases hk:k < (denseRow b c (n+1)).length
   · have h':k < (denseRow b c n).length+2:=by
       simpa only [denseRow,denseStep,List.length_ofFn] using hk
     simp only [denseRow,denseStep,List.getElem?_ofFn,h',dif_pos,Option.getD_some,ih]
     exact (triP_coeff_succ b c n k).symm
   · rw [List.getElem?_eq_none (Nat.le_of_not_gt hk),Option.getD_none]
     symm
     apply Polynomial.coeff_eq_zero_of_natDegree_lt
     rw [denseRow_length] at hk
     have hd:(triP b c).natDegree ≤ 2:=by unfold triP; compute_degree!
     have hn:((triP b c)^(n+1)).natDegree ≤ (n+1)*2 :=
       Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)
     omega
def fastDenseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 (List.zipWith (fun x y => x+b*y) ([0,0]++xs) ([0]++xs++[0])).zipWith
   (fun x y => x+c*y) (xs++[0,0])
private lemma padded_entry (xs:List ℤ) (a b k:ℕ) (hk:k<a+xs.length+b) :
   (List.replicate a 0 ++ xs ++ List.replicate b 0)[k]? =
     some (if a≤k then xs[k-a]?.getD 0 else 0):=by
 by_cases ha:a≤k
 · by_cases hx:k<a+xs.length
   · have h':k-a<xs.length:=by omega
     simp [List.getElem?_append,h',Nat.not_lt_of_ge ha,ha]
   · have h':xs.length≤k-a:=by omega
     have h'':k-a-xs.length<b:=by omega
     simp [List.getElem?_append,h',h'',ha]
 · have h':k<a:=by omega
   simp [List.getElem?_append,h',ha]
private lemma fastDenseStep_eq (b c:ℤ) (xs:List ℤ):fastDenseStep b c xs=denseStep b c xs:=by
 apply List.ext_getElem?
 intro k
 by_cases hk:k<xs.length+2
 · have h₁:=padded_entry xs 2 0 k (by omega)
   have h₂:=padded_entry xs 1 1 k (by omega)
   have h₀:=padded_entry xs 0 2 k (by omega)
   simp only [List.replicate,List.append_nil,List.nil_append,zero_le, ↓reduceIte,Nat.sub_zero] at h₁ h₂ h₀
   simp only [fastDenseStep,denseStep,List.getElem?_zipWith,List.getElem?_ofFn,hk,dif_pos]
   rw [h₁,h₂,h₀]
 · have h₁:k ≥ (fastDenseStep b c xs).length:=by
     simp [fastDenseStep,List.length_zipWith,Nat.add_comm,Nat.add_left_comm]
     omega
   have h₂:k ≥ (denseStep b c xs).length:=by simp only [denseStep,List.length_ofFn]; omega
   rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
def fastDenseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => fastDenseStep b c (fastDenseRow b c n)
lemma fastDenseRow_eq (b c:ℤ) (n:ℕ):fastDenseRow b c n=denseRow b c n:=by
 induction n with
 | zero => rfl
 | succ n ih => rw [fastDenseRow,ih,fastDenseStep_eq,denseRow]
def fastTri (b c:ℤ) (n:ℕ) (e:ℤ):ℤ :=
 if 0≤e+n then (fastDenseRow b c n)[(e+n).toNat]?.getD 0 else 0
lemma shiftedTri_coeff_formula (b c:ℤ) (n:ℕ) (e:ℤ) :
   (shiftedTri b c^n).coeff e=fastTri b c n e:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_comm (n:ℤ) e]
 unfold fastTri
 split_ifs with h
 · rw [fastDenseRow_eq,denseRow_eq]
   have he:(((e+(n:ℤ)).toNat:ℕ):ℤ)=e+n:=Int.toNat_of_nonneg h
   rw [← he]
   rw [LaurentPolynomial.coeff_toLaurent]
   exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ (e+n).toNat
 · by_contra hn
   have hs:=Finsupp.mem_support_iff.mpr hn
   rw [LaurentPolynomial.support_coeff_toLaurent] at hs
   obtain ⟨k,_,hk⟩:=Finset.mem_map.mp hs
   change (k:ℤ)=e+n at hk
   omega
noncomputable def unshifted:Laurent XYZ :=
  tensor (shiftedTri 4 1) (tensor (shiftedTri 1 (-1)) (shiftedTri 1 (-1)))
noncomputable def F:Laurent XYZ := unshifted + 6

def calcF (n:ℕ) (e:XYZ):ℤ :=
 ∑ k ∈ Finset.range (n+1),(n.choose k:ℤ)*(6)^(n-k)*
   fastTri 4 1 k e.1*fastTri 1 (-1) k e.2.1*fastTri 1 (-1) k e.2.2
theorem calcF_eq (n:ℕ) (e:XYZ):(F^n).coeff e=calcF n e:=by
 rw [F,
   add_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,calcF]
 apply Finset.sum_congr rfl
 intro k _
 have he:unshifted^k*(6:Laurent XYZ)^(n-k)*(n.choose k:Laurent XYZ) =
     ((((n.choose k:ℤ)*(6)^(n-k)):ℤ):Laurent XYZ)*unshifted^k:=by
   push_cast
   ring
 rw [he,coeff_int_mul]
 rcases e with ⟨x,y,z⟩
 rw [unshifted,tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
 simp only [shiftedTri_coeff_formula,mul_assoc]
end

def grid (a b c:Fin 3):XYZ:=((a.val:ℤ)-1,(b.val:ℤ)-1,(c.val:ℤ)-1)
private lemma grid_one (u:ℤ) (hu:u.natAbs ≤ 1):∃ i:Fin 3,u=(i.val:ℤ)-1:=by
 have h₁:u ≤ (u.natAbs:ℤ):=Int.le_natAbs
 have h₂:-u ≤ ((-u).natAbs:ℤ):=Int.le_natAbs
 rw [Int.natAbs_neg] at h₂
 refine ⟨⟨(u+1).toNat,by omega⟩,?_⟩
 change u=((u+1).toNat:ℤ)-1
 omega
lemma grid_covers (e:XYZ) (he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1) :
   ∃ a b c:Fin 3,e=grid a b c:=by
 obtain ⟨a,ha⟩:=grid_one _ he.1
 obtain ⟨b,hb⟩:=grid_one _ he.2.1
 obtain ⟨c,hc⟩:=grid_one _ he.2.2
 exact ⟨a,b,c,Prod.ext ha (Prod.ext hb hc)⟩
end A329105


namespace A329105
open CartierResidue AddMonoidAlgebra OMA.S_oeis_a329073

private lemma F_box : InBox F 1 := by
  intro e h
  by_cases he : e = 0
  · subst e; decide
  · have hz : (6:Laurent XYZ).coeff e = 0 := const_coeff_off_zero 6 e he
    have hh : unshifted.coeff e ≠ 0 := by
      simpa only [F, coeff_add, Finsupp.add_apply, hz,add_zero] using h
    rcases e with ⟨x,y,z⟩
    rw [unshifted,tensor_coeff,tensor_coeff] at hh
    exact ⟨shiftedTri_bound 4 1 x (left_ne_zero_of_mul hh),
      shiftedTri_bound 1 (-1) y (left_ne_zero_of_mul (right_ne_zero_of_mul hh)),
      shiftedTri_bound 1 (-1) z (right_ne_zero_of_mul (right_ne_zero_of_mul hh))⟩

private noncomputable def vertex : MonicVertex vertexWeight F :=
  cubeVertex F F_box (by rw [← pow_one F, calcF_eq]; decide +kernel)

noncomputable def H : Laurent XYZ := 13*F - 240

private lemma prime5 : Nat.Prime 5 := by decide

set_option maxHeartbeats 0 in
private lemma grid_test : (5:ℤ) ∣ calcF 4 0 ∧
    ∀ a b c : Fin 3, (25:ℤ) ∣ 2*calcF 4 0*calcF 1 (grid a b c) -
      calcF 9 (5 • grid a b c) - 5*(6*calcF 1 (grid a b c)) := by
  decide +kernel

private lemma div_F : (5:ℤ) ∣ (F^3*F).coeff 0 := by
  rw [← pow_succ, calcF_eq]; exact grid_test.1

private lemma step_F : ∃ c : ℤ, ∃ Q : Laurent XYZ, InBox Q 1 ∧
    stride 5 prime5.ne_zero (correction 5 F*(F^3*F)) = (c:Laurent XYZ)*F + 5*Q := by
  obtain ⟨b,hb⟩ := div_F
  let J : Laurent XYZ := 6*F
  have hJ : InBox J 1 := F_box.const_mul 6
  obtain ⟨Q,hQ,h⟩ := correction_of_mod_square 5 prime5 F_box F J F_box hJ b hb (by
    intro e
    change (25:ℤ) ∣ (((2:ℤ):Laurent XYZ)*((((F^3*F).coeff 0:ℤ):Laurent XYZ)*F) -
      stride 5 prime5.ne_zero (F^8*F) - ((5:ℤ):Laurent XYZ)*J).coeff e
    have hJe : J.coeff e = 6*F.coeff e := coeff_int_mul F 6 e
    simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul,hJe]
    change (25:ℤ) ∣ 2*((F^3*F).coeff 0*F.coeff e) -
      (stride 5 prime5.ne_zero (F^8*F)).coeff e - 5*(6*F.coeff e)
    by_cases he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1
    · obtain ⟨a,b,c,rfl⟩ := grid_covers e he
      rw [stride_coeff,select, ← pow_succ, ← pow_succ, calcF_eq, calcF_eq,
        show F.coeff (grid a b c) = calcF 1 (grid a b c) by simpa only [pow_one] using calcF_eq 1 (grid a b c)]
      convert grid_test.2 a b c using 1
      ring
    · have hh : InBox (stride 5 prime5.ne_zero (F^8*F)) 1 :=
        InBox.stride (by decide : 0<5) (by decide : 0<2) (((F_box.pow 8).mul F_box).mono (by decide))
      have hz {P : Laurent XYZ} (hP : InBox P 1) : P.coeff e = 0 := by
        by_contra hne; exact he (hP e hne)
      simp [hz F_box,hz hh])
  refine ⟨6-b,Q,hQ,?_⟩
  rw [h]
  simp only [J,Int.cast_sub,Int.cast_ofNat]
  ring

private def State (P : Laurent XYZ) : Prop :=
  ∃ c : ℤ, ∃ Q : Laurent XYZ, InBox Q 1 ∧ P = (c:Laurent XYZ)*F + 5*Q

private lemma state_F : State F := ⟨1,0,by intro _ h; exact (h rfl).elim,by simp⟩

private lemma state_H : State H := ⟨13,(-48:ℤ),boxedScalar _,by unfold H; push_cast; ring⟩

private lemma state_box (P : Laurent XYZ) : State P → InBox P 1 := by
  rintro ⟨c,Q,hQ,rfl⟩
  exact boxedAdd (F_box.const_mul c) (hQ.const_mul 5)

private lemma state_div (P : Laurent XYZ) (hP : State P) : (5:ℤ) ∣ (F^(5-2)*P).coeff 0 := by
  obtain ⟨c,Q,hQ,rfl⟩ := hP
  change (5:ℤ) ∣ (F^3*((c:Laurent XYZ)*F + 5*Q)).coeff 0
  rw [show F^3*((c:Laurent XYZ)*F + 5*Q) = (c:Laurent XYZ)*(F^3*F) + (5:Laurent XYZ)*(F^3*Q) by ring]
  have hQ' := coeff_int_mul (F^3*Q) 5 0
  change (5*(F^3*Q)).coeff 0 = 5*(F^3*Q).coeff 0 at hQ'
  simp only [coeff_add,Finsupp.add_apply,coeff_int_mul,hQ']
  exact dvd_add (dvd_mul_of_dvd_right div_F c) (dvd_mul_right _ _)

private lemma state_step (P : Laurent XYZ) (hP : State P) :
    ∃ J Q : Laurent XYZ, State J ∧ InBox Q 1 ∧
      stride 5 prime5.ne_zero (correction 5 F*(F^(5-2)*P)) = J+((5:ℤ):Laurent XYZ)*Q := by
  obtain ⟨c,Q,hQ,rfl⟩ := hP
  obtain ⟨d,R,hR,hF⟩ := step_F
  let K := stride 5 prime5.ne_zero (correction 5 F*(F^3*Q))
  have hK : InBox K 1 := by
    have hh := lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1) prime5
      (by decide) (by decide) (by decide) F_box hQ
    simpa only [K,pow_one,mul_one] using hh
  refine ⟨((c*d:ℤ):Laurent XYZ)*F,(c:Laurent XYZ)*R+K,
    ⟨c*d,0,by intro _ h; exact (h rfl).elim,by simp⟩,boxedAdd (hR.const_mul c) hK,?_⟩
  change stride 5 prime5.ne_zero (correction 5 F*(F^3*((c:Laurent XYZ)*F+5*Q))) = _
  have hs (A B : Laurent XYZ) : stride 5 prime5.ne_zero (A+B) =
      stride 5 prime5.ne_zero A + stride 5 prime5.ne_zero B := by ext e; rfl
  rw [show correction 5 F*(F^3*((c:Laurent XYZ)*F+5*Q)) =
    (c:Laurent XYZ)*(correction 5 F*(F^3*F)) + ((5:ℤ):Laurent XYZ)*(correction 5 F*(F^3*Q)) by ring,
    hs,stride_const_mul,stride_const_mul,hF]
  change (c:Laurent XYZ)*((d:Laurent XYZ)*F+5*R)+5*K = _
  push_cast
  ring

theorem moment_dvd (r k : ℕ) (h : 5^r ∣ k+2) : (5:ℤ)^r ∣ (F^k*H).coeff 0 := by
  apply dvd_const_of_cartier 5 r k prime5 h F H (pole vertex 2 H)
  · apply (cartierCondition_iff_select ..).2
    intro s _ e
    exact (iterates_of_pole_two_certificate vertex 5 prime5 (by decide) F_box State
      state_F state_box state_div state_step s).1 H state_H e
  · intro e; rw [act_pole,sub_self]; exact dvd_zero _

theorem unshifted_moment (k:ℕ) : (unshifted^k).coeff 0 = U k := by
  change (tensor (shiftedTri 4 1) (tensor (shiftedTri 1 (-1)) (shiftedTri 1 (-1)))^k).coeff
    (0,(0,0)) = _
  rw [tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
  simp only [shiftedTri_moment,U,pow_two]

end A329105


namespace A329105
open CartierResidue AddMonoidAlgebra

namespace Weighted
open Polynomial

private noncomputable def Q (g : ℤ) (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n, (X + C g)^k * (C g)^(n-1-k)

private noncomputable def R (g a b : ℤ) (n : ℕ) : ℤ[X] :=
  C a * ((X + C g) * derivative (Q g n)) + C b * Q g n

private lemma Q_coeff (g : ℤ) (n j : ℕ) :
    (Q g n).coeff j = (n.choose (j+1):ℤ) * g^(n-1-j) := by
  have he : X * Q g n = (X + C g)^n - (C g)^n := by
    have h := geom_sum₂_mul_add (X:ℤ[X]) (C g) n
    rw [← Q, ← eq_sub_iff_add_eq] at h
    simpa only [mul_comm X] using h
  have h := congrArg (fun p : ℤ[X] => p.coeff (j+1)) he
  rw [coeff_X_mul, Polynomial.coeff_sub, ← C_pow, coeff_C, if_neg (by omega : j+1 ≠ 0), sub_zero,
    coeff_X_add_C_pow] at h
  simpa only [show n-(j+1)=n-1-j by omega, mul_comm] using h

private def weight (g : ℤ) (m k : ℕ) : ℤ := ((m+2).choose (k+2):ℤ)*g^(m-k)

private lemma Q_normal (g : ℤ) (m : ℕ) :
    Q g (m+2) = C ((m+2:ℤ)*g^(m+1)) +
      ∑ k ∈ Finset.range (m+1), C (weight g m k)*X^(k+1) := by
  ext j
  rw [Q_coeff,Polynomial.coeff_add,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  cases j with
  | zero =>
    rw [Polynomial.coeff_C,if_pos rfl]
    simp [Nat.choose_one_right]
  | succ j =>
    simp only [coeff_C, Nat.succ_ne_zero, if_false, zero_add, Nat.succ.injEq]
    by_cases hj : j < m+1
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) (by
          intro k hk hkj; exact if_neg hkj.symm)]
      simp [weight]
    · have hzero : (m+2).choose (j+1+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, Nat.cast_zero,zero_mul]
      exact (Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))).symm

private noncomputable def evalF (p : ℤ[X]) : Laurent XYZ :=
  eval₂ (Int.castRingHom (Laurent XYZ)) F p

private lemma F_sub : F + ((-6:ℤ):Laurent XYZ) = unshifted := by
  unfold F
  push_cast
  ring

private lemma R_original (g a b : ℤ) (n : ℕ) :
    evalF (R g a b n) = ∑ k ∈ Finset.range n,
      ((a*(k:ℤ)+b)*g^(n-1-k):ℤ) * (F+(g:Laurent XYZ))^k := by
  simp only [evalF,R,Q,derivative_sum,derivative_mul,derivative_pow,derivative_add,
    derivative_X,derivative_C,add_zero,mul_one,mul_zero, eval₂_add, eval₂_mul,eval₂_pow,
    eval₂_C,eval₂_X, Int.coe_castRingHom, eval₂_finsetSum,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  cases k with
  | zero => push_cast; simp
  | succ k =>
    push_cast
    rw [pow_succ (F+(g:Laurent XYZ)) k]
    ring

private lemma R_transformed (g a b : ℤ) (m : ℕ) :
    evalF (R g a b (m+2)) = ((b*(m+2:ℤ)*g^(m+1):ℤ):Laurent XYZ) +
      ∑ k ∈ Finset.range (m+1), (weight g m k:Laurent XYZ)*
        (F^k * (((a*(k+1:ℤ)+b:ℤ):Laurent XYZ)*F + ((a*g*(k+1:ℤ):ℤ):Laurent XYZ))) := by
  simp only [R,Q_normal,derivative_add,derivative_C,zero_add,derivative_sum,
    derivative_C_mul,derivative_pow,derivative_X,mul_one,Nat.add_sub_cancel,
    evalF,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,Int.coe_castRingHom,
    eval₂_finsetSum,Finset.mul_sum,mul_add,add_mul]
  rw [add_left_comm, ← Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · push_cast; ring
  · apply Finset.sum_congr rfl
    intro k hk
    push_cast
    rw [pow_succ F k]
    ring

private lemma choose_dvd (m k r : ℕ) (hn : 5^r ∣ m+2) :
    (5:ℤ)^r ∣ ((m+2).choose (k+2):ℤ)*(F^k*H).coeff 0 := by
  have hmul : 5^r ∣ (k+2)*(m+2).choose (k+2) := by
    have he : (m+2)*(m+1).choose (k+1) = (m+2).choose (k+2)*(k+2) :=
      Nat.add_one_mul_choose_eq (m+1) (k+1)
    rw [mul_comm (k+2), ← he]
    exact dvd_mul_of_dvd_left hn _
  let d := Nat.gcd (5^r) (k+2)
  have hd : d ∣ 5^r := Nat.gcd_dvd_left _ _
  have hkd : d ∣ k+2 := Nat.gcd_dvd_right _ _
  obtain ⟨s,hs,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  have h1 : 5^r ∣ d * (m+2).choose (k+2) := dvd_gcd_mul_of_dvd_mul hmul
  have h2 : (d:ℤ) ∣ (F^k*H).coeff 0 := by
    rw [he]; push_cast
    apply moment_dvd
    rwa [he] at hkd
  have h1' : (5:ℤ)^r ∣ (d:ℤ)*((m+2).choose (k+2):ℤ) := by exact_mod_cast h1
  obtain ⟨q,hq⟩ := h2
  rw [hq]
  simpa only [mul_assoc,mul_left_comm] using dvd_mul_of_dvd_left h1' q

private lemma bracket (k : ℕ) :
    F^k * (((40*(k+1:ℤ)+27:ℤ):Laurent XYZ)*F + ((40*(-6)*(k+1:ℤ):ℤ):Laurent XYZ)) =
      ((40*(k+2:ℤ):ℤ):Laurent XYZ)*(F^k*unshifted) - F^k*H := by
  rw [← F_sub, H]
  push_cast
  ring

private lemma transformed_dvd (m r : ℕ) (hn : 5^r ∣ m+2) :
    (5:ℤ)^r ∣ (evalF (R (-6) 40 27 (m+2))).coeff 0 := by
  have hn' : (5:ℤ)^r ∣ (m+2:ℤ) := by exact_mod_cast hn
  rw [R_transformed,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply dvd_add
  · change (5:ℤ)^r ∣ (single 0 (27*(m+2:ℤ)*(-6)^(m+1)):Laurent XYZ).coeff 0
    rw [coeff_single,Finsupp.single_eq_same]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hn' 27) _
  · apply Finset.dvd_sum
    intro k hk
    rw [bracket,coeff_int_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_int_mul,
      mul_sub,weight]
    apply dvd_sub
    · have hi : ((m+2).choose (k+2):ℤ)*(k+2:ℤ) = (m+2:ℤ)*((m+1).choose (k+1):ℤ) := by
        have h : (m+2).choose (k+2)*(k+2) = (m+2)*(m+1).choose (k+1) :=
          (Nat.add_one_mul_choose_eq (m+1) (k+1)).symm
        exact_mod_cast h
      have he : ((m+2).choose (k+2):ℤ)*(-6)^(m-k)*(40*(k+2:ℤ)*(F^k*unshifted).coeff 0) =
          (m+2:ℤ)*(40*((m+1).choose (k+1):ℤ)*(-6)^(m-k)*(F^k*unshifted).coeff 0) := by
        linear_combination (40*(-6)^(m-k)*(F^k*unshifted).coeff 0)*hi
      rw [he]; exact dvd_mul_of_dvd_left hn' _
    · convert dvd_mul_of_dvd_left (choose_dvd m k r hn) ((-6:ℤ)^(m-k)) using 1
      ring

theorem final : OMA.R_oeis_a329073_R1_H2_R1.H1 := by
  intro n r hn
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      have h : 5^r = 1 := Nat.dvd_one.mp hn
      have h' : (5:ℤ)^r = 1 := by exact_mod_cast h
      rw [h']; exact one_dvd _
    | succ m =>
      have hd := transformed_dvd m r hn
      rw [R_original,F_sub,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hd
      simpa only [coeff_int_mul,unshifted_moment] using hd

end Weighted
end A329105

theorem oeis_a329073_R1_H2_case1Proof : OMA.R_oeis_a329073_R1_H2_R1.H1 :=
  A329105.Weighted.final

end OMACombCase1


namespace OMACombCase2


/-! Step oeis-a329073.R1.H2.R1.H2: integrality of Sun's b(n) at the primes p >= 7.

Method (localised Laurent certificate, no power series, no number field):
* With Λ = (x - 4 + 1/x)(y - 1 - 1/y)(z - 1 - 1/z), G = Λ - 6, H = 13 G + 240 and the pole factor
  h = 10·N·N̄·Ip·Im·Ip'·Im' (a CM curve, its conjugate and four conjugate graph curves, all cut out
  by cylinders in x, y), there are Laurent polynomials R_1, R_2, R_3 with
  D·H·h^2 = Σ_i (G h θ_i R_i - R_i θ_i (G h)),  D = 2^6 3^6 5^2,  θ_i = x_i d/dx_i.
  The identity is checked by the kernel through a Kronecker substitution (one integer identity,
  plus support and coefficient bounds that make the substitution injective).
* Over ZMod (p^s) (p >= 7) the corner coefficient 10 of h and D are units; with the truncated
  inverse g of h at the corner x^6 y^8 the identity gives CT(G^n H) = (n + 2)·X, the error terms
  having negative weight in (x, y).
* B(n) = ± CT(Σ_k (40k+27) 6^(n-1-k) Λ^k) = ± Σ_j C(n, j) 6^(n-j) (j A_j - CT(G^(j-2) H)), and
  p^r ∣ n, p^(v_p(j)) ∣ CT(G^(j-2) H) give p^r ∣ B(n).
-/

-- ===== BCore =====
/-! Laurent polynomials in three variables over a commutative ring, Euler operators, support bounds,
the l1 norm, list data and the Kronecker evaluation. -/

namespace A329073B
open AddMonoidAlgebra

abbrev V := ℤ × ℤ × ℤ
abbrev L (R : Type*) [CommRing R] := AddMonoidAlgebra R V

section Basic
variable {R : Type*} [CommRing R]

lemma ext' {f g : L R} (h : ∀ m, f.coeff m = g.coeff m) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

lemma coeff_sgl (m n : V) (r : R) : (single m r : L R).coeff n = if m = n then r else 0 := by
  rw [coeff_single, Finsupp.single_apply]

/-- The Euler operator `θ_φ`: multiply the coefficient of `m` by `φ m`. -/
noncomputable def th (φ : V →+ ℤ) : L R →+ L R where
  toFun f := ofCoeff (Finsupp.ofSupportFinite (fun m => (φ m : R) * f.coeff m)
    (f.coeff.finite_support.subset (fun m hm => by
      simp only [Function.mem_support] at hm ⊢
      exact right_ne_zero_of_mul hm)))
  map_zero' := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe]
  map_add' f g := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe, coeff_add, mul_add]

lemma th_coeff (φ : V →+ ℤ) (f : L R) (m : V) : (th φ f).coeff m = (φ m : R) * f.coeff m := by
  simp [th, Finsupp.ofSupportFinite_coe]

lemma th_single (φ : V →+ ℤ) (m : V) (r : R) : th φ (single m r : L R) = single m ((φ m : R) * r) := by
  apply ext'; intro n
  rw [th_coeff, coeff_sgl, coeff_sgl]
  split_ifs with h
  · rw [h]
  · simp

lemma th_mul (φ : V →+ ℤ) (f g : L R) : th φ (f * g) = th φ f * g + f * th φ g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => rw [add_mul, map_add, h1, h2, map_add]; ring
  | single a r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g1 g2 h1 h2 => rw [mul_add, map_add, h1, h2, map_add]; ring
    | single b s =>
      rw [single_mul_single, th_single, th_single, th_single, single_mul_single, single_mul_single,
        ← single_add, map_add]
      congr 1
      push_cast
      ring

lemma th_pow (φ : V →+ ℤ) (f : L R) (k : ℕ) : th φ (f ^ (k+1)) = ((k+1 : ℕ) : L R) * f ^ k * th φ f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, th_mul, ih]
    push_cast
    ring

lemma th_ct (φ : V →+ ℤ) (f : L R) : (th φ f).coeff 0 = 0 := by
  rw [th_coeff, map_zero]; simp

lemma th_smul_int (φ : V →+ ℤ) (c : R) (f : L R) : th φ (single 0 c * f) = single 0 c * th φ f := by
  rw [th_mul, th_single, map_zero]; simp

end Basic

/-! ## Support bounds for linear forms -/

section WtB
variable {R : Type*} [CommRing R]

/-- Every monomial `m` of `f` has `φ m ≤ A`. -/
def WtB (φ : V →+ ℤ) (A : ℤ) (f : L R) : Prop := ∀ m ∈ f.coeff.support, φ m ≤ A

variable {φ : V →+ ℤ}

lemma WtB.mono {A B : ℤ} {f : L R} (h : WtB φ A f) (hAB : A ≤ B) : WtB φ B f :=
  fun m hm => (h m hm).trans hAB

lemma WtB.add {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma WtB.neg {A : ℤ} {f : L R} (hf : WtB φ A f) : WtB φ A (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma WtB.sub {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma WtB.zero (A : ℤ) : WtB φ A (0 : L R) := by
  intro m hm; simp at hm

lemma WtB.mul {A B : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ B g) : WtB φ (A + B) (f * g) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  rw [map_add]
  exact add_le_add (hf a ha) (hg b hb)

lemma WtB.single {A : ℤ} (m : V) (r : R) (h : φ m ≤ A) : WtB φ A (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma WtB.one : WtB φ 0 (1 : L R) := by
  rw [one_def]; exact WtB.single _ _ (by simp)

lemma WtB.pow {A : ℤ} {f : L R} (hf : WtB φ A f) (k : ℕ) : WtB φ (k * A) (f ^ k) := by
  induction k with
  | zero => simpa using (WtB.one (φ := φ) (R := R))
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hf
    convert this using 1
    push_cast; ring

lemma WtB.th {A : ℤ} {f : L R} (hf : WtB φ A f) (ψ : V →+ ℤ) : WtB φ A (th ψ f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [th_coeff] at hm
  exact right_ne_zero_of_mul hm

lemma WtB.sum {A : ℤ} (s : Finset ℕ) (f : ℕ → L R) (h : ∀ i ∈ s, WtB φ A (f i)) :
    WtB φ A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WtB.zero (φ := φ) (R := R) A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma WtB.map {S : Type*} [CommRing S] (F : R →+* S) {A : ℤ} {f : L R} (hf : WtB φ A f) :
    WtB φ A (mapRingHom V F f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [coeff_mapRingHom] at hm
  intro h0; apply hm; rw [h0, map_zero]

lemma ct_eq_zero {A : ℤ} {f : L R} (hf : WtB φ A f) (hA : A < 0) : f.coeff 0 = 0 := by
  by_contra h
  have := hf 0 (Finsupp.mem_support_iff.mpr h)
  rw [map_zero] at this
  omega

end WtB

/-! ## List data -/

section Lists
variable {R : Type*} [CommRing R]

/-- A Laurent polynomial from a list of (exponent, coefficient). -/
noncomputable def toL (l : List (V × ℤ)) : L R := (l.map (fun t => single t.1 (t.2 : R))).sum

lemma toL_nil : (toL [] : L R) = 0 := rfl

lemma toL_cons (t : V × ℤ) (l : List (V × ℤ)) :
    (toL (t :: l) : L R) = single t.1 (t.2 : R) + toL l := by
  simp [toL]

lemma map_toL {S : Type*} [CommRing S] (F : R →+* S) (l : List (V × ℤ)) :
    mapRingHom V F (toL l) = toL l := by
  induction l with
  | nil => simp [toL_nil]
  | cons t l ih => rw [toL_cons, toL_cons, map_add, ih, mapRingHom_single, map_intCast]

lemma toL_append (l1 l2 : List (V × ℤ)) : (toL (l1 ++ l2) : L R) = toL l1 + toL l2 := by
  simp [toL]

/-- Product of lists (no merging of equal exponents; computable). -/
def lmul (l1 l2 : List (V × ℤ)) : List (V × ℤ) :=
  l1.flatMap (fun a => l2.map (fun b => (a.1 + b.1, a.2 * b.2)))

lemma toL_map_single (a : V × ℤ) (l2 : List (V × ℤ)) :
    (toL (l2.map (fun b => (a.1 + b.1, a.2 * b.2))) : L R) = single a.1 (a.2 : R) * toL l2 := by
  induction l2 with
  | nil => simp [toL_nil]
  | cons b l ih =>
    rw [List.map_cons, toL_cons, ih, toL_cons, mul_add, single_mul_single]
    simp

lemma toL_lmul (l1 l2 : List (V × ℤ)) : (toL (lmul l1 l2) : L R) = toL l1 * toL l2 := by
  induction l1 with
  | nil => simp [lmul, toL_nil]
  | cons a l ih =>
    rw [lmul, List.flatMap_cons, toL_append, toL_map_single, ← lmul, ih, toL_cons, add_mul]

/-- Euler operator on lists (computable). -/
def thl (f : V → ℤ) (l : List (V × ℤ)) : List (V × ℤ) := l.map (fun t => (t.1, f t.1 * t.2))

lemma th_toL (φ : V →+ ℤ) (l : List (V × ℤ)) : th φ (toL l : L R) = toL (thl φ l) := by
  induction l with
  | nil => simp [toL_nil, thl]
  | cons t l ih =>
    rw [toL_cons, map_add, ih, th_single]
    simp [thl, toL_cons]

/-- Componentwise box check of the exponents of a list. -/
def inBox (a : V) (b : V) (l : List (V × ℤ)) : Bool :=
  l.all (fun t => decide (a.1 ≤ t.1.1 ∧ t.1.1 ≤ b.1 ∧ a.2.1 ≤ t.1.2.1 ∧ t.1.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ t.1.2.2 ∧ t.1.2.2 ≤ b.2.2))

/-- Every monomial lies in the box `[a, b]`. -/
def Box (a b : V) (f : L R) : Prop := ∀ m ∈ f.coeff.support,
  a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧ a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2

lemma Box.mono {a b a' b' : V} {f : L R} (h : Box a b f) (h1 : a'.1 ≤ a.1) (h2 : b.1 ≤ b'.1)
    (h3 : a'.2.1 ≤ a.2.1) (h4 : b.2.1 ≤ b'.2.1) (h5 : a'.2.2 ≤ a.2.2) (h6 : b.2.2 ≤ b'.2.2) :
    Box a' b' f := by
  intro m hm
  have := h m hm
  omega

lemma Box.add {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma Box.neg {a b : V} {f : L R} (hf : Box a b f) : Box a b (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma Box.sub {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Box.mul {a b a' b' : V} {f g : L R} (hf : Box a b f) (hg : Box a' b' g) :
    Box (a + a') (b + b') (f * g) := by
  classical
  intro m hm
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  have h1 := hf u hu
  have h2 := hg v hv
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma Box.single {a b : V} (m : V) (r : R) (h : a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2) : Box a b (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma Box.toL {a b : V} (l : List (V × ℤ)) (h : inBox a b l = true) : Box a b (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [inBox, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    apply Box.add _ (ih h.2)
    intro m hm
    rw [coeff_single] at hm
    have := Finsupp.support_single_subset hm
    rw [Finset.mem_singleton] at this
    rw [this]; exact h.1

end Lists

/-! ## The l1 norm over ℤ -/

section Norm

noncomputable def l1 (f : L ℤ) : ℤ := f.coeff.sum (fun _ a => |a|)

lemma l1_nonneg (f : L ℤ) : 0 ≤ l1 f := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_coeff_le (f : L ℤ) (m : V) : |f.coeff m| ≤ l1 f := by
  by_cases h : m ∈ f.coeff.support
  · exact Finset.single_le_sum (f := fun m => |f.coeff m|) (fun _ _ => abs_nonneg _) h
  · rw [Finsupp.notMem_support_iff.mp h, abs_zero]; exact l1_nonneg f

lemma l1_add (f g : L ℤ) : l1 (f + g) ≤ l1 f + l1 g := by
  classical
  unfold l1
  rw [coeff_add, Finsupp.sum_of_support_subset (f.coeff + g.coeff) Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset f.coeff Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset g.coeff Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun m _ => by simpa using abs_add_le (f.coeff m) (g.coeff m))

lemma l1_neg (f : L ℤ) : l1 (-f) = l1 f := by
  unfold l1
  rw [coeff_neg, Finsupp.sum, Finsupp.support_neg]
  simp [Finsupp.sum]

lemma l1_sub (f g : L ℤ) : l1 (f - g) ≤ l1 f + l1 g := by
  rw [sub_eq_add_neg]; exact (l1_add f (-g)).trans (by rw [l1_neg])

lemma l1_single (m : V) (c : ℤ) : l1 (single m c) = |c| := by
  unfold l1
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

lemma l1_zero : l1 (0 : L ℤ) = 0 := by simp [l1]

lemma l1_fsum {ι : Type*} (s : Finset ι) (f : ι → L ℤ) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (add_le_add le_rfl ih)

lemma l1_mul (f g : L ℤ) : l1 (f * g) ≤ l1 f * l1 g := by
  calc l1 (f * g) = l1 (∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
        single (a + b) (f.coeff a * g.coeff b)) := by rw [mul_def]; rfl
    _ ≤ ∑ a ∈ f.coeff.support, l1 (∑ b ∈ g.coeff.support, single (a + b) (f.coeff a * g.coeff b)) :=
        l1_fsum _ _
    _ ≤ ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, l1 (single (a + b) (f.coeff a * g.coeff b)) :=
        Finset.sum_le_sum (fun a _ => l1_fsum _ _)
    _ = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, |f.coeff a| * |g.coeff b| := by
        simp only [l1_single, abs_mul]
    _ = l1 f * l1 g := by rw [l1, l1, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]

/-- Sum of absolute values of a list. -/
def labs (l : List (V × ℤ)) : ℤ := l.foldr (fun t acc => |t.2| + acc) 0

lemma l1_toL (l : List (V × ℤ)) : l1 (toL l) ≤ labs l := by
  induction l with
  | nil => simp [toL_nil, l1_zero, labs]
  | cons t l ih =>
    rw [toL_cons]
    refine (l1_add _ _).trans ?_
    rw [l1_single]
    simp only [labs, List.foldr_cons] at ih ⊢
    simp only [Int.cast_id]
    linarith

end Norm

/-! ## Kronecker evaluation -/

section Kron

/-- Exponent of `T` for the monomial `m` (computable). -/
def kexp (d1 d2 : ℤ) (m : V) : ℤ := m.1 + d1 * m.2.1 + d1 * d2 * m.2.2

def kexpHom (d1 d2 : ℤ) : V →+ ℤ where
  toFun := kexp d1 d2
  map_zero' := by simp [kexp]
  map_add' a b := by simp only [kexp, Prod.fst_add, Prod.snd_add]; ring

/-- The monoid hom `m ↦ T^(kexp m)` into `ℚ`. -/
noncomputable def kmon (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : Multiplicative V →* ℚ where
  toFun m := T ^ (kexp d1 d2 (Multiplicative.toAdd m))
  map_one' := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd 1) = 1
    simp [kexp]
  map_mul' a b := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd (a * b)) =
      T ^ kexp d1 d2 (Multiplicative.toAdd a) * T ^ kexp d1 d2 (Multiplicative.toAdd b)
    rw [toAdd_mul, ← zpow_add₀ hT]
    congr 1
    exact (kexpHom d1 d2).map_add _ _

noncomputable def ev (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : L ℤ →+* ℚ :=
  (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)).toRingHom

lemma ev_single (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) (m : V) (c : ℤ) :
    ev T hT d1 d2 (single m c) = c * T ^ (kexp d1 d2 m) := by
  simp [ev, kmon]

/-- Integer value of a list: `Σ c · T^(kexp m + S)` (all exponents nonnegative). -/
def kv (T : ℕ) (d1 d2 S : ℤ) (l : List (V × ℤ)) : ℤ :=
  l.foldr (fun t acc => t.2 * ((T ^ (kexp d1 d2 t.1 + S).toNat : ℕ) : ℤ) + acc) 0

def kpos (d1 d2 S : ℤ) (l : List (V × ℤ)) : Bool := l.all (fun t => decide (0 ≤ kexp d1 d2 t.1 + S))

lemma ev_toL (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 S : ℤ) (l : List (V × ℤ)) (h : kpos d1 d2 S l = true) :
    ev T hT d1 d2 (toL l) * (T : ℚ) ^ S = kv T d1 d2 S l := by
  induction l with
  | nil => simp [toL_nil, kv]
  | cons t l ih =>
    simp only [kpos, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons, map_add, add_mul, ih h.2, ev_single]
    simp only [kv, List.foldr_cons]
    push_cast
    rw [mul_assoc, ← zpow_add₀ hT, ← zpow_natCast, Int.toNat_of_nonneg h.1]

/-- A Laurent polynomial over `ℤ` with small coefficients and `kexp` injective on its support
vanishes if its Kronecker value does. -/
theorem eq_zero_of_ev (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 : ℤ) (P : L ℤ)
    (hinj : ∀ a ∈ P.coeff.support, ∀ b ∈ P.coeff.support, kexp d1 d2 a = kexp d1 d2 b → a = b)
    (hbd : ∀ m, |P.coeff m| < T) (h : ev T hT d1 d2 P = 0) : P = 0 := by
  classical
  by_contra hP
  have hne : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hP (AddMonoidAlgebra.ext h0)
  obtain ⟨m0, hm0, hmin⟩ := P.coeff.support.exists_min_image (kexp d1 d2) hne
  set e0 := kexp d1 d2 m0
  -- integer version of `T^(-e0) · ev P`
  set N : ℤ := ∑ m ∈ P.coeff.support, P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) with hN
  have hev : ev T hT d1 d2 P = ∑ m ∈ P.coeff.support, (P.coeff m : ℚ) * (T : ℚ) ^ (kexp d1 d2 m) := by
    rw [show ev T hT d1 d2 P = (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)) P from rfl,
      AddMonoidAlgebra.lift_apply]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro m _
    dsimp only
    rw [zsmul_eq_mul]
    rfl
  have hNq : (N : ℚ) * (T : ℚ) ^ e0 = 0 := by
    rw [← h, hev, hN]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [hmin m hm]), ← zpow_add₀ hT]
    congr 2; ring
  have hN0 : N = 0 := by
    have := (mul_eq_zero.mp hNq).resolve_right (zpow_ne_zero _ hT)
    exact_mod_cast this
  -- the lowest digit
  have hsplit : N = P.coeff m0 + ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    rw [hN, ← Finset.add_sum_erase _ _ hm0]
    simp [e0]
  have hdvd : (T : ℤ) ∣ ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hne' : m ≠ m0 := Finset.ne_of_mem_erase hm
    have hlt : e0 < kexp d1 d2 m := by
      rcases (hmin m hm').lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (hinj m hm' m0 hm0 h1.symm) hne'
    have hpos : 0 < (kexp d1 d2 m - e0).toNat := by omega
    apply Dvd.dvd.mul_left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hk, pow_succ]
    push_cast
    exact Dvd.intro_left _ rfl
  have hd0 : (T : ℤ) ∣ P.coeff m0 := by
    have : P.coeff m0 = N - ∑ m ∈ P.coeff.support.erase m0,
        P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by rw [hsplit]; ring
    rw [this, hN0, zero_sub]
    exact (dvd_neg).mpr hdvd
  have hz : P.coeff m0 = 0 := Int.eq_zero_of_abs_lt_dvd hd0 (hbd m0)
  exact (Finsupp.mem_support_iff.mp hm0) hz

end Kron

end A329073B

-- ===== BCert =====
/-! The localised certificate argument over an arbitrary commutative ring, without power series:
the inverse of the pole factor `h` is truncated at the corner, the error has very negative weight. -/

namespace A329073B
open AddMonoidAlgebra

def px : V →+ ℤ where
  toFun m := m.1
  map_zero' := rfl
  map_add' _ _ := rfl

def py : V →+ ℤ where
  toFun m := m.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def pz : V →+ ℤ where
  toFun m := m.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The weight `i + j` of `x^i y^j z^k`. -/
def wxy : V →+ ℤ where
  toFun m := m.1 + m.2.1
  map_zero' := rfl
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; ring

section
variable {R : Type*} [CommRing R]

lemma WtB.wxy_of_all (l : List (V × ℤ)) (A : ℤ) (h : l.all (fun t => decide (t.1.1 + t.1.2.1 ≤ A)) = true) :
    WtB wxy A (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    exact (WtB.single t.1 _ h.1).add (ih h.2)

lemma Box.wxy {a b : V} {f : L R} (h : Box a b f) : WtB wxy (b.1 + b.2.1) f := by
  intro m hm
  have := h m hm
  show m.1 + m.2.1 ≤ _
  omega

end

section
variable {R : Type*} [CommRing R]

noncomputable def ct : L R →+ R where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ct_apply (f : L R) : ct f = f.coeff 0 := rfl

lemma ct_natCast_mul (k : ℕ) (f : L R) : ct ((k : L R) * f) = (k : R) * ct f := by
  rw [ct_apply, ct_apply, natCast_def, coeff_single_mul_apply]
  simp

/-- One summand of the certificate, rewritten: `θ` is any Euler operator. -/
lemma piece (δ : V →+ ℤ) (G h g R0 E : L R) (n : ℕ) (hE : th δ (h * g) = - th δ E) :
    G ^ n * (G * h * th δ R0 - R0 * th δ (G * h)) * g ^ 2 =
      (h * g) * th δ (G ^ (n+1) * R0 * g) - ((n+2 : ℕ) : L R) * ((h * g) * (G ^ n * th δ G * R0 * g))
        + G ^ (n+1) * R0 * g * th δ E := by
  have e1 : th δ (G ^ (n+1) * R0 * g) =
      ((n+1 : ℕ) : L R) * G ^ n * th δ G * R0 * g + G ^ (n+1) * th δ R0 * g + G ^ (n+1) * R0 * th δ g := by
    rw [th_mul, th_mul, th_pow]; ring
  have e2 : th δ (G * h) = th δ G * h + G * th δ h := th_mul _ _ _
  have e3 : th δ h * g + h * th δ g = - th δ E := by rw [← hE, th_mul]
  rw [e1, e2]
  push_cast
  linear_combination (-(G ^ (n+1) * R0 * g)) * e3

lemma ct_th (δ : V →+ ℤ) (f : L R) : ct (th δ f) = 0 := th_ct δ f

lemma wxy_apply (m : V) : wxy m = m.1 + m.2.1 := rfl

theorem cert_main (G H h r R1 R2 R3 : L R) (c ci : R) (a b KR : ℤ)
    (hid : H * h ^ 2 = (G * h * th px R1 - R1 * th px (G * h)) + (G * h * th py R2 - R2 * th py (G * h))
      + (G * h * th pz R3 - R3 * th pz (G * h)))
    (hh : h = single ((a, b, 0) : V) 1 * (single 0 c + r)) (hab : 0 ≤ a + b) (hc : c * ci = 1)
    (hr : WtB wxy (-1) r) (hG : WtB wxy 2 G) (hH : WtB wxy 2 H)
    (hR1 : WtB wxy KR R1) (hR2 : WtB wxy KR R2) (hR3 : WtB wxy KR R3) (hKR : 0 ≤ KR) (n : ℕ) :
    ∃ X : R, ct (G ^ n * H) = ((n+2 : ℕ) : R) * X := by
  set e : L R := -(single 0 ci * r) with he
  set M : ℕ := 2 * n + 3 + KR.toNat with hM
  set E : L R := e ^ M with hEdef
  set S : L R := ∑ k ∈ Finset.range M, e ^ k with hS
  set g : L R := single ((-a, -b, 0) : V) ci * S with hg
  -- the truncated inverse
  have hhg : h * g = 1 - E := by
    have h1 : single ((a, b, 0) : V) (1 : R) * single ((-a, -b, 0) : V) ci = single 0 ci := by
      rw [single_mul_single, one_mul]
      congr 1
      ext <;> simp
    have h2 : (single 0 c + r) * single 0 ci = 1 - e := by
      rw [he, add_mul, single_mul_single, add_zero, hc, ← one_def]; ring
    have h3 : (1 - e) * S = 1 - E := mul_neg_geom_sum e M
    rw [hh, hg]
    linear_combination ((single 0 c + r) * S) * h1 + S * h2 + h3
  -- weights
  have he_w : WtB wxy (-1) e := by
    have := (WtB.single (φ := wxy) (A := 0) (0 : V) ci (by simp)).mul hr
    rw [he]
    simpa using this.neg
  have hpow : ∀ k : ℕ, WtB wxy 0 (e ^ k) := fun k => (he_w.pow k).mono (by omega)
  have hg_w : WtB wxy 0 g := by
    have h1 := WtB.single (φ := wxy) (R := R) ((-a, -b, 0) : V) ci (le_refl _)
    have h2 := WtB.sum (φ := wxy) (A := 0) (Finset.range M) (fun k => e ^ k) (fun k _ => hpow k)
    refine (h1.mul h2).mono ?_
    rw [wxy_apply]; dsimp only; omega
  have hE_w : WtB wxy (-(M : ℤ)) E := (he_w.pow M).mono (by omega)
  have hGn : ∀ k : ℕ, WtB wxy (2 * k) (G ^ k) := fun k => (hG.pow k).mono (by omega)
  -- the identity, summed
  have hthE : ∀ δ : V →+ ℤ, th δ (h * g) = - th δ E := by
    intro δ
    rw [hhg, map_sub]
    have : th δ (1 : L R) = 0 := by rw [one_def, th_single]; simp
    rw [this, zero_sub]
  have key : G ^ n * H * (1 - E) ^ 2 =
      ((1 - E) * th px (G ^ (n+1) * R1 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th px G * R1 * g))
        + G ^ (n+1) * R1 * g * th px E)
      + ((1 - E) * th py (G ^ (n+1) * R2 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th py G * R2 * g))
        + G ^ (n+1) * R2 * g * th py E)
      + ((1 - E) * th pz (G ^ (n+1) * R3 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th pz G * R3 * g))
        + G ^ (n+1) * R3 * g * th pz E) := by
    have p1 := piece px G h g R1 E n (hthE px)
    have p2 := piece py G h g R2 E n (hthE py)
    have p3 := piece pz G h g R3 E n (hthE pz)
    rw [hhg] at p1 p2 p3
    linear_combination p1 + p2 + p3 + G ^ n * g ^ 2 * hid - G ^ n * H * (h * g + 1 - E) * hhg
  -- constant terms
  have v1 : ct (G ^ n * H * E) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := wxy) (A := 2 * n + 2 + -(M : ℤ))
    · exact ((hGn n).mul hH).mul hE_w
    · omega
  have v2 : ct (G ^ n * H * (E * (1 - E))) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := wxy) (A := 2 * n + 2 + (-(M : ℤ) + 0))
    · exact ((hGn n).mul hH).mul (hE_w.mul ((WtB.one (φ := wxy)).sub (hE_w.mono (by omega))))
    · omega
  have vW : ∀ (δ : V →+ ℤ) (R0 : L R), WtB wxy KR R0 →
      ct ((1 - E) * th δ (G ^ (n+1) * R0 * g)) = 0 := by
    intro δ R0 hR0
    rw [sub_mul, one_mul, map_sub, ct_th, zero_sub, neg_eq_zero, ct_apply]
    apply ct_eq_zero (φ := wxy) (A := -(M : ℤ) + (2 * ((n+1 : ℕ) : ℤ) + KR + 0))
    · exact hE_w.mul ((((hGn (n+1)).mul hR0).mul hg_w).th δ)
    · push_cast; omega
  have vE : ∀ (δ : V →+ ℤ) (R0 : L R), WtB wxy KR R0 → ct (G ^ (n+1) * R0 * g * th δ E) = 0 := by
    intro δ R0 hR0
    rw [ct_apply]
    apply ct_eq_zero (φ := wxy) (A := 2 * ((n+1 : ℕ) : ℤ) + KR + 0 + -(M : ℤ))
    · exact (((hGn (n+1)).mul hR0).mul hg_w).mul (hE_w.th δ)
    · push_cast; omega
  refine ⟨-(ct ((1 - E) * (G ^ n * th px G * R1 * g)) + ct ((1 - E) * (G ^ n * th py G * R2 * g))
    + ct ((1 - E) * (G ^ n * th pz G * R3 * g))), ?_⟩
  have hsq : G ^ n * H * (1 - E) ^ 2 = G ^ n * H - G ^ n * H * E - G ^ n * H * (E * (1 - E)) := by ring
  have hct := congrArg ct key
  rw [hsq] at hct
  simp only [map_add, map_sub, ct_natCast_mul, v1, v2, vW px R1 hR1, vW py R2 hR2, vW pz R3 hR3,
    vE px R1 hR1, vE py R2 hR2, vE pz R3 hR3] at hct
  linear_combination hct

end

end A329073B

-- ===== BIdent =====
/-! From an integer identity of Kronecker values (checked by the kernel) to the certificate identity
in the Laurent ring. Box: x in [-2,14], y in [-2,18], z in [-2,2]; d1 = 17, d2 = 21. -/

namespace A329073B
open AddMonoidAlgebra

lemma l1_mul3 (a b c : L ℤ) {A B C : ℤ} (ha : l1 a ≤ A) (hb : l1 b ≤ B) (hc : l1 c ≤ C) :
    l1 (a * b * c) ≤ A * B * C := by
  have h0a := l1_nonneg a
  have h0b := l1_nonneg b
  have h0c := l1_nonneg c
  calc l1 (a * b * c) ≤ l1 a * l1 b * l1 c :=
        (l1_mul _ _).trans (mul_le_mul_of_nonneg_right (l1_mul _ _) h0c)
    _ ≤ A * B * C := by
        apply mul_le_mul (mul_le_mul ha hb h0b (h0a.trans ha)) hc h0c
        exact mul_nonneg (h0a.trans ha) (h0b.trans hb)

/-- One summand `G h θR - R (θG h + G θh)` of the certificate. -/
noncomputable def term (G h R tR tG th' : L ℤ) : L ℤ := G * h * tR - R * (tG * h + G * th')

lemma l1_term (G h R tR tG th' : L ℤ) {g hh r tr tg t : ℤ} (h1 : l1 G ≤ g) (h2 : l1 h ≤ hh)
    (h3 : l1 R ≤ r) (h4 : l1 tR ≤ tr) (h5 : l1 tG ≤ tg) (h6 : l1 th' ≤ t) :
    l1 (term G h R tR tG th') ≤ g * hh * tr + (r * tg * hh + r * g * t) := by
  unfold term
  refine (l1_sub _ _).trans (add_le_add (l1_mul3 _ _ _ h1 h2 h4) ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact (l1_add _ _).trans (add_le_add (l1_mul3 _ _ _ h3 h5 h2) (l1_mul3 _ _ _ h3 h1 h6))

def bx (lo hi : V) (l : List (V × ℤ)) : Bool := inBox lo hi l

set_option maxHeartbeats 2000000 in
theorem ident_of_kron (D : ℤ) (H h G R1 R2 R3 : List (V × ℤ)) (T : ℕ) (hT : (T : ℚ) ≠ 0) (S : ℤ)
    (hbox : (inBox (-1,-1,-1) (1,1,1) H && inBox (0,0,0) (6,8,0) h && inBox (-1,-1,-1) (1,1,1) G &&
      inBox (-1,-1,-1) (1,1,1) (thl px G) && inBox (-1,-1,-1) (1,1,1) (thl py G) &&
      inBox (-1,-1,-1) (1,1,1) (thl pz G) &&
      inBox (0,0,0) (6,8,0) (thl px h) && inBox (0,0,0) (6,8,0) (thl py h) &&
      inBox (0,0,0) (6,8,0) (thl pz h) &&
      inBox (-1,-1,-1) (7,9,1) R1 && inBox (-1,-1,-1) (7,9,1) R2 && inBox (-1,-1,-1) (7,9,1) R3 &&
      inBox (-1,-1,-1) (7,9,1) (thl px R1) && inBox (-1,-1,-1) (7,9,1) (thl py R2) &&
      inBox (-1,-1,-1) (7,9,1) (thl pz R3)) = true)
    (hpos : (kpos 17 21 S H && kpos 17 21 S h && kpos 17 21 S G &&
      kpos 17 21 S (thl px G) && kpos 17 21 S (thl py G) && kpos 17 21 S (thl pz G) &&
      kpos 17 21 S (thl px h) && kpos 17 21 S (thl py h) && kpos 17 21 S (thl pz h) &&
      kpos 17 21 S R1 && kpos 17 21 S R2 && kpos 17 21 S R3 &&
      kpos 17 21 S (thl px R1) && kpos 17 21 S (thl py R2) && kpos 17 21 S (thl pz R3)) = true)
    (hbd : |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h))))
      < T)
    (hk : D * kv T 17 21 S H * kv T 17 21 S h * kv T 17 21 S h -
      ((kv T 17 21 S G * kv T 17 21 S h * kv T 17 21 S (thl px R1) - kv T 17 21 S R1 *
          (kv T 17 21 S (thl px G) * kv T 17 21 S h + kv T 17 21 S G * kv T 17 21 S (thl px h))) +
       (kv T 17 21 S G * kv T 17 21 S h * kv T 17 21 S (thl py R2) - kv T 17 21 S R2 *
          (kv T 17 21 S (thl py G) * kv T 17 21 S h + kv T 17 21 S G * kv T 17 21 S (thl py h))) +
       (kv T 17 21 S G * kv T 17 21 S h * kv T 17 21 S (thl pz R3) - kv T 17 21 S R3 *
          (kv T 17 21 S (thl pz G) * kv T 17 21 S h + kv T 17 21 S G * kv T 17 21 S (thl pz h)))) = 0) :
    single 0 D * toL H * toL h ^ 2 =
      (toL G * toL h * th px (toL R1) - toL R1 * th px (toL G * toL h)) +
      (toL G * toL h * th py (toL R2) - toL R2 * th py (toL G * toL h)) +
      (toL G * toL h * th pz (toL R3) - toL R3 * th pz (toL G * toL h)) := by
  simp only [Bool.and_eq_true] at hbox hpos
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bH, bh⟩, bG⟩, bGx⟩, bGy⟩, bGz⟩, bhx⟩, bhy⟩, bhz⟩, b1⟩, b2⟩, b3⟩, bt1⟩, bt2⟩, bt3⟩ := hbox
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pH, ph⟩, pG⟩, pGx⟩, pGy⟩, pGz⟩, phx⟩, phy⟩, phz⟩, p1⟩, p2⟩, p3⟩, pt1⟩, pt2⟩, pt3⟩ := hpos
  rw [th_mul, th_mul, th_mul, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL]
  rw [← sub_eq_zero]
  set P : L ℤ := single 0 D * toL H * toL h ^ 2 -
      (term (toL G) (toL h) (toL R1) (toL (thl px R1)) (toL (thl px G)) (toL (thl px h)) +
       term (toL G) (toL h) (toL R2) (toL (thl py R2)) (toL (thl py G)) (toL (thl py h)) +
       term (toL G) (toL h) (toL R3) (toL (thl pz R3)) (toL (thl pz G)) (toL (thl pz h))) with hP
  have hPeq : single 0 D * toL H * toL h ^ 2 -
      ((toL G * toL h * toL (thl px R1) - toL R1 * (toL (thl px G) * toL h + toL G * toL (thl px h))) +
       (toL G * toL h * toL (thl py R2) - toL R2 * (toL (thl py G) * toL h + toL G * toL (thl py h))) +
       (toL G * toL h * toL (thl pz R3) - toL R3 * (toL (thl pz G) * toL h + toL G * toL (thl pz h)))) = P := by
    rw [hP]; simp only [term]
  rw [hPeq]
  -- box of P
  have BT : ∀ (lR : List (V × ℤ)) (lt lg lh' : List (V × ℤ)), inBox (-1,-1,-1) (7,9,1) lR = true →
      inBox (-1,-1,-1) (7,9,1) lt = true → inBox (-1,-1,-1) (1,1,1) lg = true →
      inBox (0,0,0) (6,8,0) lh' = true →
      Box (-2,-2,-2) (14,18,2) (term (toL G) (toL h) (toL lR) (toL lt) (toL lg) (toL lh')) := by
    intro lR lt lg lh' hR ht hg hh'
    unfold term
    have a1 := ((Box.toL (R := ℤ) G bG).mul (Box.toL h bh)).mul (Box.toL lt ht)
    have a2 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL lg hg).mul (Box.toL h bh))
    have a3 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL G bG).mul (Box.toL lh' hh'))
    apply Box.sub
    · exact a1.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [mul_add]
      apply Box.add
      · exact a2.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact a3.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have BP : Box (-2,-2,-2) (14,18,2) P := by
    have bD : Box (0 : V) 0 (single (0 : V) D : L ℤ) := Box.single _ _ (by simp)
    have a0 := (bD.mul (Box.toL H bH)).mul ((Box.toL (R := ℤ) h bh).mul (Box.toL h bh))
    rw [hP, sq]
    refine Box.sub ?_ (((BT R1 _ _ _ b1 bt1 bGx bhx).add (BT R2 _ _ _ b2 bt2 bGy bhy)).add
      (BT R3 _ _ _ b3 bt3 bGz bhz))
    exact a0.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- coefficient bound
  have hl1 : l1 P ≤ |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h)))) := by
    rw [hP]
    refine (l1_sub _ _).trans (add_le_add ?_ ?_)
    · rw [sq, ← mul_assoc]
      refine (l1_mul _ _).trans ?_
      have hh0 := l1_nonneg (toL (R := ℤ) h)
      have e1 := l1_mul3 (single 0 D) (toL H) (toL h) (le_of_eq (l1_single 0 D)) (l1_toL H) (l1_toL h)
      have e0 : 0 ≤ |D| * labs H * labs h := le_trans (l1_nonneg _) e1
      exact mul_le_mul e1 (l1_toL h) hh0 e0
    · refine (l1_add _ _).trans (add_le_add ((l1_add _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        exact l1_term _ _ _ _ _ _ (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _)
  apply eq_zero_of_ev T hT 17 21 P
  · intro a ha b hb hab
    have h1 := BP a ha
    have h2 := BP b hb
    simp only [kexp] at hab
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1', b2', b3'⟩ := b
    simp only at h1 h2 hab
    have : a3 = b3' := by omega
    have : a2 = b2' := by omega
    have : a1 = b1' := by omega
    subst_vars; rfl
  · intro m
    exact lt_of_le_of_lt ((abs_coeff_le P m).trans hl1) hbd
  · -- the Kronecker value
    have e := fun (l : List (V × ℤ)) (hl : kpos 17 21 S l = true) => ev_toL T hT 17 21 S l hl
    have eD : ev T hT 17 21 (single 0 D) = D := by rw [ev_single]; simp [kexp]
    have hTS : ((T : ℚ) ^ S) ≠ 0 := zpow_ne_zero _ hT
    have hmain : ev T hT 17 21 P * ((T : ℚ) ^ S * (T : ℚ) ^ S * (T : ℚ) ^ S) =
        ((D * kv T 17 21 S H * kv T 17 21 S h * kv T 17 21 S h -
      ((kv T 17 21 S G * kv T 17 21 S h * kv T 17 21 S (thl px R1) - kv T 17 21 S R1 *
          (kv T 17 21 S (thl px G) * kv T 17 21 S h + kv T 17 21 S G * kv T 17 21 S (thl px h))) +
       (kv T 17 21 S G * kv T 17 21 S h * kv T 17 21 S (thl py R2) - kv T 17 21 S R2 *
          (kv T 17 21 S (thl py G) * kv T 17 21 S h + kv T 17 21 S G * kv T 17 21 S (thl py h))) +
       (kv T 17 21 S G * kv T 17 21 S h * kv T 17 21 S (thl pz R3) - kv T 17 21 S R3 *
          (kv T 17 21 S (thl pz G) * kv T 17 21 S h + kv T 17 21 S G * kv T 17 21 S (thl pz h)))) : ℤ) : ℚ) := by
      rw [hP]
      simp only [term, map_sub, map_add, map_mul, map_pow, eD]
      push_cast
      rw [← e H pH, ← e h ph, ← e G pG, ← e R1 p1, ← e R2 p2, ← e R3 p3, ← e _ pGx, ← e _ pGy, ← e _ pGz,
        ← e _ phx, ← e _ phy, ← e _ phz, ← e _ pt1, ← e _ pt2, ← e _ pt3]
      ring
    rw [hk, Int.cast_zero] at hmain
    exact (mul_eq_zero.mp hmain).resolve_right (mul_ne_zero (mul_ne_zero hTS hTS) hTS)

end A329073B

-- ===== BLists =====
/-! Small fixed lists: the three factors of Λ, `G = Λ - 6`, `H = 13 G + 240`; list decoding. -/

namespace A329073B
open AddMonoidAlgebra

def lA : List (V × ℤ) := [((1,0,0),1),((0,0,0),-4),((-1,0,0),1)]
def lB : List (V × ℤ) := [((0,1,0),1),((0,0,0),-1),((0,-1,0),-1)]
def lC : List (V × ℤ) := [((0,0,1),1),((0,0,0),-1),((0,0,-1),-1)]
/-- `G = Λ - 6`. -/
def lG : List (V × ℤ) := lmul (lmul lA lB) lC ++ [((0,0,0),-6)]
/-- `H = 13 G + 240`. -/
def lH : List (V × ℤ) := lmul [((0,0,0),13)] lG ++ [((0,0,0),240)]

/-- One entry: bits 0..14 exponent (x+10) + 32 (y+10) + 1024 (z+10), then the zigzag coefficient. -/
def decE (e : ℕ) : V × ℤ :=
  ((((e % 32 : ℕ) : ℤ) - 10, (((e / 32) % 32 : ℕ) : ℤ) - 10, (((e / 1024) % 32 : ℕ) : ℤ) - 10),
    if (e / 32768) % 2 = 0 then (((e / 32768) / 2 : ℕ) : ℤ) else -((((e / 32768) / 2 : ℕ) : ℤ) + 1))

/-- `k` entries of `w` bits each, lowest first. -/
def dec (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE (N % 2 ^ w) :: dec w k (N / 2 ^ w)

end A329073B

-- ===== BLam =====
/-! `CT(Λ^k) = (-1)^k U_k` for `Λ = (x - 4 + 1/x)(y - 1 - 1/y)(z - 1 - 1/z)`. -/

namespace A329073B
open AddMonoidAlgebra Polynomial

lemma coeff0_mul {R : Type*} [CommRing R] (f g : L R)
    (h : ∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support, a + b = 0 → a = 0) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single 0]
  · rw [Finsupp.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hb
      simp [hb]
  · intro a ha ha0
    apply Finset.sum_eq_zero
    intro b hb
    dsimp only
    rw [if_neg]
    intro hab
    exact ha0 (h a (Finsupp.mem_support_iff.mpr ha) b hb hab)
  · intro h0
    simp [h0]

lemma Box.one {R : Type*} [CommRing R] : Box 0 0 (1 : L R) := by
  intro m hm
  rw [one_def, coeff_single] at hm
  have := Finsupp.support_single_subset hm
  rw [Finset.mem_singleton] at this
  subst this
  simp

lemma Box.pow {R : Type*} [CommRing R] {a b : V} {f : L R} (h : Box a b f) (k : ℕ) :
    Box (k • a) (k • b) (f ^ k) := by
  induction k with
  | zero => simpa using Box.one
  | succ k ih =>
    rw [pow_succ, succ_nsmul, succ_nsmul]
    exact ih.mul h

/-- `X ↦ -single v 1`. -/
noncomputable def ιv (v : V) : ℤ[X] →+* L ℤ :=
  Polynomial.eval₂RingHom (Int.castRingHom (L ℤ)) (single v (-1))

lemma ιv_coeff (v : V) (hv : ∀ i j : ℕ, i • v = j • v → i = j) (p : ℤ[X]) (k : ℕ) :
    (ιv v p).coeff (k • v) = (-1) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]; ring
  | monomial n a =>
    rw [ιv, Polynomial.coe_eval₂RingHom, eval₂_monomial, single_pow, eq_intCast, intCast_def,
      single_mul_single, zero_add, coeff_sgl, Polynomial.coeff_monomial]
    by_cases hn : n = k
    · subst hn; rw [if_pos rfl, if_pos rfl, Int.cast_id]; ring
    · rw [if_neg (fun h => hn (hv _ _ h)), if_neg hn]; simp

lemma lA_eq : toL lA * single (1,0,0) 1 = ιv (1,0,0) (X ^ 2 + C 4 * X + C 1) := by
  have e1 : (toL lA : L ℤ) * single (1,0,0) 1 = single (2,0,0) 1 + (single (1,0,0) (-4) + single (0,0,0) 1) := by
    simp only [lA, toL_cons, toL_nil, add_zero, add_mul, single_mul_single]
    rfl
  have e2 : ιv (1,0,0) (X ^ 2 + C 4 * X + C 1) = single (2,0,0) 1 + (single (1,0,0) (-4) + single (0,0,0) 1) := by
    rw [ιv, Polynomial.coe_eval₂RingHom]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [eq_intCast, intCast_def, single_pow, single_mul_single]
    rw [add_assoc]
    rfl
  rw [e1, e2]

lemma lB_eq : toL lB * single (0,1,0) 1 = ιv (0,1,0) (X ^ 2 + C 1 * X + C (-1)) := by
  have e1 : (toL lB : L ℤ) * single (0,1,0) 1 = single (0,2,0) 1 + (single (0,1,0) (-1) + single (0,0,0) (-1)) := by
    simp only [lB, toL_cons, toL_nil, add_zero, add_mul, single_mul_single]
    rfl
  have e2 : ιv (0,1,0) (X ^ 2 + C 1 * X + C (-1)) = single (0,2,0) 1 + (single (0,1,0) (-1) + single (0,0,0) (-1)) := by
    rw [ιv, Polynomial.coe_eval₂RingHom]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [eq_intCast, intCast_def, single_pow, single_mul_single]
    rw [add_assoc]
    rfl
  rw [e1, e2]

lemma lC_eq : toL lC * single (0,0,1) 1 = ιv (0,0,1) (X ^ 2 + C 1 * X + C (-1)) := by
  have e1 : (toL lC : L ℤ) * single (0,0,1) 1 = single (0,0,2) 1 + (single (0,0,1) (-1) + single (0,0,0) (-1)) := by
    simp only [lC, toL_cons, toL_nil, add_zero, add_mul, single_mul_single]
    rfl
  have e2 : ιv (0,0,1) (X ^ 2 + C 1 * X + C (-1)) = single (0,0,2) 1 + (single (0,0,1) (-1) + single (0,0,0) (-1)) := by
    rw [ιv, Polynomial.coe_eval₂RingHom]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [eq_intCast, intCast_def, single_pow, single_mul_single]
    rw [add_assoc]
    rfl
  rw [e1, e2]

lemma ct_axis (f : L ℤ) (v : V) (p : ℤ[X]) (hv : ∀ i j : ℕ, i • v = j • v → i = j)
    (h : f * single v 1 = ιv v p) (k : ℕ) : (f ^ k).coeff 0 = (-1) ^ k * (p ^ k).coeff k := by
  have h2 : f ^ k * single (k • v) 1 = ιv v (p ^ k) := by
    rw [map_pow, ← h, mul_pow, single_pow, one_pow]
  have h3 := congrArg (fun F => F.coeff (k • v)) h2
  rw [coeff_mul_single_apply, ιv_coeff v hv] at h3
  simpa using h3

lemma ctA (k : ℕ) : ((toL lA : L ℤ) ^ k).coeff 0 = (-1) ^ k * OMA.S_oeis_a329073.T k 4 1 :=
  ct_axis _ _ _ (fun i j h => by simpa using congrArg Prod.fst h) lA_eq k

lemma ctB (k : ℕ) : ((toL lB : L ℤ) ^ k).coeff 0 = (-1) ^ k * OMA.S_oeis_a329073.T k 1 (-1) :=
  ct_axis _ _ _ (fun i j h => by simpa using congrArg (fun m => m.2.1) h) lB_eq k

lemma ctC (k : ℕ) : ((toL lC : L ℤ) ^ k).coeff 0 = (-1) ^ k * OMA.S_oeis_a329073.T k 1 (-1) :=
  ct_axis _ _ _ (fun i j h => by simpa using congrArg (fun m => m.2.2) h) lC_eq k

/-- `Λ`. -/
noncomputable def Lam : L ℤ := toL lA * toL lB * toL lC

theorem ct_Lam (k : ℕ) : (Lam ^ k).coeff 0 = (-1) ^ k * OMA.S_oeis_a329073.U k := by
  have bA : Box (k • ((-1,0,0) : V)) (k • ((1,0,0) : V)) ((toL lA : L ℤ) ^ k) :=
    (Box.toL (R := ℤ) (a := (-1,0,0)) (b := (1,0,0)) lA (by decide)).pow k
  have bB : Box (k • ((0,-1,0) : V)) (k • ((0,1,0) : V)) ((toL lB : L ℤ) ^ k) :=
    (Box.toL (R := ℤ) (a := (0,-1,0)) (b := (0,1,0)) lB (by decide)).pow k
  have bC : Box (k • ((0,0,-1) : V)) (k • ((0,0,1) : V)) ((toL lC : L ℤ) ^ k) :=
    (Box.toL (R := ℤ) (a := (0,0,-1)) (b := (0,0,1)) lC (by decide)).pow k
  have bBC := bB.mul bC
  have s1 : ((toL lB : L ℤ) ^ k * (toL lC : L ℤ) ^ k).coeff 0 =
      ((toL lB : L ℤ) ^ k).coeff 0 * ((toL lC : L ℤ) ^ k).coeff 0 := by
    apply coeff0_mul
    intro a ha b hb hab
    have h1 := bB a ha
    have h2 := bC b hb
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    simp only [Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one, mul_neg, Prod.mk_add_mk, Prod.mk_eq_zero,
      Prod.mk.injEq] at h1 h2 hab ⊢
    omega
  have s2 : ((toL lA : L ℤ) ^ k * ((toL lB : L ℤ) ^ k * (toL lC : L ℤ) ^ k)).coeff 0 =
      ((toL lA : L ℤ) ^ k).coeff 0 * ((toL lB : L ℤ) ^ k * (toL lC : L ℤ) ^ k).coeff 0 := by
    apply coeff0_mul
    intro a ha b hb hab
    have h1 := bA a ha
    have h2 := bBC b hb
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    simp only [Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one, mul_neg, Prod.mk_add_mk, Prod.mk_eq_zero,
      Prod.mk.injEq, Prod.fst_add, Prod.snd_add, zero_add, add_zero] at h1 h2 hab ⊢
    omega
  rw [Lam, mul_pow, mul_pow, mul_assoc, s2, s1, ctA, ctB, ctC, OMA.S_oeis_a329073.U]
  have hk : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((-1 : ℤ) ^ k * OMA.S_oeis_a329073.T k 4 1 * OMA.S_oeis_a329073.T k 1 (-1) ^ 2) * hk

end A329073B

-- ===== BFinal =====
/-! Assembly: the certificate over `ZMod (p^s)`, the binomial reduction of `B(n)` to `CT(G^(j-2) H)`. -/

namespace A329073B
open AddMonoidAlgebra Polynomial Finset

lemma map_th {R : Type*} [CommRing R] (φ : V →+ ℤ) (f : L ℤ) :
    mapRingHom V (Int.castRingHom R) (th φ f) = th φ (mapRingHom V (Int.castRingHom R) f) := by
  apply ext'; intro m
  simp [th_coeff]

/-- The certificate argument for given data, over any ring where `10` and `D` are units. -/
theorem cert_R {R : Type*} [CommRing R] (cD : ℤ) (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [((6,8,0),1)] (((0,0,0),10) :: lr))
    (hrw : (lr.all (fun t => decide (t.1.1 + t.1.2.1 ≤ -1))) = true)
    (hbox : (inBox (-1,-1,-1) (7,9,1) lR1 && inBox (-1,-1,-1) (7,9,1) lR2 &&
      inBox (-1,-1,-1) (7,9,1) lR3 && inBox (-1,-1,-1) (1,1,1) lG && inBox (-1,-1,-1) (1,1,1) lH) = true)
    (ci Di : R) (hc : (10 : R) * ci = 1) (hD : (cD : R) * Di = 1) (n : ℕ) :
    ∃ X : R, ct ((toL lG : L R) ^ n * toL lH) = ((n+2 : ℕ) : R) * X := by
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, bG⟩, bH⟩ := hbox
  have hm := congrArg (mapRingHom V (Int.castRingHom R)) hid
  simp only [map_add, map_sub, map_mul, map_pow, map_th, map_toL, mapRingHom_single, eq_intCast] at hm
  have hDi : single (0 : V) Di * single 0 (cD : R) = 1 := by
    rw [single_mul_single, add_zero, mul_comm, hD, one_def]
  have ths : ∀ (φ : V →+ ℤ) (f : L R), th φ (single 0 Di * f) = single 0 Di * th φ f :=
    fun φ f => th_smul_int φ Di f
  have sR : ∀ l : List (V × ℤ), inBox (-1,-1,-1) (7,9,1) l = true → WtB wxy 16 (single 0 Di * toL l : L R) :=
    fun l hl => ((WtB.single (φ := wxy) (A := 0) 0 Di (by simp)).mul (Box.toL (R := R) l hl).wxy).mono
      (by norm_num)
  apply cert_main (toL lG) (toL lH) (toL lh) (toL lr) (single 0 Di * toL lR1) (single 0 Di * toL lR2)
    (single 0 Di * toL lR3) 10 ci 6 8 16
  · rw [ths, ths, ths]
    linear_combination (single (0 : V) Di) * hm - (toL lH * toL lh ^ 2) * hDi
  · rw [hlh, toL_lmul, toL_cons, toL_cons, toL_nil, add_zero]
    simp
    rfl
  · norm_num
  · exact hc
  · exact WtB.wxy_of_all lr (-1) hrw
  · exact ((Box.toL (R := R) lG bG).wxy).mono (by norm_num)
  · exact ((Box.toL (R := R) lH bH).wxy).mono (by norm_num)
  · exact sR lR1 b1
  · exact sR lR2 b2
  · exact sR lR3 b3
  · norm_num

lemma coprime_smooth (p a b c : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) p := by
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega

/-- The certificate gives `p^s ∣ CT(G^n H)` whenever `p^s ∣ n + 2`, for all primes `p ≥ 7`. -/
theorem ctdiv_of (cD : ℤ) (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [((6,8,0),1)] (((0,0,0),10) :: lr))
    (hrw : (lr.all (fun t => decide (t.1.1 + t.1.2.1 ≤ -1))) = true)
    (hbox : (inBox (-1,-1,-1) (7,9,1) lR1 && inBox (-1,-1,-1) (7,9,1) lR2 &&
      inBox (-1,-1,-1) (7,9,1) lR3 && inBox (-1,-1,-1) (1,1,1) lG && inBox (-1,-1,-1) (1,1,1) lH) = true)
    (hcD : cD = 2 ^ 6 * 3 ^ 6 * 5 ^ 2)
    (p s n : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hdvd : p ^ s ∣ n + 2) :
    (p : ℤ) ^ s ∣ ct (toL lG ^ n * toL lH : L ℤ) := by
  have c10 : Nat.Coprime 10 (p ^ s) := by
    have := (coprime_smooth p 1 0 1 hp h7).pow_right s
    simpa using this
  have cDc : Nat.Coprime (2 ^ 6 * 3 ^ 6 * 5 ^ 2) (p ^ s) := (coprime_smooth p 6 6 2 hp h7).pow_right s
  have hc : ((10 : ℕ) : ZMod (p ^ s)) * ((10 : ℕ) : ZMod (p ^ s))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 10 c10
  have hD : (((2 ^ 6 * 3 ^ 6 * 5 ^ 2 : ℕ)) : ZMod (p ^ s)) * ((2 ^ 6 * 3 ^ 6 * 5 ^ 2 : ℕ) : ZMod (p ^ s))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ cDc
  have hD' : ((cD : ℤ) : ZMod (p ^ s)) * ((2 ^ 6 * 3 ^ 6 * 5 ^ 2 : ℕ) : ZMod (p ^ s))⁻¹ = 1 := by
    rw [hcD]; push_cast at hD ⊢; exact hD
  have hc' : (10 : ZMod (p ^ s)) * ((10 : ℕ) : ZMod (p ^ s))⁻¹ = 1 := by
    have := hc; push_cast at this ⊢; exact this
  obtain ⟨X, hX⟩ := cert_R cD lh lr lR1 lR2 lR3 hid hlh hrw hbox _ _ hc' hD' n
  have hz : ((n + 2 : ℕ) : ZMod (p ^ s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hct : ct ((toL lG : L (ZMod (p ^ s))) ^ n * toL lH) =
      ((ct (toL lG ^ n * toL lH : L ℤ) : ℤ) : ZMod (p ^ s)) := by
    rw [← map_toL (Int.castRingHom (ZMod (p ^ s))) lG, ← map_toL (Int.castRingHom (ZMod (p ^ s))) lH,
      ← map_pow, ← map_mul, ct_apply, ct_apply, coeff_mapRingHom]
    rfl
  rw [hct, hz, zero_mul] at hX
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mp hX
  exact_mod_cast this

/-! ## The binomial reduction -/

noncomputable def Sp (n : ℕ) : ℤ[X] := ∑ k ∈ range n, (X + C 6) ^ k * C 6 ^ (n - 1 - k)

noncomputable def Qp (n : ℕ) : ℤ[X] := ∑ i ∈ range n, C ((n.choose (i+1) : ℤ) * 6 ^ (n - 1 - i)) * X ^ i

noncomputable def Fp (n : ℕ) : ℤ[X] := ∑ k ∈ range n, C ((40 * (k : ℤ) + 27) * 6 ^ (n - 1 - k)) * (X + C 6) ^ k

lemma Sp_eq_Qp (n : ℕ) : Sp n = Qp n := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  have h1 : X * Sp n = (X + C 6) ^ n - C 6 ^ n := by
    have := geom_sum₂_mul (X + C 6 : ℤ[X]) (C 6) n
    rw [add_sub_cancel_right] at this
    rw [Sp, mul_comm X, this]
  have h2 : X * Qp n = (X + C 6) ^ n - C 6 ^ n := by
    rw [add_pow, Finset.sum_range_succ', Qp, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n - (i + 1) = n - 1 - i by omega]
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [h1, h2]

lemma Fp_eq (n : ℕ) : Fp n = 40 * (X + C 6) * derivative (Sp n) + 27 * Sp n := by
  rw [Fp, Sp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_mul, ← C_pow, derivative_C, mul_zero, add_zero, derivative_X_add_C_pow]
  have hk : (X + C 6) * (C (k : ℤ) * (X + C 6) ^ (k - 1)) = C (k : ℤ) * (X + C (6 : ℤ)) ^ k := by
    rcases k with _ | k
    · simp
    · rw [show k + 1 - 1 = k by omega, pow_succ]; ring
  rw [show C ((40 * (k : ℤ) + 27) * 6 ^ (n - 1 - k)) = (40 * C (k : ℤ) + 27) * C ((6 : ℤ) ^ (n - 1 - k)) by
    simp only [map_mul, map_add, map_ofNat]]
  linear_combination (-40 * C ((6 : ℤ) ^ (n - 1 - k))) * hk

lemma Fp_formula (n : ℕ) : Fp n = ∑ i ∈ range n, C ((n.choose (i+1) : ℤ) * 6 ^ (n - 1 - i)) *
    (C (40 * (i : ℤ) + 27) * X ^ i + C (240 * (i : ℤ)) * X ^ (i - 1)) := by
  rw [Fp_eq, Sp_eq_Qp, Qp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul, derivative_X_pow]
  have hk : X * (C (i : ℤ) * X ^ (i - 1)) = C (i : ℤ) * (X : ℤ[X]) ^ i := by
    rcases i with _ | i
    · simp
    · rw [show i + 1 - 1 = i by omega, pow_succ]; ring
  rw [show C (40 * (i : ℤ) + 27) = 40 * C (i : ℤ) + 27 by simp only [map_mul, map_add, map_ofNat],
    show C (240 * (i : ℤ)) = 240 * C (i : ℤ) by simp only [map_mul, map_ofNat],
    show (C 6 : ℤ[X]) = 6 by simp only [map_ofNat]]
  linear_combination (40 * C ((n.choose (i+1) : ℤ) * 6 ^ (n - 1 - i))) * hk

/-- `ψ(f) = CT(f(G))`. -/
noncomputable def ψ (f : ℤ[X]) : ℤ := ct (aeval (toL lG : L ℤ) f)

lemma ct_intCast_mul (a : ℤ) (f : L ℤ) : ct ((a : L ℤ) * f) = a * ct f := by
  rw [ct_apply, ct_apply, intCast_def, coeff_single_mul_apply]
  simp

lemma ψ_C_mul (a : ℤ) (f : ℤ[X]) : ψ (C a * f) = a * ψ f := by
  rw [ψ, ψ, map_mul, aeval_C, eq_intCast, ct_intCast_mul]

lemma ψ_sum (s : Finset ℕ) (f : ℕ → ℤ[X]) : ψ (∑ i ∈ s, f i) = ∑ i ∈ s, ψ (f i) := by
  rw [ψ, map_sum, map_sum]; rfl

lemma ψ_add (f g : ℤ[X]) : ψ (f + g) = ψ f + ψ g := by
  rw [ψ, ψ, ψ, map_add, map_add]

lemma G_add_six : (toL lG : L ℤ) + 6 = Lam := by
  rw [lG, toL_append, toL_lmul, toL_lmul, toL_cons, toL_nil, Lam, ofNat_def]
  simp only [Prod.mk_zero_zero, add_zero, Int.cast_id]
  rw [add_assoc, ← single_add]
  norm_num

lemma H_eq : (toL lH : L ℤ) = ((13 : ℤ) : L ℤ) * toL lG + ((240 : ℤ) : L ℤ) := by
  rw [lH, toL_append, toL_lmul, toL_cons, toL_cons, toL_nil, intCast_def, intCast_def]
  simp only [Prod.mk_zero_zero, add_zero, Int.cast_id]

lemma ψ_Lam (k : ℕ) : ψ ((X + C 6) ^ k) = (-1) ^ k * OMA.S_oeis_a329073.U k := by
  rw [ψ, map_pow, map_add, aeval_X, aeval_C, eq_intCast, Int.cast_ofNat, G_add_six,
    ct_apply, ct_Lam]

/-- Divisibility of one term `C(n, j) (j A - B)`, `j = i + 1`. -/
lemma term_dvd (p r n i : ℕ) (hp : p.Prime) (hn : p ^ r ∣ n) (hi : i < n) (A B : ℤ)
    (hB : ∀ s : ℕ, p ^ s ∣ i + 1 → (p : ℤ) ^ s ∣ B) :
    (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * A - B) := by
  obtain ⟨e, t, hpt, hjt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i + 1) (by omega) p hp.ne_one
  -- (i+1) * C(n, i+1) = n * C(n-1, i)
  have hjn : (i + 1) * n.choose (i+1) = n * (n - 1).choose i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, Nat.add_one_mul_choose_eq m i]
    ring
  have h1 : p ^ r ∣ (i + 1) * n.choose (i+1) := by rw [hjn]; exact Dvd.dvd.mul_right hn _
  have h2 : p ^ r ∣ p ^ e * n.choose (i+1) := by
    have hc : Nat.Coprime (p ^ r) t := Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt)
    have h3 : p ^ r ∣ (p ^ e * n.choose (i+1)) * t := by
      have : (p ^ e * n.choose (i+1)) * t = (p ^ e * t) * n.choose (i+1) := by ring
      rw [this, ← hjt]; exact h1
    exact (Nat.Coprime.dvd_mul_right hc).mp h3
  have hBe := hB e (by rw [hjt]; exact Dvd.intro _ rfl)
  have h1' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * (i + 1 : ℕ) := by
    have := Int.natCast_dvd_natCast.mpr h1
    push_cast at this ⊢
    rw [mul_comm]; exact this
  have h2' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * B := by
    have := Int.natCast_dvd_natCast.mpr h2
    push_cast at this
    obtain ⟨q, hq⟩ := hBe
    rw [hq, show (n.choose (i+1) : ℤ) * ((p : ℤ) ^ e * q) = ((p : ℤ) ^ e * (n.choose (i+1) : ℤ)) * q by ring]
    exact Dvd.dvd.mul_right this q
  rw [mul_sub, show (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * A) = (n.choose (i+1) : ℤ) * (i + 1 : ℕ) * A by ring]
  exact dvd_sub (Dvd.dvd.mul_right h1' A) h2'

theorem h2_of_ctdiv (hct : ∀ p s n : ℕ, p.Prime → 7 ≤ p → p ^ s ∣ n + 2 →
      (p : ℤ) ^ s ∣ ct (toL lG ^ n * toL lH : L ℤ)) :
    ∀ n p r : ℕ, p.Prime → 7 ≤ p → p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
      (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * OMA.S_oeis_a329073.U k := by
  intro n p r hp h7 hn
  -- the sum is ± ψ(Fp n)
  have hsum : ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * OMA.S_oeis_a329073.U k =
      (-1) ^ (n - 1) * ψ (Fp n) := by
    rw [Fp, ψ_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [ψ_C_mul, ψ_Lam]
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + k := ⟨n - 1 - k, by omega⟩
    rw [hm, show m + k - k = m by omega]
    have e1 : (-6 : ℤ) ^ m = (-1) ^ m * 6 ^ m := by rw [neg_pow]
    have e2 : (-1 : ℤ) ^ (m + k) = (-1) ^ m * (-1) ^ k := pow_add _ _ _
    have hk2 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination ((40 * (k : ℤ) + 27) * OMA.S_oeis_a329073.U k) * e1
      - ((40 * (k : ℤ) + 27) * 6 ^ m * (-1) ^ k * OMA.S_oeis_a329073.U k) * e2
      - ((40 * (k : ℤ) + 27) * OMA.S_oeis_a329073.U k * (-1) ^ m * 6 ^ m) * hk2
  rw [hsum]
  apply Dvd.dvd.mul_left
  rw [Fp_formula, ψ_sum]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [ψ_C_mul, ψ_add, ψ_C_mul, ψ_C_mul]
  have hcm : ∀ m, ψ (X ^ m) = ct ((toL lG : L ℤ) ^ m) := fun m => by rw [ψ, map_pow, aeval_X]
  rcases i with _ | i
  · -- j = 1: the term is n 6^(n-1) 27 CT(1)
    have h0 : (p : ℤ) ^ r ∣ (n : ℤ) := by exact_mod_cast hn
    rw [Nat.zero_add, Nat.choose_one_right]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h0 _) _
  · -- j = i + 2
    have hB : ∀ s : ℕ, p ^ s ∣ (i + 1) + 1 → (p : ℤ) ^ s ∣ 13 * ψ (X ^ (i+1)) + 240 * ψ (X ^ i) := by
      intro s hs
      have h := hct p s i hp h7 hs
      have e : (toL lG : L ℤ) ^ i * toL lH = ((13 : ℤ) : L ℤ) * toL lG ^ (i+1) + ((240 : ℤ) : L ℤ) * toL lG ^ i := by
        rw [H_eq]; ring
      rw [e, map_add, ct_intCast_mul, ct_intCast_mul] at h
      rw [hcm, hcm]; exact h
    have := term_dvd p r n (i+1) hp hn hi' (40 * ψ (X ^ (i+1)) + 240 * ψ (X ^ i))
      (13 * ψ (X ^ (i+1)) + 240 * ψ (X ^ i)) hB
    rw [show i + 1 - 1 = i by omega]
    convert Dvd.dvd.mul_right (Dvd.dvd.mul_left this ((6 : ℤ) ^ (n - 1 - (i+1)))) 1 using 1
    push_cast
    ring

end A329073B

-- ===== BData =====
/-! Certificate data for b(n) (generated by gen/gen_data.py from gen/certQ_C.json), encoded as
natural numbers (`dec`, 270 bits per entry). `lr`: the pole factor h = 10·N·N̄·Ip·Im·Ip'·Im' divided by
its corner monomial x^6 y^8, without the corner coefficient 10. `lR1, lR2, lR3`: the certificate, scaled
by 10·D, D = 2^6 3^6 5^2. -/

namespace A329073B

def cD : ℤ := 1166400

def lr : List (V × ℤ) := dec 270 62 1144158227508975673394876019690224732418064414985349115941898372294324682248417157319441958656739009871086941893609937348618574343947877980982574803883425585892269489531618524922172028853360147885436904418860734253210868002847249091547859950923361623672602147759834364679088002316236810786073191602877529657274387840007457336704177657344832527646500750705664103691401972472660220205294113643999443258009562415737976767411301026940457196414510463794887290112569260975158887123992499942250127331661536710436323046387380663708264910159068717234559721155969679125185114884823205578575704142938470469502520861748530706291929934947276518736005937918122910330861906169955005917425122901507793025662168159589476841195097251445165035098843134280758917388275640759840122540888349032444967720041785823903158961916425040104140521049637168076699308864710252038260758885501379904504345020176381540538107064477100176824141912734213504268907353400021266037213694694277143733350938802525182595773578256465858087651506057044025837345726663434838792657862006045180164247589867556721098537565661373974160406294948103095250324374508571847573275275122396235606603744309514702544396240673034353653051760091630013292155602727717268195419052885238081324732464518006555025115321190469488419732801594219660616209548763747292748125670134270976555339290901972888053908435538946410853195440142416008799474052643336161124564175687956016856623612641367918825535710241355310067337594084618388530718352872217298601359538838178098271240337362172977840860429133203136185108066622738441896811691312193673362765833352149308119142976578620147014709353860282197374409656376585393513781364249229087163485288639285604490138544286462301244363587666245766751862011984405469586988031708625094934874291579960175929186368261460048913615566519962827037802274463715251325717045643650749692672628983357506881788638359356426196148520647874544929264739329209323154335308543130472605821507850712096797104133722529525540754159673854892791564325611297236860655222577320433761682080059546846017971389231515021388883350853135491971786857016081638781131573372942854738785715898054762796311064994687133314662966477268510072673123375726035560440767089539800188209953077124256780779784429609198457112381405229971798466686732288390102215242261091383902771239692677805382046822562111325658540353559023424986815478001102926791891516358448425967770224884116907075778668022289801304344027369213755059289641921830112432554675527775497836894164064909789978846851764380822121408065350887629859261162318599994262302407625292760182563417088403868488744411214033538051783100023053374236382086979695622938502257250416349549599582521678330869709355116099303777139308804410702537811492519480651938194851662219488675340626087809126920274322023305425234773195878603476868072810007073782311838430354334840800733879718172876834099033423874507839097924241830167288689409002119311572971554120086054319298153050511971040355369651000115855010246147633090243785992878628989662884058093820855012022174450646053016561400355531325967260561229178224781530842122661294307592106290070296210453285310507518971207637011241000724290058650404691653665981325913276946010230807231200707217126008596615962561825943460241680882615235741889169423797712753410243987927499979061198207181434574746422142899509947795846930320925903961961559087010434185112420060734050957083044053372240604678375064678130823093317291242263091734228226421050876143013463084205307842739134895526068543253257840262899940583247799017695337276376458032521829597403366204184037322439758665202504486083551288150406620279952028086633652152435928114086899964656387746051796726047213667199998245774702892886517978201381910147215414848564198866899705522667512224269938628026579987386578566401375534439746375707445364023712054938505904386000754309436197527905411440531911517220117446664850534579843876655479712780851355267234511040786540844175295043029730811977303062479466799248800651280865900188058682572354318882289534665096952995281739293118904699436508240831534957510968738564529095425316206557738355117420392358765191223022871325648869188175895759532605956706869822576292822893684763880034217069349499669504337181060879322774126230479050905804981224045089029895668648766396999275254875230177503253287104494778513493095454926265561735396368178663171173496003445123389431610513356749507614598220008394040912120354406841536635879985770715838559252117226867843698150808818167583975680285728715524637843129192079517673380377533394185610501112965876016696627335408996506655086459584711219127583999493919775403456516405926931427389755483636117940224595119678977527727077039431370168794661140833729826426132768845374776929310452928331872359402214406188946306253720996621351787699003556965308029490154918840498223103832182259289711584322243179953033417160846288570332243415278049075643011565333520501601281551675589372328951268519538510667606249210089258271040144464887514766247274684085099680766765124

/-- `h = x^6 y^8 (10 + r)`. -/
def lh : List (V × ℤ) := lmul [((6,8,0),1)] (((0,0,0),10) :: lr)

def lR1 : List (V × ℤ) := dec 270 279 2318520992368908183581110180798559572319228797070725384776722391896372396224034043002818775463172972088959450370927265746313193712800651245069172304662437896958906068193426391053240787170075553962014231955538577490130535926698120297533197985211729421745463642790619320989587750651212480684491730390440322644688963295341505209373102242033139041187398669636909371525111147575774658035214334692119556564121339087947553066841445204004204105905034352998390550048620820898898355173094819528927524031920517313070840505614165015726386195067874051217290366518857236691088061065928555396352153315888834270866890944267251963854011137843370143829593391736550871320577789455497849112764724061642195759226550014845183556362989562557430179759352739930066318513572676316651171919516219750206811144988236882914356523545740730919105309919970701197072743816841624847679921637887165939184594540329296662697760910412462654326921087159846966358516705150629556869937425709673942697999008521811027768874739044252127054869090912747812519567898657874666741986712610950060712804334486473057736953908819458832432385555822988588257885488056619041896313835516125123187303654394137616521231781195871715461161474882369440819490943149192464359931311305731286535395078272383982908986413658151666717828226723728129057903022550431617689576737830271107649138995644648768478790079128227878951956349225510685453553887918179766548282845726610237518310156584311003509479891380027780196387249838538140997706119074747368020915196068870554779901733212228476458456910538304376910003937236284646959438597328888045807397709508205759035892436248268850032080460168641455114014940317031742973995111849506495752034947693250154008231793317570882142111149380086055950438918478299984113579866524783697761582031473994577648760180880354001667520653127392037478035840900306388518131154138648140897117092283297338948784163011036994842219258819004267927071381515093323591992855857652529820423512576100916924835736197290971142940970046899903899086763311370786398384744307181310960026789541369504289145162608580355660771845588552119628659671673022315396327783049037953395673527370345208513346134989471198306332893879407293985254643521347236086389175628442735898148911935672510351690537596574667525240460277769000873883326512741345761139888837215273564022740955179774050610215709009614710591535672062498426252373115036079568419802112488341123183442435824648961395506611886169166699505053358761112271950281922788070826134514678271270691512454283085640868631079418285407822748714486297173262028148960282207112985281127163102535686310626218472270457717628465085718375051611237991939848678297206346991461406725032634984559032158845930338612328972817161223753701447896141738379028087896933400763448523857481143349140376386762511503329466494132390981314702864195710829082613112310032369902268457325060832224408934464830496066066511698376334734861054392952625012256107260432516462592921716558540826295894194357744744006627681761318268550863319887196555135986464425323888523990293623221785799718702677310051423637561546881570929410245240779871778240247034737930458027945503741168951140642963834270568122750798865960604711376099397200779781496489109162689374509877337267412376149988002716712652153613222595030000528062916401167628117798138032925218845523262884513575225097841969178058894729623488716386906686789685748448061180491649013726012211228765832575761081777914359666741116592035093055806685466812689391451562407007610726559545074077302877366261318937646239482379585562887643932570990298352041265153683303362268067995781071347107319338897700800403567056691096373170137213644366900109357299477363225657488770984659047358868029645993012458763456795010454147669373445806141722890321511068071492717176820879932664499409570485260686934424447131768580791382037520373859680787113107517528806748175913053038912180048938931120242297834576734974112186709631564904439216287701161805728774201005457824379632535701766812449032697999016937195854572636398982317014261152357420123656322616982792496827391361660951914807308004926966258692821500869385101014364828799983659051664097832153946379522742861810870134448640892045538930296368573805766170949640973401122967119701179852210847869829392172936355543384507885667954141530044475454785164917752658329404173341036506323768861013340465562666856206865350735709413926731865659090626604841351739898831462874310818412049051237057431826831337513847252005881839785429098717477702796092671092093740172648652648663019572856902569525302823194487322205666104648693387671940688752206412889915772362948920606118217583713554437572134667328093961570127879784078376029095198376882535447597655228739640461283712471922708020828378311164937053573403375746674986338495661706347658165692985525833606554680372239933547819785580148738105185506984766960438536322653713758024410915436831285039718027892765583594597873994543214242209671782193231695596464207897677913976345865200765922427383397279900452465861656378897554512443801122983613232232361720703094337158936124934102693286307124358416949237046239793152100462441516517924521944533157431265749969334382213695700849017446019816993115182584934939282120882325477283560728981647232659349437730613817701116737674069992108332159491773761125334738630765484150931424828895197208382833153472861292169472953856454434627558178389337105452241007823377206619423788246394950656572814003457403917449137130004078623393782049022158516166425094231373785210927726938784352293512228911221273638272775575084559751910051741048064324791527853290887424857947813496191450387821590930425700910957522441438525468297184039152935058607991720248799394910556384292937477208048593431114550034627235585420761219247098127430705887782617978123178854460415948396230868717224666242129699428400222393535134759561326545985524336520147734994352267494462337051387448034924381531178560569636359357471995924889504346758341657202844565624441478525190767000336629639046804087757127215886342157150761689159821569149117264855024435353884617323456249117877638888194154276211161710793909561682437424269504044721687079503220332219766771784117549409031476372032830107380175754359253836543243206711611071196596946828372299425690640805279756934882328459964774983781866925028609685962954112099948584794208284930753010470929464606816660398743694577561040432954294594423488728022115358539625709821190345713872907766346674315787125948008772969915471017083138884166606882063351276781601744575617398675427073333280377174700246099727740272521354005229197302722124775305316764989345759638096502260617701703971392271126009155580264296675766118666279249320547655183883050187844277153072724166577366070365165594066089871238885442907772604894868479967799603015264863778777603161133262039116346761772316948485732891795013344345025396741314476405839989836840785448458324223859537336190076255597830466701236256571611268453167814708461733438370047494066233317591956204291414647347909724996226374660479080387725493852046317176589555822761911060698254748644767595940874094389864415677227820671905403741430377569051507044975988785099302608246081579634726197716400861908118673015329723455591230620972858269519382206001931446594330485328320168957388809221951737815127607413490647945857943310123407139380139961571042460548501094198867069174544526814147697850788244664289193393629320197735825692062126339085500300264677207347691848964581338957765570358176245169306898456343411430080180624593878594314968507231045155322962719417549413044822427209413383067037230871283741415438965810498090225699959829672500947907582480991908993805668541954341529077960361615297642524454587560293760835760525124704961128256387489309315071183180175940788166453068588598108363214056740154928411322396608922911730613790682615837374347928451890780162561946036561925013304723142185536025705039317015512248613986184687620656945003473854256269567953991344102327038656464096217466848623466123234587380826576621162821662203991677113309881781370840781721387106839806938815259284845076157858591494658358738806411195060781064821530762533346141430735686466586221592252958958710897648492782945301407543542617648689586721406744777521533107571591942941515473613740379061957351117320857331767011181800481561503177067511077451280590593450777575649034273060940185293597766754747092724441927071735704249259890390595726802602513037396201449619644159125605427196785139995933756326616078043098345284056742134550672202615586644034260687528276921976558186988614183292535669398047146621878259350179336317768784212711630264326594468973423720393584190050745706730784074018182054058763086436468625091223953360205722561152758547510256500966953152521305817210573975144492480208358354543509753300184668785954809924909091833639214045370385982390267864980883186655312279599115278032574963534172979174558129460626466437779496376865079905336598360763862285993776591619432776659549020900471936273449546226999881388041013768915434984376673462703252710767771974719125499935821667876753218961118189579895106775240327183805465637417495889609694367494774556230150044676818531277274187762152103640422543537809988159244182073951012058662170310856717958335575714888556179355640781116391074849756572336959320059674651806130565640311379327316856724055514418142643660726915471977572404545179878018604132346637392377628885164735132346467643388819228750620387564518268725780571761303342979446287367700370449808023416152436226681804073592263612666476497172458479411359729806333319322977628055920051487616328978481022691177219742641045245705337548639658236105310758257353612265759455641993508425405259976201148524574439802046305871969154999081858329477556141853888540248501513686906414813186153274604427474367605726623928781420620343782935505047235745149107479280396827513770856415622710217993355578008562417739115847739728003013288808707215903128006668511556848132936991748736811337826470102357986384742356722663594156869277357958131071573000275043626314599644559217025555736491081835680200832989560024635136860750674380912268674040805253586418312262970832719201737799481306420565151800658069168139118722898619172424424145134583441124283127404651071338623585442935552719149810231181582855129556866640200193330566718372731360823738516473547394901478219590404408013960398129739385997304734547316612103467228530871747384056161259286807753773072737505158470481271512307400118402307797568244616164506271604632377339450841182183187579878855883660055091229706891535809550044064985751092837512375728423406010305566056795365211372404630565444927641994847656719701345032390147254905768750299746572475381756845247947818966597604875037942214960126465733210613231682301318514547120658632544731105352714575335898611806071019076217285011452089511556903936130536861994773366568613570795298011245521703677040180470783486906599256438089887221738782651723567694083978620465843749072184009542953991287398081555147123231762680999622983433363010721177767235660229890495417578950718568987470253882018405703346679621545955495194115188979027439437751190311528670078537961553067518227737197508971891850029656008285608289154598968656304241136746049804256968489535691534830769755396470346647138053240222553722470890225684530596559227058252969954021384073156711593838099398120463078879887132726802961152541960299366059144574648027866687772674572328585309497656468470780223579962262644626381351114092485151609113292540347359675521972069134827061593327859629454226457886363501147269907807001434828324966683754622007505839904722636292532150661730492578847772112493955383828022823292218170578958507463187110834572888173242954901795505387267946073923241034928776477812785184685891085647760451410359588718198257136056982175196756006779098503014257119307842189898020008854374558084597090605994972146855582724817698348668653029326276165765581769453680715532268469727227710680585040116855287890548702892433456789918298282360939977252599810987833473490444649335369366313148079327331210515974530901106749382607704688198826773020193479968760215729478245617184761419018062231547118589995784499666974976508033573686854610337821833289897635714583552760962240662700185213390074901924624784668728310775353818975784227277642072554780817521382526444451952640798844321170808330924912041390794800485930587773197273757884392996856093773740582565265628439239528485041271618803159723379586652282973234720309992178469907407304524626648353485524603473158672933112634253596534933794579073628719236529041621367486322668811511968803073404525723775062194784747832519785078523725256018741501504095259015718551480098282880663744782404429184791635274125660207310503634590775059846447112637313151991232607028441471630526072361063615420507838128357597328271506514173029600166879822461359484651667967709315068229651504245563838334593374442886673528337461524355396354513301098241702653648237263714661456664756364432309110218029192544425496331286601118169655534974736730183594632866581482473204460689381113572154774016428928069341994685550962307864684697676515004374302385586951141115148058110037751727397868465534066336281858263578358864571074749209668910285193968280025014582606867229922750535990627549967034215594615543344859923349621521852555935858060912413980946700746404469341583084611372358693722741210538581329846252044672310526081942720097731248303746334591263930536525223177747024384761209181211953124086430149165371769884718813331526772971663328959062159108537551365199148465178042402502521750696028626511959430432066246006730805386062430865092094643840905330806933835639415028468117595874255747032538005434099735419285701796273161052835895015788872103092982683558495736931300022281491436674141314409211950677203879696249053508519321303035486583279015847435086848194122369321179742924032781866922957417353192207839629008286496803980791786399890970910568802780457388347744881578690522360812007950080117785306141826652757159268088245008058344827805715962826228607559992452379122545616434355508513868927160357080866132885160231017857319286340113588382208230118233175988211152403577177678769454233843420711322501710957119416754866176747860356533450989561567196222908874654437359072448912826052356195424357807363423774948764354688987662044863628872317686319891821329640519150249108988728456990670837038404102291553989296689606312798848061530410821887184387143259785954080122264824104487734917020665202683783106878818112317998177396927970117023018516116483769525684749155459666354497369954322696774434216095356935891467154461246589989163660805035539864246595336296577035819690201700327685672112587419323027476571199529014425665415413204663830940765448338304093930936131514756522225053739760424767794097318790601743419751543111479390442803119625605108405112628767071964270659139071954635071442975559663086497592711165061427626888441434490288230475164052171659403715461945502029909504601392915222749889032657902006986891631013060045280708509416321808020758909292474573981992966483874945939189344564487409015489296032620429388630196044763493700967054801558064492960727911158504879989371304082310410704873169574134620630895586174424846581663740551033246000639885804291206245909190766344244275861489837399654256409582447810064097524862903057634922581327387115265714132686789936655848121455287679845403515273135785003993306351030481146248671053872423392704483244293151195330050652064828793650809984958517979506104140452546182218756240989985910383581571873295472710627703533236914073216545240989484700380455444406735729669643977447207453365088912937329713871380948041429886554295140295506301804735263681806227695804384140470531322722911417283318602487403881603024093257321520340537826511359574106808342510985123948820238755306567309966013941737580458105602607462674523405887905522838727226525340902266954320539987091017339688887214190091136069564914941464584779950438636990886207396788074594563652759770485285185872684926239809600086023397459229146949515890922563835919250292674372814390575932119006762232613654342659687129721671920130655258660678589223695160142391130493523264615785358818314450894300621040218232672233101066401898610446302067409475374362168284729210897886029024659618908422618743076394620139413048537298292481017618031638726414602300544238233200807738624664162643780865609231033338703421143946625341457557976041829649545859494008549251676217622574622652145939701024532910366596958204707632102512303467783635793005325178348263812924700474459114481730100207608358175255373914096511117670647621256958456555653352607955538998370006525900443783335880347116188554589858157131325480547945023573490541246147845646213259967394267824728353024940653195433473446536155132229633245416580714567726126406646089103887332551030969597349705128539509239891725575430453757903289388313488832585216215497686285152016256586714582817174287480290248782610704674134792717099130230537037391488986607962237555080055958242096556718277713029728460408824232043190604541580246677515664294965529031252044126211295006146810299596247107717892975854388712807736192922677408125760279429372517252498041739866076323213489350560823148337580713357493572088134413069893386943872026376656884439718441812107835010808153946264628812298381134358579620034713773056607010569050947688516756615970437081351303472373849990852685728232749215711683137398595122072882799075332378562442723393259510703628367664679630641012581057047169349135447014730777998711534151093619019425015799378574458969486489700131123782677791732105407591260159706467035769096565054642714776484542011306812299246243873862422292512503744195788020586112755800091566848979282049119938844753093074581440088938742423781777199899584344148429278349446626435393063172268728447628579199926069660797754195220688405867576317563793139200987132272315801395086838426561584207639122422231947029050630923172168640481537250778055575111399627674629305842174069003531914180904113713449361754477342794228293631047483954283874533957719506345904758556144939188041271239240937861961358963850243127812216600072354500222535276598959880672673342072060644249249783577305709669519107436280667160177188276143168208599233628848509695541199414891635297443003124314515305981790613378354792550407879626060601883898215306144400041918784729925749516701028360037749459353097752325749867653948865612569490827728459096224405728764037844570188809184143919124017370706002630673318072687613423081169514970219323883614516604105356259146401056845848504685084415077664705350978830990481747490318774902823702236585994173071629453261648145681100543876684856631738123601025008655358590205095777996105475516868986204795900811735339158271275735124073940523784610007782608251701262794117268659016342190046938904563951693943552247859975500832108569764382481990023102392243094522933877384281839597250315370092666721894852671992058404743111910115559616237647288048566697940316707188664360135048186234209553210525401493431532203866058825299017694879661033993836184779798524408971256550422540751831115325882738282090721212940013644177046235897867404352497310498201945618430392796037965016615645945252829712252927250795849307367457826195850293573809043323491140377907340486775722297243157808025455537147808461826488361444903172712856288938059022158386442463087281773775898355113798337824267733994002792719795637595987162265052267286688721694116413425016668460188037958140129009232822656984292869085469908731234385406662075446770730057859049435216195481726470409360812780016959063297259656826562492402276787700479317663169999442845400766930551468182777969549901928868267515889016534152921663181915893807472370021525184746280502915698283473689694366950845779254638409442484681469023562572407052984045223684571384517339338693258567804424174010983758216386573338826143220145206847049838644702833051628195715433012964197544702998422508030372237819178430104790783295871773661343891508404166733362376848412488008046010703753473492767718291662038764927747047440097989972064700505616248015488645737190703223668486686468084547790985175829046548475334620155196609017952439146359089948713737816863200499807167691084601486072410455028239629191263913279269671756851813142065459306670004803464066063096044297549043228265690641481700129762056007981776935389846941976395189512401983253876739105529469662146116692425102292122759163497266244893104562715572318905914665450871016664349826314293030757131826943556293646925064529690912384495144736123157793673164680979649993201672980884531733831609364731456993782435984889318970956356631275401762505404864414112685616370927959218045547047946298350805844497945462780962393482234560824629676227457896987754055477775935863159338225513901058352438266870535231914263941576160051675625396541526266842342228352363245996929226402796540823945476337180001823017313810552374435626917023737260523814536213459817868047033607001248778588404381723980889709098856122121743700042788311935668764897224519528457274054888628516560352368627091289858380221409221949426110352644895476979491514730475999464153415369351136748195358900838786006031729460486645887244490793073604478092340623027565191023760123691065558940384629518212290006342329034843724307826937384658916720126685680327737115793937901469120581606147823187487752071007756269154538423063992934868303463222127514270345573450085672682920873796444362736334557399219471371931996429160136150926593677241699028484924678024390299731071953327589439907329486918960144467655262895012784792201194047798977389139508499999168520679082099623499427176356308358467121559152335440070603626860554140583538402313286710976109972619837421620375487245058881901494993898680127542594855334550963116746448183046130276056324417180824408855629757402779031597767260356721831065956754013671351382333502941677609532781166642959884783312015489024862240175210769520637813917378930342893554865474418394492733061455769466033584261487533163711219336609490569883968170596007875890572166836839615854089012814674399367103212257575069199973706904941958085889878979266377351760339311141557802252115439091370542741868046199360946597975710276082076531653344363814059736571463027779879216038087373486300642656101966349148238802364042869351768574881798180996330837105429142770089465749126492094496931008779592002693839249788364279175746473809396815815450219907543187362143911812754970539589430143791862771722936508443562912213549653941940268993435603013838980005974627771708687355848865062174442807971166448124323553313799235162742970225938901000920627457031829072992972310970461095123032461657921351268683432686195634987887391849466050791073413216632603892244539171641759472419799910546819668701702289582656390311367259421397938208460707232521902738958627022286179899507611019832406345724611856352158379755787629991348067572410484857530987090596013177800493284123516999727474255145

def lR2 : List (V × ℤ) := dec 270 274 76793296148271927735059216343746149701165186675674439515828647318766880786802387929565041917358365601721416596268611311379963895677153554386140798322817335678031800370835650166667240613280047513441843327867725038168470584262887864919826291794141209405346037068890959505838020523316458115555359508379409825613180870883724442613601287608213832802157344946056625740893963503166663401029435038380112320680009323809154126881423532868249492975139747062130881301104428161995506349155757571498710444586093861226997346592699391333735690274803424227236878983957486561481261883628118819072463019474707983414425550507482502767807439926603667921405627301157428217015035863330365089502970891214658663642421535418600455937459173059113288520949795997959292432234151689425320324592204908863232778705546692456025811947461732591649312501712112689623690050447088723820552011517679328136135489079937369721039200185380402330013002725807585490551082796720199074421968883738063717003569563120731935280319179941345580042898447432897353706725073052882813959055484940280848526807317804575774704550153048262002031041051290432802684867101549684757152283245857659909778584137099755249789490442951294100846541505609540289249317761960845269678825109225294975504278086777343526166439351625749043171153661357539800664827343179338556785305643637610916734848613908347238108291190681858871388031477673158596151425975389522477797025032719820416876484980514332003416713773835807999772792966578077020152978907619852122840864213654313928045411054329983655585028854853310914831074911443176591291976395714898547886631712338923244924336004169282199026691742764930639552900028235751545417757959132726911149044003538391745753630869150053810793523690974128353920993150753826167970043612100370904929389345182638792933620857468978794820817462925191789127937018417018503615249127231188829125628188501461159964277035159794183871198885213791353169581361754227173487840314324756515496436570549835655803876885854224017802075786605407132564314831068012627380178005528016288784786997938743847183581428660656141341107006893107621162156183507753460061840004181167703893967716034632058933841246818135868735426352462684707085589571379119761776633565572784749120834831320795136073425382390119797887602673142834266411328926044644111568385688457499274678035966163916034107482764419105114595100412799753976007901378760205380197540749701345734983138292466542408604757857752636331017786319073265251456781093489998945472018452497417437916166165940635542916431252511126827281214046846238426494450195580853141577435635938031102323358807241849742082243204072314157458111890206241787292365858161620776815855211787439884250677327322630594642820570260355091006005918944837479904796944862829947081852023508510733972147994708983463686728600273711976582916224425247922512094980630644459794526132166505912641072385531696385979699942191822706735442708032355597144976141888119435033220502482875969902078814973354446524219772819322440053622038524791395435577819143926259236319168769712689391496272109813154493434193261551181471114024988120550003615021435001198589112351058798329183613049600661622805681476123427066209031417965396077852645791447575323555523733251117632821467157540810468886295576143499535229922055070364196343866071854462809910904855787917336547169470850466196093837337143673493314098423241561247618291153257496950836768596441136124369159060229367009730970569698247014054630394286251264698237429372802876380292108874563085798029036150076091157915122775098774105957741773266810043172557583590154522311695232014557951863874961845665938198576474328233438964040813769725332242632829922623313633563956444750205695870002359022205383333893222631282694152671006703408464777144769378185610989622256387345573512976355594348523791443920536179756788278952964787846683444820196816585490403529962850407088176434379771650094933335286243582147599448547020572937988259379618636368394134737399132135838553781726340130627244064401579085298160226543388673659485911923170228424874171598650027336718855914183375536374226358091098858722735005219943313412253557104074982568855294630001333131599205921894089484743408156410127665619904946186659375711996850648960115827084908346811839144288979207556300305039765464692934754715261714371820583168517150229287882087576847066587231634800802242210328726905099059765416513433709113624092752840365843777030277999820416931206667930873122689006425728890295249532202918482426945556766651266569040930740424491108492085262358386748610474852208414121563999645344657197023744371431339733699531564898533713451205836281897877128602228313206164913643260685688015092291244649151663085031734470340163872077843377590600864914377556146668975372516271121148657586936175305157983084154958142017720787774691356272537336046410569102104888473232490977832658205413709923083087246630636133374011592917895634835079415269134117825887556633499742969080546608953939943916839190918688290615804386236246829217243187984616840168197377936291042059316622076057822218131323536056841006698357813847908561397616899171195639705896638034016456566855762630592232251617844238154875959529805237437641605476189669494673224642234780101697443245512425031710161473205703114130094198030683384020995843474066867866743862317654910935133081098648788208081211113997782805051819495880651847528118644444069351294471034233144164119294890722729529360388442156498565562708873899073419869328964349067750753468315865249559033802029573048087601979600405918078410916815512289891343390749875466555939312878419599112675054124268938359807066669051116010987461596525233205627354600368696473297464482428311305481713278991058968449222633731947689106894854328765131739795023134324982796997086377872362409297646977565249907116355266925551035751590209409417232367193539241650577528277190403062297050153576850197488163756128599001232852171071433028087003202079817692993290253813042168599835262848046311780657101477197263342235177659378296583667539326400814082911146899022379949928899425842412325782169282009774644008630688123632514855652807726765601768089999552900920819465634837731993472548522598522129359990228733304961780206317559336749481272413896894011409662176323474550663632192396210471660436959392351429117943189912595347307428975859130728514865470086049098734010363330601256363716635562399743219391863642659049415766895858885400308514947365942792926616859389569717529009507320883178087221411101075557484001767733804886547979775921673175260458585154666856049579029734723950744631493312471515623634765537518901297570037013763788554997924535025586383962005984408758590495387591376995360564396348762858780000629789994437070676871378420367283294375568691251608282856376129635306001737323709209490053958697609732249888972702654600077649159402657152371124691004023262615416221210747489501171381966721826593420267180980194590366828021067986210308663503429048944445030105616791758235793042620033892918125198696457075137470897080976632918135132919552600048755026253667624160025471158955281746854485207989757072034029060182896881676156944701395269059253764150291546265070608612559084510367693826903161349488584551176723647263377266454445452346062636321317977658538495825489198406319703476030254951434357815183961339339706620772760291359796935114454777183569683081420614538886848836542297682464728546075324433865815465713268628360981222561668956343960547208565393160940414143760617974095709139512685129467026649392062362748379943964412360920147820576301704394207378242456193172131548544066645516602170325627204014078600626307872931661046910020725996230717507002518757123592083959308584704283337251020682795649149413614262077387456542968979606520113949522896172955110233970499421151990239650403825457653667444627963077205814148114129333150898701384523543464264727126034841283213595183268256660625845744723652424853974149325363607820660140844891219933784739542067994083454929296257269770539866997010543845752484764053755094522741100823969437387894236060365573758827417927664473239640968235610657142334839132289880317004703110130533065361150182445130654553196519784289580014487248266520603434020508479942583719791434307765271028111966552723896750224998305779917614689737656671412464293842491316322347524044625978100458078668672906649292205539727826271570922364532159394646104266243083607354721778406478863764293557480313687166535197256078143299491659228210362347585698135155151814326072493040362511455664018328114120028951990715574823796621905629477011159062145612947021796571773219473648683328841193823348264304670645515028949844678098403941329350525218966756552556341269709777940954010547450213708332618626867040505837519464324205130415288829710542626271990662588509107978172718218543740329642608583053281018497755032937075078076953653457090154888981226931933541470152694001100847802870160005986616173218465012187890511976496135486659972384283955040198625043837755583268265205548681420121802853799092698792987266892312611425426370280388138625941291322656814985185965364319407769250214502968509348753269905028547581777685363583690848988353643798438535998746780354099658114358348412296798488638693422857885683095736670515953055724777110724434010427217405549749775196929931391606174056474212264171546824258752807270468877331812640467073129189403544656305955783012471737422534517497718994108237815468423303026419284927448469648783603796572791331065992527815710505905300804459793276996256135384829517171293926001319254713515483796501035594158682896598086720897596004443883206547937315583262088457635250269733185014899756507499742285733740891529484303475386671803279425454348905124139922927297758171747163099070493792011572989181936039855538393652876815091596273209118557121259391999297898523935762492644397945449325804386725248021734154591453302327177271597800887088431056164807085694626285986237249559794243251380620378212300784321777037100331531058959586449940803502373505930998102308311847741804730352287525170859686376326896864198509532762693299205749534101049101451002607689704759659717651139235042726184293975676691363016725608835490156791935994099374798731094723978258307269962621767424721544792589964260002636490765720938206281121353645689334804228498875894210355920899909425271864085326258766346360417398046503763707779692278126478566912475312056519076902052185487144165889642080951012933097357221525061563884623353348765444963409723261721073183469039941969409643338536927856057628608346492240204738512309514546439409295936501136812206950385293724619630052005024444129654261022176285623375316877625309246592352669068465886906628420858416597437926457676545228857178012806194659184371926605886088384348487515461281974604595477214589591331489090110715059292680762693289374061396191509145790348595783573981215288820627336161460560144991074526001955004720168630991973674265300295409380839006187490507282138767103699852841850831110336428913441853851701290829142134395269528373127669709688311687028745300308761082450870881429845372802918262110946034592512537595511804502205271840954533264983461926670706703411193894006025133960558096209357406829019739290913568298479455550998600617191586555740720022127260641945703646495414553899585944259378825134940603325534927775061745576634822724020370527430686014524423504376661548503018962620979299222450113182219825242531554490278154089528860234955212102643282116147428378917009363484053943255737227260147928739996360992854737875767316339624328502058588874810644799026774007609177667068444523531375118193292743100104598447091267573254162542809975599091840262125890879778498415256815269293787574373980254354612810934871098159104675618559156941949509673769741128836588872226516253591830069784576637370294865307517661961116453542385486949987059626325100221476182265628129290335774538068176123178698407018859848293838837250199639825579713836635248784974479531190921950822048567348938936754115718801496763469407197165692921320966864884069342561717071703059162609902516664030433651261623189699200452238404056291788446620936016643810528263911975740593291369692310626494690158971925036734746586978925903931555577751483155689809069659138222909738149808730521538441136021859879249782240522873760142965744021307334567875260220308086597620092038368220280121371247900127054452860583039044497532788014364498257019363087448111040829122301599237534824962035538449725813777527993217869382217841673281489909392148408866129529618464799337166642019472075723286754478434682896545094352355142647420348782613714506504034232620864386179083843304696188745032374098566365351783774758534993541542093816185494421751275108498150140764227029966484903811529049096385948304873362079960640636318413291313772249873907043783769217139685190775857557437786751425797091402525316153808074343357886490673287685851844341065457768954657928235286975578682246068821132658450009202556334153343875177555683191415865682679108748693477923131088880558814903225151044711653140188305467536197672006969443792413186986881189659767256548695368445024924420778164600390304612178042571008026897368548387391256696619792823982716710740630351538958097589557440073326256811307806438572338838268933417881865611708344355430435996645424586755488620101112247292612540595601109295706630937294617132596350873652944631794429041368871926788598721326682150486247382941268972038980933004228563368453445293691207186447002947805177440321252786141480751304281926929107901667406086642418793526371481128076073525942365639404411714125022335715642183695329644726972821447962030172016017796669711805991935872409726695148040817239935820631335519923026931291311071636787206957086922654095031543927142609313995094041623696752757609914114862608745819853417052888431288484213879924003371141651559365172881757946128147098735300889602894125173603669956055759477882959438118689667343886570356346856593902524404095842220146635172330022795734390053898300536952797754279505474394318874697264349059724165656444756985717975081606508017037232003653768922194419498848000857098760135990550057931760352560747641816472336776430355418454158186542366504048251771732181845750209550378809627025859601191903683509310832772922873176381720282725615410003265249714995415557273867862100792307164875434393384642646382396939579947677644935841966587958470263911749388268595002291180975865320652632134484446704383925218959411275630296283176873118591269353761817546720595494617453640076220322053042230723473476050329295344701638883074236283178891567970774932184622529742466787777295610590927490745157911514941914999208023850426567445068643750067892797365482723221207842938458619593244042856440914969464820657812772899203469638568858034937358318183445989627695765356483375138072364223167383343014222536253527126025119848632516682597099612925317568918793954517373085232422149711643626063698861162600674741915474110301027504467168960905063883355381660411886683509339675986544696733394020886328344000176111278840458899491291769644097971935540362992910124626125710615266324815245114027501416357340637692761255309967569505647114658493806333478049651064211384586353873953475255232501737064637005587875364458762355531870449443701857847645690332187359586143512249882558362101642394663951728676817321556669442520656532574069492964710082191412481365955111306731509206483693101906738723071465393754910213305527905068743404492339160873603994564416005579984272607944150110433211143985096929812085170567027958803013969847150265439878524376598551003274236735056121531527627689746815434598449194806035940061008481773489465793471937599601565455046439138528279914272512697043783651305038811638630606121896514091101845929481048067049821136721646489545753449004225511567764460580243649182456972698417418707612860940790477554883951343585197540525756040176960541413998905975494626493814542845934559740213964253590182451817350339169757322255938446540471382036760032420104237614318371290490912155418516701077283452228480375300695539120823202075906489896382519725796238360332087536935997340792629272653478891175634289602830434870519442433808909904938904071401221377246100381544073482419581194439936235957748863608345399526163409765091941171601376010838385652292290967104620010600829042822965269041289089830386030632390723693620430321117159031717220763338930202886403334170635591057900426436263230174090785881955885418370174240617034790339107066350488939120074515133642258540491836607433983335830329212945752615395779475683710804380792507841377370066687336159779393540031224166284388492216007609250403334518784322541710217308575911255286259540311691521046650561479343233222762421885822896145575606702145188348891243246128623011309124146222021542325150056105435901103991344574329280038367939294681418910607945240647287957263930952563192910352081792420746601295136859930917768114335423005611179772891723993959316255530930030175875531586397625538756593213487495470306723872046211315334973868315329595232128012789632594602156180772523329266358462038232573760584825380584598665625056946334970527335873100574312202433747384396040453779257413984804847805458631248462432937855933125481687050003672156435288883178659268975533121475505369903703356692221772589742512324689096477200403270463469818317012851791342300246093019672524869762545318445974386480891441148255263150306430270197328442877825689019287981793937646636705436092476504387390266067681512006296986159343717764312292559396883350556677897281313517630977463040151833883244830182211068212707235456134162679475155627224827458561328050144914740100533940845376394198772381981476396431434277169114725919218480047043212335944804615101210716308285737064539450213212209692460861762113000506335956144302893774336751496817100794584177642373212025061023486406989728459417489634730294622000095259688682484550950785550271801890805194294822740978541504214615910027530032362611594826506244230692001199400400832886265075442299428292370890224180325229772240722815493420873572391138499738942394381415275945961488360541031435433189847215261046264518005648335312700219994044814628453523831405391541924183162225831276596811242844035579392695097522791426497141906619836714328470095736540900072740417364000075825890182425498864108029230608818953334141462397151177173216923034485826007110289455612372439353393512560682859600815607012135049007906584931634035097176884053723775822407500701137775527688845892494841713126247305731311687304573222573624035362814733700973701390909858291976052580232079790867097369862203166073715316250105763771967237732093727344457412182929737096796725246734868758169162022206626319489673871537978780263847730205631547390213796883662313391420778315504722415254079451680771515521853237110878836647779343715199844168824795773016593674516607608612262475255708659763418736800013596587177419731166949975780344430612583134101859756983212303759837722882035418959611421927201595637517741177204765036653307470287769216086012249310076783717858280447463586984085404051862005947528663979570437329945240497193566038450098244818466362792344365038012293363348651241509095853020379336215274281206327158598971277483036037835661847695799539288654732337003513058491041428769206722808461795980294076722295999797204273214794809386033155213837182594255135737537388512945506536648039421737403523068041514620591733056649230520645482250908217670394707030288546152141281711488234744713797983848072852466904755963378461501950510091234701559664790240819509711856679329578151539310362747532163758491274357977517911627805462580054533110293297643806268935333140023410558975567532531760671104624997005945411869033348410771877513795907796586091455917124826973194754437588620029490239095042761439175980245906129435431059038269072037398911783325486714003675663197172508835427204048112961613841519579242397115648237448053726173840235241502771783981785232989591880704732378237268691449973878967750542620326561583601109417971503391250021924600725229584015059762187603861755058619311833190311047560663729822483482835413264404298672506043156474212954769575503614305471347850537953983658453998665499616733962768031944348766122623923122623544634596645647016927414063330693898551250604148612907213673022609794743723077538201690189548249791549351942601770794351580769590416410945427237890654175937873463079050816664727007605973145471981993793640322602312544623093389998694565172553153022247621449887669090013359324884230133804373070198959893274124105511055017582966789535908529647692189899818803106076806709931885015779422647140027399506375084063708890569951941340783156122101487484921658804138588196631965572591205611937304999745485775869694366922287635301768906984082742864058353348581983863824554520684978077830867192842205608263806757379099356894103240793311063196940512831489690694740013406596777206391222041974061558340544625349230017527636977583716841167294533413066332096393716733642739317738742837272463829046963030314548198580763332453067175140645754771147478228941721236922103993238342672775787517386062503281183761320547643540273799338179152266366012116622088012672681694589030315842620604003753386465308465782851161471945368257775338454410136638140258137109593790616679558319217673759354600825719533749828941529857405502926641147539296069835114426978772381008481592628898224887505250203465641670189906483542262822638712274815607961029724575276509916746859132907072774851777248965438516217169755337898258258479492068263179836530174946056961783222044832268961092085474010525769512939457353961881381558990206088172156282722097925533478429804524746101160727340453645392404276773371637696663746283303467762280112905277952070124454570442812124909562226511561835093035119142528619339554831140000380993536226167547809335345467836771891832432396205922772486743082764721430454358895075581873089304193860443580806841310583763320548903368982446611835709232608128330044056669803206904305055219287806013946113607742798298974775670141892744303301650314504098678377725242917451562647290784964017914575243847156799437117918330240421752783364739198045052489227746902297124086346889481315824149004776670963036209243829709625192165351689218081648024028756077435583321677318191459762227622165835151563427849154620874522220771248710793490693991386613455724652691674196894612418843901868037813591292992882686862251061594008932328748487311093150447718001050291133629153930530951260375693707290593736731577053624478373479383540533528871937134285496452972066133098063737395091246949673

def lR3 : List (V × ℤ) := dec 270 259 418911698283102794192197213054564640411515479690805262425593200553534901184587004812860637981003236044817544306176739181758136684167682273815056720808712437143421627118968180130562505299705573098007506426435047355834095069124663517733712776667133213790419272913995008968127273259592490254536516325206531116796679103770486878657268016098289282589986868106132948768218910028100689088578907524588276930647004335131160830765840601489263086480166475808203659709449942831254570110152831383593939071774197183906338245608156282168507338574912552914794534712823291156968492004361878790870539940205541869023637499423276334342448101416791019722148871210198315743748182815926726871674860465891711808340930515711089866122132096911540892155431664899881121163976164669919525896937637829428489175269402066551543691675994623777213765856854013784510558343103139846390521074609852860970885868720982433454164743521414246879008666581890480267410957188702117646951147859145367525382484389740620899463137901052391122882412115904205563848478831489706345790726783637877900129492584825343391814158640805930650471392633052617163629193594152479533473464720752581781126051430550586317657127599380535879400229781763457137010545549197067688457179957361151619165005960616440046879302878000267828420845460531175945288789367861035626870015791211941951233400660360435005559985938169302444040543227927736547501220049626653079003619486659039684913677331444608087725770503772898108817311279288222796847226141209763272292326985579517627041458451631208209677290346712121801180646421994320808476517923409276439096700722014023118958163305412180673278590939566120174796648540006292729352120094175184329471081255136980894991841387819645600262283912633570941519698347754590397755397741808089681448939429475635166339366198527803969051112980584998316994134576205732460736891556400818464419576801854453112116065114907453711567681156912773944165123624319928732773362430624860499202974312446162291567880915145759483964095769489822916574687560701118318623710561045324540442713652186846542197026177947675988642796403258374602696141851176170408715898550069337254801117606995386352956811561313178161324657980217679664067360043096383924040562561592147351799852916668362860827278536058286946448055534775488674693255119642815170325465809915737777473661195490865744665719673032120934051501559977925567244722052110632065661191850512304953666021036686906946552022606849451141725082706482975910693027444785445472622465024272013599052112139349977494999858683318981518249444777702825778181526049475651077976666232347982155465566174747667954186674032053219799548649753696630210057360160535772149262179845308095826483946377051791926060317028476401321280621033518332135723479826793453496771799255812410865783928696875207908638434602815340896701166849467471781021695663403770580595351434890696833743990894269458168690777399795601733424927028400370840814586027662191700540733152499413270055494311256448336202795775966933081264066973835128519361352953482362020340699794993113775767299889925576948111610343831595154673676388600831718843389405573140335306759964163446861814576195347525786683358500917291115788285292182079700980124007173093432360186181230019516879784664834597798394568452610999094903441298643839696927847572313480394245915187987784437943778722442561217075106979206733883573081572247546216179430189047642980771928115833856180468883888824825049290584423259587739063430324999593092360433426731944988349945321054779972417878244830843695411901344380590121892531492084566604670297487632438054613702604563117721133426359063381580061433177800730395355822761287113278879389869103972970504757153183600260442044836547143192889806022722559731643122713727926141868232223458636384451521855239297136701691943848184859208956582414383492169603711980730500841622298438162480371421313741921200950616701222286871969847005495386972131827221161654372899802430619112339482137947301916147228060161720549942245549377838126799799009411763334569746041530348826451032217124322301993675363823212108093803987580536000276510549697702905645243906540812353068368698445965039836852755208272900536428283126748315974756141511351569555344935128680026092273830769319306195498049364492131824850593191049398290055122927482560788111735345247895313462757357793882276480574328055480343984445636276033916281443238285648529432092453797068307677721499622732949547092567270986163988434493093821103760411682864602410715473092948108228099195019309580016247689742032170740484528411746084740317190244465704984913920208237213978051904013023319149984650800045159134703308920748814974608731646014814824358968684509427843979840938540715077238930585256018303377961820839650227188198094181823240406055692265821673377557700154079286621528786361621534479148680005699372940064363501461917229568664169177147375468416130230887874416842343747123365526297874955428343982785869855561831986182374816402473674916684234472633445685314870150151131024535472577482019746598145995912337322224767444815779098269277095556790863627378167263566537059306842870598666062312445612044614174861659507507285988392957423516667245350579338074814530104968449686373610837443721718398191597415061475562677900691315350717305881017072801671558458552900784814361575252288722902204503023861454498887877619806463391377623201081394804115329588386498289367968608824593223363069165270946744264162784056307784728415888689301508949157414275962289383107315172369999309058683730155896881158270139079150222651685782298900523278423184200315180046684876690785719076643946205627044307924742133389707721827501365282866118223769699209859154033551605766523648945507566978256807465729536033729200322623395363969984015377289723210825635714302816601266921823918959256824371761186948429911528741072929972977722081570314279937563000472448707054713059895554099760877935976437549981323975888650283962845168014101300816858768833787746925429611799176460560114606436625423182710988032262556930977686531779225056814543591523011579410936063104352688698611330928442357390292791638816134587433455515919698910460649386886346343807086237452288945157944750393319949363734657703471005727192398103004104626758452526853127993075865771730651911077048759712313113272646800920230643918324738594312179204121735877497617058022770055963451571706701738263792199013151352990327993916218148208539226110783112538371031163972456429919532030218139471842568363004733579540391048788837630734691047019047641234132831701194560666723869181468384293654183048377661500754249325235437574744614603730274665375548054551017250996743088864865274034017464861104926274202982323519023647785266168271867484224625255881531579959891498536470058827810372097120290816358768081504036098610043760000230292396435402789457146435907400952515752531564697722583867159297169737910791898759092841996326292494138940601832894194328176338012089102134625339077668768155758288204547733739408601354487784513342778300891096050109712991998581539125838066401194975733422566107534511263734629593022541859586649415209940584501258275852671687028348593618938908748789013444192293495934674666452728161390419522055627855818340315226913854693287508183726637381164609426216487803721824358233699026504669047272523986247871645202840455048514221774897699932276859426280338586900771923669712908952904543102985222091366724188252526195240371619369976018066456854161233202385246959757171015766420738893457668295527522179064476921141171600423048590885466503526072709270901890056444011310781059497867112507232354718726794872431007888426401170364583431389093024513647947153047996137747117694472052317109187173967041312604188523933326524531728694105890333321783692823138182160750206412926257488795162523594261843089163658359123696015937677448354782293131727635931105796522807168855851362023632035556514363155420676119619989306513720615194951692938428795822534096183236274782751811226300048462568917806122148530295332680205054681595125995654510018803884049500901945247589014500580121626540892531726094763129786562916941959571125591103692695274045373764337702374677126876981746694850484198949793223121757505053872867551719838278524118586222475299236192826240087585823812563693636087901581270210053688618833787004515926057576260023489000777938793931133087303673813468005184956871388408526012987278463461806495085638430302578300264418367004893952696452408832888622981325990703888292233048733311318357882077612146447337737234232783660936578820334341700314340457852091756528611499055451892047192186703629129490642198494099177639007050532499149145139202524150315735265246922456309897434947197270437412194550771888193933941042055451409417167922259949564342819616193532348927358873774177544496313924721924324557375209694234037280514330646167153495142384269654818334684406128801065994744483782779252416285304978071557910755932638119962799587997015899189397460615612371652956580756822391196649823963821745464369673622366340773825048322044421105635872219441962723098139277383336323093438293066598341515117577057693573437275420579314146865250062410122592331347928909851561743918669811251308016402834593536102160855245329933448917526123967189708581656058644811410362383774740165488376579362149435199432897690732123796536830719363451874722458660592057695779493281841703331822816971242835960895592003705230260154798791655326815948519802314243877228799031114915849229876612936025198584734116155692624659522912211728122243857419199020709702585584034152635426397761423399150928204184500577623288094105302799444486295366348025002089023645917626289885291151819988007159997473371086366177675182987090261712419735913999215072764376576082710038660424225984961884188524577675371877360235395108236057846426334894949706874750629076396434615444464989897518132541909652258273442013195860547675834883452674267734235688135690033170206564167646489410441924944272412148780115078061032764195547245002952535183066013436614332490815982112582554483554628345910537858060412796694051418496767983094143012463470299081392223748108915861592806668932201439271585584959709904644813916196612932260689323432430894984634649903532122031616579438129966649643900358694395782190099346323546665046935398630195917606947855571567079447733363062553453152952051236112134786078581709758352543062492364575611746982553532247546150104438898051589373746238119849045696752276256453030713790395758515870779941066792357376743464278706282216889837153566050259989098500047640614407360416002669544876221431116874611687317655567532554004985452272732635662754800728346134138699953406014573261563595184255251981637519190497548389395771145786058846529694529326042013038911464543438266783191744618193113522038552762805298679394480052986989876031459908875031327333783892890873266881370633955447725905737177202393907524949162281536570826228677925607487057960252864176420087513751051197097420434467415290160377285652722799630105056455305224838387280563062395905867336860442828501388446031185138510451024399557101890911264277246361174694103504995968698534200282053472298203220766791097464800763806799143670728817730733500501915268596305277817046264199045592891133685467336875026723798333381774435519204279202895562366461776941171937970120463371818534454074809185025901315525864909330330726024965845158184926825765625391679707348018344042592183859523492207679795156036120331364237239997337131520744676830685223175613079172850867792754148683486998425044669017762419832531181659522723034257747155899330824197678381768303412849033521347491953210764876727554889545867264876407384133556443771456185017767112458132808277364048445575700160059623733038664761929375676958840624326617074361268920913528638251027703473807523940853197735564052707289719661411484834344350464649810941503376501837692268334822468216247449047034228022063309907583719663176118242298779596812548381383180705789818198791175236582801406903102841090093149935932982734836508690267840716475660695442085942697158049936368481200378493780136941398517724225563231366121994650290205861907295252022232794341464772138908525978069526714699746549424094211601180311320920265263935787700875122112545900194108665958645708086012497219880511955031510606479476732368175387141734132465162738951108721811238827444053893413996893121473320613283957953357032549946698820947435626835429074851502536627361792439871565610357491165124508432746463791645956085859327415194347540052880596670671036045037293282858565649122470447942377078604896425914682924778352611592961167511012759449759364564594089238190536988097351500829875035842448263528347355576405674932186212674045872126753382617551155808010142753392415404336835961430394262433850535368177286988129627305241094607624537659326845322451829289361250821293647015001589112100441061061483869301195650973338195196572093984564099523353147045561850588575715915202132243877702088449393995136184367459180754262154616063905691171508729805781389127153320589998972906694342909830817648778878279247591193466823630843687666783440565973744210594770991174579063830857587876617802975197702343846585424724176163738800823140467982393179186620935386931575677580989457558966556026315744767791760038840632464519683206547948323842932478766757503682787644523483954008511810272820961723575548653780513419325089069521887335076319973239478346782527983935615479754037415819395690862356559611396239276409996644031856710771148491324553542035893033839994492166056373267890300747015011483529718933244776401541595054337688230897736745520400083996384986580822068003778109705947328183400938263932896027718295271523805711711447162228627770050764694946189547908146400100788886885985024955805421394492295583640066302811317917015869512871711735405060796375241500108847507448343735970922289804779832400640894281354810194002157209136005610116348034415802115063512169363153970167111690140374070813220137755250287631830721104441720915311439761768580569198027246447076825455543346578094709283319408308762032188682873322121979184593782370850464293926919998034290709774859345330393916120596653352319572685214246031764623090220473005847463866038934047941622400850344385627660586041737620457268271121725070218907611902630853274193010259451689920506140707310093327529704839364323176133482855595500492093092347045814906213948599066827235467215221406622328132816945288138374318783900400400112898892405500368471158883595931480105032154110315029426489275228624250675246997421092774311370931418436156060907378235026249632310425865534498168157505285326523407530643783928721488245697632672125803443950759752187731718397087297742585874150322731907610700865077096403355627190086763440834188204519665489456856447115378943788983835556700641993126307948808944139998647793515307765743011957806114917665973451950181220368683524336941407077223491823478439092766880673193985212690485257718236701974937334956838878828648209871314413263690255500918737773166280543817681423256559439154219003372263380003898880020459431230082024629298670425148859060924404171620897827798911724475426550766987093426798628617643963786294454899317082635358123946141116166991284985315609248356316232680806304256888371548141374058478259284451501724033319620060319433181425030705052078797900286028623860722493715862645373034126617404174446227590595325448277345105792598548765366404404457935634017316799933110130152966481466500378012492475274267252464568542881489208213739437789460892348682516579465186690929304837830579839017585201220383856164501184675624973013579536029033852889636599378383839546130877362581633838192440146010089814620504464104890463517280394111853973307521405881297678801224915867394256975554585930616504281927278885145510795784610880053639327702087331629714832214358594928197542315745684322023334043443297599383135066760330378299870768000266494481711142115433649026668009017882688122870103233274272929622253167263902705460108848411773376945416201347837996716236968224105658631349081330455842052634845705125796169887403433476872218223867009297632909262983918419328772749310624401241137445906508554430878542974146531301483319938473093744741214769631986428785278817261999706118747387239435288118413773454315284690176420237637515737916589145632111459461260942940381713339009729028613978249516711702961056930069965758256451426391062049840395236799082325716790297859570640890018478602106914844395310637438641087530879383410241089809627972876379281493985888258490561274779642258518530845164808256287518850678438465005399911794248104916523753765832872390762759530753691756088951122047630679633239186589396838656851675399787845416101290487384883463635800478003018387211358191839544856992918258694916365847261578318868478709198097349778885602410837127452488420453319951590970269621907757422414842419669225610451897730548113750426639912611716651906959611600726718945067555951806047874080908559940027926189990504986176675325905828519842341831426231691463788060815992959662485022683970345813569764453406626449909476263379836730526034582038499529127948547982330770573222695249063571545381957385379864897207911547753877770718371131223530238249297150215291336352198639372156306071078663143013937454986004559345094499747675304217393627868166733466867984407420716804534194870119963908967593211836218459957294046576666703264325724116498828321620358792250076570179207835798838910987161057051532504153427489213936136833196237362877841276602607514108787891176839176271502690472256733370245566617513921047344184276806466821909591558085655847770566138425245925599736368685515268610836759597687687645753677876214289479915278399735713228412695643534429187152477854364091153002369829778448627710021328889814400789719338114999996162362391343672297786636727500217501911303098443545348521992775209560782146512081333075263231880597263863516579526063646882151617346590133574215710664578010839893436939792830250837686177427809476151677890670266195798040732829098132546577192864915436127020710137852511901124977497726326968654255063654016346218568251054852346624905213927247523010550309940653894909228055689021360044617714945686952904069958516044344968786878139168778427905256996304108774041861419783846011255973684820352155340070990387533263826248798950771545755814255213998134546688552060878255940659189350133326114468924878602058026270883940637076330756969980139398770250047486261693256697596631111756696437654436088521464409780593304032908757323490138564953655454118345683379189275555474025719216894093282500191209874184925444891273693612592966433853120634688128671746458282109598165484934105486519958073129870650697841801868382863877398764945662636563822494436208347006613485623489436831111222021607226565503107886414150738083661266177099179721432085467133350852694700645425722579686625140667000012379525413214133926221986391423272780766126580922396896420481523617090040884712940432992914276623941574378827303187681570490767570675337389632540266308972521921344831042917810673532338078364443913269061471033234253349858765945348136686569393786667943614800395448896207690724870436584584680887223794822181116400645202662160701801295723792494314539348862993510074177241395828906159227002231895852246553642779580355550592155769020027420376411803724041886819867294035956607412463760579823917604752226978395360578334711207886559276627494747474948045547560944220188137315870715030375532637760910859096460048001611698308325810050065496251296485065688931869706810342018411118352630568597051757152092931278694460252423732676738536770335707161439805234390768786778113906346633618432644723579524340538911996160023457844600180021935693428539277551137293700923853837290925506209955661784310707669025348300733743822348151955159719675169614066881587582567849130202283849638079670734089256085658227515897438284114137226177222892305729727883201230833379824864282629438881516072802406257366711644220451227049808232841305823090594401774432352352629192651090560395726794246998352288910003675784559854572443313610104770349354031069559349676814139863904946054391128351872586360030271651533486477758380333046243154125729345473395946413432578080755845039049294853656464496389952321565338253790688128208010343136782425279568653028316693989978023780432083771072094486772613954396420927590953562585288761432474298603242186716922224562566732932145369796932899242640597877374851134288772264717317126725680458414304935383980271050408136526140605674585590976534606481326884190517546513138423926543049387258466767550952846982031024495374275647560946028152085776424851080378650693274394287674045607432816654074606638574846851858445475455810993805766263287876272241765562015949155319656754437319704296737845322722262564325632773531776299809693997189778956938692517110794631593554380083974104019792105759526440388852395872302466998599201629089573132907356563813071109086596258948186126877160487374264238061366130503400953154886181775957289615980208819030199583462274480899461882151717874377861388168192426264029566775477516466722980323645599132860143388781589499222714073412527954114096081643861578710055242236947919125944018347105720584915023236057052772894825558373672217969360553020656786300502737235654159678586471033589016697008262051766594681472131734500029282477964154410987180909025187854004535183563377587999712553

end A329073B

-- ===== BChecks =====
/-! Kernel checks and the final theorem. -/

namespace A329073B
open AddMonoidAlgebra

set_option maxRecDepth 100000 in
theorem identZ : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)) :=
  ident_of_kron cD lH lh lG lR1 lR2 lR3 (2 ^ 278) (by norm_num) 375
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem r_weight : (lr.all (fun t => decide (t.1.1 + t.1.2.1 ≤ -1))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem R_box : (inBox (-1,-1,-1) (7,9,1) lR1 && inBox (-1,-1,-1) (7,9,1) lR2 &&
    inBox (-1,-1,-1) (7,9,1) lR3 && inBox (-1,-1,-1) (1,1,1) lG && inBox (-1,-1,-1) (1,1,1) lH) = true := by
  decide +kernel

theorem ctdiv (p s n : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hdvd : p ^ s ∣ n + 2) :
    (p : ℤ) ^ s ∣ ct (toL lG ^ n * toL lH : L ℤ) :=
  ctdiv_of cD lh lr lR1 lR2 lR3 identZ rfl r_weight R_box (by norm_num [cD]) p s n hp h7 hdvd

theorem b_seven : ∀ n p r : ℕ, p.Prime → 7 ≤ p → p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
    (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * OMA.S_oeis_a329073.U k :=
  h2_of_ctdiv ctdiv

end A329073B

theorem oeis_a329073_R1_H2_case2Proof : OMA.R_oeis_a329073_R1_H2_R1.H2 := A329073B.b_seven

end OMACombCase2


theorem OMA.solution : OMA.R_oeis_a329073_R1.H2 :=
  OMA.R_oeis_a329073_R1_H2_R1.main OMACombCase1.oeis_a329073_R1_H2_case1Proof OMACombCase2.oeis_a329073_R1_H2_case2Proof
