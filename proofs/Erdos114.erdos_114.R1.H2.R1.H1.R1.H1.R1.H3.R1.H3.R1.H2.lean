import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib
open Complex (I exp norm_real norm_I norm_exp_ofReal_mul_I ofReal_re ofReal_im mul_re mul_im)
open Finset (range univ Ico mem_range mem_univ mem_Ico sum_congr sum_const card_univ)
open Real (pi cos sin norm_of_nonneg norm_eq_abs)
open Metric (ball closedBall mem_ball mem_closedBall)
namespace MH
open Polynomial Matrix DualNumber TrivSqZeroExt Metric Set
section PolyAndCompanion
noncomputable def D0 {n : ℕ} (a:Fin (n - 1) → ℂ) : ℂ[X]:=X^n+∑ k:Fin (n - 1),C (a k)*X^(k : ℕ)
def D1 (n : ℕ) (p : ℂ[X]):Fin (n - 1) → ℂ:=fun k=>p.coeff k
lemma D2 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) (k : ℕ):(D0 a).coeff k=if k=n then 1
      else if h:k < n - 1 then a ⟨k,h⟩
      else 0:=by
  unfold D0;rw [coeff_add,coeff_X_pow,finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h0:k=n
  · have h1:(∑ x:Fin (n - 1),if k=(x : ℕ) then a x else 0)=0:=by
      apply Finset.sum_eq_zero;intro x _
      have h2:k ≠ (x : ℕ):=by omega
      simp [h2]
    rw [if_pos h0,h1,add_zero,if_pos h0]
  · by_cases hk:k < n - 1
    · have h1:(∑ x:Fin (n - 1),if k=(x : ℕ) then a x else 0)=a ⟨k,hk⟩:=by
        rw [Finset.sum_eq_single ⟨k,hk⟩]
        · simp
        · intro x _ hx;have h2:k ≠ (x : ℕ):=fun h=>hx (Fin.ext h.symm);simp [h2]
        · intro h;exact absurd (Finset.mem_univ _) h
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_pos hk]
    · have h1:(∑ x:Fin (n - 1),if k=(x : ℕ) then a x else 0)=0:=by
        apply Finset.sum_eq_zero;intro x _
        have h2:k ≠ (x : ℕ):=by omega
        simp [h2]
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_neg hk]
lemma D3 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):(D0 a).natDegree=n:=by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk;rw [D2 hn]
    have h1:k ≠ n:=by omega
    have h2 : ¬ k < n - 1:=by omega
    simp [h1,h2]
  · apply le_natDegree_of_ne_zero;rw [D2 hn];simp
lemma D4 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):(D0 a).Monic:=by rw [Monic,leadingCoeff,D3 hn,D2 hn];simp
lemma D5 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):(D0 a).coeff (n - 1)=0:=by
  rw [D2 hn]
  have h1:n - 1 ≠ n:=by omega
  simp [h1]
lemma D6 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0):D0 (D1 n p)=p:=by
  apply Polynomial.ext;intro k;rw [D2 hn]
  by_cases h0:k=n
  · subst h0;simp [← hd,hm.coeff_natDegree]
  · by_cases hk:k < n - 1
    · simp [h0,hk,D1]
    · by_cases h1:k=n - 1
      · subst h1;simp [h0,hc]
      · have h2:p.natDegree < k:=by omega
        simp [h0,hk,coeff_eq_zero_of_natDegree_lt h2]
lemma D7 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):D1 n (D0 a)=a:=by
  ext k;simp only [D1,D2 hn]
  have h1:(k : ℕ) ≠ n:=by omega
  simp [h1,k.isLt]
noncomputable def D8 (n : ℕ) (p : ℂ[X]) : ℂ[X]:=C ((n : ℂ)⁻¹)*derivative p
lemma D9 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(derivative p).natDegree=n - 1:=by
  apply le_antisymm
  · rw [← hd];exact natDegree_derivative_le p
  · apply le_natDegree_of_ne_zero
    rw [coeff_derivative,Nat.sub_add_cancel (by omega:1 ≤ n),← hd,hm.coeff_natDegree,one_mul];rw [hd]
    have h0:((n - 1 : ℕ) : ℂ)+1=(n : ℂ):=by
      have:(n - 1)+1=n:=by omega
      exact_mod_cast this
    rw [h0];exact Nat.cast_ne_zero.mpr (by omega)
lemma D10 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(derivative p).leadingCoeff=(n : ℂ):=by
  rw [leadingCoeff,D9 hn hm hd,coeff_derivative,Nat.sub_add_cancel (by omega:1 ≤ n),← hd,hm.coeff_natDegree,one_mul,hd]
  have:(n - 1)+1=n:=by omega
  exact_mod_cast this
lemma D11 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):D8 n p=derivative p*C (derivative p).leadingCoeff⁻¹:=by rw [D8,D10 hn hm hd,mul_comm]
lemma D12 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(D8 n p).Monic:=by
  rw [D11 hn hm hd];have h0:derivative p ≠ 0:=(by intro h;have hlc:=D10 hn hm hd;rw [h,leadingCoeff_zero] at hlc;exact (Nat.cast_ne_zero.mpr (by omega:n ≠ 0)) hlc.symm);exact monic_mul_leadingCoeff_inv h0
lemma D13 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(D8 n p).natDegree=n - 1:=by rw [D8,natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega:n ≠ 0)))];exact D9 hn hm hd
lemma D14 {n : ℕ} (p : ℂ[X]) (k : ℕ):(D8 n p).coeff k=(n : ℂ)⁻¹*(p.coeff (k+1)*((k+1 : ℕ) : ℂ)):=by
  rw [D8,coeff_C_mul,coeff_derivative];push_cast
  rfl
def D15 {R:Type*} [CommRing R] (m : ℕ) (g:R[X]):Matrix (Fin m) (Fin m) R:=Matrix.of fun i j =>
    if (j : ℕ)+1=m then -g.coeff i
    else if (i : ℕ)=(j : ℕ)+1 then 1
    else 0
lemma D16 {R:Type*} [CommRing R] {m : ℕ} (g:R[X]) (k : ℕ) (hk:k+1 < m):D15 m g *ᵥ Pi.single ⟨k,by omega⟩ (1:R)=Pi.single ⟨k+1,hk⟩ 1:=by
  ext i;simp only [mulVec,dotProduct,D15,of_apply,Pi.single_apply];rw [Finset.sum_eq_single ⟨k,by omega⟩]
  · have h0:k+1 ≠ m:=by omega
    simp only [h0,ite_false,ite_true,mul_one]
    by_cases hi:(i : ℕ)=k+1
    · have h1:i=⟨k+1,hk⟩:=Fin.ext hi;subst h1;simp
    · have h1:i ≠ ⟨k+1,hk⟩:=fun h=>hi (congr_arg Fin.val h);simp [hi,h1]
  · intro j _ hj;simp [hj]
  · intro h;exact absurd (Finset.mem_univ _) h
lemma D17 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m) (g:R[X]):∀ (k : ℕ) (hk:k < m),(D15 m g^k) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=Pi.single ⟨k,hk⟩ 1:=by
  intro k
  induction k with
  | zero =>
    intro _;rw [pow_zero,one_mulVec]
  | succ k ih =>
    intro hk;rw [pow_succ',← mulVec_mulVec,ih (by omega)];exact D16 g k hk
lemma D18 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m) (g:R[X]):(D15 m g^m) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=fun i:Fin m=> -g.coeff i:=by
  have h0:D15 m g^m=D15 m g*D15 m g^(m - 1):=(by rw [← pow_succ',Nat.sub_add_cancel hm]);rw [h0,← mulVec_mulVec,D17 hm g (m - 1) (by omega)];ext i;simp only [mulVec,dotProduct,D15,of_apply,Pi.single_apply];rw [Finset.sum_eq_single ⟨m - 1,by omega⟩]
  · have h1:m - 1+1=m:=by omega
    simp [h1]
  · intro j _ hj;simp [hj]
  · intro h;exact absurd (Finset.mem_univ _) h
lemma D19 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m)
    {g:R[X]} (hg_monic:g.Monic) (hg_deg:g.natDegree=m) :
    (aeval (D15 m g) g) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=0:=by
  have h0:g=X^m+∑ k:Fin m,C (g.coeff k)*X^(k : ℕ):=by
    apply Polynomial.ext;intro k;rw [coeff_add,coeff_X_pow,finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    by_cases h2:k=m
    · have h3:(∑ x:Fin m,if k=(x : ℕ) then g.coeff x else 0)=0:=by
        apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
      rw [h3,add_zero,if_pos h2,h2,← hg_deg,hg_monic.coeff_natDegree]
    · by_cases hk:k < m
      · have h3:(∑ x:Fin m,if k=(x : ℕ) then g.coeff x else 0)=g.coeff k:=by
          rw [Finset.sum_eq_single ⟨k,hk⟩]
          · simp
          · intro x _ hx;simp [show k ≠ (x : ℕ) by intro h;exact hx (Fin.ext h.symm)]
          · intro h;exact absurd (Finset.mem_univ _) h
        rw [if_neg h2,zero_add,h3]
      · have h3:(∑ x:Fin m,if k=(x : ℕ) then g.coeff x else 0)=0:=by
          apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
        rw [h3,add_zero,if_neg h2,coeff_eq_zero_of_natDegree_lt (by omega)]
  have h1:=congr_arg (fun q=>aeval (D15 m g) q *ᵥ Pi.single ⟨0,hm⟩ (1:R)) h0;rw [h1];simp only [map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C];rw [add_mulVec,sum_mulVec];rw [D18 hm g];ext i;simp only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply]
  have h4:∀ k:Fin m,((algebraMap R (Matrix (Fin m) (Fin m) R) (g.coeff k)*D15 m g^(k : ℕ)) *ᵥ
        Pi.single ⟨0,hm⟩ (1:R)) i=if i=k then g.coeff k else 0:=by
    intro k;rw [← mulVec_mulVec,D17 hm g k k.isLt];rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    by_cases h5:i=k
    · subst h5;simp
    · simp [h5]
  simp_rw [h4];simp
lemma D20 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m) (g:R[X]) {r:R[X]} (hr:r.natDegree < m):(aeval (D15 m g) r) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=fun i:Fin m=>r.coeff i:=by
  have h0:r=∑ k:Fin m,C (r.coeff k)*X^(k : ℕ):=by
    apply Polynomial.ext;intro k;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    by_cases hk:k < m
    · rw [Finset.sum_eq_single ⟨k,hk⟩]
      · simp
      · intro x _ hx;simp [show k ≠ (x : ℕ) by intro h;exact hx (Fin.ext h.symm)]
      · intro h;exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro x _;simp [show k ≠ (x : ℕ) by omega]
  have h1:=congr_arg (fun q=>aeval (D15 m g) q *ᵥ Pi.single ⟨0,hm⟩ (1:R)) h0;rw [h1];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X];rw [sum_mulVec];ext i;simp only [Finset.sum_apply]
  have h2:∀ k:Fin m,((algebraMap R (Matrix (Fin m) (Fin m) R) (r.coeff k)*D15 m g^(k : ℕ)) *ᵥ
        Pi.single ⟨0,hm⟩ (1:R)) i=if i=k then r.coeff k else 0:=by
    intro k;rw [← mulVec_mulVec,D17 hm g k k.isLt];rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    by_cases h3:i=k
    · subst h3;simp
    · simp [h3]
  simp_rw [h2];simp
lemma D21 {R:Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm:0 < m)
    {g:R[X]} (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (h:R[X]) (k:Fin m) :
    (h %ₘ g).coeff k=(aeval (D15 m g) h) k ⟨0,hm⟩:=by
  have h1:=(modByMonic_add_div h g).symm
  have h0:(aeval (D15 m g) h) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=(aeval (D15 m g) (h %ₘ g)) *ᵥ Pi.single ⟨0,hm⟩ (1:R):=by
    conv_lhs=>rw [h1]
    rw [map_add,map_mul,add_mulVec];have h2:aeval (D15 m g) g*aeval (D15 m g) (h /ₘ g)=aeval (D15 m g) (h /ₘ g)*aeval (D15 m g) g:=(by rw [← map_mul,← map_mul,mul_comm]);rw [h2,← mulVec_mulVec,D19 hm hg_monic hg_deg,mulVec_zero,add_zero]
  have h3:(h %ₘ g).natDegree < m:=by
    by_cases h4:h %ₘ g=0
    · rw [h4,natDegree_zero];exact hm
    · have h5:(h %ₘ g).degree < g.degree:=degree_modByMonic_lt h hg_monic;rw [← hg_deg];exact (natDegree_lt_iff_degree_lt h4).mpr (by rwa [← degree_eq_natDegree hg_monic.ne_zero])
  rw [D20 hm g h3] at h0;have hk:=congr_fun h0 k;simp only [mulVec,dotProduct,Pi.single_apply] at hk;rw [Finset.sum_eq_single ⟨0,hm⟩] at hk
  · simpa using hk.symm
  · intro j _ hj;simp [hj]
  · intro h6;exact absurd (Finset.mem_univ _) h6
lemma D22 {R:Type*} [CommRing R] {m : ℕ} (c:Fin m → R) (g:R[X]) (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (hroot:∀ i:Fin m,g.eval (c i)=0):vandermonde c*D15 m g=diagonal c*vandermonde c:=by
  ext i j;rw [mul_apply,diagonal_mul,vandermonde_apply]
  by_cases hj:(j : ℕ)+1=m
  · have h0:(∑ k:Fin m,vandermonde c i k*D15 m g k j)=-∑ k:Fin m,g.coeff k*c i^(k : ℕ):=by
      rw [← Finset.sum_neg_distrib];apply sum_congr rfl;intro k _;simp [vandermonde_apply,D15,hj,mul_comm]
    rw [h0];have h1:g.eval (c i)=c i^m+∑ k:Fin m,g.coeff k*c i^(k : ℕ):=(by rw [eval_eq_sum_range,hg_deg,Finset.sum_range_succ,← hg_deg,hg_monic.coeff_natDegree,one_mul,add_comm,hg_deg,Fin.sum_univ_eq_sum_range (fun k=>g.coeff k*c i^k)]);rw [hroot i] at h1
    have h2 : -(∑ k:Fin m,g.coeff k*c i^(k : ℕ))=c i^m:=by
      calc -(∑ k:Fin m,g.coeff k*c i^(k : ℕ))
          = c i^m - (c i^m+∑ k:Fin m,g.coeff k*c i^(k : ℕ)):=by ring
        _ = c i^m - 0:=by rw [← h1]
        _ = c i^m:=sub_zero _
    rw [h2,show c i^m=c i^((j : ℕ)+1) by rw [hj],pow_succ']
  · have h3:(j : ℕ)+1 < m:=by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)+1,h3⟩]
    · simp [vandermonde_apply,D15,hj,pow_succ']
    · intro k _ hk;have h4:(k : ℕ) ≠ (j : ℕ)+1:=fun h=>hk (Fin.ext h);simp [D15,hj,h4]
    · intro h;exact absurd (Finset.mem_univ _) h
lemma D23 {R:Type*} [CommRing R] {m : ℕ} (c:Fin m → R) (g:R[X]) (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (hroot:∀ i:Fin m,g.eval (c i)=0) (p:R[X]):vandermonde c*aeval (D15 m g) p=diagonal (fun i=>p.eval (c i))*vandermonde c:=by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add,mul_add,eval_add];rw [ih₁,ih₂,← diagonal_add,add_mul]
  | monomial k a =>
    simp only [aeval_monomial,eval_monomial]
    have h0:∀ k : ℕ,vandermonde c*D15 m g^k=diagonal (fun i=>c i^k)*vandermonde c:=by
      intro k
      induction k with
      | zero=>simp
      | succ k ih =>
        rw [pow_succ,← mul_assoc,ih,mul_assoc,D22 c g hg_monic hg_deg hroot,← mul_assoc,diagonal_mul_diagonal];simp_rw [← pow_succ]
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm,h0 k];ext i j;simp [diagonal_mul,mul_assoc]
lemma D24 {R:Type*} [CommRing R] {m : ℕ} (c:Fin m → R) (g:R[X]) (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (hroot:∀ i:Fin m,g.eval (c i)=0) (hV:IsUnit (vandermonde c).det) (p:R[X]):(aeval (D15 m g) p).charpoly=∏ i:Fin m,(X - C (p.eval (c i))):=by
  obtain ⟨U,hU⟩:=(Matrix.isUnit_iff_isUnit_det (vandermonde c)).mpr hV;have h0:(↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(↑U:Matrix (Fin m) (Fin m) R)=1:=(by exact_mod_cast U.inv_mul)
  have hUinv' : (↑U:Matrix (Fin m) (Fin m) R)*(↑(U⁻¹):Matrix (Fin m) (Fin m) R)=1:=(by exact_mod_cast U.mul_inv)
  have h2:aeval (D15 m g) p=(↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(diagonal (fun i=>p.eval (c i))*(↑U:Matrix (Fin m) (Fin m) R)):=by
    have h1:=D23 c g hg_monic hg_deg hroot p;rw [← hU] at h1
    calc aeval (D15 m g) p
        = 1*aeval (D15 m g) p:=(one_mul _).symm
      _ = ((↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(↑U:Matrix (Fin m) (Fin m) R))*aeval (D15 m g) p:=by
            rw [h0]
      _ = (↑(U⁻¹):Matrix (Fin m) (Fin m) R)*((↑U:Matrix (Fin m) (Fin m) R)*aeval (D15 m g) p):=by
            rw [mul_assoc]
      _ = (↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(diagonal (fun i=>p.eval (c i))*(↑U:Matrix (Fin m) (Fin m) R)):=by
            rw [h1]
  rw [h2,Matrix.charpoly_mul_comm,mul_assoc,hUinv',mul_one,Matrix.charpoly_diagonal]
end PolyAndCompanion
section CriticalPolyAndDualIdentity
noncomputable def D25 (n : ℕ) (p : ℂ[X]) : ℂ[X]:=(aeval (D15 (n - 1) (D8 n p)) p).charpoly
noncomputable def D26 {n : ℕ} (a:Fin (n - 1) → ℂ) : ℂ[X]:=D25 n (D0 a)
noncomputable def D27 {n : ℕ} (a:Fin (n - 1) → ℂ):Fin (n - 1) → ℂ:=fun k=>((D0 a)^2 % derivative (D0 a)).coeff k
lemma D28 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) (k:Fin (n - 1)):D27 a k=(aeval (D15 (n - 1) (D8 n (D0 a))) ((D0 a)^2)) k ⟨0,by omega⟩:=by unfold D27;rw [Polynomial.mod_def];rw [← D11 hn (D4 hn a) (D3 hn a)];exact D21 (by omega) (D12 hn (D4 hn a) (D3 hn a)) (D13 hn (D4 hn a) (D3 hn a)) ((D0 a)^2) k
lemma D29 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q:E → ℂ[X]} (hp:∀ k,ContDiff ℂ 2 (fun x=>(p x).coeff k))
    (hq:∀ k,ContDiff ℂ 2 (fun x=>(q x).coeff k)) (k : ℕ) :
    ContDiff ℂ 2 (fun x=>(p x*q x).coeff k):=by
  simp_rw [coeff_mul];exact ContDiff.sum fun ij _=>(hp ij.1).mul (hq ij.2)
lemma D30 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s:Finset ι) {p : ι → E → ℂ[X]}
    (hp:∀ i ∈ s,∀ k,ContDiff ℂ 2 (fun x=>(p i x).coeff k)) :
    ∀ k,ContDiff ℂ 2 (fun x=>(∏ i ∈ s,p i x).coeff k):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k;simp only [Finset.prod_empty,coeff_one];exact contDiff_const
  | insert a s ha ih =>
    intro k;have h0:(fun x=>(∏ i ∈ insert a s,p i x).coeff k)=fun x=>(p a x*∏ i ∈ s,p i x).coeff k:=(by ext x;rw [Finset.prod_insert ha]);rw [h0];exact D29 (hp a (Finset.mem_insert_self a s)) (ih fun i hi=>hp i (Finset.mem_insert_of_mem hi)) k
lemma D31 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {M:E → Matrix (Fin m) (Fin m) ℂ}
    (hM:∀ i j,ContDiff ℂ 2 (fun x=>M x i j)) (k : ℕ) :
    ContDiff ℂ 2 (fun x=>(M x).charpoly.coeff k):=by
  have h0:(fun x=>(M x).charpoly.coeff k)=fun x=>∑ σ : Equiv.Perm (Fin m),((Equiv.Perm.sign σ : ℤ) : ℂ)*(∏ i:Fin m,(charmatrix (M x)) (σ i) i).coeff k:=(by ext x;rw [Matrix.charpoly,Matrix.det_apply,finsetSum_coeff];apply sum_congr rfl;intro σ _;rw [Units.smul_def,coeff_smul,zsmul_eq_mul]);rw [h0];refine ContDiff.sum fun σ _=>contDiff_const.mul ?_;refine D30 univ (fun i _ r=>?_) k
  by_cases h : σ i=i
  · have h1:(fun x=>(charmatrix (M x) (σ i) i).coeff r)=fun x=>(X - C (M x (σ i) i)).coeff r:=by
      ext x;simp [charmatrix,h]
    rw [h1];simp_rw [coeff_sub,coeff_X,coeff_C];exact contDiff_const.sub (by split_ifs <;> [exact hM (σ i) i;exact contDiff_const])
  · have h1:(fun x=>(charmatrix (M x) (σ i) i).coeff r)=fun x=>(-C (M x (σ i) i)).coeff r:=by
      ext x;simp [charmatrix,h]
    rw [h1];simp_rw [coeff_neg,coeff_C]
    have hdiff:ContDiff ℂ 2 (fun x=>if r=0 then M x (σ i) i else 0):=by
      split_ifs
      · exact hM (σ i) i
      · exact contDiff_const
    exact hdiff.neg
lemma D32 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A B:E → Matrix (Fin m) (Fin m) ℂ}
    (hA:∀ i j,ContDiff ℂ 2 (fun x=>A x i j))
    (hB:∀ i j,ContDiff ℂ 2 (fun x=>B x i j)) :
    ∀ i j,ContDiff ℂ 2 (fun x=>(A x*B x) i j):=by
  intro i j;have h0:(fun x=>(A x*B x) i j)=fun x=>∑ k:Fin m,A x i k*B x k j:=(by ext x;rw [Matrix.mul_apply]);rw [h0];exact ContDiff.sum fun k _=>(hA i k).mul (hB k j)
lemma D33 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A:E → Matrix (Fin m) (Fin m) ℂ}
    (hA:∀ i j,ContDiff ℂ 2 (fun x=>A x i j)) :
    ∀ (d : ℕ) (i j:Fin m),ContDiff ℂ 2 (fun x=>(A x^d) i j):=by
  intro d
  induction d with
  | zero =>
    intro i j;simp only [pow_zero];exact contDiff_const
  | succ d ih =>
    intro i j;simp_rw [pow_succ];exact D32 ih hA i j
lemma D34 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m N : ℕ} {A:E → Matrix (Fin m) (Fin m) ℂ} {p:E → ℂ[X]}
    (hA:∀ i j,ContDiff ℂ 2 (fun x=>A x i j))
    (hp:∀ k,ContDiff ℂ 2 (fun x=>(p x).coeff k))
    (hdeg:∀ x,(p x).natDegree ≤ N) :
    ∀ i j,ContDiff ℂ 2 (fun x=>(aeval (A x) (p x)) i j):=by
  intro i j
  have h0:(fun x=>(aeval (A x) (p x)) i j)=fun x=>∑ k ∈ range (N+1),(p x).coeff k*(A x^k) i j:=by
    ext x
    have h2:p x=∑ k ∈ range (N+1),C ((p x).coeff k)*X^k:=by
      apply Polynomial.ext;intro r;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      by_cases hr:r < N+1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb;simp [Ne.symm hb]
        · intro h;exact absurd (mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg x) (by omega))
        · intro b hb;simp [show r ≠ b by have:=mem_range.mp hb;omega]
    have h1:=congr_arg (fun q=>(aeval (A x) q) i j) h2;rw [h1];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,Matrix.sum_apply,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  rw [h0];exact ContDiff.sum fun k _=>(hp k).mul (D33 hA k i j)
lemma D35 {n : ℕ} (hn:2 ≤ n) (i j:Fin (n - 1)):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ =>
      D15 (n - 1) (D8 n (D0 a)) i j):=by
  simp only [D15,of_apply]
  split_ifs
  · simp_rw [D14,D2 hn]
    have Y54:ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ =>
        if (i : ℕ)+1=n then (1 : ℂ)
        else if h:(i : ℕ)+1 < n - 1 then a ⟨(i : ℕ)+1,h⟩
        else 0):=by
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    exact (contDiff_const.mul (Y54.mul contDiff_const)).neg
  · exact contDiff_const
  · exact contDiff_const
lemma D36 {n : ℕ} (hn:2 ≤ n) (k : ℕ):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(D0 a).coeff k):=by
  simp_rw [D2 hn]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _
  · exact contDiff_const
lemma D37 {n : ℕ} (hn:2 ≤ n) (k : ℕ):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(D26 a).coeff k):=by
  apply D31
  exact D34
    (D35 hn)
    (D36 hn)
    (fun a=>le_of_eq (D3 hn a))
lemma D38 {n : ℕ} (hn:2 ≤ n) (k : ℕ):Differentiable ℂ (fun a:Fin (n - 1) → ℂ=>(D26 a).coeff k):=(D37 hn k).differentiable (by simp)
lemma D39 {n : ℕ} (hn:2 ≤ n):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>D27 a):=by
  rw [contDiff_pi];intro k;simp_rw [D28 hn,sq]
  exact D34
    (D35 hn)
    (fun r=>D29 (D36 hn) (D36 hn) r)
    (fun a=>by
      have:=natDegree_mul_le (p:=D0 a) (q:=D0 a)
      exact le_trans this (by rw [D3 hn a]))
    k ⟨0,by omega⟩
lemma D40 {n : ℕ} (hn:2 ≤ n):Differentiable ℂ (fun a:Fin (n - 1) → ℂ=>D27 a):=(D39 hn).differentiable (by simp)
def D41 (f : ℝ → ℂ) (d:DualNumber ℂ):Prop:=f 0=d.fst ∧ HasDerivAt f d.snd 0
lemma D42 (c : ℂ):D41 (fun _=>c) (inl c):=⟨rfl,hasDerivAt_const 0 c⟩
lemma D43 (x v : ℂ):D41 (fun t : ℝ=>x+(t : ℂ)*v) (inl x+inr v):=by
  constructor
  · simp
  · have h1:HasDerivAt (fun t : ℝ=>(t : ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt;have h2:HasDerivAt (fun t : ℝ=>(t : ℂ)*v) (1*v) 0:=h1.mul_const v;simpa [one_mul] using h2.const_add x
lemma D44 {f g : ℝ → ℂ} {d₁ d₂:DualNumber ℂ} (hf:D41 f d₁) (hg:D41 g d₂):D41 (fun t=>f t+g t) (d₁+d₂):=⟨by simp [hf.1,hg.1],hf.2.add hg.2⟩
lemma D45 {f : ℝ → ℂ} {d:DualNumber ℂ} (hf:D41 f d):D41 (fun t=> -f t) (-d):=⟨by simp [hf.1],hf.2.neg⟩
lemma D46 {f g : ℝ → ℂ} {d₁ d₂:DualNumber ℂ} (hf:D41 f d₁) (hg:D41 g d₂):D41 (fun t=>f t - g t) (d₁ - d₂):=⟨by simp [hf.1,hg.1],hf.2.sub hg.2⟩
lemma D47 {f g : ℝ → ℂ} {d₁ d₂:DualNumber ℂ} (hf:D41 f d₁) (hg:D41 g d₂):D41 (fun t=>f t*g t) (d₁*d₂):=by
  constructor
  · simp [hf.1,hg.1]
  · have h:HasDerivAt (fun t=>f t*g t) (d₁.snd*g 0+f 0*d₂.snd) 0:=hf.2.mul hg.2;rw [hf.1,hg.1] at h;refine h.congr_deriv ?_;rw [DualNumber.snd_mul];ring
lemma D48 {ι : Type*} (s:Finset ι) {f : ι → ℝ → ℂ} {d : ι → DualNumber ℂ} (h:∀ i ∈ s,D41 (f i) (d i)):D41 (fun t=>∑ i ∈ s,f i t) (∑ i ∈ s,d i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using D42 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha];exact D44 (h a (Finset.mem_insert_self a s)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma D49 {p q : ℝ → ℂ[X]} {pd qd:(DualNumber ℂ)[X]} (hp:∀ k,D41 (fun t=>(p t).coeff k) (pd.coeff k)) (hq:∀ k,D41 (fun t=>(q t).coeff k) (qd.coeff k)) (k : ℕ):D41 (fun t=>(p t*q t).coeff k) ((pd*qd).coeff k):=by simp_rw [coeff_mul];exact D48 _ fun ij _=>D47 (hp ij.1) (hq ij.2)
lemma D50 {ι : Type*} (s:Finset ι) {p : ι → ℝ → ℂ[X]}
    {pd : ι → (DualNumber ℂ)[X]}
    (hp:∀ i ∈ s,∀ k,D41 (fun t=>(p i t).coeff k) ((pd i).coeff k)) :
    ∀ k,D41 (fun t=>(∏ i ∈ s,p i t).coeff k) ((∏ i ∈ s,pd i).coeff k):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k;simp only [Finset.prod_empty,coeff_one]
    split_ifs <;> [exact D42 1;exact D42 0]
  | insert a s ha ih =>
    intro k;simp_rw [Finset.prod_insert ha];exact D49 (hp a (Finset.mem_insert_self a s)) (ih fun i hi=>hp i (Finset.mem_insert_of_mem hi)) k
lemma D51 {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Md:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hM:∀ i j,D41 (fun t=>M t i j) (Md i j)) (k : ℕ) :
    D41 (fun t=>(M t).charpoly.coeff k) ((Md.charpoly).coeff k):=by
  have hL:(fun t=>(M t).charpoly.coeff k)=fun t=>∑ σ : Equiv.Perm (Fin m),((Equiv.Perm.sign σ : ℤ) : ℂ)*(∏ i:Fin m,(charmatrix (M t)) (σ i) i).coeff k:=(by ext t;rw [Matrix.charpoly,Matrix.det_apply,finsetSum_coeff];apply sum_congr rfl;intro σ _;rw [Units.smul_def,coeff_smul,zsmul_eq_mul])
  have hR:(Md.charpoly).coeff k=∑ σ : Equiv.Perm (Fin m),inl ((Equiv.Perm.sign σ : ℤ) : ℂ)*(∏ i:Fin m,(charmatrix Md) (σ i) i).coeff k:=by
    rw [Matrix.charpoly,Matrix.det_apply,finsetSum_coeff];apply sum_congr rfl;intro σ _;rw [Units.smul_def,coeff_smul,zsmul_eq_mul];have h0:((Equiv.Perm.sign σ : ℤ):DualNumber ℂ)=inl ((Equiv.Perm.sign σ : ℤ) : ℂ):=(by rw [← map_intCast (inlHom ℂ ℂ)];rfl);rw [h0]
  rw [hL,hR];refine D48 univ fun σ _=>D47 (D42 _) ?_;refine D50 univ (fun i _ r=>?_) k
  by_cases h : σ i=i
  · have h1:(fun t=>(charmatrix (M t) (σ i) i).coeff r)=fun t=>(X - C (M t (σ i) i)).coeff r:=by ext t;simp [charmatrix,h]
    have h2:(charmatrix Md (σ i) i).coeff r=(X - C (Md (σ i) i)).coeff r:=(by simp [charmatrix,h]);rw [h1,h2];simp_rw [coeff_sub,coeff_X,coeff_C];refine D46 ?_ ?_
    · split_ifs <;> [exact D42 1;exact D42 0]
    · split_ifs <;> [exact hM (σ i) i;exact D42 0]
  · have h1:(fun t=>(charmatrix (M t) (σ i) i).coeff r)=fun t=>(-C (M t (σ i) i)).coeff r:=by ext t;simp [charmatrix,h]
    have h2:(charmatrix Md (σ i) i).coeff r=(-C (Md (σ i) i)).coeff r:=(by simp [charmatrix,h]);rw [h1,h2];simp_rw [coeff_neg,coeff_C];exact D45 (by split_ifs <;> [exact hM (σ i) i;exact D42 0])
lemma D52 {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad Bd:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA:∀ i j,D41 (fun t=>A t i j) (Ad i j))
    (hB:∀ i j,D41 (fun t=>B t i j) (Bd i j)) :
    ∀ i j,D41 (fun t=>(A t*B t) i j) ((Ad*Bd) i j):=by
  intro i j;simp_rw [Matrix.mul_apply];exact D48 univ fun k _=>D47 (hA i k) (hB k j)
lemma D53 {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA:∀ i j,D41 (fun t=>A t i j) (Ad i j)) :
    ∀ (d : ℕ) (i j:Fin m),D41 (fun t=>(A t^d) i j) ((Ad^d) i j):=by
  intro d
  induction d with
  | zero =>
    intro i j;simp only [pow_zero,Matrix.one_apply]
    split_ifs <;> [exact D42 1;exact D42 0]
  | succ d ih =>
    intro i j;simp_rw [pow_succ];exact D52 ih hA i j
lemma D54 {m N : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    {p : ℝ → ℂ[X]} {pd:(DualNumber ℂ)[X]}
    (hA:∀ i j,D41 (fun t=>A t i j) (Ad i j))
    (hp:∀ k,D41 (fun t=>(p t).coeff k) (pd.coeff k))
    (hdeg:∀ t,(p t).natDegree ≤ N) (hdegd:pd.natDegree ≤ N) :
    ∀ i j,D41 (fun t=>(aeval (A t) (p t)) i j) ((aeval Ad pd) i j):=by
  intro i j
  have h0:∀ t,(aeval (A t) (p t)) i j=∑ k ∈ range (N+1),(p t).coeff k*(A t^k) i j:=by
    intro t
    have h1:p t=∑ k ∈ range (N+1),C ((p t).coeff k)*X^k:=by
      apply Polynomial.ext;intro r;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      by_cases hr:r < N+1
      · rw [Finset.sum_eq_single r];· simp
        · intro b _ hb;simp [Ne.symm hb]
        · intro h;exact absurd (mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg t) (by omega))
        · intro b hb;simp [show r ≠ b by have:=mem_range.mp hb;omega]
    have h2:=congr_arg (fun q=>(aeval (A t) q) i j) h1;rw [h2];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,Matrix.sum_apply,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  have h3:(aeval Ad pd) i j=∑ k ∈ range (N+1),pd.coeff k*(Ad^k) i j:=by
    have h1:pd=∑ k ∈ range (N+1),C (pd.coeff k)*X^k:=by
      apply Polynomial.ext;intro r;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      by_cases hr:r < N+1
      · rw [Finset.sum_eq_single r];· simp
        · intro b _ hb;simp [Ne.symm hb]
        · intro h;exact absurd (mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegd (by omega))
        · intro b hb;simp [show r ≠ b by have:=mem_range.mp hb;omega]
    have h2:=congr_arg (fun q=>(aeval Ad q) i j) h1;rw [h2];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,Matrix.sum_apply,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  simp_rw [h0,h3]
  exact D48 (range (N+1)) fun k _ =>
    D47 (hp k) (D53 hA k i j)
lemma D55 (q : ℂ[X]) (x y : ℂ):(q.map (inlHom ℂ ℂ)).eval (inl x+inr y)=inl (q.eval x)+inr (y*q.derivative.eval x):=by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add,eval_add,derivative_add,ih₁,ih₂];ext <;> simp [mul_add]
  | monomial k a =>
    simp only [Polynomial.map_monomial,eval_monomial,derivative_monomial,inlHom_apply]
    have h0:∀ k : ℕ,(inl x+inr y:DualNumber ℂ)^k=inl (x^k)+inr ((k : ℂ)*x^(k - 1)*y):=by
      intro k
      induction k with
      | zero=>simp
      | succ k ih =>
        rw [pow_succ,ih]
        ext
        · simp [pow_succ]
        · simp only [DualNumber.snd_mul,fst_add,fst_inl,fst_inr,add_zero,snd_add,snd_inl,snd_inr,zero_add]
          cases k with
          | zero=>simp
          | succ k =>
            simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ];ring
    rw [h0 k]
    ext
    · simp
    · simp only [DualNumber.snd_mul,fst_inl,snd_inl,fst_add,fst_inr,add_zero,snd_add,snd_inr,zero_add,zero_mul]
      cases k with
      | zero=>simp
      | succ k =>
        simp only [Nat.add_sub_cancel];ring
lemma D56 (q : ℂ[X]) (x y : ℂ):(C (eps:DualNumber ℂ)*q.map (inlHom ℂ ℂ)).eval (inl x+inr y)=inr (q.eval x):=by
  rw [eval_mul,eval_C,D55]
  ext
  · simp
  · simp
lemma D57 {m : ℕ} (c:Fin m → ℂ):∃ N : ℕ,∀ k ≥ N,Function.Injective (fun i:Fin m =>
        c i+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)):=by
  let bad:Set ℕ:={k : ℕ | ∃ i j:Fin m,i ≠ j ∧ c i+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)=c j+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((j : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}
  have hfin:bad.Finite:=by
    have h0:bad ⊆ ⋃ p ∈ (univ.offDiag:Finset (Fin m × Fin m)),
        {k : ℕ | c p.1+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((p.1 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)=c p.2+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((p.2 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}:=by
      intro k hk
      rcases hk with ⟨i,j,h5,heq⟩
      exact Set.mem_biUnion (x:=(i,j)) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i,Finset.mem_univ j,h5⟩) heq
    refine Set.Finite.subset ?_ h0;refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp=>?_;have h5:p.1 ≠ p.2:=(Finset.mem_offDiag.mp hp).2.2;have h6:((p.1 : ℂ) - (p.2 : ℂ)) ≠ 0:=(by intro h;have h1:(p.1 : ℂ)=(p.2 : ℂ):=sub_eq_zero.mp h;exact h5 (Fin.ext (Nat.cast_injective h1)));refine Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂=>?_;dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂;have h1:(((1 / ((k₁+1 : ℕ) : ℝ) : ℝ) : ℂ) - ((1 / ((k₂+1 : ℕ) : ℝ) : ℝ) : ℂ))*((p.1 : ℂ) - (p.2 : ℂ))=0:=(by linear_combination hk₁ - hk₂);have h2:((1 / ((k₁+1 : ℕ) : ℝ) : ℝ) : ℂ)=((1 / ((k₂+1 : ℕ) : ℝ) : ℝ) : ℂ):=sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h6);have h3:(1 : ℝ) / ((k₁+1 : ℕ) : ℝ)=1 / ((k₂+1 : ℕ) : ℝ):=Complex.ofReal_injective h2;have h4:((k₁+1 : ℕ) : ℝ)=((k₂+1 : ℕ) : ℝ):=(by have:=congr_arg Inv.inv h3;simpa using this);exact Nat.succ_injective (Nat.cast_injective h4)
  obtain ⟨N,hN⟩:=hfin.bddAbove;refine ⟨N+1,fun k hk i j h5=>?_⟩
  by_contra hne
  have h7:k ∈ bad:=⟨i,j,hne,h5⟩;have h8:=hN h7;omega
lemma D58 {R:Type*} [CommMonoid R] (L:List R):L.prod=∏ i:Fin L.length,L[i]:=by
  induction L with
  | nil=>simp
  | cons a L ih =>
    rw [List.prod_cons,ih]
    symm
    exact Fin.prod_univ_succ (fun i:Fin (L.length+1)=>(a :: L)[i])
lemma D59 {m : ℕ} {g : ℂ[X]} (hg_monic:g.Monic) (hg_deg:g.natDegree=m):∃ c:Fin m → ℂ,g=∏ i:Fin m,(X - C (c i)):=by
  have hsp:g.Splits:=IsAlgClosed.splits g
  have h0:g.roots.card=m:=by rw [← hg_deg];exact hsp.natDegree_eq_card_roots.symm
  let L:=g.roots.toList
  have hlen:L.length=m:=by rw [Multiset.length_toList,h0]
  refine ⟨fun i=>L[i.cast hlen.symm],?_⟩;have h1:=hsp.eq_prod_roots_of_monic hg_monic
  conv_lhs=>rw [h1]
  have h2:g.roots=Multiset.ofList L:=(Multiset.coe_toList g.roots).symm
  conv_lhs=>rw [h2]
  rw [Multiset.map_coe,Multiset.prod_coe,D58];refine Finset.prod_equiv (finCongr (by simp [hlen])) (by simp) fun i _=>?_;simp
lemma D60 {n : ℕ} (_hn:2 ≤ n) {p : ℂ[X]} (_hm:p.Monic) (_hd:p.natDegree=n)
    {c:Fin (n - 1) → ℂ} (hg:D8 n p=∏ i:Fin (n - 1),(X - C (c i))) :
    D25 n p=∏ i:Fin (n - 1),(X - C (p.eval (c i))):=by
  obtain ⟨N,hN⟩:=D57 c
  let h2 : ℕ → Fin (n - 1) → ℂ:=fun k i =>
    c i+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let h3 : ℕ → ℂ[X]:=fun k=>∏ i:Fin (n - 1),(X - C (h2 k i))
  have h4:∀ i:Fin (n - 1),Filter.Tendsto (fun k : ℕ=>h2 k i) Filter.atTop (nhds (c i)):=by
    intro i;have h0:Filter.Tendsto (fun k : ℕ=>(1 : ℝ) / ((k+1 : ℕ) : ℝ)) Filter.atTop (nhds 0):=(by have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ);simpa [Nat.cast_add,Nat.cast_one] using h);have h1:Filter.Tendsto (fun k : ℕ=>((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0):=(by have h:=(Complex.continuous_ofReal.tendsto 0).comp h0;simpa [Function.comp_def] using h);simpa [h2] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have h5:∀ k ≥ N,(aeval (D15 (n - 1) (h3 k)) p).charpoly=∏ i:Fin (n - 1),(X - C (p.eval (h2 k i))):=by
    intro k hk;have h6:(h3 k).Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _;have h7:(h3 k).natDegree=n - 1:=(by rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)];simp);have h8:∀ i:Fin (n - 1),(h3 k).eval (h2 k i)=0:=(by intro i;rw [eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp));have hV:IsUnit (vandermonde (h2 k)).det:=isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (hN k hk));exact D24 (h2 k) (h3 k) h6 h7 h8 hV p
  apply Polynomial.ext;intro r
  have hLHS:Filter.Tendsto (fun k=>((aeval (D15 (n - 1) (h3 k)) p).charpoly).coeff r)
      Filter.atTop (nhds ((D25 n p).coeff r)):=by
    have Y19:Continuous (fun v:Fin (n - 1) → ℂ =>
        ((aeval (D15 (n - 1) (∏ i:Fin (n - 1),(X - C (v i)))) p).charpoly).coeff r):=by
      refine (D31 (m:=n - 1) ?_ r).continuous;refine D34 ?_ (fun _=>contDiff_const) (fun _=>le_rfl);intro i j;simp only [D15,of_apply]
      split_ifs
      · refine (D30 univ (fun l _ s=>?_) i).neg
        simp_rw [coeff_sub,coeff_X,coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l;exact contDiff_const])
      · exact contDiff_const
      · exact contDiff_const
    have h9:Filter.Tendsto h2 Filter.atTop (nhds c):=tendsto_pi_nhds.mpr h4;have h10:=(Y19.tendsto c).comp h9;have h11:((aeval (D15 (n - 1) (∏ i:Fin (n - 1),(X - C (c i)))) p).charpoly).coeff r=(D25 n p).coeff r:=(by unfold D25;rw [← hg])
    rwa [h11] at h10
  have h12:Filter.Tendsto (fun k=>(∏ i:Fin (n - 1),(X - C (p.eval (h2 k i)))).coeff r)
      Filter.atTop (nhds ((∏ i:Fin (n - 1),(X - C (p.eval (c i)))).coeff r)):=by
    have h13:∀ q : ℂ[X],ContDiff ℂ 2 (fun z : ℂ=>q.eval z):=by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂=>simp_rw [eval_add];exact ih₁.add ih₂
      | monomial k a=>simp_rw [eval_monomial];exact contDiff_const.mul (contDiff_id.pow k)
    have Y19:Continuous (fun v:Fin (n - 1) → ℂ =>
        (∏ i:Fin (n - 1),(X - C (p.eval (v i)))).coeff r):=by
      refine (D30 univ (fun l _ s=>?_) r).continuous;simp_rw [coeff_sub,coeff_X,coeff_C];refine contDiff_const.sub ?_
      split_ifs
      · exact (h13 p).comp (contDiff_apply ℂ ℂ l)
      · exact contDiff_const
    exact (Y19.tendsto c).comp (tendsto_pi_nhds.mpr h4)
  have hLHS' : Filter.Tendsto (fun k=>(∏ i:Fin (n - 1),(X - C (p.eval (h2 k i)))).coeff r)
      Filter.atTop (nhds ((D25 n p).coeff r)):=by
    refine hLHS.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [h5 k hk]
  exact tendsto_nhds_unique hLHS' h12
noncomputable def D61 (m : ℕ) (P : ℂ[X]) : ℂ[X]:= -(X^2*derivative P)+(C (m : ℂ)*X - C (P.coeff (m - 1)))*P
lemma D62 {ι : Type*} (s:Finset ι) (v : ι → ℂ) (hs:1 ≤ s.card):(∏ i ∈ s,(X - C (v i))).coeff (s.card - 1)=-∑ i ∈ s,v i:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha];simp only [Nat.add_sub_cancel]
    by_cases h0:s=∅
    · subst h0;simp
    · have h1:1 ≤ s.card:=Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hmon:(∏ i ∈ s,(X - C (v i))).Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _;have h2:(∏ i ∈ s,(X - C (v i))).natDegree=s.card:=(by rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)];simp)
      rw [sub_mul,coeff_sub,coeff_C_mul]
      have hX:(X*∏ i ∈ s,(X - C (v i))).coeff s.card=(∏ i ∈ s,(X - C (v i))).coeff (s.card - 1):=by
        conv_lhs=>rw [show s.card=(s.card - 1)+1 by omega]
        rw [coeff_X_mul]
      have h3:(∏ i ∈ s,(X - C (v i))).coeff s.card=1:=(by rw [← h2];exact hmon.coeff_natDegree);rw [hX,ih h1,h3,mul_one];ring
lemma D63 {ι : Type*} (s:Finset ι) (v : ι → ℂ):∏ i ∈ s,(X - C (inl (v i)+inr ((v i)^2)))=(∏ i ∈ s,(X - C (v i))).map (inlHom ℂ ℂ)+C (eps:DualNumber ℂ)*(-(X^2*derivative (∏ i ∈ s,(X - C (v i))))+(C (s.card : ℂ)*X+C (∑ i ∈ s,v i))*(∏ i ∈ s,(X - C (v i)))).map
            (inlHom ℂ ℂ):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha,ih]
    set P : ℂ[X]:=∏ i ∈ s,(X - C (v i))
    set S : ℂ:=∑ i ∈ s,v i
    set R : ℂ[X]:= -(X^2*derivative P)+(C (s.card : ℂ)*X+C S)*P
    have h0:X - C (inl (v a)+inr ((v a)^2))=(X - C (v a)).map (inlHom ℂ ℂ) - C (eps:DualNumber ℂ)*(C ((v a)^2)).map (inlHom ℂ ℂ):=by
      simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,inlHom_apply,C_add,← C_mul];have h5:inr ((v a)^2)=(eps:DualNumber ℂ)*inl ((v a)^2):=(by ext <;> simp);rw [h5];ring
    have h6:(C (eps:DualNumber ℂ))*C (eps:DualNumber ℂ)=0:=by
      rw [← C_mul]
      have:(eps:DualNumber ℂ)*eps=0:=by ext <;> simp
      rw [this,map_zero]
    rw [h0]
    set A:(DualNumber ℂ)[X]:=(X - C (v a)).map (inlHom ℂ ℂ)
    set B:(DualNumber ℂ)[X]:=(C ((v a)^2)).map (inlHom ℂ ℂ)
    set E:(DualNumber ℂ)[X]:=C (eps:DualNumber ℂ)
    set P' : (DualNumber ℂ)[X]:=P.map (inlHom ℂ ℂ)
    set R' : (DualNumber ℂ)[X]:=R.map (inlHom ℂ ℂ)
    have h7:(A - E*B)*(P'+E*R')=((X - C (v a))*P).map (inlHom ℂ ℂ)+E*((X - C (v a))*R - C ((v a)^2)*P).map (inlHom ℂ ℂ):=by
      have h1:(A - E*B)*(P'+E*R')=A*P'+E*(A*R' - B*P') - (E*E)*(B*R'):=by
        rw [sub_mul,mul_add,mul_add,mul_sub];have h2:E*B*(E*R')=(E*E)*(B*R'):=(by rw [mul_assoc,mul_left_comm B E,← mul_assoc])
        have h3:A*(E*R')=E*(A*R'):=by rw [← mul_assoc,mul_comm A E,mul_assoc]
        have h4:E*B*P'=E*(B*P'):=by rw [mul_assoc]
        rw [h2,h3,h4]
        abel
      rw [h1,h6,zero_mul,sub_zero];simp only [A,B,P',R',Polynomial.map_mul,Polynomial.map_sub]
    rw [h7];congr 2;apply congr_arg (Polynomial.map (inlHom ℂ ℂ));have h8:derivative ((X - C (v a))*P)=P+(X - C (v a))*derivative P:=(by rw [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]);rw [h8];simp only [R,Nat.cast_add,Nat.cast_one,map_add,map_one,map_pow];ring
lemma D64 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ)
    {c:Fin (n - 1) → ℂ} (hc_inj:Function.Injective c)
    (hg:D8 n (D0 a)=∏ i:Fin (n - 1),(X - C (c i))) :
    let p:=D0 a;let R:=p^2 % derivative p;let pd:(DualNumber ℂ)[X]:=p.map (inlHom ℂ ℂ)+C eps*R.map (inlHom ℂ ℂ);let gd:(DualNumber ℂ)[X]:=(D8 n p).map (inlHom ℂ ℂ)+C eps*(D8 n R).map (inlHom ℂ ℂ)
    ∀ k : ℕ,(((aeval (D15 (n - 1) gd) pd).charpoly).coeff k).snd=(D61 (n - 1) (D26 a)).coeff k:=by
  intro p R pd gd k
  set g:=D8 n p
  have hg_mon:g.Monic:=D12 hn (D4 hn a) (D3 hn a);have h0:g.natDegree=n - 1:=D13 hn (D4 hn a) (D3 hn a);have h3:R=p^2 %ₘ g:=(by dsimp only [R,g,p];rw [Polynomial.mod_def,← D11 hn (D4 hn a) (D3 hn a)])
  have h4:R.natDegree < n - 1:=by
    rw [h3]
    by_cases h5:p^2 %ₘ g=0
    · rw [h5,natDegree_zero];omega
    · have h6:(p^2 %ₘ g).degree < g.degree:=degree_modByMonic_lt (p^2) hg_mon;rw [← h0];exact (natDegree_lt_iff_degree_lt h5).mpr (by rwa [← degree_eq_natDegree hg_mon.ne_zero])
  have h7:(D8 n R).natDegree < n - 1:=by
    have h1:(D8 n R).natDegree ≤ (derivative R).natDegree:=(by rw [D8];exact natDegree_C_mul_le _ _);have h2:(derivative R).natDegree ≤ R.natDegree - 1:=natDegree_derivative_le R;omega
  have h8:Function.Injective (inlHom ℂ ℂ):=TrivSqZeroExt.inl_injective
  have h9:gd.Monic:=by
    have hgm:(g.map (inlHom ℂ ℂ)).natDegree=n - 1:=(by rw [natDegree_map_eq_of_injective h8 _,h0])
    have h6:(C (eps:DualNumber ℂ)*(D8 n R).map (inlHom ℂ ℂ)).natDegree < (g.map (inlHom ℂ ℂ)).natDegree:=by
      rw [hgm]
      calc (C (eps:DualNumber ℂ)*(D8 n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((D8 n R).map (inlHom ℂ ℂ)).natDegree:=natDegree_C_mul_le _ _
        _ = (D8 n R).natDegree:=natDegree_map_eq_of_injective h8 _
        _ < n - 1:=h7
    exact (hg_mon.map (inlHom ℂ ℂ)).add_of_left (degree_lt_degree h6)
  have h11:gd.natDegree=n - 1:=by
    have hgm:(g.map (inlHom ℂ ℂ)).natDegree=n - 1:=(by rw [natDegree_map_eq_of_injective h8 _,h0])
    have h6:(C (eps:DualNumber ℂ)*(D8 n R).map (inlHom ℂ ℂ)).natDegree < (g.map (inlHom ℂ ℂ)).natDegree:=by
      rw [hgm]
      calc (C (eps:DualNumber ℂ)*(D8 n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((D8 n R).map (inlHom ℂ ℂ)).natDegree:=natDegree_C_mul_le _ _
        _ = (D8 n R).natDegree:=natDegree_map_eq_of_injective h8 _
        _ < n - 1:=h7
    dsimp only [gd];rw [natDegree_add_eq_left_of_natDegree_lt h6,hgm]
  have h12:∀ i:Fin (n - 1),g.eval (c i)=0:=(by intro i;rw [show g=∏ j:Fin (n - 1),(X - C (c j)) from hg,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have h13:∀ i:Fin (n - 1),g.derivative.eval (c i) ≠ 0:=by
    intro i;rw [show g=∏ j:Fin (n - 1),(X - C (c j)) from hg,derivative_prod_finset,eval_finsetSum];rw [Finset.sum_eq_single i]
    · simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,eval_prod];rw [Finset.prod_ne_zero_iff];intro j hj;have hji:j ≠ i:=(Finset.mem_erase.mp hj).1;simp only [eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr (fun h=>hji (hc_inj h.symm))
    · intro j _ hji;rw [eval_mul,eval_prod];have h14:i ∈ univ.erase j:=Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ i⟩;have hz:∏ l ∈ univ.erase j,(X - C (c l)).eval (c i)=0:=Finset.prod_eq_zero h14 (by simp);rw [hz,zero_mul]
    · intro h;exact absurd (Finset.mem_univ i) h
  let δ : Fin (n - 1) → ℂ:=fun i=> -((D8 n R).eval (c i) / g.derivative.eval (c i));let cd:Fin (n - 1) → DualNumber ℂ:=fun i=>inl (c i)+inr (δ i)
  have h15:∀ i:Fin (n - 1),gd.eval (cd i)=0:=by
    intro i;dsimp only [gd,cd];rw [eval_add,D55,D56,h12 i]
    ext
    · simp
    · simp only [snd_add,snd_inl,snd_inr,zero_add,δ,snd_zero];rw [neg_mul,div_mul_cancel₀ _ (h13 i),neg_add_cancel]
  have h16:IsUnit (vandermonde cd).det:=by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have h17:fst (vandermonde cd).det=(vandermonde c).det:=by
      have h18:(vandermonde cd).map (TrivSqZeroExt.fstHom ℂ ℂ ℂ)=vandermonde c:=(by ext i j;simp only [Matrix.map_apply,vandermonde_apply,map_pow,fstHom_apply,cd,fst_add,fst_inl,fst_inr,add_zero]);rw [← h18];exact AlgHom.map_det (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (vandermonde cd)
    rw [h17];exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hc_inj)
  have h19:=D24 cd gd h9 h11 h15 h16 pd
  have h20:∀ i:Fin (n - 1),pd.eval (cd i)=inl (p.eval (c i))+inr ((p.eval (c i))^2):=by
    intro i;dsimp only [pd,cd];rw [eval_add,D55,D56];have h21:p.derivative.eval (c i)=0:=(by have h1:=h12 i;dsimp only [g,D8] at h1;rw [eval_mul,eval_C] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))));have h22:R.eval (c i)=(p.eval (c i))^2:=(by have h23:=modByMonic_add_div (p^2) g;have he:=congr_arg (eval (c i)) h23;rw [eval_add,eval_mul,h12 i,zero_mul,add_zero,eval_pow] at he;rw [h3,he]);rw [h21,mul_zero,h22];ext <;> simp
  simp_rw [h20] at h19;rw [h19,D63];have hcp:D26 a=∏ i:Fin (n - 1),(X - C (p.eval (c i))):=D60 hn (D4 hn a) (D3 hn a) hg;rw [hcp];have h25:(∏ i:Fin (n - 1),(X - C (p.eval (c i)))).coeff (n - 1 - 1)=-∑ i:Fin (n - 1),p.eval (c i):=(by have:=D62 univ (fun i:Fin (n - 1)=>p.eval (c i)) (by simp;omega);simpa using this);rw [coeff_add,coeff_map,coeff_C_mul,coeff_map];simp only [inlHom_apply,snd_add,snd_inl,zero_add,DualNumber.snd_mul,fst_eps,snd_eps,zero_mul,one_mul,fst_inl,card_univ,Fintype.card_fin];simp only [D61,h25,map_neg,sub_neg_eq_add]
lemma D65 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) (k : ℕ):fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k) a (D27 a)=(D61 (n - 1) (D26 a)).coeff k:=by
  obtain ⟨c,hc⟩:=D59
    (D12 hn (D4 hn a) (D3 hn a))
    (D13 hn (D4 hn a) (D3 hn a))
  obtain ⟨N,hN⟩:=D57 c
  let h4 : ℕ → Fin (n - 1) → ℂ:=fun j i =>
    c i+((1 / ((j+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let h5 : ℕ → ℂ[X]:=fun j=>∏ i:Fin (n - 1),(X - C (h4 j i))
  let h6 : ℕ → Fin (n - 1) → ℂ:=fun j r =>
    if (r : ℕ)=0 then a ⟨0,by omega⟩
    else (n : ℂ) / ((r : ℕ) : ℂ)*(h5 j).coeff ((r : ℕ) - 1)
  have h7:∑ i:Fin (n - 1),((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)=0:=by
    rw [Finset.sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h8:(∑ i:Fin (n - 1),(i : ℂ))=((n - 1 : ℕ) : ℂ)*((n - 1 - 1 : ℕ) : ℂ) / 2:=by
      have h:=Finset.sum_range_id (n - 1);have h2:2*(∑ i ∈ range (n - 1),i)=(n - 1)*(n - 1 - 1):=(by rw [h,Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd])
      have h3:(2 : ℂ)*(∑ i:Fin (n - 1),(i : ℂ))=((n - 1 : ℕ) : ℂ)*((n - 1 - 1 : ℕ) : ℂ):=by
        rw [Fin.sum_univ_eq_sum_range (fun i=>(i : ℂ))]
        have h9:((2*∑ i ∈ range (n - 1),i : ℕ) : ℂ)=(((n - 1)*(n - 1 - 1) : ℕ) : ℂ) :=
          congr_arg Nat.cast h2
        push_cast at h9;exact h9
      linear_combination h3 / 2
    rw [h8];ring
  have h10:∑ i:Fin (n - 1),c i=0:=(by have h1:=D62 univ c (by simp;omega);simp only [card_univ,Fintype.card_fin] at h1;rw [← hc,D14,Nat.sub_add_cancel (by omega:1 ≤ n - 1)] at h1;have h2:(D0 a).coeff (n - 1)=0:=D5 hn a;rw [h2,zero_mul,mul_zero] at h1;exact neg_eq_zero.mp h1.symm)
  have h11:∀ j,(h5 j).coeff (n - 1 - 1)=0:=by
    intro j;have h1:=D62 univ (h4 j) (by simp;omega);simp only [card_univ,Fintype.card_fin] at h1;rw [h1];have h12:∑ i:Fin (n - 1),h4 j i=0:=(by simp only [h4,Finset.sum_add_distrib,← Finset.mul_sum,h10,h7,mul_zero,add_zero]);rw [h12,neg_zero]
  have h13:∀ j,D8 n (D0 (h6 j))=h5 j:=by
    intro j;have hg_mon:(h5 j).Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _;have h14:(h5 j).natDegree=n - 1:=(by rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)];simp);apply Polynomial.ext;intro r;rw [D14,D2 hn]
    by_cases hr:r+1=n
    · have hrm:r=n - 1:=by omega
      subst hrm
      have h1:(n - 1+1 : ℕ)=n:=by omega
      have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);simp only [h1,ite_true,one_mul,inv_mul_cancel₀ hn0];rw [← h14,hg_mon.coeff_natDegree]
    · by_cases hr1:r+1 < n - 1
      · simp only [hr,hr1,dite_true,ite_false,h6]
        have h18:r+1 ≠ 0:=Nat.succ_ne_zero r;simp only [h18,ite_false,Nat.add_sub_cancel];have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have hr0:((r+1 : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr h18;field_simp
      · by_cases h20:r=n - 1 - 1
        · subst h20;simp only [hr,hr1,dite_false,ite_false,zero_mul,mul_zero];exact (h11 j).symm
        · have hgt:(h5 j).natDegree < r:=by omega
          simp only [hr,hr1,dite_false,ite_false,zero_mul,mul_zero];exact (coeff_eq_zero_of_natDegree_lt hgt).symm
  have h22:∀ i:Fin (n - 1),Filter.Tendsto (fun j : ℕ=>h4 j i) Filter.atTop (nhds (c i)):=by
    intro i;have h0:Filter.Tendsto (fun j : ℕ=>(1 : ℝ) / ((j+1 : ℕ) : ℝ)) Filter.atTop (nhds 0):=(by have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ);simpa [Nat.cast_add,Nat.cast_one] using h);have h1:Filter.Tendsto (fun j : ℕ=>((1 / ((j+1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0):=(by have h:=(Complex.continuous_ofReal.tendsto 0).comp h0;simpa [Function.comp_def] using h);simpa [h4] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have h23:∀ r : ℕ,Filter.Tendsto (fun j : ℕ=>(h5 j).coeff r) Filter.atTop
      (nhds ((D8 n (D0 a)).coeff r)):=by
    intro r
    have Y19:Continuous (fun v:Fin (n - 1) → ℂ=>(∏ i:Fin (n - 1),(X - C (v i))).coeff r):=by
      refine (D30 univ (fun l _ s=>?_) r).continuous;simp_rw [coeff_sub,coeff_X,coeff_C]
      exact contDiff_const.sub
        (by split_ifs <;> [exact contDiff_apply ℂ ℂ l;exact contDiff_const])
    have h24:=(Y19.tendsto c).comp (tendsto_pi_nhds.mpr h22)
    rwa [← hc] at h24
  have h25:Filter.Tendsto h6 Filter.atTop (nhds a):=by
    rw [tendsto_pi_nhds];intro r
    by_cases hr0:(r : ℕ)=0
    · have hr' : r=⟨0,by omega⟩:=Fin.ext hr0
      rw [hr'];simp only [h6,ite_true];exact tendsto_const_nhds
    · simp only [h6,hr0,ite_false]
      have h24:=(tendsto_const_nhds (x:=(n : ℂ) / ((r : ℕ) : ℂ))).mul (h23 ((r : ℕ) - 1))
      have h26:(n : ℂ) / ((r : ℕ) : ℂ)*(D8 n (D0 a)).coeff ((r : ℕ) - 1)=a r:=by
        rw [D14,Nat.sub_add_cancel (by omega:1 ≤ (r : ℕ)),D2 hn]
        have h1:(r : ℕ) ≠ n:=by omega
        simp only [h1,ite_false,r.isLt,dite_true,Fin.eta];have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have hr0' : ((r : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hr0;field_simp
      rwa [h26] at h24
  have h27:∀ b:Fin (n - 1) → ℂ,
      let pb:=D0 b;let Rb:=pb^2 % derivative pb;let pbd:(DualNumber ℂ)[X]:=pb.map (inlHom ℂ ℂ)+C eps*Rb.map (inlHom ℂ ℂ);let gbd:(DualNumber ℂ)[X]:=(D8 n pb).map (inlHom ℂ ℂ)+C eps*(D8 n Rb).map (inlHom ℂ ℂ)
      (((aeval (D15 (n - 1) gbd) pbd).charpoly).coeff k).snd=fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k) b (D27 b):=by
    intro b pb Rb pbd gbd;have h28:Function.Injective (inlHom ℂ ℂ):=TrivSqZeroExt.inl_injective
    have h29:Rb.natDegree < n - 1:=by
      have h30:Rb=pb^2 %ₘ D8 n pb:=(by dsimp only [Rb,pb];rw [Polynomial.mod_def,← D11 hn (D4 hn b) (D3 hn b)]);rw [h30]
      by_cases h31:pb^2 %ₘ D8 n pb=0
      · rw [h31,natDegree_zero];omega
      · have hmon:=D12 hn (D4 hn b) (D3 hn b)
        have h32:=D13 hn (D4 hn b) (D3 hn b);have hlt:(pb^2 %ₘ D8 n pb).degree < (D8 n pb).degree:=degree_modByMonic_lt (pb^2) hmon;rw [← h32];exact (natDegree_lt_iff_degree_lt h31).mpr (by rwa [← degree_eq_natDegree hmon.ne_zero])
    have h34:∀ r : ℕ,Rb.coeff r=if h:r < n - 1 then D27 b ⟨r,h⟩ else 0:=by
      intro r
      split_ifs with h
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have h35:∀ r : ℕ,D41 (fun t : ℝ=>(D0 (b+(t : ℂ) • D27 b)).coeff r) (pbd.coeff r):=by
      intro r;dsimp only [pbd,pb];rw [coeff_add,coeff_map,coeff_C_mul,coeff_map,inlHom_apply,h34,D2 hn];simp_rw [D2 hn]
      by_cases h1:r=n
      · have h2' : ¬ n < n - 1:=by omega
        simp only [h1,ite_true,h2',dite_false,map_zero,mul_zero,add_zero];exact D42 1
      · by_cases h2:r < n - 1
        · simp only [h1,ite_false,h2,dite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,inlHom_apply];have heq:inl (b ⟨r,h2⟩)+eps*inl (D27 b ⟨r,h2⟩)=inl (b ⟨r,h2⟩)+inr (D27 b ⟨r,h2⟩):=(by ext <;> simp);rw [heq];exact D43 (b ⟨r,h2⟩) (D27 b ⟨r,h2⟩)
        · simp only [h1,ite_false,h2,dite_false,map_zero,mul_zero,add_zero];exact D42 0
    have h37:∀ i j:Fin (n - 1),D41 (fun t : ℝ=>D15 (n - 1) (D8 n (D0 (b+(t : ℂ) • D27 b))) i j) (D15 (n - 1) gbd i j):=by
      intro i j;simp only [D15,of_apply]
      split_ifs
      · refine D45 ?_
        dsimp only [gbd,pb];rw [coeff_add,coeff_map,coeff_C_mul,coeff_map];simp_rw [D14];have h38:=D47 (D42 (n : ℂ)⁻¹) (D47 (h35 ((i : ℕ)+1)) (D42 (((i : ℕ)+1 : ℕ) : ℂ)));have heq:inl (n : ℂ)⁻¹*(pbd.coeff ((i : ℕ)+1)*inl (((i : ℕ)+1 : ℕ) : ℂ))=inlHom ℂ ℂ ((n : ℂ)⁻¹*((D0 b).coeff ((i : ℕ)+1)*(((i : ℕ)+1 : ℕ) : ℂ)))+eps*inlHom ℂ ℂ ((n : ℂ)⁻¹*(Rb.coeff ((i : ℕ)+1)*(((i : ℕ)+1 : ℕ) : ℂ))):=(by dsimp only [pbd,pb];rw [coeff_add,coeff_map,coeff_C_mul,coeff_map];ext <;> simp [inlHom_apply])
        rwa [heq] at h38
      · exact D42 1
      · exact D42 0
    have h39:pbd.natDegree ≤ n:=by
      calc pbd.natDegree
          ≤ max (pb.map (inlHom ℂ ℂ)).natDegree
              (C (eps:DualNumber ℂ)*Rb.map (inlHom ℂ ℂ)).natDegree:=natDegree_add_le _ _
        _ ≤ n:=by
            apply max_le
            · rw [natDegree_map_eq_of_injective h28 _,D3 hn b]
            · calc (C (eps:DualNumber ℂ)*Rb.map (inlHom ℂ ℂ)).natDegree
                  ≤ (Rb.map (inlHom ℂ ℂ)).natDegree:=natDegree_C_mul_le _ _
                _ = Rb.natDegree:=natDegree_map_eq_of_injective h28 _
                _ ≤ n:=by omega
    have hlift_cp:=D51
      (D54 h37 h35 (fun t=>le_of_eq (D3 hn _)) h39) k
    have hderiv_line:HasDerivAt (fun t : ℝ=>(D26 (b+(t : ℂ) • D27 b)).coeff k) (((aeval (D15 (n - 1) gbd) pbd).charpoly).coeff k).snd 0:=hlift_cp.2
    have h40:HasDerivAt (fun t : ℝ=>(D26 (b+(t : ℂ) • D27 b)).coeff k) (fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k) b (D27 b)) 0:=by
      have hfd:=((D38 hn k b).hasFDerivAt).restrictScalars ℝ;have h41:HasDerivAt (fun t : ℝ=>b+(t : ℂ) • D27 b) (D27 b) 0:=(by have h1:HasDerivAt (fun t : ℝ=>(t : ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt;have h2:HasDerivAt (fun t : ℝ=>(t : ℂ) • D27 b) ((1 : ℂ) • D27 b) 0:=h1.smul_const (D27 b);simpa [one_smul] using h2.const_add b)
      have hb0:b+((0 : ℝ) : ℂ) • D27 b=b:=by simp
      rw [← hb0] at hfd;have h43:=hfd.comp_hasDerivAt 0 h41;rw [hb0] at h43;exact h43
    exact hderiv_line.unique h40
  have hcont_LHS:Continuous (fun b:Fin (n - 1) → ℂ =>
      fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k) b (D27 b)):=by
    have hdiff_cp:ContDiff ℂ 1 (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k):=(D37 hn k).of_le (by norm_num)
    have h44:Continuous (fun b:Fin (n - 1) → ℂ =>
        fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k) b) :=
      hdiff_cp.continuous_fderiv (by simp)
    exact Continuous.clm_apply h44 (D40 hn).continuous
  have hcont_RHS:Continuous (fun b:Fin (n - 1) → ℂ=>(D61 (n - 1) (D26 b)).coeff k):=by
    have h1:∀ r,Continuous (fun b:Fin (n - 1) → ℂ=>(D26 b).coeff r):=fun r=>(D38 hn r).continuous
    have h45:(fun b:Fin (n - 1) → ℂ=>(D61 (n - 1) (D26 b)).coeff k)=fun b =>
          -((X^2*derivative (D26 b)).coeff k) +
          ((C ((n - 1 : ℕ) : ℂ)*X - C ((D26 b).coeff (n - 1 - 1)))*D26 b).coeff k:=by
      ext b;simp [D61]
    rw [h45];have h46:∀ r,Continuous (fun b:Fin (n - 1) → ℂ=>(derivative (D26 b)).coeff r):=(by intro r;simp_rw [coeff_derivative];exact (h1 (r+1)).mul continuous_const);have h38:∀ {p q:(Fin (n - 1) → ℂ) → ℂ[X]},(∀ r,Continuous (fun b=>(p b).coeff r)) → (∀ r,Continuous (fun b=>(q b).coeff r)) → ∀ r,Continuous (fun b=>(p b*q b).coeff r):=(by intro p q hp hq r;simp_rw [coeff_mul];exact continuous_finsetSum _ fun ij _=>(hp ij.1).mul (hq ij.2));refine (h38 (fun _=>continuous_const) h46 k).neg.add (h38 (fun r=>?_) h1 k);simp_rw [coeff_sub,coeff_C_mul,coeff_X,coeff_C];exact continuous_const.sub (by split_ifs <;> [exact h1 (n - 1 - 1);exact continuous_const])
  have hLimL:=(hcont_LHS.tendsto a).comp h25;have h47:=(hcont_RHS.tendsto a).comp h25
  have hLimL' : Filter.Tendsto (fun j=>(D61 (n - 1) (D26 (h6 j))).coeff k)
      Filter.atTop (nhds (fderiv ℂ (fun x=>(D26 x).coeff k) a (D27 a))):=by
    refine hLimL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    dsimp only [Function.comp_def];rw [← h27 (h6 j)];exact D64 hn (h6 j) (hN j hj) (h13 j) k
  exact tendsto_nhds_unique hLimL' h47
end CriticalPolyAndDualIdentity
section CriticalCompactness
lemma D66 {p : ℂ[X]} (hp:p ≠ 0) {ξ : ℂ} (hpos:1 ≤ p.rootMultiplicity ξ):p.derivative.rootMultiplicity ξ=p.rootMultiplicity ξ - 1:=by
  set k:=p.rootMultiplicity ξ
  obtain ⟨q,h4,h5⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp ξ;have h0:q.eval ξ ≠ 0:=(by intro h;exact h5 (dvd_iff_isRoot.mpr h))
  have hp' : p.derivative=(X - C ξ)^(k - 1)*(C (k : ℂ)*q+(X - C ξ)*q.derivative):=by
    rw [h4,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one];have h1:(X - C ξ)^k=(X - C ξ)^(k - 1)*(X - C ξ):=(by rw [← pow_succ,Nat.sub_add_cancel hpos])
    conv_lhs=>rw [h1]
    ring
  have h2:(C (k : ℂ)*q+(X - C ξ)*q.derivative).eval ξ ≠ 0:=(by simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X,sub_self,zero_mul,add_zero];exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) h0);have h3:C (k : ℂ)*q+(X - C ξ)*q.derivative ≠ 0:=(by intro h;rw [h,eval_zero] at h2;exact h2 rfl);rw [hp',rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) h3),rootMultiplicity_X_sub_C_pow,rootMultiplicity_eq_zero_iff.mpr (fun hr=>absurd hr h2),add_zero]
lemma D67 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0) (hcv:∀ c : ℂ,p.derivative.IsRoot c → p.eval c=0):p=X^n:=by
  have h2:p ≠ 0:=hm.ne_zero;have h3:p.derivative.natDegree=n - 1:=D9 hn hm hd;have h4:p.derivative ≠ 0:=(by intro h;rw [h,natDegree_zero] at h3;omega)
  have hsp:p.Splits:=IsAlgClosed.splits p;have hsp' : p.derivative.Splits:=IsAlgClosed.splits p.derivative;let S:Finset ℂ:=p.roots.toFinset;have h5:∑ ξ ∈ S,p.rootMultiplicity ξ=n:=(by have h1:∑ ξ ∈ S,Multiset.count ξ p.roots=p.roots.card:=Multiset.toFinset_sum_count_eq p.roots;simp_rw [count_roots] at h1;rw [h1,← hd];exact hsp.natDegree_eq_card_roots.symm)
  have h6:p.derivative.roots.toFinset ⊆ S:=(by intro c hc';rw [Multiset.mem_toFinset,mem_roots h4] at hc';rw [Multiset.mem_toFinset,mem_roots h2];exact hcv c hc')
  have hsum_p' : ∑ ξ ∈ S,p.derivative.rootMultiplicity ξ=n - 1:=by
    have h1:∑ ξ ∈ p.derivative.roots.toFinset,p.derivative.rootMultiplicity ξ=n - 1:=(by have h0:∑ ξ ∈ p.derivative.roots.toFinset,Multiset.count ξ p.derivative.roots=p.derivative.roots.card:=Multiset.toFinset_sum_count_eq p.derivative.roots;simp_rw [count_roots] at h0;rw [h0,← h3];exact hsp'.natDegree_eq_card_roots.symm);rw [← h1];apply (Finset.sum_subset h6 _).symm;intro ξ _ h14;rw [Multiset.mem_toFinset,mem_roots h4] at h14;exact rootMultiplicity_eq_zero_iff.mpr (fun hr=>absurd hr h14)
  have h7:∀ ξ ∈ S,1 ≤ p.rootMultiplicity ξ:=(by intro ξ hξ;rw [Multiset.mem_toFinset,mem_roots h2] at hξ;exact Nat.pos_of_ne_zero (fun h=>h2 (rootMultiplicity_eq_zero_iff.mp h hξ)));have h8:∑ ξ ∈ S,p.derivative.rootMultiplicity ξ+S.card=∑ ξ ∈ S,p.rootMultiplicity ξ:=(by have h9:∑ ξ ∈ S,p.derivative.rootMultiplicity ξ=∑ ξ ∈ S,(p.rootMultiplicity ξ - 1):=sum_congr rfl fun ξ hξ=>D66 h2 (h7 ξ hξ);rw [h9];have h10:∑ ξ ∈ S,((p.rootMultiplicity ξ - 1)+1)=∑ ξ ∈ S,p.rootMultiplicity ξ:=sum_congr rfl fun ξ hξ=>Nat.sub_add_cancel (h7 ξ hξ);rw [Finset.sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h10;exact h10);rw [hsum_p',h5] at h8
  have h11:S.card=1:=by omega
  obtain ⟨ξ,hS⟩:=Finset.card_eq_one.mp h11;have h12:p.rootMultiplicity ξ=n:=(by rw [hS,Finset.sum_singleton] at h5;exact h5)
  have h13:p.roots=Multiset.replicate n ξ:=by
    ext z;rw [count_roots,Multiset.count_replicate]
    by_cases hz:z=ξ
    · subst hz;simp [h12]
    · have h14:z ∉ S:=by rw [hS,Finset.mem_singleton];exact hz
      rw [Multiset.mem_toFinset,mem_roots h2] at h14;simp [Ne.symm hz,rootMultiplicity_eq_zero_iff.mpr (fun hr=>absurd hr h14)]
  have h15:p=(X - C ξ)^n:=(by rw [hsp.eq_prod_roots_of_monic hm,h13,Multiset.map_replicate,Multiset.prod_replicate]);have h16:((X - C ξ)^n).coeff (n - 1)=-(n : ℂ)*ξ:=(by have h1:=D62 (univ:Finset (Fin n)) (fun _=>ξ) (by simp;omega);simp only [Finset.prod_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1;rw [h1];ring);rw [h15,h16] at hc
  have hξ0 : ξ=0:=(by have hne : -(n : ℂ) ≠ 0:=neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega));exact (mul_eq_zero.mp hc).resolve_left hne);rw [h15,hξ0,map_zero,sub_zero]
lemma D68 {n : ℕ} (hn:2 ≤ n) {M : ℝ} (hM:0 ≤ M):∃ R : ℝ,0 < R ∧ ∀ a:Fin (n - 1) → ℂ,(∀ c : ℂ,(D0 a).derivative.IsRoot c → ‖(D0 a).eval c‖ ≤ M) → ‖a‖ ≤ R:=by
  by_contra hcontra
  push Not at hcontra
  have h3:∀ k : ℕ,∃ a:Fin (n - 1) → ℂ,(∀ c : ℂ,(D0 a).derivative.IsRoot c → ‖(D0 a).eval c‖ ≤ M) ∧ ((k+1 : ℕ) : ℝ)^n < ‖a‖:=(by intro k;exact hcontra (((k+1 : ℕ) : ℝ)^n) (by positivity))
  choose aseq ha_cv ha_norm using h3
  have h4:(univ:Finset (Fin (n - 1))).Nonempty:=⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let h5 : ℕ → ℝ:=fun k =>
    univ.sup' h4 (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have h6:∀ k : ℕ,((k+1 : ℕ) : ℝ) < h5 k:=by
    intro k
    have h7:∃ j:Fin (n - 1),((k+1 : ℕ) : ℝ)^n < ‖aseq k j‖:=by
      by_contra hall
      push Not at hall
      have h8:‖aseq k‖ ≤ ((k+1 : ℕ) : ℝ)^n:=(pi_norm_le_iff_of_nonneg (by positivity)).mpr hall;linarith [ha_norm k]
    obtain ⟨j,hj⟩:=h7;have h9:‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ h5 k:=Finset.le_sup' (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ))) (Finset.mem_univ j)
    have h10:(1 : ℝ) ≤ ((k+1 : ℕ) : ℝ):=by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have h11:((k+1 : ℕ) : ℝ)^(n - (j : ℕ)) ≤ ((k+1 : ℕ) : ℝ)^n:=pow_le_pow_right₀ h10 (Nat.sub_le n j);have h12:((k+1 : ℕ) : ℝ)^(n - (j : ℕ)) < ‖aseq k j‖:=lt_of_le_of_lt h11 hj
    have h13:(0 : ℝ) < 1 / ((n - (j : ℕ) : ℕ) : ℝ):=by
      have:0 < n - (j : ℕ):=by omega
      positivity
    have h14:(((k+1 : ℕ) : ℝ)^(n - (j : ℕ)))^(1 / ((n - (j : ℕ) : ℕ) : ℝ)) < ‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)):=Real.rpow_lt_rpow (by positivity) h12 h13
    have h15:(((k+1 : ℕ) : ℝ)^(n - (j : ℕ)))^(1 / ((n - (j : ℕ) : ℕ) : ℝ))=((k+1 : ℕ) : ℝ):=(by rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)];have h16:((n - (j : ℕ) : ℕ) : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);rw [mul_one_div_cancel h16,Real.rpow_one]);rw [h15] at h14;exact lt_of_lt_of_le h14 h9
  have h17:∀ k : ℕ,0 < h5 k:=fun k=>lt_trans (by positivity) (h6 k)
  let h18 : ℕ → Fin (n - 1) → ℂ:=fun k j =>
    (((h5 k^(n - (j : ℕ)))⁻¹ : ℝ) : ℂ)*aseq k j
  have h19:∀ k : ℕ,h18 k ∈ Metric.sphere (0:Fin (n - 1) → ℂ) 1:=by
    intro k;rw [mem_sphere_zero_iff_norm];apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j;simp only [h18,norm_mul,norm_real,norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos (h17 k) _))];have h9:‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ h5 k:=Finset.le_sup' (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ))) (Finset.mem_univ j)
      have h20:‖aseq k j‖ ≤ h5 k^(n - (j : ℕ)):=by
        have h1:=Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h9
          (Nat.cast_nonneg (n - (j : ℕ)))
        rw [← Real.rpow_mul (norm_nonneg _),Real.rpow_natCast] at h1;have h16:((n - (j : ℕ) : ℕ) : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
        rwa [one_div_mul_cancel h16,Real.rpow_one] at h1
      rw [inv_mul_le_iff₀ (pow_pos (h17 k) _),mul_one];exact h20
    · obtain ⟨j₀,_,hj₀⟩:=Finset.exists_mem_eq_sup' h4
        (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)))
      have h21:‖h18 k j₀‖=1:=by
        simp only [h18,norm_mul,norm_real,norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos (h17 k) _))]
        have h20:‖aseq k j₀‖=h5 k^(n - (j₀ : ℕ)):=by
          have h1:(‖aseq k j₀‖^(1 / ((n - (j₀ : ℕ) : ℕ) : ℝ)))^((n - (j₀ : ℕ) : ℕ) : ℝ)=h5 k^((n - (j₀ : ℕ) : ℕ) : ℝ):=by rw [← hj₀]
          rw [← Real.rpow_mul (norm_nonneg _),Real.rpow_natCast] at h1;have h16:((n - (j₀ : ℕ) : ℕ) : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
          rwa [one_div_mul_cancel h16,Real.rpow_one] at h1
        rw [h20,inv_mul_cancel₀ (ne_of_gt (pow_pos (h17 k) _))]
      rw [← h21];exact norm_le_pi_norm (h18 k) j₀
  obtain ⟨b,h47,φ,hφ_mono,hφ_tend⟩:=(isCompact_sphere (0:Fin (n - 1) → ℂ) 1).tendsto_subseq h19
  have h22:∀ k : ℕ,∀ c : ℂ,(D0 (h18 k)).derivative.IsRoot c → ‖(D0 (h18 k)).eval c‖ ≤ (h5 k^n)⁻¹*M:=by
    intro k c hc
    have h23:∀ z : ℂ,(D0 (h18 k)).eval z=((h5 k : ℂ)^n)⁻¹*(D0 (aseq k)).eval ((h5 k : ℂ)*z):=by
      intro z;simp only [D0,eval_add,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C,mul_pow,mul_add,Finset.mul_sum];have hK0:(h5 k : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (h17 k));congr 1
      · field_simp
      · apply sum_congr rfl
        intro j _;simp only [h18,Complex.ofReal_inv,Complex.ofReal_pow]
        have h25:n=(n - (j : ℕ))+(j : ℕ):=by omega
        calc ((h5 k : ℂ)^(n - (j : ℕ)))⁻¹*aseq k j*z^(j : ℕ)
            = ((h5 k : ℂ)^(n - (j : ℕ))*(h5 k : ℂ)^(j : ℕ))⁻¹*(aseq k j*((h5 k : ℂ)^(j : ℕ)*z^(j : ℕ))):=by field_simp
          _ = ((h5 k : ℂ)^n)⁻¹*(aseq k j*((h5 k : ℂ)^(j : ℕ)*z^(j : ℕ))):=by
                rw [← pow_add,← h25]
    have h26:∀ z : ℂ,(D0 (h18 k)).derivative.eval z=((h5 k : ℂ)^(n - 1))⁻¹*(D0 (aseq k)).derivative.eval ((h5 k : ℂ)*z):=by
      intro z;have hK0:(h5 k : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (h17 k));have hd1:HasDerivAt (fun w : ℂ=>(D0 (h18 k)).eval w) ((D0 (h18 k)).derivative.eval z) z:=Polynomial.hasDerivAt (D0 (h18 k)) z;have hd2:HasDerivAt (fun w : ℂ=>((h5 k : ℂ)^n)⁻¹*(D0 (aseq k)).eval ((h5 k : ℂ)*w)) (((h5 k : ℂ)^n)⁻¹*((D0 (aseq k)).derivative.eval ((h5 k : ℂ)*z)*(h5 k : ℂ))) z:=(by have h28:HasDerivAt (fun w : ℂ=>(h5 k : ℂ)*w) ((h5 k : ℂ)*1) z:=(hasDerivAt_id z).const_mul (h5 k : ℂ);rw [mul_one] at h28;exact ((Polynomial.hasDerivAt (D0 (aseq k)) ((h5 k : ℂ)*z)).comp z h28).const_mul _)
      have h29:(fun w : ℂ=>(D0 (h18 k)).eval w)=fun w : ℂ=>((h5 k : ℂ)^n)⁻¹*(D0 (aseq k)).eval ((h5 k : ℂ)*w) :=
        funext h23
      rw [h29] at hd1;have h30:=hd1.unique hd2;rw [h30];have h20:(h5 k : ℂ)^n=(h5 k : ℂ)^(n - 1)*(h5 k : ℂ):=(by rw [← pow_succ,Nat.sub_add_cancel (by omega:1 ≤ n)]);rw [h20];field_simp
    have h31:(D0 (aseq k)).derivative.IsRoot ((h5 k : ℂ)*c):=(by rw [IsRoot] at hc ⊢;rw [h26 c] at hc;have h16:((h5 k : ℂ)^(n - 1))⁻¹ ≠ 0:=inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (h17 k))));exact (mul_eq_zero.mp hc).resolve_left h16);rw [h23 c,norm_mul,norm_inv,norm_pow,norm_real,norm_of_nonneg (le_of_lt (h17 k))];exact mul_le_mul_of_nonneg_left (ha_cv k _ h31) (inv_nonneg.mpr (pow_nonneg (le_of_lt (h17 k)) _))
  have h32:D26 b=X^(n - 1):=by
    apply Polynomial.ext;intro r
    have h33:Filter.Tendsto (fun k=>(D26 (h18 (φ k))).coeff r) Filter.atTop
        (nhds ((D26 b).coeff r)) :=
      ((D38 hn r).continuous.tendsto b).comp hφ_tend
    have h34:Filter.Tendsto (fun k=>(D26 (h18 (φ k))).coeff r) Filter.atTop
        (nhds ((X^(n - 1) : ℂ[X]).coeff r)):=by
      have h35:∀ k : ℕ,∃ v:Fin (n - 1) → ℂ,D26 (h18 (φ k))=∏ i:Fin (n - 1),(X - C (v i)) ∧ ∀ i,‖v i‖ ≤ (((φ k+1 : ℕ) : ℝ)^n)⁻¹*M:=by
        intro k
        obtain ⟨c,hc⟩:=D59
          (D12 hn (D4 hn (h18 (φ k))) (D3 hn (h18 (φ k))))
          (D13 hn (D4 hn (h18 (φ k))) (D3 hn (h18 (φ k))))
        refine ⟨fun i=>(D0 (h18 (φ k))).eval (c i),D60 hn (D4 hn _) (D3 hn _) hc,fun i=>?_⟩
        have h36:(D0 (h18 (φ k))).derivative.IsRoot (c i):=by
          have h1:(D8 n (D0 (h18 (φ k)))).eval (c i)=0:=(by rw [hc,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp));rw [D8,eval_mul,eval_C] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        refine le_trans (h22 (φ k) (c i) h36) ?_;apply mul_le_mul_of_nonneg_right _ hM;exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt (h6 (φ k))) n)
      choose v hv_eq hv_bound using h35
      have h37:Filter.Tendsto v Filter.atTop (nhds 0):=by
        rw [tendsto_pi_nhds];intro i;change Filter.Tendsto (fun k=>v k i) Filter.atTop (nhds 0);rw [tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (fun k=>norm_nonneg _) (fun k=>hv_bound k i) ?_
        have h0:Filter.Tendsto (fun k : ℕ=>(((φ k+1 : ℕ) : ℝ)^n)⁻¹*M) Filter.atTop (nhds (0*M)):=by
          refine Filter.Tendsto.mul_const M ?_;have h1:Filter.Tendsto (fun k : ℕ=>((k+1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0):=(by have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ);simpa [one_div,Nat.cast_add,Nat.cast_one] using h)
          have h2:Filter.Tendsto (fun k : ℕ=>(((φ k+1 : ℕ) : ℝ)⁻¹)^n) Filter.atTop (nhds (0^n)):=(h1.comp hφ_mono.tendsto_atTop).pow n;rw [zero_pow (by omega:n ≠ 0)] at h2;simpa [inv_pow] using h2
        simpa using h0
      have Y19:Continuous (fun w:Fin (n - 1) → ℂ=>(∏ i:Fin (n - 1),(X - C (w i))).coeff r):=by
        refine (D30 univ (fun l _ s=>?_) r).continuous;simp_rw [coeff_sub,coeff_X,coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l;exact contDiff_const])
      have h38:=(Y19.tendsto 0).comp h37;have h39:(∏ i:Fin (n - 1),(X - C ((0:Fin (n - 1) → ℂ) i)))=X^(n - 1):=(by simp)
      rw [h39] at h38;simpa [Function.comp_def,hv_eq] using h38
    exact tendsto_nhds_unique h33 h34
  have h40:∀ c : ℂ,(D0 b).derivative.IsRoot c → (D0 b).eval c=0:=by
    intro c hc
    obtain ⟨cs,hcs⟩:=D59
      (D12 hn (D4 hn b) (D3 hn b))
      (D13 hn (D4 hn b) (D3 hn b))
    have h41:∃ i:Fin (n - 1),c=cs i:=by
      have h1:(D8 n (D0 b)).eval c=0:=(by rw [D8,eval_mul,eval_C,hc,mul_zero]);rw [hcs,eval_prod,Finset.prod_eq_zero_iff] at h1;obtain ⟨i,_,hi⟩:=h1;exact ⟨i,sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i,rfl⟩:=h41;have h42:=D60 hn (D4 hn b) (D3 hn b) hcs;have hev:(D26 b).eval ((D0 b).eval (cs i))=0:=(by change (D25 n (D0 b)).eval _ = 0;rw [h42,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    rw [h32,eval_pow,eval_X] at hev;exact eq_zero_of_pow_eq_zero hev
  have h44:D0 b=X^n:=D67 hn (D4 hn b) (D3 hn b) (D5 hn b) h40
  have h45:b=0:=by
    rw [← D7 hn b,h44];ext j;simp only [D1,coeff_X_pow,Pi.zero_apply]
    have h4:(j : ℕ) ≠ n:=by omega
    simp [h4]
  rw [mem_sphere_zero_iff_norm,h45,norm_zero] at h47;norm_num at h47
end CriticalCompactness
section ODEAndGlobalExtension
noncomputable def D69 (m : ℕ) (y:Fin m → ℂ) : ℂ[X]:=X^m+∑ k:Fin m,C (y k)*X^(k : ℕ)
lemma D70 (m : ℕ) (y:Fin m → ℂ) (k : ℕ):(D69 m y).coeff k=if k=m then 1
      else if h:k < m then y ⟨k,h⟩
      else 0:=by
  unfold D69;rw [coeff_add,coeff_X_pow,finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h0:k=m
  · have h1:(∑ x:Fin m,if k=(x : ℕ) then y x else 0)=0:=by
      apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
    rw [if_pos h0,h1,add_zero,if_pos h0]
  · by_cases hk:k < m
    · have h1:(∑ x:Fin m,if k=(x : ℕ) then y x else 0)=y ⟨k,hk⟩:=by
        rw [Finset.sum_eq_single ⟨k,hk⟩]
        · simp
        · intro x _ hx;simp [show k ≠ (x : ℕ) by intro h;exact hx (Fin.ext h.symm)]
        · intro h;exact absurd (Finset.mem_univ _) h
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_pos hk]
    · have h1:(∑ x:Fin m,if k=(x : ℕ) then y x else 0)=0:=by
        apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_neg hk]
lemma D71 {m : ℕ} {P : ℂ[X]} (hm:P.Monic) (hd:P.natDegree=m):D69 m (fun k:Fin m=>P.coeff k)=P:=by
  apply Polynomial.ext;intro k;rw [D70]
  by_cases h0:k=m
  · subst h0;simp [← hd,hm.coeff_natDegree]
  · by_cases hk:k < m
    · simp [h0,hk]
    · have h1:P.natDegree < k:=by omega
      simp [h0,hk,coeff_eq_zero_of_natDegree_lt h1]
lemma D72 {E F:Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f:E → F} (hf:ContDiff ℂ 1 f) (x₀:E) (R : ℝ) :
    ∃ K:NNReal,LipschitzOnWith K f (closedBall x₀ R):=by
  have hcd:ContDiff ℝ 1 f:=hf.restrict_scalars ℝ;have h0:ContinuousOn (fun x=>‖fderiv ℝ f x‖) (closedBall x₀ R):=(hcd.continuous_fderiv (by simp)).norm.continuousOn;obtain ⟨C,hC⟩:=(isCompact_closedBall x₀ R).exists_bound_of_continuousOn h0;let K:NNReal:=⟨max C 0,le_max_right _ _⟩
  refine ⟨K,(convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _=>hcd.differentiable (by simp) x) (fun x hx=>?_)⟩
  have h1:‖fderiv ℝ f x‖ ≤ C:=by
    have:=hC x hx
    rwa [norm_of_nonneg (norm_nonneg _)] at this
  exact NNReal.coe_le_coe.mp (le_trans h1 (le_max_left _ _))
lemma D73 {ι : Type*} (s_set:Finset ι)
    {w : ι → ℝ → ℂ} {c : ℂ} {s : ℝ}
    (hw:∀ j ∈ s_set,HasDerivAt (w j) (c*(w j s)^2) s) :
    ∀ k : ℕ,HasDerivAt (fun t=>(∏ j ∈ s_set,(X - C (w j t))).coeff k) (c*(-(X^2*derivative (∏ j ∈ s_set,(X - C (w j s))))+(C (s_set.card : ℂ)*X+C (∑ j ∈ s_set,w j s))*(∏ j ∈ s_set,(X - C (w j s)))).coeff k) s:=by
  classical
  induction s_set using Finset.induction_on with
  | empty =>
    intro k;simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,map_zero,zero_mul,Finset.sum_empty,add_zero,derivative_one,mul_zero,neg_zero,coeff_zero,coeff_one];exact hasDerivAt_const s _
  | insert a t ha ih =>
    intro k;have hwa:=hw a (Finset.mem_insert_self a t);have h0:=ih (fun j hj=>hw j (Finset.mem_insert_of_mem hj));have h1:(fun u=>(∏ j ∈ insert a t,(X - C (w j u))).coeff k)=fun u=>((X - C (w a u))*∏ j ∈ t,(X - C (w j u))).coeff k:=(by ext u;rw [Finset.prod_insert ha]);rw [h1]
    set P : ℝ → ℂ[X]:=fun u=>∏ j ∈ t,(X - C (w j u))
    set S : ℂ:=∑ j ∈ t,w j s
    set R : ℂ[X]:= -(X^2*derivative (P s))+(C (t.card : ℂ)*X+C S)*P s
    have h2:∀ r : ℕ,HasDerivAt (fun u=>(X - C (w a u)).coeff r) (c*(-C ((w a s)^2)).coeff r) s:=by
      intro r;simp_rw [coeff_sub,coeff_X,coeff_C,coeff_neg,coeff_C]
      by_cases h3:r=0
      · subst h3;simp only [one_ne_zero,ite_false,ite_true,zero_sub];have hneg:HasDerivAt (fun u=> -w a u) (-(c*w a s^2)) s:=hwa.neg;refine hneg.congr_deriv ?_;ring
      · simp only [h3,ite_false,sub_zero,neg_zero,mul_zero];exact hasDerivAt_const s _
    have hsum_deriv:HasDerivAt (fun u=>((X - C (w a u))*P u).coeff k) (c*((X - C (w a s))*R - C ((w a s)^2)*P s).coeff k) s:=(by simp_rw [coeff_mul];refine (HasDerivAt.fun_sum fun ij _=>(h2 ij.1).mul (h0 ij.2)).congr_deriv ?_;rw [coeff_sub,coeff_mul,coeff_mul,mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib];apply sum_congr rfl;intro ij _;simp only [coeff_neg];ring);refine hsum_deriv.congr_deriv ?_;congr 1;apply congr_arg (fun q : ℂ[X]=>q.coeff k);rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    have h4:derivative ((X - C (w a s))*P s)=P s+(X - C (w a s))*derivative (P s):=(by rw [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]);rw [h4];dsimp only [P,R,S];simp only [Nat.cast_add,Nat.cast_one,map_add,map_one,map_pow];ring
lemma D74 {n : ℕ} (hn:2 ≤ n):ContDiff ℂ 1 (fun a:Fin (n - 1) → ℂ=>D27 a):=(D39 hn).of_le (by norm_num)
end ODEAndGlobalExtension
end MH
namespace EP
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
lemma D75 {w : ℂ} (hw:‖w - 1‖ < 1):w ∈ Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff];left;have h1:1 - w.re ≤ ‖w - 1‖:=(by have h0:(1 - w).re ≤ ‖1 - w‖:=Complex.re_le_norm (1 - w);rw [norm_sub_rev] at h0;simpa [Complex.sub_re] using h0);linarith
lemma D76 {n : ℕ} (hn:1 ≤ n) {p : ℂ[X]} (hp:p.Monic) (hdp:p.natDegree=n) {z : ℂ} (hz:1 ≤ ‖z‖):‖p.eval z / z^n - 1‖ ≤ (∑ k ∈ range n,‖p.coeff k‖) / ‖z‖:=by
  have Y5:0 < ‖z‖:=by linarith
  have h0:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have h1:z^n ≠ 0:=pow_ne_zero n h0
  have h2:p.eval z=(∑ k ∈ range n,p.coeff k*z^k)+z^n:=by
    rw [eval_eq_sum_range,hdp,Finset.sum_range_succ];have h3:p.coeff n=1:=(by simpa [leadingCoeff,hdp] using hp.leadingCoeff);rw [h3,one_mul]
  have h4:p.eval z / z^n - 1=(∑ k ∈ range n,p.coeff k*z^k) / z^n:=(by rw [h2,add_div,div_self h1,add_sub_cancel_right]);rw [h4,norm_div,norm_pow]
  have h5:‖∑ k ∈ range n,p.coeff k*z^k‖ ≤ (∑ k ∈ range n,‖p.coeff k‖)*‖z‖^(n - 1):=by
    calc ‖∑ k ∈ range n,p.coeff k*z^k‖
        ≤ ∑ k ∈ range n,‖p.coeff k*z^k‖:=norm_sum_le _ _
      _ ≤ ∑ k ∈ range n,‖p.coeff k‖*‖z‖^(n - 1):=by
          refine Finset.sum_le_sum fun k hk=>?_;rw [norm_mul,norm_pow];have h6:k ≤ n - 1:=(by have:=mem_range.mp hk;omega);exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz h6) (norm_nonneg _)
      _ = (∑ k ∈ range n,‖p.coeff k‖)*‖z‖^(n - 1):=by
          rw [Finset.sum_mul]
  have h7:‖z‖^n=‖z‖^(n - 1)*‖z‖:=by
    conv_lhs=>rw [show n=(n - 1)+1 by omega,pow_succ]
  calc ‖∑ k ∈ range n,p.coeff k*z^k‖ / ‖z‖^n
      ≤ ((∑ k ∈ range n,‖p.coeff k‖)*‖z‖^(n - 1)) / (‖z‖^(n - 1)*‖z‖):=by rw [← h7];exact div_le_div_of_nonneg_right h5 (pow_nonneg Y5.le n)
    _ = (∑ k ∈ range n,‖p.coeff k‖) / ‖z‖:=by
        have h8:‖z‖^(n - 1) ≠ 0:=pow_ne_zero _ Y5.ne';field_simp [h8,Y5.ne']
lemma D77 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hp:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0):∃ G : ℂ → ℂ,AnalyticAt ℂ G 0 ∧ G 0=1 ∧ HasDerivAt G 0 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),p.eval (G t / t)=t⁻¹^n:=by
  let q:=p.reverse
  have hq:q.eval 0=1:=by rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse,hp.leadingCoeff]
  have hq' : q.derivative.eval 0=0:=(by rw [← coeff_zero_eq_eval_zero,coeff_derivative];simpa [q,coeff_one_reverse,nextCoeff,hd,hn.ne'] using hc);let B (u : ℂ) : ℂ:=(q.eval u)^((n : ℂ)⁻¹)
  have h0:B 0=1:=by simp [B,hq]
  have h1:q.eval 0 ∈ Complex.slitPlane:=by simp [hq]
  have hqA:AnalyticAt ℂ q.eval 0:=q.differentiable.analyticAt _;have h2:AnalyticAt ℂ B 0:=hqA.cpow analyticAt_const h1;have h3:HasDerivAt B 0 0:=(by simpa [B,hq'] using (q.hasDerivAt 0).cpow_const (c:=(n : ℂ)⁻¹) h1)
  let F (u : ℂ) : ℂ:=u / B u
  have h4:F 0=0:=by simp [F]
  have hFA:AnalyticAt ℂ F 0:=analyticAt_id.div h2 (by simp [h0])
  have hFD:HasDerivAt F 1 0:=(by simpa [F,h0,Pi.div_def,id_def] using (hasDerivAt_id (0 : ℂ)).div h3 (by simp [h0]));have h5:deriv F 0 ≠ 0:=hFD.deriv.trans_ne one_ne_zero;let H:=hFA.hasStrictDerivAt.localInverse F _ 0 h5
  have h6:H 0=0:=by
    have h:H (F 0)=0:=HasStrictFDerivAt.localInverse_apply_image ..
    rwa [h4] at h
  have hHA:AnalyticAt ℂ H 0:=h4 ▸ hFA.analyticAt_localInverse h5;have hInv:∀ᶠ t in 𝓝 (0 : ℂ),F (H t)=t:=(by simpa only [h4] using (hFA.hasStrictDerivAt.eventually_right_inverse h5))
  let G (t : ℂ) : ℂ:=(B (H t))⁻¹
  have hBA' : AnalyticAt ℂ B (H 0):=by rw [h6];exact h2
  have hBD' : HasDerivAt B 0 (H 0):=by rw [h6];exact h3
  have h7:B (H 0)=1:=by rw [h6,h0]
  refine ⟨G,(hBA'.comp hHA).inv (by simpa only [Function.comp_apply,h7] using one_ne_zero),
    by simp [G,h7],?_,?_⟩
  · simpa [G,Pi.inv_def,Function.comp_def] using (hBD'.comp 0 hHA.differentiableAt.hasDerivAt).inv (by simp [h7])
  filter_upwards [hInv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht0
  have h8:t ≠ 0:=ht0
  have hu:H t ≠ 0:=by intro h;rw [h,h4] at ht;exact h8 ht.symm
  have h9:B (H t) ≠ 0:=(by intro h;change H t / B (H t)=t at ht;rw [h,div_zero] at ht;exact h8 ht.symm);have h10:B (H t)^n=q.eval (H t):=(by dsimp [B];rw [← Complex.cpow_mul_nat,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),Complex.cpow_one])
  have hid:G t / t=(H t)⁻¹:=by
    change (B (H t))⁻¹ / t=_
    conv_lhs=>arg 2;rw [← ht]
    dsimp [F];field_simp
  rw [hid]
  letI:Invertible (H t)⁻¹:=invertibleOfNonzero (inv_ne_zero hu)
  have hev:=p.eval₂_reverse_mul_pow (RingHom.id ℂ) (H t)⁻¹;simp only [invOf_eq_inv,inv_inv,eval₂_id,hd] at hev;rw [← hev,← h10,← mul_pow];congr 1;change H t / B (H t)=t at ht
  conv_rhs=>rw [← ht,inv_div]
  exact (div_eq_mul_inv _ _).symm
lemma D78 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1)
    {R : ℝ} (g : ℂ → ℂ) (hg:ContinuousOn g {w | R ≤ ‖w‖})
    (hpg:∀ w,R ≤ ‖w‖ → p.eval (g w)=w^n) :
    ∃ φ : ℂ → ℂ,AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧ (∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) ∧ ∀ w,1 < ‖w‖ → R ≤ ‖w‖ → φ w=g w:=by
  let D:Set ℂ:={w : ℂ | 1 < ‖w‖};let P:=D.restrictPreimage p.eval
  have hc:IsCoveringMap P:=(p.isCoveringMapOn_eval.mono (s:=_) (t:=D) (by
    rintro _ h ⟨z,hz,rfl⟩;exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let h1 (w:D) : ℝ:=max 1 (R / ‖(w : ℂ)‖);have h2 (w:D):0 < ‖(w : ℂ)‖:=zero_lt_one.trans w.property
  have h3:Continuous h1:=continuous_const.max
    (continuous_const.div (continuous_norm.comp continuous_subtype_val) fun w=>(h2 w).ne')
  let m (v:unitInterval × D) : ℝ:=1+(1 - (v.1 : ℝ))*(h1 v.2 - 1);let T (v:unitInterval × D) : ℂ:=(m v : ℂ)*(v.2 : ℂ);have hm (v:unitInterval × D):1 ≤ m v:=(by have h:=mul_nonneg (sub_nonneg.mpr v.1.property.2) (sub_nonneg.mpr (le_max_left 1 (R / ‖(v.2 : ℂ)‖)));dsimp [m,h1];linarith)
  have hT:Continuous T:=by dsimp [T,m];fun_prop
  have h4 (v:unitInterval × D):‖T v‖=m v*‖(v.2 : ℂ)‖:=(by simp [T,abs_of_pos (zero_lt_one.trans_le (hm v))]);have hD (v:unitInterval × D):T v^n ∈ D:=(by change 1 < ‖T v^n‖;rw [norm_pow,h4];exact one_lt_pow₀ (v.2.property.trans_le (le_mul_of_one_le_left (h2 v.2).le (hm v))) hn.ne');have hR (w:D):R ≤ ‖T (0,w)‖:=(by rw [h4,show m (0,w)=h1 w by simp [m]];exact (div_le_iff₀ (h2 w)).mp (le_max_right _ _));let H:C(unitInterval × D,D):=⟨fun v=>⟨T v^n,hD v⟩,(hT.pow n).subtype_mk _⟩
  let f (w:D):p.eval ⁻¹' D:=⟨g (T (0,w)),by
    change p.eval (g _) ∈ D;rw [hpg _ (hR w)];exact hD _⟩
  have hf:Continuous f:=(by apply Continuous.subtype_mk;exact hg.comp_continuous (hT.comp (continuous_const.prodMk continuous_id)) hR);let f' : C(D,p.eval ⁻¹' D):=⟨f,hf⟩;have h0 (w:D):H (0,w)=P (f' w):=Subtype.ext (hpg _ (hR w)).symm;let L:=hc.liftHomotopy H f' h0;have hl (v:unitInterval × D):P (L v)=H v:=congr_fun (hc.liftHomotopy_lifts H f' h0) v;let Φ (w:D) : ℂ:=L (1,w);have hΦ : Continuous Φ:=continuous_subtype_val.comp (L.continuous.comp (continuous_const.prodMk continuous_id));let φ : ℂ → ℂ:=fun w=>if h:w ∈ D then Φ ⟨w,h⟩ else 0;have hφ (w:D) : φ w=Φ w:=dif_pos w.property
  have hCt:ContinuousOn φ D:=continuousOn_iff_continuous_domRestrict.mpr (by
    convert hΦ using 1;ext w;exact hφ w)
  have h5 (w : ℂ) (hw:w ∈ D):p.eval (φ w)=w^n:=(by rw [← Subtype.coe_mk w hw,hφ];simpa [P,H,T,m,Φ] using congrArg Subtype.val (hl (1,⟨w,hw⟩)));refine ⟨φ,?_,h5,?_⟩
  · intro w hw
    have hop:IsOpen D:=isOpen_lt continuous_const continuous_norm;have h6:p.derivative.eval (φ w) ≠ 0:=(by intro h;have h':=hcrit _ h;rw [h5 w hw,norm_pow] at h';exact (one_lt_pow₀ hw hn.ne').not_ge h')
    have hA:AnalyticAt ℂ p.eval (φ w):=p.differentiable.analyticAt _;have h7:deriv p.eval (φ w) ≠ 0:=(p.hasDerivAt _).deriv.trans_ne h6;let j:=hA.hasStrictDerivAt.localInverse p.eval _ _ h7;have hj:AnalyticAt ℂ j (w^n):=h5 w hw ▸ hA.analyticAt_localInverse h7;have h8:AnalyticAt ℂ (fun u : ℂ=>u^n) w:=analyticAt_id.pow n;apply (hj.comp (f:=fun u : ℂ=>u^n) h8).congr
    filter_upwards [hop.mem_nhds hw,(hCt.continuousAt (hop.mem_nhds hw)).eventually
      (hA.hasStrictDerivAt.eventually_left_inverse h7)] with u hu hinv
    change j (u^n)=φ u
    rwa [← h5 u hu]
  · intro w hw hRw
    let u:D:=⟨w,hw⟩;have h9:h1 u=1:=max_eq_left ((div_le_one (h2 u)).mpr hRw)
    have hTu (t:unitInterval):T (t,u)=w:=by simp [T,m,h9,u]
    have eq:=hc.const_of_comp (g:=fun t:unitInterval=>L (t,u)) (L.continuous.comp (continuous_id.prodMk continuous_const)) (fun a b=>by
        rw [hl,hl];apply Subtype.ext;change T (a,u)^n=T (b,u)^n;rw [hTu,hTu]) 1 0
    change φ u=g w;rw [hφ];change (L (1,u)).val=g w;rw [eq,show L (0,u)=f' u from hc.liftHomotopy_zero ..];exact congrArg g (hTu 0)
lemma D79 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hp:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1):∃ φ G : ℂ → ℂ,AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧ (∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) ∧ AnalyticAt ℂ G 0 ∧ G 0=1 ∧ HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹:=by
  obtain ⟨G,hG,h4,h5,h6⟩:=D77 hn hp hd hc;let g (w : ℂ):=w*G w⁻¹
  have h0:∀ᶠ w in Bornology.cobounded ℂ,ContinuousAt g w ∧ p.eval (g w)=w^n:=by
    filter_upwards [tendsto_inv₀_cobounded.eventually hG.eventually_continuousAt,tendsto_inv₀_cobounded'.eventually h6,eventually_cobounded_le_norm (E:=ℂ) 1]
      with w h1 h2 hw
    have h3:=norm_pos_iff.mp (zero_lt_one.trans_le hw)
    exact ⟨continuousAt_id.mul (h1.comp (continuousAt_inv₀ h3)),by
      simpa [g,div_eq_mul_inv,mul_comm] using h2⟩
  obtain ⟨R,_,hR⟩:=hasBasis_cobounded_norm.eventually_iff.mp h0;obtain ⟨φ,hφ,he,hφg⟩:=D78 hn hcrit g (R:=R) (fun w hw=>(hR hw).1.continuousWithinAt) (fun w hw=>(hR hw).2);refine ⟨φ,G,hφ,he,hG,h4,h5,?_⟩
  filter_upwards [eventually_cobounded_le_norm (E:=ℂ) 2,eventually_cobounded_le_norm (E:=ℂ) R]
    with w hw hwR using hφg w (by linarith) hwR
lemma D80 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1)
    {φ G : ℂ → ℂ} (hc:ContinuousOn φ {w | 1 < ‖w‖})
    (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n)
    (hG:ContinuousAt G 0) (hG0:G 0=1)
    (hinfty:∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹) :
    InjOn φ {w | 1 < ‖w‖}:=by
  let D:Set ℂ:={w : ℂ | 1 < ‖w‖}
  have cov:IsCoveringMap (D.restrictPreimage p.eval):=(p.isCoveringMapOn_eval.mono (t:=D) (by
      rintro _ h ⟨z,hz,rfl⟩;exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let J:=Ici (1 : ℝ)
  haveI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let W (w : ℂ) (r : ℝ) : ℂ:=(r : ℂ)*w;have h0 (w:D) (r:J):W w r ∈ D:=(by change 1 < ‖(r.val : ℂ)*w.val‖;rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (zero_lt_one.trans_le r.property)];exact w.property.trans_le (le_mul_of_one_le_left (norm_nonneg _) r.property))
  let F (w:D) (r:J):p.eval ⁻¹' D:=⟨φ (W w r),by
    change 1 < ‖p.eval (φ _)‖;rw [he _ (h0 w r),norm_pow];exact one_lt_pow₀ (h0 w r) hn.ne'⟩
  have hF (w:D):Continuous (F w):=(by apply Continuous.subtype_mk;apply hc.comp_continuous _ (h0 w);dsimp [W];fun_prop)
  have h1 (w:D):Tendsto (fun r : ℝ=>φ (W w r) / (r : ℂ)) atTop (𝓝 w.val):=by
    have hW:Tendsto (W w) atTop (Bornology.cobounded ℂ):=by
      apply tendsto_norm_atTop_iff_cobounded.mp;apply (tendsto_id.atTop_mul_const (zero_lt_one.trans w.property)).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp [W,abs_of_nonneg hr]
    have hGli:=hG.tendsto.comp (tendsto_inv₀_cobounded.comp hW)
    have H:Tendsto (fun r=>w.val*G (W w r)⁻¹) atTop (𝓝 w.val):=by simpa [hG0] using hGli.const_mul w.val
    apply H.congr'
    filter_upwards [hW.eventually hinfty,eventually_gt_atTop (0 : ℝ)] with r hr hr0
    rw [hr,eq_div_iff (Complex.ofReal_ne_zero.mpr hr0.ne')];dsimp [W];ring
  intro x hx y hy hxy;let u:D:=⟨x,hx⟩;let v:D:=⟨y,hy⟩;have h2:x^n=y^n:=(he x hx).symm.trans ((congrArg p.eval hxy).trans (he y hy))
  have h3:F u=F v:=by
    apply cov.eq_of_comp_eq (hF u) (hF v) _ (⟨1,show (1 : ℝ) ≤ 1 from le_rfl⟩:J)
    · apply Subtype.ext;simpa [F,W,u,v] using hxy
    · funext r;apply Subtype.ext;change p.eval (φ (W u r))=p.eval (φ (W v r));rw [he _ (h0 u r),he _ (h0 v r)];simp [W,u,v,mul_pow,h2]
  apply tendsto_nhds_unique_of_eventuallyEq (h1 u) (h1 v)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact congrArg (fun a:p.eval ⁻¹' D=>a.val / (r : ℂ)) (congrFun h3 ⟨r,hr⟩)
lemma D81 {p : ℂ[X]} {n : ℕ} (hd:p.natDegree=n) (hn:0 < n) {φ : ℂ → ℂ} (hi:InjOn φ {w | 1 < ‖w‖}) (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n):SurjOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖}:=by
  classical
  intro z hz;let b:=p.eval z;have hb:1 < ‖b‖:=hz;have h0:=norm_pos_iff.mp (zero_lt_one.trans hb);let T:=(nthRoots n b).toFinset;let U:=(p - C b).roots.toFinset;have hpri:=Complex.isPrimitiveRoot_exp n hn.ne'
  have hc:T.card=n:=by
    rw [show T.card=(nthRoots n b).card from Multiset.toFinset_card_of_nodup (hpri.nthRoots_nodup h0)]
    rw [hpri.card_nthRoots,if_pos ⟨b^((n : ℂ)⁻¹),by
      rw [← Complex.cpow_mul_nat,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),Complex.cpow_one]⟩]
  have h1 {w} (hw:w ∈ T):w^n=b:=(mem_nthRoots hn).mp (Multiset.mem_toFinset.mp hw)
  have hD {w} (hw:w ∈ T):1 < ‖w‖:=by
    by_contra! h
    have H:=pow_le_one₀ (norm_nonneg w) h (n:=n);rw [← norm_pow,h1 hw] at H;exact hb.not_ge H
  have h2:(p - C b).natDegree=n:=by rw [Polynomial.natDegree_sub_C,hd]
  have h3:p - C b ≠ 0:=by intro h;rw [h,Polynomial.natDegree_zero] at h2;omega
  have h4 (y : ℂ):y ∈ U ↔ p.eval y=b:=(by simp [U,Polynomial.mem_roots h3,Polynomial.IsRoot,sub_eq_zero]);have h5:T.image φ ⊆ U:=(by intro a ha;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp ha;exact (h4 _).mpr ((he _ (hD hw)).trans (h1 hw)));have h6:U.card ≤ (T.image φ).card:=(by rw [Finset.card_image_of_injOn (hi.mono (fun w hw=>hD hw)),hc];exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq h2));have heq:=Finset.eq_of_subset_of_card_le h5 h6;obtain ⟨w,hw,h7⟩:=Finset.mem_image.mp (heq.symm ▸ (h4 z).mpr rfl);exact ⟨w,hD hw,h7⟩
lemma D82 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hp:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1):∃ φ G : ℂ → ℂ,AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧ BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖} ∧ (∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) ∧ AnalyticAt ℂ G 0 ∧ G 0=1 ∧ HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹:=by obtain ⟨φ,G,hφ,he,hG,h0,h1,h2⟩:=D79 hn hp hd hc hcrit;have hi:=D80 hn hcrit hφ.continuousOn he hG.continuousAt h0 h2;refine ⟨φ,G,hφ,⟨?_,hi,D81 hd hn hi he⟩,he,hG,h0,h1,h2⟩;intro w hw;change 1 < ‖p.eval (φ w)‖;rw [he _ hw,norm_pow];exact one_lt_pow₀ hw hn.ne'
lemma D83 {b : ℕ → ℂ} (hb:Summable (fun k=>‖b k‖))
    {g : ℂ → ℂ} (hg:∀ z : ℂ,‖z‖=1 → HasSum (fun k : ℕ=>b k*z^k) (g z)) :
    HasSum (fun k=>‖b k‖^2) (Real.circleAverage (fun z=>‖g z‖^2) 0 1):=by
  classical
  let P (N : ℕ) : ℂ[X]:=∑ k ∈ range N,Polynomial.monomial k (b k);have h0 (N k : ℕ):(P N).coeff k=if k < N then b k else 0:=(by simp [P,Polynomial.coeff_monomial,Finset.sum_ite_eq'])
  have h1 (N : ℕ) (z : ℂ):(P N).eval z=∑ k ∈ range N,b k*z^k:=(by simp [P,Polynomial.eval_finsetSum])
  have h2 (N : ℕ):Real.circleAverage (fun z=>‖(P N).eval z‖^2) 0 1=∑ k ∈ range N,‖b k‖^2:=by
    rw [← Polynomial.sum_sq_norm_coeff_eq_circleAverage];have hs:(P N).support ⊆ range N:=(by intro k hk;by_contra h;exact (Polynomial.mem_support_iff.mp hk) (by simp [h0,mem_range.mpr.mt h]))
    calc ∑ k ∈ (P N).support,‖(P N).coeff k‖^2
        = ∑ k ∈ range N,‖(P N).coeff k‖^2:=Finset.sum_subset hs
          (fun k _ hk=>by simp [Polynomial.notMem_support_iff.mp hk])
      _ = ∑ k ∈ range N,‖b k‖^2:=sum_congr rfl (fun k hk=>by rw [h0,if_pos (mem_range.mp hk)])
  let W:=circleMap 0 1;let μ:=volume.restrict (Ioc (0 : ℝ) (2*Real.pi))
  have hw (t : ℝ):‖W t‖=1:=by simp [W,circleMap_zero]
  have hc (N : ℕ):Continuous (fun t : ℝ=>‖(P N).eval (W t)‖^2):=by dsimp [W];fun_prop
  have h3 (N : ℕ) (t : ℝ):‖(P N).eval (W t)‖ ≤ ∑' k,‖b k‖:=(by rw [h1];apply (norm_sum_le ..).trans;simpa [norm_mul,norm_pow,hw] using hb.sum_le_tsum (range N) (fun k _=>norm_nonneg _))
  have H:Tendsto (fun N=>∫ t,‖(P N).eval (W t)‖^2 ∂μ) atTop
      (𝓝 (∫ t,‖g (W t)‖^2 ∂μ)):=by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=>(∑' k,‖b k‖)^2) (fun N=>(hc N).aestronglyMeasurable) (integrable_const _)
    · intro N;exact ae_of_all μ fun t=>by simp;gcongr;exact h3 N t
    · exact ae_of_all μ fun t=>by
        simpa only [h1] using ((hg (W t) (hw t)).tendsto_sum_nat.norm.pow 2)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k=>sq_nonneg _) _).mpr;simp_rw [← h2]
  simpa only [Real.circleAverage,intervalIntegral.integral_of_le Real.two_pi_pos.le,smul_eq_mul] using
    H.const_mul (2*Real.pi)⁻¹
lemma D84 (r₀ : ℝ) (hr₀:0 < r₀):IsPreconnected {w : ℂ | r₀ < ‖w‖}:=by
  let H:Set ℂ:={u : ℂ | Real.log r₀ < u.re}
  have hH_conv:Convex ℝ H:=by
    intro u hu v hv a b ha hb hab;change Real.log r₀ < (a • u+b • v).re;simp only [Complex.smul_re,Complex.add_re,smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul,zero_add] at hab ⊢;rw [hab,one_mul];exact hv
    · have hu' : a*Real.log r₀ < a*u.re:=mul_lt_mul_of_pos_left hu ha_pos
      have hv' : b*Real.log r₀ ≤ b*v.re:=mul_le_mul_of_nonneg_left hv.le hb
      have h1:(a+b)*Real.log r₀=Real.log r₀:=by rw [hab,one_mul]
      linarith
  have h0:Complex.exp '' H={w : ℂ | r₀ < ‖w‖}:=by
    ext w;constructor
    · rintro ⟨u,hu,rfl⟩;change r₀ < ‖Complex.exp u‖;rw [Complex.norm_exp,← Real.exp_log hr₀];exact Real.exp_lt_exp.mpr hu
    · intro hw;change r₀ < ‖w‖ at hw;have h2:w ≠ 0:=norm_ne_zero_iff.mp (hr₀.trans hw).ne';refine ⟨Complex.log w,?_,Complex.exp_log h2⟩;change Real.log r₀ < (Complex.log w).re;rw [Complex.log_re];exact Real.log_lt_log hr₀ hw
  rw [← h0];exact hH_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn
lemma D85 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n)
    {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n)
    {w : ℂ} (hw:1 < ‖w‖):deriv φ w ≠ 0:=by
  have Y17:IsOpen {u : ℂ | 1 < ‖u‖}:=isOpen_lt continuous_const continuous_norm;have hcomp:HasDerivAt (fun u=>p.eval (φ u)) (p.derivative.eval (φ w)*deriv φ w) w:=(p.hasDerivAt (φ w)).comp w (hφ w hw).differentiableAt.hasDerivAt;have heq:(fun u=>p.eval (φ u)) =ᶠ[𝓝 w] (fun u=>u^n):=eventually_of_mem (Y17.mem_nhds hw) (fun u hu=>he u hu);have h0:HasDerivAt (fun u : ℂ=>u^n) ((n : ℂ)*w^(n - 1)) w:=hasDerivAt_pow n w;have heq_deriv:p.derivative.eval (φ w)*deriv φ w=(n : ℂ)*w^(n - 1):=(hcomp.congr_of_eventuallyEq heq.symm).unique h0;have h1:w ≠ 0:=norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne';have h2:(n : ℂ)*w^(n - 1) ≠ 0:=mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ h1);intro h3;rw [h3,mul_zero] at heq_deriv;exact h2 heq_deriv.symm
lemma D86 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n)
    {φ G : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n)
    (hG:AnalyticAt ℂ G 0) (hG0:G 0=1)
    (hinf:∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹)
    {r₀ : ℝ} (hr₀:1 < r₀) :
    ∃ (g : ℂ → ℂ) (R₂ : ℝ),r₀+1 ≤ R₂ ∧ DifferentiableOn ℂ g {w : ℂ | r₀ < ‖w‖} ∧ (∀ w,r₀ < ‖w‖ → g w^2=deriv φ w) ∧ (∀ w,R₂ ≤ ‖w‖ → g w=(deriv φ w)^(1 / 2 : ℂ)) ∧ (∃ c : ℕ → ℂ,c 0=1 ∧ (∀ w,r₀ < ‖w‖ → HasSum (fun k : ℕ=>c k*w⁻¹^k) (g w))):=by
  let D:Set ℂ:={w : ℂ | 1 < ‖w‖};have Y17:IsOpen D:=isOpen_lt continuous_const continuous_norm;let f : ℂ → ℂ:=deriv φ;have hf_ana:AnalyticOnNhd ℂ f D:=hφ.deriv;have Y38:DifferentiableOn ℂ f D:=hf_ana.differentiableOn;have h0:∀ w ∈ D,f w ≠ 0:=fun w hw=>D85 hn hφ he hw;let h : ℂ → ℂ:=fun z=>deriv f z / f z;have Y36:DifferentiableOn ℂ h D:=(Y38.deriv Y17).div Y38 h0;have Y37:ContinuousOn h D:=Y36.continuousOn;have Y93:ContinuousOn (deriv h) D:=(Y36.deriv Y17).continuousOn;let G₁ : ℂ → ℂ:=fun u=>G u - u*deriv G u;have hG₁_ana:AnalyticAt ℂ G₁ 0:=hG.sub (analyticAt_id.mul hG.deriv)
  have h3:G₁ 0=1:=by simp [G₁,hG0]
  have h4:ContinuousAt G₁ 0:=hG₁_ana.continuousAt
  obtain ⟨ρG,hρG_pos,hρG⟩:=Metric.mem_nhds_iff.mp
    ((hG.eventually_analyticAt).and (Metric.tendsto_nhds.mp h4 (1 / 2) (by norm_num)))
  obtain ⟨Rinf,_,h61⟩:=hasBasis_cobounded_norm.eventually_iff.mp hinf;let R₂ : ℝ:=max (r₀+1) (max (Rinf+1) (2*ρG⁻¹+2));have h5:r₀+1 ≤ R₂:=le_max_left _ _;have h6:Rinf+1 ≤ R₂:=le_trans (le_max_left _ _) (le_max_right _ _);have hR₂_ρG:2*ρG⁻¹+2 ≤ R₂:=le_trans (le_max_right _ _) (le_max_right _ _)
  have Y23:0 < R₂:=by linarith
  have h7:∀ w : ℂ,R₂ ≤ ‖w‖ → f w=G₁ w⁻¹ ∧ ‖f w - 1‖ < 1 / 2 ∧ f w ∈ Complex.slitPlane:=by
    intro w hw;have hw_pos:0 < ‖w‖:=lt_of_lt_of_le Y23 hw;have h8:w ≠ 0:=norm_ne_zero_iff.mp hw_pos.ne'
    have h9:w⁻¹ ∈ ball (0 : ℂ) ρG:=by
      rw [mem_ball,dist_zero_right,norm_inv]
      have h1:2*ρG⁻¹ < ‖w‖:=by linarith
      have h2 : ρG⁻¹ < ‖w‖:=by linarith [inv_pos.mpr hρG_pos]
      exact (inv_lt_comm₀ hw_pos hρG_pos).mpr h2
    have hG_w:AnalyticAt ℂ G w⁻¹:=(hρG h9).1
    have hφ_eq : φ =ᶠ[𝓝 w] (fun u=>u*G u⁻¹):=by
      have hopen:IsOpen {u : ℂ | Rinf < ‖u‖}:=isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show Rinf < ‖w‖ by linarith)] with u hu
      exact h61 hu.le
    have h10:HasDerivAt (fun u : ℂ=>u⁻¹) (-(w^2)⁻¹) w:=hasDerivAt_inv h8;have h11:HasDerivAt (fun u : ℂ=>G u⁻¹) (deriv G w⁻¹*(-(w^2)⁻¹)) w:=hG_w.differentiableAt.hasDerivAt.comp w h10;have hd_prod:HasDerivAt (fun u : ℂ=>u*G u⁻¹) (1*G w⁻¹+w*(deriv G w⁻¹*(-(w^2)⁻¹))) w:=(hasDerivAt_id w).mul h11;have h12:f w=G₁ w⁻¹:=(by dsimp only [f];rw [hφ_eq.deriv_eq,hd_prod.deriv];dsimp only [G₁];field_simp [h8];ring)
    have hbd:‖f w - 1‖ < 1 / 2:=(by rw [h12,← h3];simpa [Complex.dist_eq] using (hρG h9).2);exact ⟨h12,hbd,D75 (by linarith)⟩
  let T : ℝ:=max 2 (R₂ / r₀+1)
  have h14:1 ≤ T:=by linarith [le_max_left 2 (R₂ / r₀+1)]
  let U₀:Set ℂ:={w : ℂ | r₀ < ‖w‖};have hU₀_open:IsOpen U₀:=isOpen_lt continuous_const continuous_norm;have h15:U₀ ⊆ D:=fun w hw=>hr₀.trans hw
  have h16:∀ w ∈ U₀,f ((T : ℂ)*w) ∈ Complex.slitPlane:=by
    intro w hw
    have hTw:R₂ ≤ ‖(T : ℂ)*w‖:=by
      rw [norm_mul,norm_real,norm_of_nonneg (by linarith)]
      have hTr:R₂ / r₀ ≤ T:=by linarith [le_max_right 2 (R₂ / r₀+1)]
      calc R₂=(R₂ / r₀)*r₀:=by field_simp [(zero_lt_one.trans hr₀).ne']
        _ ≤ T*r₀:=mul_le_mul_of_nonneg_right hTr (zero_lt_one.trans hr₀).le
        _ ≤ T*‖w‖:=mul_le_mul_of_nonneg_left hw.le (by linarith)
    exact (h7 _ hTw).2.2
  let L : ℂ → ℂ:=fun w =>
    Complex.log (f ((T : ℂ)*w)) - ∫ t in (1 : ℝ)..T,w*h ((t : ℂ)*w)
  have h19:∀ w₀ ∈ U₀,HasDerivAt L (h w₀) w₀:=by
    intro w₀ hw₀;let δ : ℝ:=(‖w₀‖ - r₀) / 2;have Y15:0 < δ:=half_pos (sub_pos.mpr hw₀);let K:Set ℂ:={z : ℂ | r₀+δ ≤ ‖z‖ ∧ ‖z‖ ≤ T*(‖w₀‖+δ)}
    have h20:K ⊆ D:=fun z hz=>by dsimp [D];linarith [hz.1]
    have Y88:IsCompact K:=by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (T*(‖w₀‖+δ))) ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro z hz;rw [mem_closedBall,dist_zero_right];exact hz.2
    obtain ⟨M₁,hM₁⟩:=Y88.exists_bound_of_continuousOn (Y37.mono h20);obtain ⟨M₂,hM₂⟩:=Y88.exists_bound_of_continuousOn (Y93.mono h20)
    have h21:∀ w ∈ ball w₀ δ,∀ t ∈ Icc (1 : ℝ) T,(t : ℂ)*w ∈ K:=by
      intro w hw t ht;rw [mem_ball,dist_eq_norm] at hw;have h22:r₀+δ ≤ ‖w‖:=(by have:=norm_sub_norm_le w₀ w;rw [norm_sub_rev] at this;dsimp only [δ] at *;linarith);have h23:‖w‖ ≤ ‖w₀‖+δ:=(by have:=norm_sub_norm_le w w₀;linarith);have h24:‖(t : ℂ)*w‖=t*‖w‖:=(by rw [norm_mul,norm_real,norm_of_nonneg (by linarith [ht.1])]);refine ⟨?_,?_⟩
      · rw [h24]
        exact (by linarith:r₀+δ ≤ 1*(r₀+δ)).trans
          (mul_le_mul ht.1 h22 (by linarith) (by linarith [ht.1]))
      · rw [h24];exact mul_le_mul ht.2 h23 (norm_nonneg w) (by linarith)
    let μ : Measure ℝ:=volume.restrict (Ioc (1 : ℝ) T);let F : ℂ → ℝ → ℂ:=fun w t=>w*h ((t : ℂ)*w);let F' : ℂ → ℝ → ℂ:=fun w t=>h ((t : ℂ)*w)+(t : ℂ)*w*deriv h ((t : ℂ)*w);have h25:ball w₀ δ ∈ nhds w₀:=Metric.ball_mem_nhds w₀ Y15
    have h26:∀ᶠ w in nhds w₀,AEStronglyMeasurable (F w) μ:=by
      filter_upwards [h25] with w hw
      have Y19:ContinuousOn (F w) (Icc 1 T):=(by refine continuousOn_const.mul (Y37.comp (by fun_prop) fun t ht=>?_);exact h20 (h21 w hw t ht));exact (Y19.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h27:Integrable (F w₀) μ:=by
      have Y19:ContinuousOn (F w₀) (Icc 1 T):=(by refine continuousOn_const.mul (Y37.comp (by fun_prop) fun t ht=>?_);exact h20 (h21 w₀ (Metric.mem_ball_self Y15) t ht));exact Y19.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h28:AEStronglyMeasurable (F' w₀) μ:=by
      have Y19:ContinuousOn (F' w₀) (Icc 1 T):=(by have h1:ContinuousOn (fun t : ℝ=>h ((t : ℂ)*w₀)) (Icc 1 T):=Y37.comp (by fun_prop) fun t ht=>h20 (h21 w₀ (Metric.mem_ball_self Y15) t ht);have h2:ContinuousOn (fun t : ℝ=>deriv h ((t : ℂ)*w₀)) (Icc 1 T):=Y93.comp (by fun_prop) fun t ht=>h20 (h21 w₀ (Metric.mem_ball_self Y15) t ht);exact h1.add (((Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).mul h2));exact (Y19.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    let B : ℝ:=M₁+T*(‖w₀‖+δ)*M₂
    have h29:∀ᵐ t ∂μ,∀ w ∈ ball w₀ δ,‖F' w t‖ ≤ B:=by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht w hw=>?_;have hmem:=h21 w hw t (Ioc_subset_Icc_self ht);have h1:‖h ((t : ℂ)*w)‖ ≤ M₁:=hM₁ _ hmem;have h2:‖deriv h ((t : ℂ)*w)‖ ≤ M₂:=hM₂ _ hmem;have h30:‖(t : ℂ)*w‖ ≤ T*(‖w₀‖+δ):=hmem.2
      calc ‖h ((t : ℂ)*w)+(t : ℂ)*w*deriv h ((t : ℂ)*w)‖
          ≤ ‖h ((t : ℂ)*w)‖+‖(t : ℂ)*w*deriv h ((t : ℂ)*w)‖:=norm_add_le _ _
        _ = ‖h ((t : ℂ)*w)‖+‖(t : ℂ)*w‖*‖deriv h ((t : ℂ)*w)‖:=by rw [norm_mul]
        _ ≤ M₁+T*(‖w₀‖+δ)*M₂:=by
            have h31:0 ≤ M₂:=(norm_nonneg _).trans h2;gcongr
    have h32:Integrable (fun _ : ℝ=>B) μ:=continuous_const.integrableOn_Ioc
    have h33:∀ᵐ t ∂μ,∀ w ∈ ball w₀ δ,HasDerivAt (F · t) (F' w t) w:=by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht w hw=>?_;have hmem:=h20 (h21 w hw t (Ioc_subset_Icc_self ht));have hhd:HasDerivAt h (deriv h ((t : ℂ)*w)) ((t : ℂ)*w):=(Y36.differentiableAt (Y17.mem_nhds hmem)).hasDerivAt;have h34:HasDerivAt (fun u : ℂ=>(t : ℂ)*u) (t : ℂ) w:=(by simpa using (hasDerivAt_id w).const_mul (t : ℂ))
      have hmul:=(hasDerivAt_id w).mul (hhd.comp w h34);exact hmul.congr_deriv (by dsimp only [F',Function.comp_apply,id_eq];ring)
    have hint_deriv:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le h25 h26 h27
      h28 h29 h32 h33).2
    have h35:∫ t in (1 : ℝ)..T,F' w₀ t=(T : ℂ)*h ((T : ℂ)*w₀) - h w₀:=by
      let Gt : ℝ → ℂ:=fun t=>(t : ℂ)*h ((t : ℂ)*w₀)
      have hGt:∀ t ∈ uIcc (1 : ℝ) T,HasDerivAt Gt (F' w₀ t) t:=by
        intro t ht;rw [uIcc_of_le h14] at ht;have hmem:=h20 (h21 w₀ (Metric.mem_ball_self Y15) t ht);have hhd:HasDerivAt h (deriv h ((t : ℂ)*w₀)) ((t : ℂ)*w₀):=(Y36.differentiableAt (Y17.mem_nhds hmem)).hasDerivAt;have h34:HasDerivAt (fun s : ℝ=>(s : ℂ)*w₀) w₀ t:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const w₀)
        have hcomp:=(hhd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h34;have Y79 : HasDerivAt (fun s : ℝ=>h ((s : ℂ)*w₀)) (deriv h ((t : ℂ)*w₀)*w₀) t:=hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul];ring);have hGt':=Complex.ofRealCLM.hasDerivAt (x:=t) |>.mul Y79;exact hGt'.congr_deriv (by simp only [F',Complex.ofRealCLM_apply,Complex.ofReal_one];ring)
      have hF'c:ContinuousOn (F' w₀) (uIcc 1 T):=(by rw [uIcc_of_le h14];have h1:ContinuousOn (fun t : ℝ=>h ((t : ℂ)*w₀)) (Icc 1 T):=Y37.comp (by fun_prop) fun t ht=>h20 (h21 w₀ (Metric.mem_ball_self Y15) t ht);have h2:ContinuousOn (fun t : ℝ=>deriv h ((t : ℂ)*w₀)) (Icc 1 T):=Y93.comp (by fun_prop) fun t ht=>h20 (h21 w₀ (Metric.mem_ball_self Y15) t ht);exact h1.add (((Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).mul h2));rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGt hF'c.intervalIntegrable];simp [Gt]
    have hint_deriv' : HasDerivAt (fun w=>∫ t in (1 : ℝ)..T,w*h ((t : ℂ)*w)) ((T : ℂ)*h ((T : ℂ)*w₀) - h w₀) w₀:=by
      rw [intervalIntegral.integral_of_le h14] at h35;rw [← h35]
      exact hint_deriv.congr_of_eventuallyEq
        (Eventually.of_forall fun w=>intervalIntegral.integral_of_le h14)
    have hlog_deriv:HasDerivAt (fun w=>Complex.log (f ((T : ℂ)*w))) ((T : ℂ)*h ((T : ℂ)*w₀)) w₀:=by
      have h37:(T : ℂ)*w₀ ∈ D:=(by change 1 < ‖(T : ℂ)*w₀‖;rw [norm_mul,norm_real,norm_of_nonneg (by linarith)];exact (hr₀.trans hw₀).trans_le (le_mul_of_one_le_left (norm_nonneg _) h14));have hfT:HasDerivAt f (deriv f ((T : ℂ)*w₀)) ((T : ℂ)*w₀):=(Y38.differentiableAt (Y17.mem_nhds h37)).hasDerivAt
      have h34:HasDerivAt (fun w : ℂ=>(T : ℂ)*w) (T : ℂ) w₀:=(by simpa using (hasDerivAt_id w₀).const_mul (T : ℂ))
      have hc:=(hfT.comp w₀ h34).clog (h16 w₀ hw₀);exact hc.congr_deriv (by dsimp only [h,Function.comp_apply];ring)
    exact (hlog_deriv.sub hint_deriv').congr_deriv (by ring)
  have h38:∀ w ∈ U₀,f w*Complex.exp (-L w)=1:=by
    let E : ℂ → ℂ:=fun w=>f w*Complex.exp (-L w)
    have h39:DifferentiableOn ℂ E U₀:=fun w hw =>
      ((Y38.differentiableAt (Y17.mem_nhds (h15 hw))).mul
        ((h19 w hw).differentiableAt.neg.cexp)).differentiableWithinAt
    have h40:U₀.EqOn (deriv E) 0:=(by intro w hw;have hf_at:HasDerivAt f (deriv f w) w:=(Y38.differentiableAt (Y17.mem_nhds (h15 hw))).hasDerivAt;have hL_at:=h19 w hw;have hE_at:HasDerivAt E (deriv f w*Complex.exp (-L w)+f w*(Complex.exp (-L w)*(-h w))) w:=hf_at.mul hL_at.neg.cexp;rw [hE_at.deriv];have hf0:=h0 w (h15 hw);dsimp only [h];field_simp [hf0];simp only [Pi.zero_apply];ring);have h42:(R₂ : ℂ) ∈ U₀:=(by change r₀ < ‖(R₂ : ℂ)‖;rw [norm_real,norm_of_nonneg Y23.le];linarith)
    have h43:L (R₂ : ℂ)=Complex.log (f (R₂ : ℂ)):=by
      have hgt:∀ t ∈ uIcc (1 : ℝ) T,HasDerivAt (fun s : ℝ=>Complex.log (f ((s : ℂ)*(R₂ : ℂ)))) ((R₂ : ℂ)*h ((t : ℂ)*(R₂ : ℂ))) t:=by
        intro t ht;rw [uIcc_of_le h14] at ht;have htR:R₂ ≤ ‖(t : ℂ)*(R₂ : ℂ)‖:=(by rw [norm_mul,norm_real,norm_real,norm_of_nonneg (by linarith [ht.1]),norm_of_nonneg Y23.le];exact le_mul_of_one_le_left Y23.le ht.1)
        have hmem:(t : ℂ)*(R₂ : ℂ) ∈ D:=by change 1 < ‖_‖;linarith
        have hf_at:HasDerivAt f (deriv f ((t : ℂ)*(R₂ : ℂ))) ((t : ℂ)*(R₂ : ℂ)):=(Y38.differentiableAt (Y17.mem_nhds hmem)).hasDerivAt;have h34:HasDerivAt (fun s : ℝ=>(s : ℂ)*(R₂ : ℂ)) (R₂ : ℂ) t:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (R₂ : ℂ))
        have hcomp:=(hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h34;have Y79 : HasDerivAt (fun s : ℝ=>f ((s : ℂ)*(R₂ : ℂ))) (deriv f ((t : ℂ)*(R₂ : ℂ))*(R₂ : ℂ)) t:=hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul];ring)
        have hc:=((Complex.hasDerivAt_log (h7 _ htR).2.2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          t Y79
        exact hc.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul];dsimp only [h];ring)
      have Y78:ContinuousOn (fun t : ℝ=>(R₂ : ℂ)*h ((t : ℂ)*(R₂ : ℂ))) (uIcc 1 T):=(by rw [uIcc_of_le h14];refine continuousOn_const.mul (Y37.comp (by fun_prop) fun t ht=>?_);change 1 < ‖(t : ℂ)*(R₂ : ℂ)‖;rw [norm_mul,norm_real,norm_real,norm_of_nonneg (by linarith [ht.1]),norm_of_nonneg Y23.le];exact (by linarith:1 < R₂).trans_le (le_mul_of_one_le_left Y23.le ht.1));have h35:=intervalIntegral.integral_eq_sub_of_hasDerivAt hgt Y78.intervalIntegrable;dsimp only [L];rw [h35];simp
    have h46:E (R₂ : ℂ)=1:=(by dsimp only [E];rw [h43,Complex.exp_neg,Complex.exp_log (h0 _ (h15 h42)),mul_inv_cancel₀ (h0 _ (h15 h42))]);intro w hw
    exact (hU₀_open.is_const_of_deriv_eq_zero (D84 r₀ (zero_lt_one.trans hr₀))
      h39 h40 hw h42).trans h46
  let g : ℂ → ℂ:=fun w=>Complex.exp (L w / 2);refine ⟨g,R₂,h5,?_,?_,?_,?_⟩
  · intro w hw;exact ((h19 w hw).differentiableAt.div_const 2 |>.cexp).differentiableWithinAt
  · intro w hw
    have hsq:g w^2=Complex.exp (L w):=(by dsimp only [g];rw [sq,← Complex.exp_add,add_halves]);have hE:=h38 w hw;have h48:Complex.exp (-L w) ≠ 0:=Complex.exp_ne_zero _;rw [hsq]
    calc Complex.exp (L w)=(Complex.exp (-L w))⁻¹:=by rw [Complex.exp_neg,inv_inv]
      _ = f w:=by
          exact (eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hE)).symm
  · intro w hw
    have h49:w ∈ U₀:=by change r₀ < ‖w‖;linarith
    have hsq:g w^2=f w:=by
      have h1:g w^2=Complex.exp (L w):=by dsimp only [g];rw [sq,← Complex.exp_add,add_halves]
      have hE:=h38 w h49;rw [h1,show Complex.exp (L w)=(Complex.exp (-L w))⁻¹ by rw [Complex.exp_neg,inv_inv]]
      exact (eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hE)).symm
    have h50:g w ≠ 0:=Complex.exp_ne_zero _
    have h51:L w=Complex.log (f w):=by
      have hgt:∀ t ∈ uIcc (1 : ℝ) T,HasDerivAt (fun s : ℝ=>Complex.log (f ((s : ℂ)*w))) (w*h ((t : ℂ)*w)) t:=by
        intro t ht;rw [uIcc_of_le h14] at ht;have htR:R₂ ≤ ‖(t : ℂ)*w‖:=(by rw [norm_mul,norm_real,norm_of_nonneg (by linarith [ht.1])];exact hw.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1))
        have hmem:(t : ℂ)*w ∈ D:=by change 1 < ‖_‖;linarith
        have hf_at:HasDerivAt f (deriv f ((t : ℂ)*w)) ((t : ℂ)*w):=(Y38.differentiableAt (Y17.mem_nhds hmem)).hasDerivAt;have h34:HasDerivAt (fun s : ℝ=>(s : ℂ)*w) w t:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const w)
        have hcomp:=(hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h34;have Y79 : HasDerivAt (fun s : ℝ=>f ((s : ℂ)*w)) (deriv f ((t : ℂ)*w)*w) t:=hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul];ring)
        have hc:=((Complex.hasDerivAt_log (h7 _ htR).2.2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          t Y79
        exact hc.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul];dsimp only [h];ring)
      have Y78:ContinuousOn (fun t : ℝ=>w*h ((t : ℂ)*w)) (uIcc 1 T):=(by rw [uIcc_of_le h14];refine continuousOn_const.mul (Y37.comp (by fun_prop) fun t ht=>?_);change 1 < ‖(t : ℂ)*w‖;rw [norm_mul,norm_real,norm_of_nonneg (by linarith [ht.1])];exact (by linarith:1 < R₂).trans_le (hw.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1)));have h35:=intervalIntegral.integral_eq_sub_of_hasDerivAt hgt Y78.intervalIntegrable;dsimp only [L];rw [h35];simp
    dsimp only [g];rw [h51,Complex.cpow_def_of_ne_zero (h0 _ (h15 h49)),div_eq_mul_inv,one_div]
  ·
    let H : ℂ → ℂ:=fun u=>if u=0 then 1 else g u⁻¹;let H₀ : ℂ → ℂ:=fun u=>(G₁ u)^(1 / 2 : ℂ);have hH₀_ana:AnalyticAt ℂ H₀ 0:=hG₁_ana.cpow analyticAt_const (by simp [h3])
    have hH_eq_H₀:H =ᶠ[𝓝 (0 : ℂ)] H₀:=by
      change ∀ᶠ u in 𝓝 (0 : ℂ),H u=H₀ u;rw [Metric.eventually_nhds_iff];refine ⟨R₂⁻¹,inv_pos.mpr Y23,fun u hu=>?_⟩
      by_cases hu0:u=0
      · subst hu0;simp [H,H₀,h3]
      · have hu_inv:R₂ ≤ ‖u⁻¹‖:=by
          rw [dist_zero_right] at hu;rw [norm_inv];exact (le_inv_comm₀ Y23 (norm_pos_iff.mpr hu0)).mpr hu.le
        have h53:u⁻¹ ∈ U₀:=by change r₀ < ‖u⁻¹‖;linarith
        have h54:g u⁻¹=(f u⁻¹)^(1 / 2 : ℂ):=by
          have hgt:∀ t ∈ uIcc (1 : ℝ) T,HasDerivAt (fun s : ℝ=>Complex.log (f ((s : ℂ)*u⁻¹))) (u⁻¹*h ((t : ℂ)*u⁻¹)) t:=by
            intro t ht;rw [uIcc_of_le h14] at ht;have htR:R₂ ≤ ‖(t : ℂ)*u⁻¹‖:=(by rw [norm_mul,norm_real,norm_of_nonneg (by linarith [ht.1])];exact hu_inv.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1))
            have hmem:(t : ℂ)*u⁻¹ ∈ D:=by change 1 < ‖_‖;linarith
            have hf_at:HasDerivAt f (deriv f ((t : ℂ)*u⁻¹)) ((t : ℂ)*u⁻¹):=(Y38.differentiableAt (Y17.mem_nhds hmem)).hasDerivAt;have h34:HasDerivAt (fun s : ℝ=>(s : ℂ)*u⁻¹) u⁻¹ t:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const u⁻¹)
            have hcomp:=(hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h34;have Y79 : HasDerivAt (fun s : ℝ=>f ((s : ℂ)*u⁻¹)) (deriv f ((t : ℂ)*u⁻¹)*u⁻¹) t:=hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul];ring);have hc:=(Complex.hasDerivAt_log (h7 _ htR).2.2).scomp t Y79;exact hc.congr_deriv (by dsimp only [h,Function.comp_apply];simp only [smul_eq_mul];ring)
          have Y78:ContinuousOn (fun t : ℝ=>u⁻¹*h ((t : ℂ)*u⁻¹)) (uIcc 1 T):=(by rw [uIcc_of_le h14];refine continuousOn_const.mul (Y37.comp (by fun_prop) fun t ht=>?_);change 1 < ‖(t : ℂ)*u⁻¹‖;rw [norm_mul,norm_real,norm_of_nonneg (by linarith [ht.1])];exact (by linarith:1 < R₂).trans_le (hu_inv.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1)));have h35:=intervalIntegral.integral_eq_sub_of_hasDerivAt hgt Y78.intervalIntegrable
          have hLu:L u⁻¹=Complex.log (f u⁻¹):=by dsimp only [L];rw [h35];simp
          dsimp only [g];rw [hLu,Complex.cpow_def_of_ne_zero (h0 _ (h15 h53)),div_eq_mul_inv,one_div]
        simp only [H,if_neg hu0,H₀];rw [h54,(h7 u⁻¹ hu_inv).1,inv_inv]
    have h56:DifferentiableOn ℂ H (ball 0 r₀⁻¹):=by
      intro u hu
      by_cases hu0:u=0
      · subst hu0;exact (hH₀_ana.congr hH_eq_H₀.symm).differentiableAt.differentiableWithinAt
      · rw [mem_ball_zero_iff] at hu
        have hu_inv:r₀ < ‖u⁻¹‖:=(by rw [norm_inv];exact (lt_inv_comm₀ (zero_lt_one.trans hr₀) (norm_pos_iff.mpr hu0)).mpr hu);have hg_at:DifferentiableAt ℂ g u⁻¹:=(by have hd:=h19 u⁻¹ hu_inv;exact (hd.differentiableAt.div_const 2).cexp);have hcomp:DifferentiableAt ℂ (fun x=>g x⁻¹) u:=hg_at.comp u (differentiableAt_inv hu0)
        exact (hcomp.congr_of_eventuallyEq ((eventually_ne_nhds hu0).mono fun x hx=>by simp [H,hx])).differentiableWithinAt
    let c : ℕ → ℂ:=fun k=>(k.factorial : ℂ)⁻¹*iteratedDeriv k H 0;refine ⟨c,by simp [c,H],fun w hw=>?_⟩
    have hw0:w ≠ 0:=norm_ne_zero_iff.mp ((zero_lt_one.trans hr₀).trans hw).ne';have h58:w⁻¹ ∈ ball (0 : ℂ) r₀⁻¹:=(by rw [mem_ball,dist_zero_right,norm_inv];exact inv_strictAnti₀ (zero_lt_one.trans hr₀) hw)
    have h59:=Complex.hasSum_taylorSeries_on_ball h56 h58
    have hHw:H w⁻¹=g w:=by simp [H,hw0]
    rw [hHw] at h59;simpa only [c,sub_zero,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using h59
noncomputable def D87 (a b : ℝ) (M : ℕ) (i : ℕ) : ℝ:=a+((i : ℝ) / (M : ℝ))*(b - a)
lemma D88 (a b : ℝ) (M : ℕ):D87 a b M 0=a:=by simp [D87]
lemma D89 {a b : ℝ} {M : ℕ} (hM:0 < M):D87 a b M M=b:=by have h0:(M : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hM.ne';dsimp only [D87];field_simp [h0];ring
lemma D90 {a b : ℝ} (hab:a ≤ b) {M : ℕ} (_hM:0 < M) {i j : ℕ} (hij:i ≤ j):D87 a b M i ≤ D87 a b M j:=by dsimp only [D87];have h1:(i : ℝ) ≤ (j : ℝ):=Nat.cast_le.mpr hij;have h2:(i : ℝ) / (M : ℝ) ≤ (j : ℝ) / (M : ℝ):=div_le_div_of_nonneg_right h1 (Nat.cast_nonneg M);linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab)]
lemma D91 {a b : ℝ} (hab:a ≤ b) {M : ℕ} (hM:0 < M) {i : ℕ} (hi:i ≤ M):D87 a b M i ∈ Icc a b:=⟨(D88 a b M).symm.trans_le (D90 hab hM (Nat.zero_le i)),(D90 hab hM hi).trans_eq (D89 hM)⟩
lemma D92 (a b : ℝ) {M : ℕ} (hM:0 < M) (i : ℕ):D87 a b M (i+1) - D87 a b M i=(b - a) / (M : ℝ):=by have h0:(M : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hM.ne';dsimp only [D87];push_cast;field_simp [h0];ring
lemma D93 {u v : ℝ} (huv:u < v) {n : ℕ} (hn:1 ≤ n)
    {f f' : Fin n → ℝ → ℝ}
    (hf_deriv:∀ k:Fin n,∀ t ∈ Icc u v,HasDerivAt (f k) (f' k t) t)
    (Y25:∀ k:Fin n,ContinuousOn (f' k) (Icc u v))
    {S:Set ℝ} (hS:MeasurableSet S) {L : ℝ} (hL:0 ≤ L)
    (hS_vol:volume S ≤ ENNReal.ofReal L)
    (hS_mem:∀ k:Fin n,∀ t ∈ Icc u v,f k t ∈ S)
    {N : ℕ}
    (hcard:∀ y : ℝ,∃ F:Finset (Fin n × ℝ),(∀ k:Fin n,∀ t ∈ Icc u v,f k t=y → (k,t) ∈ F) ∧ F.card ≤ N) :
    ∑ k:Fin n,∫ t in u..v,|f' k t| ≤ (N : ℝ)*L:=by
  classical
  refine le_of_forall_pos_le_add fun ε hε=>?_;have huv_pos:0 < v - u:=sub_pos.mpr huv
  have Y27:(0 : ℝ) < (n : ℝ):=by exact_mod_cast hn
  let Y3 : ℝ:=ε / (4*(n : ℝ)*(v - u))
  have Y29:0 < Y3:=by positivity
  have h2:∀ k:Fin n,UniformContinuousOn (f' k) (Icc u v):=fun k =>
    isCompact_Icc.uniformContinuousOn_of_continuous (Y25 k)
  have hδ_ex:∀ k:Fin n,∃ δ > 0,∀ s ∈ Icc u v,∀ t ∈ Icc u v,|s - t| < δ → |f' k s - f' k t| < Y3:=fun k=>by
    obtain ⟨δ,hδ,h⟩:=Metric.uniformContinuousOn_iff.mp (h2 k) Y3 Y29;exact ⟨δ,hδ,fun s hs t ht hst=>h s hs t ht (by simpa [Real.dist_eq] using hst)⟩
  choose δ_f Y15 hδ_bd using hδ_ex
  let δ : ℝ:=(univ:Finset (Fin n)).inf'
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩ δ_f
  have hδ_p:0 < δ:=(Finset.lt_inf'_iff _).mpr fun k _=>Y15 k;obtain ⟨M,h53⟩:=exists_nat_gt ((v - u) / δ)
  have h3:0 < M:=by
    by_contra h0
    have h4:M=0:=by omega
    rw [h4,Nat.cast_zero] at h53;have:(0 : ℝ) < (v - u) / δ:=div_pos huv_pos hδ_p;linarith
  have hM_real:(0 : ℝ) < (M : ℝ):=Nat.cast_pos.mpr h3;have h5:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);let x : ℕ → ℝ:=D87 u v M;let h : ℝ:=(v - u) / (M : ℝ);have h6:0 < h:=div_pos huv_pos hM_real;have h7:h < δ:=(div_lt_iff₀ hM_real).mpr (by rw [mul_comm];exact (div_lt_iff₀ hδ_p).mp h53)
  have h8:∀ i : ℕ,i ≤ M → x i ∈ Icc u v:=fun i hi =>
    D91 huv.le h3 hi
  have h9:∀ i : ℕ,x (i+1) - x i=h:=fun i =>
    D92 u v h3 i
  have h10:∀ i : ℕ,x i ≤ x (i+1):=fun i=>by linarith [h9 i,h6]
  have h11:∀ k:Fin n,ContinuousOn (f k) (Icc u v):=fun k t ht =>
    (hf_deriv k t ht).continuousAt.continuousWithinAt
  have h12:∀ k:Fin n,∀ i:Fin M,∫ t in x i..x (i+1),|f' k t| ≤ |f k (x (i+1)) - f k (x i)|+2*Y3*h:=by
    intro k i;have h13:Icc (x i) (x (i+1)) ⊆ Icc u v:=Icc_subset_Icc (h8 i i.isLt.le).1 (h8 (i+1) i.isLt).2;have h14:uIcc (x i) (x (i+1)) ⊆ Icc u v:=(by rw [uIcc_of_le (h10 i)];exact h13)
    have h15:∀ t ∈ Icc (x i) (x (i+1)),|f' k t - f' k (x i)| ≤ Y3:=fun t ht=>by
      have hdist : |t - x i| < δ:=by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        calc t - x i ≤ x (i+1) - x i:=by linarith [ht.2]
          _ = h:=h9 i
          _ < δ:=h7
      exact (hδ_bd k t (h13 ht) (x i) (h8 i i.isLt.le) (hdist.trans_le (Finset.inf'_le _ (Finset.mem_univ k)))).le
    have h16:∫ t in x i..x (i+1),f' k t=f k (x (i+1)) - f k (x i):=intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht=>hf_deriv k t (h14 ht))
        (((Y25 k).mono h13).intervalIntegrable_of_Icc (h10 i))
    have h17 : |f' k (x i)*h - (f k (x (i+1)) - f k (x i))| ≤ Y3*h:=by
      have h18:∫ _t in x i..x (i+1),f' k (x i)=f' k (x i)*h:=(by rw [intervalIntegral.integral_const,smul_eq_mul,h9 i,mul_comm])
      rw [← h18,← h16,← intervalIntegral.integral_sub
        intervalIntegrable_const
        (((Y25 k).mono h13).intervalIntegrable_of_Icc (h10 i))]
      calc |∫ t in x i..x (i+1),(f' k (x i) - f' k t)|
          ≤ ∫ t in x i..x (i+1),|f' k (x i) - f' k t| :=by
            simpa only [norm_eq_abs] using
              (intervalIntegral.norm_integral_le_integral_norm (h10 i):‖∫ t in x i..x (i+1),(f' k (x i) - f' k t)‖ ≤ ∫ t in x i..x (i+1),‖f' k (x i) - f' k t‖)
        _ ≤ ∫ _t in x i..x (i+1),Y3:=by
            refine intervalIntegral.integral_mono_on (h10 i) ((continuousOn_const.sub ((Y25 k).mono h13)).abs.intervalIntegrable_of_Icc (h10 i))
              intervalIntegrable_const fun t ht=>?_
            rw [abs_sub_comm];exact h15 t ht
        _ = Y3*h:=by rw [intervalIntegral.integral_const,smul_eq_mul,h9 i,mul_comm]
    have h19 : |f' k (x i)| * h ≤ |f k (x (i+1)) - f k (x i)|+Y3*h:=(by have h1:=abs_sub_abs_le_abs_sub (f' k (x i)*h) (f k (x (i+1)) - f k (x i));rw [abs_mul,abs_of_pos h6] at h1;linarith)
    calc ∫ t in x i..x (i+1),|f' k t|
        ≤ ∫ _t in x i..x (i+1),(|f' k (x i)|+Y3):=by
          refine intervalIntegral.integral_mono_on (h10 i) (((Y25 k).mono h13).abs.intervalIntegrable_of_Icc (h10 i))
            intervalIntegrable_const fun t ht=>?_
          have h1:=abs_sub_abs_le_abs_sub (f' k t) (f' k (x i));linarith [h15 t ht]
      _ = |f' k (x i)| * h+Y3*h:=by
          rw [intervalIntegral.integral_const,smul_eq_mul,h9 i];ring
      _ ≤ |f k (x (i+1)) - f k (x i)|+2*Y3*h:=by linarith
  have h20:∀ k:Fin n,∫ t in u..v,|f' k t|=∑ i:Fin M,∫ t in x i..x (i+1),|f' k t| :=by
    intro k
    have h21:=intervalIntegral.sum_integral_adjacent_intervals (a:=x) (n:=M) (f:=fun t=> |f' k t|) (μ:=volume) fun i hi=>by
        have h22:Icc (x i) (x (i+1)) ⊆ Icc u v:=Icc_subset_Icc (h8 i hi.le).1 (h8 (i+1) hi).2;exact ((Y25 k).mono h22).abs.intervalIntegrable_of_Icc (h10 i)
    dsimp only [x] at h21;rw [D88,D89 h3] at h21;rw [← h21,Finset.sum_fin_eq_sum_range];refine sum_congr rfl fun i hi=>?_;rw [dif_pos (mem_range.mp hi)]
  have h23:∑ k:Fin n,∫ t in u..v,|f' k t| ≤ (∑ k:Fin n,∑ i:Fin M,|f k (x (i+1)) - f k (x i)|)+ε / 2:=by
    calc ∑ k:Fin n,∫ t in u..v,|f' k t|
        = ∑ k:Fin n,∑ i:Fin M,∫ t in x i..x (i+1),|f' k t| :=sum_congr rfl fun k _=>h20 k
      _ ≤ ∑ k:Fin n,∑ i:Fin M,(|f k (x (i+1)) - f k (x i)|+2*Y3*h) :=
          Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>h12 k i
      _ = (∑ k:Fin n,∑ i:Fin M,|f k (x (i+1)) - f k (x i)|) +
          (n : ℝ)*((M : ℝ)*(2*Y3*h)):=by
          simp only [Finset.sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = (∑ k:Fin n,∑ i:Fin M,|f k (x (i+1)) - f k (x i)|)+ε / 2:=by
          congr 1;have hMh:(M : ℝ)*h=v - u:=(by dsimp only [h];field_simp [hM_real.ne'])
          have h25:(n : ℝ)*((M : ℝ)*(2*Y3*h))=(n : ℝ)*(2*Y3*((M : ℝ)*h)):=by ring
          rw [h25,hMh];dsimp only [Y3];field_simp [Y27.ne',huv_pos.ne'];ring
  let lo:Fin n → Fin M → ℝ:=fun k i=>min (f k (x i)) (f k (x ((i : ℕ)+1)));let hi:Fin n → Fin M → ℝ:=fun k i=>max (f k (x i)) (f k (x ((i : ℕ)+1)))
  let ind:Fin n → Fin M → ℝ → ℝ:=fun k i =>
    (Ioo (lo k i) (hi k i)).indicator (fun _=>(1 : ℝ))
  have h26:∀ k:Fin n,∀ i:Fin M,∫ y : ℝ,ind k i y=|f k (x ((i : ℕ)+1)) - f k (x i)| :=by
    intro k i;dsimp only [ind];rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,mul_one,Measure.real,Real.volume_Ioo];dsimp only [lo,hi]
    rcases le_total (f k (x i)) (f k (x ((i : ℕ)+1))) with hle | hle
    · rw [max_eq_right hle,min_eq_left hle,abs_of_nonneg (sub_nonneg.mpr hle),ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    · rw [max_eq_left hle,min_eq_right hle,abs_of_nonpos (sub_nonpos.mpr hle),ENNReal.toReal_ofReal (sub_nonneg.mpr hle),neg_sub]
  have h27:∀ k:Fin n,∀ i:Fin M,Integrable (ind k i):=fun k i=>by
    dsimp only [ind];rw [integrable_indicator_iff measurableSet_Ioo];exact integrableOn_const (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  let G : ℝ → ℝ:=fun y=>∑ k:Fin n,∑ i:Fin M,ind k i y;have h28:∫ y : ℝ,G y=∑ k:Fin n,∑ i:Fin M,|f k (x (i+1)) - f k (x i)| :=(by dsimp only [G];rw [integral_finset_sum _ fun k _=>integrable_finset_sum _ fun i _=>h27 k i];refine sum_congr rfl fun k _=>?_;rw [integral_finset_sum _ fun i _=>h27 k i];exact sum_congr rfl fun i _=>h26 k i)
  have h29:∀ y : ℝ,G y ≤ S.indicator (fun _=>(N : ℝ)) y:=by
    intro y
    by_cases hyS:y ∈ S
    · rw [Set.indicator_of_mem hyS]
      obtain ⟨F,h54,h55⟩:=hcard y;let pairs:Finset (Fin n × Fin M):=univ.filter fun p=>y ∈ Ioo (lo p.1 p.2) (hi p.1 p.2)
      have h31:G y=(pairs.card : ℝ):=by
        have h32:G y=∑ p:Fin n × Fin M,ind p.1 p.2 y:=(by dsimp only [G];rw [Fintype.sum_prod_type]);rw [h32]
        calc ∑ p:Fin n × Fin M,ind p.1 p.2 y
            = ∑ p ∈ pairs,(1 : ℝ):=by
              rw [Finset.sum_filter];refine sum_congr rfl fun p _=>?_;dsimp only [ind]
              split_ifs with h34
              · exact Set.indicator_of_mem h34 _
              · exact Set.indicator_of_notMem h34 _
          _ = (pairs.card : ℝ):=by simp
      have h33:∀ p ∈ pairs,∃ t ∈ Ioo (x p.2) (x ((p.2 : ℕ)+1)),f p.1 t=y:=by
        intro p hp;have h34:=(Finset.mem_filter.mp hp).2;have h35:Icc (lo p.1 p.2) (hi p.1 p.2)=uIcc (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ)+1))):=(by dsimp only [lo,hi];rw [uIcc]);have h36:y ∈ uIcc (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ)+1))):=h35 ▸ Ioo_subset_Icc_self h34;have h22:Icc (x p.2) (x ((p.2 : ℕ)+1)) ⊆ Icc u v:=Icc_subset_Icc (h8 p.2 p.2.isLt.le).1 (h8 ((p.2 : ℕ)+1) p.2.isLt).2;have h37:uIcc (x p.2) (x ((p.2 : ℕ)+1)) ⊆ Icc u v:=(by rw [uIcc_of_le (h10 p.2)];exact h22)
        obtain ⟨t,ht_uIcc,h40⟩:=intermediate_value_uIcc
          ((h11 p.1).mono h37) h36
        rw [uIcc_of_le (h10 p.2)] at ht_uIcc
        have hne_l:t ≠ x p.2:=fun h=>by
          rw [h] at h40;have Y74:=h34;dsimp only [lo,hi] at Y74
          rcases le_total (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ)+1))) with hle | hle
          · rw [min_eq_left hle] at Y74;linarith [Y74.1]
          · rw [max_eq_left hle] at Y74;linarith [Y74.2]
        have h38:t ≠ x ((p.2 : ℕ)+1):=fun h=>by
          rw [h] at h40;have Y74:=h34;dsimp only [lo,hi] at Y74
          rcases le_total (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ)+1))) with hle | hle
          · rw [max_eq_right hle] at Y74;linarith [Y74.2]
          · rw [min_eq_right hle] at Y74;linarith [Y74.1]
        exact ⟨t,⟨lt_of_le_of_ne ht_uIcc.1 hne_l.symm,lt_of_le_of_ne ht_uIcc.2 h38⟩,h40⟩
      choose t_of ht_Ioo h40 using h33
      let φ : {p // p ∈ pairs} → Fin n × ℝ:=fun p=>(p.1.1,t_of p.1 p.2)
      have hφ_inj:Function.Injective φ:=by
        intro p₁ p₂ hpeq;have h39:p₁.1.1=p₂.1.1:=(Prod.ext_iff.mp hpeq).1;have ht_eq' : t_of p₁.1 p₁.2=t_of p₂.1 p₂.2:=(Prod.ext_iff.mp hpeq).2
        have h41:p₁.1.2=p₂.1.2:=by
          by_contra hne
          have ht1:=ht_Ioo p₁.1 p₁.2;have ht2:=ht_Ioo p₂.1 p₂.2;rw [ht_eq'] at ht1
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have hle:(p₁.1.2 : ℕ)+1 ≤ (p₂.1.2 : ℕ):=hlt;have h43:x (p₁.1.2+1) ≤ x p₂.1.2:=D90 huv.le h3 hle;linarith [ht1.2,ht2.1,h43]
          · have hle:(p₂.1.2 : ℕ)+1 ≤ (p₁.1.2 : ℕ):=hlt;have h43:x (p₂.1.2+1) ≤ x p₁.1.2:=D90 huv.le h3 hle;linarith [ht2.2,ht1.1,h43]
        exact Subtype.ext (Prod.ext h39 h41)
      have hφ_mem:∀ p:{p // p ∈ pairs},φ p ∈ F:=fun p=>by
        have h44:t_of p.1 p.2 ∈ Icc u v:=Icc_subset_Icc (h8 p.1.2 p.1.2.isLt.le).1 (h8 (p.1.2+1) p.1.2.isLt).2
            (Ioo_subset_Icc_self (ht_Ioo p.1 p.2))
        exact h54 p.1.1 (t_of p.1 p.2) h44 (h40 p.1 p.2)
      have hcard_le:pairs.card ≤ F.card:=by
        let ψ : {p // p ∈ pairs} → {q // q ∈ F}:=fun p=>⟨φ p,hφ_mem p⟩
        have hψ_inj:Function.Injective ψ:=fun p₁ p₂ h =>
          hφ_inj (Subtype.ext_iff.mp h)
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective ψ hψ_inj
      rw [h31]
      exact_mod_cast hcard_le.trans h55
    · rw [Set.indicator_of_notMem hyS]
      have hG0:G y=0:=by
        dsimp only [G];refine Finset.sum_eq_zero fun k _=>Finset.sum_eq_zero fun i _=>?_;dsimp only [ind]
        by_cases h34:y ∈ Ioo (lo k i) (hi k i)
        · exfalso
          have h35:Icc (lo k i) (hi k i)=uIcc (f k (x i)) (f k (x ((i : ℕ)+1))):=(by dsimp only [lo,hi];rw [uIcc]);have h36:y ∈ uIcc (f k (x i)) (f k (x ((i : ℕ)+1))):=h35 ▸ Ioo_subset_Icc_self h34;have h22:Icc (x i) (x ((i : ℕ)+1)) ⊆ Icc u v:=Icc_subset_Icc (h8 i i.isLt.le).1 (h8 ((i : ℕ)+1) i.isLt).2
          have h37:uIcc (x i) (x ((i : ℕ)+1)) ⊆ Icc u v:=(by rw [uIcc_of_le (h10 i)];exact h22);obtain ⟨t,h56,h40⟩:=intermediate_value_uIcc ((h11 k).mono h37) h36;exact hyS (h40 ▸ hS_mem k t (h37 h56))
        · exact Set.indicator_of_notMem h34 _
      rw [hG0]
  have h46:volume S ≠ ⊤:=ne_of_lt (hS_vol.trans_lt ENNReal.ofReal_lt_top);have h47:Integrable G:=integrable_finset_sum _ fun k _=>integrable_finset_sum _ fun i _=>h27 k i;have h48:Integrable (S.indicator (fun _=>(N : ℝ))):=(integrable_indicator_iff hS).mpr (integrableOn_const h46);have h49:∫ y : ℝ,G y ≤ ∫ y : ℝ,S.indicator (fun _=>(N : ℝ)) y:=integral_mono h47 h48 h29;have h50:∫ y : ℝ,S.indicator (fun _=>(N : ℝ)) y=(volume S).toReal*(N : ℝ):=(by rw [integral_indicator_const (N : ℝ) hS,smul_eq_mul,Measure.real])
  have h51:(volume S).toReal ≤ L:=(by simpa [ENNReal.toReal_ofReal hL] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_vol);rw [h28,h50] at h49
  have hNL:(volume S).toReal*(N : ℝ) ≤ (N : ℝ)*L:=(by rw [mul_comm];exact mul_le_mul_of_nonneg_left h51 (Nat.cast_nonneg N));linarith [h23,h49,hNL]
end EP
namespace H4
open Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology
section FourierOrthogonality
def D94 {n : ℕ} (hn:0 < n):Fin n × ℕ ≃ ℕ where
  toFun p:=(p.1 : ℕ)+p.2*n
  invFun j:=(⟨j % n,Nat.mod_lt j hn⟩,j / n)
  left_inv p:=by
    ext
    · simp [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p.1.isLt]
    · simp [Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt p.1.isLt]
  right_inv j:=by dsimp;rw [mul_comm (j / n) n,Nat.mod_add_div]
set_option maxHeartbeats 800000 in
lemma D95 {n : ℕ} (hn:0 < n) {α : Type*} [NormedAddCommGroup α]
    [CompleteSpace α] {f : ℕ → α} (hf:Summable f) :
    ∑' j : ℕ,f j=∑ r:Fin n,∑' m : ℕ,f ((r : ℕ)+m*n):=by
  have hf_prod:Summable (f ∘ D94 hn):=(D94 hn).summable_iff.mpr hf
  have hrow:∀ r:Fin n,Summable (fun m : ℕ=>(f ∘ D94 hn) (r,m)):=fun r=>
    hf_prod.comp_injective (fun _ _ h=>(Prod.mk.inj h).2)
  have h1:∑' p:Fin n × ℕ,(f ∘ D94 hn) p=∑' r:Fin n,∑' m : ℕ,(f ∘ D94 hn) (r,m):=
    hf_prod.tsum_prod' hrow
  have h2:(∑' r:Fin n,∑' m : ℕ,(f ∘ D94 hn) (r,m))=∑ r:Fin n,∑' m : ℕ,f ((r : ℕ)+m*n):=
    (tsum_fintype _).trans (Finset.sum_congr rfl fun r _=>by dsimp only [Function.comp_apply,D94];rfl)
  exact ((D94 hn).tsum_eq f).symm.trans (h1.trans h2)
lemma D96 {n : ℕ} (hn:0 < n) (d : ℤ):∑ ν : Fin n,Complex.exp (2*Real.pi*I*(d : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))=if (n : ℤ) ∣ d then (n : ℂ) else 0:=by
  have h0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hn.ne'
  set ζ : ℂ:=Complex.exp (2*Real.pi*I*(d : ℂ) / (n : ℂ))
  have h2:∀ ν : Fin n,Complex.exp (2*Real.pi*I*(d : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))=ζ^(ν : ℕ):=(by intro ν;rw [← Complex.exp_nat_mul];congr 1;ring);simp_rw [h2];rw [Fin.sum_univ_eq_sum_range (fun k=>ζ^k) n]
  by_cases hd:(n : ℤ) ∣ d
  · rw [if_pos hd]
    obtain ⟨k,rfl⟩:=hd
    have hζ : ζ=1:=by
      have h3:2*Real.pi*I*(((n : ℤ)*k : ℤ) : ℂ) / (n : ℂ)=(k : ℂ)*(2*Real.pi*I):=(by push_cast;field_simp [h0]);dsimp [ζ];rw [h3,Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · rw [if_neg hd]
    have hζ_ne : ζ ≠ 1:=by
      intro h1;rw [Complex.exp_eq_one_iff] at h1;obtain ⟨k,hk⟩:=h1;have h4:(2*Real.pi*I : ℂ) ≠ 0:=(by simp [Real.pi_ne_zero,Complex.I_ne_zero])
      have h5:(d : ℂ) / (n : ℂ)=(k : ℂ):=by
        have h6:(2*Real.pi*I : ℂ)*((d : ℂ) / (n : ℂ))=(2*Real.pi*I : ℂ)*(k : ℂ):=by
          calc (2*Real.pi*I : ℂ)*((d : ℂ) / (n : ℂ))
              = 2*Real.pi*I*(d : ℂ) / (n : ℂ):=by ring
            _ = (k : ℂ)*(2*Real.pi*I):=hk
            _ = (2*Real.pi*I : ℂ)*(k : ℂ):=by ring
        exact mul_left_cancel₀ h4 h6
      have h7:(d : ℂ)=((k*(n : ℤ) : ℤ) : ℂ):=(by have h:=(div_eq_iff h0).mp h5;push_cast;exact h)
      have h8:d=k*(n : ℤ):=by exact_mod_cast h7
      exact hd ⟨k,by linarith⟩
    have hζn : ζ^n=1:=by
      rw [← Complex.exp_nat_mul];have h3:(n : ℂ)*(2*Real.pi*I*(d : ℂ) / (n : ℂ))=d*(2*Real.pi*I):=(by field_simp [h0]);rw [h3,Complex.exp_int_mul_two_pi_mul_I]
    have h6:=geom_sum_mul ζ n;rw [hζn,sub_self] at h6;exact (mul_eq_zero.mp h6).resolve_right (sub_ne_zero.mpr hζ_ne)
lemma D97 (h : ℕ → ℂ) {n : ℕ} (hn:6 ≤ n) (hsumm:Summable (fun j : ℕ=>‖h (j+2)‖^2)) {ρ : ℝ} (hρ : 1 < ρ):Summable (fun j : ℕ=>‖h (j+2)‖*ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ)))):=by
  have h0:(0 : ℝ) < (n : ℝ):=by positivity
  have Y31:0 < ρ:=by linarith
  have h1 : ρ^(-2 / (n : ℝ)) < 1:=Real.rpow_lt_one_of_one_lt_of_neg hρ (div_neg_of_neg_of_pos (by norm_num) h0);have h2:0 ≤ ρ^(-2 / (n : ℝ)):=Real.rpow_nonneg Y31.le _
  have h3:Summable (fun j : ℕ=>(ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))))^2):=by
    have h4:(fun j : ℕ=>(ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))))^2)=(fun j : ℕ=>ρ^(-4 / (n : ℝ))*(ρ^(-2 / (n : ℝ)))^j):=(by ext j;rw [← Real.rpow_natCast,← Real.rpow_mul Y31.le,← Real.rpow_natCast,← Real.rpow_mul Y31.le,← Real.rpow_add Y31];congr 1;push_cast;ring);rw [h4];exact (summable_geometric_of_lt_one h2 h1).mul_left _
  refine Summable.of_nonneg_of_le
    (fun j=>mul_nonneg (norm_nonneg _) (Real.rpow_nonneg Y31.le _))
    (fun j=>?_) ((hsumm.add h3).mul_left (1 / 2 : ℝ))
  have h5:0 ≤ (‖h (j+2)‖ - ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))))^2:=sq_nonneg _;linarith
noncomputable def D98 (h : ℕ → ℂ) (n : ℕ) (ρ θ : ℝ) (r:Fin n) : ℂ:=∑' m : ℕ,h ((r : ℕ)+m*n+2)*((ρ^(-((((r : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*(((((r : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ) : ℂ))
lemma D99 (h : ℕ → ℂ) {n : ℕ} (hn:6 ≤ n) (hsumm:Summable (fun j : ℕ=>‖h (j+2)‖^2)) {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ):(ρ^(1 / (n : ℝ) - 1) / (n : ℝ))*(∑ ν : Fin n,‖(1 : ℂ)+∑' j : ℕ,h (j+2)*((ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))‖^2) - ρ^(1 / (n : ℝ) - 1)=ρ^(1 / (n : ℝ) - 1)*(2*(D98 h n ρ θ ⟨n - 2,by omega⟩).re+∑ r:Fin n,‖D98 h n ρ θ r‖^2):=by
  have Y27:0 < n:=by omega
  have Y31:0 < ρ:=by linarith
  let S:Fin n → ℂ:=fun ν =>
    ∑' j : ℕ,h (j+2)*((ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))
  have hs_abs:Summable (fun j : ℕ=>‖h (j+2)‖*ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ)))):=D97 h hn hsumm hρ
  have hs_ν : ∀ ν : Fin n,Summable (fun j : ℕ =>
      h (j+2)*((ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))):=by
    intro ν;refine hs_abs.of_norm_bounded fun j=>?_;let ang : ℝ:= -(((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ));have h0 : -I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)=(ang : ℂ)*I:=(by dsimp [ang];push_cast;ring);rw [norm_mul,norm_mul,norm_real,norm_of_nonneg (Real.rpow_nonneg Y31.le _),h0,norm_exp_ofReal_mul_I,mul_one]
  have h2:∀ ν : Fin n,S ν=∑ r:Fin n,D98 h n ρ θ r*Complex.exp (-2*Real.pi*I*(((r : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)):=by
    intro ν;dsimp [S];rw [D95 Y27 (hs_ν ν)];refine sum_congr rfl fun r _=>?_
    have h3:∀ m : ℕ,h ((r : ℕ)+m*n+2)*((ρ^(-((((r : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*(((((r : ℕ)+m*n+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))=(h ((r : ℕ)+m*n+2)*((ρ^(-((((r : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*(((((r : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ) : ℂ)))*Complex.exp (-2*Real.pi*I*(((r : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)):=by
      intro m;have h4:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr Y27.ne';have h0 : -I*(((((r : ℕ)+m*n+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)=(-I*(((((r : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ) : ℂ))+(-2*Real.pi*I*(((r : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))+((-(m*ν : ℤ) : ℤ) : ℂ)*(2*Real.pi*I):=(by push_cast;field_simp [h4];ring);rw [h0,Complex.exp_add,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one];ring
    simp_rw [h3];rw [tsum_mul_right]
    rfl
  let r₀:Fin n:=⟨n - 2,by omega⟩
  have h5:(n : ℤ) ∣ -(((r₀ : ℕ)+2 : ℕ) : ℤ):=by
    refine ⟨-1,?_⟩
    have h6:(r₀ : ℕ)+2=n:=by dsimp [r₀];omega
    exact_mod_cast (by omega : -(((r₀ : ℕ)+2 : ℕ) : ℤ)=(n : ℤ)*(-1))
  have h7:∀ r:Fin n,r ≠ r₀ → ¬ ((n : ℤ) ∣ -(((r : ℕ)+2 : ℕ) : ℤ)):=by
    intro r hne hdiv;obtain ⟨k,hk⟩:=hdiv;have h8:(r : ℕ) < n:=r.isLt;have h9:(r : ℕ) ≠ n - 2:=fun h=>hne (Fin.ext h)
    have h10 : -(n : ℤ) - 1 ≤ -(((r : ℕ)+2 : ℕ) : ℤ):=by omega
    have h11 : -(((r : ℕ)+2 : ℕ) : ℤ) ≤ -2:=by omega
    have h13:k=-1:=by
      have:(n : ℤ)*k ≤ -2:=by linarith
      have : -(n : ℤ) - 1 ≤ (n : ℤ)*k:=by linarith
      nlinarith
    rw [h13] at hk;omega
  have h14:∑ ν : Fin n,S ν=(n : ℂ)*D98 h n ρ θ r₀:=by
    simp_rw [h2];rw [Finset.sum_comm]
    have h15:∀ r:Fin n,∑ ν : Fin n,D98 h n ρ θ r*Complex.exp (-2*Real.pi*I*(((r : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))=if r=r₀ then (n : ℂ)*D98 h n ρ θ r else 0:=by
      intro r;rw [← Finset.mul_sum];have h16:∀ ν : Fin n,Complex.exp (-2*Real.pi*I*(((r : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))=Complex.exp (2*Real.pi*I*((-(((r : ℕ)+2 : ℕ) : ℤ) : ℤ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)):=(by intro ν;congr 1;push_cast;ring);simp_rw [h16,D96 Y27 (-(((r : ℕ)+2 : ℕ) : ℤ))]
      by_cases hr:r=r₀
      · subst hr;rw [if_pos h5,if_pos rfl,mul_comm]
      · rw [if_neg (h7 r hr),if_neg hr,mul_zero]
    simp only [h15,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  have h17:∑ ν : Fin n,star (S ν)=(n : ℂ)*star (D98 h n ρ θ r₀):=by
    have h1:∑ ν : Fin n,star (S ν)=star (∑ ν : Fin n,S ν):=(by rw [← star_sum]);rw [h1,h14,star_mul,mul_comm (star (D98 h n ρ θ r₀))];congr 1;simp
  have h18:∑ ν : Fin n,S ν*star (S ν)=(n : ℂ)*∑ r:Fin n,D98 h n ρ θ r*star (D98 h n ρ θ r):=by
    simp_rw [h2]
    have h19:∀ ν : Fin n,(∑ r₁:Fin n,D98 h n ρ θ r₁*Complex.exp (-2*Real.pi*I*(((r₁ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)))*star (∑ r₂:Fin n,D98 h n ρ θ r₂*Complex.exp (-2*Real.pi*I*(((r₂ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)))=∑ r₁:Fin n,∑ r₂:Fin n,(D98 h n ρ θ r₁*star (D98 h n ρ θ r₂))*Complex.exp (2*Real.pi*I*(((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)):=by
      intro ν;rw [star_sum,Finset.sum_mul];refine sum_congr rfl fun r₁ _=>?_;rw [Finset.mul_sum];refine sum_congr rfl fun r₂ _=>?_;rw [star_mul,Complex.star_def,← Complex.exp_conj]
      have h20:starRingEnd ℂ
          (-2*Real.pi*I*(((r₂ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)) =
          2*Real.pi*I*(((r₂ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ):=by
        simp [map_div₀,map_mul,map_add,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
      rw [h20];have h21:Complex.exp (-2*Real.pi*I*(((r₁ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))*Complex.exp (2*Real.pi*I*(((r₂ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))=Complex.exp (2*Real.pi*I*(((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)):=(by rw [← Complex.exp_add];congr 1;push_cast;ring)
      calc (D98 h n ρ θ r₁ *
            Complex.exp (-2*Real.pi*I*(((r₁ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))) *
          (Complex.exp (2*Real.pi*I*(((r₂ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))*starRingEnd ℂ (D98 h n ρ θ r₂))
          = (D98 h n ρ θ r₁*starRingEnd ℂ (D98 h n ρ θ r₂))*(Complex.exp (-2*Real.pi*I*(((r₁ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))*Complex.exp (2*Real.pi*I*(((r₂ : ℕ)+2 : ℕ) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ))):=by ring
        _ = (D98 h n ρ θ r₁*starRingEnd ℂ (D98 h n ρ θ r₂)) *
            Complex.exp (2*Real.pi*I*(((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)):=by rw [h21]
    simp_rw [h19];rw [Finset.sum_comm]
    have h22:∀ r₁:Fin n,(∑ ν : Fin n,∑ r₂:Fin n,(D98 h n ρ θ r₁*star (D98 h n ρ θ r₂))*Complex.exp (2*Real.pi*I*(((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)))=(n : ℂ)*(D98 h n ρ θ r₁*star (D98 h n ρ θ r₁)):=by
      intro r₁;rw [Finset.sum_comm]
      have h23:∀ r₂:Fin n,(∑ ν : Fin n,(D98 h n ρ θ r₁*star (D98 h n ρ θ r₂))*Complex.exp (2*Real.pi*I*(((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ)*((ν : ℕ) : ℂ) / (n : ℂ)))=if r₂=r₁ then (n : ℂ)*(D98 h n ρ θ r₁*star (D98 h n ρ θ r₂)) else 0:=by
        intro r₂;rw [← Finset.mul_sum,D96 Y27 (((r₂ : ℕ) : ℤ) - (r₁ : ℕ))]
        by_cases h12:r₂=r₁
        · subst h12;rw [sub_self,if_pos (dvd_zero _),if_pos rfl,mul_comm]
        · have h25 : ¬ ((n : ℤ) ∣ (((r₂ : ℕ) : ℤ) - (r₁ : ℕ))):=by
            rintro ⟨k,hk⟩;have:(r₂ : ℕ) < n:=r₂.isLt;have:(r₁ : ℕ) < n:=r₁.isLt
            have hk0:k=0:=by nlinarith
            rw [hk0,mul_zero] at hk;exact h12 (Fin.ext (by omega))
          rw [if_neg h25,if_neg h12,mul_zero]
      simp only [h23,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    simp_rw [h22,← Finset.mul_sum]
  have h27:∑ ν : Fin n,((1 : ℂ)+S ν)*star ((1 : ℂ)+S ν)=(n : ℂ)*((1 : ℂ)+D98 h n ρ θ r₀+star (D98 h n ρ θ r₀)+∑ r:Fin n,D98 h n ρ θ r*star (D98 h n ρ θ r)):=by
    have h28:∀ ν : Fin n,((1 : ℂ)+S ν)*star ((1 : ℂ)+S ν)=1+S ν+star (S ν)+S ν*star (S ν):=fun ν=>by
      rw [star_add,star_one];ring
    simp_rw [h28,Finset.sum_add_distrib,sum_const,Finset.card_fin,nsmul_eq_mul,mul_one,h14,h17,h18];ring
  have hre:(∑ ν : Fin n,‖(1 : ℂ)+S ν‖^2)=(n : ℝ)*(1+2*(D98 h n ρ θ r₀).re+∑ r:Fin n,‖D98 h n ρ θ r‖^2):=by
    have h30:=congrArg Complex.re h27;have h31:(∑ ν : Fin n,((1 : ℂ)+S ν)*star ((1 : ℂ)+S ν)).re=∑ ν : Fin n,‖(1 : ℂ)+S ν‖^2:=(by rw [Complex.re_sum];refine sum_congr rfl fun ν _=>?_;rw [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,ofReal_re])
    have h32:((n : ℂ)*((1 : ℂ)+D98 h n ρ θ r₀+star (D98 h n ρ θ r₀)+∑ r:Fin n,D98 h n ρ θ r*star (D98 h n ρ θ r))).re=(n : ℝ)*(1+2*(D98 h n ρ θ r₀).re+∑ r:Fin n,‖D98 h n ρ θ r‖^2):=by
      have h33:(∑ r:Fin n,D98 h n ρ θ r*star (D98 h n ρ θ r)).re=∑ r:Fin n,‖D98 h n ρ θ r‖^2:=(by rw [Complex.re_sum];refine sum_congr rfl fun r _=>?_;rw [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,ofReal_re]);have h34:(star (D98 h n ρ θ r₀)).re=(D98 h n ρ θ r₀).re:=(by simp [Complex.star_def]);rw [mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.add_re,Complex.add_re,Complex.add_re,Complex.one_re,h34,h33];ring
    linarith
  have h35:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr Y27.ne'
  calc (ρ^(1 / (n : ℝ) - 1) / (n : ℝ))*(∑ ν : Fin n,‖(1 : ℂ)+S ν‖^2) - ρ^(1 / (n : ℝ) - 1)
      = (ρ^(1 / (n : ℝ) - 1) / (n : ℝ))*((n : ℝ)*(1+2*(D98 h n ρ θ r₀).re+∑ r:Fin n,‖D98 h n ρ θ r‖^2)) - ρ^(1 / (n : ℝ) - 1):=by rw [hre]
    _ = _:=by field_simp [h35];ring
end FourierOrthogonality
section OneDimIntegrals
lemma D100 {a : ℝ} (ha:0 < a) {α : ℝ} (hα : 1 < α):IntegrableOn (fun r : ℝ=>r^(-α)) (Ioi a) ∧ ∫ r in Ioi a,r^(-α)=a^(1 - α) / (α - 1):=by
  let g : ℝ → ℝ:=fun r=> -(r^(1 - α)) / (α - 1);have hα1 : α - 1 ≠ 0:=(sub_pos.mpr hα).ne';have h0:0 < α - 1:=sub_pos.mpr hα
  have h3:∀ r ∈ Ici a,HasDerivAt g (r^(-α)) r:=by
    intro r hr;have hr_pos:0 < r:=lt_of_lt_of_le ha hr;have hd:HasDerivAt (fun x : ℝ=>x^(1 - α)) ((1 - α)*r^((1 - α) - 1)) r:=hasDerivAt_rpow_const (Or.inl hr_pos.ne');have hd2:HasDerivAt g (-((1 - α)*r^((1 - α) - 1)) / (α - 1)) r:=(hd.neg).div_const (α - 1);refine hd2.congr_deriv ?_
    have h4:(1 - α) - 1=-α:=by ring
    rw [h4];field_simp [hα1];ring
  have h5:∀ r ∈ Ioi a,0 ≤ r^(-α):=fun r hr =>
    Real.rpow_nonneg (lt_trans ha hr).le _
  have h6:Tendsto g atTop (𝓝 0):=by
    have h1:Tendsto (fun r : ℝ=>r^(-(α - 1))) atTop (𝓝 0):=tendsto_rpow_neg_atTop h0;have h2:g=(fun r : ℝ=> -(r^(-(α - 1))) / (α - 1)):=(by ext r;dsimp [g];congr 2;ring)
    rw [h2];simpa using (h1.neg).div_const (α - 1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' h3 h5 h6,?_⟩;rw [integral_Ioi_of_hasDerivAt_of_nonneg' h3 h5 h6,zero_sub];dsimp [g];ring
end OneDimIntegrals
section SumAndTermwise
lemma D101 {w a : ℕ → ℝ} (hw_nn:∀ d : ℕ,0 ≤ w d) (hw_sum:Summable w) (ha_nn:∀ m : ℕ,0 ≤ a m) (ha_sq:Summable (fun m : ℕ=>a m^2)):Summable (fun pq : ℕ × ℕ=>w ((pq.1 : ℤ) - pq.2).natAbs*(a pq.1*a pq.2)) ∧ ∑' pq : ℕ × ℕ,w ((pq.1 : ℤ) - pq.2).natAbs*(a pq.1*a pq.2) ≤ 2*(∑' d : ℕ,w d)*∑' m : ℕ,a m^2:=by
  let g : ℕ × ℕ → ℝ:=fun pq=>w ((pq.1 : ℤ) - pq.2).natAbs*((a pq.1^2+a pq.2^2) / 2)
  have h0:∀ pq : ℕ × ℕ,0 ≤ g pq:=fun pq=>by
    dsimp [g];exact mul_nonneg (hw_nn _) (by positivity)
  have h3:∀ (p : ℕ) (s2:Finset ℕ),∑ q ∈ s2,w ((p : ℤ) - q).natAbs ≤ 2*∑' d : ℕ,w d:=by
    intro p s2;let h4:=s2.filter (fun q=>q < p);let h5:=s2.filter (fun q=>p ≤ q)
    have h6:∑ q ∈ s2,w ((p : ℤ) - q).natAbs=(∑ q ∈ h4,w ((p : ℤ) - q).natAbs)+∑ q ∈ h5,w ((p : ℤ) - q).natAbs:=by
      have h7:Disjoint h4 h5:=Finset.disjoint_filter.mpr fun q _ h1 h2=>by omega
      have h8:h4 ∪ h5=s2:=by
        ext q;simp only [h4,h5,Finset.mem_union,Finset.mem_filter];constructor
        · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
        · intro h;rcases lt_or_ge q p with hq | hq <;> [exact Or.inl ⟨h,hq⟩;exact Or.inr ⟨h,hq⟩]
      rw [← h8,Finset.sum_union h7]
    have h9:∑ q ∈ h4,w ((p : ℤ) - q).natAbs ≤ ∑' d : ℕ,w d:=by
      have h10:∑ q ∈ h4,w ((p : ℤ) - q).natAbs=∑ q ∈ h4,w (p - q):=by
        refine sum_congr rfl fun q hq=>?_;have hqp:q < p:=(Finset.mem_filter.mp hq).2
        have h11:(p : ℤ) - (q : ℤ)=((p - q : ℕ) : ℤ):=by rw [Nat.cast_sub hqp.le]
        rw [h11,Int.natAbs_natCast]
      rw [h10]
      have h12:Set.InjOn (fun q : ℕ=>p - q) ↑h4:=fun q₁ hq₁ q₂ hq₂ heq=>by
        have h1:q₁ < p:=(Finset.mem_filter.mp hq₁).2;have h2:q₂ < p:=(Finset.mem_filter.mp hq₂).2
        zify [h1.le,h2.le] at heq;linarith
      rw [← Finset.sum_image h12];exact hw_sum.sum_le_tsum _ (fun d _=>hw_nn d)
    have h13:∑ q ∈ h5,w ((p : ℤ) - q).natAbs ≤ ∑' d : ℕ,w d:=by
      have h10:∑ q ∈ h5,w ((p : ℤ) - q).natAbs=∑ q ∈ h5,w (q - p):=by
        refine sum_congr rfl fun q hq=>?_;have hpq:p ≤ q:=(Finset.mem_filter.mp hq).2
        have h11:(p : ℤ) - (q : ℤ)=-((q - p : ℕ) : ℤ):=by rw [Nat.cast_sub hpq];ring
        rw [h11,Int.natAbs_neg,Int.natAbs_natCast]
      rw [h10]
      have h12:Set.InjOn (fun q : ℕ=>q - p) ↑h5:=fun q₁ hq₁ q₂ hq₂ heq=>by
        have h1:p ≤ q₁:=(Finset.mem_filter.mp hq₁).2;have h2:p ≤ q₂:=(Finset.mem_filter.mp hq₂).2
        zify [h1,h2] at heq;linarith
      rw [← Finset.sum_image h12];exact hw_sum.sum_le_tsum _ (fun d _=>hw_nn d)
    linarith
  have h15:∀ s:Finset (ℕ × ℕ),∑ pq ∈ s,g pq ≤ 2*(∑' d : ℕ,w d)*∑' m : ℕ,a m^2:=by
    intro s;let s1:=s.image Prod.fst;let s2:=s.image Prod.snd
    have h11:s ⊆ s1 ×ˢ s2:=fun pq hpq =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpq,Finset.mem_image_of_mem _ hpq⟩
    have h16:∑ pq ∈ s,g pq ≤ ∑ pq ∈ s1 ×ˢ s2,g pq:=Finset.sum_le_sum_of_subset_of_nonneg h11 (fun pq _ _=>h0 pq)
    have h17:∑ pq ∈ s1 ×ˢ s2,g pq=(∑ p ∈ s1,a p^2*∑ q ∈ s2,w ((p : ℤ) - q).natAbs) / 2+(∑ q ∈ s2,a q^2*∑ p ∈ s1,w ((q : ℤ) - p).natAbs) / 2:=by
      rw [Finset.sum_product]
      have h18:(∑ p ∈ s1,∑ q ∈ s2,w ((p : ℤ) - q).natAbs*((a p^2+a q^2) / 2))=(∑ p ∈ s1,∑ q ∈ s2,w ((p : ℤ) - q).natAbs*a p^2 / 2)+(∑ q ∈ s2,∑ p ∈ s1,w ((q : ℤ) - p).natAbs*a q^2 / 2):=by
        have h19:∀ p q : ℕ,w ((p : ℤ) - q).natAbs*((a p^2+a q^2) / 2)=w ((p : ℤ) - q).natAbs*a p^2 / 2+w ((p : ℤ) - q).natAbs*a q^2 / 2:=fun p q=>by ring
        simp_rw [h19,Finset.sum_add_distrib];congr 1;rw [Finset.sum_comm];refine sum_congr rfl fun q _=>sum_congr rfl fun p _=>?_
        have hab:((p : ℤ) - q).natAbs=((q : ℤ) - p).natAbs:=by rw [← Int.natAbs_neg,neg_sub]
        rw [hab]
      dsimp [g];rw [h18];congr 1
      · rw [Finset.sum_div];refine sum_congr rfl fun p _=>?_
        rw [← Finset.sum_div,Finset.mul_sum]
        refine congrArg (· / 2) (sum_congr rfl fun _ _=>by ring)
      · rw [Finset.sum_div];refine sum_congr rfl fun q _=>?_
        rw [← Finset.sum_div,Finset.mul_sum]
        refine congrArg (· / 2) (sum_congr rfl fun _ _=>by ring)
    have hb1:∑ p ∈ s1,a p^2*∑ q ∈ s2,w ((p : ℤ) - q).natAbs ≤ (2*∑' d : ℕ,w d)*∑' m : ℕ,a m^2:=by
      calc ∑ p ∈ s1,a p^2*∑ q ∈ s2,w ((p : ℤ) - q).natAbs
          ≤ ∑ p ∈ s1,a p^2*(2*∑' d : ℕ,w d):=Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (h3 p s2) (sq_nonneg _)
        _ = (2*∑' d : ℕ,w d)*∑ p ∈ s1,a p^2:=by rw [← Finset.sum_mul,mul_comm]
        _ ≤ (2*∑' d : ℕ,w d)*∑' m : ℕ,a m^2 :=
            mul_le_mul_of_nonneg_left (ha_sq.sum_le_tsum _ fun m _=>sq_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg hw_nn))
    have hb2:∑ q ∈ s2,a q^2*∑ p ∈ s1,w ((q : ℤ) - p).natAbs ≤ (2*∑' d : ℕ,w d)*∑' m : ℕ,a m^2:=by
      calc ∑ q ∈ s2,a q^2*∑ p ∈ s1,w ((q : ℤ) - p).natAbs
          ≤ ∑ q ∈ s2,a q^2*(2*∑' d : ℕ,w d):=Finset.sum_le_sum fun q _=>mul_le_mul_of_nonneg_left (h3 q s1) (sq_nonneg _)
        _ = (2*∑' d : ℕ,w d)*∑ q ∈ s2,a q^2:=by rw [← Finset.sum_mul,mul_comm]
        _ ≤ (2*∑' d : ℕ,w d)*∑' m : ℕ,a m^2 :=
            mul_le_mul_of_nonneg_left (ha_sq.sum_le_tsum _ fun m _=>sq_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg hw_nn))
    linarith
  have hg_sum:Summable g:=summable_of_sum_le h0 h15;have h23:∑' pq : ℕ × ℕ,g pq ≤ 2*(∑' d : ℕ,w d)*∑' m : ℕ,a m^2:=hg_sum.tsum_le_of_sum_le h15
  have hpt:∀ pq : ℕ × ℕ,w ((pq.1 : ℤ) - pq.2).natAbs*(a pq.1*a pq.2) ≤ g pq:=fun pq=>by
    dsimp [g];refine mul_le_mul_of_nonneg_left ?_ (hw_nn _);have hsq:0 ≤ (a pq.1 - a pq.2)^2:=sq_nonneg _;linarith
  have hf_sum:Summable (fun pq : ℕ × ℕ=>w ((pq.1 : ℤ) - pq.2).natAbs*(a pq.1*a pq.2)):=Summable.of_nonneg_of_le (fun pq=>mul_nonneg (hw_nn _) (mul_nonneg (ha_nn _) (ha_nn _))) hpt hg_sum;exact ⟨hf_sum,(hf_sum.tsum_le_tsum hpt hg_sum).trans h23⟩
private lemma norm_sq_tsum_fourier (u : ℕ → ℂ) (hu : Summable (fun m : ℕ => ‖u m‖)) (θ : ℝ) :
    ‖∑' m : ℕ, u m * Complex.exp (-I * (m : ℂ) * (θ : ℂ))‖ ^ 2 =
    ∑' pq : ℕ × ℕ, ((u pq.1 * star (u pq.2)) *
      Complex.exp (-I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re := by
  let f : ℕ → ℂ := fun m => u m * Complex.exp (-I * (m : ℂ) * (θ : ℂ))
  have hf : Summable (fun m : ℕ => ‖f m‖) := by
    refine hu.congr fun m => ?_
    dsimp only [f]
    have h4 : -I * (m : ℂ) * (θ : ℂ) = ((-((m : ℝ) * θ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, h4, norm_exp_ofReal_mul_I, mul_one]
  have hfs : Summable (fun m : ℕ => ‖star (f m)‖) := by simpa only [norm_star] using hf
  have h9 : ‖∑' m : ℕ, f m‖ ^ 2 = ((∑' m : ℕ, f m) * star (∑' m : ℕ, f m)).re := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ofReal_re]
  change ‖∑' m : ℕ, f m‖ ^ 2 = _
  rw [h9, tsum_star, tsum_mul_tsum_of_summable_norm hf hfs,
    Complex.re_tsum (summable_mul_of_summable_norm hf hfs)]
  refine tsum_congr fun pq => congrArg Complex.re ?_
  have hconj : starRingEnd ℂ (-I * (pq.2 : ℂ) * (θ : ℂ)) = I * (pq.2 : ℂ) * (θ : ℂ) := by
    simp [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
  have hstar_f : star (f pq.2) = star (u pq.2) * Complex.exp (I * (pq.2 : ℂ) * (θ : ℂ)) := by
    dsimp only [f]; rw [Complex.star_def, map_mul, ← Complex.exp_conj, hconj, ← Complex.star_def]
  have h12 : Complex.exp (-I * (pq.1 : ℂ) * (θ : ℂ)) * Complex.exp (I * (pq.2 : ℂ) * (θ : ℂ)) =
      Complex.exp (-I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  dsimp only [f]
  rw [hstar_f, mul_mul_mul_comm, h12]
lemma D102 (h : ℕ → ℂ) {n : ℕ} (hn:6 ≤ n) (hsumm:Summable (fun j : ℕ=>‖h (j+2)‖^2)) {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) (r:Fin n):‖D98 h n ρ θ r‖^2=∑' pq : ℕ × ℕ,((h ((r : ℕ)+pq.1*n+2)*((ρ^(-((((r : ℕ)+pq.1*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ))*star (h ((r : ℕ)+pq.2*n+2)*((ρ^(-((((r : ℕ)+pq.2*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ))*Complex.exp (-I*((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ)*(θ : ℂ))).re:=by
  have Y27:0 < n:=by omega
  have Y31:0 < ρ:=by linarith
  let u : ℕ → ℂ:=fun m=>h ((r : ℕ)+m*n+2)*((ρ^(-((((r : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)
  have hs_abs:Summable (fun j : ℕ=>‖h (j+2)‖*ρ^(-(((j+2 : ℕ) : ℝ) / (n : ℝ)))):=D97 h hn hsumm hρ
  have h0:Summable (fun m : ℕ=>‖u m‖):=by
    refine (hs_abs.comp_injective (fun m₁ m₂ h=>Nat.mul_right_cancel Y27 (Nat.add_left_cancel h):Function.Injective (fun m : ℕ=>(r : ℕ)+m*n))).congr fun m=>?_
    dsimp only [Function.comp_apply,u];rw [norm_mul,norm_real,norm_of_nonneg (Real.rpow_nonneg Y31.le _)]
  have h6:D98 h n ρ θ r=Complex.exp (-I*(((((r : ℕ)+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ) : ℂ))*∑' m : ℕ,u m*Complex.exp (-I*(m : ℂ)*(θ : ℂ)):=by
    dsimp only [D98,u];rw [← tsum_mul_left];congr 1;ext m
    have h4 : -I*(((((r : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ) : ℂ)=(-I*(((((r : ℕ)+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ) : ℂ))+(-I*(m : ℂ)*(θ : ℂ)):=(by have h7:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr Y27.ne';push_cast;field_simp [h7];ring)
    rw [h4,Complex.exp_add];ring
  have h8:‖D98 h n ρ θ r‖=‖∑' m : ℕ,u m*Complex.exp (-I*(m : ℂ)*(θ : ℂ))‖:=by
    have h4 : -I*(((((r : ℕ)+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ) : ℂ)=((-((((r : ℕ)+2 : ℕ) : ℝ)*θ / (n : ℝ)) : ℝ) : ℂ)*I:=(by push_cast;ring)
    rw [h6,norm_mul,h4,norm_exp_ofReal_mul_I,one_mul]
  rw [h8,norm_sq_tsum_fourier u h0 θ]
end SumAndTermwise
end H4
namespace H3
open Polynomial Complex MeasureTheory Set Filter Real Metric
open scoped BigOperators Topology NNReal
section ComplexMobiusFamily
open MH
noncomputable def D103 (β : ℂ) (r : ℝ) (s : ℝ) : ℂ:=(r : ℂ) / (1 - (s : ℂ)*β*(r : ℂ))
lemma D104 {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {r : ℝ} (hr:r ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ)*β*(r : ℂ) ≠ 0:=by
  have h2:‖(s : ℂ)‖ ≤ 1:=(by rw [norm_real,norm_of_nonneg hs.1];exact hs.2);have h3:‖(r : ℂ)‖ ≤ 1:=(by rw [norm_real,norm_eq_abs,abs_le];exact hr)
  have h4:‖(s : ℂ)*β*(r : ℂ)‖ ≤ 11 / 20:=by
    rw [norm_mul,norm_mul]
    calc ‖(s : ℂ)‖*‖β‖*‖(r : ℂ)‖
        ≤ 1*(11 / 20)*1:=by gcongr
      _ = 11 / 20:=by ring
  intro h0;have h1:(1 : ℂ)=(s : ℂ)*β*(r : ℂ):=sub_eq_zero.mp h0
  have hn:‖(1 : ℂ)‖ ≤ 11 / 20:=by rw [h1];exact h4
  norm_num at hn
lemma D105 {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {r : ℝ} (hr:r ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1) :
    ‖D103 β r s‖ ≤ (1 - ‖β‖)⁻¹:=by
  have h0:‖(s : ℂ)‖ ≤ 1:=(by rw [norm_real,norm_of_nonneg hs.1];exact hs.2);have h1:‖(r : ℂ)‖ ≤ 1:=(by rw [norm_real,norm_eq_abs,abs_le];exact hr)
  have h2:1 - ‖β‖ ≤ ‖1 - (s : ℂ)*β*(r : ℂ)‖:=by
    have h3:=norm_sub_norm_le (1 : ℂ) ((s : ℂ)*β*(r : ℂ));rw [norm_one] at h3
    have h4:‖(s : ℂ)*β*(r : ℂ)‖ ≤ ‖β‖:=by
      rw [norm_mul,norm_mul]
      calc ‖(s : ℂ)‖*‖β‖*‖(r : ℂ)‖
          ≤ 1*‖β‖*1:=by gcongr
        _ = ‖β‖:=by ring
    linarith
  have h5:0 < 1 - ‖β‖:=by linarith
  dsimp only [D103];rw [norm_div]
  calc ‖(r : ℂ)‖ / ‖1 - (s : ℂ)*β*(r : ℂ)‖
      ≤ 1 / (1 - ‖β‖):=div_le_div₀ zero_le_one h1 h5 h2
    _ = (1 - ‖β‖)⁻¹:=one_div _
lemma D106 {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {r : ℝ} (hr:r ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ=>D103 β r t) (β*(D103 β r s)^2) s:=by
  have h0:1 - (s : ℂ)*β*(r : ℂ) ≠ 0:=D104 hβ hr hs;have h2:HasDerivAt (fun t : ℝ=>(1 : ℂ) - (t : ℂ)*β*(r : ℂ)) (-β*(r : ℂ)) s:=(by have ht:HasDerivAt (fun t : ℝ=>(t : ℂ)) 1 s:=Complex.ofRealCLM.hasDerivAt;have h1:=((ht.mul_const β).mul_const (r : ℂ)).const_sub (1 : ℂ);exact h1.congr_deriv (by ring))
  have hdiv:=(hasDerivAt_const s (r : ℂ)).div h2 h0
  exact hdiv.congr_deriv (by
    dsimp only [D103];field_simp [h0]
    ring)
noncomputable def D107 (m : ℕ) (β : ℂ) (y:Fin m → ℂ):Fin m → ℂ:=fun k=>β*(D61 m (D69 m y)).coeff k
lemma D108 (m : ℕ) (β : ℂ):ContDiff ℂ 1 (D107 m β):=by
  suffices h:ContDiff ℂ 2 (D107 m β) from h.of_le one_le_two
  rw [contDiff_pi];intro k;unfold D107;refine contDiff_const.mul ?_
  have h1:∀ r,ContDiff ℂ 2 (fun y:Fin m → ℂ=>(D69 m y).coeff r):=by
    intro r;simp_rw [D70]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ _
    · exact contDiff_const
  have h0:∀ r,ContDiff ℂ 2 (fun y:Fin m → ℂ=>(derivative (D69 m y)).coeff r):=(by intro r;simp_rw [coeff_derivative];exact (h1 (r+1)).mul contDiff_const);have h2:(fun y:Fin m → ℂ=>(D61 m (D69 m y)).coeff k)=fun y=> -((X^2*derivative (D69 m y)).coeff k)+((C (m : ℂ)*X - C ((D69 m y).coeff (m - 1)))*D69 m y).coeff k:=(by ext y;simp [D61]);rw [h2]
  refine (D29 (fun _=>contDiff_const) h0 k).neg.add
    (D29 (fun r=>?_) h1 k)
  simp_rw [coeff_sub,coeff_C_mul,coeff_X,coeff_C]
  exact contDiff_const.sub
    (by split_ifs <;> [exact h1 (m - 1);exact contDiff_const])
lemma D109 {n : ℕ} (hn:2 ≤ n) (β : ℂ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S:Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (β • D27 (γ s)) S s) (k : ℕ) :
    HasDerivWithinAt (fun t=>(D26 (γ t)).coeff k) (β*(D61 (n - 1) (D26 (γ s))).coeff k) S s:=by
  have hfd:=((D38 hn k (γ s)).hasFDerivAt).restrictScalars ℝ;have h0:=hfd.comp_hasDerivWithinAt s hγ
  have h1:(fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k) (γ s)).restrictScalars ℝ
      (β • D27 (γ s)) =
      β*(D61 (n - 1) (D26 (γ s))).coeff k:=by
    change fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(D26 x).coeff k) (γ s) (β • D27 (γ s))=_;rw [map_smul,smul_eq_mul,D65 hn (γ s) k]
  simpa [Function.comp_def,h1] using h0
lemma D110 {n : ℕ} (hn:2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {b : ℝ} (hb0:0 ≤ b) (hb1:b ≤ 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_cont:ContinuousOn α (Icc 0 b))
    (Y43:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt α (β • D27 (α s)) (Icc 0 b) s)
    {r:Fin (n - 1) → ℝ} (hr:∀ j:Fin (n - 1),r j ∈ Icc (-1 : ℝ) 1)
    (hinit:D26 (α 0)=∏ j:Fin (n - 1),(X - C (D103 β (r j) 0))) :
    ∀ s ∈ Icc (0 : ℝ) b,D26 (α s)=∏ j:Fin (n - 1),(X - C (D103 β (r j) s)):=by
  let h2 : ℝ → ℂ[X]:=fun s=>∏ j:Fin (n - 1),(X - C (D103 β (r j) s));let h3 : ℝ → Fin (n - 1) → ℂ:=fun s k=>(D26 (α s)).coeff k;let h4 : ℝ → Fin (n - 1) → ℂ:=fun s k=>(h2 s).coeff k;have h5:∀ s,(D26 (α s)).Monic:=fun s=>Matrix.charpoly_monic _
  have h6:∀ s,(D26 (α s)).natDegree=n - 1:=fun s=>by
    rw [D26,D25,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have h7:∀ s,(h2 s).Monic:=fun s =>
    monic_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)
  have h8:∀ s,(h2 s).natDegree=n - 1:=fun s=>by
    dsimp only [h2];rw [natDegree_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)];simp [natDegree_X_sub_C]
  have h9:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt h3 (D107 (n - 1) β (h3 s)) (Icc 0 b) s:=(by intro s hs;rw [hasDerivWithinAt_pi];intro k;have hk:=D109 hn β (Y43 s hs) k;have hcp:D69 (n - 1) (h3 s)=D26 (α s):=D71 (h5 s) (h6 s);refine hk.congr_deriv ?_;simp only [D107,hcp])
  have h11:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt h4 (D107 (n - 1) β (h4 s)) (Icc 0 b) s:=by
    intro s hs;have h12:s ∈ Icc (0 : ℝ) 1:=⟨hs.1,hs.2.trans hb1⟩;rw [hasDerivWithinAt_pi];intro k;have h1:=D73 univ (w:=fun j=>D103 β (r j)) (c:=β) (s:=s) (fun j _=>D106 hβ (hr j) h12) k;have hmp:D69 (n - 1) (h4 s)=h2 s:=D71 (h7 s) (h8 s);have h14:(h2 s).coeff (n - 1 - 1)=-∑ j:Fin (n - 1),D103 β (r j) s:=(by have:=D62 univ (fun j:Fin (n - 1)=>D103 β (r j) s) (by simp;omega);simpa [h2] using this);refine (h1.hasDerivWithinAt (s:=Icc 0 b)).congr_deriv ?_;simp only [D107,hmp,D61,card_univ,Fintype.card_fin,h14,map_neg,sub_neg_eq_add,h2]
  have h15:ContinuousOn h3 (Icc 0 b):=fun s hs=>(h9 s hs).continuousWithinAt;have h16:ContinuousOn h4 (Icc 0 b):=fun s hs=>(h11 s hs).continuousWithinAt;obtain ⟨B₁,hB₁⟩:=isCompact_Icc.exists_bound_of_continuousOn h15;obtain ⟨B₂,hB₂⟩:=isCompact_Icc.exists_bound_of_continuousOn h16;let B : ℝ:=max (max B₁ B₂) 1
  obtain ⟨K,hK⟩:=D72
    (D108 (n - 1) β) (0:Fin (n - 1) → ℂ) B
  have h17:∀ t ∈ Ico (0 : ℝ) b,h3 t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h18:∀ t ∈ Ico (0 : ℝ) b,h4 t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h19:∀ t ∈ Ico (0 : ℝ) b,HasDerivWithinAt h3 (D107 (n - 1) β (h3 t)) (Ici t) t:=by
    intro t ht;have h20:Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t):=(by refine mem_nhdsWithin.mpr ⟨Iio b,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h9 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h20
  have h21:∀ t ∈ Ico (0 : ℝ) b,HasDerivWithinAt h4 (D107 (n - 1) β (h4 t)) (Ici t) t:=by
    intro t ht;have h20:Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t):=(by refine mem_nhdsWithin.mpr ⟨Iio b,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h11 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h20
  have h22:dist (h3 0) (h4 0) ≤ 0:=by
    have h0:h3 0=h4 0:=(by ext k;simp only [h3,h4,h2,hinit]);rw [h0,dist_self]
  have h23:=dist_le_of_trajectories_ODE_of_mem (v:=fun _ y=>D107 (n - 1) β y) (s:=fun _=>closedBall 0 B) (fun _ _=>hK) h15 h19 h17 h16 h21 h18 h22;intro s hs
  have hd0:dist (h3 s) (h4 s) ≤ 0:=by simpa only [zero_mul] using h23 s hs
  have h25:h3 s=h4 s:=dist_le_zero.mp hd0;change D26 (α s)=h2 s;rw [← D71 (h5 s) (h6 s),← D71 (h7 s) (h8 s)];exact congr_arg (D69 (n - 1)) h25
lemma D111 {n : ℕ} (hn:2 ≤ n) (F : ℂ[X]) (hFm:F.Monic) (hFd:F.natDegree=n) (hFc:F.coeff (n - 1)=0) (hFcv:∀ x : ℂ,F.derivative.IsRoot x → (F.eval x).im=0 ∧ |(F.eval x).re| ≤ 1):∃ r:Fin (n - 1) → ℝ,(∀ j:Fin (n - 1),r j ∈ Icc (-1 : ℝ) 1) ∧ ∀ β : ℂ,D26 (D1 n F)=∏ j:Fin (n - 1),(X - C (D103 β (r j) 0)):=by
  have h0:D0 (D1 n F)=F:=D6 hn hFm hFd hFc
  obtain ⟨cF,h6⟩:=D59
    (D12 hn hFm hFd) (D13 hn hFm hFd)
  let r:Fin (n - 1) → ℝ:=fun i=>(F.eval (cF i)).re
  have h2:∀ i:Fin (n - 1),r i ∈ Icc (-1 : ℝ) 1:=by
    intro i
    have h3:F.derivative.IsRoot (cF i):=by
      have h1:(D8 n F).eval (cF i)=0:=(by rw [h6,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp));rw [D8,eval_mul,eval_C] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    exact abs_le.mp (hFcv (cF i) h3).2
  have h4:∀ i:Fin (n - 1),F.eval (cF i)=(r i : ℂ):=by
    intro i
    have h3:F.derivative.IsRoot (cF i):=by
      have h1:(D8 n F).eval (cF i)=0:=(by rw [h6,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp));rw [D8,eval_mul,eval_C] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    apply Complex.ext
    · rfl
    · simpa using (hFcv (cF i) h3).1
  refine ⟨r,h2,fun β=>?_⟩;have h5:=D60 hn (D4 hn (D1 n F)) (D3 hn (D1 n F)) (by rwa [h0]);change D25 n (D0 (D1 n F))=_;rw [h5];refine Finset.prod_congr rfl fun j _=>?_;rw [h0,h4 j];simp [D103]
lemma D112 {n : ℕ} (hn:2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {a:Fin (n - 1) → ℂ} {r:Fin (n - 1) → ℝ} (hr:∀ j,r j ∈ Icc (-1 : ℝ) 1)
    {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1)
    (hcp:D26 a=∏ j:Fin (n - 1),(X - C (D103 β (r j) s))) :
    ∀ x : ℂ,(D0 a).derivative.IsRoot x → ‖(D0 a).eval x‖ ≤ (1 - ‖β‖)⁻¹:=by
  intro x hx;have hm:=D4 hn a;have hd:=D3 hn a
  obtain ⟨cA,h5⟩:=D59
    (D12 hn hm hd) (D13 hn hm hd)
  have h0:=D60 hn hm hd h5;have h1:(D8 n (D0 a)).eval x=0:=(by rw [D8,eval_mul,eval_C,hx,mul_zero])
  rw [h5,eval_prod,Finset.prod_eq_zero_iff] at h1;obtain ⟨j₀,_,h6⟩:=h1;have h2:x=cA j₀:=sub_eq_zero.mp (by simpa using h6);have h3:(D26 a).eval ((D0 a).eval x)=0:=(by change (D25 n (D0 a)).eval _ = 0;rw [h0,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [h2]));rw [hcp,eval_prod,Finset.prod_eq_zero_iff] at h3;obtain ⟨k₀,_,h7⟩:=h3;have h4:(D0 a).eval x=D103 β (r k₀) s:=sub_eq_zero.mp (by simpa using h7);rw [h4];exact D105 hβ (hr k₀) hs
lemma D113 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {vf : ℝ → E → E} {a m b : ℝ} (ham:a ≤ m) (hmb:m ≤ b)
    (hfg:f m=g m)
    (hf:∀ s ∈ Icc a m,HasDerivWithinAt f (vf s (f s)) (Icc a m) s)
    (hg:∀ s ∈ Icc m b,HasDerivWithinAt g (vf s (g s)) (Icc m b) s) :
    let h:=fun s=>if s ≤ m then f s else g s
    ∀ s ∈ Icc a b,HasDerivWithinAt h (vf s (h s)) (Icc a b) s:=by
  intro h s hs;have h0:Icc a b=Icc a m ∪ Icc m b:=(Icc_union_Icc_eq_Icc ham hmb).symm;have h1:EqOn h f (Icc a m):=fun t ht=>if_pos ht.2
  have h2:EqOn h g (Icc m b):=fun t ht=>by
    by_cases h3:t ≤ m
    · have h4:t=m:=le_antisymm h3 ht.1;subst h4;simp [h,hfg]
    · simp [h,h3]
  rcases lt_trichotomy s m with hsm | rfl | hms
  · have h5:Icc a m ∈ 𝓝[Icc a b] s:=by
      refine mem_nhdsWithin.mpr ⟨Iio m,isOpen_Iio,hsm,?_⟩;intro t ⟨ht1,ht2⟩;exact ⟨ht2.1,le_of_lt ht1⟩
    have hf':=(hf s ⟨hs.1,hsm.le⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h1 ht) (h1 ⟨hs.1,hsm.le⟩)
    have h6:vf s (f s)=vf s (h s):=congrArg (vf s) (h1 ⟨hs.1,hsm.le⟩).symm;rw [h6] at hf';exact hf'.mono_of_mem_nhdsWithin h5
  · have hf':=(hf s ⟨ham,le_rfl⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h1 ht) (h1 ⟨ham,le_rfl⟩)
    have hg':=(hg s ⟨le_rfl,hmb⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h2 ht) (h2 ⟨le_rfl,hmb⟩)
    have h6:vf s (f s)=vf s (h s):=by simp [h]
    have h7:vf s (g s)=vf s (h s):=by simp [h,hfg]
    rw [h6] at hf';rw [h7] at hg';rw [h0];exact hf'.union hg'
  · have h5:Icc m b ∈ 𝓝[Icc a b] s:=by
      refine mem_nhdsWithin.mpr ⟨Ioi m,isOpen_Ioi,hms,?_⟩;intro t ⟨ht1,ht2⟩;exact ⟨le_of_lt ht1,ht2.2⟩
    have hg':=(hg s ⟨hms.le,hs.2⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h2 ht) (h2 ⟨hms.le,hs.2⟩)
    have h7:vf s (g s)=vf s (h s):=congrArg (vf s) (h2 ⟨hms.le,hs.2⟩).symm;rw [h7] at hg';exact hg'.mono_of_mem_nhdsWithin h5
lemma D114 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v:E) (a : ℝ) :
    HasDerivWithinAt f v (Icc a a) a:=by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h0:Icc a a \ {a}=∅:=by ext x;simp
  simp [h0]
lemma D115 {n : ℕ} (hn:2 ≤ n) (F : ℂ[X]) (hFm:F.Monic) (hFd:F.natDegree=n) (hFc:F.coeff (n - 1)=0) (hFcv:∀ x : ℂ,F.derivative.IsRoot x → (F.eval x).im=0 ∧ |(F.eval x).re| ≤ 1):∃ R_coeff : ℝ,0 < R_coeff ∧ ∀ β ∈ closedBall (0 : ℂ) (11 / 20),∃ y : ℝ → Fin (n - 1) → ℂ,y 0=D1 n F ∧ (∀ s ∈ Icc (0 : ℝ) 1,‖y s‖ ≤ R_coeff) ∧ (∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt y (β • D27 (y s)) (Icc 0 1) s):=by
  obtain ⟨R_coeff,h30,h31⟩:=D68 hn (M:=(20 / 9 : ℝ)) (by norm_num);obtain ⟨r,h32,h33⟩:=D111 hn F hFm hFd hFc hFcv
  have h0:‖D1 n F‖ ≤ R_coeff:=by
    apply h31;have h2:=h33 0
    have h3:(1 - ‖(0 : ℂ)‖)⁻¹ ≤ (20 / 9 : ℝ):=by norm_num
    intro x hx
    exact (D112 hn (β:=0) (by norm_num) h32
      (left_mem_Icc.mpr zero_le_one) h2 x hx).trans h3
  let h4 : ℝ:=R_coeff+1;have Y71:Continuous (D27 (n:=n)):=(D40 hn).continuous
  obtain ⟨L_raw,h34⟩:=(isCompact_closedBall (0:Fin (n - 1) → ℂ) h4).exists_bound_of_continuousOn
    Y71.continuousOn
  obtain ⟨K_vf,hK_vf⟩:=D72
    (D74 hn) (0:Fin (n - 1) → ℂ) h4
  let h5 : ℝ≥0:=⟨max L_raw 1,by positivity⟩
  let N : ℕ:=Nat.ceil (h5 : ℝ)+1
  have hN_pos:0 < N:=by positivity
  have h6:(h5 : ℝ) ≤ N:=le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _);refine ⟨R_coeff,h30,fun β hβ=>?_⟩;rw [mem_closedBall_zero_iff] at hβ
  have h7:∀ k : ℕ,k ≤ N → ∃ y : ℝ → Fin (n - 1) → ℂ,y 0=D1 n F ∧ (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),‖y s‖ ≤ R_coeff) ∧ (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),HasDerivWithinAt y (β • D27 (y s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s):=by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _=>D1 n F,rfl,fun _ _=>h0,fun s hs=>?_⟩;simp only [Nat.cast_zero,zero_div] at hs ⊢;have h8:s=0:=le_antisymm hs.2 hs.1;subst h8;exact D114 _ _ 0
    | succ k ih =>
      obtain ⟨y_prev,hy0,h36,h37⟩:=ih (Nat.le_of_succ_le hkN);let h9 : ℝ:=(k : ℝ) / (N : ℝ);let h10 : ℝ:=((k+1 : ℕ) : ℝ) / (N : ℝ);have h11:h9 ≤ h10:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N);have h12:(0 : ℝ) ≤ h9:=div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have h13:h10 ≤ 1:=by
        dsimp only [h10];rw [div_le_one (by positivity)]
        exact_mod_cast hkN
      let t₀:Icc h9 h10:=⟨h9,left_mem_Icc.mpr h11⟩;let x₀:Fin (n - 1) → ℂ:=y_prev h9;have h14:‖x₀‖ ≤ R_coeff:=h36 h9 ⟨h12,le_rfl⟩
      have h15:closedBall x₀ ((1 : ℝ≥0) : ℝ) ⊆ closedBall (0:Fin (n - 1) → ℂ) h4:=by
        intro z hz;rw [mem_closedBall_iff_norm] at hz;rw [mem_closedBall_zero_iff]
        calc ‖z‖ ≤ ‖z - x₀‖+‖x₀‖:=by simpa using norm_add_le (z - x₀) x₀
          _ ≤ 1+R_coeff:=add_le_add hz h14
          _ = h4:=by dsimp [h4];ring
      let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun _ x=>β • D27 x
      have hPL:IsPicardLindelof vf t₀ x₀ 1 0 h5 K_vf:={
        lipschitzOnWith:=fun _ _=>by
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_;rw [dist_eq_norm,dist_eq_norm];dsimp only [vf];rw [← smul_sub,norm_smul]
          have hβ1:‖β‖ ≤ 1:=by linarith
          have hl:=hK_vf.dist_le_mul x (h15 hx) y (h15 hy);rw [dist_eq_norm,dist_eq_norm] at hl
          calc ‖β‖*‖D27 x - D27 y‖
              ≤ 1*((K_vf : ℝ)*‖x - y‖):=mul_le_mul hβ1 hl (norm_nonneg _) zero_le_one
            _ = (K_vf : ℝ)*‖x - y‖:=one_mul _
        continuousOn:=fun _ _=>continuousOn_const
        norm_le:=fun _ _ x hx=>by
          dsimp only [vf];rw [norm_smul]
          have hβ1:‖β‖ ≤ 1:=by linarith
          have hr1:‖D27 x‖ ≤ L_raw:=h34 x (h15 hx)
          calc ‖β‖*‖D27 x‖ ≤ 1*(h5 : ℝ) :=
                mul_le_mul hβ1 (hr1.trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
            _ = (h5 : ℝ):=one_mul _
        mul_max_le:=by
          have h17:max (h10 - t₀) (t₀ - h9)=1 / (N : ℝ):=by
            dsimp only [t₀,h9,h10];have h1:((k+1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)=1 / (N : ℝ):=(by push_cast;ring);rw [h1,sub_self,max_eq_left (by positivity)]
          rw [h17]
          have hN0:(0 : ℝ) < (N : ℝ):=by exact_mod_cast hN_pos
          calc (h5 : ℝ)*(1 / (N : ℝ))=(h5 : ℝ) / (N : ℝ):=by ring
            _ ≤ 1:=(div_le_one hN0).mpr h6
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ):=by norm_num
      }
      obtain ⟨α,hα0,Y43⟩:=hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀;let h19 : ℝ → Fin (n - 1) → ℂ:=fun s=>if s ≤ h9 then y_prev s else α s;have h21:=D113 h12 h11 (hα0.symm) h37 Y43;have h22:ContinuousOn h19 (Icc 0 h10):=fun s hs=>(h21 s hs).continuousWithinAt;have h23:h19 0=D1 n F:=(by dsimp only [h19];rw [if_pos h12,hy0])
      have h24:D26 (h19 0)=∏ j:Fin (n - 1),(X - C (D103 β (r j) 0)):=(by rw [h23];exact h33 β)
      have h25:=D110 hn hβ (le_trans h12 h11) h13
        h22 h21 h32 h24
      have h26:∀ s ∈ Icc (0 : ℝ) h10,‖h19 s‖ ≤ R_coeff:=by
        intro s hs;apply h31
        have h1b:(1 - ‖β‖)⁻¹ ≤ (20 / 9 : ℝ):=by
          have h28:(0 : ℝ) < 1 - ‖β‖:=by linarith
          rw [inv_le_comm₀ h28 (by norm_num)];linarith
        intro x hx
        exact (D112 hn hβ h32 ⟨hs.1,hs.2.trans h13⟩
          (h25 s hs) x hx).trans h1b
      exact ⟨h19,h23,h26,h21⟩
  obtain ⟨y,hy0,h36,h37⟩:=h7 N le_rfl;have hNN:(N : ℝ) / (N : ℝ)=1:=div_self (Nat.cast_ne_zero.mpr hN_pos.ne');rw [hNN] at h36 h37;exact ⟨y,hy0,h36,h37⟩
lemma D116 {n : ℕ} (hn:2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {y₁ y₂ : ℝ → Fin (n - 1) → ℂ}
    (h1_0:y₁ 0=y₂ 0)
    (h1_ode:∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt y₁ (β • D27 (y₁ s)) (Icc 0 1) s)
    (h2_ode:∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt y₂ (β • D27 (y₂ s)) (Icc 0 1) s) :
    ∀ s ∈ Icc (0 : ℝ) 1,y₁ s=y₂ s:=by
  have h0:ContinuousOn y₁ (Icc 0 1):=fun s hs=>(h1_ode s hs).continuousWithinAt;have h1:ContinuousOn y₂ (Icc 0 1):=fun s hs=>(h2_ode s hs).continuousWithinAt;obtain ⟨B₁,h8⟩:=isCompact_Icc.exists_bound_of_continuousOn h0;obtain ⟨B₂,h9⟩:=isCompact_Icc.exists_bound_of_continuousOn h1;let B : ℝ:=max (max B₁ B₂) 1
  obtain ⟨K,hK⟩:=D72
    (D74 hn) (0:Fin (n - 1) → ℂ) B
  have hK' : LipschitzOnWith K (fun x=>β • D27 (n:=n) x) (closedBall (0:Fin (n - 1) → ℂ) B):=by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_;rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul];have hl:=hK.dist_le_mul x hx y hy;rw [dist_eq_norm,dist_eq_norm] at hl
    calc ‖β‖*‖D27 x - D27 y‖ ≤ 1*((K : ℝ)*‖x - y‖) :=
          mul_le_mul (by linarith) hl (norm_nonneg _) zero_le_one
      _ = (K : ℝ)*‖x - y‖:=one_mul _
  have h2:∀ t ∈ Ico (0 : ℝ) 1,y₁ t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (h8 t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h3:∀ t ∈ Ico (0 : ℝ) 1,y₂ t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (h9 t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h4:∀ t ∈ Ico (0 : ℝ) 1,HasDerivWithinAt y₁ (β • D27 (y₁ t)) (Ici t) t:=by
    intro t ht;have h5:Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t:=(by refine mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h1_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h5
  have h6:∀ t ∈ Ico (0 : ℝ) 1,HasDerivWithinAt y₂ (β • D27 (y₂ t)) (Ici t) t:=by
    intro t ht;have h5:Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t:=(by refine mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h2_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h5
  have h7:=dist_le_of_trajectories_ODE_of_mem (v:=fun _ y=>β • D27 (n:=n) y) (s:=fun _=>closedBall (0:Fin (n - 1) → ℂ) B) (fun _ _=>hK') h0 h4 h2 h1 h6 h3 (by rw [h1_0,dist_self]);intro s hs;exact dist_le_zero.mp (by simpa only [zero_mul] using h7 s hs)
lemma D117 {n : ℕ} (hn:2 ≤ n) (β : ℂ)
    {y : ℝ → Fin (n - 1) → ℂ} (Y44:ContinuousOn y (Icc 0 1)) :
    ∃ z : ℝ → Fin (n - 1) → ℂ,z 0=0 ∧ (∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt z
        (D27 (y s)+β • (fderiv ℂ D27 (y s) (z s))) (Icc 0 1) s):=by
  let h0 : ℝ → (Fin (n - 1) → ℂ) →L[ℂ] (Fin (n - 1) → ℂ):=fun s =>
    β • fderiv ℂ (D27 (n:=n)) (y s)
  let c₀ : ℝ → (Fin (n - 1) → ℂ):=fun s=>D27 (y s);have hrem_cd:ContDiff ℂ 2 (D27 (n:=n)):=D39 hn;have hfderiv_cont:Continuous (fun x:Fin (n - 1) → ℂ=>fderiv ℂ (D27 (n:=n)) x):=hrem_cd.continuous_fderiv (by simp);have Y95:ContinuousOn (fun s=>h0 s) (Icc 0 1):=(continuousOn_const (c:=β)).smul (hfderiv_cont.continuousOn.comp Y44 (mapsTo_univ _ _));have Y87:ContinuousOn c₀ (Icc 0 1):=(D40 hn).continuous.continuousOn.comp Y44 (mapsTo_univ _ _);obtain ⟨K_op,h23⟩:=isCompact_Icc.exists_bound_of_continuousOn Y95;obtain ⟨C₀,hC₀⟩:=isCompact_Icc.exists_bound_of_continuousOn Y87
  let Knn : ℝ≥0:=⟨max K_op 1,by positivity⟩
  let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun s z=>c₀ s+h0 s z;let N : ℕ:=2*Nat.ceil (Knn : ℝ)+2
  have hN_pos:0 < N:=by positivity
  have h3:2*(Knn : ℝ) ≤ N:=by
    have h1:(Knn : ℝ) ≤ Nat.ceil (Knn : ℝ):=Nat.le_ceil _;have h2:(2 : ℝ)*Nat.ceil (Knn : ℝ) ≤ N:=(by exact_mod_cast (by omega:2*Nat.ceil (Knn : ℝ) ≤ 2*Nat.ceil (Knn : ℝ)+2))
    linarith
  have h4:∀ k : ℕ,k ≤ N → ∃ z : ℝ → Fin (n - 1) → ℂ,z 0=0 ∧ ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),HasDerivWithinAt z (vf s (z s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s:=by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _=>0,rfl,fun s hs=>?_⟩;simp only [Nat.cast_zero,zero_div] at hs ⊢;have h5:s=0:=le_antisymm hs.2 hs.1;subst h5;exact D114 _ _ 0
    | succ k ih =>
      obtain ⟨z_prev,hz0,h26⟩:=ih (Nat.le_of_succ_le hkN);let h6 : ℝ:=(k : ℝ) / (N : ℝ);let h7 : ℝ:=((k+1 : ℕ) : ℝ) / (N : ℝ);have h8:h6 ≤ h7:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N);have h9:(0 : ℝ) ≤ h6:=div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have h10:h7 ≤ 1:=(by dsimp only [h7];rw [div_le_one (by positivity)];exact_mod_cast hkN);let t₀:Icc h6 h7:=⟨h6,left_mem_Icc.mpr h8⟩;let x₀:Fin (n - 1) → ℂ:=z_prev h6;let C₁ : ℝ:=max C₀ 0+(Knn : ℝ)*‖x₀‖
      have h11:0 ≤ C₁:=by positivity
      let Y9 : ℝ≥0:=⟨max (2*C₁ / (N : ℝ)) 1,by positivity⟩
      let h12 : ℝ≥0:=⟨C₁+(Knn : ℝ)*(Y9 : ℝ),by positivity⟩
      have hPL:IsPicardLindelof vf t₀ x₀ Y9 0 h12 Knn:={
        lipschitzOnWith:=fun s hs=>by
          have h13:s ∈ Icc (0 : ℝ) 1:=⟨le_trans h9 hs.1,hs.2.trans h10⟩;refine LipschitzOnWith.of_dist_le_mul fun x _ y _=>?_;rw [dist_eq_norm,dist_eq_norm];dsimp only [vf];rw [add_sub_add_left_eq_sub,← map_sub]
          exact (ContinuousLinearMap.le_opNorm (h0 s) (x - y)).trans
            (mul_le_mul_of_nonneg_right ((h23 s h13).trans (le_max_left _ _)) (norm_nonneg _))
        continuousOn:=fun x _=>by
          have h14:Icc h6 h7 ⊆ Icc (0 : ℝ) 1:=fun s hs=>⟨le_trans h9 hs.1,hs.2.trans h10⟩;refine (Y87.mono h14).add ?_;exact (Y95.mono h14).clm_apply continuousOn_const
        norm_le:=fun s hs x hx=>by
          have h13:s ∈ Icc (0 : ℝ) 1:=⟨le_trans h9 hs.1,hs.2.trans h10⟩;rw [mem_closedBall_iff_norm] at hx
          have h15:‖x‖ ≤ ‖x₀‖+(Y9 : ℝ):=by
            calc ‖x‖=‖(x - x₀)+x₀‖:=by ring_nf
              _ ≤ ‖x - x₀‖+‖x₀‖:=norm_add_le _ _
              _ ≤ (Y9 : ℝ)+‖x₀‖:=add_le_add hx le_rfl
              _ = ‖x₀‖+(Y9 : ℝ):=by ring
          dsimp only [vf]
          calc ‖c₀ s+(h0 s) x‖ ≤ ‖c₀ s‖+‖(h0 s) x‖:=norm_add_le _ _
            _ ≤ C₀+‖h0 s‖*‖x‖:=add_le_add (hC₀ s h13) (ContinuousLinearMap.le_opNorm _ _)
            _ ≤ max C₀ 0+(Knn : ℝ)*(‖x₀‖+(Y9 : ℝ)):=by
                refine add_le_add (le_max_left _ _) ?_;exact mul_le_mul ((h23 s h13).trans (le_max_left _ _)) h15 (norm_nonneg _) (by positivity)
            _ = (h12 : ℝ):=by
                change max C₀ 0+(Knn : ℝ)*(‖x₀‖+(Y9 : ℝ))=C₁+(Knn : ℝ)*(Y9 : ℝ);dsimp only [C₁];ring
        mul_max_le:=by
          have h14:max (h7 - t₀) (t₀ - h6)=1 / (N : ℝ):=by
            dsimp only [t₀,h6,h7]
            have h1:((k+1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)=1 / (N : ℝ):=by push_cast;ring
            rw [h1,sub_self,max_eq_left (by positivity)]
          rw [h14]
          have hN0:(0 : ℝ) < (N : ℝ):=by exact_mod_cast hN_pos
          have h1:C₁*(1 / (N : ℝ)) ≤ (Y9 : ℝ) / 2:=(by have hle:2*C₁ / (N : ℝ) ≤ (Y9 : ℝ):=le_max_left _ _;linarith [show C₁*(1 / (N : ℝ))=(2*C₁ / (N : ℝ)) / 2 by ring])
          have h2:(Knn : ℝ)*(Y9 : ℝ)*(1 / (N : ℝ)) ≤ (Y9 : ℝ) / 2:=by
            have hKN:(Knn : ℝ) / (N : ℝ) ≤ 1 / 2:=(by rw [div_le_div_iff₀ hN0 zero_lt_two];linarith)
            calc (Knn : ℝ)*(Y9 : ℝ)*(1 / (N : ℝ))=((Knn : ℝ) / (N : ℝ))*(Y9 : ℝ):=by ring
              _ ≤ (1 / 2)*(Y9 : ℝ):=mul_le_mul_of_nonneg_right hKN (Y9.2)
              _ = (Y9 : ℝ) / 2:=by ring
          calc (h12 : ℝ)*(1 / (N : ℝ))
              = C₁*(1 / (N : ℝ))+(Knn : ℝ)*(Y9 : ℝ)*(1 / (N : ℝ)):=by rw [show (h12 : ℝ)=C₁+(Knn : ℝ)*(Y9 : ℝ) from rfl];ring
            _ ≤ (Y9 : ℝ) / 2+(Y9 : ℝ) / 2:=add_le_add h1 h2
            _ = ((Y9 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ):=by norm_num
      }
      obtain ⟨α,hα0,Y43⟩:=hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀;let h19 : ℝ → Fin (n - 1) → ℂ:=fun s=>if s ≤ h6 then z_prev s else α s;have h20:=D113 h9 h8 (hα0.symm) h26 Y43
      have h21:h19 0=0:=by dsimp only [h19];rw [if_pos h9,hz0]
      exact ⟨h19,h21,h20⟩
  obtain ⟨z,hz0,h26⟩:=h4 N le_rfl;have hNN:(N : ℝ) / (N : ℝ)=1:=div_self (Nat.cast_ne_zero.mpr hN_pos.ne');rw [hNN] at h26
  exact ⟨z,hz0,fun s hs=>by
    have hd:=h26 s hs
    simpa [vf,c₀,h0] using hd⟩
lemma D118 {n : ℕ} (hn:2 ≤ n) (F : ℂ[X]) (hFm:F.Monic) (hFd:F.natDegree=n) (hFc:F.coeff (n - 1)=0) (hFcv:∀ x : ℂ,F.derivative.IsRoot x → (F.eval x).im=0 ∧ |(F.eval x).re| ≤ 1):∃ (R_coeff : ℝ) (a : ℂ → Fin (n - 1) → ℂ) (r_cv:Fin (n - 1) → ℝ),0 < R_coeff ∧ (∀ j:Fin (n - 1),r_cv j ∈ Icc (-1 : ℝ) 1) ∧ a 0=D1 n F ∧ (∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff) ∧ (∀ β ∈ closedBall (0 : ℂ) (11 / 20),D26 (a β)=∏ j:Fin (n - 1),(X - C (D103 β (r_cv j) 1))) ∧ (∀ τ : ℝ,∀ P : ℝ → ℂ[X],0 < τ → τ ≤ 1 / 1000 → P 0=F → (∀ s ∈ Icc (0 : ℝ) 1,(P s).Monic ∧ (P s).natDegree=n ∧ ∀ k : ℕ,HasDerivWithinAt (fun t : ℝ=>(P t).coeff k) (I*(τ : ℂ)*((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) → D0 (a (I*(τ : ℂ)))=P 1) ∧ D0 (a 0)=F ∧ DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)):=by
  classical
  obtain ⟨R_coeff,h77,hex⟩:=D115 hn F hFm hFd hFc hFcv;obtain ⟨r_cv,h79,h80⟩:=D111 hn F hFm hFd hFc hFcv
  let h3 : ℂ → ℝ → Fin (n - 1) → ℂ:=fun β =>
    if h : β ∈ closedBall (0 : ℂ) (11 / 20) then (hex β h).choose else fun _=>D1 n F
  have h4:∀ β (hβ : β ∈ closedBall (0 : ℂ) (11 / 20)),h3 β 0=D1 n F ∧ (∀ s ∈ Icc (0 : ℝ) 1,‖h3 β s‖ ≤ R_coeff) ∧ (∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (h3 β) (β • D27 (h3 β s)) (Icc 0 1) s):=(by intro β hβ;have h5:h3 β=(hex β hβ).choose:=dif_pos hβ;rw [h5];exact (hex β hβ).choose_spec);let a : ℂ → Fin (n - 1) → ℂ:=fun β=>h3 β 1
  have h6:(0 : ℂ) ∈ closedBall (0 : ℂ) (11 / 20):=(by rw [mem_closedBall_zero_iff,norm_zero];norm_num)
  have h7:a 0=D1 n F:=by
    have h1:=h4 0 h6;have h8:∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (fun _ : ℝ=>D1 n F) ((0 : ℂ) • D27 (D1 n F)) (Icc 0 1) s:=(by intro s _;rw [zero_smul];exact hasDerivWithinAt_const s _ _)
    have h9:=D116 hn (by norm_num) (h1.1.trans rfl) h1.2.2 h8;exact h9 1 (right_mem_Icc.mpr zero_le_one)
  have h10:∀ β ∈ closedBall (0 : ℂ) (11 / 20),D26 (a β)=∏ j:Fin (n - 1),(X - C (D103 β (r_cv j) 1)):=by
    intro β hβ
    have hβn:‖β‖ ≤ 11 / 20:=by simpa [mem_closedBall_zero_iff] using hβ
    have hp:=h4 β hβ;have h12:ContinuousOn (h3 β) (Icc 0 1):=fun s hs=>(hp.2.2 s hs).continuousWithinAt;have h13:D26 (h3 β 0)=∏ j:Fin (n - 1),(X - C (D103 β (r_cv j) 0)):=(by rw [hp.1];exact h80 β)
    exact D110 hn hβn zero_le_one le_rfl h12 hp.2.2 h79 h13 1
      (right_mem_Icc.mpr zero_le_one)
  have h14:∀ τ : ℝ,∀ P : ℝ → ℂ[X],0 < τ → τ ≤ 1 / 1000 → P 0=F → (∀ s ∈ Icc (0 : ℝ) 1,(P s).Monic ∧ (P s).natDegree=n ∧ ∀ k : ℕ,HasDerivWithinAt (fun t : ℝ=>(P t).coeff k) (I*(τ : ℂ)*((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) → D0 (a (I*(τ : ℂ)))=P 1:=by
    intro τ P hτ hτ1 hP0 hflow;let β : ℂ:=I*(τ : ℂ);have hβn:‖β‖ ≤ 11 / 20:=(by dsimp only [β];rw [norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ.le];linarith);have hβ : β ∈ closedBall (0 : ℂ) (11 / 20):=mem_closedBall_zero_iff.mpr hβn
    have h15:∀ s ∈ Icc (0 : ℝ) 1,(P s).coeff (n - 1)=0:=by
      have h16:∀ s ∈ Icc (0 : ℝ) 1,HasFDerivWithinAt (fun t : ℝ=>(P t).coeff (n - 1)) (0 : ℝ →L[ℝ] ℂ) (Icc 0 1) s:=by
        intro s hs;obtain ⟨hPm,hPd,h83⟩:=hflow s hs
        have h17:((P s)^2 % derivative (P s)).coeff (n - 1)=0:=by
          rw [Polynomial.mod_def,← D11 hn hPm hPd];have hmon:=D12 hn hPm hPd;have h18:=D13 hn hPm hPd
          by_cases h0:(P s)^2 %ₘ D8 n (P s)=0
          · rw [h0,coeff_zero]
          · have hlt:((P s)^2 %ₘ D8 n (P s)).natDegree < n - 1:=by
              rw [← h18]
              exact (natDegree_lt_iff_degree_lt h0).mpr
                (by rw [← degree_eq_natDegree hmon.ne_zero];exact degree_modByMonic_lt _ hmon)
            exact coeff_eq_zero_of_natDegree_lt (by omega)
        have hd:=h83 (n - 1);rw [h17,mul_zero] at hd;simpa using hd.hasFDerivWithinAt
      intro s hs
      have h20:=(convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (C:=0) h16
        (fun _ _=>by simp) (left_mem_Icc.mpr zero_le_one) hs
      rw [zero_mul,norm_le_zero_iff,sub_eq_zero,hP0,hFc] at h20;exact h20
    let α : ℝ → Fin (n - 1) → ℂ:=fun s=>D1 n (P s)
    have h21:∀ s ∈ Icc (0 : ℝ) 1,D0 (α s)=P s:=fun s hs =>
      D6 hn (hflow s hs).1 (hflow s hs).2.1 (h15 s hs)
    have Y43:∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt α (β • D27 (α s)) (Icc 0 1) s:=(by intro s hs;rw [hasDerivWithinAt_pi];intro k;have hd:=(hflow s hs).2.2 k;refine hd.congr_deriv ?_;change I*(τ : ℂ)*((P s)^2 % (P s).derivative).coeff k=(β • D27 (α s)) k;simp only [D27,h21 s hs,Pi.smul_apply,smul_eq_mul,β])
    have hα0:h3 β 0=α 0:=by rw [(h4 β hβ).1];simp [α,hP0]
    have h9:=D116 hn hβn hα0 (h4 β hβ).2.2 Y43;have h22:a β=α 1:=h9 1 (right_mem_Icc.mpr zero_le_one);rw [h22,h21 1 (right_mem_Icc.mpr zero_le_one)]
  have Y71:Continuous (D27 (n:=n)):=(D40 hn).continuous
  obtain ⟨L_rem,h84⟩:=(isCompact_closedBall (0:Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn
    Y71.continuousOn
  obtain ⟨K_rem,hK_rem⟩:=D72
    (D74 hn) (0:Fin (n - 1) → ℂ) R_coeff
  have hfd_cont:Continuous (fun x:Fin (n - 1) → ℂ=>fderiv ℂ (D27 (n:=n)) x):=(D39 hn).continuous_fderiv (by simp)
  have h23:ContDiff ℂ 1 (fun x:Fin (n - 1) → ℂ=>fderiv ℂ (D27 (n:=n)) x):=(by have h2:ContDiff ℂ (1+1) (D27 (n:=n)):=D39 hn;exact h2.fderiv_right (by norm_num))
  obtain ⟨K_fd,hK_fd⟩:=D72 h23 (0:Fin (n - 1) → ℂ) R_coeff
  obtain ⟨M_fd,h85⟩:=(isCompact_closedBall (0:Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  have h24:∀ β₁ ∈ closedBall (0 : ℂ) (11 / 20),∀ β₂ ∈ closedBall (0 : ℂ) (11 / 20),∀ s ∈ Icc (0 : ℝ) 1,‖h3 β₁ s - h3 β₂ s‖ ≤ gronwallBound 0 K_rem (max L_rem 0*‖β₁ - β₂‖) s:=by
    intro β₁ hβ₁ β₂ hβ₂ s hs;have hp1:=h4 β₁ hβ₁;have hp2:=h4 β₂ hβ₂
    have hK' : LipschitzOnWith K_rem (fun x=>β₁ • D27 (n:=n) x) (closedBall (0:Fin (n - 1) → ℂ) R_coeff):=by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_;rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul];have hl:=hK_rem.dist_le_mul x hx y hy;rw [dist_eq_norm,dist_eq_norm] at hl
      have hβn:‖β₁‖ ≤ 1:=by rw [mem_closedBall_zero_iff] at hβ₁;linarith
      calc ‖β₁‖*‖D27 x - D27 y‖ ≤ 1*((K_rem : ℝ)*‖x - y‖) :=
            mul_le_mul hβn hl (norm_nonneg _) zero_le_one
        _ = (K_rem : ℝ)*‖x - y‖:=one_mul _
    have hc1:ContinuousOn (h3 β₁) (Icc 0 1):=fun t ht=>(hp1.2.2 t ht).continuousWithinAt;have hc2:ContinuousOn (h3 β₂) (Icc 0 1):=fun t ht=>(hp2.2.2 t ht).continuousWithinAt
    have hd1:∀ t ∈ Ico (0 : ℝ) 1,HasDerivWithinAt (h3 β₁) (β₁ • D27 (h3 β₁ t)) (Ici t) t:=by
      intro t ht;have h28:Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t:=(by refine mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (hp1.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h28
    have hd2:∀ t ∈ Ico (0 : ℝ) 1,HasDerivWithinAt (h3 β₂) (β₂ • D27 (h3 β₂ t)) (Ici t) t:=by
      intro t ht;have h28:Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t:=(by refine mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (hp2.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h28
    have h30:∀ t ∈ Ico (0 : ℝ) 1,h3 β₁ t ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=fun t ht =>
      mem_closedBall_zero_iff.mpr (hp1.2.1 t (Ico_subset_Icc_self ht))
    have h31:∀ t ∈ Ico (0 : ℝ) 1,h3 β₂ t ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=fun t ht =>
      mem_closedBall_zero_iff.mpr (hp2.2.1 t (Ico_subset_Icc_self ht))
    have hb2:∀ t ∈ Ico (0 : ℝ) 1,dist (β₂ • D27 (h3 β₂ t)) (β₁ • D27 (h3 β₂ t)) ≤ max L_rem 0*‖β₁ - β₂‖:=by
      intro t ht;rw [dist_eq_norm,← sub_smul,norm_smul,norm_sub_rev];have hle:=h84 (h3 β₂ t) (h31 t ht)
      calc ‖β₁ - β₂‖*‖D27 (h3 β₂ t)‖
          ≤ ‖β₁ - β₂‖*max L_rem 0:=mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) (norm_nonneg _)
        _ = max L_rem 0*‖β₁ - β₂‖:=mul_comm _ _
    have h33:=dist_le_of_approx_trajectories_ODE_of_mem (v:=fun _ x=>β₁ • D27 (n:=n) x) (s:=fun _=>closedBall (0:Fin (n - 1) → ℂ) R_coeff) (fun _ _=>hK')
      hc1 hd1 (show ∀ t ∈ Ico (0 : ℝ) 1,dist (β₁ • D27 (h3 β₁ t)) (β₁ • D27 (n:=n) (h3 β₁ t)) ≤ (0 : ℝ)
        from fun _ _=>by rw [dist_self]) h30
      hc2 hd2 hb2 h31 (by rw [hp1.1,hp2.1,dist_self])
    have h34:=h33 s hs;rw [dist_eq_norm,sub_zero,zero_add] at h34;exact h34
  have h35:DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)):=by
    intro β₀ hβ₀;have h36 : β₀ ∈ closedBall (0 : ℂ) (11 / 20):=ball_subset_closedBall hβ₀;have hp0:=h4 β₀ h36;have hc0:ContinuousOn (h3 β₀) (Icc 0 1):=fun s hs=>(hp0.2.2 s hs).continuousWithinAt;obtain ⟨z,hz0,h87⟩:=D117 hn β₀ hc0;have h38:ContinuousOn z (Icc 0 1):=fun s hs=>(h87 s hs).continuousWithinAt
    let h39 : ℝ≥0:=⟨max M_fd 0,by positivity⟩
    let h40 : ℝ:=if (K_rem : ℝ)=0 then max L_rem 0 else max L_rem 0 / (K_rem : ℝ)*(Real.exp (K_rem : ℝ) - 1)
    have h41:0 ≤ h40:=by
      dsimp only [h40]
      split_ifs with hK0
      · exact le_max_right _ _
      · have h42:0 < (K_rem : ℝ):=lt_of_le_of_ne K_rem.2 (Ne.symm hK0)
        have h43:0 ≤ Real.exp (K_rem : ℝ) - 1:=sub_nonneg.mpr (Real.one_le_exp (by positivity));positivity
    have h44:∀ β ∈ ball (0 : ℂ) (11 / 20),∀ s ∈ Icc (0 : ℝ) 1,‖h3 β s - h3 β₀ s‖ ≤ h40*‖β - β₀‖:=by
      intro β hβ s hs;have h1:=h24 β (ball_subset_closedBall hβ) β₀ h36 s hs
      by_cases hK0:(K_rem : ℝ)=0
      · simp only [gronwallBound_K0,hK0,zero_add,h40,↓reduceIte] at h1 ⊢
        calc ‖h3 β s - h3 β₀ s‖ ≤ max L_rem 0*‖β - β₀‖*s:=h1
          _ ≤ max L_rem 0*‖β - β₀‖*1:=by gcongr;exact hs.2
          _ = max L_rem 0*‖β - β₀‖:=mul_one _
      · simp only [gronwallBound_of_K_ne_0 hK0,zero_mul,zero_add,h40,hK0,↓reduceIte] at h1 ⊢
        have h42:0 < (K_rem : ℝ):=lt_of_le_of_ne K_rem.2 (Ne.symm hK0);have h43:Real.exp ((K_rem : ℝ)*s) - 1 ≤ Real.exp (K_rem : ℝ) - 1:=(by gcongr;nlinarith [hs.2])
        calc ‖h3 β s - h3 β₀ s‖
            ≤ max L_rem 0*‖β - β₀‖ / (K_rem : ℝ)*(Real.exp ((K_rem : ℝ)*s) - 1):=h1
          _ ≤ max L_rem 0*‖β - β₀‖ / (K_rem : ℝ)*(Real.exp (K_rem : ℝ) - 1):=by
              gcongr
          _ = max L_rem 0 / (K_rem : ℝ)*(Real.exp (K_rem : ℝ) - 1)*‖β - β₀‖:=by ring
    let h46 : ℝ:=(K_rem : ℝ)*h40+(K_fd : ℝ)*h40^2;let h47 : ℝ:=if (h39 : ℝ)=0 then h46 else h46 / (h39 : ℝ)*(Real.exp (h39 : ℝ) - 1)
    have h48:0 ≤ h46:=by positivity
    have h49:∀ β ∈ ball (0 : ℂ) (11 / 20),‖a β - a β₀ - (β - β₀) • z 1‖ ≤ h47*‖β - β₀‖^2:=by
      intro β hβ;let h : ℂ:=β - β₀;let E : ℝ → Fin (n - 1) → ℂ:=fun s=>(h3 β s - h3 β₀ s) - h • z s;have hpβ:=h4 β (ball_subset_closedBall hβ);have hcβ : ContinuousOn (h3 β) (Icc 0 1):=fun s hs=>(hpβ.2.2 s hs).continuousWithinAt;have h50:ContinuousOn E (Icc 0 1):=(hcβ.sub hc0).sub ((continuousOn_const (c:=h)).smul h38);let v : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun s w=>β₀ • fderiv ℂ (D27 (n:=n)) (h3 β₀ s) w
      have h51:∀ t ∈ Ico (0 : ℝ) 1,LipschitzOnWith h39 (v t) univ:=by
        intro t ht;refine LipschitzOnWith.of_dist_le_mul fun w₁ _ w₂ _=>?_;rw [dist_eq_norm,dist_eq_norm];dsimp only [v];rw [← smul_sub,norm_smul,← map_sub]
        have h52:‖β₀‖ ≤ 1:=by rw [mem_closedBall_zero_iff] at h36;linarith
        have h53:‖fderiv ℂ (D27 (n:=n)) (h3 β₀ t)‖ ≤ M_fd:=h85 _ (mem_closedBall_zero_iff.mpr (hp0.2.1 t (Ico_subset_Icc_self ht)))
        calc ‖β₀‖*‖fderiv ℂ (D27 (n:=n)) (h3 β₀ t) (w₁ - w₂)‖
            ≤ 1*(M_fd*‖w₁ - w₂‖):=mul_le_mul h52
              ((ContinuousLinearMap.le_opNorm (fderiv ℂ (D27 (n:=n)) (h3 β₀ t)) (w₁ - w₂)).trans
                (mul_le_mul_of_nonneg_right h53 (norm_nonneg _)))
              (norm_nonneg _) zero_le_one
          _ ≤ (h39 : ℝ)*‖w₁ - w₂‖:=by
              rw [one_mul];exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      let E' : ℝ → Fin (n - 1) → ℂ:=fun s =>
        (β • D27 (h3 β s) - β₀ • D27 (h3 β₀ s)) - h • (D27 (h3 β₀ s)+β₀ • fderiv ℂ (D27 (n:=n)) (h3 β₀ s) (z s))
      have h54:∀ t ∈ Ico (0 : ℝ) 1,HasDerivWithinAt E (E' t) (Ici t) t:=by
        intro t ht;have h28:Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t:=(by refine mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);have hd_b:=(hpβ.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h28;have h55:=(hp0.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h28;have hd_z:=(h87 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h28;exact (hd_b.sub h55).sub (hd_z.const_smul h)
      have h56:∀ t ∈ Ico (0 : ℝ) 1,dist (E' t) (v t (E t)) ≤ h46*‖h‖^2:=by
        intro t ht;have ht1:t ∈ Icc (0 : ℝ) 1:=Ico_subset_Icc_self ht
        have h9:E' t - v t (E t)=h • (D27 (h3 β t) - D27 (h3 β₀ t))+β₀ • (D27 (h3 β t) - D27 (h3 β₀ t) - fderiv ℂ (D27 (n:=n)) (h3 β₀ t) (h3 β t - h3 β₀ t)):=(by dsimp only [E',v,E,h];ext k;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.map_sub,ContinuousLinearMap.map_smul];ring)
        rw [dist_eq_norm,h9];have h58:h3 β t ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=mem_closedBall_zero_iff.mpr (hpβ.2.1 t ht1);have h59:h3 β₀ t ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=mem_closedBall_zero_iff.mpr (hp0.2.1 t ht1);have h60:=h44 β hβ t ht1
        have hT1:‖h • (D27 (h3 β t) - D27 (h3 β₀ t))‖ ≤ (K_rem : ℝ)*h40*‖h‖^2:=by
          rw [norm_smul];have hl:=hK_rem.dist_le_mul (h3 β t) h58 (h3 β₀ t) h59;rw [dist_eq_norm,dist_eq_norm] at hl
          calc ‖h‖*‖D27 (h3 β t) - D27 (h3 β₀ t)‖
              ≤ ‖h‖*((K_rem : ℝ)*(h40*‖h‖)):=by gcongr;exact hl.trans (mul_le_mul_of_nonneg_left h60 K_rem.2)
            _ = (K_rem : ℝ)*h40*‖h‖^2:=by ring
        have hT2:‖β₀ • (D27 (h3 β t) - D27 (h3 β₀ t) - fderiv ℂ (D27 (n:=n)) (h3 β₀ t) (h3 β t - h3 β₀ t))‖ ≤ (K_fd : ℝ)*h40^2*‖h‖^2:=by
          rw [norm_smul];let y₀:=h3 β₀ t;let y₁:=h3 β t;let seg:=segment ℝ y₀ y₁;have h63:seg ⊆ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=(convex_closedBall (0:Fin (n - 1) → ℂ) R_coeff).segment_subset h59 h58
          let h64:(Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun x =>
            D27 x - fderiv ℂ (D27 (n:=n)) y₀ x
          have h65:∀ x ∈ seg,HasFDerivWithinAt h64
              ((fderiv ℂ (D27 (n:=n)) x - fderiv ℂ (D27 (n:=n)) y₀).restrictScalars ℝ) seg x:=by
            intro x _
            have h1:=((D40 hn x).hasFDerivAt.restrictScalars ℝ).sub
              ((fderiv ℂ (D27 (n:=n)) y₀).hasFDerivAt.restrictScalars ℝ)
            exact h1.hasFDerivWithinAt
          have h66:∀ x ∈ seg,‖(fderiv ℂ (D27 (n:=n)) x - fderiv ℂ (D27 (n:=n)) y₀).restrictScalars ℝ‖ ≤ (K_fd : ℝ)*‖y₁ - y₀‖:=by
            intro x hx;change ‖fderiv ℂ (D27 (n:=n)) x - fderiv ℂ (D27 (n:=n)) y₀‖ ≤ _;have hl:=hK_fd.dist_le_mul x (h63 hx) y₀ h59;rw [dist_eq_norm,dist_eq_norm] at hl
            have h67:‖x - y₀‖ ≤ ‖y₁ - y₀‖:=by
              rcases hx with ⟨a,b,ha,hb,hab,rfl⟩
              have h9:(a • y₀+b • y₁) - y₀=b • (y₁ - y₀):=by
                conv_lhs=>rhs;rw [← one_smul ℝ y₀,← hab]
                simp only [add_smul,smul_sub]
                abel
              rw [h9,norm_smul,norm_of_nonneg hb];exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
            exact hl.trans (mul_le_mul_of_nonneg_left h67 K_fd.2)
          have hmv:=(convex_segment y₀ y₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
            h65 h66 (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
          have h69:h64 y₁ - h64 y₀=D27 y₁ - D27 y₀ - fderiv ℂ (D27 (n:=n)) y₀ (y₁ - y₀):=by
            dsimp only [h64];rw [map_sub]
            abel
          rw [h69] at hmv
          have h52:‖β₀‖ ≤ 1:=by rw [mem_closedBall_zero_iff] at h36;linarith
          have hsq:‖y₁ - y₀‖*‖y₁ - y₀‖ ≤ (h40*‖h‖)^2:=(by rw [← sq];exact pow_le_pow_left₀ (norm_nonneg _) h60 2)
          calc ‖β₀‖*‖D27 y₁ - D27 y₀ - fderiv ℂ (D27 (n:=n)) y₀ (y₁ - y₀)‖
              ≤ 1*((K_fd : ℝ)*‖y₁ - y₀‖*‖y₁ - y₀‖):=mul_le_mul h52 hmv (norm_nonneg _) zero_le_one
            _ ≤ (K_fd : ℝ)*(h40*‖h‖)^2:=by
                rw [one_mul,mul_assoc];exact mul_le_mul_of_nonneg_left hsq K_fd.2
            _ = (K_fd : ℝ)*h40^2*‖h‖^2:=by ring
        exact (norm_add_le _ _).trans (by linarith [hT1,hT2])
      have h33:=dist_le_of_approx_trajectories_ODE_of_mem (v:=v) (s:=fun _=>univ)
        h51 h50 h54 h56 (fun _ _=>trivial)
        continuousOn_const (fun t _=>(hasDerivWithinAt_const t (Ici t) (0:Fin (n - 1) → ℂ)))
        (fun t _=>by
          dsimp only [v];rw [map_zero,smul_zero,dist_self])
        (fun _ _=>trivial)
        (by dsimp [E];rw [hpβ.1,hp0.1,hz0,sub_self,smul_zero,sub_self,dist_zero_right,norm_zero])
      have h1:=h33 1 (right_mem_Icc.mpr zero_le_one);dsimp only [E] at h1;rw [dist_zero_right] at h1
      by_cases hK0:(h39 : ℝ)=0
      · simp only [gronwallBound_K0,add_zero,sub_zero,hK0,zero_add,h47,↓reduceIte] at h1 ⊢;simpa [h] using h1
      · simp only [gronwallBound_of_K_ne_0 hK0,add_zero,sub_zero,zero_mul,zero_add,mul_one,h47,hK0,↓reduceIte] at h1 ⊢
        calc ‖a β - a β₀ - h • z 1‖ ≤ h46*‖h‖^2 / (h39 : ℝ)*(Real.exp (h39 : ℝ) - 1):=h1
          _ = h46 / (h39 : ℝ)*(Real.exp (h39 : ℝ) - 1)*‖h‖^2:=by ring
    have hhas:HasDerivAt a (z 1) β₀:=by
      rw [hasDerivAt_iff_isLittleO_nhds_zero];rw [Asymptotics.isLittleO_iff];intro c hc;rw [Metric.eventually_nhds_iff];let δ₀ : ℝ:=11 / 20 - ‖β₀‖;let h71 : ℝ:=min δ₀ (c / (max h47 1));have h72:0 < h71:=lt_min (sub_pos.mpr (by simpa [mem_ball_zero_iff] using hβ₀)) (div_pos hc (by positivity));refine ⟨h71,h72,fun {h} hh=>?_⟩;rw [dist_zero_right] at hh
      have h73 : β₀+h ∈ ball (0 : ℂ) (11 / 20):=by
        rw [mem_ball_zero_iff]
        calc ‖β₀+h‖ ≤ ‖β₀‖+‖h‖:=norm_add_le _ _
          _ < ‖β₀‖+(11 / 20 - ‖β₀‖):=add_lt_add_right (hh.trans_le (min_le_left _ _)) _
          _ = 11 / 20:=by ring
      have hbd:=h49 (β₀+h) h73;simp only [add_sub_cancel_left] at hbd
      have h75:h47*‖h‖ ≤ c:=by
        have h1:‖h‖ < c / max h47 1:=hh.trans_le (min_le_right _ _)
        have h76:0 < max h47 1:=by positivity
        have h2:max h47 1*‖h‖ ≤ c:=(by rw [← le_div_iff₀' h76];exact h1.le)
        calc h47*‖h‖ ≤ max h47 1*‖h‖:=mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ c:=h2
      calc ‖a (β₀+h) - a β₀ - h • z 1‖ ≤ h47*‖h‖^2:=hbd
        _ = (h47*‖h‖)*‖h‖:=by ring
        _ ≤ c*‖h‖:=mul_le_mul_of_nonneg_right h75 (norm_nonneg _)
    exact hhas.differentiableAt.differentiableWithinAt
  exact ⟨R_coeff,a,r_cv,h77,h79,h7,fun β hβ=>(h4 β hβ).2.1 1 (right_mem_Icc.mpr zero_le_one),h10,h14,by rw [h7];exact D6 hn hFm hFd hFc,h35⟩
end ComplexMobiusFamily
section AreaAndUniversalEnergy
open MH EP
lemma D119 {θ₁ θ₂ : ℝ} (hexp:Complex.exp ((θ₁ : ℂ)*I)=Complex.exp ((θ₂ : ℂ)*I)) (harg : |θ₁ - θ₂| < 2*Real.pi) : θ₁=θ₂:=by
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp;obtain ⟨k,hk⟩:=hexp;rw [show (2 : ℂ)=((2 : ℝ) : ℂ) by norm_num] at hk;have h0:=congrArg Complex.im hk;simp only [mul_im,ofReal_re,ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_mul,sub_zero,Complex.add_im,Complex.intCast_im,mul_re,Complex.intCast_re] at h0
  have hd : θ₁ - θ₂=(k : ℝ)*(2*Real.pi):=by linarith
  have h2:k=0:=by
    by_contra hnz
    have h1:(1 : ℝ) ≤ |(k : ℝ)| :=by exact_mod_cast Int.one_le_abs hnz
    rw [hd,abs_mul,abs_of_pos Real.two_pi_pos] at harg;nlinarith [Real.pi_pos]
  subst h2;simp only [Int.cast_zero,zero_mul,zero_add,add_zero] at *;linarith
lemma D120 {r_test : ℝ} (hrt:0 < r_test) {c : ℕ → ℂ} (hsum:Summable (fun k : ℕ=>c k*((r_test⁻¹ : ℝ) : ℂ)^k)):∃ M : ℝ,0 < M ∧ ∀ k : ℕ,‖c k‖ ≤ M*r_test^k:=by
  obtain ⟨N₀,h0⟩:=Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero 1 one_pos
  let M₀:=(range (N₀+1)).sup' ⟨0,mem_range.mpr (Nat.zero_lt_succ N₀)⟩
    (fun k=>‖c k*((r_test⁻¹ : ℝ) : ℂ)^k‖)
  refine ⟨max M₀ 1,by positivity,fun k=>?_⟩
  have h1:‖c k*((r_test⁻¹ : ℝ) : ℂ)^k‖ ≤ max M₀ 1:=by
    by_cases hk:k < N₀+1
    · exact (Finset.le_sup' (fun k=>‖c k*((r_test⁻¹ : ℝ) : ℂ)^k‖) (mem_range.mpr hk)).trans (le_max_left M₀ 1)
    · have hk1:=h0 k (by omega)
      rw [dist_zero_right] at hk1;exact hk1.le.trans (le_max_right _ _)
  rw [norm_mul,norm_pow,norm_real,norm_of_nonneg (inv_pos.mpr hrt).le,inv_pow] at h1
  calc ‖c k‖=(‖c k‖*(r_test^k)⁻¹)*r_test^k:=by field_simp [(pow_pos hrt k).ne']
    _ ≤ max M₀ 1*r_test^k:=mul_le_mul_of_nonneg_right h1 (pow_nonneg hrt.le k)
lemma D121 (c : ℝ):Tendsto (fun m : ℕ=>(1 : ℝ)+1 / ((m : ℝ)+c)) atTop (𝓝 1):=by have h0:Tendsto (fun m : ℕ=>1 / ((m : ℝ)+c)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds);simpa using tendsto_const_nhds.add h0
lemma D122 {x y y' : ℝ → ℝ} (hx:Continuous x) (hy:Continuous y) (hy'_c:Continuous y') (hy' : ∀ θ : ℝ,HasDerivAt y (y' θ) θ) {a b : ℝ} (hab:a < b) (sgn : ℝ) (hsgn:sgn=1 ∨ sgn=-1) (hder:∀ θ ∈ Ioo a b,0 < sgn*y' θ):∃ g_i : ℝ → ℝ,Integrable g_i ∧ (∫ θ in Ioo a b,x θ*y' θ=∫ u : ℝ,g_i u) ∧ (∀ u : ℝ,(u ∈ Ioo (min (y a) (y b)) (max (y a) (y b)) → ∃! θ ∈ Ioo a b,y θ=u ∧ g_i u=(if 0 < y' θ then (1 : ℝ) else -1)*x θ) ∧ (u ∉ Ioo (min (y a) (y b)) (max (y a) (y b)) → g_i u=0 ∧ ∀ θ ∈ Ioo a b,y θ ≠ u)):=by
  let ys : ℝ → ℝ:=fun θ=>sgn*y θ;let ys' : ℝ → ℝ:=fun θ=>sgn*y' θ;have hy_s:Continuous ys:=continuous_const.mul hy;have hy_s' : ∀ θ : ℝ,HasDerivAt ys (ys' θ) θ:=fun θ=>(hy' θ).const_mul sgn
  have hmono:StrictMonoOn ys (Icc a b):=strictMonoOn_of_deriv_pos (convex_Icc a b)
    hy_s.continuousOn (fun θ hθ=>by rw [interior_Icc] at hθ;rw [(hy_s' θ).deriv];exact hder θ hθ)
  have h0:ys a ≤ ys b:=hmono.monotoneOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab.le
  have h3:ys '' Ioo a b=Ioo (ys a) (ys b):=by
    ext v;constructor
    · rintro ⟨θ,hθ,rfl⟩;exact ⟨hmono ⟨le_rfl,hab.le⟩ ⟨hθ.1.le,hθ.2.le⟩ hθ.1,hmono ⟨hθ.1.le,hθ.2.le⟩ ⟨hab.le,le_rfl⟩ hθ.2⟩
    · intro hv
      obtain ⟨θ,hθ_Icc,Y67⟩:=intermediate_value_uIcc hy_s.continuousOn
        (by rw [uIcc_of_le h0];exact Ioo_subset_Icc_self hv)
      rw [uIcc_of_le hab.le] at hθ_Icc
      refine ⟨θ,⟨lt_of_le_of_ne hθ_Icc.1 (fun h=>by rw [← h] at Y67;linarith [Y67,hv.1]),lt_of_le_of_ne hθ_Icc.2 (fun h=>by rw [h] at Y67;linarith [Y67,hv.2])⟩,Y67⟩
  let h4 : ℝ → ℝ:=Function.invFunOn ys (Ioo a b)
  have h5:∀ θ ∈ Ioo a b,h4 (ys θ)=θ:=fun θ hθ =>
    (hmono.injOn.mono Ioo_subset_Icc_self) (Function.invFunOn_mem ⟨θ,hθ,rfl⟩) hθ
      (Function.invFunOn_eq ⟨θ,hθ,rfl⟩)
  have h6:∀ v ∈ Ioo (ys a) (ys b),h4 v ∈ Ioo a b ∧ ys (h4 v)=v:=fun v hv=>by
    have hv' : v ∈ ys '' Ioo a b:=h3 ▸ hv;exact ⟨Function.invFunOn_mem hv',Function.invFunOn_eq hv'⟩
  have h7:∀ u : ℝ,u ∈ Ioo (min (y a) (y b)) (max (y a) (y b)) ↔ sgn*u ∈ Ioo (ys a) (ys b):=by
    intro u
    rcases hsgn with rfl | rfl
    · dsimp only [ys] at h0;rw [one_mul,one_mul] at h0;simp [ys,min_eq_left h0,max_eq_right h0]
    · have h8:y b ≤ y a:=by dsimp [ys] at h0;linarith
      simp only [ys,min_eq_right h8,max_eq_left h8,mem_Ioo,neg_one_mul];constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
  have h9:sgn*sgn=1:=by rcases hsgn with rfl | rfl <;> norm_num
  let lo:=min (y a) (y b);let hi:=max (y a) (y b);let h10 : ℝ → ℝ:=fun v=>sgn*x (h4 v);have hxy_int:IntegrableOn (fun θ=>x θ*y' θ) (Ioo a b):=((hx.mul hy'_c).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hh_int:IntegrableOn h10 (Ioo (ys a) (ys b)):=by
    rw [← h3,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ hθ=>(hy_s' θ).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self)]
    refine hxy_int.congr_fun (fun θ hθ=>?_) measurableSet_Ioo;dsimp only [h10,ys'];rw [h5 θ hθ,abs_of_pos (hder θ hθ),smul_eq_mul]
    calc x θ*y' θ=(sgn*sgn)*(x θ*y' θ):=by rw [h9,one_mul]
      _ = (sgn*y' θ)*(sgn*x θ):=by ring
  have hint_ys:∫ θ in Ioo a b,x θ*y' θ=∫ v in Ioo (ys a) (ys b),h10 v:=by
    have h11:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ hθ=>(hy_s' θ).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self) h10
    rw [h3] at h11;rw [h11];refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ=>?_;dsimp only [h10,ys'];rw [h5 θ hθ,abs_of_pos (hder θ hθ),smul_eq_mul]
    calc x θ*y' θ=(sgn*sgn)*(x θ*y' θ):=by rw [h9,one_mul]
      _ = (sgn*y' θ)*(sgn*x θ):=by ring
  let g_i : ℝ → ℝ:=(Ioo lo hi).indicator (fun u=>h10 (sgn*u))
  have hg_int_eq:Integrable g_i ∧ ∫ v in Ioo (ys a) (ys b),h10 v=∫ u : ℝ,g_i u:=by
    rcases hsgn with rfl | rfl
    · have h12:y a ≤ y b:=by dsimp [ys] at h0;linarith
      have hlo:lo=y a:=min_eq_left h12;have hhi:hi=y b:=max_eq_right h12;have heq:g_i=(Ioo (ys a) (ys b)).indicator h10:=(by ext u;simp [g_i,hlo,hhi,ys])
      rw [heq,integral_indicator measurableSet_Ioo];exact ⟨(integrable_indicator_iff measurableSet_Ioo).mpr hh_int,rfl⟩
    · have h8:y b ≤ y a:=by dsimp [ys] at h0;linarith
      have hlo:lo=y b:=min_eq_right h8;have hhi:hi=y a:=max_eq_left h8
      have h17:((-1 : ℝ) * ·) ⁻¹' Ioo (ys a) (ys b)=Ioo lo hi:=(by ext u;simp only [Set.mem_preimage,mem_Ioo,ys,hlo,hhi,neg_one_mul];constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩)
      have h18:g_i=fun u=>(Ioo (ys a) (ys b)).indicator h10 ((-1 : ℝ)*u):=by
        ext u;dsimp only [g_i]
        by_cases hu:u ∈ Ioo lo hi
        · have hu':(-1 : ℝ)*u ∈ Ioo (ys a) (ys b):=(Set.ext_iff.1 h17 u).2 hu
          rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu']
        · have hu':(-1 : ℝ)*u ∉ Ioo (ys a) (ys b):=fun hm=>hu (h17 ▸ hm)
          rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu']
      rw [h18];refine ⟨(integrable_comp_mul_left_iff ((Ioo (ys a) (ys b)).indicator h10) (by norm_num:(-1 : ℝ) ≠ 0)).mpr ((integrable_indicator_iff measurableSet_Ioo).mpr hh_int),?_⟩
      rw [Measure.integral_comp_mul_left ((Ioo (ys a) (ys b)).indicator h10) (-1),integral_indicator measurableSet_Ioo];simp
  refine ⟨g_i,hg_int_eq.1,hint_ys.trans hg_int_eq.2,fun u=>⟨fun hu_in=>?_,fun hu_out=>?_⟩⟩
  · obtain ⟨h22,h23⟩:=h6 (sgn*u) ((h7 u).mp hu_in)
    have h19:y (h4 (sgn*u))=u:=by
      calc y (h4 (sgn*u))=(sgn*sgn)*y (h4 (sgn*u)):=by rw [h9,one_mul]
        _ = sgn*ys (h4 (sgn*u)):=by dsimp [ys];ring
        _ = sgn*(sgn*u):=by rw [h23]
        _ = (sgn*sgn)*u:=by ring
        _ = u:=by rw [h9,one_mul]
    have h20:(if 0 < y' (h4 (sgn*u)) then (1 : ℝ) else -1)=sgn:=by
      have hd:=hder _ h22
      rcases hsgn with rfl | rfl
      · rw [one_mul] at hd;rw [if_pos hd]
      · rw [neg_one_mul] at hd;rw [if_neg (by linarith)]
    refine ⟨h4 (sgn*u),⟨h22,h19,?_⟩,fun θ' ⟨hθ',hy',_⟩=>?_⟩
    · dsimp only [g_i];rw [Set.indicator_of_mem hu_in,h20]
    · have hys' : ys θ'=sgn*u:=by dsimp [ys];rw [hy']
      rw [← hys',h5 θ' hθ']
  · refine ⟨by dsimp only [g_i];exact Set.indicator_of_notMem hu_out _,fun θ hθ hyu=>hu_out ?_⟩;have h1:ys θ ∈ Ioo (ys a) (ys b):=h3 ▸ ⟨θ,hθ,rfl⟩;dsimp only [ys] at h1;rw [hyu] at h1;exact (h7 u).mpr h1
lemma D123 (r : ℝ) (hrp:0 ≤ r) (e : ℤ → ℝ → ℂ) (he_norm:∀ m θ,‖e m θ‖=1) (f_coeff : ℕ → ℂ) (hf_sum:Summable (fun k : ℕ=>‖f_coeff k‖)) (f_val : ℝ → ℂ) (hser:∀ θ : ℝ,HasSum (fun k : ℕ=>f_coeff k*e (-(k+1 : ℤ)) θ) (f_val θ - (r : ℂ)*e 1 θ)):(∀ N θ,‖f_val θ - ((r : ℂ)*e 1 θ+∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ)‖ ≤ (∑' k : ℕ,‖f_coeff k‖) - ∑ k ∈ range (N+1),‖f_coeff k‖) ∧ (∀ N θ,‖(r : ℂ)*e 1 θ+∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ‖ ≤ r+∑' k : ℕ,‖f_coeff k‖) ∧ (∀ θ,‖f_val θ‖ ≤ r+∑' k : ℕ,‖f_coeff k‖):=by
  have h1:∀ N θ,‖f_val θ - ((r : ℂ)*e 1 θ+∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ)‖ ≤ (∑' k : ℕ,‖f_coeff k‖) - ∑ k ∈ range (N+1),‖f_coeff k‖:=fun N θ=>by
    have ht1:Tendsto (fun M=>∑ k ∈ range (M+1),f_coeff k*e (-(k+1 : ℤ)) θ) atTop
        (𝓝 (f_val θ - (r : ℂ)*e 1 θ)) :=
      (hser θ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht2:Tendsto (fun M=>∑ k ∈ range (M+1),‖f_coeff k‖) atTop (𝓝 (∑' k : ℕ,‖f_coeff k‖)):=hf_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1);rw [show f_val θ - ((r : ℂ)*e 1 θ+∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ)=(f_val θ - (r : ℂ)*e 1 θ) - ∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ by ring]
    refine le_of_tendsto_of_tendsto (ht1.sub tendsto_const_nhds).norm (ht2.sub tendsto_const_nhds) ?_;rw [Filter.EventuallyLE,eventually_atTop];refine ⟨N,fun M hNM=>?_⟩;have h0:range (N+1) ⊆ range (M+1):=Finset.range_mono (by omega);rw [← Finset.sum_sdiff_eq_sub h0,← Finset.sum_sdiff_eq_sub h0]
    calc ‖∑ k ∈ range (M+1) \ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ‖
        ≤ ∑ k ∈ range (M+1) \ range (N+1),‖f_coeff k*e (-(k+1 : ℤ)) θ‖:=norm_sum_le _ _
      _ = ∑ k ∈ range (M+1) \ range (N+1),‖f_coeff k‖ :=
          sum_congr rfl fun k _=>by rw [norm_mul,he_norm,mul_one]
  have h2:∀ N θ,‖(r : ℂ)*e 1 θ+∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ‖ ≤ r+∑' k : ℕ,‖f_coeff k‖:=fun N θ=>by
    calc ‖(r : ℂ)*e 1 θ+∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ‖
        ≤ ‖(r : ℂ)*e 1 θ‖+‖∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ‖:=norm_add_le _ _
      _ ≤ r+∑ k ∈ range (N+1),‖f_coeff k‖:=by
          have h4:‖(r : ℂ)*e 1 θ‖=r:=(by rw [norm_mul,norm_real,norm_of_nonneg hrp,he_norm,mul_one])
          have hs:‖∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ‖ ≤ ∑ k ∈ range (N+1),‖f_coeff k‖:=(norm_sum_le _ _).trans_eq (sum_congr rfl fun k _=>by rw [norm_mul,he_norm,mul_one])
          linarith
      _ ≤ r+∑' k : ℕ,‖f_coeff k‖:=by
          gcongr;exact hf_sum.sum_le_tsum (range (N+1)) (fun _ _=>norm_nonneg _)
  have h3:∀ θ,‖f_val θ‖ ≤ r+∑' k : ℕ,‖f_coeff k‖:=fun θ=>by
    have ht:Tendsto (fun N=>(r : ℂ)*e 1 θ+∑ k ∈ range (N+1),f_coeff k*e (-(k+1 : ℤ)) θ)
        atTop (𝓝 (f_val θ)):=by
      have ht1:=(hser θ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1);simpa using (tendsto_const_nhds (x:=(r : ℂ)*e 1 θ)).add ht1
    exact le_of_tendsto ht.norm (Eventually.of_forall fun N=>h2 N θ)
  exact ⟨h1,h2,h3⟩
lemma D124 {f f' : ℝ → ℝ} (hf:Continuous f) (hfd:∀ t : ℝ,HasDerivAt f (f' t) t) (hbot:∃ B₁ : ℝ,∀ t ≤ B₁,0 < f t) (htop:∃ B₂ : ℝ,∀ t ≥ B₂,0 < f t) (hsimple:∀ t : ℝ,f t=0 → f' t ≠ 0) (R:Finset ℝ) (hR:∀ t : ℝ,t ∈ R ↔ f t=0):0 ≤ ∑ t ∈ R,(if 0 < f' t then (1 : ℝ) else -1)*t:=by
  classical
  obtain ⟨B₁,hB₁⟩:=hbot;obtain ⟨B₂,hB₂⟩:=htop
  by_cases h0:R.card=0
  · rw [Finset.card_eq_zero.mp h0,Finset.sum_empty]
  · let p : ℕ:=R.card
    have h1:0 < p:=Nat.pos_of_ne_zero h0;let ts:Fin p ↪o ℝ:=R.orderEmbOfFin rfl
    have h2:∀ k:Fin p,f (ts k)=0:=fun k =>
      (hR (ts k)).mp (Finset.orderEmbOfFin_mem R rfl k)
    have h3:Set.range ts=↑R:=Finset.range_orderEmbOfFin R rfl
    have h4:∑ t ∈ R,(if 0 < f' t then (1 : ℝ) else -1)*t=∑ k:Fin p,(if 0 < f' (ts k) then (1 : ℝ) else -1)*ts k:=by
      refine (Finset.sum_bij (fun k _=>ts k) (fun k _=>Finset.orderEmbOfFin_mem R rfl k) (fun k₁ _ k₂ _ h=>ts.injective h) (fun t ht=>?_) (fun _ _=>rfl)).symm
      have ht' : t ∈ Set.range ts:=by rw [h3];exact ht
      obtain ⟨k,rfl⟩:=ht';exact ⟨k,Finset.mem_univ k,rfl⟩
    have h5:∀ t : ℝ,t < ts ⟨0,h1⟩ → f t ≠ 0:=by
      intro t ht hft
      have h6:t ∈ Set.range ts:=by rw [h3];exact (hR t).mpr hft
      obtain ⟨k,rfl⟩:=h6;have h7:ts ⟨0,h1⟩ ≤ ts k:=ts.monotone (Nat.zero_le _);linarith
    have h8:∀ (k : ℕ) (hk:k+1 < p) (t : ℝ),t ∈ Ioo (ts ⟨k,by omega⟩) (ts ⟨k+1,hk⟩) → f t ≠ 0:=by
      intro k hk t ht hft
      have h6:t ∈ Set.range ts:=by rw [h3];exact (hR t).mpr hft
      obtain ⟨m,rfl⟩:=h6;have h9:(⟨k,by omega⟩:Fin p) < m:=ts.lt_iff_lt.mp ht.1;have hm2:m < ⟨k+1,hk⟩:=ts.lt_iff_lt.mp ht.2;simp only [Fin.lt_def] at h9 hm2;omega
    have h11:∀ t : ℝ,ts ⟨p - 1,by omega⟩ < t → f t ≠ 0:=by
      intro t ht hft
      have h6:t ∈ Set.range ts:=by rw [h3];exact (hR t).mpr hft
      obtain ⟨k,rfl⟩:=h6;have h7:ts k ≤ ts ⟨p - 1,by omega⟩:=ts.monotone (by omega:(k : ℕ) ≤ p - 1);linarith
    have h12:∀ t : ℝ,t < ts ⟨0,h1⟩ → 0 < f t:=by
      intro t ht;let h13 : ℝ:=min B₁ (ts ⟨0,h1⟩ - 1);have h14:h13 < ts ⟨0,h1⟩:=lt_of_le_of_lt (min_le_right _ _) (by linarith);have ht_lo_pos:0 < f h13:=hB₁ h13 (min_le_left _ _)
      by_contra h7
      push_neg at h7
      obtain ⟨c,hc_mem,hc0⟩:=intermediate_value_uIcc hf.continuousOn (show (0 : ℝ) ∈ uIcc (f h13) (f t) by
        rw [uIcc];exact ⟨min_le_of_right_le h7,le_max_of_le_left ht_lo_pos.le⟩)
      have h15:c < ts ⟨0,h1⟩:=by
        rcases le_or_gt h13 t with h | h
        · rw [uIcc_of_le h] at hc_mem;exact lt_of_le_of_lt hc_mem.2 ht
        · rw [uIcc_of_ge h.le] at hc_mem;exact lt_of_le_of_lt hc_mem.2 h14
      exact h5 c h15 hc0
    have h16:∀ {g : ℝ → ℝ},Continuous g → ∀ {a b : ℝ},(∀ t ∈ Ioo a b,g t ≠ 0) → (∃ t₀ ∈ Ioo a b,0 < g t₀) → ∀ t ∈ Ioo a b,0 < g t:=by
      intro g hg a b hne ⟨t₀,ht₀,hgt₀⟩ t ht
      by_contra h7;push_neg at h7
      obtain ⟨c,hc_mem,hc0⟩:=intermediate_value_uIcc hg.continuousOn (show (0 : ℝ) ∈ uIcc (g t₀) (g t) by
        rw [uIcc];exact ⟨min_le_of_right_le h7,le_max_of_le_left hgt₀.le⟩)
      have h17:c ∈ Ioo a b:=by
        rcases le_or_gt t₀ t with h | h
        · rw [uIcc_of_le h] at hc_mem;exact ⟨lt_of_lt_of_le ht₀.1 hc_mem.1,lt_of_le_of_lt hc_mem.2 ht.2⟩
        · rw [uIcc_of_ge h.le] at hc_mem;exact ⟨lt_of_lt_of_le ht.1 hc_mem.1,lt_of_le_of_lt hc_mem.2 ht₀.2⟩
      exact hne c h17 hc0
    have h18:∀ {a b : ℝ},a < b → (∀ t ∈ Ioo a b,f t ≠ 0) → (∃ t₀ ∈ Ioo a b,0 < f t₀) → ∀ t ∈ Ioo a b,0 < f t:=fun _=>h16 hf
    have h19:∀ {a b : ℝ},a < b → (∀ t ∈ Ioo a b,f t ≠ 0) → (∃ t₀ ∈ Ioo a b,f t₀ < 0) → ∀ t ∈ Ioo a b,f t < 0:=fun _ hne ⟨t₀,ht₀,h54⟩ t ht=>by
      have h:=h16 hf.neg (fun u hu hu0=>hne u hu (neg_eq_zero.mp hu0))
        ⟨t₀,ht₀,neg_pos.mpr h54⟩ t ht
      exact neg_pos.mp h
    have h20:∀ {g g' : ℝ → ℝ},(∀ t,HasDerivAt g (g' t) t) → ∀ {a x : ℝ},a < x → g x=0 → g' x ≠ 0 → (∀ t ∈ Ioo a x,0 < g t) → g' x < 0:=by
      intro g g' hgd a x hax hx0 hne h41
      have h21:Tendsto (fun t : ℝ=>slope g x t) (𝓝[<] x) (𝓝 (g' x)):=(hasDerivAt_iff_tendsto_slope.mp (hgd x)).mono_left
          (nhdsWithin_mono x fun _ ht=>ne_of_lt ht)
      have h22:Tendsto (fun t : ℝ=>(t - x)⁻¹*(g t - g x)) (𝓝[<] x) (𝓝 (g' x)):=(by simpa only [slope_def_field,div_eq_inv_mul] using h21)
      have h7:g' x ≤ 0:=le_of_tendsto h22 (by
        filter_upwards [Ioo_mem_nhdsLT hax] with t ht
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_neg.mpr ht.2).le) (by rw [hx0,sub_zero];exact (h41 t ht).le))
      exact lt_of_le_of_ne h7 hne
    have h23:∀ {a x : ℝ},a < x → f x=0 → f' x ≠ 0 → (∀ t ∈ Ioo a x,0 < f t) → f' x < 0:=fun hax=>h20 hfd hax
    have h24:∀ {a x : ℝ},a < x → f x=0 → f' x ≠ 0 → (∀ t ∈ Ioo a x,f t < 0) → 0 < f' x:=fun hax hx0 hne h42 =>
      neg_neg_iff_pos.mp (h20 (fun t=>(hfd t).neg) hax (neg_eq_zero.mpr hx0) (neg_ne_zero.mpr hne) fun t ht=>neg_pos.mpr (h42 t ht))
    have h25:∀ {g g' : ℝ → ℝ},(∀ t,HasDerivAt g (g' t) t) → ∀ {x b : ℝ},x < b → g x=0 → 0 < g' x → ∃ t₀ ∈ Ioo x b,0 < g t₀:=by
      intro g g' hgd x b hxb hx0 hdp
      have h21:Tendsto (fun t : ℝ=>slope g x t) (𝓝[>] x) (𝓝 (g' x)):=(hasDerivAt_iff_tendsto_slope.mp (hgd x)).mono_left
          (nhdsWithin_mono x fun _ ht=>ne_of_gt ht)
      have h22:Tendsto (fun t : ℝ=>(t - x)⁻¹*(g t - g x)) (𝓝[>] x) (𝓝 (g' x)):=(by simpa only [slope_def_field,div_eq_inv_mul] using h21);have hIoo : ∀ᶠ t in 𝓝[>] x,t ∈ Ioo x b:=Ioo_mem_nhdsGT hxb;obtain ⟨t₀,h53,ht₀_in⟩:=((h22.eventually (Ioi_mem_nhds hdp)).and hIoo).exists;refine ⟨t₀,ht₀_in,?_⟩;have hsub_pos:0 < t₀ - x:=sub_pos.mpr ht₀_in.1;rw [← sub_zero (g t₀)];nth_rw 2 [← hx0]
      calc 0 < (t₀ - x)*((t₀ - x)⁻¹*(g t₀ - g x)):=mul_pos hsub_pos h53
        _ = g t₀ - g x:=by field_simp [hsub_pos.ne']
    have h26:∀ {x b : ℝ},x < b → f x=0 → 0 < f' x → ∃ t₀ ∈ Ioo x b,0 < f t₀:=fun hxb=>h25 hfd hxb
    have h27:∀ {x b : ℝ},x < b → f x=0 → f' x < 0 → ∃ t₀ ∈ Ioo x b,f t₀ < 0:=fun hxb hx0 hdn=>by
      obtain ⟨t₀,ht₀,hgt₀⟩:=h25 (fun t=>(hfd t).neg) hxb (neg_eq_zero.mpr hx0) (neg_pos.mpr hdn);exact ⟨t₀,ht₀,neg_pos.mp hgt₀⟩
    have h28:∀ k : ℕ,(hk:k < p) → (Even k → f' (ts ⟨k,hk⟩) < 0 ∧ (∀ Y62:k+1 < p,∀ t ∈ Ioo (ts ⟨k,hk⟩) (ts ⟨k+1,Y62⟩),f t < 0) ∧ (k=p - 1 → ∀ t > ts ⟨k,hk⟩,f t < 0)) ∧ (Odd k → 0 < f' (ts ⟨k,hk⟩) ∧ (∀ Y62:k+1 < p,∀ t ∈ Ioo (ts ⟨k,hk⟩) (ts ⟨k+1,Y62⟩),0 < f t) ∧ (k=p - 1 → ∀ t > ts ⟨k,hk⟩,0 < f t)):=by
      intro k
      induction k with
      | zero =>
        intro hk;refine ⟨fun _=>?_,fun hodd=>absurd hodd (by decide)⟩;have hdn:f' (ts ⟨0,hk⟩) < 0:=h23 (a:=ts ⟨0,hk⟩ - 1) (by linarith) (h2 ⟨0,hk⟩) (hsimple _ (h2 ⟨0,hk⟩)) (fun t ht=>h12 t ht.2);refine ⟨hdn,fun Y62=>?_,fun hlast t ht=>?_⟩
        · have hlt:ts ⟨0,hk⟩ < ts ⟨1,Y62⟩:=ts.strictMono (Fin.mk_lt_mk.mpr zero_lt_one);obtain ⟨t₀,ht₀,h54⟩:=h27 hlt (h2 ⟨0,hk⟩) hdn;exact h19 hlt (h8 0 Y62) ⟨t₀,ht₀,h54⟩
        · have hno:∀ u ∈ Ioo (ts ⟨0,hk⟩) (t+1),f u ≠ 0:=fun u hu =>
            h11 u (by rw [show (⟨p - 1,by omega⟩:Fin p)=⟨0,hk⟩ by ext;omega];exact hu.1)
          obtain ⟨t₀,ht₀,h54⟩:=h27 (by linarith:ts ⟨0,hk⟩ < t+1) (h2 ⟨0,hk⟩) hdn;exact h19 (by linarith:ts ⟨0,hk⟩ < t+1) hno ⟨t₀,ht₀,h54⟩ t ⟨ht,by linarith⟩
      | succ k ih =>
        intro hk
        have hk' : k < p:=by omega
        obtain ⟨ih_even,ih_odd⟩:=ih hk';have h32:ts ⟨k,hk'⟩ < ts ⟨k+1,hk⟩:=ts.strictMono (by simp)
        rcases Nat.even_or_odd k with hev | hod
        · have h33:Odd (k+1):=hev.add_one
          refine ⟨fun hk1_ev=>absurd hk1_ev (Nat.not_even_iff_odd.mpr h33),fun _=>?_⟩;have h34:=(ih_even hev).2.1 hk;have hdp:0 < f' (ts ⟨k+1,hk⟩):=h24 h32 (h2 ⟨k+1,hk⟩) (hsimple _ (h2 ⟨k+1,hk⟩)) h34;refine ⟨hdp,fun Y62=>?_,fun hlast t ht=>?_⟩
          · have hlt:ts ⟨k+1,hk⟩ < ts ⟨k+2,Y62⟩:=ts.strictMono (by simp)
            obtain ⟨t₀,ht₀,h54⟩:=h26 hlt (h2 ⟨k+1,hk⟩) hdp;exact h18 hlt (h8 (k+1) Y62) ⟨t₀,ht₀,h54⟩
          · have hno:∀ u ∈ Ioo (ts ⟨k+1,hk⟩) (t+1),f u ≠ 0:=fun u hu =>
              h11 u (by rw [show (⟨p - 1,by omega⟩:Fin p)=⟨k+1,hk⟩ by ext;exact hlast.symm];exact hu.1)
            obtain ⟨t₀,ht₀,h54⟩:=h26 (by linarith:ts ⟨k+1,hk⟩ < t+1) (h2 ⟨k+1,hk⟩) hdp;exact h18 (by linarith:ts ⟨k+1,hk⟩ < t+1) hno ⟨t₀,ht₀,h54⟩ t ⟨ht,by linarith⟩
        · have h36:Even (k+1):=hod.add_one
          refine ⟨fun _=>?_,fun h33=>absurd h33 (Nat.not_odd_iff_even.mpr h36)⟩;have h37:=(ih_odd hod).2.1 hk;have hdn:f' (ts ⟨k+1,hk⟩) < 0:=h23 h32 (h2 ⟨k+1,hk⟩) (hsimple _ (h2 ⟨k+1,hk⟩)) h37;refine ⟨hdn,fun Y62=>?_,fun hlast t ht=>?_⟩
          · have hlt:ts ⟨k+1,hk⟩ < ts ⟨k+2,Y62⟩:=ts.strictMono (by simp)
            obtain ⟨t₀,ht₀,h54⟩:=h27 hlt (h2 ⟨k+1,hk⟩) hdn;exact h19 hlt (h8 (k+1) Y62) ⟨t₀,ht₀,h54⟩
          · have hno:∀ u ∈ Ioo (ts ⟨k+1,hk⟩) (t+1),f u ≠ 0:=fun u hu =>
              h11 u (by rw [show (⟨p - 1,by omega⟩:Fin p)=⟨k+1,hk⟩ by ext;exact hlast.symm];exact hu.1)
            obtain ⟨t₀,ht₀,h54⟩:=h27 (by linarith:ts ⟨k+1,hk⟩ < t+1) (h2 ⟨k+1,hk⟩) hdn;exact h19 (by linarith:ts ⟨k+1,hk⟩ < t+1) hno ⟨t₀,ht₀,h54⟩ t ⟨ht,by linarith⟩
    have h38:Even p:=by
      rcases Nat.even_or_odd (p - 1) with hev | hod
      · exfalso
        let h39 : ℝ:=max B₂ (ts ⟨p - 1,by omega⟩+1)
        have hgt:ts ⟨p - 1,by omega⟩ < h39:=lt_of_lt_of_le (by linarith) (le_max_right _ _);have h41:0 < f h39:=hB₂ h39 (le_max_left _ _);have h42:f h39 < 0:=(h28 (p - 1) (by omega)).1 hev |>.2.2 rfl h39 hgt;linarith
      · obtain ⟨m,hm⟩:=hod;exact ⟨m+1,by omega⟩
    obtain ⟨s,h55⟩:=h38
    have h43:p=2*s:=by omega
    rw [h4]
    have h44:∑ k:Fin p,(if 0 < f' (ts k) then (1 : ℝ) else -1)*ts k=∑ i:Fin s,(ts ⟨2*(i : ℕ)+1,by omega⟩ - ts ⟨2*(i : ℕ),by omega⟩):=by
      let g : ℕ → ℝ:=fun k =>
        if hk:k < p then (if 0 < f' (ts ⟨k,hk⟩) then (1 : ℝ) else -1)*ts ⟨k,hk⟩ else 0
      have h45:∑ k:Fin p,(if 0 < f' (ts k) then (1 : ℝ) else -1)*ts k=∑ k ∈ range p,g k:=(by rw [← Fin.sum_univ_eq_sum_range];refine sum_congr rfl fun k _=>?_;dsimp only [g];rw [dif_pos k.isLt])
      have h46:∑ i:Fin s,(ts ⟨2*(i : ℕ)+1,by omega⟩ - ts ⟨2*(i : ℕ),by omega⟩)=∑ i ∈ range s,(g (2*i)+g (2*i+1)):=by
        rw [← Fin.sum_univ_eq_sum_range];refine sum_congr rfl fun i _=>?_
        have h2i:2*(i : ℕ) < p:=by omega
        have h48:2*(i : ℕ)+1 < p:=by omega
        dsimp only [g];rw [dif_pos h2i,dif_pos h48]
        have hdn:f' (ts ⟨2*(i : ℕ),h2i⟩) < 0:=(h28 (2*(i : ℕ)) h2i).1 ⟨i,by ring⟩ |>.1
        have hdp:0 < f' (ts ⟨2*(i : ℕ)+1,h48⟩):=(h28 (2*(i : ℕ)+1) h48).2 ⟨i,rfl⟩ |>.1;rw [if_neg (not_lt_of_gt hdn),if_pos hdp];ring
      rw [h45,h46,h43];clear h45 h46 h4
      have h49:∀ m : ℕ,∑ k ∈ range (2*m),g k=∑ i ∈ range m,(g (2*i)+g (2*i+1)):=by
        intro m
        induction m with
        | zero=>simp
        | succ m ihm =>
          rw [show 2*(m+1)=(2*m+1)+1 by ring,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ihm];ring
      exact h49 s
    rw [h44];refine Finset.sum_nonneg fun i _=>sub_nonneg.mpr ?_;exact ts.monotone (Nat.le_succ _)
lemma D125 {S:Set ℝ} {a b : ℝ} (hsub:S ⊆ Icc a b) (hinf:S.Infinite):∃ θ₀ ∈ Icc a b,∃ᶠ θ in 𝓝[≠] θ₀,θ ∈ S:=by
  let emb : ℕ ↪ S:=hinf.natEmbedding;let u : ℕ → ℝ:=fun k=>(emb k).1;have h0:∀ k : ℕ,u k ∈ Icc a b:=fun k=>hsub (emb k).2
  have h3:Function.Injective u:=fun k₁ k₂ h =>
    emb.injective (Subtype.ext h)
  obtain ⟨θ₀,hθ₀_mem,φ,hφ_mono,hφ_lim⟩:=isCompact_Icc.tendsto_subseq h0;refine ⟨θ₀,hθ₀_mem,?_⟩;rw [frequently_iff];intro U hU;rw [mem_nhdsWithin] at hU;obtain ⟨V,hV_open,hθ₀_V,h7⟩:=hU;have h4:∀ᶠ k in atTop,u (φ k) ∈ V:=hφ_lim (hV_open.mem_nhds hθ₀_V);obtain ⟨N,hN⟩:=eventually_atTop.mp h4;have h5 : φ N ≠ φ (N+1):=(hφ_mono (Nat.lt_succ_self N)).ne;have h6:u (φ N) ≠ u (φ (N+1)):=fun h=>h5 (h3 h)
  by_cases h1:u (φ N)=θ₀
  · refine ⟨u (φ (N+1)),h7 ⟨hN (N+1) (Nat.le_succ N),?_⟩,(emb (φ (N+1))).2⟩;intro h2;exact h6 (h1.trans h2.symm)
  · exact ⟨u (φ N),h7 ⟨hN N le_rfl,h1⟩,(emb (φ N)).2⟩
lemma D126 (m : ℤ):∫ θ in (0 : ℝ)..(2*Real.pi),Complex.exp ((m : ℂ)*(θ : ℂ)*I)=if m=0 then (2*Real.pi : ℂ) else 0:=by
  split_ifs with hm
  · subst hm;simp [intervalIntegral.integral_const]
  · have h1:(m : ℂ)*I ≠ 0:=mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ:=fun θ=>((m : ℂ)*I)⁻¹*Complex.exp ((m : ℂ)*(θ : ℂ)*I)
    have hF:∀ θ ∈ uIcc (0 : ℝ) (2*Real.pi),HasDerivAt F (Complex.exp ((m : ℂ)*(θ : ℂ)*I)) θ:=by
      intro θ _;have hlin:HasDerivAt (fun t : ℝ=>(m : ℂ)*(t : ℂ)*I) ((m : ℂ)*I) θ:=(by have ht:HasDerivAt (fun t : ℝ=>(t : ℂ)) 1 θ:=Complex.ofRealCLM.hasDerivAt;exact ((ht.const_mul (m : ℂ)).mul_const I).congr_deriv (by ring))
      have hc:=(hlin.cexp).const_mul ((m : ℂ)*I)⁻¹;exact hc.congr_deriv (by field_simp [h1])
    have Y19:Continuous (fun θ : ℝ=>Complex.exp ((m : ℂ)*(θ : ℂ)*I)):=by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Y19.intervalIntegrable _ _)]
    have h2:Complex.exp ((m : ℂ)*((2*Real.pi : ℝ) : ℂ)*I)=1:=by
      rw [show (m : ℂ)*((2*Real.pi : ℝ) : ℂ)*I=(m : ℂ)*(2*Real.pi*I) by
        push_cast;ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0:Complex.exp ((m : ℂ)*((0 : ℝ) : ℂ)*I)=1:=by simp
    dsimp only [F];rw [h2,h0];ring
noncomputable def D127 (P : ℂ[X]) (m : ℕ) (u r : ℝ) : ℝ[X] :=
  let q : ℂ[X]:=P.comp (X+C ((u : ℂ)*I));let re_p : ℝ[X]:=∑ k ∈ range (m+1),Polynomial.C ((q.coeff k).re)*X^k;let im_p : ℝ[X]:=∑ k ∈ range (m+1),Polynomial.C ((q.coeff k).im)*X^k
  re_p^2+im_p^2 - Polynomial.C (r^(2*m))
lemma D128 {P : ℂ[X]} {m : ℕ} (hm:1 ≤ m) (hP:P.Monic) (hdP:P.natDegree=m) (u r : ℝ):(D127 P m u r).Monic ∧ (D127 P m u r).natDegree=2*m ∧ (∀ t : ℝ,(D127 P m u r).eval t=‖P.eval ((t : ℂ)+(u : ℂ)*I)‖^2 - r^(2*m)) ∧ (∀ t : ℝ,HasDerivAt (fun s : ℝ=>(D127 P m u r).eval s) (2*(P.eval ((t : ℂ)+(u : ℂ)*I)*star (P.derivative.eval ((t : ℂ)+(u : ℂ)*I))).re) t) ∧ (∃ B : ℝ,∀ t : ℝ,B ≤ |t| → 0 < (D127 P m u r).eval t):=by
  let q : ℂ[X]:=P.comp (X+C ((u : ℂ)*I));let re_p : ℝ[X]:=∑ k ∈ range (m+1),Polynomial.C ((q.coeff k).re)*X^k;let im_p : ℝ[X]:=∑ k ∈ range (m+1),Polynomial.C ((q.coeff k).im)*X^k;have h0:(X+C ((u : ℂ)*I)).Monic:=monic_X_add_C ((u : ℂ)*I);have h1:(X+C ((u : ℂ)*I)).natDegree=1:=(by rw [add_comm,natDegree_C_add,natDegree_X])
  have hq_mon:q.Monic:=hP.comp h0 (by rw [h1];exact one_ne_zero)
  have h2:q.natDegree=m:=by dsimp [q];rw [natDegree_comp,hdP,h1,mul_one]
  have h3:q.coeff m=1:=by simpa [h2] using hq_mon.coeff_natDegree
  have h4:∀ k : ℕ,re_p.coeff k=if k < m+1 then (q.coeff k).re else 0:=(by intro k;dsimp only [re_p];rw [finsetSum_coeff];simp_rw [coeff_C_mul_X_pow];rw [Finset.sum_ite_eq];simp [Finset.mem_range]);have h5:∀ k : ℕ,im_p.coeff k=if k < m+1 then (q.coeff k).im else 0:=(by intro k;dsimp only [im_p];rw [finsetSum_coeff];simp_rw [coeff_C_mul_X_pow];rw [Finset.sum_ite_eq];simp [Finset.mem_range])
  have h6:re_p.natDegree=m:=by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero];intro k hk;rw [h4,if_neg (by omega)]
    · apply le_natDegree_of_ne_zero;rw [h4,if_pos (Nat.lt_succ_self m),h3];simp
  have hre_mon:re_p.Monic:=(by change re_p.coeff re_p.natDegree=1;rw [h6,h4,if_pos (Nat.lt_succ_self m),h3];simp)
  have h7:im_p.degree < (m:WithBot ℕ):=by
    refine (degree_lt_iff_coeff_zero _ _).mpr fun k hk=>?_;rw [h5]
    by_cases h8:k < m+1
    · have h9:k=m:=by omega
      rw [h9,if_pos (Nat.lt_succ_self m),h3];simp
    · rw [if_neg h8]
  have hre2_mon:(re_p^2).Monic:=hre_mon.pow 2;have h10:(re_p^2).natDegree=2*m:=(by rw [natDegree_pow,h6])
  have h11:(re_p^2).degree=((2*m : ℕ):WithBot ℕ):=(by rw [degree_eq_natDegree hre2_mon.ne_zero,h10])
  have h12:(im_p^2 - Polynomial.C (r^(2*m))).degree < (re_p^2).degree:=by
    rw [h11];refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · calc (im_p^2).degree ≤ im_p.degree+im_p.degree:=by rw [sq];exact degree_mul_le _ _
        _ < (m:WithBot ℕ)+(m:WithBot ℕ):=by
            rcases eq_or_ne im_p 0 with him0 | him0
            · simp [him0,← Nat.cast_add]
            · have hdeg:im_p.natDegree < m:=(natDegree_lt_iff_degree_lt him0).mpr h7;rw [Polynomial.degree_eq_natDegree him0,← Nat.cast_add,← Nat.cast_add];exact_mod_cast (by omega:im_p.natDegree+im_p.natDegree < m+m)
        _ = ((2*m : ℕ):WithBot ℕ):=by rw [← Nat.cast_add,two_mul]
    · calc (Polynomial.C (r^(2*m))).degree ≤ 0:=degree_C_le
        _ < ((2*m : ℕ):WithBot ℕ):=by exact_mod_cast (by omega : 0 < 2*m)
  have Y86:(D127 P m u r).Monic:=by
    have heq:D127 P m u r=re_p^2+(im_p^2 - Polynomial.C (r^(2*m))):=(by dsimp only [D127];ring);rw [heq];exact hre2_mon.add_of_left h12
  have h14:(D127 P m u r).natDegree=2*m:=by
    have h15:(re_p^2+(im_p^2 - Polynomial.C (r^(2*m)))).degree=(re_p^2).degree:=degree_add_eq_left_of_degree_lt h12;have heq:D127 P m u r=re_p^2+(im_p^2 - Polynomial.C (r^(2*m))):=(by dsimp only [D127];ring)
    rw [heq,natDegree_eq_of_degree_eq_some (by rw [h15,h11])]
  have h16:∀ t : ℝ,(D127 P m u r).eval t=‖P.eval ((t : ℂ)+(u : ℂ)*I)‖^2 - r^(2*m):=by
    intro t;have h17:q.eval (t : ℂ)=P.eval ((t : ℂ)+(u : ℂ)*I):=(by simp [q]);have h18:q.eval (t : ℂ)=∑ k ∈ range (m+1),q.coeff k*(t : ℂ)^k:=(by rw [Polynomial.eval_eq_sum_range,h2]);have h19:re_p.eval t=(q.eval (t : ℂ)).re:=(by rw [h18,Complex.re_sum];dsimp only [re_p];simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X];refine sum_congr rfl fun k _=>?_;rw [← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im];ring);have h20:im_p.eval t=(q.eval (t : ℂ)).im:=(by rw [h18,Complex.im_sum];dsimp only [im_p];simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X];refine sum_congr rfl fun k _=>?_;rw [← Complex.ofReal_pow,mul_im,ofReal_re,ofReal_im];ring);have h21:‖q.eval (t : ℂ)‖^2=(q.eval (t : ℂ)).re^2+(q.eval (t : ℂ)).im^2:=(by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring);have h19':(∑ k ∈ range (m+1),C ((P.comp (X+C ((u : ℂ)*I))).coeff k).re*X^k).eval t=(q.eval (t : ℂ)).re:=h19;have h20':(∑ k ∈ range (m+1),C ((P.comp (X+C ((u : ℂ)*I))).coeff k).im*X^k).eval t=(q.eval (t : ℂ)).im:=h20;dsimp only [D127];simp only [eval_sub,eval_add,eval_pow,eval_C,h19',h20'];rw [← h21,h17]
  have h22:∀ t : ℝ,HasDerivAt (fun s : ℝ=>(D127 P m u r).eval s) (2*(P.eval ((t : ℂ)+(u : ℂ)*I)*star (P.derivative.eval ((t : ℂ)+(u : ℂ)*I))).re) t:=by
    intro t;have hev:(fun s : ℝ=>(D127 P m u r).eval s)=fun s : ℝ=>(q.eval (s : ℂ)*star (q.eval (s : ℂ))).re - r^(2*m):=(by ext s;rw [h16 s,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,ofReal_re,show P.eval ((s : ℂ)+(u : ℂ)*I)=q.eval (s : ℂ) by simp [q]]);rw [hev]
    have hqs:∀ s : ℝ,HasDerivAt (fun x : ℝ=>q.eval (x : ℂ)) (q.derivative.eval (s : ℂ)) s:=by
      intro s;have hc:=(q.hasDerivAt (s : ℂ)).hasFDerivAt.restrictScalars ℝ
      exact (hc.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt).congr_deriv (by
        simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul])
    have hqt:=hqs t;have h25:HasDerivAt (fun x : ℝ=>star (q.eval (x : ℂ))) (star (q.derivative.eval (t : ℂ))) t:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hqt
    have h26:=(hqt.mul h25);have hre:=(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h26).sub_const (r^(2*m));have h27:q.derivative.eval (t : ℂ)=P.derivative.eval ((t : ℂ)+(u : ℂ)*I):=(by simp [q,derivative_comp])
    refine hre.congr_deriv ?_;simp only [Complex.reCLM_apply,Complex.add_re,h27,show q.eval (t : ℂ)=P.eval ((t : ℂ)+(u : ℂ)*I) by simp [q]];have h28:(P.derivative.eval ((t : ℂ)+(u : ℂ)*I)*star (P.eval ((t : ℂ)+(u : ℂ)*I))).re=(P.eval ((t : ℂ)+(u : ℂ)*I)*star (P.derivative.eval ((t : ℂ)+(u : ℂ)*I))).re:=(by simp [Complex.star_def,mul_re];ring);linarith
  have hB:∃ B : ℝ,∀ t : ℝ,B ≤ |t| → 0 < (D127 P m u r).eval t:=by
    let S : ℝ:=∑ k ∈ range (2*m),‖(D127 P m u r).coeff k‖;refine ⟨max (S+1) 1,fun t ht=>?_⟩;have ht1:1 ≤ |t| :=le_trans (le_max_right _ _) ht;have h30:S < |t| :=lt_of_lt_of_le (by linarith [le_max_left (S+1) 1]) ht;have h31:0 < |t|^(2*m):=pow_pos (by linarith) _
    have h32:(D127 P m u r).eval t=t^(2*m)+∑ k ∈ range (2*m),(D127 P m u r).coeff k*t^k:=(by rw [eval_eq_sum_range' (h14 ▸ Nat.lt_succ_self (2*m)),h14,Finset.sum_range_succ,show (D127 P m u r).coeff (2*m)=1 by simpa [h14] using Y86.coeff_natDegree,one_mul,add_comm]);have h33:t^(2*m)=|t|^(2*m):=(by rw [pow_mul,pow_mul,sq_abs])
    have h34 : |∑ k ∈ range (2*m),(D127 P m u r).coeff k*t^k| ≤ S*|t|^(2*m - 1):=by
      calc |∑ k ∈ range (2*m),(D127 P m u r).coeff k*t^k|
          ≤ ∑ k ∈ range (2*m),|(D127 P m u r).coeff k*t^k| :=Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range (2*m),‖(D127 P m u r).coeff k‖*|t|^(2*m - 1):=by
            refine Finset.sum_le_sum fun k hk=>?_;rw [abs_mul,norm_eq_abs,abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by
              have:=mem_range.mp hk;omega)) (abs_nonneg _)
        _ = S*|t|^(2*m - 1):=by rw [← Finset.sum_mul]
    have h35 : |t|^(2*m)=|t| * |t|^(2*m - 1):=(by rw [← pow_succ',Nat.sub_add_cancel (by omega)]);have h36:S*|t|^(2*m - 1) < |t|^(2*m):=(by rw [h35];exact mul_lt_mul_of_pos_right h30 (pow_pos (by linarith) _));rw [h32,h33];linarith [(abs_le.mp h34).1]
  exact ⟨Y86,h14,h16,h22,hB⟩
set_option maxHeartbeats 1600000 in
lemma D129 {P : ℂ[X]} {m : ℕ} (hm:1 ≤ m) (hP:P.Monic) (hdP:P.natDegree=m)
    {ψ G : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ {w | 1 < ‖w‖})
    (hb:BijOn ψ {w | 1 < ‖w‖} {z | 1 < ‖P.eval z‖})
    (he:∀ w,1 < ‖w‖ → P.eval (ψ w)=w^m)
    (hG:AnalyticAt ℂ G 0) (hG0:G 0=1) (hG' : HasDerivAt G 0 0)
    (hinf:∀ᶠ w in Bornology.cobounded ℂ,ψ w=w*G w⁻¹) :
    ‖(2 : ℂ)⁻¹*iteratedDeriv 2 G 0‖ ≤ 1:=by
  classical
  have h5:∀ r : ℝ,1 < r → 0 ≤ ∫ θ in (0 : ℝ)..(2*Real.pi),(ψ (circleMap 0 r θ)).re*(deriv ψ (circleMap 0 r θ)*(circleMap 0 r θ*I)).im:=by
    intro r hr;have hrp:0 < r:=zero_lt_one.trans hr;let γ : ℝ → ℂ:=fun θ=>ψ (circleMap 0 r θ);let x : ℝ → ℝ:=fun θ=>(γ θ).re;let y : ℝ → ℝ:=fun θ=>(γ θ).im;let γ' : ℝ → ℂ:=fun θ=>deriv ψ (circleMap 0 r θ)*(circleMap 0 r θ*I);let x' : ℝ → ℝ:=fun θ=>(γ' θ).re;let y' : ℝ → ℝ:=fun θ=>(γ' θ).im
    have h6:∀ θ : ℝ,circleMap 0 r θ ∈ {w : ℂ | 1 < ‖w‖}:=fun θ=>by
      change 1 < ‖circleMap 0 r θ‖;rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact hr
    have Y11:∀ θ : ℝ,HasDerivAt γ (γ' θ) θ:=fun θ =>
      ((hψ (circleMap 0 r θ) (h6 θ)).differentiableAt.hasDerivAt).comp θ (hasDerivAt_circleMap 0 r θ)
    have h7:∀ θ : ℝ,HasDerivAt x (x' θ) θ:=fun θ =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (Y11 θ)
    have h8:∀ θ : ℝ,HasDerivAt y (y' θ) θ:=fun θ =>
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (Y11 θ)
    have h9:AnalyticOnNhd ℝ (circleMap 0 r) univ:=by
      intro θ _
      have h10:circleMap 0 r=fun t : ℝ=>(r : ℂ)*Complex.exp ((t : ℂ)*I) :=
        funext fun t=>circleMap_zero r t
      rw [h10];have h1:AnalyticAt ℝ (fun t : ℝ=>(t : ℂ)*I) θ:=(Complex.ofRealCLM.analyticAt θ).mul analyticAt_const;have h2:AnalyticAt ℝ (Complex.exp ∘ fun t : ℝ=>(t : ℂ)*I) θ:=(analyticAt_cexp.restrictScalars (𝕜:=ℝ)).comp h1;exact analyticAt_const.mul h2
    have hy_ana:AnalyticOnNhd ℝ y univ:=(by intro θ _;have hψ_r:AnalyticAt ℝ ψ (circleMap 0 r θ):=(hψ _ (h6 θ)).restrictScalars (𝕜:=ℝ);have him:AnalyticAt ℝ Complex.imCLM (γ θ):=Complex.imCLM.analyticAt _;exact him.comp (hψ_r.comp (h9 θ trivial)));have hy'_ana:AnalyticOnNhd ℝ y' univ:=(by have heq:y'=deriv y:=funext fun θ=>(h8 θ).deriv.symm;rw [heq];exact hy_ana.deriv);have Y1:Continuous γ:=continuous_iff_continuousAt.mpr fun θ=>(Y11 θ).continuousAt
    have Y16:Continuous γ':=continuous_iff_continuousAt.mpr fun θ=>(by dsimp only [γ'];exact ((hψ _ (h6 θ)).deriv.continuousAt.comp (hasDerivAt_circleMap 0 r θ).continuousAt).mul ((hasDerivAt_circleMap 0 r θ).continuousAt.mul continuousAt_const));have hx_cont:Continuous x:=Complex.continuous_re.comp Y1;have Y44:Continuous y:=Complex.continuous_im.comp Y1;have h13:Continuous x':=Complex.continuous_re.comp Y16;have Y51:Continuous y':=Complex.continuous_im.comp Y16
    have hγ_inj:InjOn γ (Ico 0 (2*Real.pi)):=(by intro θ₁ hθ₁ θ₂ hθ₂ h12;have hw:=hb.injOn (h6 θ₁) (h6 θ₂) h12;have h14:=mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hrp.ne') (by simpa [circleMap] using hw);exact D119 h14 (abs_lt.mpr ⟨by linarith [hθ₁.1,hθ₂.2],by linarith [hθ₁.2,hθ₂.1]⟩))
    have hγ_surj:SurjOn γ (Ico 0 (2*Real.pi)) {z : ℂ | ‖P.eval z‖=r^m}:=by
      intro z hz;change ‖P.eval z‖=r^m at hz
      have h15:1 < ‖P.eval z‖:=by rw [hz];exact one_lt_pow₀ hr (by omega)
      obtain ⟨w,h170,h171⟩:=hb.surjOn h15
      have hwn:‖w‖=r:=by
        have h1:‖w‖^m=r^m:=by rw [← norm_pow,← he w h170,h171,hz]
        exact (pow_left_inj₀ (norm_nonneg w) hrp.le (by omega)).mp h1
      have h17:∃ θ ∈ Ico 0 (2*Real.pi),circleMap 0 r θ=w:=by
        let θ : ℝ:=if 0 ≤ w.arg then w.arg else w.arg+2*Real.pi
        have hθ_mem:θ ∈ Ico 0 (2*Real.pi):=by dsimp [θ];split_ifs with h <;> constructor <;> linarith [Complex.arg_le_pi w,Complex.neg_pi_lt_arg w]
        refine ⟨θ,hθ_mem,?_⟩
        have hw_ne:w ≠ 0:=norm_ne_zero_iff.mp (hwn ▸ hrp.ne')
        have hexp:Complex.exp ((θ : ℂ)*I)=Complex.exp ((w.arg : ℂ)*I):=by
          dsimp [θ];split_ifs with h
          · rfl
          · rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]
        rw [circleMap_zero,hexp,← hwn];exact Complex.norm_mul_exp_arg_mul_I w
      obtain ⟨θ,hθ,rfl⟩:=h17;exact ⟨θ,hθ,h171⟩
    have hP_γ : ∀ θ : ℝ,P.eval (γ θ)=(circleMap 0 r θ)^m:=fun θ=>he _ (h6 θ)
    have hP'_γ : ∀ θ : ℝ,P.derivative.eval (γ θ) ≠ 0 ∧ γ' θ=(m : ℂ)*P.eval (γ θ)*I / P.derivative.eval (γ θ):=by
      intro θ;have hL:HasDerivAt (fun t=>P.eval (γ t)) (P.derivative.eval (γ θ)*γ' θ) θ:=(P.hasDerivAt (γ θ)).comp θ (Y11 θ);have hR:HasDerivAt (fun t=>(circleMap 0 r t)^m) ((m : ℂ)*(circleMap 0 r θ)^(m - 1)*(circleMap 0 r θ*I)) θ:=(hasDerivAt_pow m (circleMap 0 r θ)).comp θ (hasDerivAt_circleMap 0 r θ)
      have heq:P.derivative.eval (γ θ)*γ' θ=(m : ℂ)*P.eval (γ θ)*I:=by
        rw [hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hP_γ)),hP_γ];have hm1:(circleMap 0 r θ)^(m - 1)*circleMap 0 r θ=(circleMap 0 r θ)^m:=(by rw [← pow_succ,Nat.sub_add_cancel hm])
        calc (m : ℂ)*(circleMap 0 r θ)^(m - 1)*(circleMap 0 r θ*I)
            = (m : ℂ)*((circleMap 0 r θ)^(m - 1)*circleMap 0 r θ)*I:=by ring
          _ = (m : ℂ)*(circleMap 0 r θ)^m*I:=by rw [hm1]
      have hne:P.derivative.eval (γ θ) ≠ 0:=by
        intro h0;rw [h0,zero_mul] at heq;have h22:(m : ℂ)*P.eval (γ θ)*I ≠ 0:=(by refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_) Complex.I_ne_zero;rw [hP_γ];exact pow_ne_zero m (norm_ne_zero_iff.mp (by rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact hrp.ne')));exact h22 heq.symm
      exact ⟨hne,(eq_div_iff hne).mpr (by rw [mul_comm];exact heq)⟩
    have h23:∀ θ : ℝ,y' θ=(m : ℝ)*(P.eval (γ θ)*star (P.derivative.eval (γ θ))).re / ‖P.derivative.eval (γ θ)‖^2:=by
      intro θ;obtain ⟨hne,hγeq⟩:=hP'_γ θ;dsimp only [y'];rw [hγeq]
      have h24:(m : ℂ)*P.eval (γ θ)*I / P.derivative.eval (γ θ)=(m : ℂ)*I*(P.eval (γ θ)*star (P.derivative.eval (γ θ))) / ((‖P.derivative.eval (γ θ)‖^2 : ℝ) : ℂ):=by
        have h25:P.derivative.eval (γ θ)*star (P.derivative.eval (γ θ))=((‖P.derivative.eval (γ θ)‖^2 : ℝ) : ℂ):=(by rw [Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]);have h26:((‖P.derivative.eval (γ θ)‖^2 : ℝ) : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne));field_simp [hne,h26];rw [← h25];ring
      rw [h24,Complex.div_ofReal_im,show (m : ℂ)*I*(P.eval (γ θ)*star (P.derivative.eval (γ θ)))=((m : ℝ) : ℂ)*(I*(P.eval (γ θ)*star (P.derivative.eval (γ θ)))) by
          push_cast;ring,
        Complex.im_ofReal_mul,Complex.I_mul_im]
    have h27:∃ θ ∈ Icc (0 : ℝ) (2*Real.pi),y' θ ≠ 0:=by
      by_contra hall
      push_neg at hall
      have h28:∀ θ ∈ Icc (0 : ℝ) (2*Real.pi),y θ=y 0:=by
        intro θ hθ;have h29:∀ t ∈ Icc (0 : ℝ) (2*Real.pi),HasDerivWithinAt y 0 (Icc 0 (2*Real.pi)) t:=fun t ht=>((h8 t).hasDerivWithinAt).congr_deriv (hall t ht)
        have hsub:=(convex_Icc (0 : ℝ) (2*Real.pi)).norm_image_sub_le_of_norm_hasFDerivWithin_le (C:=0) (fun t ht=>(h29 t ht).hasFDerivWithinAt) (fun _ _=>by simp) (left_mem_Icc.mpr Real.two_pi_pos.le) hθ
        rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hsub;exact hsub
      obtain ⟨Y86,_,h172,_,_⟩:=D128 hm hP hdP (y 0) r
      have h30:∀ θ ∈ Ico (0 : ℝ) (2*Real.pi),x θ ∈ (D127 P m (y 0) r).roots.toFinset:=by
        intro θ hθ;rw [Multiset.mem_toFinset,mem_roots Y86.ne_zero,IsRoot,h172];have Y68:(x θ : ℂ)+(y 0 : ℂ)*I=γ θ:=(by apply Complex.ext <;> simp [x,y,h28 θ ⟨hθ.1,hθ.2.le⟩]);rw [Y68,hP_γ,norm_pow,circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one,← pow_mul,mul_comm m 2,sub_self]
      have h31:InjOn x (Ico 0 (2*Real.pi)):=(by intro θ₁ hθ₁ θ₂ hθ₂ hx12;refine hγ_inj hθ₁ hθ₂ (Complex.ext hx12 ?_);exact (h28 θ₁ ⟨hθ₁.1,hθ₁.2.le⟩).trans (h28 θ₂ ⟨hθ₂.1,hθ₂.2.le⟩).symm)
      have hfin:(Ico (0 : ℝ) (2*Real.pi)).Finite:=(((D127 P m (y 0) r).roots.toFinset.finite_toSet).subset
          (Set.image_subset_iff.mpr fun θ hθ=>h30 θ hθ)).of_finite_image h31
      exact hfin.not_infinite (Ico_infinite Real.two_pi_pos)
    let Z_set:Set ℝ:={θ ∈ Icc (0 : ℝ) (2*Real.pi) | y' θ=0}
    have hZ_fin:Z_set.Finite:=by
      by_contra hinf
      obtain ⟨θ₀,_,hfreq⟩:=D125 (fun _ h=>h.1) hinf;have h32:y'=0:=hy'_ana.eq_of_frequently_eq analyticOnNhd_const (hfreq.mono fun _ h=>h.2);obtain ⟨θ₁,hθ₁,hne⟩:=h27;exact hne (congrFun h32 θ₁)
    let Z:Finset ℝ:=hZ_fin.toFinset ∪ {0,2*Real.pi};have hZ0:(0 : ℝ) ∈ Z:=Finset.mem_union_right _ (Finset.mem_insert_self _ _);have h34:2*Real.pi ∈ Z:=Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _));let K : ℕ:=Z.card;have hK2:2 ≤ K:=(by have h12:({0,2*Real.pi}:Finset ℝ) ⊆ Z:=Finset.subset_union_right;have hc:({0,2*Real.pi}:Finset ℝ).card=2:=Finset.card_pair Real.two_pi_pos.ne;exact hc ▸ Finset.card_le_card h12)
    let ts:Fin K ↪o ℝ:=Z.orderEmbOfFin rfl;have h37:∀ i:Fin K,ts i ∈ Z:=fun i=>Finset.orderEmbOfFin_mem Z rfl i
    have h38:∀ z ∈ Z,z ∈ Icc (0 : ℝ) (2*Real.pi):=by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact (hZ_fin.mem_toFinset.mp hz1).1
      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
        · exact left_mem_Icc.mpr Real.two_pi_pos.le
        · rw [Finset.mem_singleton.mp hz3];exact right_mem_Icc.mpr Real.two_pi_pos.le
    have h39:ts ⟨0,by omega⟩=0:=by
      apply le_antisymm _ (h38 _ (h37 _)).1
      have hmem:(0 : ℝ) ∈ Set.range ts:=by rw [Finset.range_orderEmbOfFin Z rfl];exact hZ0
      obtain ⟨k,hk⟩:=hmem;rw [← hk];exact ts.monotone (Nat.zero_le _)
    have hts_last:ts ⟨K - 1,by omega⟩=2*Real.pi:=by
      apply le_antisymm (h38 _ (h37 _)).2
      have hmem:2*Real.pi ∈ Set.range ts:=by rw [Finset.range_orderEmbOfFin Z rfl];exact h34
      obtain ⟨k,hk⟩:=hmem;rw [← hk];exact ts.monotone (by omega:(k : ℕ) ≤ K - 1)
    have h40:∀ i:Fin (K - 1),∀ θ ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),y' θ ≠ 0:=by
      intro i θ hθ hy0;have hθ_icc : θ ∈ Icc (0 : ℝ) (2*Real.pi):=⟨le_trans (h38 _ (h37 _)).1 hθ.1.le,le_trans hθ.2.le (h38 _ (h37 _)).2⟩;have hθZ : θ ∈ Z:=Finset.mem_union_left _ (hZ_fin.mem_toFinset.mpr ⟨hθ_icc,hy0⟩)
      have hmem : θ ∈ Set.range ts:=by rw [Finset.range_orderEmbOfFin Z rfl];exact hθZ
      obtain ⟨k,rfl⟩:=hmem;have hm1:(⟨i.1,by omega⟩:Fin K) < k:=ts.lt_iff_lt.mp hθ.1;have hm2:k < ⟨i.1+1,by omega⟩:=ts.lt_iff_lt.mp hθ.2;simp only [Fin.lt_def] at hm1 hm2;omega
    have h42:∀ i:Fin (K - 1),(∀ θ ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),0 < y' θ) ∨ (∀ θ ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),y' θ < 0):=by
      intro i
      let a:=ts ⟨i.1,by omega⟩
      let b:=ts ⟨i.1+1,by omega⟩
      have hab:a < b:=ts.strictMono (by simp);let θm:=(a+b) / 2
      have hθm : θm ∈ Ioo a b:=⟨by dsimp [θm];linarith,by dsimp [θm];linarith⟩
      rcases lt_trichotomy (y' θm) 0 with hneg | h0 | hpos
      · right
        intro θ hθ
        by_contra hge
        push_neg at hge
        obtain ⟨c,hc_mem,hc0⟩:=intermediate_value_uIcc Y51.continuousOn (show (0 : ℝ) ∈ uIcc (y' θm) (y' θ) by
          rw [uIcc];exact ⟨min_le_of_left_le hneg.le,le_max_of_le_right hge⟩)
        have h44:c ∈ Ioo a b:=by
          rcases le_or_gt θm θ with h | h
          · rw [uIcc_of_le h] at hc_mem;exact ⟨lt_of_lt_of_le hθm.1 hc_mem.1,lt_of_le_of_lt hc_mem.2 hθ.2⟩
          · rw [uIcc_of_ge h.le] at hc_mem;exact ⟨lt_of_lt_of_le hθ.1 hc_mem.1,lt_of_le_of_lt hc_mem.2 hθm.2⟩
        exact h40 i c h44 hc0
      · exact absurd h0 (h40 i θm hθm)
      · left
        intro θ hθ
        by_contra hle
        push_neg at hle
        obtain ⟨c,hc_mem,hc0⟩:=intermediate_value_uIcc Y51.continuousOn (show (0 : ℝ) ∈ uIcc (y' θm) (y' θ) by
          rw [uIcc];exact ⟨min_le_of_right_le hle,le_max_of_le_left hpos.le⟩)
        have h44:c ∈ Ioo a b:=by
          rcases le_or_gt θm θ with h | h
          · rw [uIcc_of_le h] at hc_mem;exact ⟨lt_of_lt_of_le hθm.1 hc_mem.1,lt_of_le_of_lt hc_mem.2 hθ.2⟩
          · rw [uIcc_of_ge h.le] at hc_mem;exact ⟨lt_of_lt_of_le hθ.1 hc_mem.1,lt_of_le_of_lt hc_mem.2 hθm.2⟩
        exact h40 i c h44 hc0
    let lo:Fin (K - 1) → ℝ:=fun i=>min (y (ts ⟨i.1,by omega⟩)) (y (ts ⟨i.1+1,by omega⟩))
    let hi:Fin (K - 1) → ℝ:=fun i=>max (y (ts ⟨i.1,by omega⟩)) (y (ts ⟨i.1+1,by omega⟩))
    let Y89:Finset ℝ:=univ.image (fun i:Fin K=>y (ts i))
    have h45:∀ i:Fin (K - 1),∃ g_i : ℝ → ℝ,Integrable g_i ∧ (∫ θ in Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),x θ*y' θ=∫ u : ℝ,g_i u) ∧ (∀ u ∉ Y89,(u ∈ Ioo (lo i) (hi i) → ∃! θ ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),y θ=u ∧ g_i u=(if 0 < y' θ then (1 : ℝ) else -1)*x θ) ∧ (u ∉ Ioo (lo i) (hi i) → g_i u=0 ∧ ∀ θ ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),y θ ≠ u)):=by
      intro i;have hab:ts ⟨i.1,by omega⟩ < ts ⟨i.1+1,by omega⟩:=ts.strictMono (by simp)
      rcases h42 i with hpos | hneg
      · obtain ⟨g_i,hg_i,h174,h175⟩:=D122 hx_cont Y44 Y51 h8 hab 1 (Or.inl rfl) (fun θ hθ=>by rw [one_mul];exact hpos θ hθ)
        exact ⟨g_i,hg_i,h174,fun u _=>h175 u⟩
      · obtain ⟨g_i,hg_i,h174,h175⟩:=D122 hx_cont Y44 Y51 h8 hab (-1) (Or.inr rfl) (fun θ hθ=>by rw [neg_one_mul];linarith [hneg θ hθ])
        exact ⟨g_i,hg_i,h174,fun u _=>h175 u⟩
    choose g hg_int hg_eq hg_prop using h45
    have h46:∫ θ in (0 : ℝ)..(2*Real.pi),x θ*y' θ=∑ i:Fin (K - 1),∫ θ in Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),x θ*y' θ:=by
      let h47 : ℝ → ℝ:=fun θ=>x θ*y' θ;have Y76:Continuous h47:=hx_cont.mul Y51;let h48 : ℕ → ℝ:=fun k=>if hk:k < K then ts ⟨k,hk⟩ else 2*Real.pi
      have h49:∀ k ∈ range (K - 1),IntervalIntegrable h47 volume (h48 k) (h48 (k+1)):=fun _ _ =>
        Y76.intervalIntegrable _ _
      have h50:=intervalIntegral.sum_integral_adjacent_intervals (fun k hk=>h49 k (Finset.mem_range.mpr hk))
      have ha0:h48 0=0:=by simp [h48,dif_pos (by omega:0 < K),h39]
      have haK:h48 (K - 1)=2*Real.pi:=(by simp [h48,dif_pos (by omega:K - 1 < K),hts_last]);rw [ha0,haK] at h50;rw [← h50,← Fin.sum_univ_eq_sum_range];refine sum_congr rfl fun i _=>?_
      have hi1:(i : ℕ) < K:=by omega
      have hi2:(i : ℕ)+1 < K:=by omega
      have hle:ts ⟨i.1,hi1⟩ ≤ ts ⟨i.1+1,hi2⟩:=ts.monotone (by simp);dsimp only [h48];rw [dif_pos hi1,dif_pos hi2,intervalIntegral.integral_of_le hle,MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h56:∑ i:Fin (K - 1),∫ θ in Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),x θ*y' θ=∫ u : ℝ,∑ i:Fin (K - 1),g i u:=(by simp_rw [hg_eq];exact (integral_finset_sum _ fun i _=>hg_int i).symm);change 0 ≤ ∫ θ in (0 : ℝ)..(2*Real.pi),x θ*y' θ;rw [h46,h56]
    have h57:∀ᵐ u ∂volume,0 ≤ ∑ i:Fin (K - 1),g i u:=by
      have hne_crit:∀ᵐ u ∂volume,u ∉ (Y89:Set ℝ):=by
        rw [ae_iff]
        have h58:{u : ℝ | ¬ u ∉ (Y89:Set ℝ)}=(Y89:Set ℝ):=by ext;simp
        rw [h58];exact Y89.finite_toSet.measure_zero volume
      refine hne_crit.mono fun u hu=>?_;have h59:u ∉ Y89:=hu;obtain ⟨Y86,h176,h172,h177,B_poly,h178⟩:=D128 hm hP hdP u r;let h60:Finset ℝ:=(D127 P m u r).roots.toFinset
      have h61:∀ t : ℝ,t ∈ h60 ↔ (D127 P m u r).eval t=0:=fun t=>by
        simp [h60,Multiset.mem_toFinset,mem_roots Y86.ne_zero]
      let h62 : ℝ → ℝ:=fun t =>
        2*(P.eval ((t : ℂ)+(u : ℂ)*I)*star (P.derivative.eval ((t : ℂ)+(u : ℂ)*I))).re
      let act:Finset (Fin (K - 1)):=univ.filter (fun i=>u ∈ Ioo (lo i) (hi i))
      have h63:∑ i:Fin (K - 1),g i u=∑ i ∈ act,g i u:=by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun i=>u ∈ Ioo (lo i) (hi i))];have h64:∑ i ∈ univ.filter (fun i=>¬ u ∈ Ioo (lo i) (hi i)),g i u=0:=(by refine Finset.sum_eq_zero fun i hi=>?_;exact ((hg_prop i u h59).2 ((Finset.mem_filter.mp hi).2)).1);rw [h64,add_zero]
      have hθ_of:∀ i ∈ act,∃! θ ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩),y θ=u ∧ g i u=(if 0 < y' θ then (1 : ℝ) else -1)*x θ:=fun i hi =>
        (hg_prop i u h59).1 (Finset.mem_filter.mp hi).2
      let Y10:Fin (K - 1) → ℝ:=fun i =>
        if h:i ∈ act then (hθ_of i h).choose else 0
      have Y14:∀ i (hi:i ∈ act),Y10 i ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩) ∧ y (Y10 i)=u ∧ g i u=(if 0 < y' (Y10 i) then (1 : ℝ) else -1)*x (Y10 i):=fun i hi=>by
        simpa [Y10,dif_pos hi] using (hθ_of i hi).choose_spec.1
      have Y66:∀ i (hi:i ∈ act),Y10 i ∈ Ico 0 (2*Real.pi):=fun i hi=>by
        have hmem:=(Y14 i hi).1;have ha0:0 ≤ ts ⟨i.1,by omega⟩:=(h38 _ (h37 _)).1;have h65:ts ⟨i.1+1,by omega⟩ ≤ 2*Real.pi:=(h38 _ (h37 _)).2;exact ⟨le_trans ha0 hmem.1.le,lt_of_lt_of_le hmem.2 h65⟩
      have hθ_inj:∀ i₁ ∈ act,∀ i₂ ∈ act,Y10 i₁=Y10 i₂ → i₁=i₂:=by
        intro i₁ hi₁ i₂ hi₂ heq
        by_contra hne
        have h1:=(Y14 i₁ hi₁).1;have h2:=(Y14 i₂ hi₂).1;rw [heq] at h1
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hle:ts ⟨i₁.1+1,by omega⟩ ≤ ts ⟨i₂.1,by omega⟩:=ts.monotone (by simp;omega)
          linarith [h1.2,h2.1]
        · have hle:ts ⟨i₂.1+1,by omega⟩ ≤ ts ⟨i₁.1,by omega⟩:=ts.monotone (by simp;omega)
          linarith [h2.2,h1.1]
      have h66:∀ t ∈ h60,∃ i ∈ act,x (Y10 i)=t:=by
        intro t ht;have h67:=(h61 t).mp ht;rw [h172,sub_eq_zero] at h67
        have h68:‖P.eval ((t : ℂ)+(u : ℂ)*I)‖=r^m:=by
          have hsq:‖P.eval ((t : ℂ)+(u : ℂ)*I)‖^2=(r^m)^2:=(by rw [← pow_mul,mul_comm m 2];exact h67);exact (pow_left_inj₀ (norm_nonneg _) (pow_pos hrp m).le two_ne_zero).mp hsq
        obtain ⟨θ,Y66,hγθ⟩:=hγ_surj h68
        have hyθ : y θ=u:=by simpa [y,hγθ]
        have hxθ : x θ=t:=by simpa [x,hγθ]
        have h70:∀ k:Fin K,θ ≠ ts k:=(by intro k hk;apply h59;rw [← hyθ,hk];exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have h71:∃ i:Fin (K - 1),θ ∈ Ioo (ts ⟨i.1,by omega⟩) (ts ⟨i.1+1,by omega⟩):=by
          let S_gt:=univ.filter (fun k:Fin K=>θ < ts k)
          have h72:S_gt.Nonempty:=⟨⟨K - 1,by omega⟩,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,hts_last.symm ▸ Y66.2⟩⟩
          let k₀:=S_gt.min' h72;have h73 : θ < ts k₀:=(Finset.mem_filter.mp (Finset.min'_mem S_gt h72)).2
          have h74:0 < (k₀ : ℕ):=by
            by_contra h0
            have hk0:k₀=⟨0,by omega⟩:=Fin.ext (Nat.eq_zero_of_not_pos h0);rw [hk0,h39] at h73;linarith [Y66.1]
          let i:Fin (K - 1):=⟨(k₀ : ℕ) - 1,by omega⟩
          have h76:ts ⟨i.1,by omega⟩ ≤ θ:=by
            by_contra hgt
            push_neg at hgt
            have hmem:(⟨i.1,by omega⟩:Fin K) ∈ S_gt:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgt⟩;have h77:=Finset.min'_le S_gt _ hmem;have:(k₀ : ℕ) ≤ (k₀ : ℕ) - 1:=Fin.le_def.mp h77;omega
          refine ⟨i,⟨lt_of_le_of_ne h76 (h70 _).symm,?_⟩⟩;simpa [i,Nat.sub_add_cancel h74] using h73
        obtain ⟨i,h179⟩:=h71
        have h78:i ∈ act:=by
          rw [Finset.mem_filter];refine ⟨Finset.mem_univ i,?_⟩
          by_contra hu_out
          exact ((hg_prop i u h59).2 hu_out).2 θ h179 hyθ
        refine ⟨i,h78,?_⟩
        have h1 : Y10 i=θ:=by
          have Y94:=Y14 i h78
          rcases h42 i with hpos | hneg
          · have hmono:=strictMonoOn_of_deriv_pos (convex_Icc _ _) Y44.continuousOn (fun φ hφ=>by
              rw [interior_Icc] at hφ;rw [(h8 φ).deriv];exact hpos φ hφ)
            exact (hmono.injOn (Ioo_subset_Icc_self Y94.1) (Ioo_subset_Icc_self h179) (Y94.2.1.trans hyθ.symm))
          · have hanti:=strictAntiOn_of_deriv_neg (convex_Icc _ _) Y44.continuousOn (fun φ hφ=>by
              rw [interior_Icc] at hφ;rw [(h8 φ).deriv];exact hneg φ hφ)
            exact (hanti.injOn (Ioo_subset_Icc_self Y94.1) (Ioo_subset_Icc_self h179) (Y94.2.1.trans hyθ.symm))
        rw [h1,hxθ]
      have h80:∑ i ∈ act,g i u=∑ t ∈ h60,(if 0 < h62 t then (1 : ℝ) else -1)*t:=by
        refine Finset.sum_bij (fun i hi=>x (Y10 i)) (fun i hi=>?_) (fun i₁ hi₁ i₂ hi₂ hx=>?_) (fun t ht=>?_) (fun i hi=>?_)
        · rw [h61,h172]
          have Y68:(x (Y10 i) : ℂ)+(u : ℂ)*I=γ (Y10 i):=(by apply Complex.ext <;> simp [x,y,(Y14 i hi).2.1]);rw [Y68,hP_γ,norm_pow,circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one,← pow_mul,mul_comm m 2,sub_self]
        · apply hθ_inj i₁ hi₁ i₂ hi₂;refine hγ_inj (Y66 i₁ hi₁) (Y66 i₂ hi₂) (Complex.ext hx ?_);exact (Y14 i₁ hi₁).2.1.trans (Y14 i₂ hi₂).2.1.symm
        · obtain ⟨i,hi,rfl⟩:=h66 t ht;exact ⟨i,hi,rfl⟩
        · have Y68:(x (Y10 i) : ℂ)+(u : ℂ)*I=γ (Y10 i):=by
            apply Complex.ext <;> simp [x,y,(Y14 i hi).2.1]
          have h81:(0 < y' (Y10 i)) ↔ (0 < h62 (x (Y10 i))):=by
            dsimp only [h62];rw [Y68,h23];obtain ⟨hne,_⟩:=hP'_γ (Y10 i)
            have hm_pos:(0 : ℝ) < (m : ℝ):=by exact_mod_cast hm
            have hn2_pos:0 < ‖P.derivative.eval (γ (Y10 i))‖^2:=pow_pos (norm_pos_iff.mpr hne) 2;constructor
            · intro h
              have hre:0 < (P.eval (γ (Y10 i))*star (P.derivative.eval (γ (Y10 i)))).re:=by
                by_contra hle;push_neg at hle
                have:(m : ℝ)*(P.eval (γ (Y10 i))*star (P.derivative.eval (γ (Y10 i)))).re / ‖P.derivative.eval (γ (Y10 i))‖^2 ≤ 0:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm_pos.le hle) hn2_pos.le;linarith
              linarith
            · intro h
              have hre:0 < (P.eval (γ (Y10 i))*star (P.derivative.eval (γ (Y10 i)))).re:=by linarith
              exact div_pos (mul_pos hm_pos hre) hn2_pos
          rw [(Y14 i hi).2.2];simp only [h81]
      rw [h63,h80]
      refine D124 (D127 P m u r).continuous h177
        ⟨-(max B_poly 0),fun t ht=>h178 t (by have hle:t ≤ 0:=(by linarith [le_max_right B_poly 0]);rw [abs_of_nonpos hle];linarith [le_max_left B_poly 0])⟩
        ⟨B_poly,fun t ht=>h178 t (le_trans ht (le_abs_self t))⟩
        (fun t ht=>by
          have:=(h61 t).mpr ht;obtain ⟨i,hi,rfl⟩:=h66 t this;have Y68:(x (Y10 i) : ℂ)+(u : ℂ)*I=γ (Y10 i):=(by apply Complex.ext <;> simp [x,y,(Y14 i hi).2.1])
          intro h0;rw [Y68] at h0
          have h82:(P.eval (γ (Y10 i))*star (P.derivative.eval (γ (Y10 i)))).re=0:=by linarith
          have h83:y' (Y10 i)=0:=by rw [h23,h82,mul_zero,zero_div]
          exact h40 i (Y10 i) (Y14 i hi).1 h83)
        h60 h61
    exact integral_nonneg_of_ae h57
  have h84:∀ r : ℝ,1 < r → 0 ≤ ∫ θ in (0 : ℝ)..(2*Real.pi),(star (ψ (circleMap 0 r θ))*(deriv ψ (circleMap 0 r θ)*(circleMap 0 r θ*I))).im:=by
    intro r hr;have hrp:0 < r:=zero_lt_one.trans hr;let γ : ℝ → ℂ:=fun θ=>ψ (circleMap 0 r θ);let x : ℝ → ℝ:=fun θ=>(γ θ).re;let y : ℝ → ℝ:=fun θ=>(γ θ).im;let γ' : ℝ → ℂ:=fun θ=>deriv ψ (circleMap 0 r θ)*(circleMap 0 r θ*I);let x' : ℝ → ℝ:=fun θ=>(γ' θ).re;let y' : ℝ → ℝ:=fun θ=>(γ' θ).im
    have h6:∀ θ : ℝ,circleMap 0 r θ ∈ {w : ℂ | 1 < ‖w‖}:=fun θ=>by
      change 1 < ‖circleMap 0 r θ‖;rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact hr
    have Y11:∀ θ : ℝ,HasDerivAt γ (γ' θ) θ:=fun θ =>
      ((hψ (circleMap 0 r θ) (h6 θ)).differentiableAt.hasDerivAt).comp θ (hasDerivAt_circleMap 0 r θ)
    have h7:∀ θ : ℝ,HasDerivAt x (x' θ) θ:=fun θ =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (Y11 θ)
    have h8:∀ θ : ℝ,HasDerivAt y (y' θ) θ:=fun θ =>
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (Y11 θ)
    have Y1:Continuous γ:=continuous_iff_continuousAt.mpr fun θ=>(Y11 θ).continuousAt;have Y16:Continuous γ':=continuous_iff_continuousAt.mpr fun θ=>by dsimp only [γ'];exact ((hψ _ (h6 θ)).deriv.continuousAt.comp (hasDerivAt_circleMap 0 r θ).continuousAt).mul ((hasDerivAt_circleMap 0 r θ).continuousAt.mul continuousAt_const)
    have h85:x (2*Real.pi)*y (2*Real.pi)=x 0*y 0:=by
      have h86:circleMap 0 r (2*Real.pi)=circleMap 0 r 0:=(by simp [circleMap,Complex.exp_two_pi_mul_I]);simp [x,y,γ,h86]
    have h87:∀ θ ∈ uIcc (0 : ℝ) (2*Real.pi),HasDerivAt (fun t=>x t*y t) (x' θ*y θ+x θ*y' θ) θ:=fun θ _ =>
      (h7 θ).mul (h8 θ)
    have hcont_sum:Continuous (fun θ=>x' θ*y θ+x θ*y' θ):=((Complex.continuous_re.comp Y16).mul (Complex.continuous_im.comp Y1)).add
        ((Complex.continuous_re.comp Y1).mul (Complex.continuous_im.comp Y16))
    have h88:∫ θ in (0 : ℝ)..(2*Real.pi),(x' θ*y θ+x θ*y' θ)=0:=(by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h87 (hcont_sum.intervalIntegrable _ _),h85,sub_self]);have h1:IntervalIntegrable (fun θ=>x' θ*y θ) volume 0 (2*Real.pi):=((Complex.continuous_re.comp Y16).mul (Complex.continuous_im.comp Y1)).intervalIntegrable _ _;have h2:IntervalIntegrable (fun θ=>x θ*y' θ) volume 0 (2*Real.pi):=((Complex.continuous_re.comp Y1).mul (Complex.continuous_im.comp Y16)).intervalIntegrable _ _;rw [intervalIntegral.integral_add h1 h2] at h88
    have h89:∀ θ : ℝ,(star (γ θ)*γ' θ).im=x θ*y' θ - x' θ*y θ:=(by intro θ;dsimp only [x,y,x',y'];rw [Complex.star_def,mul_im,Complex.conj_re,Complex.conj_im];ring);change 0 ≤ ∫ θ in (0 : ℝ)..(2*Real.pi),(star (γ θ)*γ' θ).im;simp_rw [h89];rw [intervalIntegral.integral_sub h2 h1]
    have hyx:∫ θ in (0 : ℝ)..(2*Real.pi),y θ*x' θ=-∫ θ in (0 : ℝ)..(2*Real.pi),x θ*y' θ:=(by have h91:∫ θ in (0 : ℝ)..(2*Real.pi),y θ*x' θ=∫ θ in (0 : ℝ)..(2*Real.pi),x' θ*y θ:=intervalIntegral.integral_congr fun θ _=>mul_comm _ _;linarith);have h5r:0 ≤ ∫ θ in (0 : ℝ)..(2*Real.pi),x θ*y' θ:=h5 r hr;linarith
  let h : ℂ → ℂ:=fun u=>if u=0 then 1 else u*ψ u⁻¹;obtain ⟨Rinf,_,h180⟩:=hasBasis_cobounded_norm.eventually_iff.mp hinf
  have hh_eq_G:h =ᶠ[𝓝 (0 : ℂ)] G:=by
    rw [Filter.EventuallyEq,Metric.eventually_nhds_iff];refine ⟨(max Rinf 1)⁻¹,inv_pos.mpr (by positivity),fun u hu=>?_⟩
    by_cases hu0:u=0
    · subst hu0;simp [h,hG0]
    · rw [dist_zero_right] at hu
      have h93:Rinf ≤ ‖u⁻¹‖:=(by rw [norm_inv];have h1:max Rinf 1 < ‖u‖⁻¹:=(lt_inv_comm₀ (by positivity) (norm_pos_iff.mpr hu0)).mpr hu;exact (le_max_left Rinf 1).trans h1.le);simp only [h,if_neg hu0,h180 h93,← mul_assoc,mul_inv_cancel₀ hu0,one_mul,inv_inv]
  have Y36:DifferentiableOn ℂ h (ball (0 : ℂ) 1):=by
    intro u hu
    by_cases hu0:u=0
    · subst hu0;exact (hG.congr hh_eq_G.symm).differentiableAt.differentiableWithinAt
    · rw [mem_ball_zero_iff] at hu
      have h93:1 < ‖u⁻¹‖:=(by rw [norm_inv];exact (one_lt_inv₀ (norm_pos_iff.mpr hu0)).mpr hu);have hcomp:=(differentiableAt_id).mul ((hψ u⁻¹ h93).differentiableAt.comp u (differentiableAt_inv hu0))
      exact (hcomp.congr_of_eventuallyEq ((eventually_ne_nhds hu0).mono fun v hv=>by simp [h,hv])).differentiableWithinAt
  let c : ℕ → ℂ:=fun k=>(k.factorial : ℂ)⁻¹*iteratedDeriv k h 0
  have hc0:c 0=1:=by simp [c,h]
  have hc1:c 1=0:=by
    have h96:deriv h 0=deriv G 0:=hh_eq_G.deriv_eq
    have hd1:iteratedDeriv 1 h 0=0:=by rw [iteratedDeriv_one,h96,hG'.deriv]
    simp [c,hd1]
  have hc2:c 2=(2 : ℂ)⁻¹*iteratedDeriv 2 G 0:=(by have h99:iteratedDeriv 2 h 0=iteratedDeriv 2 G 0:=hh_eq_G.iteratedDeriv_eq 2;simp [c,h99,Nat.factorial_two])
  have h100:∀ u ∈ ball (0 : ℂ) 1,HasSum (fun k : ℕ=>c k*u^k) (h u):=fun u hu=>by
    have hs:=Complex.hasSum_taylorSeries_on_ball Y36 hu;simpa only [c,sub_zero,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using hs
  have h101:∀ r : ℝ,1 < r → ‖c 2‖*r⁻¹^2 ≤ r:=by
    intro r hr;have hrp:0 < r:=zero_lt_one.trans hr;have Y72:r⁻¹ < 1:=inv_lt_one_of_one_lt₀ hr;let d : ℕ → ℂ:=fun k=>c (k+2);let r' : ℝ:=(r+1) / 2
    have hr'1:1 < r':=by dsimp [r'];linarith
    have hr'r:r' < r:=by dsimp [r'];linarith
    have hr'p:0 < r':=zero_lt_one.trans hr'1
    have hsum_r' : Summable (fun k : ℕ=>c k*((r'⁻¹ : ℝ) : ℂ)^k):=(h100 ((r'⁻¹ : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff,norm_real,norm_of_nonneg (inv_pos.mpr hr'p).le]
        exact inv_lt_one_of_one_lt₀ hr'1)).summable
    obtain ⟨M,h181,h182⟩:=D120 hr'p hsum_r';let q : ℝ:=r' / r;have Y85:0 < q:=div_pos hr'p hrp;have h106:q < 1:=(div_lt_one hrp).mpr hr'r;let a : ℕ → ℂ:=fun k=>d k*(r⁻¹ : ℂ)^(k+1)
    have h107:∀ k : ℕ,‖a k‖ ≤ (M*r'^2 / r)*q^k:=fun k=>by
      have hk:‖d k‖ ≤ M*r'^(k+2):=h182 (k+2);rw [norm_mul,norm_pow,norm_inv,norm_real,norm_of_nonneg hrp.le]
      calc ‖d k‖*r⁻¹^(k+1)
          ≤ (M*r'^(k+2))*r⁻¹^(k+1):=mul_le_mul_of_nonneg_right hk (by positivity)
        _ = (M*r'^2 / r)*q^k:=by
            dsimp [q];simp only [div_eq_mul_inv,mul_pow,pow_add,pow_one];ring
    have ha_sum:Summable (fun k : ℕ=>‖a k‖):=by
      refine ( (summable_geometric_of_lt_one Y85.le h106).mul_left (M*r'^2 / r) ).of_nonneg_of_le
        (fun _=>norm_nonneg _) h107
    have hka_sum:Summable (fun k : ℕ=>((k : ℝ)+1)*‖a k‖):=by
      have hkq_sum:Summable (fun k : ℕ=>(k : ℝ)*q^k):=by
        have h1q:0 < 1 - q:=sub_pos.mpr h106
        refine summable_of_sum_range_le (c:=q/(1-q)^2) (fun _=>by positivity) fun M=>?_
        have hid:(1 - q)*∑ k ∈ range M,(k : ℝ)*q^k=(∑ k ∈ range M,q^(k+1)) - (M : ℝ)*q^M:=by
          have h109:∀ k : ℕ,(1 - q)*((k : ℝ)*q^k)=((k : ℝ)*q^k - ((k+1 : ℕ) : ℝ)*q^(k+1))+q^(k+1):=fun k=>by push_cast;ring
          simp_rw [Finset.mul_sum,h109,Finset.sum_add_distrib,Finset.sum_range_sub'];simp [sub_eq_add_neg,add_assoc];ring
        have hsub:(1 - q)*∑ k ∈ range M,(k : ℝ)*q^k ≤ ∑ k ∈ range M,q^(k+1):=(by rw [hid];linarith [show (0 : ℝ) ≤ (M : ℝ)*q^M by positivity])
        have hg1:∑ k ∈ range M,q^(k+1) ≤ q / (1 - q):=by
          have h2:∑ k ∈ range M,q^(k+1)=q*∑ k ∈ range M,q^k:=(by simp_rw [pow_succ',← Finset.mul_sum]);rw [h2,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (((summable_geometric_of_lt_one Y85.le h106).sum_le_tsum (range M) (fun _ _=>pow_nonneg Y85.le _)).trans_eq (tsum_geometric_of_lt_one Y85.le h106))
            Y85.le
        have hmul:(1 - q)^2*∑ k ∈ range M,(k : ℝ)*q^k ≤ q:=by
          calc (1 - q)^2*∑ k ∈ range M,(k : ℝ)*q^k
              = (1 - q)*((1 - q)*∑ k ∈ range M,(k : ℝ)*q^k):=by ring
            _ ≤ (1 - q)*(q / (1 - q)):=mul_le_mul_of_nonneg_left (hsub.trans hg1) h1q.le
            _ = q:=mul_div_cancel₀ q h1q.ne'
        rw [le_div_iff₀' (pow_pos h1q 2)];exact hmul
      have hgeom:Summable (fun k : ℕ=>(M*r'^2 / r)*((k : ℝ)*q^k+q^k)):=(hkq_sum.add (summable_geometric_of_lt_one Y85.le h106)).mul_left (M*r'^2 / r)
      refine hgeom.of_nonneg_of_le (fun k=>by positivity) fun k=>?_
      have hk:=mul_le_mul_of_nonneg_left (h107 k) (by positivity:(0 : ℝ) ≤ (k : ℝ)+1);linarith [show ((k : ℝ)+1)*((M*r'^2 / r)*q^k)=(M*r'^2 / r)*((k : ℝ)*q^k+q^k) by ring]
    have hh_ana:AnalyticOnNhd ℂ h (ball (0 : ℂ) 1):=Y36.analyticOnNhd isOpen_ball;have h112:DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1):=hh_ana.deriv.differentiableOn
    have h113:∀ u ∈ ball (0 : ℂ) 1,HasSum (fun k : ℕ=>((k+2 : ℕ) : ℂ)*d k*u^(k+1)) (deriv h u):=by
      intro u hu;have hs0:=Complex.hasSum_taylorSeries_on_ball h112 hu
      have hs1:HasSum (fun k : ℕ=>((k+1 : ℕ) : ℂ)*c (k+1)*u^k) (deriv h u):=by
        refine hs0.congr_fun fun k=>?_;rw [sub_zero,smul_eq_mul,← iteratedDeriv_succ'];dsimp only [c];have hfac:(((k+1).factorial : ℕ) : ℂ)=((k+1 : ℕ) : ℂ)*(k.factorial : ℂ):=(by exact_mod_cast Nat.factorial_succ k);have h115:(k.factorial : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne';have hk1:((k+1 : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k);rw [hfac,mul_inv];field_simp [h115,hk1];ring
      have hs2:=(hasSum_nat_add_iff' 1).mpr hs1
      have h117:∑ i ∈ range 1,((i+1 : ℕ) : ℂ)*c (i+1)*u^i=0:=by simp [hc1]
      rw [h117,sub_zero] at hs2;refine hs2.congr_fun fun k=>?_;dsimp only [d]
    have Y56:∀ w : ℂ,1 < ‖w‖ → deriv ψ w=h w⁻¹ - w⁻¹*deriv h w⁻¹:=by
      intro w hw;have hw0:w ≠ 0:=norm_ne_zero_iff.mp (by linarith);have h119:w⁻¹ ∈ ball (0 : ℂ) 1:=(by rw [mem_ball_zero_iff,norm_inv];exact inv_lt_one_of_one_lt₀ hw);have h120:w⁻¹ ≠ 0:=inv_ne_zero hw0
      have hψ_eq : ψ =ᶠ[𝓝 w] fun v=>v*h v⁻¹:=by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hw] with v hv
        have hv0:v ≠ 0:=norm_ne_zero_iff.mp (by linarith);have h122:v⁻¹ ≠ 0:=inv_ne_zero hv0;simp only [h,if_neg h122,inv_inv,← mul_assoc,mul_inv_cancel₀ hv0,one_mul]
      have h123:HasDerivAt (fun v : ℂ=>h v⁻¹) (deriv h w⁻¹*(-((w^2)⁻¹))) w:=(Y36 w⁻¹ h119).differentiableAt (isOpen_ball.mem_nhds h119) |>.hasDerivAt.comp
          w (hasDerivAt_inv hw0)
      have hd_mul:HasDerivAt (fun v : ℂ=>v*h v⁻¹) (1*h w⁻¹+w*(deriv h w⁻¹*(-((w^2)⁻¹)))) w:=(hasDerivAt_id w).mul h123;rw [hψ_eq.deriv_eq,hd_mul.deriv];rw [one_mul];field_simp [hw0];ring
    let γ : ℝ → ℂ:=fun θ=>ψ (circleMap 0 r θ);let γ' : ℝ → ℂ:=fun θ=>deriv ψ (circleMap 0 r θ)*(circleMap 0 r θ*I)
    have h6:∀ θ : ℝ,circleMap 0 r θ ∈ {w : ℂ | 1 < ‖w‖}:=fun θ=>by
      change 1 < ‖circleMap 0 r θ‖;rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact hr
    have Y11:∀ θ : ℝ,HasDerivAt γ (γ' θ) θ:=fun θ=>((hψ (circleMap 0 r θ) (h6 θ)).differentiableAt.hasDerivAt).comp θ (hasDerivAt_circleMap 0 r θ)
    let e : ℤ → ℝ → ℂ:=fun m θ=>Complex.exp ((m : ℤ)*(θ : ℂ)*I)
    have h124:∀ m θ,‖e m θ‖=1:=fun m θ=>by
      dsimp only [e];have heq:((m : ℤ) : ℂ)*(θ : ℂ)*I=(((m : ℝ)*θ : ℝ) : ℂ)*I:=(by push_cast;ring);rw [heq,norm_exp_ofReal_mul_I]
    have h125:∀ m₁ m₂ θ,e m₁ θ*e m₂ θ=e (m₁+m₂) θ:=fun m₁ m₂ θ=>by
      dsimp only [e];rw [← Complex.exp_add];congr 1;push_cast;ring
    have h126:∀ m θ,star (e m θ)=e (-m) θ:=fun m θ=>by
      dsimp only [e];have heq:((m : ℤ) : ℂ)*(θ : ℂ)*I=(((m : ℝ)*θ : ℝ) : ℂ)*I:=(by push_cast;ring);rw [heq,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I];congr 1;push_cast;ring
    have h127:∀ k : ℕ,∀ θ : ℝ,(Complex.exp (-(θ : ℂ)*I))^(k+1)=e (-(k+1 : ℤ)) θ:=fun k θ=>by
        dsimp only [e];rw [← Complex.exp_nat_mul];apply congrArg Complex.exp;push_cast;ring
    have hγ_series:∀ θ : ℝ,HasSum (fun k : ℕ=>a k*e (-(k+1 : ℤ)) θ) (γ θ - (r : ℂ)*e 1 θ):=by
      intro θ;let u:=(circleMap 0 r θ)⁻¹;have h128:u ∈ ball (0 : ℂ) 1:=(by rw [mem_ball_zero_iff,norm_inv,circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact Y72)
      have hu0:u ≠ 0:=inv_ne_zero (norm_ne_zero_iff.mp (by
        rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact hrp.ne'))
      have hs:=(hasSum_nat_add_iff' 2).mpr (h100 u h128);simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hc0,hc1,pow_zero,mul_one,zero_mul,add_zero] at hs
      have hhu:h u=u*γ θ:=by simp [h,u,hu0,γ,inv_inv]
      rw [hhu] at hs;have hs_mul:=hs.mul_left u⁻¹;have h130:circleMap 0 r θ=(r : ℂ)*e 1 θ:=(by simp [circleMap_zero,e]);have h131:u=(r⁻¹ : ℂ)*Complex.exp (-(θ : ℂ)*I):=(by simp [u,circleMap_zero,mul_inv,← Complex.exp_neg,Complex.ofReal_inv];try ring);have h22:u⁻¹*(u*γ θ - 1)=γ θ - (r : ℂ)*e 1 θ:=(by rw [mul_sub,← mul_assoc,inv_mul_cancel₀ hu0,one_mul,mul_one,show u⁻¹=circleMap 0 r θ from inv_inv _,h130]);rw [h22] at hs_mul;refine hs_mul.congr_fun fun k=>?_;dsimp only [a,d];have h132:u^(k+1)=(r⁻¹ : ℂ)^(k+1)*e (-(k+1 : ℤ)) θ:=(by rw [h131,mul_pow,h127]);have h133:u⁻¹*(c (k+2)*u^(k+2))=c (k+2)*u^(k+1):=(by rw [pow_succ'];field_simp [hu0];try ring);rw [h133,h132];ring
    have hγ'_series:∀ θ : ℝ,HasSum (fun k : ℕ=> -(((k+1 : ℕ) : ℂ)*a k*e (-(k+1 : ℤ)) θ)) ((-I)*γ' θ - (r : ℂ)*e 1 θ):=by
      intro θ;let u:=(circleMap 0 r θ)⁻¹;have h128:u ∈ ball (0 : ℂ) 1:=(by rw [mem_ball_zero_iff,norm_inv,circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact Y72)
      have hu0:u ≠ 0:=inv_ne_zero (norm_ne_zero_iff.mp (by
        rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact hrp.ne'))
      have hs1:=(hasSum_nat_add_iff' 2).mpr (h100 u h128);simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hc0,hc1,pow_zero,mul_one,zero_mul,add_zero] at hs1;have hs1_mul:=hs1.mul_left u⁻¹;have hs2:=h113 u h128;have hdiff:=hs1_mul.sub hs2;have h130:circleMap 0 r θ=(r : ℂ)*e 1 θ:=(by simp [circleMap_zero,e])
      have h131:u=(r⁻¹ : ℂ)*Complex.exp (-(θ : ℂ)*I):=(by simp [u,circleMap_zero,mul_inv,← Complex.exp_neg,Complex.ofReal_inv];try ring)
      have h134:u⁻¹*(h u - 1) - deriv h u=(-I)*γ' θ - (r : ℂ)*e 1 θ:=by
        have h1:u⁻¹=circleMap 0 r θ:=inv_inv _
        have h2:=Y56 (circleMap 0 r θ) (h6 θ)
        have h3:γ' θ=(h u - u*deriv h u)*(u⁻¹*I):=by dsimp only [γ'];rw [h2];dsimp only [u];rw [inv_inv]
        rw [h3,← h130,← h1]
        have hI:(-I)*I=1:=by simp
        calc u⁻¹*(h u - 1) - deriv h u
            = (h u - u*deriv h u)*u⁻¹ - u⁻¹:=by field_simp [hu0];ring
          _ = (-I)*((h u - u*deriv h u)*(u⁻¹*I)) - u⁻¹:=by
              rw [show (-I)*((h u - u*deriv h u)*(u⁻¹*I))=((-I)*I)*((h u - u*deriv h u)*u⁻¹) by ring,hI,one_mul]
      rw [h134] at hdiff;refine hdiff.congr_fun fun k=>?_;have h132:u^(k+1)=(r⁻¹ : ℂ)^(k+1)*e (-(k+1 : ℤ)) θ:=(by rw [h131,mul_pow,h127])
      have h133:u⁻¹*(d k*u^(k+2)) - ((k+2 : ℕ) : ℂ)*d k*u^(k+1)=-(((k+1 : ℕ) : ℂ)*d k*u^(k+1)):=by
        rw [show u^(k+2)=u*u^(k+1) from pow_succ' u (k+1)]
        have:u⁻¹*(d k*(u*u^(k+1)))=d k*u^(k+1):=by field_simp [hu0]
        rw [this];push_cast;ring
      rw [h133,h132];dsimp only [a];ring
    let γN : ℕ → ℝ → ℂ:=fun N θ =>
      (r : ℂ)*e 1 θ+∑ k ∈ range (N+1),a k*e (-(k+1 : ℤ)) θ
    let wN : ℕ → ℝ → ℂ:=fun N θ =>
      (r : ℂ)*e 1 θ+∑ k ∈ range (N+1),(-(((k+1 : ℕ) : ℂ)*a k))*e (-(k+1 : ℤ)) θ
    let T₁ : ℝ:=∑' k : ℕ,‖a k‖;let T₂ : ℝ:=∑' k : ℕ,‖-(((k+1 : ℕ) : ℂ)*a k)‖;let S₁ : ℕ → ℝ:=fun N=>∑ k ∈ range (N+1),‖a k‖;let S₂ : ℕ → ℝ:=fun N=>∑ k ∈ range (N+1),‖-(((k+1 : ℕ) : ℂ)*a k)‖;have Y35:Summable (fun k : ℕ=>‖-(((k+1 : ℕ) : ℂ)*a k)‖):=(by refine hka_sum.congr fun k=>?_;rw [norm_neg,norm_mul (((k+1 : ℕ) : ℂ)) (a k),Complex.norm_natCast,Nat.cast_add,Nat.cast_one])
    obtain ⟨hγN_bd,hγN_norm,_⟩:=D123 r hrp.le e h124 a ha_sum γ hγ_series
    obtain ⟨h183,_,hγ'_norm⟩:=D123 r hrp.le e h124
      (fun k=> -(((k+1 : ℕ) : ℂ)*a k)) Y35 (fun θ=>(-I)*γ' θ)
      (fun θ=>(hγ'_series θ).congr_fun fun k=>by ring)
    have h135:∀ N : ℕ,∫ θ in (0 : ℝ)..(2*Real.pi),(star (γN N θ)*wN N θ).re=2*Real.pi*(r^2 - ∑ k ∈ range (N+1),((k : ℝ)+1)*‖a k‖^2):=by
      intro N
      have h136:∀ θ : ℝ,star (γN N θ)*wN N θ=((r^2 : ℝ) : ℂ)
          - ∑ k ∈ range (N+1),((k+1 : ℕ) : ℂ)*(r : ℂ)*a k*e (-(k+2 : ℤ)) θ
          + ∑ j ∈ range (N+1),(r : ℂ)*star (a j)*e (j+2 : ℤ) θ
          - ∑ j ∈ range (N+1),∑ k ∈ range (N+1),((k+1 : ℕ) : ℂ)*(star (a j)*a k)*e ((j : ℤ) - (k : ℤ)) θ:=by
        intro θ;dsimp only [γN,wN];simp only [neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg];rw [star_add,star_mul,h126,star_sum];simp only [star_mul,h126,neg_neg];rw [Complex.star_def,Complex.conj_ofReal]
        have h1:(r : ℂ)*e (-1) θ*((r : ℂ)*e 1 θ)=((r^2 : ℝ) : ℂ):=by
          have he0:e (-1) θ*e 1 θ=1:=(by rw [h125,neg_add_cancel];simp [e])
          calc (r : ℂ)*e (-1) θ*((r : ℂ)*e 1 θ)
              = (r : ℂ)^2*(e (-1) θ*e 1 θ):=by ring
            _ = ((r^2 : ℝ) : ℂ):=by rw [he0,mul_one];push_cast;ring
        have key:∀ A B C D : ℂ,(A+B)*(C-D)=A*C - A*D + B*C - B*D:=fun _ _ _ _=>by ring
        have h2:(e (-1) θ*(r : ℂ))*∑ k ∈ range (N+1),((k+1 : ℕ) : ℂ)*a k*e (-(k+1 : ℤ)) θ=∑ k ∈ range (N+1),((k+1 : ℕ) : ℂ)*(r : ℂ)*a k*e (-(k+2 : ℤ)) θ:=(by rw [Finset.mul_sum];refine sum_congr rfl fun k _=>?_;rw [show e (-1) θ*(r : ℂ)*(((k+1 : ℕ) : ℂ)*a k*e (-(k+1 : ℤ)) θ)=((k+1 : ℕ) : ℂ)*(r : ℂ)*a k*(e (-1) θ*e (-(k+1 : ℤ)) θ) by ring,h125];congr 2 <;> ring)
        have h3:(∑ j ∈ range (N+1),e ((j : ℤ)+1) θ*(starRingEnd ℂ) (a j))*((r : ℂ)*e 1 θ)=∑ j ∈ range (N+1),(r : ℂ)*(starRingEnd ℂ) (a j)*e ((j : ℤ)+2) θ:=(by rw [Finset.sum_mul];refine sum_congr rfl fun j _=>?_;rw [show e ((j : ℤ)+1) θ*(starRingEnd ℂ) (a j)*((r : ℂ)*e 1 θ)=(r : ℂ)*(starRingEnd ℂ) (a j)*(e ((j : ℤ)+1) θ*e 1 θ) by ring,h125];congr 2 <;> ring)
        have h4:(∑ j ∈ range (N+1),e ((j : ℤ)+1) θ*(starRingEnd ℂ) (a j))*∑ k ∈ range (N+1),((k+1 : ℕ) : ℂ)*a k*e (-(k+1 : ℤ)) θ=∑ j ∈ range (N+1),∑ k ∈ range (N+1),((k+1 : ℕ) : ℂ)*((starRingEnd ℂ) (a j)*a k)*e ((j : ℤ) - (k : ℤ)) θ:=(by rw [Finset.sum_mul];refine sum_congr rfl fun j _=>?_;rw [Finset.mul_sum];refine sum_congr rfl fun k _=>?_;rw [show e ((j : ℤ)+1) θ*(starRingEnd ℂ) (a j)*(((k+1 : ℕ) : ℂ)*a k*e (-(k+1 : ℤ)) θ)=((k+1 : ℕ) : ℂ)*((starRingEnd ℂ) (a j)*a k)*(e ((j : ℤ)+1) θ*e (-(k+1 : ℤ)) θ) by ring,h125];congr 2 <;> ring)
        rw [key,show e (-1) θ*(r : ℂ)*((r : ℂ)*e 1 θ)=((r^2 : ℝ) : ℂ) by rw [← h1];ring,h2,h3,h4]
      have h138:∀ m : ℤ,∀ c₀ : ℂ,∫ θ in (0 : ℝ)..(2*Real.pi),(c₀*e m θ).re=if m=0 then 2*Real.pi*c₀.re else 0:=by
        intro m c₀
        by_cases hm0:m=0
        · subst hm0;simp only [↓reduceIte,e,Int.cast_zero,zero_mul,Complex.exp_zero,mul_one,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        · simp only [if_neg hm0]
          have Y19:Continuous (fun θ : ℝ=>c₀*e m θ):=continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
          have h0:∫ θ in (0 : ℝ)..(2*Real.pi),c₀*e m θ=0:=(by rw [intervalIntegral.integral_const_mul,show (fun θ : ℝ=>e m θ)=(fun θ : ℝ=>Complex.exp ((m : ℂ)*(θ : ℂ)*I)) from rfl,D126 m,if_neg hm0,mul_zero]);have hre:=Complex.reCLM.intervalIntegral_comp_comm (Y19.intervalIntegrable (μ:=volume) 0 (2*Real.pi));simpa [Complex.reCLM_apply,h0] using hre
      have h140:∀ m : ℤ,∀ c₀ : ℂ,Continuous (fun θ : ℝ=>(c₀*e m θ).re):=fun m c₀ =>
        Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
      have h141:∀ θ : ℝ,(star (γN N θ)*wN N θ).re=r^2
          - ∑ k ∈ range (N+1),(((k+1 : ℕ) : ℂ)*(r : ℂ)*a k*e (-(k+2 : ℤ)) θ).re
          + ∑ j ∈ range (N+1),((r : ℂ)*star (a j)*e (j+2 : ℤ) θ).re
          - ∑ j ∈ range (N+1),∑ k ∈ range (N+1),(((k+1 : ℕ) : ℂ)*(star (a j)*a k)*e ((j : ℤ) - (k : ℤ)) θ).re:=by
        intro θ;rw [h136 θ];simp only [Complex.sub_re,Complex.add_re,ofReal_re,Complex.re_sum]
      simp_rw [h141];have hint1:IntervalIntegrable (fun _ : ℝ=>r^2) volume 0 (2*Real.pi):=continuous_const.intervalIntegrable _ _;have h142:IntervalIntegrable (fun θ : ℝ=>∑ k ∈ range (N+1),(((k+1 : ℕ) : ℂ)*(r : ℂ)*a k*e (-(k+2 : ℤ)) θ).re) volume 0 (2*Real.pi):=(continuous_finset_sum _ fun k _=>h140 _ _).intervalIntegrable _ _;have h143:IntervalIntegrable (fun θ : ℝ=>∑ j ∈ range (N+1),((r : ℂ)*star (a j)*e (j+2 : ℤ) θ).re) volume 0 (2*Real.pi):=(continuous_finset_sum _ fun j _=>h140 _ _).intervalIntegrable _ _
      have h144:IntervalIntegrable (fun θ : ℝ=>∑ j ∈ range (N+1),∑ k ∈ range (N+1),(((k+1 : ℕ) : ℂ)*(star (a j)*a k)*e ((j : ℤ) - (k : ℤ)) θ).re)
          volume 0 (2*Real.pi) :=
        (continuous_finset_sum _ fun j _=>continuous_finset_sum _ fun k _ =>
          h140 _ _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub ((hint1.sub h142).add h143) h144,intervalIntegral.integral_add (hint1.sub h142) h143,intervalIntegral.integral_sub hint1 h142,intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_finset_sum (fun k _=>(h140 _ _).intervalIntegrable _ _),intervalIntegral.integral_finset_sum (fun j _=>(h140 _ _).intervalIntegrable _ _),intervalIntegral.integral_finset_sum (fun j _ =>
          (continuous_finset_sum _ fun k _=>h140 _ _).intervalIntegrable _ _)]
      have hz2:∑ k ∈ range (N+1),∫ θ in (0 : ℝ)..(2*Real.pi),(((k+1 : ℕ) : ℂ)*(r : ℂ)*a k*e (-(k+2 : ℤ)) θ).re=0:=Finset.sum_eq_zero fun k _=>by
          rw [h138 (-(k+2 : ℤ)) _,if_neg (by omega)]
      have hz3:∑ j ∈ range (N+1),∫ θ in (0 : ℝ)..(2*Real.pi),((r : ℂ)*star (a j)*e (j+2 : ℤ) θ).re=0:=Finset.sum_eq_zero fun j _=>by
          rw [h138 (j+2 : ℤ) _,if_neg (by omega)]
      have hz4:∑ j ∈ range (N+1),∫ θ in (0 : ℝ)..(2*Real.pi),∑ k ∈ range (N+1),(((k+1 : ℕ) : ℂ)*(star (a j)*a k)*e ((j : ℤ) - (k : ℤ)) θ).re=2*Real.pi*∑ k ∈ range (N+1),((k : ℝ)+1)*‖a k‖^2:=by
        have h148:∀ j ∈ range (N+1),∫ θ in (0 : ℝ)..(2*Real.pi),∑ k ∈ range (N+1),(((k+1 : ℕ) : ℂ)*(star (a j)*a k)*e ((j : ℤ) - (k : ℤ)) θ).re=2*Real.pi*(((j : ℝ)+1)*‖a j‖^2):=by
          intro j hj;rw [intervalIntegral.integral_finset_sum (fun k _=>(h140 _ _).intervalIntegrable _ _)]
          rw [Finset.sum_eq_single j (fun k _ hkj=>by
              rw [h138 ((j : ℤ) - (k : ℤ)) _,if_neg (sub_ne_zero.mpr (by omega))])
            (fun hjn=>(hjn hj).elim)]
          rw [h138 ((j : ℤ) - (j : ℤ)) _,if_pos (sub_self _)]
          have h149:(((j+1 : ℕ) : ℂ)*(star (a j)*a j)).re=((j : ℝ)+1)*‖a j‖^2:=by
            have hsa:star (a j)*a j=((‖a j‖^2 : ℝ) : ℂ):=(by rw [Complex.star_def,mul_comm,Complex.mul_conj',Complex.ofReal_pow]);rw [hsa,← Complex.ofReal_natCast,← Complex.ofReal_mul,ofReal_re];push_cast;ring
          rw [h149]
        rw [sum_congr rfl h148,← Finset.mul_sum]
      rw [hz2,hz3,hz4];ring
    have h151:∀ θ : ℝ,(star (γ θ)*γ' θ).im=(star (γ θ)*((-I)*γ' θ)).re:=fun θ=>by
      have hmul:star (γ θ)*γ' θ=I*(star (γ θ)*((-I)*γ' θ)):=by
        calc star (γ θ)*γ' θ=(I*(-I))*(star (γ θ)*γ' θ):=by simp
          _ = I*(star (γ θ)*((-I)*γ' θ)):=by ring
      rw [hmul,mul_im];simp
    have h152:Tendsto (fun N : ℕ=>∫ θ in (0 : ℝ)..(2*Real.pi),(star (γN N θ)*wN N θ).re)
        atTop (𝓝 (∫ θ in (0 : ℝ)..(2*Real.pi),(star (γ θ)*γ' θ).im)):=by
      simp_rw [h151];let ε : ℕ → ℝ:=fun N=>(T₁ - S₁ N)*(r+T₂)+(r+T₁)*(T₂ - S₂ N)
      have hε_lim:Tendsto ε atTop (𝓝 0):=by
        have ht1:Tendsto S₁ atTop (𝓝 T₁):=ha_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1);have ht2:Tendsto S₂ atTop (𝓝 T₂):=Y35.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have h0:Tendsto (fun N : ℕ=>(T₁ - S₁ N)*(r+T₂)+(r+T₁)*(T₂ - S₂ N)) atTop (𝓝 ((T₁ - T₁)*(r+T₂)+(r+T₁)*(T₂ - T₂))):=((tendsto_const_nhds.sub ht1).mul tendsto_const_nhds).add
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub ht2))
        simpa [ε,sub_self,zero_mul,mul_zero,add_zero] using h0
      have Y1:Continuous γ:=continuous_iff_continuousAt.mpr fun θ=>(Y11 θ).continuousAt;have Y16:Continuous γ':=continuous_iff_continuousAt.mpr fun θ=>by dsimp only [γ'];exact ((hψ _ (h6 θ)).deriv.continuousAt.comp (hasDerivAt_circleMap 0 r θ).continuousAt).mul ((hasDerivAt_circleMap 0 r θ).continuousAt.mul continuousAt_const)
      have h155:IntervalIntegrable (fun θ=>(star (γ θ)*((-I)*γ' θ)).re)
          volume 0 (2*Real.pi) :=
        (Complex.continuous_re.comp ((continuous_star.comp Y1).mul
          (continuous_const.mul Y16))).intervalIntegrable _ _
      have h156:∀ N,IntervalIntegrable (fun θ=>(star (γN N θ)*wN N θ).re)
          volume 0 (2*Real.pi):=fun N=>by
        refine (Complex.continuous_re.comp ((continuous_star.comp ?_).mul ?_)).intervalIntegrable _ _
        · exact (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).add
            (continuous_finset_sum _ fun k _=>continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
        · exact (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).add
            (continuous_finset_sum _ fun k _=>continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
      rw [Metric.tendsto_atTop];intro δ hδ
      have Y15:0 < δ / (2*Real.pi):=by positivity
      obtain ⟨N₀,hN₀⟩:=Metric.tendsto_atTop.mp hε_lim (δ / (2*Real.pi)) Y15;refine ⟨N₀,fun N hN=>?_⟩
      have hε_nn:0 ≤ ε N:=by
        have hS1:S₁ N ≤ T₁:=ha_sum.sum_le_tsum _ (fun _ _=>norm_nonneg _)
        have hS2:S₂ N ≤ T₂:=Y35.sum_le_tsum _ (fun _ _=>by positivity)
        have hT1:0 ≤ T₁:=tsum_nonneg fun _=>norm_nonneg _
        have hT2:0 ≤ T₂:=tsum_nonneg fun _=>by positivity
        dsimp [ε];nlinarith
      have hε_lt : ε N < δ / (2*Real.pi):=by
        have:=hN₀ N hN
        rwa [Real.dist_eq,sub_zero,abs_of_nonneg hε_nn] at this
      have hpt:∀ θ ∈ Icc (0 : ℝ) (2*Real.pi),‖(star (γ θ)*((-I)*γ' θ)).re - (star (γN N θ)*wN N θ).re‖ ≤ ε N:=by
        intro θ _;rw [norm_eq_abs,← Complex.sub_re]
        calc |(star (γ θ)*((-I)*γ' θ) - star (γN N θ)*wN N θ).re|
            ≤ ‖star (γ θ)*((-I)*γ' θ) - star (γN N θ)*wN N θ‖:=Complex.abs_re_le_norm _
          _ = ‖(star (γ θ) - star (γN N θ))*((-I)*γ' θ) +
                star (γN N θ)*((-I)*γ' θ - wN N θ)‖:=by congr 1;ring
          _ ≤ ‖(star (γ θ) - star (γN N θ))*((-I)*γ' θ)‖ +
                ‖star (γN N θ)*((-I)*γ' θ - wN N θ)‖:=norm_add_le _ _
          _ = ‖γ θ - γN N θ‖*‖(-I)*γ' θ‖+‖γN N θ‖*‖(-I)*γ' θ - wN N θ‖:=by
              rw [norm_mul (star (γ θ) - star (γN N θ)),norm_mul (star (γN N θ)),← star_sub,norm_star,norm_star]
          _ ≤ (T₁ - S₁ N)*(r+T₂)+(r+T₁)*(T₂ - S₂ N):=
              add_le_add
                (mul_le_mul (hγN_bd N θ) (hγ'_norm θ) (norm_nonneg _) ((norm_nonneg _).trans (hγN_bd N θ)))
                (mul_le_mul (hγN_norm N θ) (h183 N θ) (norm_nonneg _) ((norm_nonneg _).trans (hγN_norm N θ)))
      rw [dist_comm,Real.dist_eq,← intervalIntegral.integral_sub (h155) (h156 N)]
      have h162:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0 : ℝ)) (b:=2*Real.pi)
        fun θ hθ=>hpt θ (by
          rw [uIoc_of_le (by positivity:(0 : ℝ) ≤ 2*Real.pi)] at hθ
          exact ⟨hθ.1.le,hθ.2⟩)
      rw [norm_eq_abs] at h162
      calc |∫ θ in (0 : ℝ)..(2*Real.pi),
              ((star (γ θ)*((-I)*γ' θ)).re - (star (γN N θ)*wN N θ).re)|
          ≤ ε N*|2*Real.pi - 0| :=h162
        _ = ε N*(2*Real.pi):=by rw [sub_zero,abs_of_pos (by positivity)]
        _ < (δ / (2*Real.pi))*(2*Real.pi):=mul_lt_mul_of_pos_right hε_lt (by positivity)
        _ = δ:=div_mul_cancel₀ δ (by positivity)
    have h163:∀ N : ℕ,∫ θ in (0 : ℝ)..(2*Real.pi),(star (γN N θ)*wN N θ).re ≤ 2*Real.pi*(r^2 - ‖a 0‖^2):=fun N=>by
      rw [h135 N]
      have h164:‖a 0‖^2 ≤ ∑ k ∈ range (N+1),((k : ℝ)+1)*‖a k‖^2:=by
        have h0:(((0 : ℕ) : ℝ)+1)*‖a 0‖^2 ≤ ∑ k ∈ range (N+1),((k : ℝ)+1)*‖a k‖^2:=Finset.single_le_sum (f:=fun k : ℕ=>((k : ℝ)+1)*‖a k‖^2) (fun k _=>by positivity) (mem_range.mpr (Nat.zero_lt_succ N))
        simpa using h0
      have h2pi:(0 : ℝ) ≤ 2*Real.pi:=by positivity
      nlinarith
    have h166:0 ≤ 2*Real.pi*(r^2 - ‖a 0‖^2):=(h84 r hr).trans (le_of_tendsto h152 (Eventually.of_forall h163))
    have hsq:‖a 0‖^2 ≤ r^2:=by
      have h2pi:0 < 2*Real.pi:=by positivity
      nlinarith
    have h167:‖a 0‖=‖c 2‖*r⁻¹:=(by dsimp only [a,d];rw [zero_add,pow_one,norm_mul,norm_inv,norm_real,norm_of_nonneg hrp.le]);have h168:‖c 2‖*r⁻¹ ≤ r:=(by rw [← h167];exact abs_le_of_sq_le_sq' hsq hrp.le |>.2)
    calc ‖c 2‖*r⁻¹^2=(‖c 2‖*r⁻¹)*r⁻¹:=by ring
      _ ≤ r*1:=mul_le_mul h168 Y72.le (by positivity) hrp.le
      _ = r:=mul_one r
  have hlim_r:Tendsto (fun m : ℕ=>(1 : ℝ)+1 / ((m : ℝ)+1)) atTop (𝓝 1):=D121 1
  have h169:‖c 2‖ ≤ 1:=by
    refine le_of_tendsto_of_tendsto (f:=fun m : ℕ=>‖c 2‖*((1 : ℝ)+1 / ((m : ℝ)+1))⁻¹^2) (g:=fun m : ℕ=>(1 : ℝ)+1 / ((m : ℝ)+1)) ?_ hlim_r ?_
    · have hinv:=(hlim_r.inv₀ one_ne_zero).pow 2;simpa using hinv.const_mul ‖c 2‖
    · refine Eventually.of_forall fun m=>h101 _ (by linarith [show (0 : ℝ) < 1 / ((m : ℝ)+1) by positivity])
  simpa [hc2] using h169
lemma D130 {P : ℂ[X]} {m : ℕ} (hm:1 ≤ m) (hP:P.Monic) (hdP:P.natDegree=m) (Y54:P.coeff (m - 1)=0) (hcrit:∀ z : ℂ,P.derivative.IsRoot z → ‖P.eval z‖ ≤ 1)
    {z₀ : ℂ} (hz₀:‖P.eval z₀‖ ≤ 1) :
    ‖z₀‖ ≤ 2:=by
  classical
  let q2 : ℂ[X]:=X^2+C z₀
  have h4:q2.natDegree=2:=by
    dsimp [q2];rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X_pow 2,natDegree_C];norm_num
  have h5:q2.Monic:=(by dsimp [q2];rw [Polynomial.Monic,leadingCoeff,h4,coeff_add,coeff_X_pow,if_pos rfl,coeff_C,if_neg (by norm_num),add_zero])
  let Q : ℂ[X]:=P.comp q2;have h6:Q.Monic:=hP.comp h5 (by rw [h4];norm_num)
  have h7:Q.natDegree=2*m:=(by rw [natDegree_comp,hdP,h4,mul_comm])
  have h8:∀ x : ℂ,Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1:=by
    intro x hx;rw [Polynomial.IsRoot,derivative_comp,eval_mul,eval_comp] at hx;have h9:q2.derivative=2*X:=(by simp [q2,derivative_add,derivative_X_pow,derivative_C];ring);rw [h9,eval_mul,eval_ofNat,eval_X] at hx
    rcases mul_eq_zero.mp hx with hx2 | hxP
    · have hx0:x=0:=(mul_eq_zero.mp hx2).resolve_left (by norm_num)
      subst hx0
      have hq0:q2.eval 0=z₀:=by simp [q2]
      have:Q.eval 0=P.eval z₀:=by rw [eval_comp,hq0]
      rw [this];exact hz₀
    · have:Q.eval x=P.eval (q2.eval x):=eval_comp;rw [this];exact hcrit (q2.eval x) hxP
  have h13:Q.coeff (2*m - 1)=0:=by
    have h14:∀ (R : ℂ[X]) (k : ℕ),(R.comp q2).coeff (2*k+1)=0:=by
      intro R k
      induction R using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂=>simp [add_comp,coeff_add,hp₁,hp₂]
      | monomial d a =>
        simp only [monomial_comp,coeff_C_mul]
        have h15:∀ d j : ℕ,(q2^d).coeff (2*j+1)=0:=by
          intro d
          induction d with
          | zero=>intro j;simp [coeff_one]
          | succ d ihd =>
            intro j;rw [pow_succ,coeff_mul];refine Finset.sum_eq_zero fun ab hab=>?_;have hab':=Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            have h17:∀ i : ℕ,q2.coeff (2*i+1)=0:=fun i=>by
              dsimp [q2];rw [coeff_add,coeff_X_pow,if_neg (by omega),coeff_C,if_neg (by omega),add_zero]
            rcases Nat.even_or_odd ab.2 with ⟨r,hr⟩ | ⟨r,hr⟩
            · have h18:∃ l,ab.1=2*l+1:=⟨(ab.1 - 1) / 2,by omega⟩
              rcases h18 with ⟨l,hl⟩
              rw [hl,ihd l,zero_mul]
            · have h19:ab.2=2*r+1:=hr;rw [h19,h17 r,mul_zero]
        rw [h15 d k,mul_zero]
    rw [show 2*m - 1=2*(m - 1)+1 by omega];exact h14 P (m - 1)
  obtain ⟨φ,G_P,hφ,hbP,heP,hG_P,h54,hG_P',h55⟩:=EP.D82 hm hP hdP Y54 (fun z hz=>hcrit z hz)
  obtain ⟨ψ,G_Q,hψ,hbQ,heQ,hG_Q,h58,hG_Q',hinfQ⟩:=EP.D82 (by omega:1 ≤ 2*m) h6 h7 h13
      (fun z hz=>h8 z hz)
  have h20:∀ (k : ℕ) (a b : ℂ),a^k - b^k=(a - b)*∑ i ∈ range k,a^i*b^(k - 1 - i):=by
    intro k a b
    induction k with
    | zero=>simp
    | succ k ih =>
      rw [Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
      have hre:a^(k+1) - b^(k+1)=(a^k - b^k)*b+(a - b)*a^k:=by ring
      rw [hre,ih]
      calc (a - b)*(∑ i ∈ range k,a^i*b^(k - 1 - i))*b+(a - b)*a^k
          = (a - b)*(∑ i ∈ range k,a^i*b^(k - 1 - i)*b+a^k):=by rw [mul_assoc (a - b),Finset.sum_mul];ring
        _ = (a - b)*(∑ i ∈ range k,a^i*b^(k - i)+a^k):=by
            congr 2;refine sum_congr rfl fun i hi=>?_;have hi':=mem_range.mp hi;rw [mul_assoc,← pow_succ,show k - 1 - i + 1=k - i by omega]
  have hasymp:∀ᶠ w : ℂ in Bornology.cobounded ℂ,ψ w^2+z₀=φ (w^2):=by
    have hcob_sq:Tendsto (fun w : ℂ=>w^2) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ):=(by rw [← tendsto_norm_atTop_iff_cobounded];simpa [norm_pow,Function.comp_def] using (tendsto_pow_atTop (by norm_num:2 ≠ 0)).comp (tendsto_norm_cobounded_atTop (E:=ℂ)));have h22:=hcob_sq.eventually h55
    have h23:∀ᶠ w : ℂ in Bornology.cobounded ℂ,(1 : ℝ) < ‖w‖:=by
      rw [hasBasis_cobounded_norm.eventually_iff]
      exact ⟨2,trivial,fun w hw=>by dsimp at hw;linarith⟩
    have hinv_0:Tendsto (fun w : ℂ=>w⁻¹) (Bornology.cobounded ℂ) (𝓝 0):=tendsto_inv₀_cobounded;have h24:Tendsto (fun w : ℂ=>w⁻¹^2) (Bornology.cobounded ℂ) (𝓝 0):=(by simpa using hinv_0.pow 2)
    have h25:Tendsto (fun w : ℂ=>G_P (w⁻¹^2)) (Bornology.cobounded ℂ) (𝓝 1):=(by rw [← h54];exact hG_P.continuousAt.tendsto.comp h24)
    have h26:Tendsto (fun w : ℂ=>(G_Q w⁻¹)^2+z₀*w⁻¹^2) (Bornology.cobounded ℂ) (𝓝 1):=by
      have h1:Tendsto (fun w : ℂ=>(G_Q w⁻¹)^2) (Bornology.cobounded ℂ) (𝓝 1):=(by simpa [h58] using (hG_Q.continuousAt.tendsto.comp hinv_0).pow 2);have h2:Tendsto (fun w : ℂ=>z₀*w⁻¹^2) (Bornology.cobounded ℂ) (𝓝 0):=(by simpa using tendsto_const_nhds.mul h24);simpa using h1.add h2
    let f1 : ℂ → ℂ:=fun w=>ψ w^2+z₀;let f2 : ℂ → ℂ:=fun w=>φ (w^2)
    let h27 : ℂ → ℂ:=fun w =>
      ∑ i ∈ range m,f1 w^i*f2 w^(m - 1 - i) +
      ∑ k ∈ range m,P.coeff k*∑ i ∈ range k,f1 w^i*f2 w^(k - 1 - i)
    have hC_lim:Tendsto (fun w : ℂ=>h27 w*w⁻¹^(2*(m - 1))) (Bornology.cobounded ℂ) (𝓝 (m : ℂ)):=by
      have hratio1:∀ᶠ w in Bornology.cobounded ℂ,f1 w*w⁻¹^2=(G_Q w⁻¹)^2+z₀*w⁻¹^2:=by
        filter_upwards [hinfQ,h23] with w hw hw1
        have hw0:w ≠ 0:=norm_ne_zero_iff.mp (by linarith);dsimp [f1];rw [hw];field_simp [hw0]
      have hratio2:∀ᶠ w in Bornology.cobounded ℂ,f2 w*w⁻¹^2=G_P (w⁻¹^2):=by
        filter_upwards [h22,h23] with w hw hw1
        have hw0:w ≠ 0:=norm_ne_zero_iff.mp (by linarith);dsimp [f2];rw [hw,inv_pow];field_simp [hw0]
      have hC_eq:∀ᶠ w in Bornology.cobounded ℂ,h27 w*w⁻¹^(2*(m - 1))=∑ i ∈ range m,(f1 w*w⁻¹^2)^i*(f2 w*w⁻¹^2)^(m - 1 - i)+∑ k ∈ range m,P.coeff k*w⁻¹^(2*(m - k))*∑ i ∈ range k,(f1 w*w⁻¹^2)^i*(f2 w*w⁻¹^2)^(k - 1 - i):=by
        filter_upwards [h23] with w hw1
        have hw0:w ≠ 0:=norm_ne_zero_iff.mp (by linarith);dsimp [h27];rw [add_mul,Finset.sum_mul,Finset.sum_mul];congr 1
        · refine sum_congr rfl fun i hi=>?_
          have hi':=mem_range.mp hi;rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
          have h28:2*i+2*(m - 1 - i)=2*(m - 1):=by omega
          calc f1 w^i*f2 w^(m - 1 - i)*w⁻¹^(2*(m - 1))
              = f1 w^i*f2 w^(m - 1 - i)*(w⁻¹^(2*i)*w⁻¹^(2*(m - 1 - i))):=by rw [← pow_add,h28]
            _ = (f1 w^i*w⁻¹^(2*i))*(f2 w^(m - 1 - i)*w⁻¹^(2*(m - 1 - i))):=by ring
        · refine sum_congr rfl fun k hk=>?_
          have hk':=mem_range.mp hk
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp
          · rw [mul_assoc,Finset.sum_mul,Finset.mul_sum];rw [Finset.mul_sum]
            refine sum_congr rfl fun i hi=>?_;have hi':=mem_range.mp hi;rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
            have h28:2*(m - k)+(2*i+2*(k - 1 - i))=2*(m - 1):=by omega
            rw [← h28,pow_add,pow_add];ring
      refine Tendsto.congr' (EventuallyEq.symm hC_eq) ?_;have hr1:Tendsto (fun w=>f1 w*w⁻¹^2) (Bornology.cobounded ℂ) (𝓝 1):=Tendsto.congr' (EventuallyEq.symm hratio1) h26;have hr2:Tendsto (fun w=>f2 w*w⁻¹^2) (Bornology.cobounded ℂ) (𝓝 1):=Tendsto.congr' (EventuallyEq.symm hratio2) h25;have hterm1:Tendsto (fun w=>∑ i ∈ range m,(f1 w*w⁻¹^2)^i*(f2 w*w⁻¹^2)^(m - 1 - i)) (Bornology.cobounded ℂ) (𝓝 (m : ℂ)):=(by have hsum:=tendsto_finset_sum (range m) fun i _=>(hr1.pow i).mul (hr2.pow (m - 1 - i));simpa using hsum)
      have h29:Tendsto (fun w=>∑ k ∈ range m,P.coeff k*w⁻¹^(2*(m - k))*∑ i ∈ range k,(f1 w*w⁻¹^2)^i*(f2 w*w⁻¹^2)^(k - 1 - i)) (Bornology.cobounded ℂ) (𝓝 0):=by
        have hsum:=tendsto_finset_sum (range m) fun k hk=>by
          have hk':=mem_range.mp hk
          have hw0:Tendsto (fun w : ℂ=>P.coeff k*w⁻¹^(2*(m - k))) (Bornology.cobounded ℂ) (𝓝 0):=by
            have hp0:Tendsto (fun w : ℂ=>w⁻¹^(2*(m - k))) (Bornology.cobounded ℂ) (𝓝 0):=(by simpa [zero_pow (by omega:2*(m - k) ≠ 0)] using hinv_0.pow (2*(m - k)));simpa using tendsto_const_nhds.mul hp0
          have hs:=tendsto_finset_sum (range k) fun i _=>(hr1.pow i).mul (hr2.pow (k - 1 - i));simpa using hw0.mul hs
        simpa using hsum
      simpa using hterm1.add h29
    have h31:∀ᶠ w : ℂ in Bornology.cobounded ℂ,h27 w ≠ 0:=by
      have hm0:(m : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
      filter_upwards [hC_lim.eventually_ne hm0,h23] with w hw hw1
      intro h0;rw [h0,zero_mul] at hw;exact hw rfl
    filter_upwards [h31,h23] with w hCw hw1
    have h33:1 < ‖w^2‖:=(by rw [norm_pow];exact one_lt_pow₀ hw1 (by norm_num))
    have hP1:P.eval (f1 w)=w^(2*m):=by
      have h35:=heQ w hw1;have hQc:Q.eval (ψ w)=P.eval (f1 w):=(by dsimp [Q,q2,f1];rw [eval_comp];simp)
      rw [← hQc,h35]
    have hP2:P.eval (f2 w)=w^(2*m):=(by have h38:=heP (w^2) h33;rw [h38,← pow_mul,mul_comm])
    have h39:P.eval (f1 w) - P.eval (f2 w)=0:=by rw [hP1,hP2,sub_self]
    have h40:P.eval (f1 w) - P.eval (f2 w)=(f1 w - f2 w)*h27 w:=by
      rw [eval_eq_sum_range' (n:=m+1) (by omega),eval_eq_sum_range' (n:=m+1) (by omega)];simp_rw [Finset.sum_range_succ,show P.coeff m=1 by rw [← hdP];exact hP.coeff_natDegree,one_mul];have h41:(∑ k ∈ range m,P.coeff k*f1 w^k+f1 w^m) - (∑ k ∈ range m,P.coeff k*f2 w^k+f2 w^m)=(f1 w^m - f2 w^m)+∑ k ∈ range m,P.coeff k*(f1 w^k - f2 w^k):=(by simp only [mul_sub,Finset.sum_sub_distrib];ring);rw [h41,h20 m (f1 w) (f2 w)];simp_rw [h20 _ (f1 w) (f2 w)];dsimp [h27];rw [mul_add,Finset.mul_sum];congr 1
      rw [Finset.mul_sum];refine sum_congr rfl fun k _=>by ring
    rw [h40] at h39;exact sub_eq_zero.mp ((mul_eq_zero.mp h39).resolve_right hCw)
  have hcob_sq' : Tendsto (fun w : ℂ=>w^2) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ):=(by rw [← tendsto_norm_atTop_iff_cobounded];simpa [norm_pow,Function.comp_def] using (tendsto_pow_atTop (by norm_num:2 ≠ 0)).comp (tendsto_norm_cobounded_atTop (E:=ℂ)));have h42:∀ᶠ w : ℂ in Bornology.cobounded ℂ,ψ w^2+z₀=φ (w^2) ∧ ψ w=w*G_Q w⁻¹ ∧ φ (w^2)=w^2*G_P (w^2)⁻¹:=hasymp.and (hinfQ.and (hcob_sq'.eventually h55));obtain ⟨Rinf,_,h59⟩:=hasBasis_cobounded_norm.eventually_iff.mp h42
  have hG_rel:(fun u : ℂ=>(G_Q u)^2+z₀*u^2) =ᶠ[𝓝 (0 : ℂ)] fun u=>G_P (u^2):=by
    rw [Filter.EventuallyEq,Metric.eventually_nhds_iff];refine ⟨(max Rinf 1)⁻¹,inv_pos.mpr (by positivity),fun u hu=>?_⟩
    by_cases hu0:u=0
    · subst hu0;simp [h58,h54]
    · rw [dist_zero_right] at hu
      have h44:Rinf ≤ ‖u⁻¹‖:=(by rw [norm_inv];exact (le_max_left Rinf 1).trans ((lt_inv_comm₀ (by positivity) (norm_pos_iff.mpr hu0)).mpr hu).le);obtain ⟨h1,h2,h3⟩:=h59 h44;rw [h2,h3,inv_inv] at h1;have hmul:=congrArg (fun z : ℂ=>u^2*z) h1;rw [inv_pow] at hmul
      calc (G_Q u)^2+z₀*u^2=u^2*((u⁻¹*G_Q u)^2+z₀):=by field_simp [hu0]
        _ = u^2*((u⁻¹)^2*G_P ((u⁻¹)^2)⁻¹):=by simpa [inv_pow] using hmul
        _ = G_P (u^2):=by field_simp [hu0]
  have hdGQ_d0:DifferentiableAt ℂ (deriv G_Q) 0:=hG_Q.deriv.differentiableAt;have hdGP_d0:DifferentiableAt ℂ (deriv G_P) 0:=hG_P.deriv.differentiableAt
  have hderiv_rel:(fun u : ℂ=>2*G_Q u*deriv G_Q u+2*z₀*u) =ᶠ[𝓝 (0 : ℂ)]
      fun u=>deriv G_P (u^2)*(2*u):=by
    have h45:∀ᶠ u : ℂ in 𝓝 0,deriv (fun v=>(G_Q v)^2+z₀*v^2) u=2*G_Q u*deriv G_Q u+2*z₀*u:=by
      filter_upwards [hG_Q.eventually_analyticAt] with u hu
      have hd:HasDerivAt G_Q (deriv G_Q u) u:=hu.differentiableAt.hasDerivAt;have h1:HasDerivAt (fun v=>(G_Q v)^2) (2*G_Q u*deriv G_Q u) u:=(hd.pow 2).congr_deriv (by simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one])
      have h2:HasDerivAt (fun v=>z₀*v^2) (2*z₀*u) u:=(by simpa [mul_comm,mul_assoc,mul_left_comm] using ((hasDerivAt_pow 2 u).const_mul z₀));exact (h1.add h2).deriv
    have h46:∀ᶠ u : ℂ in 𝓝 0,deriv (fun v=>G_P (v^2)) u=deriv G_P (u^2)*(2*u):=by
      have h47:∀ᶠ u : ℂ in 𝓝 0,AnalyticAt ℂ G_P (u^2):=(continuousAt_pow 0 2).tendsto.eventually (by
          rw [zero_pow (by norm_num)];exact hG_P.eventually_analyticAt)
      filter_upwards [h47] with u hu
      have hd:HasDerivAt G_P (deriv G_P (u^2)) (u^2):=hu.differentiableAt.hasDerivAt;have h1:=hd.comp u (hasDerivAt_pow 2 u);change deriv (G_P ∘ fun x=>x^2) u=_;simpa using h1.deriv
    filter_upwards [h45,h46,hG_rel.deriv] with u huL huR hu_eq
    rw [← huL,← huR,hu_eq]
  have h2_L:HasDerivAt (fun u : ℂ=>2*G_Q u*deriv G_Q u+2*z₀*u) (2*iteratedDeriv 2 G_Q 0+2*z₀) 0:=by
    have h1:HasDerivAt (fun u=>2*G_Q u) (2*0) 0:=hG_Q'.const_mul 2;have h2:HasDerivAt (deriv G_Q) (deriv (deriv G_Q) 0) 0:=hdGQ_d0.hasDerivAt;have h12:=h1.mul h2;have h3:HasDerivAt (fun u : ℂ=>2*z₀*u) (2*z₀) 0:=(by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2*z₀))
    have hsum:=h12.add h3;refine hsum.congr_deriv ?_;rw [h58,iteratedDeriv_succ',iteratedDeriv_one];ring
  have h48:HasDerivAt (fun u : ℂ=>deriv G_P (u^2)*(2*u)) 0 0:=by
    have hpow0:HasDerivAt (fun x : ℂ=>x^2) (((2 : ℕ) : ℂ)*(0 : ℂ)^(2 - 1)) (0 : ℂ):=hasDerivAt_pow 2 (0 : ℂ);have hdGP0:HasDerivAt (deriv G_P) (deriv (deriv G_P) ((0 : ℂ)^2)) ((0 : ℂ)^2):=(by simpa using hdGP_d0.hasDerivAt);have h1:HasDerivAt (fun u : ℂ=>deriv G_P (u^2)) 0 0:=(by simpa [Function.comp_def] using hdGP0.comp (0 : ℂ) hpow0);have h2:HasDerivAt (fun u : ℂ=>2*u) 2 0:=(by simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2);have hmul:=h1.mul h2;refine hmul.congr_deriv ?_;simp [hG_P'.deriv]
  have h49:=(h2_L.congr_of_eventuallyEq hderiv_rel.symm).unique h48;have h50:z₀=-(2*((2 : ℂ)⁻¹*iteratedDeriv 2 G_Q 0)):=(by linear_combination h49 / 2)
  have h51:=D129 (by omega:1 ≤ 2*m) h6 h7 hψ hbQ heQ
    hG_Q h58 hG_Q' hinfQ
  rw [h50,norm_neg,norm_mul,Complex.norm_ofNat];linarith
lemma D131 {P : ℂ[X]} {m : ℕ} (hm:1 ≤ m) (hP:P.Monic) (hdP:P.natDegree=m) (Y54:P.coeff (m - 1)=0) (hcrit:∀ z : ℂ,P.derivative.IsRoot z → ‖P.eval z‖ ≤ 1)
    {φ : ℂ → ℂ} (he:∀ w,1 < ‖w‖ → P.eval (φ w)=w^m)
    {r : ℝ} (hr:1 < r) {w : ℂ} (hw:‖w‖=r) :
    ‖φ w‖ ≤ 2*r:=by
  have hrp:0 < r:=zero_lt_one.trans hr;have h0:(r : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hrp.ne';let q1 : ℂ[X]:=C (r : ℂ)*X;have h1:q1.natDegree=1:=(by dsimp [q1];rw [natDegree_C_mul h0,natDegree_X])
  let P_r : ℂ[X]:=((r⁻¹ : ℂ)^m) • P.comp q1
  have h2:∀ z : ℂ,P_r.eval z=(r⁻¹ : ℂ)^m*P.eval ((r : ℂ)*z):=fun z=>by
    dsimp [P_r,q1];simp [eval_smul,eval_comp,smul_eq_mul]
  have h3:P_r.natDegree=m:=by
    dsimp [P_r];rw [Polynomial.smul_eq_C_mul,natDegree_C_mul (pow_ne_zero m (inv_ne_zero h0)),natDegree_comp,hdP,h1,mul_one]
  have h4:P_r.Monic:=by
    rw [Polynomial.Monic,leadingCoeff,h3];dsimp [P_r,q1];rw [coeff_smul,smul_eq_mul,show m=P.natDegree*q1.natDegree by rw [hdP,h1,mul_one],coeff_comp_degree_mul_degree (by rw [h1];omega)]
    have h6:(C (r : ℂ)*X).leadingCoeff=(r : ℂ):=(by rw [leadingCoeff,natDegree_C_mul h0,natDegree_X,coeff_C_mul,coeff_X_one,mul_one])
    rw [hdP,h1,mul_one,hP.leadingCoeff,h6,one_mul,← mul_pow,inv_mul_cancel₀ h0,one_pow]
  have h7:∀ k : ℕ,(P.comp q1).coeff k=P.coeff k*(r : ℂ)^k:=fun k=>by
    dsimp [q1]
    induction P using Polynomial.induction_on' with
    | add p q hp hq=>simp [add_comp,coeff_add,hp,hq,add_mul]
    | monomial k₀ a =>
      rw [monomial_comp,mul_pow,← C_pow,← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial]
      simp only [coeff_monomial]
      split_ifs with h
      · subst h;ring
      · ring
  have h8:P_r.coeff (m - 1)=0:=(by dsimp [P_r];rw [coeff_smul,smul_eq_mul,h7,Y54,zero_mul,mul_zero])
  have h9:∀ z : ℂ,P_r.derivative.IsRoot z → ‖P_r.eval z‖ ≤ 1:=by
    intro z hz;have h10:P_r.derivative.eval z=(r⁻¹ : ℂ)^m*(r : ℂ)*P.derivative.eval ((r : ℂ)*z):=(by dsimp [P_r,q1];rw [derivative_smul,derivative_comp,derivative_C_mul,derivative_X,mul_one];simp [eval_smul,eval_mul,eval_comp,smul_eq_mul];ring);rw [Polynomial.IsRoot,h10] at hz;have h11:(r⁻¹ : ℂ)^m*(r : ℂ) ≠ 0:=mul_ne_zero (pow_ne_zero m (inv_ne_zero h0)) h0;have hrz:P.derivative.IsRoot ((r : ℂ)*z):=(mul_eq_zero.mp hz).resolve_left h11;rw [h2,norm_mul,norm_pow,norm_inv,norm_real,norm_of_nonneg hrp.le]
    calc r⁻¹^m*‖P.eval ((r : ℂ)*z)‖
        ≤ 1*1:=mul_le_mul (pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hr).le) (hcrit _ hrz) (norm_nonneg _) zero_le_one
      _ = 1:=one_mul 1
  have h13:‖P_r.eval ((r⁻¹ : ℂ)*φ w)‖ ≤ 1:=(by rw [h2,← mul_assoc,mul_inv_cancel₀ h0,one_mul,he w (hw ▸ hr),norm_mul,norm_pow,norm_pow,norm_inv,norm_real,norm_of_nonneg hrp.le,hw,← mul_pow,inv_mul_cancel₀ hrp.ne',one_pow]);have hbd:=D130 hm h4 h3 h8 h9 h13;rw [norm_mul,norm_inv,norm_real,norm_of_nonneg hrp.le] at hbd
  calc ‖φ w‖=r*(r⁻¹*‖φ w‖):=by field_simp [hrp.ne']
    _ ≤ r*2:=mul_le_mul_of_nonneg_left hbd hrp.le
    _ = 2*r:=mul_comm r 2
lemma D132 (v : ℂ):4*‖v‖=∫ α in (0 : ℝ)..(2*Real.pi),|(v*Complex.exp (-(α : ℂ)*I)).re| :=by
  by_cases hv:v=0
  · subst hv;simp
  have h0:v=(‖v‖ : ℂ)*Complex.exp ((v.arg : ℂ)*I):=(Complex.norm_mul_exp_arg_mul_I v).symm
  have h1:∀ α : ℝ,(v*Complex.exp (-(α : ℂ)*I)).re=‖v‖*Real.cos (α - v.arg):=by
    intro α
    conv_lhs=>rw [h0]
    rw [mul_assoc,← Complex.exp_add]
    have h2:((v.arg : ℂ)*I+-(α : ℂ)*I)=(((v.arg - α : ℝ) : ℂ))*I:=by push_cast;ring
    rw [h2,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin];simp only [mul_re,ofReal_re,ofReal_im,Complex.add_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_mul];simp_rw [Real.cos_sub];ring
  simp_rw [h1,abs_mul,abs_of_nonneg (norm_nonneg v),intervalIntegral.integral_const_mul]
  have h3:∫ α in (0 : ℝ)..(2*Real.pi),|Real.cos (α - v.arg)|=∫ α in (0 : ℝ)..(2*Real.pi),|Real.cos α| :=by
    rw [intervalIntegral.integral_comp_sub_right (fun x=> |Real.cos x|) v.arg,zero_sub];have hP:Function.Periodic (fun x : ℝ=> |Real.cos x|) (2*Real.pi):=(by intro x;simp [Real.cos_periodic x]);simpa only [zero_add,sub_eq_add_neg,add_comm] using hP.intervalIntegral_add_eq (-v.arg) 0
  have h4:∫ α in (0 : ℝ)..(2*Real.pi),|Real.cos α|=4:=by
    have Y19:Continuous (fun α : ℝ=> |Real.cos α|):=continuous_abs.comp Real.continuous_cos
    have h5:=intervalIntegral.integral_add_adjacent_intervals
      (Y19.intervalIntegrable (μ:=volume) 0 (Real.pi / 2))
      (Y19.intervalIntegrable (μ:=volume) (Real.pi / 2) (3*Real.pi / 2))
    have h6:=intervalIntegral.integral_add_adjacent_intervals
      (Y19.intervalIntegrable (μ:=volume) 0 (3*Real.pi / 2))
      (Y19.intervalIntegrable (μ:=volume) (3*Real.pi / 2) (2*Real.pi))
    have h7:∫ α in (0 : ℝ)..(Real.pi / 2),|Real.cos α|=1:=by
      have h8:∫ α in (0 : ℝ)..(Real.pi / 2),|Real.cos α|=∫ α in (0 : ℝ)..(Real.pi / 2),Real.cos α:=(by refine intervalIntegral.integral_congr fun α hα=>?_;rw [uIcc_of_le (by positivity:(0 : ℝ) ≤ Real.pi / 2)] at hα;exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,hα.1],hα.2⟩));rw [h8,integral_cos,Real.sin_pi_div_two,Real.sin_zero,sub_zero]
    have h9:∫ α in (Real.pi / 2)..(3*Real.pi / 2),|Real.cos α|=2:=by
      have h8:∫ α in (Real.pi / 2)..(3*Real.pi / 2),|Real.cos α|=∫ α in (Real.pi / 2)..(3*Real.pi / 2),(-Real.cos α):=by
        refine intervalIntegral.integral_congr fun α hα=>?_;rw [uIcc_of_le (by linarith [Real.pi_pos])] at hα
        have h10:Real.cos α ≤ 0:=by
          have h11:Real.cos α=-Real.cos (α - Real.pi):=(by rw [Real.cos_sub_pi];ring);rw [h11]
          have h12 : α - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2):=⟨by linarith [hα.1],by linarith [hα.2]⟩
          linarith [Real.cos_nonneg_of_mem_Icc h12]
        exact abs_of_nonpos h10
      rw [h8,intervalIntegral.integral_neg,integral_cos];have hs3:Real.sin (3*Real.pi / 2)=-1:=(by rw [show 3*Real.pi / 2=Real.pi / 2+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]);rw [hs3,Real.sin_pi_div_two];norm_num
    have hI3:∫ α in (3*Real.pi / 2)..(2*Real.pi),|Real.cos α|=1:=by
      have h8:∫ α in (3*Real.pi / 2)..(2*Real.pi),|Real.cos α|=∫ α in (3*Real.pi / 2)..(2*Real.pi),Real.cos α:=by
        refine intervalIntegral.integral_congr fun α hα=>?_;rw [uIcc_of_le (by linarith [Real.pi_pos])] at hα;have h11:Real.cos α=Real.cos (α - 2*Real.pi):=(by simpa using (Real.cos_periodic (α - 2*Real.pi)).symm);rw [h11]
        have h12 : α - 2*Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2):=⟨by linarith [hα.1],by linarith [hα.2,Real.pi_pos]⟩
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc h12)
      rw [h8,integral_cos];have hs3:Real.sin (3*Real.pi / 2)=-1:=(by rw [show 3*Real.pi / 2=Real.pi / 2+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]);rw [Real.sin_two_pi,hs3];norm_num
    linarith [h5,h6,h7,h9,hI3]
  rw [h3,h4,mul_comm]
lemma D133 {w : ℂ} (hw:‖w‖ ≤ 1):‖Complex.exp w - 1‖ ≤ 3*‖w‖:=by
  have h0:∀ t ∈ uIcc (0 : ℝ) 1,HasDerivAt (fun s : ℝ=>Complex.exp ((s : ℂ)*w)) (Complex.exp ((t : ℂ)*w)*w) t:=by
    intro t _;have hlin:HasDerivAt (fun s : ℝ=>(s : ℂ)*w) w t:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const w);exact hlin.cexp
  have Y19:Continuous (fun t : ℝ=>Complex.exp ((t : ℂ)*w)*w):=(Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const;have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt h0 (Y19.intervalIntegrable 0 1);simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero] at h1;rw [← h1]
  have h2:∀ t ∈ uIoc (0 : ℝ) 1,‖Complex.exp ((t : ℂ)*w)*w‖ ≤ 3*‖w‖:=by
    intro t ht;rw [uIoc_of_le zero_le_one] at ht;rw [norm_mul,Complex.norm_exp]
    have h3:((t : ℂ)*w).re ≤ 1:=by
      calc ((t : ℂ)*w).re ≤ ‖(t : ℂ)*w‖:=Complex.re_le_norm _
        _ = |t| * ‖w‖:=by rw [norm_mul,norm_real,norm_eq_abs]
        _ ≤ 1*1:=mul_le_mul (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩) hw (norm_nonneg _) zero_le_one
        _ = 1:=one_mul 1
    have h4:Real.exp ((t : ℂ)*w).re ≤ 3:=(Real.exp_le_exp.mpr h3).trans (le_trans Real.exp_one_lt_d9.le (by norm_num));exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  have h5:=intervalIntegral.norm_integral_le_of_norm_le_const h2;simpa [sub_zero,abs_one,mul_one] using h5
set_option maxHeartbeats 800000 in
lemma D134 {n m : ℕ} (hn:3 ≤ n) (hm:1 ≤ m) {Q : ℂ[X]} (hQ:Q.Monic) (hdQ:Q.natDegree=n)
    {φ G : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb_surj:Set.SurjOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he:∀ w,1 < ‖w‖ → Q.eval (φ w)=w^n)
    (hG:AnalyticAt ℂ G 0) (hG0:G 0=1)
    (hinf:∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹)
    {g : ℂ → ℂ} {c : ℕ → ℂ} {r₀ R₂ : ℝ} (hr₀:1 < r₀) (hR₂:r₀+1 ≤ R₂)
    (hg_diff:DifferentiableOn ℂ g {w : ℂ | r₀ < ‖w‖})
    (hg_cpow:∀ w,R₂ ≤ ‖w‖ → g w=(deriv φ w)^(1 / 2 : ℂ))
    (hsum:∀ w,r₀ < ‖w‖ → HasSum (fun k : ℕ=>c k*w⁻¹^k) (g w))
    {R : ℝ} (hR:∑ k ∈ range (n+1),‖Q.coeff k‖+1 ≤ R) :
    circleIntegral (fun z : ℂ=>z^(m - 1)*(Q.eval z / z^n)^((2*(m : ℂ) - n - 1) / (2*n))*(Q.derivative.eval z / ((n : ℂ)*z^(n - 1)))^(1 / 2 : ℂ)) 0 R =
    c m*(2*Real.pi*I):=by
  classical
  let S : ℝ:=∑ k ∈ range n,‖Q.coeff k‖;have h4:0 ≤ S:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have h6:S+2 ≤ R:=by
    have h7:Q.coeff n=1:=by simpa [leadingCoeff,hdQ] using hQ.leadingCoeff
    have h8:∑ k ∈ range (n+1),‖Q.coeff k‖+1=S+2:=(by simp only [S,Finset.sum_range_succ,h7,norm_one];ring);linarith
  have h9:0 < R:=by linarith
  let h10 : ℂ → ℂ:=fun z=>z^(m - 1)*(Q.eval z / z^n)^((2*(m : ℂ) - n - 1) / (2*n))*(Q.derivative.eval z / ((n : ℂ)*z^(n - 1)))^(1 / 2 : ℂ)
  have h11:∀ z : ℂ,S+1 < ‖z‖ → ‖Q.derivative.eval z / ((n : ℂ)*z^(n - 1)) - 1‖ ≤ S / ‖z‖:=by
    intro z hz
    have Y5:0 < ‖z‖:=by linarith
    have h12:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have h13:z^(n - 1) ≠ 0:=pow_ne_zero (n - 1) h12;have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have h14:Q.derivative.natDegree ≤ n - 1:=(natDegree_derivative_le Q).trans (by rw [hdQ])
    have h7:Q.coeff n=1:=by simpa [leadingCoeff,hdQ] using hQ.leadingCoeff
    have h15:Q.derivative.eval z=(n : ℂ)*z^(n - 1)+∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*Q.coeff (k+1)*z^k:=by
      rw [eval_eq_sum_range' (lt_of_le_of_lt h14 (Nat.lt_succ_self (n - 1))),Finset.sum_range_succ,coeff_derivative,show n - 1+1=n by omega,h7,one_mul,show ((n - 1 : ℕ) : ℂ)+1=(n : ℂ) by exact_mod_cast (show n - 1+1=n by omega),add_comm]
      congr 1;refine sum_congr rfl fun k _=>by rw [coeff_derivative];push_cast;ring
    have h16:Q.derivative.eval z / ((n : ℂ)*z^(n - 1)) - 1=(∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*Q.coeff (k+1)*z^k) / ((n : ℂ)*z^(n - 1)):=(by rw [h15,add_div,div_self (mul_ne_zero hn0 h13),add_sub_cancel_left]);rw [h16,norm_div,norm_mul,Complex.norm_natCast,norm_pow]
    have h17:‖∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*Q.coeff (k+1)*z^k‖ ≤ (n : ℝ)*S*‖z‖^(n - 2):=by
      refine (norm_sum_le _ _).trans ?_
      have h18:∀ k ∈ range (n - 1),‖((k+1 : ℕ) : ℂ)*Q.coeff (k+1)*z^k‖ ≤ (n : ℝ)*‖Q.coeff (k+1)‖*‖z‖^(n - 2):=fun k hk=>by
        have hk':=mem_range.mp hk;rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
        have hkn:((k+1 : ℕ) : ℝ) ≤ (n : ℝ):=by exact_mod_cast (by omega:k+1 ≤ n)
        have h20:‖z‖^k ≤ ‖z‖^(n - 2):=pow_le_pow_right₀ (by linarith) (by omega);gcongr
      refine (Finset.sum_le_sum h18).trans ?_;rw [← Finset.sum_mul,← Finset.mul_sum]
      have h21:∑ k ∈ range (n - 1),‖Q.coeff (k+1)‖ ≤ S:=by
        have h22:∑ k ∈ range n,‖Q.coeff k‖=‖Q.coeff 0‖+∑ k ∈ range (n - 1),‖Q.coeff (k+1)‖:=(by conv_lhs => rw [show n=(n - 1)+1 by omega,Finset.sum_range_succ'];rw [add_comm]);dsimp only [S];linarith [norm_nonneg (Q.coeff 0)]
      gcongr
    have Y27:(0 : ℝ) < (n : ℝ):=by exact_mod_cast (by omega:0 < n)
    have h23:‖z‖^(n - 1)=‖z‖*‖z‖^(n - 2):=by rw [← pow_succ',show n - 2+1=n - 1 by omega]
    calc ‖∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*Q.coeff (k+1)*z^k‖ / ((n : ℝ)*‖z‖^(n - 1))
        ≤ ((n : ℝ)*S*‖z‖^(n - 2)) / ((n : ℝ)*‖z‖^(n - 1)):=by gcongr
      _ = S / ‖z‖:=by rw [h23];field_simp [Y27.ne',Y5.ne',(pow_pos Y5 (n - 2)).ne']
  have Y75:DifferentiableOn ℂ h10 {z : ℂ | S+1 < ‖z‖}:=by
    intro z hz
    have Y5:0 < ‖z‖:=by dsimp at hz;linarith
    have hz1:1 ≤ ‖z‖:=by dsimp at hz;linarith
    have h12:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have h25:z^n ≠ 0:=pow_ne_zero n h12;have h13:z^(n - 1) ≠ 0:=pow_ne_zero (n - 1) h12;have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have h26:S / ‖z‖ < 1:=(div_lt_one Y5).mpr (by dsimp at hz;linarith)
    have h27:Q.eval z / z^n ∈ Complex.slitPlane:=EP.D75
        ((EP.D76 (by omega) hQ hdQ hz1).trans_lt h26)
    have h28:Q.derivative.eval z / ((n : ℂ)*z^(n - 1)) ∈ Complex.slitPlane:=EP.D75 ((h11 z hz).trans_lt h26);have h1:DifferentiableAt ℂ (fun w : ℂ=>w^(m - 1)) z:=((differentiableAt_id : DifferentiableAt ℂ id z).pow (m - 1));have Y47:DifferentiableAt ℂ (fun w : ℂ=>Q.eval w / w^n) z:=(Q.differentiableAt).div ((differentiableAt_id : DifferentiableAt ℂ id z).pow n) h25;have h2:DifferentiableAt ℂ (fun w : ℂ=>(Q.eval w / w^n)^((2*(m : ℂ) - n - 1) / (2*n))) z:=(Y47.cpow_const h27);have hd_diff:DifferentiableAt ℂ (fun w : ℂ=>Q.derivative.eval w / ((n : ℂ)*w^(n - 1))) z:=(Q.derivative.differentiableAt).div ((differentiableAt_const _).mul ((differentiableAt_id : DifferentiableAt ℂ id z).pow (n - 1))) (mul_ne_zero hn0 h13);have h3:DifferentiableAt ℂ (fun w : ℂ=>(Q.derivative.eval w / ((n : ℂ)*w^(n - 1)))^(1 / 2 : ℂ)) z:=(hd_diff.cpow_const h28);exact ((h1.mul h2).mul h3).differentiableWithinAt
  let roots1:Finset ℂ:=((X : ℂ[X])^n - 1).roots.toFinset.erase 1
  let Y2 : ℝ:=if h:roots1.Nonempty then
    min (1 / 2) (roots1.inf' h (fun ξ=>‖ξ - 1‖) / 2) else 1 / 2
  have Y58:0 < Y2:=by
    dsimp only [Y2]
    split_ifs with h
    · exact lt_min (by norm_num) (half_pos ((Finset.lt_inf'_iff _).mpr fun ξ hξ =>
        norm_sub_pos_iff.mpr (Finset.mem_erase.mp hξ).1))
    · norm_num
  have hδ_root_le : Y2 ≤ 1 / 2:=by
    dsimp only [Y2]
    split_ifs with h
    · exact min_le_left _ _
    · exact le_rfl
  have h29:∀ ξ : ℂ,ξ^n=1 → ‖ξ - 1‖ < Y2 → ξ=1:=by
    intro ξ hξ hdist
    by_contra hne
    have h30:(X : ℂ[X])^n - 1 ≠ 0:=by
      have h31:((X : ℂ[X])^n - 1).natDegree=n:=by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow n
        · rw [natDegree_X_pow n,natDegree_one];omega
      intro h0;rw [h0,natDegree_zero] at h31;omega
    have h32 : ξ ∈ roots1:=Finset.mem_erase.mpr ⟨hne,Multiset.mem_toFinset.mpr ((mem_roots h30).mpr (by simp [IsRoot,hξ]))⟩;have h33:roots1.inf' ⟨ξ,h32⟩ (fun η=>‖η - 1‖) ≤ ‖ξ - 1‖:=Finset.inf'_le _ h32
    have hle : Y2 ≤ ‖ξ - 1‖ / 2:=(by dsimp only [Y2];rw [dif_pos ⟨ξ,h32⟩];exact (min_le_right _ _).trans (by linarith));linarith [norm_nonneg (ξ - 1)]
  obtain ⟨Rinf,_,h130⟩:=hasBasis_cobounded_norm.eventually_iff.mp hinf
  obtain ⟨ρG,hρG_pos,hρG⟩:=Metric.mem_nhds_iff.mp
    ((hG.eventually_analyticAt).and (hG.continuousAt.eventually (Metric.ball_mem_nhds (G 0) (by positivity:(0 : ℝ) < min (1 / 4) (Y2 / 16)))))
  let h35 : ℝ:=(n : ℝ)+(m : ℝ)+2
  have h36:0 < h35:=by positivity
  let Y3 : ℝ:=min (1 / (8*h35)) (Y2 / 16);have Y29:0 < Y3:=lt_min (by positivity) (by positivity);let R_G : ℝ:=max R₂ (max (Rinf+1) (ρG⁻¹+1));have h37:R₂ ≤ R_G:=le_max_left _ _
  have h38:1 < R_G:=by linarith [hr₀,hR₂]
  let h39 : ℝ:=max (max R (2*R_G+2)) (S / Y3+4);have h40:R ≤ h39:=le_trans (le_max_left _ _) (le_max_left _ _)
  have h41:0 < h39:=by linarith
  have h42:S+2 ≤ h39:=by linarith
  let u₁ : ℂ → ℂ:=fun z=>(Q.eval z / z^n)^(1 / (n : ℂ));let Ψ : ℂ → ℂ:=fun z=>z*u₁ z
  have Y6 : Y3 ≤ 1 / 2:=(min_le_left _ _).trans (by
    have h5:(5 : ℝ) ≤ h35:=by dsimp [h35];exact_mod_cast (by omega:5 ≤ n+m+2)
    rw [div_le_iff₀ (by positivity)];linarith)
  have h43:∀ z : ℂ,h39 ≤ ‖z‖ → ‖Q.eval z / z^n - 1‖ ≤ Y3 ∧ ‖Q.derivative.eval z / ((n : ℂ)*z^(n - 1)) - 1‖ ≤ Y3 ∧ ‖Complex.log (Q.eval z / z^n)‖ ≤ (3 / 2)*Y3 ∧ Complex.log (u₁ z)=(n : ℂ)⁻¹*Complex.log (Q.eval z / z^n) ∧ ‖u₁ z - 1‖ ≤ (9 / (2*(n : ℝ)))*Y3 ∧ ‖u₁ z - 1‖ < 1 / 4:=by
    intro z hz
    have Y5:0 < ‖z‖:=by linarith
    have hz1:1 ≤ ‖z‖:=by linarith
    have hzS:S+1 < ‖z‖:=by linarith
    have h26:S / ‖z‖ ≤ Y3:=by
      have hS_rb:S ≤ Y3*h39:=by
        have h1:S / Y3 ≤ h39:=by linarith [le_max_right (max R (2*R_G+2)) (S / Y3+4)]
        exact ((div_le_iff₀ Y29).mp h1).trans_eq (mul_comm _ _)
      calc S / ‖z‖ ≤ S / h39:=div_le_div_of_nonneg_left h4 h41 hz
        _ ≤ Y3:=(div_le_iff₀ h41).mpr (hS_rb.trans (by linarith))
    have Y73:‖Q.eval z / z^n - 1‖ ≤ Y3:=(EP.D76 (by omega) hQ hdQ hz1).trans h26;have hd_bd:‖Q.derivative.eval z / ((n : ℂ)*z^(n - 1)) - 1‖ ≤ Y3:=(h11 z hzS).trans h26;have h45:‖Q.eval z / z^n - 1‖ ≤ 1 / 2:=Y73.trans Y6
    have h46:‖Complex.log (Q.eval z / z^n)‖ ≤ (3 / 2)*Y3:=(by have h:=Complex.norm_log_one_add_half_le_self h45;rw [show 1+(Q.eval z / z^n - 1)=Q.eval z / z^n by ring] at h;exact h.trans (mul_le_mul_of_nonneg_left Y73 (by norm_num)))
    have hw_norm:‖((n : ℂ)⁻¹)*Complex.log (Q.eval z / z^n)‖ ≤ (3 / (2*(n : ℝ)))*Y3:=by
      rw [norm_mul,norm_inv,Complex.norm_natCast]
      calc (n : ℝ)⁻¹*‖Complex.log (Q.eval z / z^n)‖
          ≤ (n : ℝ)⁻¹*((3 / 2)*Y3):=mul_le_mul_of_nonneg_left h46 (by positivity)
        _ = (3 / (2*(n : ℝ)))*Y3:=by ring
    have hw_small:‖((n : ℂ)⁻¹)*Complex.log (Q.eval z / z^n)‖ ≤ 1 / 4:=by
      refine hw_norm.trans ?_
      have hn3:(3 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
      calc (3 / (2*(n : ℝ)))*Y3 ≤ (3 / (2*3))*(1 / 2):=by gcongr
        _ = 1 / 4:=by norm_num
    have h48:u₁ z=Complex.exp ((n : ℂ)⁻¹*Complex.log (Q.eval z / z^n)):=by
      dsimp only [u₁];have h30:Q.eval z / z^n ≠ 0:=(by intro h0;rw [h0,zero_sub,norm_neg,norm_one] at h45;linarith);rw [Complex.cpow_def_of_ne_zero h30,one_div,mul_comm]
    have h49:Complex.log (u₁ z)=(n : ℂ)⁻¹*Complex.log (Q.eval z / z^n):=by
      rw [h48];have h50 : |(((n : ℂ)⁻¹)*Complex.log (Q.eval z / z^n)).im| ≤ 1 / 4:=(Complex.abs_im_le_norm _).trans hw_small
      have hpi:(1 / 4 : ℝ) < Real.pi:=by linarith [Real.pi_gt_three]
      exact Complex.log_exp (by linarith [(abs_le.mp h50).1]) (by linarith [(abs_le.mp h50).2])
    have hu1_bd:‖u₁ z - 1‖ ≤ (9 / (2*(n : ℝ)))*Y3:=by
      rw [h48];have h3:=D133 (hw_small.trans (by norm_num))
      calc ‖Complex.exp ((n : ℂ)⁻¹*Complex.log (Q.eval z / z^n)) - 1‖
          ≤ 3*‖(n : ℂ)⁻¹*Complex.log (Q.eval z / z^n)‖:=h3
        _ ≤ 3*((3 / (2*(n : ℝ)))*Y3):=by gcongr
        _ = (9 / (2*(n : ℝ)))*Y3:=by ring
    have h52:‖u₁ z - 1‖ < 1 / 4:=by
      refine hu1_bd.trans_lt ?_
      have hn3:(3 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
      have hε_sm : Y3 ≤ 1 / (8*h35):=min_le_left _ _
      have hN5:(5 : ℝ) ≤ h35:=by
        dsimp [h35]
        have:(1 : ℝ) ≤ (m : ℝ):=by exact_mod_cast hm
        linarith
      have h9n:9 / (2*(n : ℝ)) ≤ 9 / (2*3):=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hε85:Y3 ≤ 1 / (8*5):=hε_sm.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
      calc (9 / (2*(n : ℝ)))*Y3 ≤ (9 / (2*3))*(1 / (8*5)):=mul_le_mul h9n hε85 Y29.le (by norm_num)
        _ < 1 / 4:=by norm_num
    exact ⟨Y73,hd_bd,h46,h49,hu1_bd,h52⟩
  have Y22:∀ z : ℂ,h39 ≤ ‖z‖ → Ψ z^n=Q.eval z ∧ R₂ ≤ ‖Ψ z‖ ∧ φ (Ψ z)=z ∧ u₁ z ≠ 0 ∧ Ψ z ≠ 0:=by
    intro z hz;obtain ⟨Y73,_,_,h49,hu1_bd,h52⟩:=h43 z hz
    have Y5:0 < ‖z‖:=by linarith
    have h12:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have hu1_pos:3 / 4 < ‖u₁ z‖:=(by have h:=norm_sub_norm_le 1 (u₁ z);rw [norm_one,norm_sub_rev] at h;linarith)
    have h54:u₁ z ≠ 0:=norm_ne_zero_iff.mp (by linarith);have hΨ_ne : Ψ z ≠ 0:=mul_ne_zero h12 h54
    have h55:u₁ z^n=Q.eval z / z^n:=by
      have h30:Q.eval z / z^n ≠ 0:=(by intro h0;rw [h0,zero_sub,norm_neg,norm_one] at Y73;linarith [Y6]);dsimp [u₁];rw [← Complex.cpow_nat_mul];have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);rw [mul_one_div_cancel hn0,Complex.cpow_one]
    have Y69 : Ψ z^n=Q.eval z:=(by dsimp [Ψ];rw [mul_pow,h55,mul_div_cancel₀ _ (pow_ne_zero n h12)])
    have hΨ_norm_ge:(3 / 4 : ℝ)*‖z‖ ≤ ‖Ψ z‖:=by
      dsimp [Ψ];rw [norm_mul]
      calc (3 / 4 : ℝ)*‖z‖ ≤ ‖u₁ z‖*‖z‖:=mul_le_mul_of_nonneg_right hu1_pos.le Y5.le
        _ = ‖z‖*‖u₁ z‖:=mul_comm _ _
    have hΨ_R2:R₂ ≤ ‖Ψ z‖:=by
      have h1:2*R_G+2 ≤ ‖z‖:=by
        calc 2*R_G+2 ≤ h39:=le_trans (le_max_right _ _) (le_max_left _ _)
          _ ≤ ‖z‖:=hz
      linarith [h37,h38]
    have h56:1 < ‖Q.eval z‖:=by
      have h1:‖Q.eval z‖=‖Ψ z‖^n:=by rw [← Y69,norm_pow]
      rw [h1]
      have hΨ_gt1:1 < ‖Ψ z‖:=by linarith [hr₀,hR₂]
      exact one_lt_pow₀ hΨ_gt1 (by omega)
    obtain ⟨w₁,h131,h132⟩:=hb_surj h56
    have h57:R_G ≤ ‖w₁‖:=by
      have h58:‖w₁‖^n=‖Q.eval z‖:=by rw [← norm_pow,← he w₁ h131,h132]
      have h59:(‖z‖ / 2)^n ≤ ‖w₁‖^n:=(by rw [h58,← Y69,norm_pow];refine pow_le_pow_left₀ (by positivity) ?_ n;linarith)
      have hle:=le_of_pow_le_pow_left₀ (by omega) (norm_nonneg w₁) h59;have h1:2*R_G+2 ≤ ‖z‖:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz;linarith
    have h60:Rinf ≤ ‖w₁‖:=(by linarith [le_max_left (Rinf+1) (ρG⁻¹+1),le_max_right R₂ (max (Rinf+1) (ρG⁻¹+1))])
    have hw₁_ρG:w₁⁻¹ ∈ ball (0 : ℂ) ρG:=by
      rw [mem_ball,dist_zero_right,norm_inv];have h1 : ρG⁻¹ < ‖w₁‖:=(by have h2 : ρG⁻¹+1 ≤ R_G:=(le_max_right _ _).trans (le_max_right _ _);linarith);exact (inv_lt_comm₀ (norm_pos_iff.mpr (norm_ne_zero_iff.mp (by linarith))) hρG_pos).mpr h1
    have hG_w1:‖G w₁⁻¹ - 1‖ < min (1 / 4) (Y2 / 16):=(by have h:=(hρG hw₁_ρG).2;rwa [Complex.dist_eq,hG0] at h);have hφ_w1 : φ w₁=w₁*G w₁⁻¹:=h130 h60
    have h61:‖z / w₁ - 1‖ < Y2 / 16:=(by have h62:w₁ ≠ 0:=norm_ne_zero_iff.mp (by linarith);rw [← h132,hφ_w1,mul_div_cancel_left₀ _ h62];exact hG_w1.trans_le (min_le_right _ _))
    have h63:‖w₁ / z - 1‖ < Y2 / 8:=by
      have h62:w₁ ≠ 0:=norm_ne_zero_iff.mp (by linarith)
      have h64:3 / 4 < ‖z / w₁‖:=(by have h1:=norm_sub_norm_le 1 (z / w₁);rw [norm_one,norm_sub_rev] at h1;linarith [hG_w1.trans_le (min_le_left _ _),show z / w₁=G w₁⁻¹ by rw [← h132,hφ_w1,mul_div_cancel_left₀ _ h62]])
      have heq:w₁ / z - 1=-(z / w₁ - 1) / (z / w₁):=by field_simp [h62,h12];ring
      rw [heq,norm_div,norm_neg]
      calc ‖z / w₁ - 1‖ / ‖z / w₁‖ < (Y2 / 16) / (3 / 4):=by gcongr
        _ < Y2 / 8:=by linarith [Y58]
    have hz_div_Ψ : ‖z / Ψ z - 1‖ < Y2 / 4:=by
      have heq:z / Ψ z - 1=-(u₁ z - 1) / u₁ z:=(by dsimp [Ψ];field_simp [h12,h54];ring);rw [heq,norm_div,norm_neg]
      have hu1_eps:‖u₁ z - 1‖ ≤ (3 / 2)*Y3:=by
        refine hu1_bd.trans ?_
        have hn3:(3 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
        have h1:9 / (2*(n : ℝ)) ≤ 3 / 2:=(by rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith);exact mul_le_mul_of_nonneg_right h1 Y29.le
      have hu1_δ : ‖u₁ z - 1‖ ≤ (3 / 32)*Y2:=hu1_eps.trans (by linarith [min_le_right (1 / (8*h35)) (Y2 / 16)])
      calc ‖u₁ z - 1‖ / ‖u₁ z‖ ≤ ((3 / 32)*Y2) / (3 / 4):=by gcongr
        _ = Y2 / 8:=by ring
        _ < Y2 / 4:=by linarith
    have hξ_pow:(w₁ / Ψ z)^n=1:=(by rw [div_pow,Y69,← h132,he w₁ h131,div_self (pow_ne_zero n (norm_ne_zero_iff.mp (by linarith)))])
    have hξ_dist:‖w₁ / Ψ z - 1‖ < Y2:=by
      have heq:w₁ / Ψ z - 1=(w₁ / z - 1)*(z / Ψ z - 1)+(w₁ / z - 1)+(z / Ψ z - 1):=(by field_simp [h12,hΨ_ne];ring);rw [heq];have h1:‖(w₁ / z - 1)*(z / Ψ z - 1)‖=‖w₁ / z - 1‖*‖z / Ψ z - 1‖:=norm_mul _ _
      have h66:‖w₁ / z - 1‖*‖z / Ψ z - 1‖ ≤ (Y2 / 8)*(Y2 / 4):=mul_le_mul h63.le hz_div_Ψ.le (norm_nonneg _) (by positivity)
      have h67:(Y2 / 8)*(Y2 / 4) ≤ Y2 / 8:=(mul_le_mul_of_nonneg_left (by linarith only [hδ_root_le]:Y2 / 4 ≤ 1) (by positivity)).trans_eq (mul_one _)
      calc ‖(w₁ / z - 1)*(z / Ψ z - 1)+(w₁ / z - 1)+(z / Ψ z - 1)‖
          ≤ ‖(w₁ / z - 1)*(z / Ψ z - 1)‖+‖w₁ / z - 1‖+‖z / Ψ z - 1‖:=(norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ < Y2 / 8+Y2 / 8+Y2 / 4:=by linarith only [h1,h66,h67,h63,hz_div_Ψ]
        _ < Y2:=by linarith only [Y58]
    have hξ1:=h29 (w₁ / Ψ z) hξ_pow hξ_dist;have hΨ_eq_w1 : Ψ z=w₁:=(div_eq_one_iff_eq hΨ_ne).mp hξ1 |>.symm;exact ⟨Y69,hΨ_R2,hΨ_eq_w1 ▸ h132,h54,hΨ_ne⟩
  have Y45:DifferentiableOn ℂ u₁ {z : ℂ | S+1 < ‖z‖}:=by
    intro z hz
    have Y5:0 < ‖z‖:=by dsimp at hz;linarith
    have hz1:1 ≤ ‖z‖:=by dsimp at hz;linarith
    have h12:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have h26:S / ‖z‖ < 1:=(div_lt_one Y5).mpr (by dsimp at hz;linarith)
    have h27:Q.eval z / z^n ∈ Complex.slitPlane:=EP.D75
        ((EP.D76 (by omega) hQ hdQ hz1).trans_lt h26)
    have Y47:DifferentiableAt ℂ (fun w : ℂ=>Q.eval w / w^n) z:=Q.differentiableAt.div ((differentiableAt_id : DifferentiableAt ℂ id z).pow n) (pow_ne_zero n h12);exact (Y47.cpow_const h27).differentiableWithinAt
  have Y63:DifferentiableOn ℂ Ψ {z : ℂ | S+1 < ‖z‖}:=differentiableOn_id.mul Y45;let h68 : ℝ:=h39+1
  have Y80:0 < h68:=by linarith
  have h69:circleIntegral h10 0 h68=circleIntegral h10 0 R:=by
    have h16:closedBall (0 : ℂ) h68 \ ball (0 : ℂ) R ⊆ {z : ℂ | S+1 < ‖z‖}:=(by intro z hz;rw [Set.mem_diff,mem_ball,dist_zero_right,not_lt] at hz;change S+1 < ‖z‖;linarith);have h70:(ball (0 : ℂ) h68 \ closedBall (0 : ℂ) R) \ ∅ ⊆ {z : ℂ | S+1 < ‖z‖}:=(by intro z hz;rw [Set.diff_empty,Set.mem_diff,mem_closedBall,dist_zero_right,not_le] at hz;change S+1 < ‖z‖;linarith)
    exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      h9 (by linarith) countable_empty
      (Y75.continuousOn.mono h16)
      (fun z hz=>(Y75 z (h70 hz)).differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (h70 hz)))
  have h71:∀ z : ℂ,h68 ≤ ‖z‖ → h10 z=Ψ z^(m - 1)*g (Ψ z)*deriv Ψ z:=by
    intro z hzR
    have hz:h39 ≤ ‖z‖:=by linarith
    have h72:h39 < ‖z‖:=by linarith
    obtain ⟨Y73,hd_bd,h46,h49,hu1_bd,h52⟩:=h43 z hz;obtain ⟨Y69,hΨ_R2,hφ_Ψ,h54,hΨ_ne⟩:=Y22 z hz
    have Y5:0 < ‖z‖:=by linarith
    have h12:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have Y55:IsOpen {w : ℂ | S+1 < ‖w‖}:=isOpen_lt continuous_const continuous_norm;have Y64:IsOpen {w : ℂ | h39 < ‖w‖}:=isOpen_lt continuous_const continuous_norm
    have hΨ_at:HasDerivAt Ψ (deriv Ψ z) z:=(Y63 z (by change S+1 < ‖z‖;linarith)).differentiableAt
        (Y55.mem_nhds (by change S+1 < ‖z‖;linarith)) |>.hasDerivAt
    have hΨ_gt1:1 < ‖Ψ z‖:=by linarith [hr₀,hR₂]
    have hφ_Ψ_at:HasDerivAt (fun w=>φ (Ψ w)) (deriv φ (Ψ z)*deriv Ψ z) z:=(hφ (Ψ z) hΨ_gt1).differentiableAt.hasDerivAt.comp z hΨ_at
    have hφ_Ψ_ev:(fun w=>φ (Ψ w)) =ᶠ[𝓝 z] id:=by
      filter_upwards [Y64.mem_nhds h72] with w hw
      exact (Y22 w hw.le).2.2.1
    have Y20:deriv φ (Ψ z)*deriv Ψ z=1:=(hφ_Ψ_at.congr_of_eventuallyEq hφ_Ψ_ev.symm).unique (hasDerivAt_id z)
    have h73:(n : ℂ)*Ψ z^(n - 1)*deriv Ψ z=Q.derivative.eval z:=by
      have hpow_d:HasDerivAt (fun w=>Ψ w^n) ((n : ℂ)*Ψ z^(n - 1)*deriv Ψ z) z:=(by simpa using hΨ_at.fun_pow n)
      have h74:(fun w=>Ψ w^n) =ᶠ[𝓝 z] fun w=>Q.eval w:=by
        filter_upwards [Y64.mem_nhds h72] with w hw
        exact (Y22 w hw.le).1
      exact (hpow_d.congr_of_eventuallyEq h74.symm).unique (Q.hasDerivAt z)
    have hdΨ_ne:deriv Ψ z ≠ 0:=(by intro h0;rw [h0,mul_zero] at Y20;exact one_ne_zero Y20.symm);have hdφ_ne:deriv φ (Ψ z) ≠ 0:=(by intro h0;rw [h0,zero_mul] at Y20;exact one_ne_zero Y20.symm)
    have hdΨ_eq:deriv Ψ z=(Q.derivative.eval z / ((n : ℂ)*z^(n - 1)))*(u₁ z)^(-(n - 1 : ℤ)):=by
      have h75:z^(n - 1) ≠ 0:=pow_ne_zero _ h12;have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
      have hΨ_split : Ψ z^(n - 1)=z^(n - 1)*u₁ z^(n - 1):=by dsimp [Ψ];rw [mul_pow]
      rw [← h73,hΨ_split];have hzpow:u₁ z^(-(n - 1 : ℤ))=(u₁ z^(n - 1))⁻¹:=(by rw [zpow_neg,← Nat.cast_pred (show 0 < n by omega),zpow_natCast]);rw [hzpow];field_simp [hn0,h75,h54]
    let ℓu : ℂ:=Complex.log (u₁ z)
    have hℓu_small:‖ℓu‖ ≤ (3 / 2)*Y3 / (n : ℝ):=by
      dsimp [ℓu];rw [h49,norm_mul,norm_inv,Complex.norm_natCast]
      calc (n : ℝ)⁻¹*‖Complex.log (Q.eval z / z^n)‖
          ≤ (n : ℝ)⁻¹*((3 / 2)*Y3):=mul_le_mul_of_nonneg_left h46 (by positivity)
        _ = (3 / 2)*Y3 / (n : ℝ):=by ring
    have h76:Complex.log (Q.eval z / z^n)=(n : ℂ)*ℓu:=(by dsimp [ℓu];rw [h49];have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);rw [← mul_assoc,mul_inv_cancel₀ hn0,one_mul])
    have h77:(Q.eval z / z^n)^((2*(m : ℂ) - n - 1) / (2*n))=Complex.exp (((2*(m : ℂ) - n - 1) / 2)*ℓu):=by
      have h30:Q.eval z / z^n ≠ 0:=(by intro h0;rw [h0,zero_sub,norm_neg,norm_one] at Y73;linarith [Y6]);rw [Complex.cpow_def_of_ne_zero h30,h76];congr 1;have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);field_simp [hn0]
    have h78:z^(m - 1)=Ψ z^(m - 1)*Complex.exp (-((m - 1 : ℕ) : ℂ)*ℓu):=by
      have h48:Complex.exp ℓu=u₁ z:=Complex.exp_log h54
      have h79:Complex.exp (-((m - 1 : ℕ) : ℂ)*ℓu)=(u₁ z^(m - 1))⁻¹:=by
        rw [neg_mul,Complex.exp_neg,Complex.exp_nat_mul,h48]
      rw [h79];dsimp [Ψ];rw [mul_pow];field_simp [pow_ne_zero (m - 1) h54]
    let dQ : ℂ:=Q.derivative.eval z / ((n : ℂ)*z^(n - 1));have h80:‖dQ - 1‖ ≤ 1 / 2:=hd_bd.trans Y6
    have h81:dQ ≠ 0:=by intro h0;rw [h0,zero_sub,norm_neg,norm_one] at h80;linarith
    let ℓd : ℂ:=Complex.log dQ;have hℓd_small:‖ℓd‖ ≤ (3 / 2)*Y3:=(by have h:=Complex.norm_log_one_add_half_le_self h80;rw [show 1+(dQ - 1)=dQ by ring] at h;exact h.trans (mul_le_mul_of_nonneg_left hd_bd (by norm_num)))
    have Y59:(deriv φ (Ψ z))⁻¹=Complex.exp (ℓd - ((n - 1 : ℕ) : ℂ)*ℓu):=(by rw [inv_eq_of_mul_eq_one_right Y20,hdΨ_eq];have h82:dQ=Complex.exp ℓd:=(Complex.exp_log h81).symm;have h48:u₁ z=Complex.exp ℓu:=(Complex.exp_log h54).symm;rw [Complex.exp_sub,← h82,zpow_neg,← Nat.cast_pred (show 0 < n by omega),zpow_natCast,Complex.exp_nat_mul,← h48];exact (div_eq_mul_inv _ _).symm)
    have h83:‖ℓd - ((n - 1 : ℕ) : ℂ)*ℓu‖ ≤ 1 / 2:=by
      have hn0:(0 : ℝ) < (n : ℝ):=by exact_mod_cast (by omega:0 < n)
      have h84:((n - 1 : ℕ) : ℝ) ≤ (n : ℝ):=by exact_mod_cast Nat.sub_le n 1
      calc ‖ℓd - ((n - 1 : ℕ) : ℂ)*ℓu‖
          ≤ ‖ℓd‖+‖((n - 1 : ℕ) : ℂ)*ℓu‖:=norm_sub_le _ _
        _ = ‖ℓd‖+((n - 1 : ℕ) : ℝ)*‖ℓu‖:=by rw [norm_mul,Complex.norm_natCast]
        _ ≤ (3 / 2)*Y3+(n : ℝ)*((3 / 2)*Y3 / (n : ℝ)):=by gcongr
        _ = 3*Y3:=by field_simp [hn0.ne'];ring
        _ ≤ 3*(1 / (8*5)):=by
            have h1 : Y3 ≤ 1 / (8*h35):=min_le_left _ _;have h5:(5 : ℝ) ≤ h35:=(by dsimp [h35];have:(1 : ℝ) ≤ (m : ℝ):=(by exact_mod_cast hm);have:(3 : ℝ) ≤ (n : ℝ):=(by exact_mod_cast hn);linarith)
            have : Y3 ≤ 1 / (8*5):=h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith));linarith
        _ ≤ 1 / 2:=by norm_num
    have hlog_dφ : Complex.log (deriv φ (Ψ z))=-(ℓd - ((n - 1 : ℕ) : ℂ)*ℓu):=by
      have h85:deriv φ (Ψ z)=Complex.exp (-(ℓd - ((n - 1 : ℕ) : ℂ)*ℓu)):=(by rw [Complex.exp_neg,← Y59,inv_inv]);rw [h85]
      have him : |(-(ℓd - ((n - 1 : ℕ) : ℂ)*ℓu)).im| ≤ 1 / 2:=(by rw [Complex.neg_im,abs_neg];exact (Complex.abs_im_le_norm _).trans h83)
      have hpi:(1 / 2 : ℝ) < Real.pi:=by linarith [Real.pi_gt_three]
      exact Complex.log_exp (by linarith [(abs_le.mp him).1]) (by linarith [(abs_le.mp him).2])
    have h87:dQ^(1 / 2 : ℂ)=Complex.exp ((1 / 2 : ℂ)*ℓd):=(by rw [Complex.cpow_def_of_ne_zero h81];exact congrArg Complex.exp (mul_comm _ _));have h88:g (Ψ z)*deriv Ψ z=Complex.exp ((1 / 2 : ℂ)*ℓd - ((n - 1 : ℕ) : ℂ) / 2*ℓu):=(by rw [hg_cpow (Ψ z) hΨ_R2,Complex.cpow_def_of_ne_zero hdφ_ne,hlog_dφ];have h89:deriv Ψ z=(deriv φ (Ψ z))⁻¹:=inv_eq_of_mul_eq_one_right Y20 |>.symm;rw [h89,Y59,← Complex.exp_add];congr 1;ring);dsimp only [h10];change z^(m - 1)*(Q.eval z / z^n)^((2*(m : ℂ) - n - 1) / (2*n))*dQ^(1 / 2 : ℂ)=_;rw [h78,h77,h87,mul_assoc (Ψ z^(m - 1)) (g (Ψ z)) (deriv Ψ z),h88]
    have h90:Complex.exp (-((m - 1 : ℕ) : ℂ)*ℓu)*Complex.exp (((2*(m : ℂ) - n - 1) / 2)*ℓu)*Complex.exp ((1 / 2 : ℂ)*ℓd)=Complex.exp ((1 / 2 : ℂ)*ℓd - ((n - 1 : ℕ) : ℂ) / 2*ℓu):=by
      rw [← Complex.exp_add,← Complex.exp_add];congr 1;have hm1:((m - 1 : ℕ) : ℂ)=(m : ℂ) - 1:=(by rw [Nat.cast_sub hm];simp);have hn1:((n - 1 : ℕ) : ℂ)=(n : ℂ) - 1:=(by rw [Nat.cast_sub (by omega:1 ≤ n)];simp);rw [hm1,hn1];ring
    calc Ψ z^(m - 1)*Complex.exp (-((m - 1 : ℕ) : ℂ)*ℓu) *
            Complex.exp (((2*(m : ℂ) - n - 1) / 2)*ℓu) *
            Complex.exp ((1 / 2 : ℂ)*ℓd)
        = Ψ z^(m - 1)*(Complex.exp (-((m - 1 : ℕ) : ℂ)*ℓu)*Complex.exp (((2*(m : ℂ) - n - 1) / 2)*ℓu)*Complex.exp ((1 / 2 : ℂ)*ℓd)):=by ring
      _ = Ψ z^(m - 1)*Complex.exp ((1 / 2 : ℂ)*ℓd - ((n - 1 : ℕ) : ℂ) / 2*ℓu):=by
            rw [h90]
  let γ : ℝ → ℂ:=circleMap 0 h68
  have Y4:∀ θ : ℝ,h68 ≤ ‖γ θ‖:=fun θ=>by
    dsimp [γ];rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg Y80.le,norm_exp_ofReal_mul_I,mul_one]
  have Y70:∀ θ : ℝ,R₂ ≤ ‖Ψ (γ θ)‖:=fun θ=>(Y22 (γ θ) (by linarith [Y4 θ])).2.1
  have hΨ_circ_r0:∀ θ : ℝ,r₀ < ‖Ψ (γ θ)‖:=fun θ=>by linarith [hR₂,Y70 θ]
  have Y32:∀ θ : ℝ,Ψ (γ θ) ≠ 0:=fun θ=>(Y22 (γ θ) (by linarith [Y4 θ])).2.2.2.2
  let h93 : ℕ → ℝ → ℂ:=fun k θ =>
    deriv γ θ*(Ψ (γ θ)^(m - 1)*(c k*(Ψ (γ θ))⁻¹^k)*deriv Ψ (γ θ))
  have h94:∀ θ : ℝ,HasSum (fun k : ℕ=>h93 k θ) (deriv γ θ*h10 (γ θ)):=(by intro θ;rw [h71 (γ θ) (Y4 θ)];have hs:=hsum (Ψ (γ θ)) (hΨ_circ_r0 θ);exact ((hs.mul_left (Ψ (γ θ)^(m - 1))).mul_right (deriv Ψ (γ θ))).mul_left (deriv γ θ));let h95 : ℝ:=r₀+1 / 2
  have Y46:0 < h95:=by dsimp [h95];linarith [hr₀]
  have h96:h95 < R₂:=by dsimp [h95];linarith
  have h97:Summable (fun k : ℕ=>c k*((h95⁻¹ : ℝ) : ℂ)^k):=(by simpa [Complex.ofReal_inv] using (hsum (h95 : ℂ) (by
      rw [norm_real,norm_of_nonneg Y46.le];dsimp [h95];linarith)).summable)
  obtain ⟨M,_,h133⟩:=D120 Y46 h97;have Y1:Continuous γ:=continuous_circleMap 0 h68;have Y12:Continuous (deriv γ):=(by rw [show deriv γ = fun θ => circleMap 0 h68 θ * I from funext fun θ => deriv_circleMap 0 h68 θ];exact (continuous_circleMap 0 h68).mul continuous_const)
  have Y55:IsOpen {z : ℂ | S+1 < ‖z‖}:=isOpen_lt continuous_const continuous_norm
  have Y90:Continuous (fun θ=>Ψ (γ θ)):=continuousOn_univ.mp (Y63.continuousOn.comp Y1.continuousOn (fun θ _=>by change S+1 < ‖γ θ‖;linarith [Y4 θ]))
  have hΨ'_cont:Continuous (fun θ=>deriv Ψ (γ θ)):=continuousOn_univ.mp ((Y63.deriv Y55).continuousOn.comp Y1.continuousOn
      (fun θ _=>by change S+1 < ‖γ θ‖;linarith [Y4 θ]))
  have h98:∀ k : ℕ,Continuous (h93 k):=fun k =>
    Y12.mul (((Y90.pow _).mul (continuous_const.mul ((Y90.inv₀ Y32).pow k))).mul hΨ'_cont)
  let μ : Measure ℝ:=volume.restrict (Ioc 0 (2*Real.pi))
  have h99:∀ k : ℕ,Integrable (h93 k) μ:=fun k =>
    (h98 k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h100:∃ K_bd : ℝ,0 ≤ K_bd ∧ ∀ θ ∈ Icc (0 : ℝ) (2*Real.pi),‖deriv γ θ*(Ψ (γ θ)^(m - 1)*deriv Ψ (γ θ))‖ ≤ K_bd:=(by let h101 : ℝ → ℂ:=fun θ=>deriv γ θ*(Ψ (γ θ)^(m - 1)*deriv Ψ (γ θ));have Y76:Continuous h101:=Y12.mul ((Y90.pow _).mul hΨ'_cont);obtain ⟨K,hK⟩:=isCompact_Icc.exists_bound_of_continuousOn Y76.continuousOn;exact ⟨max K 0,le_max_right _ _,fun θ hθ=>(hK θ hθ).trans (le_max_left _ _)⟩);obtain ⟨K_bd,h134,h135⟩:=h100
  have h102:Summable (fun k : ℕ=>∫ θ,‖h93 k θ‖ ∂μ):=by
    let q : ℝ:=h95 / R₂;have h103:0 ≤ q:=div_nonneg Y46.le (by linarith [hr₀,hR₂]);have h104:q < 1:=(div_lt_one (by linarith [hr₀,hR₂])).mpr h96;have hgeom:Summable (fun k : ℕ=>(2*Real.pi*K_bd*M)*q^k):=(summable_geometric_of_lt_one h103 h104).mul_left _;refine hgeom.of_nonneg_of_le (fun k=>integral_nonneg fun _=>norm_nonneg _) fun k=>?_
    have hpt:∀ θ ∈ Ioc (0 : ℝ) (2*Real.pi),‖h93 k θ‖ ≤ K_bd*M*q^k:=by
      intro θ hθ;have hbd1:‖deriv γ θ*(Ψ (γ θ)^(m - 1)*deriv Ψ (γ θ))‖ ≤ K_bd:=h135 θ ⟨hθ.1.le,hθ.2⟩
      have h107:h93 k θ=(deriv γ θ*(Ψ (γ θ)^(m - 1)*deriv Ψ (γ θ)))*(c k*(Ψ (γ θ))⁻¹^k):=by dsimp [h93];ring
      rw [h107,norm_mul,norm_mul (c k),norm_pow,norm_inv];have hΨ_inv:‖Ψ (γ θ)‖⁻¹ ≤ R₂⁻¹:=inv_anti₀ (by linarith [hr₀,hR₂]) (Y70 θ)
      calc ‖deriv γ θ*(Ψ (γ θ)^(m - 1)*deriv Ψ (γ θ))‖*(‖c k‖*(‖Ψ (γ θ)‖⁻¹)^k)
          ≤ K_bd*((M*h95^k)*R₂⁻¹^k):=by
            gcongr
            · exact h133 k
        _ = K_bd*M*q^k:=by dsimp [q];rw [div_pow];ring
    have h108:∫ θ,‖h93 k θ‖ ∂μ ≤ ∫ _ in Ioc (0 : ℝ) (2*Real.pi),(K_bd*M*q^k):=setIntegral_mono_on ((h99 k).norm) (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc hpt
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity)] at h108;linarith [show 2*Real.pi*(K_bd*M*q^k)=(2*Real.pi*K_bd*M)*q^k by ring]
  have h109:=integral_tsum_of_summable_integral_norm h99 h102;have hLHS:circleIntegral h10 0 h68=∫ θ,(∑' k : ℕ,h93 k θ) ∂μ:=(by rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)];refine setIntegral_congr_fun measurableSet_Ioc fun θ _=>?_;rw [smul_eq_mul,(h94 θ).tsum_eq])
  rw [← h69,hLHS,← h109]
  have h111:∀ k : ℕ,k ≠ m → ∫ θ,h93 k θ ∂μ=0:=by
    intro k hkm;rw [← intervalIntegral.integral_of_le (by positivity:(0 : ℝ) ≤ 2*Real.pi)];let P_k : ℝ → ℂ:=fun θ=>((c k) / (((m : ℤ) - (k : ℤ) : ℤ) : ℂ))*(Ψ (γ θ))^((m : ℤ) - (k : ℤ))
    have h112:∀ θ ∈ uIcc (0 : ℝ) (2*Real.pi),HasDerivAt P_k (h93 k θ) θ:=by
      intro θ _;have hγ_d:=hasDerivAt_circleMap 0 h68 θ
      have hΨ_at:HasDerivAt Ψ (deriv Ψ (γ θ)) (γ θ):=(Y63 (γ θ) (by change S+1 < ‖γ θ‖;linarith [Y4 θ])).differentiableAt
          (Y55.mem_nhds (by change S+1 < ‖γ θ‖;linarith [Y4 θ])) |>.hasDerivAt
      have hΨ_θ : HasDerivAt (fun t=>Ψ (γ t)) (deriv Ψ (γ θ)*deriv γ θ) θ:=(by have h:=hΨ_at.comp θ hγ_d.differentiableAt.hasDerivAt;exact h);have hzpow:HasDerivAt (fun t=>(Ψ (γ t))^((m : ℤ) - (k : ℤ))) (((m : ℤ) - (k : ℤ) : ℤ)*(Ψ (γ θ))^((m : ℤ) - (k : ℤ) - 1)*(deriv Ψ (γ θ)*deriv γ θ)) θ:=(by have h:=(hasDerivAt_zpow ((m : ℤ) - (k : ℤ)) (Ψ (γ θ)) (Or.inl (Y32 θ))).comp θ hΨ_θ;exact h)
      have hmk0:(((m : ℤ) - (k : ℤ) : ℤ) : ℂ) ≠ 0:=Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hkm.symm));refine (hzpow.const_mul (c k / (((m : ℤ) - (k : ℤ) : ℤ) : ℂ))).congr_deriv ?_
      have h114 : Ψ (γ θ)^((m : ℤ) - (k : ℤ) - 1)=Ψ (γ θ)^(m - 1)*(Ψ (γ θ))⁻¹^k:=by
        have h1:(m : ℤ) - (k : ℤ) - 1=((m - 1 : ℕ) : ℤ)+-(k : ℤ):=(by rw [Nat.cast_sub hm];ring);rw [h1,zpow_add₀ (Y32 θ),zpow_natCast,zpow_neg,zpow_natCast,inv_pow]
      dsimp only [h93];rw [h114];field_simp [hmk0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h112 ((h98 k).intervalIntegrable _ _)]
    have hper : γ (2*Real.pi)=γ 0:=by simp [γ,circleMap,Complex.exp_two_pi_mul_I]
    simp [P_k,hper]
  have h116:∫ θ,h93 m θ ∂μ=c m*(2*Real.pi*I):=by
    rw [← intervalIntegral.integral_of_le (by positivity:(0 : ℝ) ≤ 2*Real.pi)]
    have h117:∀ θ : ℝ,h93 m θ=c m*(deriv γ θ*(γ θ)⁻¹+deriv γ θ*(deriv u₁ (γ θ) / u₁ (γ θ))):=by
      intro θ;have hz0 : γ θ ≠ 0:=norm_ne_zero_iff.mp (by linarith [Y4 θ]);have hu0:u₁ (γ θ) ≠ 0:=(Y22 (γ θ) (by linarith [Y4 θ])).2.2.2.1;have hΨ0 : Ψ (γ θ) ≠ 0:=Y32 θ
      have hu₁_diff:DifferentiableAt ℂ u₁ (γ θ):=by
        have Y47:DifferentiableAt ℂ (fun w=>Q.eval w / w^n) (γ θ):=Q.differentiableAt.div ((differentiableAt_id : DifferentiableAt ℂ id (γ θ)).pow n) (pow_ne_zero n hz0)
        have hz1:1 ≤ ‖γ θ‖:=by linarith [Y4 θ]
        have h26:S / ‖γ θ‖ < 1:=(div_lt_one (by linarith [Y4 θ])).mpr (by linarith [Y4 θ])
        have h27:Q.eval (γ θ) / (γ θ)^n ∈ Complex.slitPlane:=EP.D75
            ((EP.D76 (by omega) hQ hdQ hz1).trans_lt h26)
        exact (Y47.cpow_const h27)
      have hΨ_prod:HasDerivAt Ψ (u₁ (γ θ)+γ θ*deriv u₁ (γ θ)) (γ θ):=(by have h:=(hasDerivAt_id (γ θ)).mul hu₁_diff.hasDerivAt;rw [one_mul] at h;exact h)
      have h120 : Ψ (γ θ)^(m - 1)*(c m*(Ψ (γ θ))⁻¹^m)*deriv Ψ (γ θ)=c m*(deriv Ψ (γ θ) / Ψ (γ θ)):=by
        have hΨ_m : Ψ (γ θ)^m=Ψ (γ θ)^(m - 1)*Ψ (γ θ):=by
          conv_lhs=>rw [show m=(m - 1)+1 by omega,pow_succ]
        rw [inv_pow,hΨ_m];field_simp [hΨ0]
      have hdu:deriv Ψ (γ θ) / Ψ (γ θ)=(γ θ)⁻¹+deriv u₁ (γ θ) / u₁ (γ θ):=(by rw [hΨ_prod.deriv];dsimp only [Ψ];field_simp [hz0,hu0]);dsimp only [h93];linear_combination (deriv γ θ)*h120+(deriv γ θ*c m)*hdu
    let L_u : ℂ → ℂ:=fun z=>(1 / (n : ℂ))*Complex.log (Q.eval z / z^n)
    have h122:∀ θ ∈ uIcc (0 : ℝ) (2*Real.pi),HasDerivAt (fun t=>L_u (γ t)) (deriv γ θ*(deriv u₁ (γ θ) / u₁ (γ θ))) θ:=by
      intro θ _;have hz0 : γ θ ≠ 0:=norm_ne_zero_iff.mp (by linarith [Y4 θ]);have hu0:u₁ (γ θ) ≠ 0:=(Y22 (γ θ) (by linarith [Y4 θ])).2.2.2.1;have Y47:HasDerivAt (fun w=>Q.eval w / w^n) (deriv (fun w=>Q.eval w / w^n) (γ θ)) (γ θ):=(Q.differentiableAt.div ((differentiableAt_id : DifferentiableAt ℂ id (γ θ)).pow n) (pow_ne_zero n hz0)).hasDerivAt
      have hz1:1 ≤ ‖γ θ‖:=by linarith [Y4 θ]
      have h26:S / ‖γ θ‖ < 1:=(div_lt_one (by linarith [Y4 θ])).mpr (by linarith [Y4 θ])
      have h27:Q.eval (γ θ) / (γ θ)^n ∈ Complex.slitPlane:=EP.D75
          ((EP.D76 (by omega) hQ hdQ hz1).trans_lt h26)
      have hL_at:HasDerivAt L_u ((1 / (n : ℂ))*(deriv (fun w=>Q.eval w / w^n) (γ θ) / (Q.eval (γ θ) / (γ θ)^n))) (γ θ):=(Y47.clog h27).const_mul (1 / (n : ℂ))
      have hu1_at:HasDerivAt u₁ (u₁ (γ θ)*((1 / (n : ℂ))*(deriv (fun w=>Q.eval w / w^n) (γ θ) / (Q.eval (γ θ) / (γ θ)^n)))) (γ θ):=by
        have hc:=hL_at.cexp
        have h123:(fun w=>Complex.exp (L_u w)) =ᶠ[𝓝 (γ θ)] u₁:=by
          have Y64:IsOpen {w : ℂ | h39 < ‖w‖}:=isOpen_lt continuous_const continuous_norm
          filter_upwards [Y64.mem_nhds (by change h39 < ‖γ θ‖;linarith [Y4 θ])] with w hw
          have Y73:=(h43 w hw.le).1;have h30:Q.eval w / w^n ≠ 0:=(by intro h0;rw [h0,zero_sub,norm_neg,norm_one] at Y73;linarith [Y6])
          dsimp [u₁,L_u];rw [Complex.cpow_def_of_ne_zero h30,mul_comm]
        exact hc.congr_of_eventuallyEq h123.symm |>.congr_deriv (by
          have:Complex.exp (L_u (γ θ))=u₁ (γ θ):=by
            have Y73:=(h43 (γ θ) (by linarith [Y4 θ])).1
            have h30:Q.eval (γ θ) / (γ θ)^n ≠ 0:=(by intro h0;rw [h0,zero_sub,norm_neg,norm_one] at Y73;linarith [Y6]);dsimp [u₁,L_u];rw [Complex.cpow_def_of_ne_zero h30,mul_comm]
          rw [this])
      have h124:deriv u₁ (γ θ) / u₁ (γ θ)=deriv L_u (γ θ):=(by rw [hu1_at.deriv,hL_at.deriv];field_simp [hu0]);rw [h124]
      exact (hL_at.scomp θ (hasDerivAt_circleMap 0 h68 θ)).congr_deriv (by
        rw [smul_eq_mul,hL_at.deriv];exact congrArg (· * _) (hasDerivAt_circleMap 0 h68 θ).deriv.symm)
    have hu_cont:Continuous (fun θ=>deriv γ θ*(deriv u₁ (γ θ) / u₁ (γ θ))):=Y12.mul ((continuousOn_univ.mp ((Y45.deriv Y55).continuousOn.comp Y1.continuousOn
        (fun θ _=>by change S+1 < ‖γ θ‖;linarith [Y4 θ]))).div
        (continuousOn_univ.mp (Y45.continuousOn.comp Y1.continuousOn
          (fun θ _=>by change S+1 < ‖γ θ‖;linarith [Y4 θ])))
        (fun θ=>(Y22 (γ θ) (by linarith [Y4 θ])).2.2.2.1))
    have h125:∫ θ in (0 : ℝ)..(2*Real.pi),deriv γ θ*(deriv u₁ (γ θ) / u₁ (γ θ))=0:=by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h122 (hu_cont.intervalIntegrable _ _)]
      have hper : γ (2*Real.pi)=γ 0:=by simp [γ,circleMap,Complex.exp_two_pi_mul_I]
      rw [hper,sub_self]
    have h126:∫ θ in (0 : ℝ)..(2*Real.pi),deriv γ θ*(γ θ)⁻¹=2*Real.pi*I:=by
      have h127:∀ θ : ℝ,deriv γ θ*(γ θ)⁻¹=I:=fun θ=>by
        have hR0:(h68 : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr Y80.ne';have h129:Complex.exp ((θ : ℂ)*I) ≠ 0:=Complex.exp_ne_zero _;dsimp [γ];rw [deriv_circleMap,circleMap_zero];field_simp [hR0,h129]
      simp_rw [h127,intervalIntegral.integral_const,sub_zero,Complex.real_smul];push_cast;ring
    simp_rw [h117];have hinv_cont:Continuous (fun θ=>deriv γ θ*(γ θ)⁻¹):=Y12.mul (Y1.inv₀ fun θ=>norm_ne_zero_iff.mp (by linarith [Y4 θ]));rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hinv_cont.intervalIntegrable _ _) (hu_cont.intervalIntegrable _ _),h126,h125,add_zero]
  rw [tsum_eq_single m h111,h116]
lemma D135 {n : ℕ} (hn:3 ≤ n) {Q : ℂ[X]} (hQ:Q.Monic) (hdQ:Q.natDegree=n) (Y54:Q.coeff (n - 1)=0) (hcrit:∀ z : ℂ,Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {φ G : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb:BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he:∀ w,1 < ‖w‖ → Q.eval (φ w)=w^n)
    (hG:AnalyticAt ℂ G 0) (hG0:G 0=1) (hG' : HasDerivAt G 0 0)
    (hinf:∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹)
    {g : ℂ → ℂ} {c : ℕ → ℂ} {r₀ R₂ : ℝ} (hr₀:1 < r₀) (hR₂:r₀+1 ≤ R₂)
    (hg_diff:DifferentiableOn ℂ g {w : ℂ | r₀ < ‖w‖})
    (hg_sq:∀ w,r₀ < ‖w‖ → g w^2=deriv φ w)
    (hg_cpow:∀ w,R₂ ≤ ‖w‖ → g w=(deriv φ w)^(1 / 2 : ℂ))
    (hc0:c 0=1)
    (hsum:∀ w,r₀ < ‖w‖ → HasSum (fun k : ℕ=>c k*w⁻¹^k) (g w)) :
    Summable (fun j : ℕ=>‖c (j+2)‖^2) ∧ ∑' j : ℕ,‖c (j+2)‖^2 ≤ 2*(n : ℝ):=by
  classical
  have h3:∀ r : ℝ,1 < r → Real.circleAverage (fun z=>‖deriv φ (r • z)‖) 0 1 ≤ 2*(n : ℝ):=by
    intro r hr;have hrp:0 < r:=zero_lt_one.trans hr;let v : ℝ → ℂ:=fun θ=>deriv φ (circleMap 0 r θ)*(circleMap 0 r θ*I)
    have h5:∀ θ : ℝ,circleMap 0 r θ ∈ {w : ℂ | 1 < ‖w‖}:=fun θ=>by
      change 1 < ‖circleMap 0 r θ‖;rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];exact hr
    have hv_cont:Continuous v:=by
      refine Continuous.mul ?_ ((continuous_circleMap 0 r).mul continuous_const)
      exact continuousOn_univ.mp (hφ.deriv.continuousOn.comp (continuous_circleMap 0 r).continuousOn
        (fun θ _=>h5 θ))
    have h6:∀ θ : ℝ,‖v θ‖=r*‖deriv φ (circleMap 0 r θ)‖:=fun θ=>by
      dsimp [v];rw [norm_mul,norm_mul,circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,norm_I,mul_one,mul_one,mul_comm]
    have h7:∀ α : ℝ,∫ θ in (0 : ℝ)..(2*Real.pi),|(v θ*Complex.exp (-(α : ℂ)*I)).re| ≤ 8*(n : ℝ)*r:=by
      intro α
      let f_α : Fin 1 → ℝ → ℝ:=fun _ θ =>
        (φ (circleMap 0 r θ)*Complex.exp (-(α : ℂ)*I)).re
      let f'_α : Fin 1 → ℝ → ℝ:=fun _ θ =>
        (v θ*Complex.exp (-(α : ℂ)*I)).re
      have h8:∀ θ : ℝ,HasDerivAt (f_α 0) (f'_α 0 θ) θ:=fun θ=>by
        have h1:HasDerivAt (fun t=>φ (circleMap 0 r t)) (v θ) θ:=((hφ _ (h5 θ)).differentiableAt.hasDerivAt).comp θ (hasDerivAt_circleMap 0 r θ);exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (h1.mul_const _)
      have Y25:Continuous (f'_α 0):=Complex.continuous_re.comp (hv_cont.mul continuous_const)
      have h9:∀ θ : ℝ,f_α 0 θ ∈ Icc (-2*r) (2*r):=fun θ=>by
        dsimp [f_α]
        have h10:‖φ (circleMap 0 r θ)*Complex.exp (-(α : ℂ)*I)‖ ≤ 2*r:=by
          rw [norm_mul,← Complex.ofReal_neg,norm_exp_ofReal_mul_I,mul_one];have hwc:‖circleMap 0 r θ‖=r:=(by rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one]);exact D131 (by omega) hQ hdQ Y54 hcrit he hr hwc
        have habs:=(Complex.abs_re_le_norm _).trans h10;rw [abs_le] at habs;exact ⟨by linarith [habs.1],by linarith [habs.2]⟩
      let h12:Set ℝ:=Icc (-2*r) (2*r);have h13:volume h12 ≤ ENNReal.ofReal (4*r):=(by dsimp [h12];rw [Real.volume_Icc];exact ENNReal.ofReal_le_ofReal (by linarith))
      let h14 : ℂ:=I*Complex.exp ((α : ℂ)*I);have h15:‖h14‖=1:=(by dsimp [h14];rw [norm_mul,norm_I,norm_exp_ofReal_mul_I,mul_one])
      have h16:h14 ≠ 0:=norm_ne_zero_iff.mp (by rw [h15];norm_num);let Q_rot : ℂ[X]:=C ((h14⁻¹)^n)*Q.comp (C h14*X)
      have h18:(C h14*X).natDegree=1:=by rw [natDegree_C_mul h16,natDegree_X]
      have h17:Q_rot.natDegree=n:=by
        dsimp [Q_rot]
        rw [natDegree_C_mul (pow_ne_zero n (inv_ne_zero h16)),natDegree_comp,hdQ,h18,mul_one]
      have h19:Q_rot.Monic:=by
        rw [Polynomial.Monic,leadingCoeff,h17];dsimp [Q_rot];rw [coeff_C_mul,show n=Q.natDegree*(C h14*X).natDegree by rw [hdQ,h18,mul_one],coeff_comp_degree_mul_degree (by rw [h18];omega)]
        have h21:(C h14*X).leadingCoeff=h14:=(by rw [leadingCoeff,natDegree_C_mul h16,natDegree_X,coeff_C_mul,coeff_X_one,mul_one]);rw [hdQ,h18,mul_one,hQ.leadingCoeff,h21,one_mul,← mul_pow,inv_mul_cancel₀ h16,one_pow]
      have h22:∀ z : ℂ,‖Q_rot.eval z‖=‖Q.eval (h14*z)‖:=fun z=>by
        dsimp [Q_rot];rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,norm_mul,norm_pow,norm_inv,h15,inv_one,one_pow,one_mul]
      have h23:∀ ε : ℝ,0 < ε → ε < Real.pi → ∫ θ in (0 : ℝ)..(2*Real.pi - ε),|f'_α 0 θ| ≤ 8*(n : ℝ)*r:=by
        intro ε hε_pos hε_lt
        have h24:0 < 2*Real.pi - ε:=by linarith [Real.pi_pos]
        have h25:∀ y : ℝ,∃ F:Finset (Fin 1 × ℝ),(∀ k:Fin 1,∀ θ ∈ Icc (0 : ℝ) (2*Real.pi - ε),f_α k θ=y → (k,θ) ∈ F) ∧ F.card ≤ 2*n:=by
          intro y;let P_line:=D127 Q_rot n (-y) r;obtain ⟨hPm,hPd,h71,_,_⟩:=D128 (by omega:1 ≤ n) h19 h17 (-y) r;have h26:P_line ≠ 0:=hPm.ne_zero;let Y42:Finset ℝ:=P_line.roots.toFinset
          let Y65 : ℝ → Finset (Fin 1 × ℝ):=fun t =>
            let z:=h14*((t : ℂ)+((-y : ℝ) : ℂ)*I)
            if h:∃ θ ∈ Icc (0 : ℝ) (2*Real.pi - ε),φ (circleMap 0 r θ)=z
            then {(0,Classical.choose h)} else ∅
          refine ⟨Y42.biUnion Y65,?_,?_⟩
          · intro k θ hθ hfk
            have hk0:k=0:=Fin.eq_zero k;subst hk0;let t : ℝ:=(φ (circleMap 0 r θ)*Complex.exp (-(α : ℂ)*I)).im
            have hz_eq : φ (circleMap 0 r θ)=h14*((t : ℂ)+((-y : ℝ) : ℂ)*I):=by
              have h28:h14*((t : ℂ)+((-y : ℝ) : ℂ)*I)=((y : ℂ)+(t : ℂ)*I)*Complex.exp ((α : ℂ)*I):=(by dsimp [h14];push_cast;ring_nf;rw [Complex.I_sq];ring);rw [h28]
              have h29 : φ (circleMap 0 r θ)*Complex.exp (-(α : ℂ)*I)=(y : ℂ)+(t : ℂ)*I:=by
                apply Complex.ext
                · simpa [f_α,t] using hfk
                · simp [t]
              calc φ (circleMap 0 r θ)
                  = (φ (circleMap 0 r θ)*Complex.exp (-(α : ℂ)*I))*Complex.exp ((α : ℂ)*I):=by rw [mul_assoc,← Complex.exp_add];simp
                _ = ((y : ℂ)+(t : ℂ)*I)*Complex.exp ((α : ℂ)*I):=by
                      rw [h29]
            have h30:t ∈ Y42:=(by dsimp [Y42];rw [Multiset.mem_toFinset,mem_roots h26,IsRoot,h71 t,h22,← hz_eq,he _ (h5 θ),norm_pow,circleMap_zero,norm_mul,norm_real,norm_of_nonneg hrp.le,norm_exp_ofReal_mul_I,mul_one];ring);have hex_θ : ∃ θ' ∈ Icc (0 : ℝ) (2*Real.pi - ε),φ (circleMap 0 r θ')=h14*((t : ℂ)+((-y : ℝ) : ℂ)*I):=⟨θ,hθ,hz_eq⟩;have hchosen:=Classical.choose_spec hex_θ
            have Y67:Classical.choose hex_θ=θ:=by
              have h31:=hb.injOn (h5 (Classical.choose hex_θ)) (h5 θ) (hchosen.2.trans hz_eq.symm);have h32:Complex.exp (((Classical.choose hex_θ : ℝ) : ℂ)*I)=Complex.exp ((θ : ℂ)*I):=(by have h1:=congrArg (fun z : ℂ=>(r⁻¹ : ℂ)*z) h31;rw [circleMap_zero,circleMap_zero] at h1;have hr0:(r : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hrp.ne';field_simp [hr0] at h1;simpa only [mul_comm] using h1)
              exact D119 h32
                (abs_lt.mpr ⟨by linarith [hchosen.1.1,hθ.2],by linarith [hchosen.1.2,hθ.1]⟩)
            refine Finset.mem_biUnion.mpr ⟨t,h30,?_⟩;dsimp only [Y65];rw [dif_pos hex_θ,Y67];exact Finset.mem_singleton_self _
          · calc (Y42.biUnion Y65).card
                ≤ ∑ t ∈ Y42,(Y65 t).card:=Finset.card_biUnion_le
              _ ≤ ∑ _ ∈ Y42,1:=Finset.sum_le_sum fun t _=>by
                  dsimp [Y65];split_ifs <;> simp
              _ = Y42.card:=by simp
              _ ≤ P_line.natDegree:=(Multiset.toFinset_card_le _).trans (card_roots' _)
              _ = 2*n:=hPd
        have h34:=EP.D93 h24 (by norm_num:1 ≤ 1) (fun _ θ _=>h8 θ) (fun _=>Y25.continuousOn) measurableSet_Icc
          (by positivity:0 ≤ 4*r) h13 (fun _ θ _=>h9 θ) h25
        simp only [Fin.sum_univ_one,Nat.cast_mul,Nat.cast_ofNat] at h34;linarith
      have h35:Tendsto (fun k : ℕ=>∫ θ in (0 : ℝ)..(2*Real.pi - 1 / ((k : ℝ)+2)),|f'_α 0 θ|) atTop (𝓝 (∫ θ in (0 : ℝ)..(2*Real.pi),|f'_α 0 θ|)):=by
        have hcont_I:Continuous (fun b : ℝ=>∫ θ in (0 : ℝ)..b,|f'_α 0 θ|):=intervalIntegral.continuous_primitive (fun a b=>(continuous_abs.comp Y25).intervalIntegrable (μ:=volume) a b) 0;have ht:Tendsto (fun k : ℕ=>2*Real.pi - 1 / ((k : ℝ)+2)) atTop (𝓝 (2*Real.pi)):=(by have h0:Tendsto (fun k : ℕ=>1 / ((k : ℝ)+2)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds);simpa using tendsto_const_nhds.sub h0)
        exact hcont_I.continuousAt.tendsto.comp ht
      refine le_of_tendsto h35 (Eventually.of_forall fun k=>?_);refine h23 (1 / ((k : ℝ)+2)) (by positivity) ?_
      have hk2:(2 : ℝ) ≤ (k : ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
      have h1:(1 : ℝ) / ((k : ℝ)+2) ≤ 1 / 2:=(by rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith);linarith [Real.pi_gt_three]
    have h4:4*∫ θ in (0 : ℝ)..(2*Real.pi),‖v θ‖=∫ θ in (0 : ℝ)..(2*Real.pi),∫ α in (0 : ℝ)..(2*Real.pi),|(v θ*Complex.exp (-(α : ℂ)*I)).re| :=(by rw [← intervalIntegral.integral_const_mul];exact intervalIntegral.integral_congr fun θ _=>D132 (v θ))
    have h37:∫ θ in (0 : ℝ)..(2*Real.pi),∫ α in (0 : ℝ)..(2*Real.pi),|(v θ*Complex.exp (-(α : ℂ)*I)).re|=∫ α in (0 : ℝ)..(2*Real.pi),∫ θ in (0 : ℝ)..(2*Real.pi),|(v θ*Complex.exp (-(α : ℂ)*I)).re| :=by
      have hF_cont:Continuous (Function.uncurry fun (θ α : ℝ)=> |(v θ*Complex.exp (-(α : ℂ)*I)).re|):=by
        refine continuous_abs.comp (Complex.continuous_re.comp ?_)
        exact (hv_cont.comp continuous_fst).mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).neg.mul continuous_const))
      have h38:Integrable (Function.uncurry fun (θ α : ℝ)=> |(v θ*Complex.exp (-(α : ℂ)*I)).re|) ((volume.restrict (Ioc 0 (2*Real.pi))).prod (volume.restrict (Ioc 0 (2*Real.pi)))):=by
        have h39:(Ioc 0 (2*Real.pi)) ×ˢ (Ioc 0 (2*Real.pi)) ⊆
            (Icc 0 (2*Real.pi)) ×ˢ (Icc 0 (2*Real.pi)) :=
          Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
        have hc:=(hF_cont.continuousOn.integrableOn_compact (μ:=(volume : Measure ℝ).prod volume)
          (isCompact_Icc.prod isCompact_Icc)).mono_set h39
        rw [Measure.prod_restrict];exact hc
      simp_rw [intervalIntegral.integral_of_le (by positivity:(0 : ℝ) ≤ 2*Real.pi)];exact integral_integral_swap h38
    have h40:∫ α in (0 : ℝ)..(2*Real.pi),∫ θ in (0 : ℝ)..(2*Real.pi),|(v θ*Complex.exp (-(α : ℂ)*I)).re| ≤ ∫ _ in (0 : ℝ)..(2*Real.pi),(8*(n : ℝ)*r):=by
      have h41:Continuous (Function.uncurry fun (α θ : ℝ)=> |(v θ*Complex.exp (-(α : ℂ)*I)).re|):=continuous_abs.comp (Complex.continuous_re.comp ((hv_cont.comp continuous_snd).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const))))
      have hcont_inner:Continuous (fun (α : ℝ)=>∫ θ in (0 : ℝ)..(2*Real.pi),|(v θ*Complex.exp (-(α : ℂ)*I)).re|):=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h41 0 (2*Real.pi);refine intervalIntegral.integral_mono_on (by positivity) (hcont_inner.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun α _=>h7 α
    have h42:∫ _ in (0 : ℝ)..(2*Real.pi),(8*(n : ℝ)*r)=16*Real.pi*(n : ℝ)*r:=(by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul];ring);have h43:∫ θ in (0 : ℝ)..(2*Real.pi),‖v θ‖ ≤ 4*Real.pi*(n : ℝ)*r:=(by linarith [h4,h37,h40,h42]);have h44:Real.circleAverage (fun z=>‖deriv φ (r • z)‖) 0 1=(2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),‖deriv φ (circleMap 0 r θ)‖:=(by rw [Real.circleAverage_def,smul_eq_mul];congr 1;refine intervalIntegral.integral_congr fun θ _=>?_;congr 1;simp [circleMap,Complex.real_smul,mul_comm]);have h45:∫ θ in (0 : ℝ)..(2*Real.pi),‖v θ‖=r*∫ θ in (0 : ℝ)..(2*Real.pi),‖deriv φ (circleMap 0 r θ)‖:=(by rw [← intervalIntegral.integral_const_mul];exact intervalIntegral.integral_congr fun θ _=>h6 θ);rw [h44]
    have h46:∫ θ in (0 : ℝ)..(2*Real.pi),‖deriv φ (circleMap 0 r θ)‖ ≤ 4*Real.pi*(n : ℝ):=(by nlinarith [h43,h45])
    calc (2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),‖deriv φ (circleMap 0 r θ)‖
        ≤ (2*Real.pi)⁻¹*(4*Real.pi*(n : ℝ)):=mul_le_mul_of_nonneg_left h46 (by positivity)
      _ = 2*(n : ℝ):=by field_simp [Real.pi_ne_zero];ring
  have h47:∀ N : ℕ,∑ j ∈ range N,‖c (j+2)‖^2 ≤ 2*(n : ℝ):=by
    intro N
    have h48:∀ m : ℕ,∑ j ∈ range N,‖c (j+2)‖^2*((1 : ℝ)+1 / ((m : ℝ)+1))⁻¹^(2*(j+2)) ≤ 2*(n : ℝ):=by
      intro m;let r_m : ℝ:=1+1 / ((m : ℝ)+2);let r : ℝ:=1+1 / ((m : ℝ)+1)
      have Y91:1 < r_m:=by dsimp [r_m];linarith [show (0 : ℝ) < 1 / ((m : ℝ)+2) by positivity]
      have h49:r_m < r:=(by dsimp [r_m,r];have:1 / ((m : ℝ)+2) < 1 / ((m : ℝ)+1):=one_div_lt_one_div_of_lt (by positivity) (by linarith);linarith)
      have h50:1 < r:=Y91.trans h49;have hrp:0 < r:=zero_lt_one.trans h50;obtain ⟨gm,R2m,h72,h73,h74,h75,cm,hcm0,h76⟩:=EP.D86 (by omega) hφ he hG hG0 hinf Y91
      have h51:∀ k : ℕ,cm k=c k:=fun k=>by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exact hcm0.trans hc0.symm
        · let h52 : ℝ:=∑ i ∈ range (n+1),‖Q.coeff i‖+1
          have h1:=D134 hn hk_pos hQ hdQ hφ hb.surjOn he hG hG0 hinf
            Y91 h72 h73 h75 h76 (le_refl h52)
          have h2:=D134 hn hk_pos hQ hdQ hφ hb.surjOn he hG hG0 hinf
            hr₀ hR₂ hg_diff hg_cpow hsum (le_refl h52)
          have heq:=h1.symm.trans h2;have h54:(2*(Real.pi : ℂ)*I) ≠ 0:=(by simp [Real.pi_ne_zero,Complex.I_ne_zero])
          exact mul_right_cancel₀ h54 heq
      let h55 : ℝ:=(r_m+r) / 2
      have h56:r_m < h55:=by dsimp [h55];linarith
      have h57:h55 < r:=by dsimp [h55];linarith
      have Y34:0 < h55:=by linarith [Y91]
      have h58:Summable (fun k : ℕ=>c k*((h55⁻¹ : ℝ) : ℂ)^k):=by
        have hs:=(h76 (h55 : ℂ) (by
          rw [norm_real,norm_of_nonneg Y34.le];exact h56)).summable
        exact hs.congr fun k=>by rw [h51 k,Complex.ofReal_inv]
      obtain ⟨M,_,h77⟩:=D120 Y34 h58;let b : ℕ → ℂ:=fun k=>c k*(r⁻¹ : ℂ)^k
      have h59:Summable (fun k=>‖b k‖):=by
        let q : ℝ:=h55 / r;have h60:0 ≤ q:=div_nonneg Y34.le hrp.le;have h61:q < 1:=(div_lt_one hrp).mpr h57
        refine ((summable_geometric_of_lt_one h60 h61).mul_left M).of_nonneg_of_le
          (fun _=>norm_nonneg _) fun k=>?_
        dsimp [b];rw [norm_mul,norm_pow,norm_inv,norm_real,norm_of_nonneg hrp.le]
        calc ‖c k‖*r⁻¹^k ≤ (M*h55^k)*r⁻¹^k :=
              mul_le_mul_of_nonneg_right (h77 k) (by positivity)
          _ = M*q^k:=by simp only [q,div_eq_mul_inv,mul_pow];ring
      have h62:∀ z : ℂ,‖z‖=1 → HasSum (fun k : ℕ=>b k*z^k) (gm (r • z⁻¹)):=by
        intro z hz;have h63:r_m < ‖r • z⁻¹‖:=(by simpa [Complex.real_smul,norm_of_nonneg hrp.le,hz] using h49);have hs:=h76 (r • z⁻¹) h63;refine hs.congr_fun fun k=>?_;rw [h51 k];dsimp [b];simp only [Complex.real_smul,mul_inv,inv_inv,mul_pow];ring
      have Y24:=EP.D83 h59 h62
      have h64:Real.circleAverage (fun z=>‖gm (r • z⁻¹)‖^2) 0 1=Real.circleAverage (fun z=>‖deriv φ (r • z)‖) 0 1:=by
        have h65:Real.circleAverage (fun z=>‖gm (r • z⁻¹)‖^2) 0 1=Real.circleAverage (fun z=>‖deriv φ (r • z⁻¹)‖) 0 1:=by
          refine Real.circleAverage_congr_sphere fun z hz=>?_;rw [Metric.mem_sphere,dist_zero_right] at hz;have h63:r_m < ‖r • z⁻¹‖:=(by simpa [Complex.real_smul,norm_of_nonneg hrp.le,hz] using h49);rw [← norm_pow,h74 (r • z⁻¹) h63]
        rw [h65,Real.circleAverage_def,Real.circleAverage_def];congr 1
        have h66:∀ θ : ℝ,(circleMap 0 1 θ)⁻¹=circleMap 0 1 (-θ):=fun θ=>by
          simp [circleMap,Complex.exp_neg]
        simp only [zero_add,h66];rw [intervalIntegral.integral_comp_neg (fun θ=>‖deriv φ (r • circleMap 0 1 θ)‖),neg_zero]
        have hP:Function.Periodic (fun θ : ℝ=>‖deriv φ (r • circleMap 0 1 θ)‖) (2*Real.pi):=by
          intro θ;have:circleMap 0 1 (θ+2*Real.pi)=circleMap 0 1 θ:=(by simp [circleMap,add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]);simp only [this]
        have hper0:=hP.intervalIntegral_add_eq (-(2*Real.pi)) 0;rw [neg_add_cancel,zero_add] at hper0;exact hper0
      rw [h64] at Y24
      have hsum_le_avg:∑ j ∈ range N,‖b (j+2)‖^2 ≤ Real.circleAverage (fun z=>‖deriv φ (r • z)‖) 0 1:=by
        let T:=(range N).image (fun j=>j+2);have h67:∑ j ∈ range N,‖b (j+2)‖^2=∑ k ∈ T,‖b k‖^2:=(by rw [Finset.sum_image (fun a _ b _ h=>by omega)])
        rw [h67];exact Y24.summable.sum_le_tsum T (fun _ _=>sq_nonneg _) |>.trans_eq Y24.tsum_eq
      have h68:∑ j ∈ range N,‖b (j+2)‖^2=∑ j ∈ range N,‖c (j+2)‖^2*r⁻¹^(2*(j+2)):=(by refine sum_congr rfl fun j _=>?_;dsimp [b];rw [norm_mul,norm_pow,norm_inv,norm_real,norm_of_nonneg hrp.le,mul_pow,← pow_mul,mul_comm (j+2) 2]);rw [← h68];exact hsum_le_avg.trans (h3 r h50)
    have h69:Tendsto (fun m : ℕ =>
        ∑ j ∈ range N,‖c (j+2)‖^2*((1 : ℝ)+1 / ((m : ℝ)+1))⁻¹^(2*(j+2)))
        atTop (𝓝 (∑ j ∈ range N,‖c (j+2)‖^2)):=by
      have h1:Tendsto (fun m : ℕ=>((1 : ℝ)+1 / ((m : ℝ)+1))⁻¹) atTop (𝓝 1):=(by simpa using (D121 1).inv₀ one_ne_zero)
      have hsum:Tendsto (fun m : ℕ=>∑ j ∈ range N,‖c (j+2)‖^2*(((1 : ℝ)+1 / ((m : ℝ)+1))⁻¹)^(2*(j+2))) atTop (𝓝 (∑ j ∈ range N,‖c (j+2)‖^2*(1 : ℝ)^(2*(j+2)))):=tendsto_finset_sum (range N) fun j _ =>
        tendsto_const_nhds.mul (h1.pow (2*(j+2)))
      simpa using hsum
    exact le_of_tendsto h69 (Eventually.of_forall h48)
  exact ⟨summable_of_sum_range_le (fun _=>sq_nonneg _) h47,Real.tsum_le_of_sum_range_le (fun _=>sq_nonneg _) h47⟩
end AreaAndUniversalEnergy
section HolomorphicAndRescaling
open MH EP
noncomputable def D136 (Q : ℂ[X]) (n m : ℕ) (z : ℂ) : ℂ:=z^(m - 1)*(Q.eval z / z^n)^((2*(m : ℂ) - n - 1) / (2*n))*(Q.derivative.eval z / ((n : ℂ)*z^(n - 1)))^(1 / 2 : ℂ)
noncomputable def c_fn {n : ℕ} (a : ℂ → Fin (n - 1) → ℂ) (Y0 : ℝ) (β : ℂ) (m : ℕ) : ℂ:=if m=0 then 1
  else (2*Real.pi*I)⁻¹*circleIntegral (D136 (D0 (a β)) n m) 0 Y0
lemma D137 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) {R_coeff : ℝ} (hR:0 ≤ R_coeff) (ha:‖a‖ ≤ R_coeff):∑ k ∈ range n,‖(D0 a).coeff k‖ ≤ (n : ℝ)*R_coeff:=by
  calc ∑ k ∈ range n,‖(D0 a).coeff k‖
      ≤ ∑ _ ∈ range n,R_coeff:=by
          refine Finset.sum_le_sum fun k hk=>?_;have hk':=mem_range.mp hk;rw [D2 hn]
          split_ifs with h1 h2
          · omega
          · exact (norm_le_pi_norm a ⟨k,h2⟩).trans ha
          · simpa using hR
    _ = (n : ℝ)*R_coeff:=by simp [sum_const,nsmul_eq_mul]
lemma D138 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) {R_coeff : ℝ} (hR:0 ≤ R_coeff) (ha:‖a‖ ≤ R_coeff) {z : ℂ} (hz:1 ≤ ‖z‖):‖(D0 a).eval z / z^n - 1‖ ≤ ((n : ℝ)*R_coeff) / ‖z‖:=by
  have hm:=D4 hn a;have hd:=D3 hn a
  exact (D76 (by omega) hm hd hz).trans
    (div_le_div_of_nonneg_right (D137 hn a hR ha) (by linarith))
lemma D139 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) {R_coeff : ℝ} (hR:0 ≤ R_coeff) (ha:‖a‖ ≤ R_coeff) {z : ℂ} (hz:1 ≤ ‖z‖):‖(D0 a).derivative.eval z / ((n : ℂ)*z^(n - 1)) - 1‖ ≤ ((n : ℝ)*R_coeff) / ‖z‖:=by
  have Y5:0 < ‖z‖:=by linarith
  have h0:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have h1:z^(n - 1) ≠ 0:=pow_ne_zero (n - 1) h0;have h2:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have hm:=D4 hn a;have hd:=D3 hn a
  have h3:(D0 a).derivative.eval z=(n : ℂ)*z^(n - 1)+∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*(D0 a).coeff (k+1)*z^k:=by
    have h4:(D0 a).derivative.natDegree ≤ n - 1:=by
      calc (D0 a).derivative.natDegree ≤ (D0 a).natDegree - 1:=natDegree_derivative_le (D0 a)
        _ = n - 1:=by rw [hd]
    rw [eval_eq_sum_range' (lt_of_le_of_lt h4 (Nat.lt_succ_self (n - 1))),Finset.sum_range_succ]
    have h5:(D0 a).derivative.coeff (n - 1)=(n : ℂ):=by
      rw [coeff_derivative]
      have h6:(D0 a).coeff n=1:=by simpa [leadingCoeff,hd] using hm.leadingCoeff
      rw [show n - 1+1=n by omega,h6,← Nat.cast_succ,Nat.succ_eq_add_one,show n - 1+1=n by omega,one_mul]
    rw [h5,add_comm];congr 1;refine sum_congr rfl fun k _=>?_;rw [coeff_derivative];push_cast;ring
  have h7:(D0 a).derivative.eval z / ((n : ℂ)*z^(n - 1)) - 1=(∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*(D0 a).coeff (k+1)*z^k) / ((n : ℂ)*z^(n - 1)):=(by rw [h3,add_div,div_self (mul_ne_zero h2 h1),add_sub_cancel_left]);rw [h7,norm_div,norm_mul,Complex.norm_natCast,norm_pow]
  have h8:‖∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*(D0 a).coeff (k+1)*z^k‖ ≤ (n : ℝ)*((n : ℝ)*R_coeff)*‖z‖^(n - 2):=by
    calc ‖∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*(D0 a).coeff (k+1)*z^k‖
        ≤ ∑ k ∈ range (n - 1),‖((k+1 : ℕ) : ℂ)*(D0 a).coeff (k+1)*z^k‖:=norm_sum_le _ _
      _ ≤ ∑ k ∈ range (n - 1),(n : ℝ)*‖(D0 a).coeff (k+1)‖*‖z‖^(n - 2):=by
          refine Finset.sum_le_sum fun k hk=>?_;have hk':=mem_range.mp hk;rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
          have h9:((k+1 : ℕ) : ℝ) ≤ (n : ℝ):=by exact_mod_cast (by omega:k+1 ≤ n)
          have h10:‖z‖^k ≤ ‖z‖^(n - 2):=pow_le_pow_right₀ hz (by omega);gcongr
      _ ≤ (n : ℝ)*((n : ℝ)*R_coeff)*‖z‖^(n - 2):=by
          rw [← Finset.sum_mul,← Finset.mul_sum]
          have h11:∑ k ∈ range (n - 1),‖(D0 a).coeff (k+1)‖ ≤ (n : ℝ)*R_coeff:=by
            have hle:∑ k ∈ range (n - 1),‖(D0 a).coeff (k+1)‖=∑ j ∈ Ico 1 n,‖(D0 a).coeff j‖:=by
              refine Finset.sum_bij (fun k _=>k+1) ?_ ?_ ?_ ?_
              · intro k hk;exact mem_Ico.mpr ⟨by omega,by have:=mem_range.mp hk;omega⟩
              · intro a₁ _ a₂ _ h;omega
              · intro j hj;exact ⟨j - 1,mem_range.mpr (by have:=mem_Ico.mp hj;omega),
                  by have:=mem_Ico.mp hj;omega⟩
              · intro _ _;rfl
            rw [hle]
            exact (Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj=>mem_range.mpr (mem_Ico.mp hj).2)
              (fun _ _ _=>norm_nonneg _)).trans (D137 hn a hR ha)
          gcongr
  have Y27:(0 : ℝ) < (n : ℝ):=by exact_mod_cast (by omega:0 < n)
  have h13:‖z‖^(n - 1)=‖z‖*‖z‖^(n - 2):=(by rw [← pow_succ',show n - 2+1=n - 1 by omega])
  calc ‖∑ k ∈ range (n - 1),((k+1 : ℕ) : ℂ)*(D0 a).coeff (k+1)*z^k‖ /
          ((n : ℝ)*‖z‖^(n - 1))
      ≤ ((n : ℝ)*((n : ℝ)*R_coeff)*‖z‖^(n - 2)) / ((n : ℝ)*‖z‖^(n - 1)):=by gcongr
    _ = ((n : ℝ)*R_coeff) / ‖z‖:=by
        rw [h13];field_simp [Y27.ne',Y5.ne',(pow_pos Y5 (n - 2)).ne']
lemma D140 {n : ℕ} (hn:2 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (ha_diff:DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20))) (m : ℕ) :
    DifferentiableOn ℂ (fun β=>c_fn a ((n : ℝ)*R_coeff+3) β m) (ball (0 : ℂ) (11 / 20)):=by
  by_cases h0:m=0
  · subst h0;simp [c_fn,differentiableOn_const]
  let h3 : ℝ:=(n : ℝ)*R_coeff+3
  have Y48:0 < h3:=by dsimp [h3];positivity
  have h4:1 ≤ h3:=(by dsimp [h3];linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hR_pos.le]);have ha_ana:AnalyticOnNhd ℂ a (ball (0 : ℂ) (11 / 20)):=ha_diff.analyticOnNhd isOpen_ball;intro β₀ hβ₀;obtain ⟨δ,Y15,hδ_sub⟩:=Metric.isOpen_iff.mp isOpen_ball β₀ hβ₀;let δ₀ : ℝ:=δ / 2;have Y39:0 < δ₀:=half_pos Y15
  have h5:closedBall β₀ δ₀ ⊆ ball (0 : ℂ) (11 / 20):=fun β hβ =>
    hδ_sub (mem_ball.mpr ((mem_closedBall.mp hβ).trans_lt (half_lt_self Y15)))
  have h6:closedBall β₀ δ₀ ⊆ closedBall (0 : ℂ) (11 / 20):=fun β hβ =>
    ball_subset_closedBall (h5 hβ)
  let γ : ℝ → ℂ:=circleMap 0 h3
  have Y8:∀ θ : ℝ,‖γ θ‖=h3:=fun θ=>by
    dsimp [γ];rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg Y48.le,norm_exp_ofReal_mul_I,mul_one]
  have Y50:∀ θ : ℝ,γ θ ≠ 0:=fun θ=>norm_ne_zero_iff.mp (by rw [Y8 θ];exact Y48.ne')
  have h7:((n : ℝ)*R_coeff) / h3 < 1:=(by rw [div_lt_one Y48];dsimp [h3];linarith);let α₁ : ℂ:=(2*(m : ℂ) - n - 1) / (2*n);let α₂ : ℂ:=1 / 2;let qE : ℂ → ℝ → ℂ:=fun β θ=>(D0 (a β)).eval (γ θ) / (γ θ)^n
  let qE' : ℂ → ℝ → ℂ:=fun β θ =>
    (∑ k:Fin (n - 1),deriv a β k*(γ θ)^(k : ℕ)) / (γ θ)^n
  let qD : ℂ → ℝ → ℂ:=fun β θ=>(D0 (a β)).derivative.eval (γ θ) / ((n : ℂ)*(γ θ)^(n - 1))
  let qD' : ℂ → ℝ → ℂ:=fun β θ =>
    (∑ k:Fin (n - 1),((k : ℕ) : ℂ)*deriv a β k*(γ θ)^((k : ℕ) - 1)) / ((n : ℂ)*(γ θ)^(n - 1))
  let F : ℂ → ℝ → ℂ:=fun β θ =>
    deriv γ θ*((γ θ)^(m - 1)*(qE β θ)^α₁*(qD β θ)^α₂)
  let F' : ℂ → ℝ → ℂ:=fun β θ =>
    deriv γ θ*((γ θ)^(m - 1)*((α₁*(qE β θ)^(α₁ - 1)*qE' β θ)*(qD β θ)^α₂+(qE β θ)^α₁*(α₂*(qD β θ)^(α₂ - 1)*qD' β θ)))
  have h8:∀ β ∈ closedBall β₀ δ₀,∀ θ : ℝ,qE β θ ∈ Complex.slitPlane:=fun β hβ θ=>by
    dsimp [qE];refine D75 ?_
    calc ‖(D0 (a β)).eval (γ θ) / (γ θ)^n - 1‖
        ≤ ((n : ℝ)*R_coeff) / ‖γ θ‖:=D138 hn (a β) hR_pos.le (ha_bd β (h6 hβ)) (by rw [Y8 θ];exact h4)
      _ = ((n : ℝ)*R_coeff) / h3:=by rw [Y8 θ]
      _ < 1:=h7
  have h9:∀ β ∈ closedBall β₀ δ₀,∀ θ : ℝ,qD β θ ∈ Complex.slitPlane:=fun β hβ θ=>by
    dsimp [qD];refine D75 ?_
    calc ‖(D0 (a β)).derivative.eval (γ θ) / ((n : ℂ)*(γ θ)^(n - 1)) - 1‖
        ≤ ((n : ℝ)*R_coeff) / ‖γ θ‖:=D139 hn (a β) hR_pos.le (ha_bd β (h6 hβ)) (by rw [Y8 θ];exact h4)
      _ = ((n : ℝ)*R_coeff) / h3:=by rw [Y8 θ]
      _ < 1:=h7
  have h10:∀ β θ,qE β θ=(1 : ℂ)+(∑ k:Fin (n - 1),a β k*(γ θ)^(k : ℕ)) / (γ θ)^n:=fun β θ=>by
    dsimp [qE,D0];simp only [eval_add,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C];rw [add_div,div_self (pow_ne_zero n (Y50 θ))]
  have h11:∀ β θ,qD β θ=(1 : ℂ)+(∑ k:Fin (n - 1),((k : ℕ) : ℂ)*a β k*(γ θ)^((k : ℕ) - 1)) / ((n : ℂ)*(γ θ)^(n - 1)):=fun β θ=>by
    dsimp [qD,D0];rw [derivative_add,derivative_X_pow,Polynomial.derivative_sum];simp_rw [Polynomial.derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow];simp only [eval_add,eval_mul,eval_natCast,eval_pow,eval_X,eval_finsetSum,eval_C];have h12:(γ θ)^(n - 1) ≠ 0:=pow_ne_zero (n - 1) (Y50 θ);have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);rw [add_div,div_self (mul_ne_zero hn0 h12)];congr 2
    refine sum_congr rfl fun k _=>by ring
  have h14:∀ β ∈ closedBall β₀ δ₀,∀ θ : ℝ,HasDerivAt (fun b=>qE b θ) (qE' β θ) β:=by
    intro β hβ θ;have h15:HasDerivAt a (deriv a β) β:=(ha_diff β (h5 hβ)).differentiableAt (isOpen_ball.mem_nhds (h5 hβ)) |>.hasDerivAt
    have h16:∀ k:Fin (n - 1),HasDerivAt (fun b=>a b k) (deriv a β k) β:=fun k =>
      ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (n - 1)=>ℂ) k).hasFDerivAt.comp_hasDerivAt β h15)
    have hsum:HasDerivAt (fun b=>∑ k:Fin (n - 1),a b k*(γ θ)^(k : ℕ)) (∑ k:Fin (n - 1),deriv a β k*(γ θ)^(k : ℕ)) β:=HasDerivAt.fun_sum fun k _=>(h16 k).mul_const _
    have heq:(fun b=>qE b θ)=fun b =>
        (1 : ℂ)+(∑ k:Fin (n - 1),a b k*(γ θ)^(k : ℕ)) / (γ θ)^n :=
      funext fun b=>h10 b θ
    rw [heq];exact ((hsum.div_const _).const_add 1)
  have h18:∀ β ∈ closedBall β₀ δ₀,∀ θ : ℝ,HasDerivAt (fun b=>qD b θ) (qD' β θ) β:=by
    intro β hβ θ;have h15:HasDerivAt a (deriv a β) β:=(ha_diff β (h5 hβ)).differentiableAt (isOpen_ball.mem_nhds (h5 hβ)) |>.hasDerivAt
    have h16:∀ k:Fin (n - 1),HasDerivAt (fun b=>a b k) (deriv a β k) β:=fun k =>
      ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (n - 1)=>ℂ) k).hasFDerivAt.comp_hasDerivAt β h15)
    have hsum:HasDerivAt (fun b=>∑ k:Fin (n - 1),((k : ℕ) : ℂ)*a b k*(γ θ)^((k : ℕ) - 1)) (∑ k:Fin (n - 1),((k : ℕ) : ℂ)*deriv a β k*(γ θ)^((k : ℕ) - 1)) β:=HasDerivAt.fun_sum fun k _=>((h16 k).const_mul _).mul_const _
    have heq:(fun b=>qD b θ)=fun b =>
        (1 : ℂ)+(∑ k:Fin (n - 1),((k : ℕ) : ℂ)*a b k*(γ θ)^((k : ℕ) - 1)) / ((n : ℂ)*(γ θ)^(n - 1)) :=
      funext fun b=>h11 b θ
    rw [heq];exact ((hsum.div_const _).const_add 1)
  have h19:∀ β ∈ ball β₀ δ₀,∀ θ : ℝ,HasDerivAt (fun b=>F b θ) (F' β θ) β:=(by intro β hβ θ;have h20:=ball_subset_closedBall hβ;have h1:=((h14 β h20 θ).cpow_const (c:=α₁) (h8 β h20 θ));have h2:=((h18 β h20 θ).cpow_const (c:=α₂) (h9 β h20 θ));exact (((h1.mul h2).const_mul ((γ θ)^(m - 1))).const_mul (deriv γ θ)).congr_of_eventuallyEq (Eventually.of_forall fun b=>by dsimp [F];ring));have Y1:Continuous γ:=continuous_circleMap 0 h3
  have Y12:Continuous (deriv γ):=(by rw [show deriv γ = fun θ => circleMap 0 h3 θ * I from funext fun θ => deriv_circleMap 0 h3 θ];exact (continuous_circleMap 0 h3).mul continuous_const);have ha_cont:ContinuousOn a (closedBall β₀ δ₀):=ha_diff.continuousOn.mono h5;have hda_cont:ContinuousOn (deriv a) (closedBall β₀ δ₀):=ha_ana.deriv.continuousOn.mono h5;let h21:Set (ℂ × ℝ):=closedBall β₀ δ₀ ×ˢ Icc 0 (2*Real.pi);have hP_compact:IsCompact h21:=(isCompact_closedBall β₀ δ₀).prod isCompact_Icc
  have h22:ContinuousOn (fun p : ℂ × ℝ=>qE p.1 p.2) h21:=by
    have heq:(fun p : ℂ × ℝ=>qE p.1 p.2)=fun p =>
        (1 : ℂ)+(∑ k:Fin (n - 1),a p.1 k*(γ p.2)^(k : ℕ)) / (γ p.2)^n:=by
      ext p;exact h10 p.1 p.2
    rw [heq]
    refine continuousOn_const.add ((continuousOn_finset_sum _ fun k _=>?_).div
      ((Y1.comp continuous_snd).continuousOn.pow n) (fun p _=>pow_ne_zero n (Y50 p.2)))
    exact (continuousOn_pi.mp (ha_cont.comp continuousOn_fst fun p (hp : p ∈ h21)=>hp.1) k).mul
      ((Y1.comp continuous_snd).continuousOn.pow _)
  have h23:ContinuousOn (fun p : ℂ × ℝ=>qD p.1 p.2) h21:=by
    have heq:(fun p : ℂ × ℝ=>qD p.1 p.2)=fun p =>
        (1 : ℂ)+(∑ k:Fin (n - 1),((k : ℕ) : ℂ)*a p.1 k*(γ p.2)^((k : ℕ) - 1)) / ((n : ℂ)*(γ p.2)^(n - 1)):=by
      ext p;exact h11 p.1 p.2
    rw [heq]
    refine continuousOn_const.add ((continuousOn_finset_sum _ fun k _=>?_).div
      (continuousOn_const.mul ((Y1.comp continuous_snd).continuousOn.pow (n - 1)))
      (fun p _=>mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero (n - 1) (Y50 p.2))))
    exact (continuousOn_const.mul (continuousOn_pi.mp (ha_cont.comp continuousOn_fst fun p (hp : p ∈ h21)=>hp.1) k)).mul
      ((Y1.comp continuous_snd).continuousOn.pow _)
  have h24:ContinuousOn (fun p : ℂ × ℝ=>qE' p.1 p.2) h21:=by
    dsimp [qE']
    refine (continuousOn_finset_sum _ fun k _=>?_).div
      ((Y1.comp continuous_snd).continuousOn.pow n) (fun p _=>pow_ne_zero n (Y50 p.2))
    exact (continuousOn_pi.mp (hda_cont.comp continuousOn_fst fun p (hp : p ∈ h21)=>hp.1) k).mul
      ((Y1.comp continuous_snd).continuousOn.pow _)
  have h25:ContinuousOn (fun p : ℂ × ℝ=>qD' p.1 p.2) h21:=by
    dsimp [qD']
    refine (continuousOn_finset_sum _ fun k _=>?_).div
      (continuousOn_const.mul ((Y1.comp continuous_snd).continuousOn.pow (n - 1)))
      (fun p _=>mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero (n - 1) (Y50 p.2)))
    exact (continuousOn_const.mul (continuousOn_pi.mp (hda_cont.comp continuousOn_fst fun p (hp : p ∈ h21)=>hp.1) k)).mul
      ((Y1.comp continuous_snd).continuousOn.pow _)
  have h26:∀ (g : ℂ × ℝ → ℂ) (α : ℂ),ContinuousOn g h21 → (∀ p ∈ h21,g p ∈ Complex.slitPlane) → ContinuousOn (fun p=>(g p)^α) h21:=(by intro g α hg hslit p hp;exact (continuousAt_cpow_const (hslit p hp)).continuousWithinAt.comp (hg p hp) (mapsTo_univ _ _))
  have hF_cont:ContinuousOn (fun p : ℂ × ℝ=>F p.1 p.2) h21:=by
    dsimp [F];refine (Y12.comp continuous_snd).continuousOn.mul ?_
    exact (((Y1.comp continuous_snd).continuousOn.pow _).mul
      (h26 _ α₁ h22 fun p hp=>h8 p.1 hp.1 p.2)).mul
      (h26 _ α₂ h23 fun p hp=>h9 p.1 hp.1 p.2)
  have hF'_cont:ContinuousOn (fun p : ℂ × ℝ=>F' p.1 p.2) h21:=by
    dsimp [F'];refine (Y12.comp continuous_snd).continuousOn.mul ?_;refine ((Y1.comp continuous_snd).continuousOn.pow _).mul ?_;have hc1:=h26 _ α₁ h22 fun p hp=>h8 p.1 hp.1 p.2;have h27:=h26 _ (α₁ - 1) h22 fun p hp=>h8 p.1 hp.1 p.2;have hc2:=h26 _ α₂ h23 fun p hp=>h9 p.1 hp.1 p.2;have h29:=h26 _ (α₂ - 1) h23 fun p hp=>h9 p.1 hp.1 p.2
    exact (((continuousOn_const.mul h27).mul h24).mul hc2).add
      (hc1.mul ((continuousOn_const.mul h29).mul h25))
  obtain ⟨K_bd,h32⟩:=hP_compact.exists_bound_of_continuousOn hF'_cont;let μ : Measure ℝ:=volume.restrict (Ioc 0 (2*Real.pi))
  have h30:∀ β ∈ ball β₀ δ₀,ContinuousOn (F β) (Icc 0 (2*Real.pi)):=fun β hβ =>
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ=>⟨ball_subset_closedBall hβ,hθ⟩
  have Y83:ContinuousOn (F' β₀) (Icc 0 (2*Real.pi)):=hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun θ hθ=>⟨mem_closedBall_self Y39.le,hθ⟩
  have Y82:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜:=ℂ) (E:=ℂ) (s:=ball β₀ δ₀) (μ:=μ) (F:=F) (F':=F') (bound:=fun _=>max K_bd 0) (Metric.ball_mem_nhds β₀ Y39) (by
      filter_upwards [Metric.ball_mem_nhds β₀ Y39] with β hβ
      exact ((h30 β hβ).integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
    ((h30 β₀ (mem_ball_self Y39)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    ((Y83.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ β hβ
      exact (h32 (β,θ) ⟨ball_subset_closedBall hβ,⟨hθ.1.le,hθ.2⟩⟩).trans (le_max_left _ _))
    (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _ β hβ
      exact h19 β hβ θ)
  have h31:(fun β : ℂ=>c_fn a h3 β m)=fun β=>(2*Real.pi*I)⁻¹*∫ θ,F β θ ∂μ:=by
    ext β;simp only [c_fn,if_neg h0,circleIntegral,intervalIntegral.integral_of_le (by positivity:(0 : ℝ) ≤ 2*Real.pi)]
    rfl
  rw [h31];exact (Y82.2.const_mul _).differentiableAt.differentiableWithinAt
noncomputable def D141 {n : ℕ} (Q : ℂ[X]) (κ : ℝ) : ℂ[X] :=
  let s : ℝ:=κ^(1 / (n : ℝ))
  ((s⁻¹ : ℂ)^n) • Q.comp (C (s : ℂ)*X)
lemma D142 {n : ℕ} (hn:2 ≤ n) {Q : ℂ[X]} (hQ:Q.Monic) (hdQ:Q.natDegree=n) (Y54:Q.coeff (n - 1)=0) {κ : ℝ} (hκ : 0 < κ) (hcrit:∀ x : ℂ,Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ κ) :
    let s : ℝ:=κ^(1 / (n : ℝ));let Q_t:=D141 (n:=n) Q κ
    Q_t.Monic ∧ Q_t.natDegree=n ∧ Q_t.coeff (n - 1)=0 ∧ (∀ y : ℂ,Q_t.derivative.IsRoot y → ‖Q_t.eval y‖ ≤ 1) ∧ s^n=κ ∧ (∀ y : ℂ,Q_t.eval y=(κ⁻¹ : ℂ)*Q.eval ((s : ℂ)*y)):=by
  dsimp only;let s : ℝ:=κ^(1 / (n : ℝ));have Y53:0 < s:=Real.rpow_pos_of_pos hκ _;have h0:s^n=κ:=(by dsimp [s];rw [← Real.rpow_natCast,← Real.rpow_mul hκ.le,(by field_simp [Nat.cast_ne_zero.mpr (by omega:n ≠ 0)]:(1 / (n : ℝ))*(n : ℝ)=1),Real.rpow_one]);have h1:(s : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr Y53.ne';let q1 : ℂ[X]:=C (s : ℂ)*X
  have h2:q1.natDegree=1:=by dsimp [q1];rw [natDegree_C_mul h1,natDegree_X]
  let Q_t:=D141 (n:=n) Q κ
  have h3:∀ y : ℂ,Q_t.eval y=(κ⁻¹ : ℂ)*Q.eval ((s : ℂ)*y):=fun y=>by
    dsimp [Q_t,D141];simp only [eval_smul,eval_comp,eval_mul,eval_C,eval_X,smul_eq_mul];congr 1;rw [inv_pow,← Complex.ofReal_pow,h0]
  have h4:Q_t.natDegree=n:=by
    dsimp [Q_t,D141];rw [Polynomial.smul_eq_C_mul,natDegree_C_mul (pow_ne_zero n (inv_ne_zero h1)),natDegree_comp,hdQ,h2,mul_one]
  have h5:Q_t.Monic:=by
    rw [Polynomial.Monic,leadingCoeff,h4];dsimp [Q_t,D141];rw [coeff_smul,smul_eq_mul,show (Q.comp q1).coeff n=(Q.comp q1).coeff (Q.natDegree*q1.natDegree) by rw [hdQ,h2,mul_one],coeff_comp_degree_mul_degree (by rw [h2];omega)]
    have h7:(C (s : ℂ)*X).leadingCoeff=(s : ℂ):=(by rw [leadingCoeff,natDegree_C_mul h1,natDegree_X,coeff_C_mul,coeff_X_one,mul_one]);rw [hdQ,hQ.leadingCoeff,h7,one_mul,← mul_pow,inv_mul_cancel₀ h1,one_pow]
  have h8:∀ k : ℕ,(Q.comp q1).coeff k=Q.coeff k*(s : ℂ)^k:=fun k=>by
    dsimp [q1]
    induction Q using Polynomial.induction_on' with
    | add p q hp hq=>simp [add_comp,coeff_add,hp,hq,add_mul]
    | monomial k₀ b =>
      rw [monomial_comp,mul_pow,← C_pow,← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial]
      simp only [coeff_monomial]
      split_ifs with h
      · subst h;ring
      · ring
  have h9:Q_t.coeff (n - 1)=0:=(by dsimp [Q_t,D141];rw [coeff_smul,smul_eq_mul,h8,Y54,zero_mul,mul_zero])
  have h10:∀ y : ℂ,Q_t.derivative.IsRoot y → ‖Q_t.eval y‖ ≤ 1:=fun y hy=>by
    have h11:Q_t.derivative.eval y=(s⁻¹ : ℂ)^n*(s : ℂ)*Q.derivative.eval ((s : ℂ)*y):=(by dsimp [Q_t,D141];rw [derivative_smul,derivative_comp,derivative_C_mul,derivative_X,mul_one];simp only [eval_smul,eval_mul,eval_comp,eval_C,eval_X,smul_eq_mul];ring);rw [Polynomial.IsRoot,h11] at hy;have h12:(s⁻¹ : ℂ)^n*(s : ℂ) ≠ 0:=mul_ne_zero (pow_ne_zero n (inv_ne_zero h1)) h1;have hsy:Q.derivative.IsRoot ((s : ℂ)*y):=(mul_eq_zero.mp hy).resolve_left h12;rw [h3,norm_mul,norm_inv,norm_real,norm_of_nonneg hκ.le]
    calc κ⁻¹*‖Q.eval ((s : ℂ)*y)‖ ≤ κ⁻¹*κ:=mul_le_mul_of_nonneg_left (hcrit _ hsy) (by positivity)
      _ = 1:=inv_mul_cancel₀ hκ.ne'
  exact ⟨h5,h4,h9,h10,h0,h3⟩
lemma D143 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (11 / 20))
    {κ : ℝ} (hκ : 1 ≤ κ) (hκ_le : κ ≤ 9 / 4)
    (hcrit:∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ κ) :
    let s : ℝ:=κ^(1 / (n : ℝ))
    ∃ c_t : ℕ → ℂ,c_t 0=1 ∧ Summable (fun j : ℕ=>‖c_t (j+2)‖^2) ∧ (∑' j : ℕ,‖c_t (j+2)‖^2 ≤ 2*(n : ℝ)) ∧ (∀ m : ℕ,c_fn a ((n : ℝ)*R_coeff+3) β m=(s^m : ℂ)*c_t m) ∧ (∀ r : ℝ,3 < r → ∀ θ : ℝ,((D0 (a β) - C (((r : ℂ)*Complex.exp ((θ : ℂ)*I)))).roots.map
          (fun z=>(‖(D0 (a β)).derivative.eval z‖)⁻¹)).sum - r^(1 / (n : ℝ) - 1) =
        r^(1 / (n : ℝ) - 1)*(2*(H4.D98 c_t n (r / κ) θ ⟨n - 2,by omega⟩).re+∑ q:Fin n,‖H4.D98 c_t n (r / κ) θ q‖^2)):=by
  dsimp only;let s : ℝ:=κ^(1 / (n : ℝ));have Y53:0 < s:=Real.rpow_pos_of_pos (by linarith) _;have h4:1 ≤ s:=Real.one_le_rpow hκ (by positivity);have hQ_mon:=D4 (by omega:2 ≤ n) (a β);have h5:=D3 (by omega:2 ≤ n) (a β);have h6:=D5 (by omega:2 ≤ n) (a β);obtain ⟨hQ_t_mon,hQ_t_deg,hQ_t_coeff,hQ_t_crit,h101,hQ_t_eval⟩:=D142 (by omega:2 ≤ n) hQ_mon h5 h6 (by linarith) hcrit;let Q:=D0 (a β);let Q_t:=D141 (n:=n) Q κ;obtain ⟨φ_t,G_t,hφ_t,hb_t,he_t,hG_t,hG_t0,hG_t',hinf_t⟩:=D82 (by omega:0 < n) hQ_t_mon hQ_t_deg hQ_t_coeff (fun z hz=>hQ_t_crit z hz);let r₀ : ℝ:=(1+(4 / 3 : ℝ)^(1 / (n : ℝ))) / 2;have h7:1 < (4 / 3 : ℝ)^(1 / (n : ℝ)):=Real.one_lt_rpow (by norm_num) (by positivity)
  have Y30:1 < r₀:=by dsimp [r₀];linarith
  obtain ⟨g_t,R₂,hR₂,hg_t_diff,hg_t_sq,hg_t_cpow,c_t,hc_t0,h12_t⟩:=D86 (by omega:1 ≤ n) hφ_t he_t hG_t hG_t0 hinf_t Y30
  have Y24:=D135 (by omega:3 ≤ n) hQ_t_mon hQ_t_deg hQ_t_coeff
    (fun z hz=>hQ_t_crit z hz) hφ_t hb_t he_t hG_t hG_t0 hG_t' hinf_t Y30 hR₂ hg_t_diff hg_t_sq hg_t_cpow hc_t0 h12_t
  refine ⟨c_t,hc_t0,Y24.1,Y24.2,?_,?_⟩
  ·
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [c_fn,hc_t0]
    let h8 : ℝ:=(n : ℝ)*R_coeff+3
    have h9:0 < h8:=by dsimp [h8];positivity
    have h10:∑ k ∈ range (n+1),‖Q.coeff k‖+1 ≤ h8:=by
      have hlc:Q.coeff n=1:=by simpa [leadingCoeff,h5] using hQ_mon.leadingCoeff
      rw [Finset.sum_range_succ,hlc,norm_one];have h12:=D137 (by omega) (a β) hR_pos.le (ha_bd β hβ);dsimp [h8];linarith
    let R_t : ℝ:=max (h8 / s) (∑ k ∈ range (n+1),‖Q_t.coeff k‖+1)
    have hR_t_pos:0 < R_t:=by
      have:0 < ∑ k ∈ range (n+1),‖Q_t.coeff k‖+1:=(by linarith [Finset.sum_nonneg fun k (_:k ∈ range (n+1))=>norm_nonneg (Q_t.coeff k)]);exact lt_of_lt_of_le this (le_max_right _ _)
    have hc_t_int:=D134 (R := R_t) (by omega:3 ≤ n) hm_pos hQ_t_mon hQ_t_deg hφ_t hb_t.surjOn he_t
      hG_t hG_t0 hinf_t Y30 hR₂ hg_t_diff hg_t_cpow h12_t (le_max_right _ _)
    have hsR_t_ge:h8 ≤ s*R_t:=by
      have h1:h8 / s ≤ R_t:=le_max_left _ _
      calc h8=s*(h8 / s):=by field_simp [Y53.ne']
        _ ≤ s*R_t:=mul_le_mul_of_nonneg_left h1 Y53.le
    let h14 : ℝ:=(n : ℝ)*R_coeff
    have h15:h14+1 < h8:=by dsimp [h14,h8];linarith
    have hdiff_Q:DifferentiableOn ℂ (D136 Q n m) {z : ℂ | h14+1 < ‖z‖}:=by
      intro z hz
      have hSn:0 ≤ h14:=by dsimp [h14];positivity
      have Y5:0 < ‖z‖:=by dsimp at hz;linarith
      have hz1:1 ≤ ‖z‖:=by dsimp at hz;linarith
      have h18:z ≠ 0:=norm_ne_zero_iff.mp Y5.ne';have h19:z^n ≠ 0:=pow_ne_zero n h18;have h20:z^(n - 1) ≠ 0:=pow_ne_zero (n - 1) h18;have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have h22:h14 / ‖z‖ < 1:=(div_lt_one Y5).mpr (by dsimp at hz;linarith)
      have h23:Q.eval z / z^n ∈ Complex.slitPlane:=D75
          ((D138 (by omega) (a β) hR_pos.le (ha_bd β hβ) hz1).trans_lt h22)
      have h24:Q.derivative.eval z / ((n : ℂ)*z^(n - 1)) ∈ Complex.slitPlane:=D75
          ((D139 (by omega) (a β) hR_pos.le (ha_bd β hβ) hz1).trans_lt h22)
      have h1:DifferentiableAt ℂ (fun w : ℂ=>w^(m - 1)) z:=((differentiableAt_id : DifferentiableAt ℂ id z).pow (m - 1));have hq_d:DifferentiableAt ℂ (fun w=>Q.eval w / w^n) z:=Q.differentiableAt.div ((differentiableAt_id : DifferentiableAt ℂ id z).pow n) h19;have h2:DifferentiableAt ℂ (fun w=>(Q.eval w / w^n)^((2*(m : ℂ) - n - 1) / (2*n))) z:=(hq_d.cpow_const h23);have hd_d:DifferentiableAt ℂ (fun w=>Q.derivative.eval w / ((n : ℂ)*w^(n - 1))) z:=Q.derivative.differentiableAt.div ((differentiableAt_const _).mul ((differentiableAt_id : DifferentiableAt ℂ id z).pow (n - 1))) (mul_ne_zero hn0 h20);have h3:DifferentiableAt ℂ (fun w=>(Q.derivative.eval w / ((n : ℂ)*w^(n - 1)))^(1 / 2 : ℂ)) z:=(hd_d.cpow_const h24);exact ((h1.mul h2).mul h3).differentiableWithinAt
    have h25:circleIntegral (D136 Q n m) 0 (s*R_t)=circleIntegral (D136 Q n m) 0 h8:=by
      have h26:closedBall (0 : ℂ) (s*R_t) \ ball (0 : ℂ) h8 ⊆ {z : ℂ | h14+1 < ‖z‖}:=(by intro z hz;rw [Set.mem_diff,mem_ball,dist_zero_right,not_lt] at hz;change h14+1 < ‖z‖;linarith);have h27:(ball (0 : ℂ) (s*R_t) \ closedBall (0 : ℂ) h8) \ ∅ ⊆ {z : ℂ | h14+1 < ‖z‖}:=(by intro z hz;rw [Set.diff_empty,Set.mem_diff,mem_closedBall,dist_zero_right,not_le] at hz;change h14+1 < ‖z‖;linarith)
      exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        h9 hsR_t_ge countable_empty
        (hdiff_Q.continuousOn.mono h26)
        (fun z hz=>(hdiff_Q z (h27 hz)).differentiableAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds (h27 hz)))
    have h28:circleIntegral (D136 Q n m) 0 (s*R_t)=((s^m : ℝ) : ℂ)*circleIntegral (D136 Q_t n m) 0 R_t:=by
      have h29:(s : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr Y53.ne'
      have h30:∀ θ : ℝ,deriv (circleMap 0 (s*R_t)) θ • D136 Q n m (circleMap 0 (s*R_t) θ)=((s^m : ℝ) : ℂ)*(deriv (circleMap 0 R_t) θ • D136 Q_t n m (circleMap 0 R_t θ)):=by
        intro θ;let y : ℂ:=circleMap 0 R_t θ;have h31:‖y‖=R_t:=(by dsimp [y];rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg hR_t_pos.le,norm_exp_ofReal_mul_I,mul_one])
        have hy0:y ≠ 0:=norm_ne_zero_iff.mp (by rw [h31];exact hR_t_pos.ne')
        have h33:circleMap 0 (s*R_t) θ=(s : ℂ)*y:=(by dsimp [y];simp [circleMap_zero];ring);have h34:deriv (circleMap 0 (s*R_t)) θ=(s : ℂ)*deriv (circleMap 0 R_t) θ:=(by rw [deriv_circleMap,deriv_circleMap,h33];ring);have h35:Q.eval ((s : ℂ)*y) / ((s : ℂ)*y)^n=Q_t.eval y / y^n:=(by rw [hQ_t_eval y,mul_pow,← Complex.ofReal_pow,h101];have hκc:(κ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (by linarith);field_simp [hκc,pow_ne_zero n hy0];first | rw [mul_comm] | (congr 1;ring))
        have h36:Q.derivative.eval ((s : ℂ)*y) / ((n : ℂ)*((s : ℂ)*y)^(n - 1))=Q_t.derivative.eval y / ((n : ℂ)*y^(n - 1)):=by
          have h37:Q_t.derivative.eval y=(s⁻¹ : ℂ)^n*(s : ℂ)*Q.derivative.eval ((s : ℂ)*y):=(by dsimp [Q_t,D141];rw [derivative_smul,derivative_comp,derivative_C_mul,derivative_X,mul_one];simp only [eval_smul,eval_mul,eval_comp,eval_C,eval_X,smul_eq_mul];ring);rw [h37,mul_pow]
          have h38:(s : ℂ)^n=(s : ℂ)^(n - 1)*(s : ℂ):=by
            conv_lhs=>rw [show n=(n - 1)+1 by omega,pow_succ']
            ring
          rw [inv_pow,h38];field_simp [h29,pow_ne_zero (n - 1) h29,pow_ne_zero (n - 1) hy0,Nat.cast_ne_zero.mpr (by omega:n ≠ 0)]
        have h39:((s : ℂ)*y)^(m - 1)=(s : ℂ)^(m - 1)*y^(m - 1):=mul_pow _ _ _
        have h40:(s : ℂ)*(s : ℂ)^(m - 1)=((s^m : ℝ) : ℂ):=by
          conv_rhs=>rw [Complex.ofReal_pow,show m=(m - 1)+1 by omega,pow_succ']
        dsimp only [D136];rw [smul_eq_mul,smul_eq_mul,h33,h34,h39,h35,h36]
        rw [← h40];ring
      dsimp [circleIntegral];simp only [smul_eq_mul] at h30;simp_rw [h30,intervalIntegral.integral_const_mul]
    have h41:(2*(Real.pi : ℂ)*I) ≠ 0:=by simp [Real.pi_ne_zero,Complex.I_ne_zero]
    dsimp [c_fn];rw [if_neg hm_pos.ne',← h25,h28];rw [show circleIntegral (D136 Q_t n m) 0 R_t=_ from hc_t_int];field_simp [h41];push_cast;ring
  ·
    intro r hr θ
    have hr_pos:0 < r:=by linarith
    have Y26:0 < κ:=by linarith
    let ρ_t : ℝ:=r / κ
    have hρ_t_43:4 / 3 < ρ_t:=by
      dsimp [ρ_t]
      calc (4 / 3 : ℝ)=3 / (9 / 4):=by norm_num
        _ ≤ 3 / κ:=div_le_div_of_nonneg_left (by norm_num) Y26 hκ_le
        _ < r / κ:=div_lt_div_of_pos_right hr Y26
    have hρ_t_gt1:1 < ρ_t:=by linarith
    have Y7:0 < ρ_t:=by linarith
    have hr₀_lt_ρn:r₀ < ρ_t^(1 / (n : ℝ)):=(by have h1:(4 / 3 : ℝ)^(1 / (n : ℝ)) < ρ_t^(1 / (n : ℝ)):=Real.rpow_lt_rpow (by positivity) hρ_t_43 (by positivity);dsimp [r₀];linarith [h7,h1])
    have hc_t1_zero:c_t 1=0:=by
      have Y41:Tendsto (fun w : ℂ=>w*(deriv φ_t w - 1)) (Bornology.cobounded ℂ) (𝓝 0):=by
        obtain ⟨Rinf,_,h103⟩:=hasBasis_cobounded_norm.eventually_iff.mp hinf_t
        have hφ_deriv_eq:∀ᶠ w : ℂ in Bornology.cobounded ℂ,w*(deriv φ_t w - 1)=w*(G_t w⁻¹ - 1) - deriv G_t w⁻¹:=by
          have h42:∀ᶠ w : ℂ in Bornology.cobounded ℂ,AnalyticAt ℂ G_t w⁻¹ ∧ max Rinf 1+1 < ‖w‖:=(tendsto_inv₀_cobounded.eventually hG_t.eventually_analyticAt).and
              (hasBasis_cobounded_norm.eventually_iff.mpr ⟨max Rinf 1+2,trivial,fun w hw=>by dsimp at hw;linarith⟩)
          filter_upwards [h42] with w ⟨hwG,hwR⟩
          have h43:1 < ‖w‖:=by linarith [le_max_right Rinf 1]
          have hw0:w ≠ 0:=norm_ne_zero_iff.mp (by linarith)
          have hφ_ev : φ_t =ᶠ[𝓝 w] fun u=>u*G_t u⁻¹:=by
            have hopen:IsOpen {u : ℂ | max Rinf 1+1 < ‖u‖}:=isOpen_lt continuous_const continuous_norm
            filter_upwards [hopen.mem_nhds hwR] with u hu
            exact h103 ((le_max_left Rinf 1).trans (by linarith))
          have h45:=hasDerivAt_inv hw0;have h46:=hwG.differentiableAt.hasDerivAt.comp w h45;have hd_prod:HasDerivAt (fun u=>u*G_t u⁻¹) (1*G_t w⁻¹+w*(deriv G_t w⁻¹*-(w^2)⁻¹)) w:=(hasDerivAt_id w).mul h46;rw [hφ_ev.deriv_eq,hd_prod.deriv];field_simp [hw0];ring
        have hG_slope:Tendsto (fun w : ℂ=>w*(G_t w⁻¹ - 1)) (Bornology.cobounded ℂ) (𝓝 0):=by
          have hsl:=hG_t'.tendsto_slope_zero;rw [hasDerivAt_iff_tendsto_slope_zero] at hG_t'
          have h48:Tendsto (fun w : ℂ=>w⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0):=by
            refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv₀_cobounded,?_⟩
            filter_upwards [hasBasis_cobounded_norm.eventually_iff.mpr ⟨1,trivial,fun w hw=>by
              dsimp at hw;exact inv_ne_zero (norm_ne_zero_iff.mp (by linarith))⟩] with w hw
            exact hw
          have hc:=hG_t'.comp h48
          have heq:(fun w : ℂ=>w*(G_t w⁻¹ - 1)) =ᶠ[Bornology.cobounded ℂ]
              fun w=>(w⁻¹)⁻¹ • (G_t w⁻¹ - G_t 0):=by
            filter_upwards with w
            simp [hG_t0,smul_eq_mul]
          simp only [zero_add] at hc;exact (Tendsto.congr' heq.symm hc)
        have h49:Tendsto (fun w : ℂ=>deriv G_t w⁻¹) (Bornology.cobounded ℂ) (𝓝 0):=(by rw [← hG_t'.deriv];exact hG_t.deriv.continuousAt.tendsto.comp tendsto_inv₀_cobounded);exact Tendsto.congr' (EventuallyEq.symm hφ_deriv_eq) (by simpa using hG_slope.sub h49)
      have hg_lim:Tendsto g_t (Bornology.cobounded ℂ) (𝓝 1):=by
        have hg_deriv:∀ᶠ w : ℂ in Bornology.cobounded ℂ,g_t w=(deriv φ_t w)^(1 / 2 : ℂ):=hasBasis_cobounded_norm.eventually_iff.mpr ⟨R₂,trivial,fun w hw=>by dsimp at hw;exact hg_t_cpow w hw⟩
        have h50:Tendsto (deriv φ_t) (Bornology.cobounded ℂ) (𝓝 1):=by
          have h1:Tendsto (fun w : ℂ=>(w*(deriv φ_t w - 1))*w⁻¹+1) (Bornology.cobounded ℂ) (𝓝 1):=(by simpa using (Y41.mul tendsto_inv₀_cobounded).add tendsto_const_nhds);refine h1.congr' ?_
          filter_upwards [hasBasis_cobounded_norm.eventually_iff.mpr ⟨1,trivial,fun w hw=>by
            dsimp at hw;exact norm_ne_zero_iff.mp (by linarith)⟩] with w hw
          field_simp [hw];ring
        have hc:=((continuousAt_cpow_const (b:=(1 / 2 : ℂ)) (by simp:(1 : ℂ) ∈ Complex.slitPlane)).tendsto).comp h50;simpa using hc.congr' (hg_deriv.mono fun _ h=>h.symm)
      have h51:Tendsto (fun w : ℂ=>w*(g_t w - 1)) (Bornology.cobounded ℂ) (𝓝 0):=by
        have hrw:∀ᶠ w : ℂ in Bornology.cobounded ℂ,r₀+1 ≤ ‖w‖:=hasBasis_cobounded_norm.eventually_iff.mpr ⟨r₀+1,trivial,fun _ hw=>hw⟩
        have heq:(fun w : ℂ=>w*(g_t w - 1)) =ᶠ[Bornology.cobounded ℂ]
            fun w=>(w*(deriv φ_t w - 1)) / (g_t w+1):=by
          filter_upwards [hrw,hg_lim.eventually_ne (by norm_num:(1 : ℂ) ≠ -1)] with w hw hne
          have hsq:=hg_t_sq w (by linarith)
          have hne' : g_t w+1 ≠ 0:=by intro h0;exact hne (eq_neg_of_add_eq_zero_left h0)
          rw [← hsq];field_simp [hne'];ring
        exact (Tendsto.congr' heq.symm (by simpa [Pi.div_def] using Y41.div (hg_lim.add tendsto_const_nhds) (by norm_num:(1 : ℂ)+1 ≠ 0)))
      let h54 : ℝ:=r₀+1 / 2
      have Y34:0 < h54:=by dsimp [h54];linarith [Y30]
      have h55:Summable (fun k : ℕ=>c_t k*((h54⁻¹ : ℝ) : ℂ)^k):=(by simpa [Complex.ofReal_inv] using (h12_t (h54 : ℂ) (by
          rw [norm_real,norm_of_nonneg Y34.le];dsimp [h54];linarith)).summable)
      obtain ⟨M,_,hc_t_bd⟩:=D120 Y34 h55
      have h56:Tendsto (fun w : ℂ=>w*(g_t w - 1)) (Bornology.cobounded ℂ) (𝓝 (c_t 1)):=by
        let h57 : ℝ:=2*h54+2
        have h58:∀ᶠ w : ℂ in Bornology.cobounded ℂ,‖w*(g_t w - 1) - c_t 1‖ ≤ (2*M*h54^2)*‖w‖⁻¹:=by
          refine hasBasis_cobounded_norm.eventually_iff.mpr ⟨h57,trivial,fun w hw=>?_⟩
          have h59:r₀ < ‖w‖:=by dsimp [h57,h54] at hw ⊢;linarith
          have hw0:w ≠ 0:=norm_ne_zero_iff.mp (by linarith [Y30]);have hs:=(hasSum_nat_add_iff' 2).mpr (h12_t w h59);simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hc_t0,pow_zero,mul_one,pow_one] at hs
          have h60:w*(g_t w - 1) - c_t 1=∑' j : ℕ,c_t (j+2)*w⁻¹^(j+1):=by
            have hs_mul:=hs.mul_left w;have heq:w*(g_t w - (1+c_t 1*w⁻¹))=w*(g_t w - 1) - c_t 1:=(by field_simp [hw0];ring)
            rw [heq] at hs_mul;have h61:(fun j : ℕ=>w*(c_t (j+2)*w⁻¹^(j+2)))=fun j : ℕ=>c_t (j+2)*w⁻¹^(j+1):=(by ext j;rw [pow_succ'];field_simp [hw0]);rw [← h61];exact hs_mul.tsum_eq.symm
          rw [h60]
          have h62:Summable (fun j : ℕ=>‖c_t (j+2)*w⁻¹^(j+1)‖):=by
            have hq:h54*‖w‖⁻¹ < 1:=by
              have h1:2*h54 < ‖w‖:=by dsimp [h57] at hw;linarith
              rw [← div_eq_mul_inv,div_lt_one (by linarith [Y34])];linarith
            refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left
              (M*h54^2*‖w‖⁻¹)).of_nonneg_of_le (fun _=>norm_nonneg _) fun j=>?_
            rw [norm_mul,norm_pow,norm_inv]
            calc ‖c_t (j+2)‖*‖w‖⁻¹^(j+1)
                ≤ (M*h54^(j+2))*‖w‖⁻¹^(j+1):=mul_le_mul_of_nonneg_right (hc_t_bd (j+2)) (by positivity)
              _ = M*h54^2*‖w‖⁻¹*(h54*‖w‖⁻¹)^j:=by
                  rw [pow_add,pow_succ',mul_pow];ring
          calc ‖∑' j : ℕ,c_t (j+2)*w⁻¹^(j+1)‖
              ≤ ∑' j : ℕ,‖c_t (j+2)*w⁻¹^(j+1)‖:=norm_tsum_le_tsum_norm h62
            _ ≤ ∑' j : ℕ,(M*h54^2*‖w‖⁻¹)*(1 / 2 : ℝ)^j:=by
                  refine Summable.tsum_le_tsum (fun j=>?_) h62
                    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
                  rw [norm_mul,norm_pow,norm_inv]
                  have h63:h54*‖w‖⁻¹ ≤ 1 / 2:=by
                    have h1:2*h54 ≤ ‖w‖:=by dsimp [h57] at hw;linarith
                    rw [← div_eq_mul_inv,div_le_div_iff₀ (by linarith [Y34]) zero_lt_two];linarith
                  calc ‖c_t (j+2)‖*‖w‖⁻¹^(j+1)
                      ≤ (M*h54^(j+2))*‖w‖⁻¹^(j+1):=mul_le_mul_of_nonneg_right (hc_t_bd (j+2)) (by positivity)
                    _ = M*h54^2*‖w‖⁻¹*(h54*‖w‖⁻¹)^j:=by
                        rw [pow_add,pow_succ',mul_pow];ring
                    _ ≤ M*h54^2*‖w‖⁻¹*(1 / 2 : ℝ)^j:=by
                        gcongr
            _ = (2*M*h54^2)*‖w‖⁻¹:=by
                  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];ring
        have h64:Tendsto (fun w : ℂ=>(2*M*h54^2)*‖w‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0):=(by simpa using (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul (2*M*h54^2));rw [tendsto_iff_norm_sub_tendsto_zero];exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) h58 h64
      exact tendsto_nhds_unique h56 h51
    let w:Fin n → ℂ:=fun ν =>
      (ρ_t^(1 / (n : ℝ)) : ℝ)*Complex.exp ((((θ+2*Real.pi*(ν : ℝ)) / (n : ℝ)) : ℝ)*I)
    have h65:∀ ν : Fin n,‖w ν‖=ρ_t^(1 / (n : ℝ)):=fun ν=>by
      dsimp [w];rw [norm_mul,norm_real,norm_of_nonneg (Real.rpow_nonneg Y7.le _),norm_exp_ofReal_mul_I,mul_one]
    have h59:∀ ν : Fin n,r₀ < ‖w ν‖:=fun ν=>by rw [h65 ν];exact hr₀_lt_ρn
    have h43:∀ ν : Fin n,1 < ‖w ν‖:=fun ν=>Y30.trans (h59 ν)
    have h66:∀ ν : Fin n,w ν^n=(ρ_t : ℂ)*Complex.exp ((θ : ℂ)*I):=fun ν=>by
      dsimp [w];rw [mul_pow,← Complex.ofReal_pow,← Real.rpow_natCast,← Real.rpow_mul Y7.le,(by field_simp [Nat.cast_ne_zero.mpr (by omega:n ≠ 0)]:(1 / (n : ℝ))*(n : ℝ)=1),Real.rpow_one,← Complex.exp_nat_mul];have h67:(n : ℂ)*((((θ+2*Real.pi*(ν : ℝ)) / (n : ℝ)) : ℝ)*I)=(θ : ℂ)*I+(ν : ℕ)*(2*Real.pi*I):=(by have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);push_cast;field_simp [hn0]);rw [h67,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]
    have h68:Function.Injective w:=by
      intro Y61 Y60 heq;have h69:((ρ_t^(1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Y7 _).ne';have h70:=mul_left_cancel₀ h69 heq
      have h71 : |((θ+2*Real.pi*(Y61 : ℝ)) / (n : ℝ)) - ((θ+2*Real.pi*(Y60 : ℝ)) / (n : ℝ))| < 2*Real.pi:=by
        have h72:(0 : ℝ) < (n : ℝ):=by exact_mod_cast (by omega:0 < n)
        have h1 : |((Y61 : ℝ) - (Y60 : ℝ))| < (n : ℝ):=(by rw [abs_lt];constructor <;> linarith [show (0 : ℝ) ≤ (Y61 : ℝ) by positivity,show (0 : ℝ) ≤ (Y60 : ℝ) by positivity,show (Y61 : ℝ) < (n : ℝ) by exact_mod_cast Y61.isLt,show (Y60 : ℝ) < (n : ℝ) by exact_mod_cast Y60.isLt])
        have h73:((θ+2*Real.pi*(Y61 : ℝ)) / (n : ℝ)) - ((θ+2*Real.pi*(Y60 : ℝ)) / (n : ℝ))=(2*Real.pi)*(((Y61 : ℝ) - (Y60 : ℝ)) / (n : ℝ)):=by ring
        rw [h73,abs_mul,abs_of_pos Real.two_pi_pos,abs_div,abs_of_pos h72];exact (mul_lt_iff_lt_one_right Real.two_pi_pos).mpr ((div_lt_one h72).mpr h1)
      have h74:=D119 h70 h71
      have hν : (Y61 : ℝ)=(Y60 : ℝ):=by
        have hn0:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
        have h2:(θ+2*Real.pi*(Y61 : ℝ))=(θ+2*Real.pi*(Y60 : ℝ)):=(by have:=congrArg (· * (n : ℝ)) h74;field_simp [hn0] at this;exact this)
        have h3:2*Real.pi*(Y61 : ℝ)=2*Real.pi*(Y60 : ℝ):=by linarith
        exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
      exact Fin.ext (Nat.cast_injective hν)
    let h75:Fin n → ℂ:=fun ν=>(s : ℂ)*φ_t (w ν)
    have h76:Function.Injective h75:=fun Y61 Y60 heq=>by
      have h29:(s : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr Y53.ne';exact h68 (hb_t.injOn (h43 Y61) (h43 Y60) (mul_left_cancel₀ h29 heq))
    let h77 : ℂ:=(r : ℂ)*Complex.exp ((θ : ℂ)*I);let P₀ : ℂ[X]:=Q - C h77;have h78:P₀.natDegree=n:=(by dsimp [P₀];rw [natDegree_sub_C,h5])
    have h79:P₀ ≠ 0:=(by intro h0;rw [h0,natDegree_zero] at h78;omega)
    have h80:∀ ν : Fin n,h75 ν ∈ P₀.roots:=fun ν=>by
      rw [mem_roots h79,IsRoot,eval_sub,eval_C,sub_eq_zero];dsimp [h75,h77];have h81:Q.eval ((s : ℂ)*φ_t (w ν))=(κ : ℂ)*Q_t.eval (φ_t (w ν)):=(by rw [hQ_t_eval (φ_t (w ν))];have hκ0:(κ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr Y26.ne';field_simp [hκ0];first | rw [mul_comm] | (congr 1;ring));rw [h81,he_t (w ν) (h43 ν),h66 ν];have hκ0:(κ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr Y26.ne';dsimp [ρ_t];push_cast;field_simp [hκ0]
    let T:Finset ℂ:=univ.image h75;have h82:T.card=n:=(by rw [Finset.card_image_of_injective _ h76,Finset.card_fin])
    have h83:T.val ≤ P₀.roots:=Finset.val_le_iff_val_subset.mpr fun z hz=>by
      obtain ⟨ν,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_def.mpr hz);exact h80 ν
    have h84:P₀.roots=T.val:=(Multiset.eq_of_le_of_card_le h83 ((card_roots' P₀).trans_eq (by rw [h78,← h82];rfl))).symm
    have h85:(P₀.roots.map (fun z=>(‖Q.derivative.eval z‖)⁻¹)).sum=∑ ν : Fin n,(‖Q.derivative.eval (h75 ν)‖)⁻¹:=(by rw [h84];change (T.val.map (fun z=>(‖Q.derivative.eval z‖)⁻¹)).sum=_;rw [← Finset.sum_eq_multiset_sum,Finset.sum_image (fun a _ b _ hab=>h76 hab)]);rw [h85]
    have h86:∀ ν : Fin n,(‖Q.derivative.eval (h75 ν)‖)⁻¹=(r^(1 / (n : ℝ) - 1) / (n : ℝ))*‖g_t (w ν)‖^2:=by
      intro ν;have h29:(s : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr Y53.ne';have h87:Q_t.derivative.eval (φ_t (w ν))=(s⁻¹ : ℂ)^n*(s : ℂ)*Q.derivative.eval (h75 ν):=(by dsimp [Q_t,D141,h75];rw [derivative_smul,derivative_comp,derivative_C_mul,derivative_X,mul_one];simp only [eval_smul,eval_mul,eval_comp,eval_C,eval_X,smul_eq_mul];ring);have h88:Q_t.derivative.eval (φ_t (w ν))*deriv φ_t (w ν)=(n : ℂ)*w ν^(n - 1):=(by have Y17:IsOpen {u : ℂ | 1 < ‖u‖}:=isOpen_lt continuous_const continuous_norm;have hcomp:=(Q_t.hasDerivAt (φ_t (w ν))).comp (w ν) (hφ_t (w ν) (h43 ν)).differentiableAt.hasDerivAt;have heq:(fun u=>Q_t.eval (φ_t u)) =ᶠ[𝓝 (w ν)] fun u=>u^n:=eventually_of_mem (Y17.mem_nhds (h43 ν)) fun u hu=>he_t u hu;exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_pow n (w ν)));rw [h87,← hg_t_sq (w ν) (h59 ν)] at h88;have Y33:=congrArg norm h88;rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_inv,norm_real,norm_of_nonneg Y53.le,inv_pow,(show s^n=κ from h101),norm_pow,norm_mul,Complex.norm_natCast,norm_pow,h65 ν] at Y33;have h89:(n : ℝ)*(ρ_t^(1 / (n : ℝ)))^(n - 1)=(n : ℝ)*ρ_t^(1 - 1 / (n : ℝ)):=(by congr 1;rw [← Real.rpow_natCast,← Real.rpow_mul Y7.le];congr 1;rw [Nat.cast_sub (by omega:1 ≤ n),Nat.cast_one];field_simp [Nat.cast_ne_zero.mpr (by omega:n ≠ 0)]);rw [h89] at Y33
      have h90 : κ*s⁻¹*ρ_t^(1 - 1 / (n : ℝ))=r^(1 - 1 / (n : ℝ)):=by
        have h1:s⁻¹=κ^(-(1 / (n : ℝ))):=(by dsimp [s];rw [← Real.rpow_neg Y26.le]);have h2 : ρ_t^(1 - 1 / (n : ℝ))=r^(1 - 1 / (n : ℝ))*κ^(-(1 - 1 / (n : ℝ))):=(by dsimp [ρ_t];rw [div_eq_mul_inv,Real.mul_rpow hr_pos.le (inv_pos.mpr Y26).le,Real.inv_rpow Y26.le,← Real.rpow_neg Y26.le]);rw [h1,h2]
        calc κ*κ^(-(1 / (n : ℝ)))*(r^(1 - 1 / (n : ℝ))*κ^(-(1 - 1 / (n : ℝ))))
            = (κ^(1 : ℝ)*κ^(-(1 / (n : ℝ)))*κ^(-(1 - 1 / (n : ℝ))))*r^(1 - 1 / (n : ℝ)):=by rw [Real.rpow_one];ring
          _ = κ^((1 : ℝ)+-(1 / (n : ℝ))+-(1 - 1 / (n : ℝ)))*r^(1 - 1 / (n : ℝ)):=by
                rw [← Real.rpow_add Y26,← Real.rpow_add Y26]
          _ = r^(1 - 1 / (n : ℝ)):=by
                have h70:(1 : ℝ)+-(1 / (n : ℝ))+-(1 - 1 / (n : ℝ))=0:=by ring
                rw [h70,Real.rpow_zero,one_mul]
      have h91:(‖Q.derivative.eval (h75 ν)‖)⁻¹=((n : ℝ)*r^(1 - 1 / (n : ℝ)))⁻¹*‖g_t (w ν)‖^2:=by
        have h92:‖g_t (w ν)‖^2 ≠ 0:=(by intro h0;have hn0:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have hρ_ne : ρ_t^(1 - 1 / (n : ℝ)) ≠ 0:=(Real.rpow_pos_of_pos Y7 _).ne';rw [h0,mul_zero] at Y33;exact mul_ne_zero hn0 hρ_ne Y33.symm);have h93:‖Q.derivative.eval (h75 ν)‖ ≠ 0:=(by intro h0;have hn0:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have hρ_ne : ρ_t^(1 - 1 / (n : ℝ)) ≠ 0:=(Real.rpow_pos_of_pos Y7 _).ne';rw [h0,mul_zero,zero_mul] at Y33;exact mul_ne_zero hn0 hρ_ne Y33.symm)
        have h94:‖Q.derivative.eval (h75 ν)‖*‖g_t (w ν)‖^2=(n : ℝ)*r^(1 - 1 / (n : ℝ)):=by
          calc ‖Q.derivative.eval (h75 ν)‖*‖g_t (w ν)‖^2
              = κ*s⁻¹*(κ⁻¹*s*‖Q.derivative.eval (h75 ν)‖*‖g_t (w ν)‖^2):=by field_simp [Y26.ne',Y53.ne']
            _ = κ*s⁻¹*((n : ℝ)*ρ_t^(1 - 1 / (n : ℝ))):=by rw [Y33]
            _ = (n : ℝ)*(κ*s⁻¹*ρ_t^(1 - 1 / (n : ℝ))):=by ring
            _ = (n : ℝ)*r^(1 - 1 / (n : ℝ)):=by rw [h90]
        have h95:r^(1 - 1 / (n : ℝ)) ≠ 0:=(Real.rpow_pos_of_pos hr_pos _).ne';have hn0:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);rw [← h94,mul_inv,inv_mul_cancel_right₀ h92]
      rw [h91];have h96:r^(1 / (n : ℝ) - 1)=(r^(1 - 1 / (n : ℝ)))⁻¹:=(by rw [← Real.rpow_neg hr_pos.le];congr 1;ring);rw [h96];ring
    simp_rw [h86,← Finset.mul_sum]
    have hg_t_eq:∀ ν : Fin n,g_t (w ν)=(1 : ℂ)+∑' j : ℕ,c_t (j+2)*((ρ_t^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)):=by
      intro ν;have hs:=(hasSum_nat_add_iff' 2).mpr (h12_t (w ν) (h59 ν));simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hc_t0,hc_t1_zero,pow_zero,mul_one,zero_mul,add_zero] at hs;rw [← sub_eq_iff_eq_add',← hs.tsum_eq];refine tsum_congr fun j=>?_
      have h97:(w ν)⁻¹^(j+2)=((ρ_t^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)):=by
        dsimp [w];rw [mul_inv,mul_pow,← Complex.exp_neg,← Complex.exp_nat_mul];have h1:(((ρ_t^(1 / (n : ℝ)) : ℝ) : ℂ)⁻¹)^(j+2)=((ρ_t^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ):=(by rw [← Complex.ofReal_inv,← Complex.ofReal_pow,← Real.inv_rpow Y7.le,← Real.rpow_natCast,← Real.rpow_mul (inv_nonneg.2 Y7.le),Real.inv_rpow Y7.le,← Real.rpow_neg Y7.le];congr 2;push_cast;ring);rw [h1];congr 2;push_cast;ring
      rw [h97];ring
    simp_rw [hg_t_eq];have hE:=H4.D99 c_t hn Y24.1 hρ_t_gt1 θ;have hρ_t_ne : ρ_t^(1 / (n : ℝ) - 1) ≠ 0:=(Real.rpow_pos_of_pos Y7 _).ne'
    have h98:(ρ_t^(1 / (n : ℝ) - 1))⁻¹*((ρ_t^(1 / (n : ℝ) - 1) / (n : ℝ))*(∑ ν : Fin n,‖(1 : ℂ)+∑' j : ℕ,c_t (j+2)*((ρ_t^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))‖^2) - ρ_t^(1 / (n : ℝ) - 1))=(ρ_t^(1 / (n : ℝ) - 1))⁻¹*(ρ_t^(1 / (n : ℝ) - 1)*(2*(H4.D98 c_t n ρ_t θ ⟨n - 2,by omega⟩).re+∑ q:Fin n,‖H4.D98 c_t n ρ_t θ q‖^2)) :=
      congrArg (fun x=>(ρ_t^(1 / (n : ℝ) - 1))⁻¹*x) hE
    have h99:(1 / (n : ℝ))*(∑ ν : Fin n,‖(1 : ℂ)+∑' j : ℕ,c_t (j+2)*((ρ_t^(-(((j+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((j+2 : ℕ) : ℝ)*(θ+2*Real.pi*((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))‖^2) - 1=2*(H4.D98 c_t n ρ_t θ ⟨n - 2,by omega⟩).re+∑ q:Fin n,‖H4.D98 c_t n ρ_t θ q‖^2:=by
      have key:∀ c k S X : ℝ,c ≠ 0 → k ≠ 0 → c⁻¹*((c/k)*S - c)=c⁻¹*(c*X) → (1/k)*S - 1=X:=fun c k S X hc hk h=>by
        have e1:c⁻¹*((c/k)*S - c)=(1/k)*S - 1:=by field_simp <;> ring
        linarith [inv_mul_cancel_left₀ hc X]
      exact key _ _ _ _ hρ_t_ne (Nat.cast_ne_zero.mpr (by omega)) h98
    have h100:=congrArg (fun x=>r^(1 / (n : ℝ) - 1)*x) h99
    calc (r^(1 / (n : ℝ) - 1) / (n : ℝ))*_ - r^(1 / (n : ℝ) - 1)
        = r^(1 / (n : ℝ) - 1)*((1 / (n : ℝ))*_ - 1):=by ring
      _ = r^(1 / (n : ℝ) - 1) *
            (2*(H4.D98 c_t n ρ_t θ ⟨n - 2,by omega⟩).re+∑ q:Fin n,‖H4.D98 c_t n ρ_t θ q‖^2):=h100
lemma D144 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (11 / 20)) (m : ℕ) (hm:2 ≤ m) :
    ‖c_fn a ((n : ℝ)*R_coeff+3) β m‖ ≤ Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^((m : ℝ) / (n : ℝ)):=by
  obtain ⟨c_t,_,hsumm,h4,h5,_⟩:=D143 hn a hR_pos ha_bd hβ (by norm_num:(1 : ℝ) ≤ 9 / 4) le_rfl (hcrit_fn β hβ)
  have h0:‖c_t m‖^2 ≤ 2*(n : ℝ):=(by have h1:‖c_t ((m - 2)+2)‖^2 ≤ ∑' j : ℕ,‖c_t (j+2)‖^2:=hsumm.le_tsum (m - 2) (fun _ _=>sq_nonneg _);rw [Nat.sub_add_cancel hm] at h1;exact h1.trans h4);have h2:‖c_t m‖ ≤ Real.sqrt (2*(n : ℝ)):=Real.le_sqrt_of_sq_le h0
  have h3:((9 / 4 : ℝ)^(1 / (n : ℝ)))^m=(9 / 4 : ℝ)^((m : ℝ) / (n : ℝ)):=(by rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];congr 1;ring);rw [h5 m,norm_mul,norm_pow,norm_real,norm_of_nonneg (by positivity),h3,mul_comm];exact mul_le_mul_of_nonneg_right h2 (by positivity)
noncomputable def D145 {n : ℕ} (a : ℂ → Fin (n - 1) → ℂ) (Y0 : ℝ) (r θ : ℝ) (q:Fin n) (β : ℂ) : ℂ:=∑' m : ℕ,c_fn a Y0 β ((q : ℕ)+m*n+2)*((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ))
lemma D146 {n : ℕ} (a : ℂ → Fin (n - 1) → ℂ) (Y0 : ℝ)
    {β : ℂ} {κ : ℝ} (hκ : 0 < κ) {c_t : ℕ → ℂ}
    (hmul:∀ m : ℕ,c_fn a Y0 β m=((κ^(1 / (n : ℝ)) : ℝ) : ℂ)^m*c_t m)
    {r : ℝ} (hr:0 < r) (θ : ℝ) (q:Fin n) :
    D145 a Y0 r θ q β=H4.D98 c_t n (r / κ) θ q:=by
  dsimp only [D145,H4.D98];refine tsum_congr fun m=>?_;set k : ℕ:=(q : ℕ)+m*n+2
  have h0:(κ^(1 / (n : ℝ)))^k*r^(-((k : ℝ) / (n : ℝ)))=(r / κ)^(-((k : ℝ) / (n : ℝ))):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hκ.le,Real.div_rpow hr.le hκ.le,Real.rpow_neg hκ.le,div_inv_eq_mul,show 1 / (n : ℝ)*(k : ℝ)=(k : ℝ) / (n : ℝ) by ring];ring
  rw [hmul k,← h0,Complex.ofReal_mul,Complex.ofReal_pow];ring
lemma D147 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (ha_diff:DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)))
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {r : ℝ} (hr:3 < r) (θ : ℝ) (q:Fin n) :
    DifferentiableOn ℂ (D145 a ((n : ℝ)*R_coeff+3) r θ q) (ball (0 : ℂ) (11 / 20)):=by
  let h0 : ℝ:=(n : ℝ)*R_coeff+3;let u : ℕ → ℝ:=fun m=>Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^m;have h1:Summable u:=(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _;refine Complex.differentiableOn_tsum_of_summable_norm h1 (fun m=>?_) isOpen_ball fun m β hβ=>?_
  · exact ((D140 (by omega) a hR_pos ha_bd ha_diff ((q : ℕ)+m*n+2)).mul_const _).mul_const _
  · have h2 : β ∈ closedBall (0 : ℂ) (11 / 20):=ball_subset_closedBall hβ
    let k : ℕ:=(q : ℕ)+m*n+2
    have h3:2 ≤ k:=by dsimp [k];omega
    have h4:=D144 hn a hR_pos ha_bd hcrit_fn h2 k h3;have h5:‖Complex.exp (-I*(((k : ℝ)*θ / (n : ℝ) : ℝ) : ℂ))‖=1:=(by rw [show -I*(((k : ℝ)*θ / (n : ℝ) : ℝ) : ℂ)=(((-(k : ℝ)*θ / (n : ℝ) : ℝ) : ℂ)*I) by push_cast;ring];exact norm_exp_ofReal_mul_I _)
    rw [norm_mul,norm_mul,h5,mul_one,norm_real,norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have h6:(9 / 4 : ℝ)^((k : ℝ) / (n : ℝ))*r^(-((k : ℝ) / (n : ℝ))) ≤ (3 / 4 : ℝ)^m:=by
      have hr0:0 < r:=by linarith
      rw [Real.rpow_neg hr0.le,← Real.inv_rpow hr0.le,← Real.mul_rpow (by norm_num) (inv_pos.mpr hr0).le];have h94r_le:(9 / 4 : ℝ)*r⁻¹ ≤ 3 / 4:=(by rw [← div_eq_mul_inv,div_le_iff₀ hr0];linarith);have h7:(k : ℝ) / (n : ℝ)=((q : ℕ)+2 : ℝ) / (n : ℝ)+(m : ℝ):=(by have h8:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);dsimp [k];push_cast;field_simp [h8];ring);rw [h7,Real.rpow_add (by positivity),Real.rpow_natCast];have h9:((9 / 4 : ℝ)*r⁻¹)^(((q : ℕ)+2 : ℝ) / (n : ℝ)) ≤ 1:=Real.rpow_le_one (by positivity) (h94r_le.trans (by norm_num)) (by positivity);have h10:((9 / 4 : ℝ)*r⁻¹)^m ≤ (3 / 4 : ℝ)^m:=pow_le_pow_left₀ (by positivity) h94r_le m
      calc ((9 / 4 : ℝ)*r⁻¹)^(((q : ℕ)+2 : ℝ) / (n : ℝ))*((9 / 4 : ℝ)*r⁻¹)^m
          ≤ 1*(3 / 4 : ℝ)^m:=mul_le_mul h9 h10 (by positivity) zero_le_one
        _ = (3 / 4 : ℝ)^m:=one_mul _
    calc ‖c_fn a h0 β k‖*r^(-((k : ℝ) / (n : ℝ)))
        ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^((k : ℝ) / (n : ℝ)))*r^(-((k : ℝ) / (n : ℝ))):=mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Real.sqrt (2*(n : ℝ))*((9 / 4 : ℝ)^((k : ℝ) / (n : ℝ))*r^(-((k : ℝ) / (n : ℝ)))):=by ring
      _ ≤ Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^m:=mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)
noncomputable def D148 {n : ℕ} (a : ℂ → Fin (n - 1) → ℂ) (Y0 : ℝ) (β : ℂ) : ℂ:=∑' k : ℕ,c_fn a Y0 β (2*(k+1)*n)*(((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)) : ℝ) : ℂ)
lemma D149 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (ha_diff:DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)))
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4) :
    DifferentiableOn ℂ (D148 a ((n : ℝ)*R_coeff+3)) (ball (0 : ℂ) (11 / 20)):=by
  let h0 : ℝ:=(n : ℝ)*R_coeff+3;let C₀ : ℝ:=Real.sqrt (2*(n : ℝ))*(3 : ℝ)^(1 / (n : ℝ))*(6 / 11);let u : ℕ → ℝ:=fun k=>C₀*(9 / 16 : ℝ)^(k+1)
  have h1:Summable u:=((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a₁ a₂ h=>by omega)).mul_left C₀
  refine Complex.differentiableOn_tsum_of_summable_norm h1 (fun k=>?_) isOpen_ball fun k β hβ=>?_
  · exact (D140 (by omega) a hR_pos ha_bd ha_diff (2*(k+1)*n)).mul_const _
  · have h2 : β ∈ closedBall (0 : ℂ) (11 / 20):=ball_subset_closedBall hβ
    have h3:2 ≤ 2*(k+1)*n:=by nlinarith
    have h4:=D144 hn a hR_pos ha_bd hcrit_fn h2 (2*(k+1)*n) h3
    have Y21:(0 : ℝ) < (2*(k+1) : ℝ) - 1 / (n : ℝ):=by
      have h5:(1 : ℝ) ≤ (k : ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
      have h6:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
      have h7:1 / (n : ℝ) ≤ 1 / 6:=one_div_le_one_div_of_le (by norm_num) h6;linarith
    have h8:11 / 6 ≤ (2*(k+1) : ℝ) - 1 / (n : ℝ):=by
      have h5:(1 : ℝ) ≤ (k : ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
      have h6:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
      have h7:1 / (n : ℝ) ≤ 1 / 6:=one_div_le_one_div_of_le (by norm_num) h6;linarith
    have h9:((2*(k+1) : ℝ) - 1 / (n : ℝ))⁻¹ ≤ 6 / 11:=(by rw [← one_div,div_le_iff₀ Y21];linarith);have h10:((2*(k+1)*n : ℕ) : ℝ) / (n : ℝ)=(2*(k+1) : ℝ):=(by have hn0:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);push_cast;field_simp [hn0]);rw [norm_mul,norm_real,norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) Y21.le)];rw [h10] at h4
    have h12:(3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ))=(3 : ℝ)^(1 / (n : ℝ))*(3 : ℝ)^(-(2*(k+1) : ℝ)):=(by rw [sub_eq_add_neg,Real.rpow_add (by norm_num)])
    have h13:(9 / 4 : ℝ)^(2*(k+1) : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ))=(9 / 16 : ℝ)^(k+1):=by
      rw [Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num),← Real.mul_rpow (by norm_num) (by positivity)]
      have h34:(9 / 4 : ℝ)*(3 : ℝ)⁻¹=3 / 4:=by norm_num
      rw [h34]
      have h2k:(2*(k+1) : ℝ)=(2 : ℕ)*((k+1 : ℕ) : ℝ):=by push_cast;ring
      rw [show (3 / 4 : ℝ)^(2*(k+1) : ℝ)=(3 / 4 : ℝ)^((2*(k+1) : ℕ) : ℝ) by push_cast;rfl,Real.rpow_natCast,pow_mul];norm_num
    calc ‖c_fn a h0 β (2*(k+1)*n)‖ *
            ((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)))
        ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2*(k+1) : ℝ))*((3 : ℝ)^(1 / (n : ℝ))*(3 : ℝ)^(-(2*(k+1) : ℝ))*(6 / 11)):=by gcongr;rw [h12,div_eq_mul_inv];exact mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = C₀*((9 / 4 : ℝ)^(2*(k+1) : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ))):=by
          dsimp [C₀];ring
      _ = u k:=by rw [h13]
end HolomorphicAndRescaling
section FinalCauchyAndParsevalBounds
open MH EP
lemma D150 {f : ℂ → ℂ} (hf:DifferentiableOn ℂ f (ball (0 : ℂ) (11 / 20)))
    {τ : ℝ} (hτ_pos:0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {M : ℝ} (hM_nn:0 ≤ M) (hM:∀ w : ℂ,‖w‖=1 / 2 → ‖f w‖ ≤ M) :
    ‖f (I*(τ : ℂ)) - f 0‖ ≤ (2005 / 1000 : ℝ)*M*τ:=by
  have h3:closedBall (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) (11 / 20):=closedBall_subset_ball (by norm_num);have Y19:ContinuousOn f (closedBall (0 : ℂ) (1 / 2)):=hf.continuousOn.mono h3
  have hd:∀ z ∈ ball (0 : ℂ) (1 / 2) \ (∅ : Set ℂ),DifferentiableAt ℂ f z:=fun z hz =>
    (hf z (ball_subset_ball (by norm_num) hz.1)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz.1))
  have h4:I*(τ : ℂ) ∈ ball (0 : ℂ) (1 / 2):=(by rw [mem_ball_zero_iff,norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ_pos.le];linarith)
  have h5:(0 : ℂ) ∈ ball (0 : ℂ) (1 / 2):=mem_ball_zero_iff.mpr (by norm_num)
  have h6:=Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    countable_empty h4 Y19 hd
  have h7:=Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    countable_empty h5 Y19 hd
  simp only [sub_zero] at h7
  have h8:2*Real.pi*I*(f (I*(τ : ℂ)) - f 0)=circleIntegral (fun w : ℂ=>f w*(I*(τ : ℂ)) / (w*(w - I*(τ : ℂ)))) 0 (1 / 2):=by
    let γ:=circleMap 0 (1 / 2)
    have Y8:∀ θ : ℝ,‖γ θ‖=1 / 2:=fun θ=>by
      dsimp [γ];rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg (by norm_num),norm_exp_ofReal_mul_I,mul_one]
    have Y50:∀ θ : ℝ,γ θ ≠ 0:=fun θ=>norm_ne_zero_iff.mp (by rw [Y8 θ];norm_num)
    have Y84:∀ θ : ℝ,γ θ - I*(τ : ℂ) ≠ 0:=fun θ=>by
      intro h0;have h9 : γ θ=I*(τ : ℂ):=sub_eq_zero.mp h0;have h1:‖γ θ‖=‖I*(τ : ℂ)‖:=congrArg norm h9;rw [Y8 θ,norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ_pos.le] at h1;linarith
    have hcont_γ : Continuous (fun θ=>f (γ θ)):=continuousOn_univ.mp (Y19.comp (continuous_circleMap 0 (1 / 2)).continuousOn
        (fun θ _=>mem_closedBall_zero_iff.mpr (Y8 θ).le))
    have Y12:Continuous (deriv γ):=(by rw [show deriv γ = fun θ => circleMap 0 (1 / 2) θ * I from funext fun θ => deriv_circleMap 0 (1 / 2) θ];exact (continuous_circleMap 0 (1 / 2)).mul continuous_const)
    have h10:IntervalIntegrable (fun θ=>deriv γ θ • (f (γ θ) / (γ θ - I*(τ : ℂ))))
        volume 0 (2*Real.pi):=by
      refine (Y12.smul (hcont_γ.div ((continuous_circleMap 0 (1 / 2)).sub continuous_const)
        Y84)).intervalIntegrable _ _
    have h11:IntervalIntegrable (fun θ=>deriv γ θ • (f (γ θ) / γ θ)) volume 0 (2*Real.pi):=(by refine (Y12.smul (hcont_γ.div (continuous_circleMap 0 (1 / 2)) Y50)).intervalIntegrable _ _);rw [mul_sub,← h6,← h7];change (∫ θ in (0 : ℝ)..(2*Real.pi),deriv γ θ • (f (γ θ) / (γ θ - I*(τ : ℂ)))) - (∫ θ in (0 : ℝ)..(2*Real.pi),deriv γ θ • (f (γ θ) / γ θ))=∫ θ in (0 : ℝ)..(2*Real.pi),deriv γ θ • (f (γ θ)*(I*(τ : ℂ)) / (γ θ*(γ θ - I*(τ : ℂ))));rw [← intervalIntegral.integral_sub h10 h11];refine intervalIntegral.integral_congr fun θ _=>?_;rw [smul_eq_mul,smul_eq_mul,smul_eq_mul];have h1:=Y50 θ;have h2:=Y84 θ;field_simp [h1,h2];ring
  have h12:‖circleIntegral (fun w : ℂ=>f w*(I*(τ : ℂ)) / (w*(w - I*(τ : ℂ))))
      0 (1 / 2)‖ ≤ 2*Real.pi*((2005 / 1000 : ℝ)*M*τ):=by
    let γ:=circleMap 0 (1 / 2)
    have Y8:∀ θ : ℝ,‖γ θ‖=1 / 2:=fun θ=>by
      dsimp [γ];rw [circleMap_zero,norm_mul,norm_real,norm_of_nonneg (by norm_num),norm_exp_ofReal_mul_I,mul_one]
    have hpt:∀ θ ∈ uIoc (0 : ℝ) (2*Real.pi),‖deriv γ θ • (f (γ θ)*(I*(τ : ℂ)) / (γ θ*(γ θ - I*(τ : ℂ))))‖ ≤ (2005 / 1000 : ℝ)*M*τ:=by
      intro θ _;rw [smul_eq_mul,norm_mul,norm_div,norm_mul,norm_mul,norm_mul];have hdγ : ‖deriv γ θ‖=1 / 2:=(by dsimp [γ];rw [deriv_circleMap,norm_mul,norm_I,mul_one,circleMap_zero,norm_mul,norm_real,norm_of_nonneg (by norm_num),norm_exp_ofReal_mul_I,mul_one]);have h14:1 / 2 - τ ≤ ‖γ θ - I*(τ : ℂ)‖:=(by have h:=norm_sub_norm_le (γ θ) (I*(τ : ℂ));rw [Y8 θ,norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ_pos.le] at h;exact h)
      have Y21:0 < 1 / 2 - τ:=by linarith
      have h15:‖f (γ θ)‖ ≤ M:=hM (γ θ) (Y8 θ);have h16:‖I*(τ : ℂ)‖=τ:=(by rw [norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ_pos.le])
      rw [hdγ,Y8 θ,← norm_mul,h16];have h17:M*τ / (1 / 2*‖γ θ - I*(τ : ℂ)‖) ≤ M*τ / (1 / 2*(1 / 2 - τ)):=(by gcongr);have h18:(1 / 2 - τ)⁻¹ ≤ 2005 / 1000:=(by rw [← one_div,div_le_iff₀ Y21];nlinarith)
      calc (1 / 2 : ℝ)*(‖f (γ θ)‖*τ / (1 / 2*‖γ θ - I*(τ : ℂ)‖))
          ≤ (1 / 2)*(M*τ / (1 / 2*‖γ θ - I*(τ : ℂ)‖)):=by gcongr
        _ ≤ (1 / 2)*(M*τ / (1 / 2*(1 / 2 - τ))):=mul_le_mul_of_nonneg_left h17 (by norm_num)
        _ = (1 / 2 - τ)⁻¹*M*τ:=by field_simp [Y21.ne']
        _ ≤ (2005 / 1000)*M*τ:=by gcongr
    have hle:=intervalIntegral.norm_integral_le_of_norm_le_const hpt;rw [sub_zero,abs_of_pos (by positivity)] at hle
    calc ‖circleIntegral _ 0 (1 / 2)‖ ≤ (2005 / 1000)*M*τ*(2*Real.pi):=hle
      _ = 2*Real.pi*((2005 / 1000)*M*τ):=by ring
  have h20:=congrArg norm h8;rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,norm_real,norm_of_nonneg Real.pi_pos.le,norm_I,mul_one] at h20;rw [← h20] at h12
  have h21:0 < 2*Real.pi:=by positivity
  nlinarith
lemma D151 {u : ℕ → ℂ} {v : ℕ → ℝ} (hu:Summable (fun k : ℕ=>‖u k‖^2)) (hv_nn:∀ k : ℕ,0 ≤ v k) (hv:Summable (fun k : ℕ=>v k^2)):Summable (fun k : ℕ=>‖u k‖*v k) ∧ (∑' k : ℕ,‖u k‖*v k)^2 ≤ (∑' k : ℕ,‖u k‖^2)*∑' k : ℕ,v k^2:=by
  have hsum:Summable (fun k : ℕ=>‖u k‖*v k):=by
    refine ((hu.add hv).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun k=>mul_nonneg (norm_nonneg _) (hv_nn k)) fun k=>?_
    have h0:0 ≤ (‖u k‖ - v k)^2:=sq_nonneg _;nlinarith
  refine ⟨hsum,?_⟩
  have h3:∀ N : ℕ,(∑ k ∈ range N,‖u k‖*v k)^2 ≤ (∑' k : ℕ,‖u k‖^2)*∑' k : ℕ,v k^2:=fun N=>by
    have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (range N) (fun k=>‖u k‖) v;have h1:∑ k ∈ range N,‖u k‖^2 ≤ ∑' k : ℕ,‖u k‖^2:=hu.sum_le_tsum _ (fun _ _=>sq_nonneg _);have h2:∑ k ∈ range N,v k^2 ≤ ∑' k : ℕ,v k^2:=hv.sum_le_tsum _ (fun _ _=>sq_nonneg _);exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _=>sq_nonneg _) (tsum_nonneg fun _=>sq_nonneg _))
  have ht:=(hsum.hasSum.tendsto_sum_nat).pow 2;exact le_of_tendsto ht (Eventually.of_forall h3)
lemma D152 {f : ℂ → ℂ} (hf:DifferentiableOn ℂ f (ball (0 : ℂ) (11 / 20)))
    {τ : ℝ} (hτ_pos:0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ‖f (I*(τ : ℂ))‖^2 - ‖f 0‖^2 ≤ (2005 / 1000 : ℝ)*τ*Real.circleAverage (fun z=>‖f ((1 / 2 : ℝ) • z)‖^2) 0 1:=by
  let g : ℂ → ℂ:=fun z=>f (((1 / 2 : ℝ) : ℂ)*z)
  have h3:DifferentiableOn ℂ g (ball (0 : ℂ) (11 / 10)):=fun z hz=>by
    rw [mem_ball_zero_iff] at hz;have h4:((1 / 2 : ℝ) : ℂ)*z ∈ ball (0 : ℂ) (11 / 20):=(by rw [mem_ball_zero_iff,norm_mul,norm_real,norm_of_nonneg (by norm_num)];linarith);have h1:=((hf _ h4).differentiableAt (isOpen_ball.mem_nhds h4)).hasDerivAt;have h2:=(hasDerivAt_id z).const_mul ((1 / 2 : ℝ) : ℂ);exact (h1.comp z h2).differentiableAt.differentiableWithinAt
  let b : ℕ → ℂ:=fun k=>(k.factorial : ℂ)⁻¹*iteratedDeriv k g 0
  have h5:∀ z ∈ ball (0 : ℂ) (11 / 10),HasSum (fun k : ℕ=>b k*z^k) (g z):=fun z hz=>by
    have hs:=Complex.hasSum_taylorSeries_on_ball h3 hz;simpa only [b,sub_zero,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using hs
  have h6:b 0=f 0:=by simp [b,g]
  have hsum_21:Summable (fun k : ℕ=>b k*(21 / 20 : ℂ)^k):=(h5 (21 / 20 : ℂ) (mem_ball_zero_iff.mpr (by norm_num [Complex.norm_ofNat]))).summable;obtain ⟨N₀,hN₀⟩:=Metric.tendsto_atTop.mp hsum_21.tendsto_atTop_zero 1 one_pos
  let M₀:=(range (N₀+1)).sup' ⟨0,mem_range.mpr (Nat.zero_lt_succ N₀)⟩
    (fun k=>‖b k*(21 / 20 : ℂ)^k‖)
  let M:=max M₀ 1
  have h7:∀ k : ℕ,‖b k‖ ≤ M*(20 / 21 : ℝ)^k:=fun k=>by
    have h1:‖b k*(21 / 20 : ℂ)^k‖ ≤ M:=by
      by_cases hk:k < N₀+1
      · exact le_max_of_le_left (Finset.le_sup' (fun k : ℕ=>‖b k*(21 / 20 : ℂ)^k‖) (mem_range.mpr hk))
      · have hk1:=hN₀ k (by omega)
        rw [dist_zero_right] at hk1;exact hk1.le.trans (le_max_right _ _)
    rw [norm_mul,norm_pow,show ‖(21 / 20 : ℂ)‖=(21 / 20 : ℝ) by norm_num] at h1;have h8:0 < (21 / 20 : ℝ)^k:=pow_pos (by norm_num) k
    calc ‖b k‖=(‖b k‖*(21 / 20 : ℝ)^k)*(20 / 21 : ℝ)^k:=by
          rw [mul_assoc,← mul_pow];norm_num
      _ ≤ M*(20 / 21 : ℝ)^k:=mul_le_mul_of_nonneg_right h1 (by positivity)
  have h9:Summable (fun k : ℕ=>‖b k‖):=((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M).of_nonneg_of_le
      (fun _=>norm_nonneg _) h7
  have Y24:=D83 h9 (fun z hz =>
    h5 z (mem_ball_zero_iff.mpr (by rw [hz];norm_num)))
  have h10:Real.circleAverage (fun z=>‖g z‖^2) 0 1=Real.circleAverage (fun z=>‖f ((1 / 2 : ℝ) • z)‖^2) 0 1:=(by refine Real.circleAverage_congr_sphere fun z _=>?_;simp [g,real_smul]);rw [h10] at Y24;let h11 : ℝ:=∑' k : ℕ,‖b (k+1)‖^2
  have h12:‖f 0‖^2+h11=Real.circleAverage (fun z=>‖f ((1 / 2 : ℝ) • z)‖^2) 0 1:=(by have h0:=Y24.summable.tsum_eq_zero_add;rw [h6] at h0;rw [← h0,Y24.tsum_eq]);have h13:Summable (fun k : ℕ=>‖b (k+1)‖^2):=(summable_nat_add_iff 1).mpr Y24.summable;let z_τ : ℂ:=2*I*(τ : ℂ);have h14:‖z_τ‖=2*τ:=(by dsimp [z_τ];rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_I,mul_one,norm_real,norm_of_nonneg hτ_pos.le]);have h15:z_τ ∈ ball (0 : ℂ) (11 / 10):=(by rw [mem_ball_zero_iff,h14];linarith);have h16:g z_τ=f (I*(τ : ℂ)):=(by dsimp [g,z_τ];congr 1;push_cast;ring);have hs_shift:=(hasSum_nat_add_iff' 1).mpr (h5 z_τ h15);simp only [Finset.sum_range_one,h6,pow_zero,mul_one,h16] at hs_shift
  have h17:4*τ^2 < 1:=by nlinarith
  have h18:Summable (fun k : ℕ=>((2*τ)^(k+1))^2):=by
    have h1:(fun k : ℕ=>((2*τ)^(k+1))^2)=fun k=>(4*τ^2)*(4*τ^2)^k:=(by ext k;rw [← pow_mul,mul_comm (k+1) 2,pow_mul,show (2*τ)^2=4*τ^2 by ring];exact pow_succ' _ _);rw [h1];exact (summable_geometric_of_lt_one (by positivity) h17).mul_left _
  have h19:∑' k : ℕ,((2*τ)^(k+1))^2=(4*τ^2) / (1 - 4*τ^2):=by
    have h1:(fun k : ℕ=>((2*τ)^(k+1))^2)=fun k=>(4*τ^2)*(4*τ^2)^k:=(by ext k;rw [← pow_mul,mul_comm (k+1) 2,pow_mul,show (2*τ)^2=4*τ^2 by ring];exact pow_succ' _ _);rw [h1,tsum_mul_left,tsum_geometric_of_lt_one (by positivity) h17,div_eq_mul_inv]
  let h20 : ℝ:=∑' k : ℕ,((2*τ)^(k+1))^2;obtain ⟨hcs_sum,h42⟩:=D151 h13 (fun k=>pow_nonneg (by positivity) _) h18
  have h21:‖f (I*(τ : ℂ)) - f 0‖ ≤ ∑' k : ℕ,‖b (k+1)‖*(2*τ)^(k+1):=by
    have h22:Summable (fun k : ℕ=>‖b (k+1)*z_τ^(k+1)‖):=(by refine hcs_sum.congr fun k=>?_;rw [norm_mul (b (k+1)),norm_pow,h14]);rw [← hs_shift.tsum_eq]
    calc ‖∑' k : ℕ,b (k+1)*z_τ^(k+1)‖
        ≤ ∑' k : ℕ,‖b (k+1)*z_τ^(k+1)‖:=norm_tsum_le_tsum_norm h22
      _ = ∑' k : ℕ,‖b (k+1)‖*(2*τ)^(k+1):=tsum_congr fun k=>by
          rw [norm_mul,norm_pow,h14]
  have h23:‖f (I*(τ : ℂ)) - f 0‖^2 ≤ h11*h20:=(pow_le_pow_left₀ (norm_nonneg _) h21 2).trans h42;have h24:‖f (I*(τ : ℂ)) - f 0‖ ≤ Real.sqrt h11*Real.sqrt h20:=(by rw [← Real.sqrt_mul (tsum_nonneg fun _=>sq_nonneg _)];exact Real.le_sqrt_of_sq_le h23)
  have h25:‖f (I*(τ : ℂ))‖ ≤ ‖f 0‖+Real.sqrt h11*Real.sqrt h20:=by
    calc ‖f (I*(τ : ℂ))‖=‖f 0+(f (I*(τ : ℂ)) - f 0)‖:=by ring_nf
      _ ≤ ‖f 0‖+‖f (I*(τ : ℂ)) - f 0‖:=norm_add_le _ _
      _ ≤ ‖f 0‖+Real.sqrt h11*Real.sqrt h20:=add_le_add le_rfl h24
  have h26:‖f (I*(τ : ℂ))‖^2 - ‖f 0‖^2 ≤ (‖f 0‖^2+h11)*(Real.sqrt h20+h20):=by
    have h1:‖f (I*(τ : ℂ))‖^2 ≤ (‖f 0‖+Real.sqrt h11*Real.sqrt h20)^2:=pow_le_pow_left₀ (norm_nonneg _) h25 2;have h27:2*‖f 0‖*Real.sqrt h11 ≤ ‖f 0‖^2+h11:=(by have hsq:0 ≤ (‖f 0‖ - Real.sqrt h11)^2:=sq_nonneg _;have h29:Real.sqrt h11^2=h11:=Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _);nlinarith)
    have h30:h11 ≤ ‖f 0‖^2+h11:=le_add_of_nonneg_left (sq_nonneg _);have h31:0 ≤ h20:=tsum_nonneg fun _=>sq_nonneg _;have h32:0 ≤ Real.sqrt h20:=Real.sqrt_nonneg _;have h33:Real.sqrt h20^2=h20:=Real.sq_sqrt h31
    calc ‖f (I*(τ : ℂ))‖^2 - ‖f 0‖^2
        ≤ (‖f 0‖+Real.sqrt h11*Real.sqrt h20)^2 - ‖f 0‖^2:=by linarith
      _ = (2*‖f 0‖*Real.sqrt h11)*Real.sqrt h20+h11*h20:=by
          have h34:Real.sqrt h11^2=h11:=Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _);nlinarith
      _ ≤ (‖f 0‖^2+h11)*Real.sqrt h20+(‖f 0‖^2+h11)*h20:=by
          gcongr
      _ = (‖f 0‖^2+h11)*(Real.sqrt h20+h20):=by ring
  have h35:Real.sqrt h20+h20 ≤ (2005 / 1000 : ℝ)*τ:=by
    have h36:1 - 4 / 1000000 ≤ 1 - 4*τ^2:=by nlinarith
    have h37:0 < 1 - 4*τ^2:=by linarith
    have h38:h20 ≤ (20005 / 10000*τ)^2:=(by rw [show h20=_ from h19,div_le_iff₀ h37];nlinarith [mul_pos hτ_pos hτ_pos,pow_pos hτ_pos 3,pow_pos hτ_pos 4,mul_nonneg hτ_pos.le (sub_nonneg.2 hτ_le)]);have h39:h20 ≤ (4001 / 1000000 : ℝ)*τ:=(by rw [show h20=_ from h19,div_le_iff₀ h37];nlinarith [mul_pos hτ_pos hτ_pos,pow_pos hτ_pos 3,pow_pos hτ_pos 4,mul_nonneg hτ_pos.le (sub_nonneg.2 hτ_le)])
    have h40:Real.sqrt h20 ≤ (20005 / 10000 : ℝ)*τ:=Real.sqrt_le_iff.mpr ⟨by positivity,h38⟩;linarith
  rw [← h12]
  calc ‖f (I*(τ : ℂ))‖^2 - ‖f 0‖^2
      ≤ (‖f 0‖^2+h11)*(Real.sqrt h20+h20):=h26
    _ ≤ (‖f 0‖^2+h11)*((2005 / 1000 : ℝ)*τ) :=
        mul_le_mul_of_nonneg_left h35 (add_nonneg (sq_nonneg _) (tsum_nonneg fun _=>sq_nonneg _))
    _ = (2005 / 1000 : ℝ)*τ*(‖f 0‖^2+h11):=by ring
lemma D153 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (11 / 20))
    {r : ℝ} (hr:3 < r) (θ : ℝ) (q:Fin n) (m : ℕ) :
    ‖c_fn a ((n : ℝ)*R_coeff+3) β ((q : ℕ)+m*n+2)*((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ))‖ ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m ∧
    ‖c_fn a ((n : ℝ)*R_coeff+3) β ((q : ℕ)+m*n+2)*((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ))‖ ≤ Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^m:=by
  let k : ℕ:=(q : ℕ)+m*n+2;have h0:=D144 hn a hR_pos ha_bd hcrit_fn hβ k (by dsimp [k];omega)
  have h2:‖Complex.exp (-I*(((k : ℝ)*θ / (n : ℝ) : ℝ) : ℂ))‖=1:=(by rw [show -I*(((k : ℝ)*θ / (n : ℝ) : ℝ) : ℂ)=(((-(k : ℝ)*θ / (n : ℝ) : ℝ) : ℂ)*I) by push_cast;ring];exact norm_exp_ofReal_mul_I _)
  have hr0:0 < r:=by linarith
  rw [norm_mul,norm_mul,h2,mul_one,norm_real,norm_of_nonneg (Real.rpow_nonneg hr0.le _)];have h3:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have h4:(k : ℝ) / (n : ℝ)=2 / (n : ℝ)+((q : ℕ) : ℝ) / (n : ℝ)+(m : ℝ):=(by dsimp [k];push_cast;field_simp [h3];ring)
  have h94:(9 / 4 : ℝ)*r⁻¹ ≤ 3 / 4:=by rw [← div_eq_mul_inv,div_le_iff₀ hr0];linarith
  have h5:((9 / 4 : ℝ)*r⁻¹)^(((q : ℕ) : ℝ) / (n : ℝ)) ≤ 1:=Real.rpow_le_one (by positivity) (h94.trans (by norm_num)) (by positivity);have h6:((9 / 4 : ℝ)*r⁻¹)^m ≤ (3 / 4 : ℝ)^m:=pow_le_pow_left₀ (by positivity) h94 m
  have h7:((9 / 4 : ℝ)*r⁻¹)^(2 / (n : ℝ))=(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))):=(by rw [Real.mul_rpow (by norm_num) (inv_pos.mpr hr0).le,Real.inv_rpow hr0.le,← Real.rpow_neg hr0.le])
  have h8:((9 / 4 : ℝ)*r⁻¹)^(2 / (n : ℝ)) ≤ 1:=Real.rpow_le_one (by positivity) (h94.trans (by norm_num)) (by positivity)
  have h9:(9 / 4 : ℝ)^((k : ℝ) / (n : ℝ))*r^(-((k : ℝ) / (n : ℝ))) ≤ ((9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m:=by
    rw [Real.rpow_neg hr0.le,← Real.inv_rpow hr0.le,← Real.mul_rpow (by norm_num) (inv_pos.mpr hr0).le,h4,Real.rpow_add (by positivity),Real.rpow_add (by positivity),Real.rpow_natCast,← h7]
    calc ((9 / 4 : ℝ)*r⁻¹)^(2 / (n : ℝ))*((9 / 4 : ℝ)*r⁻¹)^(((q : ℕ) : ℝ) / (n : ℝ)) *
            ((9 / 4 : ℝ)*r⁻¹)^m
        ≤ ((9 / 4 : ℝ)*r⁻¹)^(2 / (n : ℝ))*1*(3 / 4 : ℝ)^m:=by gcongr
      _ = ((9 / 4 : ℝ)*r⁻¹)^(2 / (n : ℝ))*(3 / 4 : ℝ)^m:=by ring
  have h1:‖c_fn a ((n : ℝ)*R_coeff+3) β k‖*r^(-((k : ℝ) / (n : ℝ))) ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m:=by
    calc ‖c_fn a ((n : ℝ)*R_coeff+3) β k‖*r^(-((k : ℝ) / (n : ℝ)))
        ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^((k : ℝ) / (n : ℝ)))*r^(-((k : ℝ) / (n : ℝ))):=mul_le_mul_of_nonneg_right h0 (by positivity)
      _ ≤ Real.sqrt (2*(n : ℝ))*(((9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m):=by
          rw [mul_assoc];exact mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m:=by
          ring
  refine ⟨h1,h1.trans ?_⟩;have h10:(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))) ≤ 1:=h7 ▸ h8
  calc (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m
      = Real.sqrt (2*(n : ℝ))*((9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m:=by ring
    _ ≤ Real.sqrt (2*(n : ℝ))*1*(3 / 4 : ℝ)^m:=by gcongr
    _ = Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^m:=by ring
lemma D154 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (ha_diff:DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)))
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    (θ₀ : ℝ) (q:Fin n) :
    ContinuousOn (fun p : ℝ × ℝ=>D145 a ((n : ℝ)*R_coeff+3) p.1 θ₀ q
      (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 p.2)) (Ioi 3 ×ˢ Set.univ):=by
  let h0 : ℝ:=(n : ℝ)*R_coeff+3;let u : ℕ → ℝ:=fun m=>Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^m;have h1:Summable u:=(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h2:∀ m : ℕ,ContinuousOn (fun p : ℝ × ℝ =>
      c_fn a h0 (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 p.2) ((q : ℕ)+m*n+2)*((p.1^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ₀ / (n : ℝ) : ℝ)))
      (Ioi 3 ×ˢ Set.univ):=by
    intro m
    have hc_cont:ContinuousOn (fun θ : ℝ =>
        c_fn a h0 (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ) ((q : ℕ)+m*n+2)) univ:=by
      refine (D140 (by omega) a hR_pos ha_bd ha_diff _).continuousOn.comp
        (continuous_const.mul (continuous_circleMap 0 1)).continuousOn fun θ _=>?_
      rw [mem_ball_zero_iff,norm_mul,norm_real,norm_of_nonneg (by norm_num),circleMap_zero,norm_mul,Complex.ofReal_one,norm_one,one_mul,norm_exp_ofReal_mul_I,mul_one];norm_num
    have hr_cont:ContinuousOn (fun r : ℝ =>
        ((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) (Ioi 3) :=
      Complex.continuous_ofReal.comp_continuousOn
        (fun r hr=>ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const _ _ (Or.inl (by
          have:3 < r:=hr;linarith))))
    exact ((hc_cont.comp continuousOn_snd fun _ _=>trivial).mul
      (hr_cont.comp continuousOn_fst fun _ h=>h.1)).mul continuousOn_const
  have hunif:TendstoUniformlyOn (fun s:Finset ℕ=>fun p : ℝ × ℝ=>∑ m ∈ s,c_fn a h0 (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 p.2) ((q : ℕ)+m*n+2)*((p.1^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ₀ / (n : ℝ) : ℝ))) (fun p : ℝ × ℝ=>D145 a h0 p.1 θ₀ q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 p.2))
      atTop (Ioi 3 ×ˢ Set.univ):=by
    refine tendstoUniformlyOn_tsum h1 fun m p hp=>?_;have h3:((1 / 2 : ℝ) : ℂ)*circleMap 0 1 p.2 ∈ closedBall (0 : ℂ) (11 / 20):=(by rw [mem_closedBall_zero_iff,norm_mul,norm_real,norm_of_nonneg (by norm_num),circleMap_zero,norm_mul,Complex.ofReal_one,norm_one,one_mul,norm_exp_ofReal_mul_I,mul_one];norm_num);exact (D153 hn a hR_pos ha_bd hcrit_fn h3 hp.1 θ₀ q m).2
  exact hunif.continuousOn (Eventually.of_forall fun s=>continuousOn_finset_sum s fun m _=>h2 m).frequently
lemma D155 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (11 / 20)) (θ : ℝ) (q:Fin n) :
    ContinuousOn (fun r : ℝ=>D145 a ((n : ℝ)*R_coeff+3) r θ q β) (Ioi 3) ∧ ∀ r ∈ Ioi (3 : ℝ),‖D145 a ((n : ℝ)*R_coeff+3) r θ q β‖ ≤ 4*Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))):=by
  let h0 : ℝ:=(n : ℝ)*R_coeff+3;let C_w : ℝ:=4*Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))
  have h1:ContinuousOn (fun r : ℝ=>D145 a h0 r θ q β) (Ioi 3):=by
    let u : ℕ → ℝ:=fun m=>Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^m;have h2:Summable u:=(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hunif:TendstoUniformlyOn (fun s:Finset ℕ=>fun r : ℝ=>∑ m ∈ s,c_fn a h0 β ((q : ℕ)+m*n+2)*((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ))) (fun r : ℝ=>D145 a h0 r θ q β) atTop (Ioi 3):=by
      refine tendstoUniformlyOn_tsum h2 fun m r hr =>
        (D153 hn a hR_pos ha_bd hcrit_fn hβ hr θ q m).2
    refine hunif.continuousOn (Eventually.of_forall fun s=>continuousOn_finset_sum s fun m _=>?_).frequently
    have h3:ContinuousOn (fun r : ℝ =>
        ((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) (Ioi 3) :=
      Complex.continuous_ofReal.comp_continuousOn
        (fun r hr=>ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const _ _ (Or.inl (by
          have:3 < r:=hr;linarith))))
    exact (continuousOn_const.mul h3).mul continuousOn_const
  refine ⟨h1,fun r hr=>?_⟩;have h4:3 < r:=hr
  have h5:0 < r:=by linarith
  have h6:∀ m : ℕ,‖c_fn a h0 β ((q : ℕ)+m*n+2)*((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ))‖ ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m:=fun m=>(D153 hn a hR_pos ha_bd hcrit_fn hβ hr θ q m).1
  have hsum_maj:Summable (fun m : ℕ =>
      (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h7:Summable (fun m : ℕ=>‖c_fn a h0 β ((q : ℕ)+m*n+2)*((r^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((q : ℕ)+m*n+2 : ℕ) : ℝ)*θ / (n : ℝ) : ℝ))‖):=hsum_maj.of_nonneg_of_le (fun _=>norm_nonneg _) h6;dsimp [D145]
  calc ‖∑' m : ℕ,_‖ ≤ ∑' m : ℕ,‖_‖:=norm_tsum_le_tsum_norm h7
    _ ≤ ∑' m : ℕ,(Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ))*r^(-(2 / (n : ℝ))))*(3 / 4 : ℝ)^m :=
        Summable.tsum_le_tsum h6 h7 hsum_maj
    _ = C_w*r^(-(2 / (n : ℝ))):=by
        rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];dsimp [C_w];ring
lemma D156 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (11 / 20)) (θ : ℝ) (q:Fin n) :
    IntegrableOn (fun r : ℝ=>r^(1 / (n : ℝ) - 1)*‖D145 a ((n : ℝ)*R_coeff+3) r θ q β‖^2) (Ioi 3):=by
  let h0 : ℝ:=(n : ℝ)*R_coeff+3;let C_w : ℝ:=4*Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ));let α_int : ℝ:=1+3 / (n : ℝ)
  have Y57:1 < α_int:=by dsimp [α_int];linarith [show (0 : ℝ) < 3 / (n : ℝ) by positivity]
  have Y92:=(H4.D100 (by norm_num:(0 : ℝ) < 3) Y57).1.const_mul (C_w^2);obtain ⟨hW_cont,h4⟩:=D155 hn a hR_pos ha_bd hcrit_fn hβ θ q
  have Y76:ContinuousOn (fun r : ℝ=>r^(1 / (n : ℝ) - 1)*‖D145 a h0 r θ q β‖^2) (Ioi 3):=by
    have h1:ContinuousOn (fun r : ℝ=>r^(1 / (n : ℝ) - 1)) (Ioi 3):=fun r hr =>
      ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const _ _ (Or.inl (by
        have:3 < r:=hr;linarith)))
    exact h1.mul ((hW_cont.norm).pow 2)
  refine Y92.mono' (Y76.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h2:3 < r:=hr
  have hr0:0 < r:=by linarith
  rw [norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (sq_nonneg _))];have h3:‖D145 a h0 r θ q β‖^2 ≤ C_w^2*r^(-(4 / (n : ℝ))):=(by have h1:=pow_le_pow_left₀ (norm_nonneg _) (h4 r hr) 2;rw [mul_pow,← Real.rpow_natCast (r^(-(2 / (n : ℝ)))),← Real.rpow_mul hr0.le] at h1;rw [show (-(2 / (n : ℝ)))*((2 : ℕ) : ℝ)=-(4 / (n : ℝ)) by push_cast;ring] at h1;exact h1)
  calc r^(1 / (n : ℝ) - 1)*‖D145 a h0 r θ q β‖^2
      ≤ r^(1 / (n : ℝ) - 1)*(C_w^2*r^(-(4 / (n : ℝ)))):=mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hr0.le _)
    _ = C_w^2*(r^(1 / (n : ℝ) - 1)*r^(-(4 / (n : ℝ)))):=by ring
    _ = C_w^2*r^(-α_int):=by
        rw [← Real.rpow_add hr0];congr 2;dsimp [α_int];ring
lemma D157 (z : ℤ):Complex.exp (-I*(((z : ℤ) : ℝ) : ℂ)*(Real.pi : ℂ))=(-1 : ℂ)^z:=by
  have h1 : -I*(((z : ℤ) : ℝ) : ℂ)*(Real.pi : ℂ)=(z : ℂ)*(-(Real.pi*I)):=by push_cast;ring
  rw [h1,Complex.exp_int_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]
lemma D158 {n : ℕ} (hn:6 ≤ n) (k : ℕ):11 / 6 ≤ (2*(k+1) : ℝ) - 1 / (n : ℝ) ∧ (3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)) ≤ (3 : ℝ)^(1 / (n : ℝ))*(6 / 11 : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ)):=by
  have h0:(1 : ℝ) ≤ (k : ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h2:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
  have h1:1 / (n : ℝ) ≤ 1 / 6:=one_div_le_one_div_of_le (by norm_num) h2
  have h3:11 / 6 ≤ (2*(k+1) : ℝ) - 1 / (n : ℝ):=by linarith
  have h4:0 < (2*(k+1) : ℝ) - 1 / (n : ℝ):=by linarith
  have h5:((2*(k+1) : ℝ) - 1 / (n : ℝ))⁻¹ ≤ 6 / 11:=(by rw [← one_div,div_le_iff₀ h4];linarith);have h6:(3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ))=(3 : ℝ)^(1 / (n : ℝ))*(3 : ℝ)^(-(2*(k+1) : ℝ)):=(by rw [sub_eq_add_neg,Real.rpow_add (by norm_num)]);refine ⟨h3,?_⟩;rw [h6,div_eq_mul_inv]
  calc (3 : ℝ)^(1 / (n : ℝ))*(3 : ℝ)^(-(2*(k+1) : ℝ))*((2*(k+1) : ℝ) - 1 / (n : ℝ))⁻¹
      ≤ (3 : ℝ)^(1 / (n : ℝ))*(3 : ℝ)^(-(2*(k+1) : ℝ))*(6 / 11 : ℝ):=by gcongr
    _ = (3 : ℝ)^(1 / (n : ℝ))*(6 / 11 : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ)):=by ring
lemma D159 (k : ℕ):(9 / 4 : ℝ)^(2*(k+1) : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ))=(9 / 16 : ℝ)^(k+1):=by
  rw [Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num),← Real.mul_rpow (by norm_num) (by positivity)]
  have h0:(9 / 4 : ℝ)*(3 : ℝ)⁻¹=3 / 4:=by norm_num
  rw [h0,show (3 / 4 : ℝ)^(2*(k+1) : ℝ)=(3 / 4 : ℝ)^((2*(k+1) : ℕ) : ℝ) by
    push_cast;rfl,Real.rpow_natCast,pow_mul]
  norm_num
lemma D160 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (hcrit_half:∀ β ∈ closedBall (0 : ℂ) (1 / 2),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 2)
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (1 / 2)) :
    ∫ r in Ioi (3 : ℝ),r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a ((n : ℝ)*R_coeff+3) r 0 q β‖^2+∑ q:Fin n,‖D145 a ((n : ℝ)*R_coeff+3) r Real.pi q β‖^2) ≤
    (236 / 135 : ℝ)*(n : ℝ)^2:=by
  let h3 : ℝ:=(n : ℝ)*R_coeff+3;have h5 : β ∈ closedBall (0 : ℂ) (11 / 20):=closedBall_subset_closedBall (by norm_num) hβ;obtain ⟨c_t,_,hsumm,h80,h42,_⟩:=D143 hn a hR_pos ha_bd h5 (by norm_num:(1 : ℝ) ≤ 2) (by norm_num) (hcrit_half β hβ)
  have h6:∀ r : ℝ,3 < r → ∀ θ : ℝ,∀ q:Fin n,D145 a h3 r θ q β=H4.D98 c_t n (r / 2) θ q:=fun r hr θ q =>
    D146 a h3 (by norm_num:(0 : ℝ) < 2) h42 (by linarith) θ q
  let aq:Fin n → ℕ → ℝ:=fun q m=>‖c_t ((q : ℕ)+m*n+2)‖
  have h7:∀ q:Fin n,Summable (fun m : ℕ=>aq q m^2):=fun q=>by
    have hinj:Function.Injective (fun m : ℕ=>(q : ℕ)+m*n):=fun a₁ a₂ h=>by
      have:a₁*n=a₂*n:=by have h' : (q : ℕ)+a₁*n=(q : ℕ)+a₂*n:=h;omega
      exact mul_right_cancel₀ (by omega) this
    refine (hsumm.comp_injective hinj).congr fun m=>?_;dsimp [aq]
  have h8:∑ q:Fin n,∑' m : ℕ,aq q m^2 ≤ 2*(n : ℝ):=(by have h9:=H4.D95 (by omega:0 < n) hsumm;have h10:∀ q:Fin n,∑' m : ℕ,aq q m^2=∑' m : ℕ,‖c_t ((q : ℕ)+m*n+2)‖^2:=fun _=>rfl;rw [sum_congr rfl fun q _=>h10 q,← h9];exact h80)
  let h11 : ℕ → ℝ:=fun d =>
    if d=0 then 0 else if d % 2=1 then 0 else
    (if d=2 then (1 : ℝ) else 1 / 2)*(4 / 9 : ℝ)^(d / 2)
  let h12 : ℕ → ℝ:=fun k =>
    (if k=0 then (0 : ℝ) else if k=1 then 1 else 1 / 2)*(4 / 9 : ℝ)^k
  have hw_even_sum:HasSum h12 (28 / 45 : ℝ):=by
    have hg:HasSum (fun k : ℕ=>(1 / 2 : ℝ)*(4 / 9 : ℝ)^k) ((1 / 2 : ℝ)*(1 - 4 / 9)⁻¹):=(hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
    have h0:h12 0=0:=by simp [h12]
    have h1:h12 1=4 / 9:=by simp [h12]
    have hg1:HasSum (fun k : ℕ=>(1 / 2 : ℝ)*(4 / 9 : ℝ)^(k+2)) (8 / 45 : ℝ):=by
      have hs:=(hasSum_nat_add_iff' 2).mpr hg;simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs
      convert hs using 1 <;> first | rfl | norm_num
    rw [← hasSum_nat_add_iff' 2];simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h0,h1]
    have h13:(28 / 45 : ℝ) - 4 / 9=(8 / 45 : ℝ):=by norm_num
    rw [h13]
    refine hg1.congr_fun fun k=>by simp [h12]
  have Y52:HasSum h11 (28 / 45 : ℝ):=by
    have hinj:Function.Injective (fun k : ℕ=>2*k):=fun a₁ a₂ h=>by have h' : 2*a₁=2*a₂:=h;omega
    rw [← hinj.hasSum_iff (f:=h11) ?_]
    · refine hw_even_sum.congr_fun fun k=>?_
      dsimp [h11,h12]
      have hm2:(2*k) % 2=0:=by omega
      have hd2:(2*k) / 2=k:=by omega
      rcases k with _ | _ | k <;> simp [hm2,hd2]
    · intro d hd
      dsimp [h11]
      by_cases h0:d=0
      · exact (hd ⟨0,by show 2*0=d;omega⟩).elim
      · by_cases h16:d % 2=1
        · simp [h0,h16]
        · exact (hd ⟨d / 2,by show 2*(d / 2)=d;omega⟩).elim
  have h17:∀ d : ℕ,0 ≤ h11 d:=fun d=>by
    dsimp [h11];split_ifs <;> positivity
  have h18:Summable h11:=Y52.summable;have h19:∑' d : ℕ,h11 d=28 / 45:=Y52.tsum_eq
  have h20:∀ q:Fin n,∫ r in Ioi (3 : ℝ),r^(1 / (n : ℝ) - 1)*(‖D145 a h3 r 0 q β‖^2+‖D145 a h3 r Real.pi q β‖^2) ≤ ((2 / 3 : ℝ)*(n : ℝ)+56 / 45)*∑' m : ℕ,aq q m^2:=by
    intro q;let μ : Measure ℝ:=volume.restrict (Ioi 3);have h21:∫ r in Ioi (3 : ℝ),r^(1 / (n : ℝ) - 1)*(‖D145 a h3 r 0 q β‖^2+‖D145 a h3 r Real.pi q β‖^2)=∫ r,r^(1 / (n : ℝ) - 1)*(‖H4.D98 c_t n (r / 2) 0 q‖^2+‖H4.D98 c_t n (r / 2) Real.pi q‖^2) ∂μ:=(by refine setIntegral_congr_fun measurableSet_Ioi fun r hr=>?_;rw [h6 r hr 0 q,h6 r hr Real.pi q]);rw [h21]
    let uq : ℝ → ℕ → ℂ:=fun r m =>
      c_t ((q : ℕ)+m*n+2)*(((r / 2)^(-((((q : ℕ)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)
    let h22 : ℕ × ℕ → ℝ → ℝ:=fun pq r =>
      r^(1 / (n : ℝ) - 1)*(uq r pq.1*star (uq r pq.2)*(1+(-1 : ℂ)^((pq.1 : ℤ) - pq.2))).re
    have h23:∀ pq : ℕ × ℕ,Integrable (h22 pq) μ ∧ ∫ r,‖h22 pq r‖ ∂μ ≤ (if pq.1=pq.2 then (2 / 3 : ℝ)*(n : ℝ)*aq q pq.1^2 else 0)+h11 ((pq.1 : ℤ) - pq.2).natAbs*(aq q pq.1*aq q pq.2):=by
      intro pq;let k₁ : ℕ:=(q : ℕ)+pq.1*n+2;let k₂ : ℕ:=(q : ℕ)+pq.2*n+2;let h24 : ℝ:=(c_t k₁*star (c_t k₂)*(1+(-1 : ℂ)^((pq.1 : ℤ) - pq.2))).re;let Y13 : ℝ:=((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)+1 - 1 / (n : ℝ)
      have h25:4 ≤ k₁+k₂:=by dsimp [k₁,k₂];omega
      have Y57:1 < Y13:=by
        have h26:(4 : ℝ) / (n : ℝ) ≤ ((k₁+k₂ : ℕ) : ℝ) / (n : ℝ):=(by gcongr;exact_mod_cast h25)
        have h27:(0 : ℝ) < (n : ℝ):=by exact_mod_cast (by omega:0 < n)
        show 1 < ((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)+1 - 1 / (n : ℝ);linarith [h26,show (3 : ℝ) / (n : ℝ) > 0 by positivity,show (4 : ℝ) / (n : ℝ)=3 / (n : ℝ)+1 / (n : ℝ) by ring]
      have Y40:=H4.D100 (by norm_num:(0 : ℝ) < 3) Y57
      have h28:∀ r : ℝ,0 < r → r^(1 / (n : ℝ) - 1)*((r / 2)^(-((k₁ : ℝ) / (n : ℝ)))*(r / 2)^(-((k₂ : ℝ) / (n : ℝ))))=2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))*r^(-Y13):=fun r hr=>by
        have hr2_pos:0 < r / 2:=by positivity
        rw [← Real.rpow_add hr2_pos,show -((k₁ : ℝ) / (n : ℝ))+-((k₂ : ℝ) / (n : ℝ))=-(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)) by push_cast;ring,div_eq_mul_inv r 2,Real.mul_rpow hr.le (by norm_num),Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num),neg_neg]
        calc r^(1 / (n : ℝ) - 1)*(r^(-(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))) *
                2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)))
            = 2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))*(r^(1 / (n : ℝ) - 1)*r^(-(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)))):=by ring
          _ = 2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))*r^(-Y13):=by
              rw [← Real.rpow_add hr];congr 2;dsimp [Y13];ring
      have hF_ae:h22 pq =ᶠ[ae μ] fun r=>(h24*2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)))*r^(-Y13):=by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0:0 < r:=by have:3 < r:=hr;linarith
        dsimp [h22,uq]
        have h29:(c_t k₁*(((r / 2)^(-((k₁ : ℝ) / (n : ℝ))) : ℝ) : ℂ)*star (c_t k₂*(((r / 2)^(-((k₂ : ℝ) / (n : ℝ))) : ℝ) : ℂ))*(1+(-1 : ℂ)^((pq.1 : ℤ) - pq.2))).re=h24*((r / 2)^(-((k₁ : ℝ) / (n : ℝ)))*(r / 2)^(-((k₂ : ℝ) / (n : ℝ)))):=by
          rw [star_mul,Complex.star_def,Complex.conj_ofReal];have h1:c_t k₁*(((r / 2)^(-((k₁ : ℝ) / (n : ℝ))) : ℝ) : ℂ)*((((r / 2)^(-((k₂ : ℝ) / (n : ℝ))) : ℝ) : ℂ)*(starRingEnd ℂ) (c_t k₂))*(1+(-1 : ℂ)^((pq.1 : ℤ) - pq.2))=(c_t k₁*star (c_t k₂)*(1+(-1 : ℂ)^((pq.1 : ℤ) - pq.2)))*((((r / 2)^(-((k₁ : ℝ) / (n : ℝ)))*(r / 2)^(-((k₂ : ℝ) / (n : ℝ))) : ℝ)) : ℂ):=(by push_cast;simp only [Complex.star_def];ring);rw [h1,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
        refine (congrArg (fun x : ℝ => r^(1 / (n : ℝ) - 1)*x) h29).trans ?_
        calc r^(1 / (n : ℝ) - 1)*(h24*((r / 2)^(-((k₁ : ℝ) / (n : ℝ)))*(r / 2)^(-((k₂ : ℝ) / (n : ℝ)))))
            = h24*(r^(1 / (n : ℝ) - 1)*((r / 2)^(-((k₁ : ℝ) / (n : ℝ)))*(r / 2)^(-((k₂ : ℝ) / (n : ℝ))))):=by ring
          _ = h24*(2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))*r^(-Y13)):=by rw [h28 r hr0]
          _ = (h24*2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)))*r^(-Y13):=by ring
      have h30:Integrable (h22 pq) μ:=(Y40.1.const_mul (h24*2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)))).congr hF_ae.symm;refine ⟨h30,?_⟩
      have h31:∫ r,‖h22 pq r‖ ∂μ=|h24| * 2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))*(3^(1 - Y13) / (Y13 - 1)):=by
        have h32:(fun r=>‖h22 pq r‖) =ᶠ[ae μ]
            fun r=>(|h24| * 2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)))*r^(-Y13):=by
          filter_upwards [hF_ae,ae_restrict_mem measurableSet_Ioi] with r hr_eq hr
          have hr0:0 < r:=by have:3 < r:=hr;linarith
          rw [hr_eq,norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
        rw [integral_congr_ae h32,integral_const_mul,← Y40.2]
      rw [h31];let d : ℕ:=((pq.1 : ℤ) - pq.2).natAbs
      have h33 : |h24| ≤ (if d % 2=0 then (2 : ℝ) else 0)*(aq q pq.1*aq q pq.2):=by
        have h34:(1 : ℂ)+(-1 : ℂ)^((pq.1 : ℤ) - pq.2)=if d % 2=0 then 2 else 0:=by
          by_cases hev:d % 2=0
          · have h2:(2 : ℤ) ∣ (pq.1 : ℤ) - pq.2:=by
              exact_mod_cast Int.ofNat_dvd_left.mpr (Nat.dvd_of_mod_eq_zero hev)
            obtain ⟨m,hm⟩:=h2;rw [if_pos hev,hm,zpow_mul];norm_num
          · have h36 : ¬ (2 : ℤ) ∣ (pq.1 : ℤ) - pq.2:=by
              intro h2;exact hev (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd_left.mp (by exact_mod_cast h2)))
            have hodd : Odd ((pq.1 : ℤ) - pq.2):=by
              rw [← Int.not_even_iff_odd];rintro ⟨k,hk⟩;exact h36 ⟨k,by linarith⟩
            obtain ⟨m,hm⟩:=hodd
            rw [if_neg hev,hm,zpow_add₀ (by norm_num),zpow_mul];norm_num
        dsimp [h24];rw [h34]
        split_ifs with hev
        · calc |(c_t k₁*star (c_t k₂)*2).re| ≤ ‖c_t k₁*star (c_t k₂)*2‖:=Complex.abs_re_le_norm _
            _ = 2*(aq q pq.1*aq q pq.2):=by
                rw [norm_mul,norm_mul,norm_star,Complex.norm_ofNat];dsimp [aq];ring
        · simp
      have h37:2^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))*3^(1 - Y13)=3^(1 / (n : ℝ))*(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)):=by
        have h38:1 - Y13=1 / (n : ℝ) - ((k₁+k₂ : ℕ) : ℝ) / (n : ℝ):=by dsimp [Y13];ring
        rw [h38,Real.rpow_sub (by norm_num),Real.div_rpow (by norm_num) (by norm_num)];ring
      have h39:(3 : ℝ)^(1 / (n : ℝ))*(2 / 3 : ℝ)^(4 / (n : ℝ)) ≤ 1:=by
        have h1:(3 : ℝ)^(1 / (n : ℝ))*(2 / 3 : ℝ)^(4 / (n : ℝ))=(16 / 27 : ℝ)^(1 / (n : ℝ)):=by
          have h4:(2 / 3 : ℝ)^(4 / (n : ℝ))=((2 / 3 : ℝ)^(4 : ℕ))^(1 / (n : ℝ)):=(by rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];congr 1;ring);rw [h4,← Real.mul_rpow (by norm_num) (by positivity)];norm_num
        rw [h1];exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
      have h37':|h24| * (2 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)) * ((3 : ℝ)^(1 - Y13) / (Y13 - 1))=|h24| * ((2 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))*(3 : ℝ)^(1 - Y13) / (Y13 - 1)):=by ring
      rw [h37',h37];have hα_sub : Y13 - 1=(((k₁+k₂ - 1 : ℕ) : ℝ)) / (n : ℝ):=(by dsimp [Y13];rw [Nat.cast_sub (by omega:1 ≤ k₁+k₂),Nat.cast_one];ring)
      have h40:d*n+4 ≤ k₁+k₂:=by
        have h41:d ≤ pq.1+pq.2:=by dsimp [d];omega
        dsimp [k₁,k₂];have h42:d*n ≤ (pq.1+pq.2)*n:=Nat.mul_le_mul_right n h41;rw [add_mul] at h42;omega
      have h23_le:(3 : ℝ)^(1 / (n : ℝ))*(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)) ≤ (2 / 3 : ℝ)^(d : ℕ):=by
        have h43:(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)) ≤ (2 / 3 : ℝ)^(4 / (n : ℝ))*(2 / 3 : ℝ)^(d : ℕ):=by
          have h1:(4 / (n : ℝ))+(d : ℝ) ≤ ((k₁+k₂ : ℕ) : ℝ) / (n : ℝ):=by
            have hn0:(0 : ℝ) < (n : ℝ):=by exact_mod_cast (by omega:0 < n)
            rw [div_add' _ _ _ hn0.ne',le_div_iff₀ hn0]
            calc (4+(d : ℝ)*(n : ℝ)) / (n : ℝ)*(n : ℝ)=(d : ℝ)*(n : ℝ)+4:=by
                  field_simp [hn0.ne'];ring
              _ ≤ ((k₁+k₂ : ℕ) : ℝ):=by exact_mod_cast h40
          have hle:=Real.rpow_le_rpow_of_exponent_ge (x:=(2 / 3 : ℝ)) (by norm_num) (by norm_num) h1;rw [Real.rpow_add (by norm_num),Real.rpow_natCast] at hle;exact hle
        calc (3 : ℝ)^(1 / (n : ℝ))*(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))
            ≤ (3 : ℝ)^(1 / (n : ℝ))*((2 / 3 : ℝ)^(4 / (n : ℝ))*(2 / 3 : ℝ)^(d : ℕ)):=mul_le_mul_of_nonneg_left h43 (by positivity)
          _ = ((3 : ℝ)^(1 / (n : ℝ))*(2 / 3 : ℝ)^(4 / (n : ℝ)))*(2 / 3 : ℝ)^(d : ℕ):=by ring
          _ ≤ 1*(2 / 3 : ℝ)^(d : ℕ):=mul_le_mul_of_nonneg_right h39 (by positivity)
          _ = (2 / 3 : ℝ)^(d : ℕ):=one_mul _
      by_cases h45:pq.1=pq.2
      · have hd0:d=0:=by dsimp [d];rw [h45];simp
        have hC2 : |h24| ≤ 2*aq q pq.1^2:=(by have h1:=h33;rw [hd0,if_pos (by norm_num),← h45,← sq] at h1;exact h1);have hα_ge:(3 : ℝ) / (n : ℝ) ≤ Y13 - 1:=(by rw [hα_sub];gcongr;exact_mod_cast (by omega:3 ≤ k₁+k₂ - 1))
        have h48:(Y13 - 1)⁻¹ ≤ (n : ℝ) / 3:=by
          rw [← one_div,div_le_iff₀ (sub_pos.mpr Y57)];have h3n:(3 : ℝ) / (n : ℝ)*((n : ℝ) / 3)=1:=(by have hn0:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);field_simp [hn0]);nlinarith
        have h50:(2 / 3 : ℝ)^(d : ℕ)=1:=by rw [hd0,pow_zero]
        have h51 : |h24| * (3^(1 / (n : ℝ))*(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)) / (Y13 - 1)) ≤ (2 / 3 : ℝ)*(n : ℝ)*aq q pq.1^2:=by
          calc |h24| * (3^(1 / (n : ℝ))*(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)) / (Y13 - 1))
              ≤ (2*aq q pq.1^2)*(1*((n : ℝ) / 3)):=by refine mul_le_mul hC2 ?_ (by positivity) (by positivity);rw [div_eq_mul_inv];exact mul_le_mul (h23_le.trans_eq h50) h48 (by positivity) zero_le_one
            _ = (2 / 3 : ℝ)*(n : ℝ)*aq q pq.1^2:=by ring
        rw [if_pos h45];linarith [mul_nonneg (h17 d) (mul_nonneg (norm_nonneg (c_t k₁)) (norm_nonneg (c_t k₂)))]
      · rw [if_neg h45,zero_add]
        have h52:1 ≤ d:=by dsimp [d];omega
        by_cases hev:d % 2=0
        · have hd2:2 ≤ d:=by omega
          have h53:d*n+3 ≤ k₁+k₂ - 1:=by omega
          have hα_ge:(d : ℝ) ≤ Y13 - 1:=by
            rw [hα_sub]
            have hn0:(0 : ℝ) < (n : ℝ):=by exact_mod_cast (by omega:0 < n)
            rw [le_div_iff₀ hn0]
            calc (d : ℝ)*(n : ℝ) ≤ (d : ℝ)*(n : ℝ)+3:=by linarith
              _ ≤ ((k₁+k₂ - 1 : ℕ) : ℝ):=by exact_mod_cast h53
          have h48:(Y13 - 1)⁻¹ ≤ (d : ℝ)⁻¹:=inv_anti₀ (by exact_mod_cast h52) hα_ge
          have h54:2*(Y13 - 1)⁻¹ ≤ if d=2 then (1 : ℝ) else 1 / 2:=by
            by_cases h55:d=2
            · rw [if_pos h55];have hd2:(d : ℝ)=2:=by exact_mod_cast h55
              rw [hd2] at h48;linarith [show (2 : ℝ)⁻¹=1 / 2 by norm_num]
            · have hd4:(4 : ℝ) ≤ (d : ℝ):=by exact_mod_cast (by omega:4 ≤ d)
              rw [if_neg h55];have h57:(d : ℝ)⁻¹ ≤ 1 / 4:=(by rw [← one_div,div_le_iff₀ (by linarith)];linarith);linarith
          have h58:(2 / 3 : ℝ)^(d : ℕ)=(4 / 9 : ℝ)^(d / 2):=by
            conv_lhs=>rw [show d=2*(d / 2) by omega,pow_mul]
            norm_num
          have h59 : |h24| ≤ 2*(aq q pq.1*aq q pq.2):=by simpa [hev] using h33
          calc |h24| * (3^(1 / (n : ℝ))*(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ)) / (Y13 - 1))
              = |h24| * (Y13 - 1)⁻¹*(3^(1 / (n : ℝ))*(2 / 3 : ℝ)^(((k₁+k₂ : ℕ) : ℝ) / (n : ℝ))):=by rw [div_eq_mul_inv];ring
            _ ≤ ((2*(aq q pq.1*aq q pq.2))*(Y13 - 1)⁻¹)*(2 / 3 : ℝ)^(d : ℕ):=by
                refine mul_le_mul (mul_le_mul_of_nonneg_right h59 (by positivity)) h23_le (by positivity) (by positivity)
            _ = (2*(Y13 - 1)⁻¹)*(2 / 3 : ℝ)^(d : ℕ)*(aq q pq.1*aq q pq.2):=by ring
            _ ≤ ((if d=2 then (1 : ℝ) else 1 / 2)*(4 / 9 : ℝ)^(d / 2))*(aq q pq.1*aq q pq.2):=by
                rw [h58]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h54 (by positivity)) (by positivity)
            _ = h11 d*(aq q pq.1*aq q pq.2):=by
                dsimp [h11];rw [if_neg (show d ≠ 0 by omega),if_neg (show ¬ d % 2=1 by omega)]
        · have hC0 : |h24|=0:=le_antisymm (by simpa [hev] using h33) (abs_nonneg _)
          rw [hC0,zero_mul];exact mul_nonneg (h17 d) (by positivity)
    obtain ⟨h81,h82⟩:=H4.D101 h17 h18 (fun _=>norm_nonneg _) (h7 q)
    have Y77:Summable (fun pq : ℕ × ℕ =>
        if pq.1=pq.2 then (2 / 3 : ℝ)*(n : ℝ)*aq q pq.1^2 else 0):=by
      have hinj:Function.Injective (fun m : ℕ=>(m,m)):=fun a₁ a₂ h=>(Prod.ext_iff.mp h).1
      rw [← hinj.summable_iff (fun pq hpq=>by
        split_ifs with h
        · exact (hpq ⟨pq.1,Prod.ext rfl h⟩).elim
        · rfl)]
      simpa [Function.comp_def] using (h7 q).mul_left ((2 / 3 : ℝ)*(n : ℝ))
    have Y81:Summable (fun pq : ℕ × ℕ=>∫ r,‖h22 pq r‖ ∂μ):=by
      refine (Y77.add h81).of_nonneg_of_le
        (fun _=>integral_nonneg fun _=>norm_nonneg _) (fun pq=>(h23 pq).2)
    have h61:=integral_tsum_of_summable_integral_norm
      (fun pq=>(h23 pq).1) Y81
    have h62:(fun r=>r^(1 / (n : ℝ) - 1)*(‖H4.D98 c_t n (r / 2) 0 q‖^2+‖H4.D98 c_t n (r / 2) Real.pi q‖^2)) =ᶠ[ae μ]
        fun r=>∑' pq : ℕ × ℕ,h22 pq r:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have h63:1 < r / 2:=by have:3 < r:=hr;linarith
      have hr2_pos:0 < r / 2:=by linarith
      have h0:=H4.D102 c_t hn hsumm h63 0 q;have hpi:=H4.D102 c_t hn hsumm h63 Real.pi q;have h65:=H4.D97 c_t hn hsumm h63
      have h66:Summable (fun m : ℕ=>‖uq r m‖):=by
        have h1:=((H4.D94 (by omega:0 < n)).summable_iff.mpr h65).comp_injective
          (fun m₁ m₂ heq=>by simpa using congrArg Prod.snd heq:Function.Injective (fun m : ℕ=>(q,m)))
        refine Summable.congr h1 fun m=>?_;dsimp [uq,H4.D94];rw [norm_mul,norm_real,norm_of_nonneg (Real.rpow_nonneg hr2_pos.le _)]
      have h67:Summable (fun m : ℕ=>‖star (uq r m)‖):=by simpa [norm_star] using h66
      have h68:Summable (fun pq : ℕ × ℕ=>‖uq r pq.1*star (uq r pq.2)‖):=(summable_mul_of_summable_norm h66 h67).norm
      have hs_re_0:Summable (fun pq : ℕ × ℕ =>
          (uq r pq.1*star (uq r pq.2)*Complex.exp (-I*((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ)*(0 : ℂ))).re):=by
        refine Summable.of_norm_bounded h68 fun pq=>?_;rw [norm_eq_abs,mul_zero,Complex.exp_zero,mul_one];exact Complex.abs_re_le_norm _
      have h69:Summable (fun pq : ℕ × ℕ =>
          (uq r pq.1*star (uq r pq.2)*Complex.exp (-I*((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ)*(Real.pi : ℂ))).re):=by
        refine Summable.of_norm_bounded h68 fun pq=>?_;rw [norm_eq_abs]
        calc |(uq r pq.1*star (uq r pq.2)*_).re| ≤ ‖uq r pq.1*star (uq r pq.2)*_‖ :=
              Complex.abs_re_le_norm _
          _ = ‖uq r pq.1*star (uq r pq.2)‖:=by
              rw [norm_mul,show (-I*((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ)*(Real.pi : ℂ))=(((( -((pq.1 : ℤ) - pq.2 : ℝ)*Real.pi : ℝ)) : ℂ)*I) by push_cast;ring,norm_exp_ofReal_mul_I,mul_one]
      rw [h0,hpi];try simp only [Complex.ofReal_zero]
      rw [← hs_re_0.tsum_add h69,← tsum_mul_left];refine tsum_congr fun pq=>?_;dsimp [h22,uq];rw [← Complex.add_re,← mul_add];congr 2
      have h70:Complex.exp (-I*(((pq.1 : ℤ) - pq.2 : ℤ) : ℂ)*(0 : ℂ))=1:=by simp
      have h71:Complex.exp (-I*(((pq.1 : ℤ) - pq.2 : ℤ) : ℂ)*(Real.pi : ℂ))=(-1 : ℂ)^((pq.1 : ℤ) - pq.2):=by simpa [Complex.ofReal_intCast] using D157 ((pq.1 : ℤ) - pq.2)
      rw [h70,h71]
    rw [integral_congr_ae h62,← h61]
    have h72:Summable (fun pq : ℕ × ℕ=>∫ r,h22 pq r ∂μ):=Y81.of_norm_bounded (fun pq=>by rw [norm_eq_abs];exact abs_integral_le_integral_abs)
    have h73:∑' pq : ℕ × ℕ,∫ r,h22 pq r ∂μ ≤ ∑' pq : ℕ × ℕ,((if pq.1=pq.2 then (2 / 3 : ℝ)*(n : ℝ)*aq q pq.1^2 else 0)+h11 ((pq.1 : ℤ) - pq.2).natAbs*(aq q pq.1*aq q pq.2)):=by
      refine Summable.tsum_le_tsum (fun pq=>(le_abs_self _).trans
        ((abs_integral_le_integral_abs).trans (h23 pq).2)) h72 (Y77.add h81)
    rw [Y77.tsum_add h81] at h73
    have h74:∑' pq : ℕ × ℕ,(if pq.1=pq.2 then (2 / 3 : ℝ)*(n : ℝ)*aq q pq.1^2 else 0)=(2 / 3 : ℝ)*(n : ℝ)*∑' m : ℕ,aq q m^2:=by
      have hinj:Function.Injective (fun m : ℕ=>(m,m)):=fun a₁ a₂ h=>(Prod.ext_iff.mp h).1
      rw [← hinj.tsum_eq (f:=fun pq : ℕ × ℕ =>
          if pq.1=pq.2 then (2 / 3 : ℝ)*(n : ℝ)*aq q pq.1^2 else 0) (fun pq hpq=>by
        by_cases h:pq.1=pq.2
        · exact ⟨pq.1,Prod.ext rfl h⟩
        · exact (hpq (by simp [h])).elim)]
      simp only [↓reduceIte,tsum_mul_left]
    rw [h74] at h73;rw [h19] at h82;linarith [h82]
  have h75:∀ q:Fin n,IntegrableOn (fun r : ℝ=>r^(1 / (n : ℝ) - 1)*‖D145 a h3 r 0 q β‖^2) (Ioi 3):=fun q =>
    D156 hn a hR_pos ha_bd hcrit_fn h5 0 q
  have h76:∀ q:Fin n,IntegrableOn (fun r : ℝ=>r^(1 / (n : ℝ) - 1)*‖D145 a h3 r Real.pi q β‖^2) (Ioi 3):=fun q =>
    D156 hn a hR_pos ha_bd hcrit_fn h5 Real.pi q
  have h77:∫ r in Ioi (3 : ℝ),r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a h3 r 0 q β‖^2+∑ q:Fin n,‖D145 a h3 r Real.pi q β‖^2)=∑ q:Fin n,∫ r in Ioi (3 : ℝ),r^(1 / (n : ℝ) - 1)*(‖D145 a h3 r 0 q β‖^2+‖D145 a h3 r Real.pi q β‖^2):=by
    have heq:(fun r : ℝ=>r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a h3 r 0 q β‖^2+∑ q:Fin n,‖D145 a h3 r Real.pi q β‖^2))=fun r : ℝ=>∑ q:Fin n,r^(1 / (n : ℝ) - 1)*(‖D145 a h3 r 0 q β‖^2+‖D145 a h3 r Real.pi q β‖^2):=(by ext r;rw [← Finset.sum_add_distrib,Finset.mul_sum]);rw [heq]
    exact integral_finset_sum _ fun q _=>by
      exact ((h75 q).add (h76 q)).congr_fun (fun r _=>by simp only [Pi.add_apply,mul_add]) measurableSet_Ioi
  rw [h77]
  calc ∑ q:Fin n,∫ r in Ioi (3 : ℝ),r^(1 / (n : ℝ) - 1) *
          (‖D145 a h3 r 0 q β‖^2+‖D145 a h3 r Real.pi q β‖^2)
      ≤ ∑ q:Fin n,((2 / 3 : ℝ)*(n : ℝ)+56 / 45)*∑' m : ℕ,aq q m^2:=Finset.sum_le_sum fun q _=>h20 q
    _ = ((2 / 3 : ℝ)*(n : ℝ)+56 / 45)*∑ q:Fin n,∑' m : ℕ,aq q m^2:=by
        rw [← Finset.mul_sum]
    _ ≤ ((2 / 3 : ℝ)*(n : ℝ)+56 / 45)*(2*(n : ℝ)) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ ≤ (236 / 135 : ℝ)*(n : ℝ)^2:=by
        have hn6:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
        nlinarith
set_option maxHeartbeats 1600000 in
lemma D161 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (ha_diff:DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)))
    (hcrit_half:∀ β ∈ closedBall (0 : ℂ) (1 / 2),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 2)
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {τ : ℝ} (hτ_pos:0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    let Y0:=(n : ℝ)*R_coeff+3
    let L_r:=fun (β : ℂ) (r : ℝ)=>r^(1 / (n : ℝ) - 1)*(2*(D145 a Y0 r 0 ⟨n - 2,by omega⟩ β).re+2*(D145 a Y0 r Real.pi ⟨n - 2,by omega⟩ β).re)
    IntegrableOn (L_r (I*(τ : ℂ))) (Ioi 3) ∧ IntegrableOn (L_r 0) (Ioi 3) ∧ ∫ r in Ioi (3 : ℝ),(L_r (I*(τ : ℂ)) r - L_r 0 r) ≤ (27 / 100 : ℝ)*(n : ℝ)^2*τ:=by
  dsimp only;let Y0 : ℝ:=(n : ℝ)*R_coeff+3
  let L_r : ℂ → ℝ → ℝ:=fun β r=>r^(1 / (n : ℝ) - 1)*(2*(D145 a Y0 r 0 ⟨n - 2,by omega⟩ β).re+2*(D145 a Y0 r Real.pi ⟨n - 2,by omega⟩ β).re)
  have h0:∀ β ∈ closedBall (0 : ℂ) (11 / 20),IntegrableOn (L_r β) (Ioi 3) ∧ ∫ r in Ioi (3 : ℝ),L_r β r=4*(D148 a Y0 β).re:=by
    intro β hβ;let μ : Measure ℝ:=volume.restrict (Ioi 3);let C_w : ℝ:=4*Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2 / (n : ℝ));let α_L : ℝ:=1+1 / (n : ℝ)
    have hαL_gt1:1 < α_L:=by dsimp [α_L];linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have Y92:=(H4.D100 (by norm_num:(0 : ℝ) < 3) hαL_gt1).1.const_mul (4*C_w)
    obtain ⟨h78,h79⟩:=D155 hn a hR_pos ha_bd hcrit_fn hβ 0 ⟨n - 2,by omega⟩
    obtain ⟨h80,h81⟩:=D155 hn a hR_pos ha_bd hcrit_fn hβ Real.pi ⟨n - 2,by omega⟩
    have Y95:ContinuousOn (L_r β) (Ioi 3):=by
      have h1:ContinuousOn (fun r : ℝ=>r^(1 / (n : ℝ) - 1)) (Ioi 3):=fun r hr =>
        ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const _ _ (Or.inl (by
          have:3 < r:=hr;linarith)))
      exact h1.mul (((continuousOn_const.mul (Complex.continuous_re.continuousOn.comp h78 (mapsTo_univ _ _)))).add
        ((continuousOn_const.mul (Complex.continuous_re.continuousOn.comp h80 (mapsTo_univ _ _)))))
    have h4:IntegrableOn (L_r β) (Ioi 3):=by
      refine Y92.mono' (Y95.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have h5:3 < r:=hr
      have hr0:0 < r:=by linarith
      rw [norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr0.le _)];have h7 : |2*(D145 a Y0 r 0 ⟨n - 2,by omega⟩ β).re| ≤ 2*(C_w*r^(-(2 / (n : ℝ)))):=(by rw [abs_mul,abs_of_pos (by norm_num)];exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h79 r hr)) (by norm_num));have h8 : |2*(D145 a Y0 r Real.pi ⟨n - 2,by omega⟩ β).re| ≤ 2*(C_w*r^(-(2 / (n : ℝ)))):=(by rw [abs_mul,abs_of_pos (by norm_num)];exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h81 r hr)) (by norm_num))
      have h9 : |2*(D145 a Y0 r 0 ⟨n - 2,by omega⟩ β).re+2*(D145 a Y0 r Real.pi ⟨n - 2,by omega⟩ β).re| ≤ 4*C_w*r^(-(2 / (n : ℝ))):=(abs_add_le _ _).trans (by linarith)
      calc r^(1 / (n : ℝ) - 1)*|2*_+2*_|
          ≤ r^(1 / (n : ℝ) - 1)*(4*C_w*r^(-(2 / (n : ℝ)))):=mul_le_mul_of_nonneg_left h9 (Real.rpow_nonneg hr0.le _)
        _ = (4*C_w)*(r^(1 / (n : ℝ) - 1)*r^(-(2 / (n : ℝ)))):=by ring
        _ = (4*C_w)*r^(-α_L):=by rw [← Real.rpow_add hr0];congr 2;dsimp [α_L];ring
    let C₀ : ℝ:=4*Real.sqrt (2*(n : ℝ))*(3 : ℝ)^(1 / (n : ℝ))
    let h10 : ℕ → ℝ → ℝ:=fun k r =>
      4*(c_fn a Y0 β (2*(k+1)*n)*((r^(1 / (n : ℝ) - 1 - (2*(k+1) : ℝ)) : ℝ) : ℂ)).re
    have h11:∀ k : ℕ,Integrable (h10 k) μ ∧ ∫ r,h10 k r ∂μ=4*(c_fn a Y0 β (2*(k+1)*n)*(((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)) : ℝ) : ℂ)).re ∧ ∫ r,‖h10 k r‖ ∂μ ≤ (C₀*(6 / 11 : ℝ))*(9 / 16 : ℝ)^(k+1):=by
      intro k;let α_k : ℝ:=(2*(k+1) : ℝ)+1 - 1 / (n : ℝ)
      have Y57:1 < α_k:=by
        have hk1:(1 : ℝ) ≤ (k : ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
        have hn6:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
        have h1:1 / (n : ℝ) ≤ 1 / 6:=one_div_le_one_div_of_le (by norm_num) hn6;dsimp [α_k];linarith
      have Y40:=H4.D100 (by norm_num:(0 : ℝ) < 3) Y57;let h14 : ℝ:=4*(c_fn a Y0 β (2*(k+1)*n)).re
      have h16:∀ r : ℝ,h10 k r=h14*r^(-α_k):=fun r=>by
        dsimp [h10,h14];rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
        have h17 : -α_k=1 / (n : ℝ) - 1 - (2*(k+1) : ℝ):=by dsimp [α_k];ring
        rw [h17];ring
      simp_rw [h16];have h18:Integrable (fun r=>h14*r^(-α_k)) μ:=Y40.1.const_mul h14
      have h19:∫ r,h14*r^(-α_k) ∂μ=4*(c_fn a Y0 β (2*(k+1)*n)*(((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)) : ℝ) : ℂ)).re:=by
        rw [integral_const_mul,Y40.2,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
        have h1:1 - α_k=1 / (n : ℝ) - (2*(k+1) : ℝ):=by dsimp [α_k];ring
        have h2 : α_k - 1=(2*(k+1) : ℝ) - 1 / (n : ℝ):=by dsimp [α_k];ring
        rw [h1,h2];dsimp [h14];ring
      have h20:∫ r,‖h14*r^(-α_k)‖ ∂μ ≤ (C₀*(6 / 11 : ℝ))*(9 / 16 : ℝ)^(k+1):=by
        have h21:(fun r=>‖h14*r^(-α_k)‖) =ᶠ[ae μ] fun r=> |h14| * r^(-α_k):=by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hr0:0 < r:=by have:3 < r:=hr;linarith
          rw [norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
        rw [integral_congr_ae h21,integral_const_mul,Y40.2];have hbd:=D144 hn a hR_pos ha_bd hcrit_fn hβ (2*(k+1)*n) (by nlinarith [Nat.zero_le (k*n)]);have h24:((2*(k+1)*n : ℕ) : ℝ) / (n : ℝ)=(2*(k+1) : ℝ):=(by push_cast;field_simp [Nat.cast_ne_zero.mpr (by omega:n ≠ 0)]);rw [h24] at hbd
        have h25 : |h14| ≤ 4*Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2*(k+1) : ℝ):=by
          dsimp [h14];rw [abs_mul,abs_of_pos (by norm_num)]
          exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans
            (by linarith [mul_le_mul_of_nonneg_left hbd (by norm_num:(0 : ℝ) ≤ 4)])
        obtain ⟨h62,h82⟩:=D158 hn k
        have h26:(3 : ℝ)^(1 - α_k) / (α_k - 1)=(3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)):=by
          have h1:1 - α_k=1 / (n : ℝ) - (2*(k+1) : ℝ):=by dsimp [α_k];ring
          have h2 : α_k - 1=(2*(k+1) : ℝ) - 1 / (n : ℝ):=by dsimp [α_k];ring
          rw [h1,h2]
        calc |h14| * (3^(1 - α_k) / (α_k - 1))
            ≤ (4*Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2*(k+1) : ℝ))*((3 : ℝ)^(1 / (n : ℝ))*(6 / 11 : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ))):=mul_le_mul h25 (h26 ▸ h82) (by positivity) (by positivity)
          _ = (C₀*(6 / 11 : ℝ))*((9 / 4 : ℝ)^(2*(k+1) : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ))):=by
              dsimp [C₀];ring
          _ = (C₀*(6 / 11 : ℝ))*(9 / 16 : ℝ)^(k+1):=by rw [D159]
      rw [funext h16];exact ⟨h18,h19,h20⟩
    have h27:Summable (fun k : ℕ=>∫ r,‖h10 k r‖ ∂μ):=by
      have hg:Summable (fun k : ℕ=>(C₀*(6 / 11 : ℝ))*(9 / 16 : ℝ)^(k+1)):=((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun a₁ a₂ h=>by omega)).mul_left _
      exact hg.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _) (fun k=>(h11 k).2.2)
    have h28:=integral_tsum_of_summable_integral_norm
      (fun k=>(h11 k).1) h27
    have h29:L_r β =ᶠ[ae μ] fun r=>∑' k : ℕ,h10 k r:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have h30:3 < r:=hr
      have hr0:0 < r:=by linarith
      let t_0 : ℕ → ℂ:=fun m=>c_fn a Y0 β ((n - 2)+m*n+2)*((r^(-((((n - 2)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((n - 2)+m*n+2 : ℕ) : ℝ)*0 / (n : ℝ) : ℝ));let h31 : ℕ → ℂ:=fun m=>c_fn a Y0 β ((n - 2)+m*n+2)*((r^(-((((n - 2)+m*n+2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)*Complex.exp (-I*((((n - 2)+m*n+2 : ℕ) : ℝ)*Real.pi / (n : ℝ) : ℝ))
      have ht_summ:Summable (fun m : ℕ=>Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^(m+1)):=((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun a₁ a₂ h=>by omega)).mul_left _
      have h32:∀ m : ℕ,‖t_0 m‖ ≤ Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^(m+1):=by
        intro m
        have h33:(n - 2)+m*n+2=(m+1)*n:=by rw [add_mul,one_mul];omega
        have hbd:=D144 hn a hR_pos ha_bd hcrit_fn hβ ((n - 2)+m*n+2) (by omega)
        have hkn:(((n - 2)+m*n+2 : ℕ) : ℝ) / (n : ℝ)=((m+1 : ℕ) : ℝ):=(by rw [h33];push_cast;field_simp [Nat.cast_ne_zero.mpr (by omega:n ≠ 0)]);dsimp [t_0];rw [mul_zero,zero_div,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,norm_mul,norm_real,norm_of_nonneg (Real.rpow_nonneg hr0.le _),hkn,Real.rpow_neg hr0.le,← Real.inv_rpow hr0.le,Real.rpow_natCast]
        have h35:(9 / 4 : ℝ)*r⁻¹ ≤ 3 / 4:=by rw [← div_eq_mul_inv,div_le_iff₀ hr0];linarith
        rw [hkn,Real.rpow_natCast] at hbd
        calc ‖c_fn a Y0 β ((n - 2)+m*n+2)‖*r⁻¹^(m+1)
            ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(m+1))*r⁻¹^(m+1):=mul_le_mul_of_nonneg_right hbd (by positivity)
          _ = Real.sqrt (2*(n : ℝ))*((9 / 4 : ℝ)*r⁻¹)^(m+1):=by rw [mul_pow];ring
          _ ≤ Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^(m+1):=by gcongr
      have h36:∀ m : ℕ,‖h31 m‖ ≤ Real.sqrt (2*(n : ℝ))*(3 / 4 : ℝ)^(m+1):=by
        intro m
        have h37:‖h31 m‖=‖t_0 m‖:=by
          dsimp [h31,t_0]
          rw [mul_zero,zero_div,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,norm_mul,show (-I*(((((n - 2 + m*n + 2 : ℕ) : ℝ)*Real.pi / (n : ℝ)) : ℝ) : ℂ))=((-(((n - 2 + m*n + 2 : ℕ) : ℝ)*Real.pi / (n : ℝ)) : ℝ) : ℂ)*I by
              push_cast;ring,
            norm_exp_ofReal_mul_I,mul_one]
        rw [h37];exact h32 m
      have hs0:Summable t_0:=ht_summ.of_norm_bounded h32;have h38:Summable h31:=ht_summ.of_norm_bounded h36;have h39:(∑' m : ℕ,t_0 m)+∑' m : ℕ,h31 m=∑' m : ℕ,(t_0 m+h31 m):=(hs0.tsum_add h38).symm;have h40:(∑' m : ℕ,(t_0 m+h31 m)).re=∑' m : ℕ,(t_0 m+h31 m).re:=Complex.re_tsum (hs0.add h38)
      have h41:∀ m : ℕ,(t_0 m+h31 m).re=if m % 2=1 then 2*(c_fn a Y0 β ((m+1)*n)*((r^(-((m+1 : ℕ) : ℝ)) : ℝ) : ℂ)).re else 0:=by
        intro m
        have h33:(n - 2)+m*n+2=(m+1)*n:=by rw [add_mul,one_mul];omega
        have hkn:(((n - 2)+m*n+2 : ℕ) : ℝ) / (n : ℝ)=((m+1 : ℕ) : ℝ):=(by rw [h33];push_cast;field_simp [Nat.cast_ne_zero.mpr (by omega:n ≠ 0)])
        have h42:Complex.exp (-I*((((n - 2)+m*n+2 : ℕ) : ℝ)*Real.pi / (n : ℝ) : ℝ))=(-1 : ℂ)^(m+1):=by
          have h1:(-I*((((n - 2)+m*n+2 : ℕ) : ℝ)*Real.pi / (n : ℝ) : ℝ))=-I*((((m+1 : ℕ) : ℤ) : ℝ) : ℂ)*(Real.pi : ℂ):=(by rw [mul_div_right_comm,hkn];push_cast;ring);rw [h1,D157,zpow_natCast]
        dsimp [t_0,h31];rw [mul_zero,zero_div,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,h42,h33,show (((m+1)*n : ℕ) : ℝ) / (n : ℝ)=((m+1 : ℕ) : ℝ) by rw [Nat.cast_mul];exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))];rw [← Complex.add_re,show c_fn a Y0 β ((m+1)*n)*((r^(-((m+1 : ℕ) : ℝ)) : ℝ) : ℂ)+c_fn a Y0 β ((m+1)*n)*((r^(-((m+1 : ℕ) : ℝ)) : ℝ) : ℂ)*(-1 : ℂ)^(m+1)=(c_fn a Y0 β ((m+1)*n)*((r^(-((m+1 : ℕ) : ℝ)) : ℝ) : ℂ))*(1+(-1 : ℂ)^(m+1)) by ring]
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · rw [if_neg (by omega),show m+1=2*(m / 2)+1 by omega,pow_add,pow_mul];norm_num
        · rw [if_pos hm1,show m+1=2*(m / 2+1) by omega,pow_mul];norm_num [mul_re];ring
      have hinj:Function.Injective (fun k : ℕ=>2*k+1):=fun a₁ a₂ h=>by have h' : 2*a₁+1=2*a₂+1:=h;omega
      have h43:∑' m : ℕ,(t_0 m+h31 m).re=∑' k : ℕ,2*(c_fn a Y0 β (2*(k+1)*n)*((r^(-((2*(k+1) : ℕ) : ℝ)) : ℝ) : ℂ)).re:=by
        rw [← hinj.tsum_eq (f:=fun m=>(t_0 m+h31 m).re) fun m hm=>by
          by_contra hne;apply hm;show (t_0 m+h31 m).re=0
          rw [h41 m,if_neg (fun hodd=>hne ⟨m / 2,by show 2*(m / 2)+1=m;omega⟩)]]
        refine tsum_congr fun k=>?_;rw [h41 (2*k+1),if_pos (by omega)];congr 2
      dsimp [L_r];change r^(1 / (n : ℝ) - 1)*(2*(∑' m,t_0 m).re+2*(∑' m,h31 m).re)=_;rw [← mul_add,← Complex.add_re,h39,h40,h43,← tsum_mul_left,← tsum_mul_left];refine tsum_congr fun k=>?_;dsimp [h10];rw [mul_re,mul_re,ofReal_re,ofReal_im,ofReal_re,ofReal_im,mul_zero,sub_zero,sub_zero];have h44:r^(1 / (n : ℝ) - 1)*r^(-((2*(k+1) : ℕ) : ℝ))=r^(1 / (n : ℝ) - 1 - (2*(k+1) : ℝ)):=(by rw [← Real.rpow_add hr0];congr 2;push_cast;ring)
      calc r^(1 / (n : ℝ) - 1)*(2*(2*((c_fn a Y0 β (2*(k+1)*n)).re *
              r^(-((2*(k+1) : ℕ) : ℝ)))))
          = 4*((c_fn a Y0 β (2*(k+1)*n)).re*(r^(1 / (n : ℝ) - 1)*r^(-((2*(k+1) : ℕ) : ℝ)))):=by ring
        _ = 4*((c_fn a Y0 β (2*(k+1)*n)).re*r^(1 / (n : ℝ) - 1 - (2*(k+1) : ℝ))):=by
              rw [h44]
    refine ⟨h4,?_⟩;rw [integral_congr_ae h29,← h28]
    have h45:Summable (fun k : ℕ=>c_fn a Y0 β (2*(k+1)*n)*(((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)) : ℝ) : ℂ)):=by
      have hterm:Summable (fun k : ℕ=>(C₀ / 4*(6 / 11 : ℝ))*(9 / 16 : ℝ)^(k+1)):=((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun a₁ a₂ h=>by omega)).mul_left _
      refine (hterm.of_nonneg_of_le (fun _=>norm_nonneg _) fun k=>?_).of_norm;have hbd:=D144 hn a hR_pos ha_bd hcrit_fn hβ (2*(k+1)*n) (by nlinarith [Nat.zero_le (k*n)]);have h24:((2*(k+1)*n : ℕ) : ℝ) / (n : ℝ)=(2*(k+1) : ℝ):=(by push_cast;field_simp [Nat.cast_ne_zero.mpr (by omega:n ≠ 0)]);rw [h24] at hbd;obtain ⟨h62,h82⟩:=D158 hn k
      have Y21:0 < (2*(k+1) : ℝ) - 1 / (n : ℝ):=by linarith
      rw [norm_mul,norm_real,norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) Y21.le)]
      calc ‖c_fn a Y0 β (2*(k+1)*n)‖ *
              ((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)))
          ≤ (Real.sqrt (2*(n : ℝ))*(9 / 4 : ℝ)^(2*(k+1) : ℝ))*((3 : ℝ)^(1 / (n : ℝ))*(6 / 11 : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ))):=mul_le_mul hbd h82 (by positivity) (by positivity)
        _ = (C₀ / 4*(6 / 11 : ℝ))*(9 / 16 : ℝ)^(k+1):=by
            dsimp [C₀];rw [← D159];ring
    simp_rw [fun k=>(h11 k).2.1];dsimp [D148];rw [Complex.re_tsum h45,← tsum_mul_left]
  have h46:∀ w : ℂ,‖w‖=1 / 2 → ‖D148 a Y0 w‖ ≤ (15 / 44 : ℝ)*Real.sqrt (2*(n : ℝ)):=by
    intro w hw;have h47:w ∈ closedBall (0 : ℂ) (1 / 2):=mem_closedBall_zero_iff.mpr hw.le;have h48:w ∈ closedBall (0 : ℂ) (11 / 20):=closedBall_subset_closedBall (by norm_num) h47;obtain ⟨c_t,_,hsumm,h83,h84,_⟩:=D143 hn a hR_pos ha_bd h48 (by norm_num:(1 : ℝ) ≤ 2) (by norm_num) (hcrit_half w h47);let u_k : ℕ → ℂ:=fun k=>c_t (2*(k+1)*n);let v_k : ℕ → ℝ:=fun k=>(4 / 9 : ℝ)^(k+1)
    have e:∀ a:ℕ,2 ≤ 2*(a+1)*n:=fun a=>by nlinarith [Nat.zero_le (a*n)]
    have h49:Summable (fun k : ℕ=>‖u_k k‖^2):=by
      have hinj:Function.Injective (fun k : ℕ=>2*(k+1)*n - 2):=fun a₁ a₂ h=>by
        have h' : 2*(a₁+1)*n - 2=2*(a₂+1)*n - 2:=h
        have h1:2*(a₁+1)*n=2*(a₂+1)*n:=by have:=e a₁;have:=e a₂;omega
        have:=Nat.eq_of_mul_eq_mul_right (by omega:0 < n) h1
        omega
      refine (hsumm.comp_injective hinj).congr fun k=>?_;dsimp [u_k];have:=e k;first | rw [Nat.sub_add_cancel this] | simp [Nat.sub_add_cancel this]
    have h51:∑' k : ℕ,‖u_k k‖^2 ≤ 2*(n : ℝ):=by
      have hinj:Function.Injective (fun k : ℕ=>2*(k+1)*n - 2):=fun a₁ a₂ h=>by
        have h' : 2*(a₁+1)*n - 2=2*(a₂+1)*n - 2:=h
        have h1:2*(a₁+1)*n=2*(a₂+1)*n:=by have:=e a₁;have:=e a₂;omega
        have:=Nat.eq_of_mul_eq_mul_right (by omega:0 < n) h1
        omega
      calc ∑' k : ℕ,‖u_k k‖^2
          = ∑' k : ℕ,‖c_t ((2*(k+1)*n - 2)+2)‖^2:=by refine tsum_congr fun k=>?_;dsimp [u_k];have:=e k;first | rw [Nat.sub_add_cancel this] | simp [Nat.sub_add_cancel this]
        _ ≤ ∑' j : ℕ,‖c_t (j+2)‖^2:=Summable.tsum_le_tsum_of_inj (g:=fun j : ℕ=>‖c_t (j+2)‖^2) (fun k : ℕ=>2*(k+1)*n - 2) hinj (fun _ _=>sq_nonneg _) (fun _=>le_rfl) (hsumm.comp_injective hinj) hsumm
        _ ≤ 2*(n : ℝ):=h83
    have h52:Summable (fun k : ℕ=>v_k k^2):=by
      have heq:(fun k : ℕ=>v_k k^2)=fun k=>(16 / 81 : ℝ)*(16 / 81 : ℝ)^k:=(by ext k;dsimp [v_k];rw [← pow_mul,show (k+1)*2=2*k+2 by ring,pow_add,pow_mul];norm_num <;> ring);rw [heq];exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h54:∑' k : ℕ,v_k k^2 ≤ 1 / 4:=by
      have heq:(fun k : ℕ=>v_k k^2)=fun k=>(16 / 81 : ℝ)*(16 / 81 : ℝ)^k:=(by ext k;dsimp [v_k];rw [← pow_mul,show (k+1)*2=2*k+2 by ring,pow_add,pow_mul];norm_num <;> ring);rw [heq,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num
    obtain ⟨hcs_sum,hcs_le⟩:=D151 h49 (fun _=>by dsimp [v_k];positivity) h52
    have h55:(3 : ℝ)^(1 / (n : ℝ)) ≤ 5 / 4:=by
      have hn6:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
      have h1:(3 : ℝ) ≤ (5 / 4 : ℝ)^(n : ℝ):=by
        have h56:(3 : ℝ) ≤ (5 / 4 : ℝ)^(6 : ℕ):=by norm_num
        have h57:(5 / 4 : ℝ)^(6 : ℝ) ≤ (5 / 4 : ℝ)^(n : ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hn6
        have h58:(5 / 4 : ℝ)^(6 : ℕ)=(5 / 4 : ℝ)^(6 : ℝ):=by rw [← Real.rpow_natCast];norm_num
        linarith
      have h2:=Real.rpow_le_rpow (by positivity) h1 (by positivity:0 ≤ 1 / (n : ℝ))
      have h3:((5 / 4 : ℝ)^(n : ℝ))^(1 / (n : ℝ))=5 / 4:=(by rw [← Real.rpow_mul (by norm_num),mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)),Real.rpow_one])
      rwa [h3] at h2
    have h59:∀ k : ℕ,‖c_fn a Y0 w (2*(k+1)*n)*(((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)) : ℝ) : ℂ)‖ ≤ ((5 / 4 : ℝ)*(6 / 11 : ℝ))*(‖u_k k‖*v_k k):=by
      intro k;have h60:c_fn a Y0 w (2*(k+1)*n)=(((2 : ℝ)^(1 / (n : ℝ)) : ℝ) : ℂ)^(2*(k+1)*n)*u_k k:=h84 (2*(k+1)*n);have h61:((2 : ℝ)^(1 / (n : ℝ)))^(2*(k+1)*n)=(2 : ℝ)^(2*(k+1) : ℝ):=(by rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];congr 1;have hn0:(n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);push_cast;field_simp [hn0])
      have h62:11 / 6 ≤ (2*(k+1) : ℝ) - 1 / (n : ℝ):=by
        have hk1:(1 : ℝ) ≤ (k : ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
        have hn6:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
        have h1:1 / (n : ℝ) ≤ 1 / 6:=one_div_le_one_div_of_le (by norm_num) hn6;linarith
      have Y21:0 < (2*(k+1) : ℝ) - 1 / (n : ℝ):=by linarith
      have h63:((2*(k+1) : ℝ) - 1 / (n : ℝ))⁻¹ ≤ 6 / 11:=(by rw [← one_div,div_le_iff₀ Y21];linarith);have h64:(3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ))=(3 : ℝ)^(1 / (n : ℝ))*(3 : ℝ)^(-(2*(k+1) : ℝ)):=(by rw [sub_eq_add_neg,Real.rpow_add (by norm_num)])
      have h65:(2 : ℝ)^(2*(k+1) : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ))=v_k k:=by
        rw [Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num),← Real.mul_rpow (by norm_num) (by positivity)]
        have h23:(2 : ℝ)*(3 : ℝ)⁻¹=2 / 3:=by norm_num
        rw [h23,show (2 / 3 : ℝ)^(2*(k+1) : ℝ)=(2 / 3 : ℝ)^((2*(k+1) : ℕ) : ℝ) by
          push_cast;rfl,Real.rpow_natCast,pow_mul]
        dsimp [v_k];norm_num
      rw [h60,norm_mul,norm_mul,norm_pow,norm_real,norm_of_nonneg (by positivity),h61,norm_real,norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) Y21.le)]
      calc (2 : ℝ)^(2*(k+1) : ℝ)*‖u_k k‖ *
              ((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)))
          = ‖u_k k‖*((3 : ℝ)^(1 / (n : ℝ))*((2*(k+1) : ℝ) - 1 / (n : ℝ))⁻¹*((2 : ℝ)^(2*(k+1) : ℝ)*(3 : ℝ)^(-(2*(k+1) : ℝ)))):=by rw [h64,div_eq_mul_inv];ring
        _ = (3 : ℝ)^(1 / (n : ℝ))*((2*(k+1) : ℝ) - 1 / (n : ℝ))⁻¹*(‖u_k k‖*v_k k):=by
            rw [h65];ring
        _ ≤ ((5 / 4 : ℝ)*(6 / 11 : ℝ))*(‖u_k k‖*v_k k):=by
            gcongr
    have h67:Summable (fun k : ℕ=>‖c_fn a Y0 w (2*(k+1)*n)*(((3 : ℝ)^(1 / (n : ℝ) - (2*(k+1) : ℝ)) / ((2*(k+1) : ℝ) - 1 / (n : ℝ)) : ℝ) : ℂ)‖):=(hcs_sum.mul_left _).of_nonneg_of_le (fun _=>norm_nonneg _) h59
    have h68:∑' k : ℕ,‖u_k k‖*v_k k ≤ Real.sqrt (2*(n : ℝ))*(1 / 2):=by
      have h1:(∑' k : ℕ,‖u_k k‖*v_k k)^2 ≤ (2*(n : ℝ))*(1 / 4):=hcs_le.trans (mul_le_mul h51 h54 (tsum_nonneg fun _=>sq_nonneg _) (by positivity));have h2:=Real.le_sqrt_of_sq_le h1;rw [Real.sqrt_mul (by positivity),show Real.sqrt (1 / 4 : ℝ)=1 / 2 by norm_num] at h2
      exact h2
    dsimp [D148]
    calc ‖∑' k : ℕ,_‖ ≤ ∑' k : ℕ,‖_‖:=norm_tsum_le_tsum_norm h67
      _ ≤ ∑' k : ℕ,((5 / 4 : ℝ)*(6 / 11 : ℝ))*(‖u_k k‖*v_k k) :=
          Summable.tsum_le_tsum h59 h67 (hcs_sum.mul_left _)
      _ = ((5 / 4 : ℝ)*(6 / 11 : ℝ))*∑' k : ℕ,‖u_k k‖*v_k k:=tsum_mul_left
      _ ≤ ((5 / 4 : ℝ)*(6 / 11 : ℝ))*(Real.sqrt (2*(n : ℝ))*(1 / 2)) :=
          mul_le_mul_of_nonneg_left h68 (by positivity)
      _ = (15 / 44 : ℝ)*Real.sqrt (2*(n : ℝ)):=by ring
  have h69:I*(τ : ℂ) ∈ closedBall (0 : ℂ) (11 / 20):=(by rw [mem_closedBall_zero_iff,norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ_pos.le];linarith)
  have h70:(0 : ℂ) ∈ closedBall (0 : ℂ) (11 / 20):=mem_closedBall_zero_iff.mpr (by norm_num);obtain ⟨h85,h86⟩:=h0 (I*(τ : ℂ)) h69;obtain ⟨h87,h88⟩:=h0 0 h70;refine ⟨h85,h87,?_⟩;rw [MeasureTheory.integral_sub h85 h87,h86,h88];have h71:=D149 hn a hR_pos ha_bd ha_diff hcrit_fn;have h72:=D150 h71 hτ_pos hτ_le (by positivity) h46
  have hre_diff:4*(D148 a Y0 (I*(τ : ℂ))).re - 4*(D148 a Y0 0).re ≤ 4*((2005 / 1000 : ℝ)*((15 / 44 : ℝ)*Real.sqrt (2*(n : ℝ)))*τ):=by
    have h1:4*(D148 a Y0 (I*(τ : ℂ))).re - 4*(D148 a Y0 0).re=4*(D148 a Y0 (I*(τ : ℂ)) - D148 a Y0 0).re:=(by rw [Complex.sub_re];ring);rw [h1];have h2:(D148 a Y0 (I*(τ : ℂ)) - D148 a Y0 0).re ≤ ‖D148 a Y0 (I*(τ : ℂ)) - D148 a Y0 0‖:=Complex.re_le_norm _;linarith [h2,h72]
  have h73:4*((2005 / 1000 : ℝ)*((15 / 44 : ℝ)*Real.sqrt (2*(n : ℝ)))*τ) ≤ (27 / 100 : ℝ)*(n : ℝ)^2*τ:=by
    have h15:4*((2005 / 1000 : ℝ)*(15 / 44 : ℝ)) ≤ 28 / 10:=by norm_num
    have h75:(28 / 10 : ℝ)*Real.sqrt (2*(n : ℝ)) ≤ (27 / 100 : ℝ)*(n : ℝ)^2:=by
      have hn6:(6 : ℝ) ≤ (n : ℝ):=by exact_mod_cast hn
      have hsq:((28 / 10 : ℝ)*Real.sqrt (2*(n : ℝ)))^2 ≤ ((27 / 100 : ℝ)*(n : ℝ)^2)^2:=by
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        have h77:(28 / 10 : ℝ)^2*(2*(n : ℝ)) ≤ ((27 / 100 : ℝ)*(n : ℝ)^2)^2 ↔
            156800*(n : ℝ) ≤ 729*(n : ℝ)^4:=by
          constructor <;> intro h <;> nlinarith
        rw [h77]
        have h6:156800 ≤ 729*(n : ℝ)^3:=(by have h:(6 : ℝ) ≤ n:=(by exact_mod_cast hn);nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) h 3])
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have h1:4*((2005 / 1000 : ℝ)*((15 / 44 : ℝ)*Real.sqrt (2*(n : ℝ)))*τ)=(4*((2005 / 1000 : ℝ)*(15 / 44 : ℝ)))*Real.sqrt (2*(n : ℝ))*τ:=by ring
    rw [h1];have h2:(4*((2005 / 1000 : ℝ)*(15 / 44 : ℝ)))*Real.sqrt (2*(n : ℝ)) ≤ (28 / 10 : ℝ)*Real.sqrt (2*(n : ℝ)):=mul_le_mul_of_nonneg_right h15 (Real.sqrt_nonneg _);nlinarith
  exact hre_diff.trans h73
lemma D162 {n : ℕ} (hn:6 ≤ n) (a : ℂ → Fin (n - 1) → ℂ)
    {R_coeff : ℝ} (hR_pos:0 < R_coeff)
    (ha_bd:∀ β ∈ closedBall (0 : ℂ) (11 / 20),‖a β‖ ≤ R_coeff)
    (ha_diff:DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)))
    (hcrit_half:∀ β ∈ closedBall (0 : ℂ) (1 / 2),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 2)
    (hcrit_fn:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4)
    {τ : ℝ} (hτ_pos:0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    let Y0:=(n : ℝ)*R_coeff+3;let Y18:=fun (β : ℂ) (r : ℝ)=>r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a Y0 r 0 q β‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q β‖^2)
    IntegrableOn (Y18 (I*(τ : ℂ))) (Ioi 3) ∧ IntegrableOn (Y18 0) (Ioi 3) ∧ ∫ r in Ioi (3 : ℝ),(Y18 (I*(τ : ℂ)) r - Y18 0 r) ≤ (351 / 100 : ℝ)*(n : ℝ)^2*τ:=by
  dsimp only;let Y0 : ℝ:=(n : ℝ)*R_coeff+3;let Y18 : ℂ → ℝ → ℝ:=fun β r=>r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a Y0 r 0 q β‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q β‖^2)
  have h0:∀ β ∈ closedBall (0 : ℂ) (11 / 20),IntegrableOn (Y18 β) (Ioi 3):=by
    intro β hβ
    have h1:∀ q:Fin n,IntegrableOn (fun r=>r^(1 / (n : ℝ) - 1)*‖D145 a Y0 r 0 q β‖^2) (Ioi 3):=fun q =>
      D156 hn a hR_pos ha_bd hcrit_fn hβ 0 q
    have h2:∀ q:Fin n,IntegrableOn (fun r=>r^(1 / (n : ℝ) - 1)*‖D145 a Y0 r Real.pi q β‖^2) (Ioi 3):=fun q =>
      D156 hn a hR_pos ha_bd hcrit_fn hβ Real.pi q
    have h4:Y18 β=fun r =>
        (∑ q:Fin n,r^(1 / (n : ℝ) - 1)*‖D145 a Y0 r 0 q β‖^2) +
        (∑ q:Fin n,r^(1 / (n : ℝ) - 1)*‖D145 a Y0 r Real.pi q β‖^2):=by
      ext r;dsimp [Y18];simp_rw [← Finset.mul_sum];ring
    rw [h4];exact (integrable_finsetSum _ fun q _=>h1 q).add (integrable_finsetSum _ fun q _=>h2 q)
  have h5:I*(τ : ℂ) ∈ closedBall (0 : ℂ) (11 / 20):=(by rw [mem_closedBall_zero_iff,norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ_pos.le];linarith)
  have h6:(0 : ℂ) ∈ closedBall (0 : ℂ) (11 / 20):=mem_closedBall_zero_iff.mpr (by norm_num);have hint_τ:=h0 (I*(τ : ℂ)) h5;have h7:=h0 0 h6;refine ⟨hint_τ,h7,?_⟩;let Y28 : ℝ → ℝ → ℝ:=fun r θ=>Y18 (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ) r
  have h8:∀ r ∈ Ioi (3 : ℝ),Y18 (I*(τ : ℂ)) r - Y18 0 r ≤ (2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),Y28 r θ):=by
    intro r hr
    have hr0:0 ≤ r:=by have:3 < r:=hr;linarith
    have h9:0 ≤ r^(1 / (n : ℝ) - 1):=Real.rpow_nonneg hr0 _
    have h10:∀ q:Fin n,‖D145 a Y0 r 0 q (I*(τ : ℂ))‖^2 - ‖D145 a Y0 r 0 q 0‖^2 ≤ (2005 / 1000 : ℝ)*τ*Real.circleAverage (fun z=>‖D145 a Y0 r 0 q ((1 / 2 : ℝ) • z)‖^2) 0 1:=fun q=>D152
        (D147 hn a hR_pos ha_bd ha_diff hcrit_fn hr 0 q) hτ_pos hτ_le
    have h11:∀ q:Fin n,‖D145 a Y0 r Real.pi q (I*(τ : ℂ))‖^2 - ‖D145 a Y0 r Real.pi q 0‖^2 ≤ (2005 / 1000 : ℝ)*τ*Real.circleAverage (fun z=>‖D145 a Y0 r Real.pi q ((1 / 2 : ℝ) • z)‖^2) 0 1:=fun q=>D152
        (D147 hn a hR_pos ha_bd ha_diff hcrit_fn hr Real.pi q) hτ_pos hτ_le
    have h12:(∑ q:Fin n,‖D145 a Y0 r 0 q (I*(τ : ℂ))‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q (I*(τ : ℂ))‖^2) - (∑ q:Fin n,‖D145 a Y0 r 0 q 0‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q 0‖^2) ≤ (2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),(∑ q:Fin n,‖D145 a Y0 r 0 q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2)):=by
      have h1:(∑ q:Fin n,‖D145 a Y0 r 0 q (I*(τ : ℂ))‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q (I*(τ : ℂ))‖^2) - (∑ q:Fin n,‖D145 a Y0 r 0 q 0‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q 0‖^2)=∑ q:Fin n,(‖D145 a Y0 r 0 q (I*(τ : ℂ))‖^2 - ‖D145 a Y0 r 0 q 0‖^2)+∑ q:Fin n,(‖D145 a Y0 r Real.pi q (I*(τ : ℂ))‖^2 - ‖D145 a Y0 r Real.pi q 0‖^2):=(by simp only [Finset.sum_sub_distrib];ring);rw [h1]
      have h13:∑ q:Fin n,Real.circleAverage (fun z=>‖D145 a Y0 r 0 q ((1 / 2 : ℝ) • z)‖^2) 0 1+∑ q:Fin n,Real.circleAverage (fun z=>‖D145 a Y0 r Real.pi q ((1 / 2 : ℝ) • z)‖^2) 0 1=(2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),(∑ q:Fin n,‖D145 a Y0 r 0 q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2):=by
        have h14:∀ q:Fin n,Continuous (fun θ : ℝ =>
            ‖D145 a Y0 r 0 q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2):=fun q=>by
          have hc:=(D154 hn a hR_pos ha_bd ha_diff hcrit_fn 0 q).comp (f:=fun θ : ℝ=>(r,θ)) (s:=Set.univ)
            (continuousOn_const.prodMk continuousOn_id) (fun θ _=>⟨hr,trivial⟩)
          exact (((continuousOn_univ.mp hc).norm).pow 2)
        have h15:∀ q:Fin n,Continuous (fun θ : ℝ =>
            ‖D145 a Y0 r Real.pi q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2):=fun q=>by
          have hc:=(D154 hn a hR_pos ha_bd ha_diff hcrit_fn Real.pi q).comp (f:=fun θ : ℝ=>(r,θ)) (s:=Set.univ)
            (continuousOn_const.prodMk continuousOn_id) (fun θ _=>⟨hr,trivial⟩)
          exact (((continuousOn_univ.mp hc).norm).pow 2)
        simp_rw [Real.circleAverage_def,smul_eq_mul,real_smul]
        rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add,← intervalIntegral.integral_finset_sum (fun q _=>(h14 q).intervalIntegrable _ _),← intervalIntegral.integral_finset_sum (fun q _=>(h15 q).intervalIntegrable _ _),← intervalIntegral.integral_add
            ((continuous_finset_sum _ fun q _=>h14 q).intervalIntegrable _ _)
            ((continuous_finset_sum _ fun q _=>h15 q).intervalIntegrable _ _)]
      rw [← h13,mul_add,Finset.mul_sum,Finset.mul_sum];exact add_le_add (Finset.sum_le_sum fun q _=>h10 q) (Finset.sum_le_sum fun q _=>h11 q)
    have h16:=mul_le_mul_of_nonneg_left h12 h9
    have h17:r^(1 / (n : ℝ) - 1)*((2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),(∑ q:Fin n,‖D145 a Y0 r 0 q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2)))=(2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),Y28 r θ):=by
      have h18:∫ θ in (0 : ℝ)..(2*Real.pi),Y28 r θ=r^(1 / (n : ℝ) - 1)*∫ θ in (0 : ℝ)..(2*Real.pi),(∑ q:Fin n,‖D145 a Y0 r 0 q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2+∑ q:Fin n,‖D145 a Y0 r Real.pi q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ)‖^2):=by
        rw [← intervalIntegral.integral_const_mul]
      rw [h18];ring
    dsimp [Y18] at *;linarith [h16,h17]
  let μr:Measure ℝ:=volume.restrict (Ioi 3);let μθ : Measure ℝ:=volume.restrict (Ioc 0 (2*Real.pi))
  have hG_cont:ContinuousOn Y28.uncurry (Ioi 3 ×ˢ Ioc 0 (2*Real.pi)):=by
    have h1:ContinuousOn (fun p : ℝ × ℝ=>p.1^(1 / (n : ℝ) - 1)) (Ioi 3 ×ˢ Ioc 0 (2*Real.pi)):=fun p hp=>ContinuousAt.continuousWithinAt ((Real.continuousAt_rpow_const _ _ (Or.inl (by
        have:3 < p.1:=hp.1;linarith))).comp continuousAt_fst)
    have h2:ContinuousOn (fun p : ℝ × ℝ =>
        ∑ q:Fin n,‖D145 a Y0 p.1 0 q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 p.2)‖^2)
        (Ioi 3 ×ˢ Ioc 0 (2*Real.pi)) :=
      continuousOn_finset_sum _ fun q _ =>
        ((D154 hn a hR_pos ha_bd ha_diff hcrit_fn 0 q).mono
          (Set.prod_mono_right (subset_univ _))).norm.pow 2
    have h3:ContinuousOn (fun p : ℝ × ℝ =>
        ∑ q:Fin n,‖D145 a Y0 p.1 Real.pi q (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 p.2)‖^2)
        (Ioi 3 ×ˢ Ioc 0 (2*Real.pi)) :=
      continuousOn_finset_sum _ fun q _ =>
        ((D154 hn a hR_pos ha_bd ha_diff hcrit_fn Real.pi q).mono
          (Set.prod_mono_right (subset_univ _))).norm.pow 2
    exact h1.mul (h2.add h3)
  have hG_meas:AEStronglyMeasurable Y28.uncurry (μr.prod μθ):=(by rw [Measure.prod_restrict];exact hG_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc))
  have h19:∀ θ : ℝ,Integrable (fun r=>Y28 r θ) μr:=fun θ=>by
    have h20:((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ ∈ closedBall (0 : ℂ) (11 / 20):=(by rw [mem_closedBall_zero_iff,norm_mul,norm_real,norm_of_nonneg (by norm_num),circleMap_zero,norm_mul,Complex.ofReal_one,norm_one,one_mul,norm_exp_ofReal_mul_I,mul_one];norm_num);exact h0 (((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ) h20
  have h21:∀ θ : ℝ,∫ r,‖Y28 r θ‖ ∂μr ≤ (236 / 135 : ℝ)*(n : ℝ)^2:=fun θ=>by
    have h22:((1 / 2 : ℝ) : ℂ)*circleMap 0 1 θ ∈ closedBall (0 : ℂ) (1 / 2):=(by rw [mem_closedBall_zero_iff,norm_mul,norm_real,norm_of_nonneg (by norm_num),circleMap_zero,norm_mul,Complex.ofReal_one,norm_one,one_mul,norm_exp_ofReal_mul_I,mul_one])
    have h23:(fun r=>‖Y28 r θ‖) =ᶠ[ae μr] fun r=>Y28 r θ:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0:0 < r:=by have:3 < r:=hr;linarith
      exact norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (add_nonneg
        (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)))
    rw [integral_congr_ae h23];exact D160 hn a hR_pos ha_bd hcrit_half hcrit_fn h22
  have Y49:Integrable Y28.uncurry (μr.prod μθ):=by
    rw [integrable_prod_iff' hG_meas];refine ⟨Eventually.of_forall h19,?_⟩;have h24:AEStronglyMeasurable (fun θ=>∫ r,‖Y28 r θ‖ ∂μr) μθ:=(by have h25:(fun θ=>∫ r,‖Y28 r θ‖ ∂μr)=fun θ=>∫ r,‖Y28.uncurry (r,θ)‖ ∂μr:=rfl;exact hG_meas.norm.prod_swap.integral_prod_right')
    refine (integrableOn_const (C:=(236 / 135 : ℝ)*(n : ℝ)^2) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).mono'
      h24 ?_
    filter_upwards with θ
    rw [norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)];exact h21 θ
  have h26:Integrable (fun r=>(2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),Y28 r θ)) μr:=(by simp_rw [intervalIntegral.integral_of_le (by positivity:(0 : ℝ) ≤ 2*Real.pi)];exact ((Y49.integral_prod_left).const_mul _).const_mul _);have h27:∫ r,(∫ θ,Y28 r θ ∂μθ) ∂μr=∫ θ,(∫ r,Y28 r θ ∂μr) ∂μθ:=integral_integral_swap Y49
  calc ∫ r in Ioi (3 : ℝ),(Y18 (I*(τ : ℂ)) r - Y18 0 r)
      ≤ ∫ r,((2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ θ in (0 : ℝ)..(2*Real.pi),Y28 r θ)) ∂μr:=by
        refine setIntegral_mono_on (hint_τ.sub h7) h26 measurableSet_Ioi
          fun r hr=>h8 r hr
    _ = (2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ r,(∫ θ,Y28 r θ ∂μθ) ∂μr):=by
        simp_rw [intervalIntegral.integral_of_le (by positivity:(0 : ℝ) ≤ 2*Real.pi),integral_const_mul];rfl
    _ = (2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ θ,(∫ r,Y28 r θ ∂μr) ∂μθ):=by rw [h27]
    _ ≤ (2005 / 1000 : ℝ)*τ*((2*Real.pi)⁻¹*∫ _ in Ioc (0 : ℝ) (2*Real.pi),
          ((236 / 135 : ℝ)*(n : ℝ)^2)):=by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (setIntegral_mono_on (Y49.integral_prod_right) (integrableOn_const (C:=(236 / 135 : ℝ)*(n : ℝ)^2) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) measurableSet_Ioc fun θ _=>?_) (by positivity)) (by positivity)
        have h23:(fun r=>‖Y28 r θ‖) =ᶠ[ae μr] fun r=>Y28 r θ:=by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hr0:0 < r:=by have:3 < r:=hr;linarith
          exact norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (add_nonneg
            (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)))
        rw [← integral_congr_ae h23];exact h21 θ
    _ = (2005 / 1000 : ℝ)*τ*((236 / 135 : ℝ)*(n : ℝ)^2):=by
        rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity)];field_simp [Real.pi_ne_zero]
    _ ≤ (351 / 100 : ℝ)*(n : ℝ)^2*τ:=by
        have hn0:0 ≤ (n : ℝ)^2:=sq_nonneg _
        have h29:(2005 / 1000 : ℝ)*(236 / 135 : ℝ) ≤ 351 / 100:=by norm_num
        calc (2005 / 1000 : ℝ)*τ*((236 / 135 : ℝ)*(n : ℝ)^2)
            = ((2005 / 1000 : ℝ)*(236 / 135 : ℝ))*(n : ℝ)^2*τ:=by ring
          _ ≤ (351 / 100 : ℝ)*(n : ℝ)^2*τ:=by gcongr
lemma D163:OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2:=by
  intro n hn τ F P hτ_pos hτ_le hFm hFd hFc hFcv hP0 hP_ode S;have h0:=D118 (by omega:2 ≤ n) F hFm hFd hFc hFcv;obtain ⟨R_coeff,a,r_cv,h20,h21,ha0,h23,h24,h25,h26,h27⟩:=h0;have h3:D0 (a (I*(τ : ℂ)))=P 1:=h25 τ P hτ_pos hτ_le hP0 hP_ode
  have h4:∀ β ∈ closedBall (0 : ℂ) (1 / 2),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 2:=by
    intro β hβ x hx;have h5:‖β‖ ≤ 1 / 2:=mem_closedBall_zero_iff.mp hβ
    have h1:=D112 (by omega:2 ≤ n) (by linarith) h21
      (Set.right_mem_Icc.mpr zero_le_one) (h24 β (Metric.closedBall_subset_closedBall (by norm_num) hβ)) x hx
    have h2:(1 - ‖β‖)⁻¹ ≤ (2 : ℝ):=(by rw [← one_div,div_le_iff₀ (by linarith)];linarith);exact h1.trans h2
  have h6:∀ β ∈ closedBall (0 : ℂ) (11 / 20),∀ x : ℂ,(D0 (a β)).derivative.IsRoot x → ‖(D0 (a β)).eval x‖ ≤ 9 / 4:=by
    intro β hβ x hx;have h5:‖β‖ ≤ 11 / 20:=mem_closedBall_zero_iff.mp hβ
    have h1:=D112 (by omega:2 ≤ n) h5 h21
      (Set.right_mem_Icc.mpr zero_le_one) (h24 β hβ) x hx
    have h2:(1 - ‖β‖)⁻¹ ≤ (9 / 4 : ℝ):=(by rw [← one_div,div_le_iff₀ (by linarith)];linarith);exact h1.trans h2
  have hlin:=D161 hn a h20 h23 h27 h4 h6 hτ_pos hτ_le;have hquad:=D162 hn a h20 h23 h27 h4 h6 hτ_pos hτ_le;let h7 : ℝ:=(n : ℝ)*R_coeff+3;have h8:I*(τ : ℂ) ∈ closedBall (0 : ℂ) (11 / 20):=(by rw [mem_closedBall_zero_iff,norm_mul,norm_I,one_mul,norm_real,norm_of_nonneg hτ_pos.le];linarith)
  have h9:(0 : ℂ) ∈ closedBall (0 : ℂ) (11 / 20):=mem_closedBall_zero_iff.mpr (by norm_num);obtain ⟨c_t_τ,_,_,_,h28,h29⟩:=D143 hn a h20 h23 h8 (by norm_num:(1 : ℝ) ≤ 9 / 4) le_rfl (h6 _ h8);obtain ⟨c_t_0,_,_,_,h30,h31⟩:=D143 hn a h20 h23 h9 (by norm_num:(1 : ℝ) ≤ 9 / 4) le_rfl (h6 _ h9)
  have h10:∀ r : ℝ,3 < r → ∀ θ : ℝ,∀ q:Fin n,H4.D98 c_t_τ n (r / (9 / 4)) θ q=D145 a h7 r θ q (I*(τ : ℂ)):=fun r hr θ q =>
    (D146 a h7 (by norm_num:(0 : ℝ) < 9 / 4) h28 (by linarith) θ q).symm
  have h11:∀ r : ℝ,3 < r → ∀ θ : ℝ,∀ q:Fin n,H4.D98 c_t_0 n (r / (9 / 4)) θ q=D145 a h7 r θ q 0:=fun r hr θ q =>
    (D146 a h7 (by norm_num:(0 : ℝ) < 9 / 4) h30 (by linarith) θ q).symm
  have h12:∀ r ∈ Ioi (3 : ℝ),((S (P 1) r - S F r)+(S (P 1) (-r) - S F (-r)))=(r^(1 / (n : ℝ) - 1)*(2*(D145 a h7 r 0 ⟨n - 2,by omega⟩ (I*(τ : ℂ))).re+2*(D145 a h7 r Real.pi ⟨n - 2,by omega⟩ (I*(τ : ℂ))).re) - r^(1 / (n : ℝ) - 1)*(2*(D145 a h7 r 0 ⟨n - 2,by omega⟩ 0).re+2*(D145 a h7 r Real.pi ⟨n - 2,by omega⟩ 0).re))+(r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a h7 r 0 q (I*(τ : ℂ))‖^2+∑ q:Fin n,‖D145 a h7 r Real.pi q (I*(τ : ℂ))‖^2) - r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a h7 r 0 q 0‖^2+∑ q:Fin n,‖D145 a h7 r Real.pi q 0‖^2)):=(by intro r hr;have h13:=h29 r hr 0;have h14:=h29 r hr Real.pi;have h15:=h31 r hr 0;have h16:=h31 r hr Real.pi;simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.exp_pi_mul_I,mul_neg,mul_one,← Complex.ofReal_neg] at h13 h14 h15 h16;rw [h3] at h13 h14;rw [h26] at h15 h16;change S (P 1) r - r^(1 / (n : ℝ) - 1)=_ at h13;change S (P 1) (-r) - r^(1 / (n : ℝ) - 1)=_ at h14;change S F r - r^(1 / (n : ℝ) - 1)=_ at h15;change S F (-r) - r^(1 / (n : ℝ) - 1)=_ at h16;simp_rw [h10 r hr,h11 r hr] at h13 h14 h15 h16;linarith);have h17:∫ r in Ioi (3 : ℝ),((S (P 1) r - S F r)+(S (P 1) (-r) - S F (-r)))=(∫ r in Ioi (3 : ℝ),(r^(1 / (n : ℝ) - 1)*(2*(D145 a h7 r 0 ⟨n - 2,by omega⟩ (I*(τ : ℂ))).re+2*(D145 a h7 r Real.pi ⟨n - 2,by omega⟩ (I*(τ : ℂ))).re) - r^(1 / (n : ℝ) - 1)*(2*(D145 a h7 r 0 ⟨n - 2,by omega⟩ 0).re+2*(D145 a h7 r Real.pi ⟨n - 2,by omega⟩ 0).re)))+(∫ r in Ioi (3 : ℝ),(r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a h7 r 0 q (I*(τ : ℂ))‖^2+∑ q:Fin n,‖D145 a h7 r Real.pi q (I*(τ : ℂ))‖^2) - r^(1 / (n : ℝ) - 1)*(∑ q:Fin n,‖D145 a h7 r 0 q 0‖^2+∑ q:Fin n,‖D145 a h7 r Real.pi q 0‖^2))):=(by rw [setIntegral_congr_fun measurableSet_Ioi h12];exact MeasureTheory.integral_add (hlin.1.sub hlin.2.1) (hquad.1.sub hquad.2.1));rw [h17]
  have h18:(27 / 100 : ℝ)*(n : ℝ)^2*τ+(351 / 100 : ℝ)*(n : ℝ)^2*τ ≤ 4*(n : ℝ)^2*τ:=(by have hnn:0 ≤ (n : ℝ)^2*τ:=mul_nonneg (sq_nonneg _) hτ_pos.le;linarith);linarith [hlin.2.2,hquad.2.2,h18]
end FinalCauchyAndParsevalBounds
end H3
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2:=H3.D163
