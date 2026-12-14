import OMAReductions.R_mo_436279_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-436279.lean (author @queelius)
-- The declarations below are copied from that merged proof (the dependency closure of MO436279.eq4, 59 of its 188 declarations, in their original order), followed by this step's proof.
-- Changed for memory only (statements unchanged): in P_om_sq_mul_pow5_eventually_anti some nlinarith calls get explicit hints and the final ring step is applied to generic atoms; in omega_step_S one field_simp and two ring steps are applied to generic atoms.
open scoped BigOperators
open Filter Topology MeasureTheory
open Real (Gamma sin cos Gamma_pos_of_pos log exp pi_pos rpow_add Gamma_add_one rpow_pos_of_pos rpow_neg rpow_nonneg norm_of_nonneg log_mul sin_pos_of_pos_of_lt_pi hasDerivAt_sin sin_sq_add_cos_sq cos_pos_of_mem_Ioo pi_lt_four div_rpow mul_rpow cos_le_one rpow_natCast rpow_one mul_le_sin sqrt_sq rpow_mul sq_sqrt)
open Finset (range sum_congr sum_range_succ prod_le_prod mul_sum prod_mul_distrib sum_le_sum sum_add_distrib sum_nonneg prod_ne_zero_iff prod_div_distrib)
open Nat (cast_nonneg choose factorial_succ factorial_ne_zero succ_pos choose_pos)
open Set (Ioi Ioo Iio indicator_of_mem Icc indicator_of_notMem Ioc)
open ENNReal (ofReal ofReal_mul ofReal_tsum_of_nonneg ofReal_le_ofReal)
namespace MO436279
open OMA.S_mo_436279
abbrev X:=ℝ
noncomputable def zeta5:X:=∑' n:ℕ,1/((n:X)+1)^5
lemma summable_inv_nat_add_one_pow {p:ℕ} (hp:1 < p) :
   Summable (fun n:ℕ=>1/((n:X)+1)^p):=by
 have h1:Summable (fun n:ℕ=>1/(n:X)^p):=by
   simpa [one_div] using Real.summable_nat_pow_inv.mpr hp
 have h2:=(summable_nat_add_iff 1).mpr h1
 simpa [Nat.cast_add,Nat.cast_one] using h2
lemma riemannZeta_five_re:(riemannZeta 5).re=zeta5:=by
 have hz:riemannZeta (5:ℕ)=∑' n:ℕ,(1:ℂ)/(n:ℂ)^5 :=
   zeta_nat_eq_tsum_of_gt_one (by norm_num)
 have h5:(riemannZeta 5)=∑' n:ℕ,(1:ℂ)/(n:ℂ)^5:=by
   simpa using hz
 have hsum_c:Summable (fun n:ℕ=>(1:ℂ)/(n:ℂ)^5):=by
   have hnorm:Summable (fun n:ℕ=>‖(1:ℂ)/(n:ℂ)^5‖):=by
     have hr:Summable (fun n:ℕ=>1/(n:X)^5):=by
       simpa [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num:1 < 5)
     refine hr.congr (fun n=>?_)
     simp [norm_div,norm_pow]
   exact hnorm.of_norm
 have hshift:(∑' n:ℕ,(1:ℂ)/(n:ℂ)^5)=∑' n:ℕ,(1:ℂ)/((n:ℂ)+1)^5:=by
   rw [hsum_c.tsum_eq_zero_add]
   simp [Nat.cast_add,Nat.cast_one]
 rw [h5,hshift]
 have hsum_c1:Summable (fun n:ℕ=>(1:ℂ)/((n:ℂ)+1)^5):=by
   have:=(summable_nat_add_iff 1).mpr hsum_c
   simpa [Nat.cast_add,Nat.cast_one] using this
 have hre:=Complex.reCLM.map_tsum hsum_c1
 simp only [Complex.reCLM_apply] at hre
 rw [hre]
 unfold zeta5
 congr 1
 ext n
 have h1:((n:ℂ)+1)^5=((((n:X)+1)^5:X):ℂ):=by push_cast;ring
 rw [h1,one_div,← Complex.ofReal_inv,Complex.ofReal_re,one_div]
lemma tsum_inv_nat_add_one_sq_le_two :
   (∑' k:ℕ,1/((k:X)+1)^2)≤2:=by
 have hsum_sq:Summable (fun k:ℕ=>1/((k:X)+1)^2):=by
   have h1:Summable (fun n:ℕ=>1/(n:X)^2):=by
     simp only [one_div];exact Real.summable_nat_pow_inv.mpr (by norm_num:1 < 2)
   exact ((summable_nat_add_iff 1).mpr h1).congr (fun n=>by push_cast;ring)
 have htel:HasSum (fun k:ℕ=>1/((k:X)+1) - 1/((k:X)+2)) 1:=by
   rw [hasSum_iff_tendsto_nat_of_nonneg (fun k=>by
     rw [sub_nonneg];exact one_div_le_one_div_of_le (by positivity) (by linarith))]
   have hpart:∀ N:ℕ,(∑ k∈range N,(1/((k:X)+1) - 1/((k:X)+2))) =
       1 - 1/((N:X)+1):=fun N=>by
     induction N with
     | zero=>simp
     | succ N ih=>rw [sum_range_succ,ih];push_cast;ring
   simp_rw [hpart]
   have hlim:Tendsto (fun N:ℕ=>(1:X) - 1/((N:X)+1)) atTop (nhds (1 - 0)) :=
     tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
   simpa only [sub_zero] using hlim
 have hshift:(∑' k:ℕ,1/((k:X)+1)^2)=1+∑' k:ℕ,1/((k:X)+2)^2:=by
   rw [hsum_sq.tsum_eq_zero_add]
   simp only [Nat.cast_zero,zero_add,one_pow,div_one]
   congr 1;apply tsum_congr;intro k;push_cast;ring
 rw [hshift]
 have htail:(∑' k:ℕ,1/((k:X)+2)^2)≤1:=by
   have hs2:Summable (fun k:ℕ=>1/((k:X)+2)^2) :=
     ((summable_nat_add_iff 1).mpr hsum_sq).congr (fun k=>by push_cast;ring)
   calc (∑' k:ℕ,1/((k:X)+2)^2)
       ≤ ∑' k:ℕ,(1/((k:X)+1) - 1/((k:X)+2)):=by
         refine hs2.tsum_le_tsum (fun k=>?_) htel.summable
         have h1:(0:X) < (k:X)+1:=by positivity
         have h2:(0:X) < (k:X)+2:=by positivity
         rw [div_sub_div _ _ h1.ne' h2.ne',one_mul,mul_one]
         rw [div_le_div_iff₀ (pow_pos h2 2) (mul_pos h1 h2)]
         nlinarith
     _ = 1:=htel.tsum_eq
 linarith
def poch (a:X) (k:ℕ):X:=∏ j∈range k,(a+(j:X))
lemma poch_zero (a:X):poch a 0=1:=by simp [poch]
lemma poch_succ (a:X) (k:ℕ):poch a (k+1)=poch a k*(a+(k:X)):=by
 simp [poch,Finset.prod_range_succ]
lemma poch_succ' (a:X) (k:ℕ):poch a (k+1)=a*poch (a+1) k:=by
 induction k with
 | zero=>simp [poch]
 | succ k ih =>
   rw [poch_succ,ih,poch_succ]
   push_cast;ring
lemma poch_pos {a:X} (ha:0 < a) (k:ℕ):0 < poch a k:=by
 unfold poch
 refine Finset.prod_pos (fun j _=>?_)
 linarith [cast_nonneg (α:=X) j]
lemma poch_ne_zero {a:X} (ha:0 < a) (k:ℕ):poch a k≠0 :=
 (poch_pos ha k).ne'
lemma poch_one (k:ℕ):poch 1 k=(k.factorial:X):=by
 induction k with
 | zero=>simp [poch]
 | succ k ih =>
   rw [poch_succ,ih,factorial_succ]
   push_cast;ring
lemma poch_half (k:ℕ) :
   poch (1/2) k=((choose (2*k) k:X)*(k.factorial:X))/(4:X)^k:=by
 induction k with
 | zero=>simp [poch]
 | succ k ih =>
   rw [poch_succ,ih]
   have hch:(choose (2*(k+1)) (k+1):X)*((k+1:X)*(k+1:X)) =
       (2*(k:X)+1)*(2*(k:X)+2)*(choose (2*k) k:X):=by
     have hnat:=Nat.choose_mul_factorial_mul_factorial (show k+1≤2*(k+1) by omega)
     have hnat0:=Nat.choose_mul_factorial_mul_factorial (show k≤2*k by omega)
     have h1:2*(k+1) - (k+1)=k+1:=by omega
     have h2:2*k - k=k:=by omega
     rw [h1] at hnat
     rw [h2] at hnat0
     have hfac:(2*(k+1)).factorial=(2*k+2)*((2*k+1)*(2*k).factorial):=by
       rw [show 2*(k+1)=(2*k+1)+1 by omega,factorial_succ,factorial_succ]
     have hnat_r:(choose (2*(k+1)) (k+1):X)*((k+1).factorial:X)*((k+1).factorial:X) =
         ((2*(k+1)).factorial:X):=by exact_mod_cast hnat
     have hnat0_r:(choose (2*k) k:X)*(k.factorial:X)*(k.factorial:X) =
         ((2*k).factorial:X):=by exact_mod_cast hnat0
     have hfac_r:((2*(k+1)).factorial:X) =
         (2*(k:X)+2)*((2*(k:X)+1)*((2*k).factorial:X)):=by
       exact_mod_cast hfac
     have hkf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
     have hks:((k+1).factorial:X)=((k:X)+1)*(k.factorial:X):=by
       rw [factorial_succ];push_cast;ring
     rw [hks] at hnat_r
     rw [hfac_r,← hnat0_r] at hnat_r
     have hkf2:(k.factorial:X)^2≠0:=pow_ne_zero 2 hkf
     apply mul_right_cancel₀ hkf2
     linarith [hnat_r]
   have hks:((k+1).factorial:X)=((k:X)+1)*(k.factorial:X):=by
     rw [factorial_succ];push_cast;ring
   have h4:(4:X)^(k+1)=4*(4:X)^k:=by rw [pow_succ];ring
   have h4ne:(4:X)^k≠0:=by positivity
   have hk1ne:(k:X)+1≠0:=by positivity
   rw [hks,h4]
   field_simp
   nlinarith [hch]
lemma poch_three_halves (k:ℕ) :
   poch (3/2) k=2*poch (1/2) (k+1):=by
 have h:=poch_succ' (1/2:X) k
 have h1:(1/2:X)+1=3/2:=by norm_num
 rw [h1] at h
 linarith
lemma poch_one_div_three_halves (k:ℕ) :
   poch 1 k/poch (3/2) k =
     2*(4:X)^k/(((k:X)+1)*(choose (2*(k+1)) (k+1):X)):=by
 rw [poch_one,poch_three_halves,poch_half]
 have hks:((k+1).factorial:X)=((k:X)+1)*(k.factorial:X):=by
   rw [factorial_succ];push_cast;ring
 have hkf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
 have hch:(choose (2*(k+1)) (k+1):X)≠0 :=
   Nat.cast_ne_zero.mpr (choose_pos (by omega)).ne'
 have hk1:(k:X)+1≠0:=by positivity
 rw [hks,pow_succ]
 field_simp
 norm_num
lemma poch_two_mul (a:X) (k:ℕ) :
   poch (2*a) (2*k)=(4:X)^k*poch a k*poch (a+1/2) k:=by
 induction k with
 | zero=>simp [poch]
 | succ k ih =>
   rw [show 2*(k+1)=2*k+1+1 by omega,poch_succ,poch_succ,ih,
     poch_succ,poch_succ,pow_succ]
   push_cast;ring
lemma poch_two_mul_two (k:ℕ) :
   poch 2 (2*k)=(4:X)^k*poch 1 k*poch (3/2) k:=by
 have h:=poch_two_mul 1 k
 have h1:(2:X)*1=2:=by norm_num
 have h2:(1:X)+1/2=3/2:=by norm_num
 rw [h1,h2] at h
 exact h
noncomputable def P_om (a b c d e:X) (k:ℕ):X :=
 (poch b k*poch c k*poch d k*poch e k) /
   (poch (1+a - b) k*poch (1+a - c) k*poch (1+a - d) k*poch (1+a - e) k)
noncomputable def T_om (a b c d e:X) (k:ℕ):X :=
 (a+2*(k:X))*P_om a b c d e k
noncomputable def Omega (a b c d e:X):X :=
 ∑' k:ℕ,T_om a b c d e k
structure ValidOm (a b c d e:X):Prop where
 ha:0 < a
 hb:0 < b
 hc:0 < c
 hd:0 < d
 he:0 < e
 hab:0 < 1+a - b
 hac:0 < 1+a - c
 had:0 < 1+a - d
 hae:0 < 1+a - e
 hdelta:1/2≤1+2*a - b - c - d - e
lemma P_om_zero (a b c d e:X):P_om a b c d e 0=1:=by
 simp [P_om,poch_zero]
lemma P_om_pos {a b c d e:X} (h:ValidOm a b c d e) (k:ℕ):0 < P_om a b c d e k:=by
 unfold P_om
 exact div_pos (mul_pos (mul_pos (mul_pos (poch_pos h.hb k) (poch_pos h.hc k)) (poch_pos h.hd k)) (poch_pos h.he k))
   (mul_pos (mul_pos (mul_pos (poch_pos h.hab k) (poch_pos h.hac k)) (poch_pos h.had k)) (poch_pos h.hae k))
lemma P_om_succ (a b c d e:X) (k:ℕ) :
   P_om a b c d e (k+1) =
     P_om a b c d e k *
       ((b+k)*(c+k)*(d+k)*(e+k)) /
       ((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - e+k)):=by
 unfold P_om
 simp only [poch_succ,div_eq_mul_inv,mul_inv]
 ring
lemma hasDerivAt_const_sub_id (c t:X):HasDerivAt (fun r:X=>c - r) (-1) t:=by
 simpa using (hasDerivAt_id t).const_sub c
lemma hasDerivAt_const_add_id (c t:X):HasDerivAt (fun r:X=>c+r) 1 t:=by
 simpa using (hasDerivAt_id t).const_add c
set_option maxHeartbeats 400000 in
lemma P_om_sq_mul_pow5_eventually_anti {a b c d e:X} (h:ValidOm a b c d e) :
   ∃ K:ℕ,∀ k:ℕ,K ≤ k →
     P_om a b c d e (k+1)^2*((k+1:X)+1)^5 ≤
       P_om a b c d e k^2*((k:X)+1)^5:=by
 set S1:=b+c+d+e
 set S2:=(1+a - b)+(1+a - c)+(1+a - d)+(1+a - e)
 have hS:1≤2*S2 - 2*S1 - 5:=by
   have:=h.hdelta;dsimp only [S1,S2];linarith
 have hpoly4_le:∀ p q r s:X,
     ∃ M:X,1 ≤ M∧∀ x:X,M ≤ x →
       (p+x)*(q+x)*(r+x)*(s+x) ≤ x^4+(p+q+r+s+1/8)*x^3:=by
   intro p q r s
   set c2:=p*q+p*r+p*s+q*r+q*s+r*s
   set c1:=p*q*r+p*q*s+p*r*s+q*r*s
   set c0:=p*q*r*s
   refine ⟨max 1 (8*(|c2| + |c1| + |c0| + 1)),le_max_left _ _,fun x hx=>?_⟩
   have hx1:1 ≤ x:=le_trans (le_max_left _ _) hx
   have hxM:8*(|c2| + |c1| + |c0| + 1) ≤ x:=le_trans (le_max_right _ _) hx
   have hdiff:x^4+(p+q+r+s+1/8)*x^3 - (p+x)*(q+x)*(r+x)*(s+x) =
       (1/8)*x^3 - (c2*x^2+c1*x+c0):=by dsimp [c2,c1,c0];ring
   have hx12:1 ≤ x^2:=by nlinarith only [hx1]
   have hx_le_x2:x ≤ x^2:=by nlinarith only [hx1]
   have hbd:c2*x^2+c1*x+c0≤(|c2| + |c1| + |c0|)*x^2:=by
     have h1:c2*x^2 ≤ |c2| * x^2:=mul_le_mul_of_nonneg_right (le_abs_self c2) (sq_nonneg x)
     have h2:c1*x ≤ |c1| * x^2:=by
       calc c1*x ≤ |c1| * x:=mul_le_mul_of_nonneg_right (le_abs_self c1) (by linarith)
         _ ≤ |c1| * x^2:=mul_le_mul_of_nonneg_left hx_le_x2 (abs_nonneg c1)
     have h3:c0 ≤ |c0| * x^2:=by
       calc c0 ≤ |c0|:=le_abs_self c0
         _ = |c0| * 1:=(mul_one _).symm
         _ ≤ |c0| * x^2:=mul_le_mul_of_nonneg_left hx12 (abs_nonneg c0)
     linarith
   have hx2:0 ≤ x^2:=sq_nonneg x
   linarith [hdiff, hbd, mul_le_mul_of_nonneg_right hxM hx2, hx2]
 have hpoly4_ge:∀ p q r s:X,
     ∃ M:X,1 ≤ M∧∀ x:X,M ≤ x →
       x^4+(p+q+r+s - 1/8)*x^3≤(p+x)*(q+x)*(r+x)*(s+x):=by
   intro p q r s
   set c2:=p*q+p*r+p*s+q*r+q*s+r*s
   set c1:=p*q*r+p*q*s+p*r*s+q*r*s
   set c0:=p*q*r*s
   refine ⟨max 1 (8*(|c2| + |c1| + |c0| + 1)),le_max_left _ _,fun x hx=>?_⟩
   have hx1:1 ≤ x:=le_trans (le_max_left _ _) hx
   have hxM:8*(|c2| + |c1| + |c0| + 1) ≤ x:=le_trans (le_max_right _ _) hx
   have hdiff:(p+x)*(q+x)*(r+x)*(s+x) - (x^4+(p+q+r+s - 1/8)*x^3) =
       (1/8)*x^3+(c2*x^2+c1*x+c0):=by dsimp [c2,c1,c0];ring
   have hx12:1 ≤ x^2:=by nlinarith only [hx1]
   have hx_le_x2:x ≤ x^2:=by nlinarith only [hx1]
   have hbd:-(|c2| + |c1| + |c0|)*x^2 ≤ c2*x^2+c1*x+c0:=by
     have h1:-|c2| * x^2 ≤ c2*x^2:=by
       have:=neg_abs_le c2;exact mul_le_mul_of_nonneg_right this (sq_nonneg x)
     have h2:-|c1| * x^2 ≤ c1*x:=by
       have:=neg_abs_le c1
       have ha : |c1| * x ≤ |c1| * x^2:=mul_le_mul_of_nonneg_left hx_le_x2 (abs_nonneg c1)
       have hb:-|c1| * x ≤ c1*x:=mul_le_mul_of_nonneg_right this (by linarith)
       linarith
     have h3:-|c0| * x^2 ≤ c0:=by
       have:=neg_abs_le c0
       have ha : |c0| * 1 ≤ |c0| * x^2:=mul_le_mul_of_nonneg_left hx12 (abs_nonneg c0)
       linarith
     linarith
   have hx2:0 ≤ x^2:=sq_nonneg x
   linarith [hdiff, hbd, mul_le_mul_of_nonneg_right hxM hx2, hx2]
 obtain ⟨M1,hM1_1,hM1⟩:=hpoly4_le b c d e
 obtain ⟨M2,hM2_1,hM2⟩:=hpoly4_ge (1+a - b) (1+a - c) (1+a - d) (1+a - e)
 set A:=S1+1/8
 set B:=S2 - 1/8
 have hAB:1/2≤(2*B+5) - (2*A+10):=by dsimp [A,B];linarith
 set K0:=max (max M1 M2) (max 10 (16*(|A| + |B| + 10)^2+1000*(|A| + |B| + 10)^3))
 refine ⟨Nat.ceil K0,fun k hk=>?_⟩
 set x:X:=(k:X)
 have hxK:K0 ≤ x:=le_trans (Nat.le_ceil K0) (Nat.cast_le.mpr hk)
 have hxM1:M1 ≤ x:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxK
 have hxM2:M2 ≤ x:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxK
 have hx10:10 ≤ x:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxK
 have hN1:(b+x)*(c+x)*(d+x)*(e+x) ≤ x^3*(x+A):=by
   calc (b+x)*(c+x)*(d+x)*(e+x)
       ≤ x^4+A*x^3:=hM1 x hxM1
     _ = x^3*(x+A):=by ring
 have hD1:x^3*(x+B)≤(1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x):=by
   calc x^3*(x+B)
       = x^4+B*x^3:=by ring
     _≤(1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x):=hM2 x hxM2
 have hBpos:0 < x+B:=by
   have hbig:16*(|A| + |B| + 10)^2 ≤ x:=by
     have h1:16*(|A| + |B| + 10)^2+1000*(|A| + |B| + 10)^3 ≤ x :=
       le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxK
     have hnn:0≤(|A| + |B| + 10)^3:=by positivity
     linarith
   have:=neg_abs_le B
   have : |B| ≤ (|A| + |B| + 10)^2:=by nlinarith only [abs_nonneg A,abs_nonneg B]
   linarith
 have hApos:0 < x+A:=by
   have hbig:16*(|A| + |B| + 10)^2 ≤ x:=by
     have h1:16*(|A| + |B| + 10)^2+1000*(|A| + |B| + 10)^3 ≤ x :=
       le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxK
     have hnn:0≤(|A| + |B| + 10)^3:=by positivity
     linarith
   have:=neg_abs_le A
   have : |A| ≤ (|A| + |B| + 10)^2:=by nlinarith only [abs_nonneg A,abs_nonneg B]
   linarith
 have h25:(x+2)^5 ≤ x^5+10*x^4+100*x^3:=by
   have:x^5+10*x^4+100*x^3 - (x+2)^5 =
       60*x^3 - 80*x^2 - 80*x - 32:=by ring
   nlinarith only [this, hx10, mul_nonneg (pow_nonneg (show (0:X) ≤ x by linarith) 2) (show (0:X) ≤ x - 10 by linarith), mul_nonneg (show (0:X) ≤ x by linarith) (show (0:X) ≤ x - 10 by linarith)]
 have h15:x^5+5*x^4≤(x+1)^5:=by
   have:(x+1)^5 - (x^5+5*x^4)=10*x^3+10*x^2+5*x+1:=by ring
   nlinarith only [this, hx10, pow_nonneg (show (0:X) ≤ x by linarith) 2, pow_nonneg (show (0:X) ≤ x by linarith) 3]
 have hmain:(x+A)^2*(x+2)^5≤(x+B)^2*(x+1)^5:=by
   have hL:(x+A)^2*(x+2)^5≤(x+A)^2*(x^5+10*x^4+100*x^3) :=
     mul_le_mul_of_nonneg_left h25 (sq_nonneg _)
   have hR:(x+B)^2*(x^5+5*x^4)≤(x+B)^2*(x+1)^5 :=
     mul_le_mul_of_nonneg_left h15 (sq_nonneg _)
   set C2:=B^2+10*B - A^2 - 20*A - 100
   set C1:=5*B^2 - 10*A^2 - 200*A
   set C0:=-100*A^2
   have hdiff:(x+B)^2*(x^5+5*x^4) - (x+A)^2*(x^5+10*x^4+100*x^3) =
       x^3*(((2*B+5) - (2*A+10))*x^3+C2*x^2+C1*x+C0):=by
     dsimp [C2,C1,C0];ring
   set R:=|A| + |B| + 10
   have hR1:10 ≤ R:=by dsimp [R];linarith [abs_nonneg A,abs_nonneg B]
   have hAR : |A| ≤ R:=by dsimp [R];linarith [abs_nonneg B]
   have hBR : |B| ≤ R:=by dsimp [R];linarith [abs_nonneg A]
   have hA2R : |A| ^ 2 ≤ R^2:=pow_le_pow_left₀ (abs_nonneg A) hAR 2
   have hB2R : |B| ^ 2 ≤ R^2:=pow_le_pow_left₀ (abs_nonneg B) hBR 2
   have hRleR2:R ≤ R^2:=by nlinarith only [hR1]
   have h100R2:100 ≤ R^2:=by nlinarith only [hR1]
   have hC2 : |C2| ≤ 100*R^2:=by
     dsimp [C2]
     have h1 : |B^2+10*B - A^2 - 20*A - 100| ≤
         |B^2| + |10*B| + |-A^2| + |-20*A| + |-100|:=by
       have heq:B^2+10*B - A^2 - 20*A - 100 =
           (((B^2+10*B)+(-A^2))+(-20*A))+(-100):=by ring
       rw [heq]
       linarith [abs_add_le (((B^2+10*B)+(-A^2))+(-20*A)) (-100),
                 abs_add_le ((B^2+10*B)+(-A^2)) (-20*A),
                 abs_add_le (B^2+10*B) (-A^2),
                 abs_add_le (B^2) (10*B)]
     have h2 : |B^2| = |B| ^ 2:=abs_pow B 2
     have h3 : |10*B| = 10 * |B|:=by rw [abs_mul,abs_of_pos (by norm_num:(0:X) < 10)]
     have h4 : |-A^2| = |A| ^ 2:=by rw [abs_neg,abs_pow]
     have h5 : |-20*A| = 20 * |A|:=by rw [abs_mul,abs_of_neg (by norm_num:(-20:X) < 0)];norm_num
     have h6 : |(-100:X)| = 100:=by norm_num
     rw [h2,h3,h4,h5,h6] at h1
     linarith
   have hC1 : |C1| ≤ 300*R^2:=by
     dsimp [C1]
     have h1 : |5*B^2 - 10*A^2 - 200*A| ≤ |5*B^2| + |-10*A^2| + |-200*A|:=by
       have heq:5*B^2 - 10*A^2 - 200*A=(5*B^2+(-10*A^2))+(-200*A):=by ring
       rw [heq]
       linarith [abs_add_le (5*B^2+(-10*A^2)) (-200*A),
                 abs_add_le (5*B^2) (-10*A^2)]
     have h2 : |5*B^2| = 5 * |B| ^ 2:=by rw [abs_mul,abs_pow,abs_of_pos (by norm_num:(0:X) < 5)]
     have h3 : |-10*A^2| = 10 * |A| ^ 2:=by
       rw [show (-10:X)*A^2=-(10*A^2) by ring,abs_neg,abs_mul,abs_pow,
           abs_of_pos (by norm_num:(0:X) < 10)]
     have h4 : |-200*A| = 200 * |A|:=by
       rw [show (-200:X)*A=-(200*A) by ring,abs_neg,abs_mul,
           abs_of_pos (by norm_num:(0:X) < 200)]
     rw [h2,h3,h4] at h1
     linarith only [h1,hA2R,hB2R,hAR,hBR,hRleR2,sq_nonneg R]
   have hC0 : |C0| ≤ 100*R^2:=by
     dsimp [C0]
     rw [show (-100:X)*A^2=-(100*A^2) by ring,abs_neg,abs_mul,abs_pow,
         abs_of_pos (by norm_num:(0:X) < 100)]
     linarith only [hA2R]
   have hxR:1000*R^3 ≤ x:=by
     have h1:16*R^2+1000*R^3 ≤ x :=
       le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxK
     have hR2nn:0 ≤ R^2:=sq_nonneg R
     linarith only [h1,hR2nn]
   have hinner:0≤((2*B+5) - (2*A+10))*x^3+C2*x^2+C1*x+C0:=by
     have hx2nn:0 ≤ x^2:=sq_nonneg x
     have hx_ge1:1 ≤ x:=by linarith only [hx10]
     have hx_le_x2:x ≤ x^2:=by nlinarith only [hx_ge1]
     have hR2nn:0 ≤ R^2:=sq_nonneg R
     have h1:-100*R^2*x^2 ≤ C2*x^2:=by
       have hlo:=(abs_le.mp hC2).1
       have:=mul_le_mul_of_nonneg_right hlo hx2nn
       linarith only [this]
     have h2:-300*R^2*x^2 ≤ C1*x:=by
       have hlo:=(abs_le.mp hC1).1
       have hmul1:-300*R^2*x ≤ C1*x:=by
         have:=mul_le_mul_of_nonneg_right hlo (show 0 ≤ x by linarith only [hx10])
         linarith only [this]
       have hmul2:-300*R^2*x^2≤-300*R^2*x:=by
         have:=mul_le_mul_of_nonneg_left hx_le_x2 (show 0≤300*R^2 by positivity)
         linarith only [this]
       linarith only [hmul1,hmul2]
     have h3:-100*R^2*x^2 ≤ C0:=by
       have hlo:=(abs_le.mp hC0).1
       have hx2ge1:1 ≤ x^2:=by nlinarith only [hx_ge1]
       have:=mul_le_mul_of_nonneg_left hx2ge1 (show 0≤100*R^2 by positivity)
       linarith only [hlo,this]
     have h4:500*R^2*x^2≤(1/2)*x^3:=by
       have hR2R3:R^2 ≤ R^3:=by
         calc R^2=R^2*1:=(mul_one _).symm
           _ ≤ R^2*R:=mul_le_mul_of_nonneg_left (by linarith only [hR1]) hR2nn
           _ = R^3:=by ring
       have h500:1000*R^2 ≤ x:=by linarith only [hR2R3,hxR]
       have:=mul_le_mul_of_nonneg_right h500 hx2nn
       have hx3:x*x^2=x^3:=by ring
       linarith only [this,hx3]
     have hx3nn:0 ≤ x^3:=by positivity
     have hlead:=mul_le_mul_of_nonneg_right hAB hx3nn
     linarith only [h1,h2,h3,h4,hlead]
   have hmid:(x+A)^2*(x^5+10*x^4+100*x^3)≤(x+B)^2*(x^5+5*x^4):=by
     have hx3:0 ≤ x^3:=by positivity
     have hmul:=mul_nonneg hx3 hinner
     linarith only [hdiff,hmul]
   linarith only [hmid,hL,hR]
 have hDN:((b+x)*(c+x)*(d+x)*(e+x))^2*(x+2)^5 ≤
     ((1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x))^2*(x+1)^5:=by
   have hnum_nn:0≤(b+x)*(c+x)*(d+x)*(e+x):=by
     have:=h.hb;have:=h.hc;have:=h.hd;have:=h.he;positivity
   have hN2:((b+x)*(c+x)*(d+x)*(e+x))^2≤(x^3*(x+A))^2 :=
     pow_le_pow_left₀ hnum_nn hN1 2
   have hD2:(x^3*(x+B))^2 ≤
       ((1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x))^2 :=
     pow_le_pow_left₀ (by positivity) hD1 2
   calc ((b+x)*(c+x)*(d+x)*(e+x))^2*(x+2)^5
       ≤ (x^3*(x+A))^2*(x+2)^5:=mul_le_mul_of_nonneg_right hN2 (by positivity)
     _ = (x^3)^2*((x+A)^2*(x+2)^5):=by ring
     _≤(x^3)^2*((x+B)^2*(x+1)^5):=mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
     _ = (x^3*(x+B))^2*(x+1)^5:=by ring
     _≤((1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x))^2*(x+1)^5 :=
         mul_le_mul_of_nonneg_right hD2 (by positivity)
 rw [P_om_succ]
 have hden_pos:0 < ((1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x))^2:=by
   have:=h.hab;have:=h.hac;have:=h.had;have:=h.hae;positivity
 have hrew:(P_om a b c d e k*((b+x)*(c+x)*(d+x)*(e+x)) /
     ((1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x)))^2 *
     ((x+1)+1)^5 =
     P_om a b c d e k^2*(((b+x)*(c+x)*(d+x)*(e+x))^2*(x+2)^5) /
     ((1+a - b+x)*(1+a - c+x)*(1+a - d+x)*(1+a - e+x))^2:=by
   have haux:∀ (P N D z:X),(P*N/D)^2*((z+1)+1)^5=P^2*(N^2*(z+2)^5)/D^2:=by
     intro P N D z;ring
   exact haux _ _ _ _
 dsimp only [x] at hrew hden_pos hDN
 rw [hrew,div_le_iff₀ hden_pos]
 calc P_om a b c d e k^2*(((b+k)*(c+k)*(d+k)*(e+k))^2*(k+2)^5)
     ≤ P_om a b c d e k^2 *
         (((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - e+k))^2*(k+1)^5) :=
       mul_le_mul_of_nonneg_left hDN (sq_nonneg _)
   _ = P_om a b c d e k^2*((k:X)+1)^5 *
       ((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - e+k))^2:=(fun (P D z:X) => (by ring : P*(D*z)=P*z*D)) _ _ _
lemma P_om_bound {a b c d e:X} (h:ValidOm a b c d e) :
   ∃ C:X,0 < C∧∀ k:ℕ,P_om a b c d e k^2*((k:X)+1)^5 ≤ C:=by
 obtain ⟨K,hK⟩:=P_om_sq_mul_pow5_eventually_anti h
 let f:ℕ → X:=fun k=>P_om a b c d e k^2*((k:X)+1)^5
 have hdec:∀ k ≥ K,f k ≤ f K:=by
   intro k hk
   induction k,hk using Nat.le_induction with
   | base=>exact le_rfl
   | succ m hm ih=>exact le_trans (by simpa [f,Nat.cast_add,Nat.cast_one] using hK m hm) ih
 let C:=max 1 ((range (K+1)).sup' ⟨0,Finset.mem_range.mpr (succ_pos K)⟩ f)
 refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun k=>?_⟩
 by_cases hk:k ≤ K
 · exact le_trans (Finset.le_sup' f (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
 · exact le_trans (hdec k (by omega))
     (le_trans (Finset.le_sup' f (Finset.mem_range.mpr (by omega))) (le_max_right _ _))
lemma P_om_mul_quad_tendsto_zero {a b c d e:X} (h:ValidOm a b c d e) (A B:X) :
   Tendsto (fun k:ℕ=>P_om a b c d e k*(A+(k:X))*(B+(k:X))) atTop (nhds 0):=by
 obtain ⟨C,hCpos,hC⟩:=P_om_bound h
 have hsq:Tendsto (fun k:ℕ=>(P_om a b c d e k*(A+(k:X))*(B+(k:X)))^2) atTop (nhds 0):=by
   refine squeeze_zero
     (g:=fun k:ℕ=>C*((|A| + 1)*((k:X)+1))^2*((|B| + 1)*((k:X)+1))^2/((k:X)+1)^5)
     (fun k=>sq_nonneg _) (fun k=>?_) ?_
   · show (P_om a b c d e k*(A+(k:X))*(B+(k:X)))^2 ≤
       C*((|A| + 1)*((k:X)+1))^2*((|B| + 1)*((k:X)+1))^2/((k:X)+1)^5
     have hk1:(0:X) < (k:X)+1:=by positivity
     have hA:(A+(k:X))^2≤((|A| + 1)*((k:X)+1))^2:=by
       have h1 : |A+(k:X)| ≤ (|A| + 1)*((k:X)+1):=by
         calc |A+(k:X)| ≤ |A| + |(k:X)|:=abs_add_le _ _
           _ = |A| + (k:X):=by simp only [Nat.abs_cast]
           _≤(|A| + 1)*((k:X)+1):=by nlinarith [abs_nonneg A,cast_nonneg (α:=X) k]
       have hnn:0≤(|A| + 1)*((k:X)+1):=mul_nonneg (by linarith [abs_nonneg A]) hk1.le
       exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn];exact h1)
     have hB:(B+(k:X))^2≤((|B| + 1)*((k:X)+1))^2:=by
       have h1 : |B+(k:X)| ≤ (|B| + 1)*((k:X)+1):=by
         calc |B+(k:X)| ≤ |B| + |(k:X)|:=abs_add_le _ _
           _ = |B| + (k:X):=by simp only [Nat.abs_cast]
           _≤(|B| + 1)*((k:X)+1):=by nlinarith [abs_nonneg B,cast_nonneg (α:=X) k]
       have hnn:0≤(|B| + 1)*((k:X)+1):=mul_nonneg (by linarith [abs_nonneg B]) hk1.le
       exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn];exact h1)
     rw [le_div_iff₀ (pow_pos hk1 5)]
     calc (P_om a b c d e k*(A+(k:X))*(B+(k:X)))^2*((k:X)+1)^5
         = (P_om a b c d e k^2*((k:X)+1)^5)*(A+(k:X))^2*(B+(k:X))^2:=by ring
       _ ≤ C*((|A| + 1)*((k:X)+1))^2*((|B| + 1)*((k:X)+1))^2:=by
           refine mul_le_mul (mul_le_mul (hC k) hA (sq_nonneg _) hCpos.le) hB (sq_nonneg _) (by positivity)
   · have hrew:(fun k:ℕ=>C*((|A| + 1)*((k:X)+1))^2*((|B| + 1)*((k:X)+1))^2 /
         ((k:X)+1)^5) =
         (fun k:ℕ=>C*(|A| + 1)^2*(|B| + 1)^2*(1/((k:X)+1))):=by
       ext k
       have hk1:((k:X)+1)≠0:=by positivity
       field_simp
     rw [hrew]
     have hinv:Tendsto (fun k:ℕ=>1/((k:X)+1)) atTop (nhds 0) :=
       tendsto_one_div_add_atTop_nhds_zero_nat
     simpa using hinv.const_mul (C*(|A| + 1)^2*(|B| + 1)^2)
 have hsqrt:=(Real.continuous_sqrt.tendsto 0).comp hsq
 simp only [Real.sqrt_zero] at hsqrt
 refine tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr (fun k=>?_))
 simp [Function.comp_apply,Real.sqrt_sq_eq_abs,Real.norm_eq_abs]
lemma summable_T_om {a b c d e:X} (h:ValidOm a b c d e) :
   Summable (T_om a b c d e):=by
 obtain ⟨C,hCpos,hC⟩:=P_om_bound h
 have hs:Summable (fun k:ℕ=>((a+2)*Real.sqrt C)*(((k:X)+1)^(-(3/2:X)))):=by
   have h1:Summable (fun k:ℕ=>((k:X)+1)^(-(3/2:X))):=by
     have hp:=Real.summable_nat_rpow_inv.mpr (show (1:X) < 3/2 by norm_num)
     have hp':=(summable_nat_add_iff 1).mpr hp
     refine hp'.congr (fun k=>?_)
     simp [rpow_neg (by positivity:(0:X)≤(k:X)+1),Nat.cast_add,Nat.cast_one]
   exact h1.mul_left _
 refine Summable.of_nonneg_of_le (fun k=>?_) (fun k=>?_) hs
 · unfold T_om
   exact mul_nonneg (by linarith [h.ha,cast_nonneg (α:=X) k]) (P_om_pos h k).le
 · unfold T_om
   have hk1:(0:X) < (k:X)+1:=by positivity
   have hP:P_om a b c d e k ≤ Real.sqrt C*((k:X)+1)^(-(5/2:X)):=by
     have h1:P_om a b c d e k^2 ≤ C/((k:X)+1)^5 :=
       (le_div_iff₀ (pow_pos hk1 5)).mpr (hC k)
     have h2:=Real.sqrt_le_sqrt h1
     rw [sqrt_sq (P_om_pos h k).le,Real.sqrt_div hCpos.le] at h2
     have h3:Real.sqrt (((k:X)+1)^5)=((k:X)+1)^(5/2:X):=by
       rw [Real.sqrt_eq_rpow,← rpow_natCast,← rpow_mul hk1.le]
       norm_num
     rw [h3,div_eq_mul_inv,← rpow_neg hk1.le] at h2
     exact h2
   have ha2:a+2*(k:X)≤(a+2)*((k:X)+1):=by
     nlinarith [h.ha,cast_nonneg (α:=X) k]
   have hnn:0≤(a+2)*((k:X)+1):=by linarith [h.ha,hk1]
   calc (a+2*(k:X))*P_om a b c d e k
       ≤ ((a+2)*((k:X)+1))*(Real.sqrt C*((k:X)+1)^(-(5/2:X))) :=
         mul_le_mul ha2 hP (P_om_pos h k).le hnn
     _ = ((a+2)*Real.sqrt C)*(((k:X)+1)^(1:X)*((k:X)+1)^(-(5/2:X))):=by
         rw [rpow_one];ring
     _ = ((a+2)*Real.sqrt C)*((k:X)+1)^(-(3/2:X)):=by
         rw [← rpow_add hk1];norm_num
lemma Omega_perm_bc (a b c d e:X):Omega a b c d e=Omega a c b d e:=by
 unfold Omega T_om P_om;congr 1;ext k;ring
lemma Omega_perm_cd (a b c d e:X):Omega a b c d e=Omega a b d c e:=by
 unfold Omega T_om P_om;congr 1;ext k;ring
lemma Omega_perm_de (a b c d e:X):Omega a b c d e=Omega a b c e d:=by
 unfold Omega T_om P_om;congr 1;ext k;ring
set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
lemma omega_step_S {a b c d e:X}
   (h1:ValidOm a b c d e) (h2:ValidOm (a+1) b c d (e+1)) :
   Omega a b c d e =
     (1+2*a - b - c - d)*(a - e)/(1+2*a - b - c - d - e) +
     (e*(1+a - b - c)*(1+a - b - d)*(1+a - c - d)) /
       ((1+a - b)*(1+a - c)*(1+a - d)*(1+2*a - b - c - d - e)) *
       Omega (a+1) b c d (e+1):=by
 set fac:=(e*(1+a - b - c)*(1+a - b - d)*(1+a - c - d)) /
   ((1+a - b)*(1+a - c)*(1+a - d)*(1+2*a - b - c - d - e))
 let V:ℕ → X:=fun k =>
   P_om a b c d e k*(a - e+(k:X))*(1+2*a - b - c - d+(k:X)) /
     (1+2*a - b - c - d - e)
 have htel:∀ k:ℕ,T_om a b c d e k - fac*T_om (a+1) b c d (e+1) k=V k - V (k+1):=by
   intro k
   have hδ:1+2*a - b - c - d - e≠0:=by linarith [h1.hdelta]
   have hab:1+a - b≠0:=h1.hab.ne'
   have hac:1+a - c≠0:=h1.hac.ne'
   have had:1+a - d≠0:=h1.had.ne'
   have habk:1+a - b+(k:X)≠0:=by linarith [h1.hab,cast_nonneg (α:=X) k]
   have hack:1+a - c+(k:X)≠0:=by linarith [h1.hac,cast_nonneg (α:=X) k]
   have hadk:1+a - d+(k:X)≠0:=by linarith [h1.had,cast_nonneg (α:=X) k]
   have haek:1+a - e+(k:X)≠0:=by linarith [h1.hae,cast_nonneg (α:=X) k]
   have he:e≠0:=h1.he.ne'
   have hP_shift:P_om (a+1) b c d (e+1) k =
       P_om a b c d e k*((e+k)/e) *
         ((1+a - b)/(1+a - b+k)) *
         ((1+a - c)/(1+a - c+k)) *
         ((1+a - d)/(1+a - d+k)):=by
     unfold P_om
     have hpe:poch (e+1) k=poch e k*(e+k)/e:=by
       have h1:=poch_succ e k
       have h2:=poch_succ' e k
       field_simp;linarith
     have hpab:poch (1+(a+1) - b) k=poch (1+a - b) k*(1+a - b+k)/(1+a - b):=by
       have h1:=poch_succ (1+a - b) k
       have h2:=poch_succ' (1+a - b) k
       have h3:1+(a+1) - b=1+a - b+1:=by ring
       rw [h3];field_simp;linarith
     have hpac:poch (1+(a+1) - c) k=poch (1+a - c) k*(1+a - c+k)/(1+a - c):=by
       have h1:=poch_succ (1+a - c) k
       have h2:=poch_succ' (1+a - c) k
       have h3:1+(a+1) - c=1+a - c+1:=by ring
       rw [h3];field_simp;linarith
     have hpad:poch (1+(a+1) - d) k=poch (1+a - d) k*(1+a - d+k)/(1+a - d):=by
       have h1:=poch_succ (1+a - d) k
       have h2:=poch_succ' (1+a - d) k
       have h3:1+(a+1) - d=1+a - d+1:=by ring
       rw [h3];field_simp;linarith
     have hpae:1+(a+1) - (e+1)=1+a - e:=by ring
     rw [hpe,hpab,hpac,hpad,hpae]
     have hp1:poch (1+a - b) k≠0:=poch_ne_zero h1.hab k
     have hp2:poch (1+a - c) k≠0:=poch_ne_zero h1.hac k
     have hp3:poch (1+a - d) k≠0:=poch_ne_zero h1.had k
     have hp4:poch (1+a - e) k≠0:=poch_ne_zero h1.hae k
     field_simp
   unfold T_om
   dsimp only [V]
   rw [hP_shift,P_om_succ]
   push_cast
   dsimp only [fac]
   set P:=P_om a b c d e k
   have hfac_eq :
       (a+2*(k:X)) -
         e*(1+a - b - c)*(1+a - b - d)*(1+a - c - d) /
           ((1+a - b)*(1+a - c)*(1+a - d)*(1+2*a - b - c - d - e)) *
           ((a+1+2*(k:X)) *
             ((e+(k:X))*(1+a - b)*(1+a - c)*(1+a - d) /
               (e*(1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))))) =
       (1+2*a - b - c - d+(k:X))*(a - e+(k:X))/(1+2*a - b - c - d - e) -
         ((b+(k:X))*(c+(k:X))*(d+(k:X))*(e+(k:X)) /
           ((1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))*(1+a - e+(k:X)))) *
           ((1+2*a - b - c - d+((k:X)+1))*(a - e+((k:X)+1))/(1+2*a - b - c - d - e)):=by
     have hcancel :
         e*(1+a - b - c)*(1+a - b - d)*(1+a - c - d) /
           ((1+a - b)*(1+a - c)*(1+a - d)*(1+2*a - b - c - d - e)) *
           ((a+1+2*(k:X)) *
             ((e+(k:X))*(1+a - b)*(1+a - c)*(1+a - d) /
               (e*(1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))))) =
         (1+a - b - c)*(1+a - b - d)*(1+a - c - d)*(a+1+2*(k:X))*(e+(k:X)) /
           ((1+2*a - b - c - d - e)*(1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))):=by
       have gen:∀ (e N1 N2 N3 u1 u2 u3 δ y n v1 v2 v3:X),e≠0 → u1≠0 → u2≠0 → u3≠0 → δ≠0 →
           v1≠0 → v2≠0 → v3≠0 →
           e*N1*N2*N3/(u1*u2*u3*δ)*(y*(n*u1*u2*u3/(e*v1*v2*v3))) =
             N1*N2*N3*y*n/(δ*v1*v2*v3):=by
         intro e N1 N2 N3 u1 u2 u3 δ y n v1 v2 v3 he hu1 hu2 hu3 hδ hv1 hv2 hv3
         field_simp
       exact gen _ _ _ _ _ _ _ _ _ _ _ _ _ he hab hac had hδ habk hack hadk
     rw [hcancel]
     have hden_ne:(1+2*a - b - c - d - e)*(1+a - b+(k:X))*(1+a - c+(k:X)) *
         (1+a - d+(k:X))*(1+a - e+(k:X))≠0 :=
       mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hδ habk) hack) hadk) haek
     apply mul_right_cancel₀ hden_ne
     have hL1 :
         ((a+2*(k:X)) -
           (1+a - b - c)*(1+a - b - d)*(1+a - c - d)*(a+1+2*(k:X))*(e+(k:X)) /
             ((1+2*a - b - c - d - e)*(1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X)))) *
           ((1+2*a - b - c - d - e)*(1+a - b+(k:X))*(1+a - c+(k:X)) *
             (1+a - d+(k:X))*(1+a - e+(k:X))) =
         (a+2*(k:X))*(1+2*a - b - c - d - e)*(1+a - b+(k:X))*(1+a - c+(k:X)) *
           (1+a - d+(k:X))*(1+a - e+(k:X)) -
         (1+a - b - c)*(1+a - b - d)*(1+a - c - d)*(a+1+2*(k:X))*(e+(k:X)) *
           (1+a - e+(k:X)):=by
       have h4ne:(1+2*a - b - c - d - e)*(1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))≠0 :=
         mul_ne_zero (mul_ne_zero (mul_ne_zero hδ habk) hack) hadk
       rw [sub_mul]
       congr 1
       · ring
       · rw [← mul_assoc _ _ (1+a - e+(k:X)),div_mul_cancel₀ _ h4ne]
     have hR1 :
         ((1+2*a - b - c - d+(k:X))*(a - e+(k:X))/(1+2*a - b - c - d - e) -
           ((b+(k:X))*(c+(k:X))*(d+(k:X))*(e+(k:X)) /
             ((1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))*(1+a - e+(k:X)))) *
             ((1+2*a - b - c - d+((k:X)+1))*(a - e+((k:X)+1))/(1+2*a - b - c - d - e))) *
           ((1+2*a - b - c - d - e)*(1+a - b+(k:X))*(1+a - c+(k:X)) *
             (1+a - d+(k:X))*(1+a - e+(k:X))) =
         (1+2*a - b - c - d+(k:X))*(a - e+(k:X)) *
           (1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))*(1+a - e+(k:X)) -
         (b+(k:X))*(c+(k:X))*(d+(k:X))*(e+(k:X)) *
           (1+2*a - b - c - d+((k:X)+1))*(a - e+((k:X)+1)):=by
       have h4k:(1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))*(1+a - e+(k:X))≠0 :=
         mul_ne_zero (mul_ne_zero (mul_ne_zero habk hack) hadk) haek
       rw [sub_mul]
       congr 1
       · have haux1:∀ (u1 u2 d0 d1 d2 d3 d4:X),
             u1*u2*(d0*d1*d2*d3*d4)=u1*u2*d1*d2*d3*d4*d0:=by
           intro u1 u2 d0 d1 d2 d3 d4;ring
         rw [div_mul_eq_mul_div,haux1,mul_div_cancel_right₀ _ hδ]
       · have haux2:∀ (p1 p2 p3 p4 q1 q2 d0 d1 d2 d3 d4:X),
             p1*p2*p3*p4*(q1*q2)*(d0*d1*d2*d3*d4) =
             p1*p2*p3*p4*q1*q2*((d1*d2*d3*d4)*d0):=by
           intro p1 p2 p3 p4 q1 q2 d0 d1 d2 d3 d4;ring
         rw [div_mul_div_comm,div_mul_eq_mul_div,haux2,mul_div_cancel_right₀ _ (mul_ne_zero h4k hδ)]
     rw [hL1,hR1]
     have hpoly:∀ (a' b' c' d' e':X),
         a'*(1+2*a' - b' - c' - d' - e')*(1+a' - b')*(1+a' - c')*(1+a' - d')*(1+a' - e') -
         (1+a' - b' - c')*(1+a' - b' - d')*(1+a' - c' - d')*(a'+1)*e'*(1+a' - e') =
         (1+2*a' - b' - c' - d')*(a' - e')*(1+a' - b')*(1+a' - c')*(1+a' - d')*(1+a' - e') -
         b'*c'*d'*e'*(1+2*a' - b' - c' - d'+1)*(a' - e'+1):=by
       intro a' b' c' d' e'
       have h1:(1+a' - b')*(1+a' - c')*(1+a' - d') =
           (1+a')^3 - (b'+c'+d')*(1+a')^2+(b'*c'+b'*d'+c'*d')*(1+a') - b'*c'*d':=by ring
       set s1:=b'+c'+d'
       set s2:=b'*c'+b'*d'+c'*d'
       set s3:=b'*c'*d'
       have h2:(1+a' - b' - c')*(1+a' - b' - d')*(1+a' - c' - d') =
           (1+a')^3 - 2*s1*(1+a')^2+(s1^2+s2)*(1+a') - (s1*s2 - s3):=by
         dsimp only [s1,s2,s3];ring
       have h3:1+2*a' - b' - c' - d'=1+2*a' - s1:=by dsimp only [s1];ring
       have h4:1+2*a' - b' - c' - d' - e'=1+2*a' - s1 - e':=by dsimp only [s1];ring
       have hL_grp :
           a'*(1+2*a' - b' - c' - d' - e')*(1+a' - b')*(1+a' - c')*(1+a' - d')*(1+a' - e') =
           a'*(1+2*a' - b' - c' - d' - e')*((1+a' - b')*(1+a' - c')*(1+a' - d'))*(1+a' - e'):=by ring
       have hR_grp :
           (1+2*a' - b' - c' - d')*(a' - e')*(1+a' - b')*(1+a' - c')*(1+a' - d')*(1+a' - e') =
           (1+2*a' - b' - c' - d')*(a' - e')*((1+a' - b')*(1+a' - c')*(1+a' - d'))*(1+a' - e'):=by ring
       have hR2_grp :
           b'*c'*d'*e'*(1+2*a' - b' - c' - d'+1)*(a' - e'+1) =
           s3*e'*(1+2*a' - b' - c' - d'+1)*(a' - e'+1):=rfl
       rw [hL_grp,hR_grp,hR2_grp,h1,h2,h3]
       have hfin:∀ (A E S1 S2 S3:X),
           A*(1+2*A - S1 - E)*((1+A)^3 - S1*(1+A)^2+S2*(1+A) - S3)*(1+A - E) -
           ((1+A)^3 - 2*S1*(1+A)^2+(S1^2+S2)*(1+A) - (S1*S2 - S3))*(A+1)*E*(1+A - E) =
           (1+2*A - S1)*(A - E)*((1+A)^3 - S1*(1+A)^2+S2*(1+A) - S3)*(1+A - E) -
           S3*E*(1+2*A - S1+1)*(A - E+1):=by
         intro A E S1 S2 S3;ring
       exact hfin a' e' s1 s2 s3
     have hspec:=hpoly (a+2*(k:X)) (b+(k:X)) (c+(k:X)) (d+(k:X)) (e+(k:X))
     have heq1:1+2*(a+2*(k:X)) - (b+(k:X)) - (c+(k:X)) - (d+(k:X)) - (e+(k:X)) =
         1+2*a - b - c - d - e:=by ring
     have heq2:1+(a+2*(k:X)) - (b+(k:X))=1+a - b+(k:X):=by ring
     have heq3:1+(a+2*(k:X)) - (c+(k:X))=1+a - c+(k:X):=by ring
     have heq4:1+(a+2*(k:X)) - (d+(k:X))=1+a - d+(k:X):=by ring
     have heq5:1+(a+2*(k:X)) - (e+(k:X))=1+a - e+(k:X):=by ring
     have heq6:1+(a+2*(k:X)) - (b+(k:X)) - (c+(k:X))=1+a - b - c:=by ring
     have heq7:1+(a+2*(k:X)) - (b+(k:X)) - (d+(k:X))=1+a - b - d:=by ring
     have heq8:1+(a+2*(k:X)) - (c+(k:X)) - (d+(k:X))=1+a - c - d:=by ring
     have heq9:1+2*(a+2*(k:X)) - (b+(k:X)) - (c+(k:X)) - (d+(k:X)) =
         1+2*a - b - c - d+(k:X):=by ring
     have heq10:(a+2*(k:X)) - (e+(k:X))=a - e+(k:X):=by ring
     have heq11:(a+2*(k:X))+1=a+1+2*(k:X):=by ring
     have heq12:1+2*a - b - c - d+(k:X)+1=1+2*a - b - c - d+((k:X)+1):=by ring
     have heq13:a - e+(k:X)+1=a - e+((k:X)+1):=by ring
     rw [heq1,heq6,heq7,heq8,heq2,heq3,heq4,heq5,heq9,heq10,heq11,heq12,heq13] at hspec
     exact hspec
   calc (a+2*(k:X))*P -
         e*(1+a - b - c)*(1+a - b - d)*(1+a - c - d) /
           ((1+a - b)*(1+a - c)*(1+a - d)*(1+2*a - b - c - d - e)) *
           ((a+1+2*(k:X)) *
             (P*((e+(k:X))/e)*((1+a - b)/(1+a - b+(k:X))) *
               ((1+a - c)/(1+a - c+(k:X)))*((1+a - d)/(1+a - d+(k:X)))))
       = P*((a+2*(k:X)) -
           e*(1+a - b - c)*(1+a - b - d)*(1+a - c - d) /
             ((1+a - b)*(1+a - c)*(1+a - d)*(1+2*a - b - c - d - e)) *
             ((a+1+2*(k:X)) *
               ((e+(k:X))*(1+a - b)*(1+a - c)*(1+a - d) /
                 (e*(1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X)))))):=by
           exact (fun (x P F y n1 d1 n2 d2 n3 d3 n4 d4:X) => (by simp only [div_eq_mul_inv,mul_inv];ring :
             x*P - F*(y*(P*(n1/d1)*(n2/d2)*(n3/d3)*(n4/d4))) =
               P*(x - F*(y*(n1*n2*n3*n4/(d1*d2*d3*d4)))))) _ _ _ _ _ _ _ _ _ _ _ _
     _ = P*((1+2*a - b - c - d+(k:X))*(a - e+(k:X))/(1+2*a - b - c - d - e) -
           ((b+(k:X))*(c+(k:X))*(d+(k:X))*(e+(k:X)) /
             ((1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))*(1+a - e+(k:X)))) *
             ((1+2*a - b - c - d+((k:X)+1))*(a - e+((k:X)+1))/(1+2*a - b - c - d - e))):=by
         rw [hfac_eq]
     _ = P*(a - e+(k:X))*(1+2*a - b - c - d+(k:X))/(1+2*a - b - c - d - e) -
           P*((b+(k:X))*(c+(k:X))*(d+(k:X))*(e+(k:X))) /
             ((1+a - b+(k:X))*(1+a - c+(k:X))*(1+a - d+(k:X))*(1+a - e+(k:X))) *
             (a - e+((k:X)+1))*(1+2*a - b - c - d+((k:X)+1))/(1+2*a - b - c - d - e) :=
           (fun (P X1 X2 δ Y Z W1 W2:X) => (by ring :
             P*(X1*X2/δ - Y/Z*(W1*W2/δ)) = P*X2*X1/δ - P*Y/Z*W2*W1/δ)) _ _ _ _ _ _ _ _
 have hV0:V 0=(1+2*a - b - c - d)*(a - e)/(1+2*a - b - c - d - e):=by
   dsimp only [V];rw [P_om_zero];simp only [Nat.cast_zero,add_zero,one_mul];ring
 have hVlim:Tendsto V atTop (nhds 0):=by
   have hlim:=P_om_mul_quad_tendsto_zero h1 (a - e) (1+2*a - b - c - d)
   simpa [V] using hlim.div_const (1+2*a - b - c - d - e)
 have hsum1:=(summable_T_om h1).hasSum
 have hsum2:=((summable_T_om h2).mul_left fac).hasSum
 have hdiff:=hsum1.sub hsum2
 have htel_hasSum:HasSum (fun k=>V k - V (k+1)) (V 0):=by
   rw [hasSum_iff_tendsto_nat_of_summable_norm ?_]
   · have hpart:∀ N:ℕ,(∑ k∈range N,(V k - V (k+1)))=V 0 - V N:=fun N=>by
       induction N with
       | zero=>simp
       | succ N ih=>rw [sum_range_succ,ih];ring
     simp_rw [hpart]
     simpa using tendsto_const_nhds.sub hVlim
   · have hsub:Summable (fun k=>T_om a b c d e k - fac*T_om (a+1) b c d (e+1) k) :=
       (summable_T_om h1).sub ((summable_T_om h2).mul_left fac)
     have hsub_n:Summable (fun k=>‖T_om a b c d e k - fac*T_om (a+1) b c d (e+1) k‖):=by
       have h1n:Summable (fun k=>‖T_om a b c d e k‖) :=
         (summable_T_om h1).congr (fun k=>by
           rw [norm_of_nonneg]
           unfold T_om;exact mul_nonneg (by linarith [h1.ha,cast_nonneg (α:=X) k]) (P_om_pos h1 k).le)
       have h2n:Summable (fun k=>‖fac*T_om (a+1) b c d (e+1) k‖) :=
         ((summable_T_om h2).mul_left |fac|).congr (fun k=>by
           rw [norm_mul,Real.norm_eq_abs,norm_of_nonneg]
           unfold T_om;exact mul_nonneg (by linarith [h2.ha,cast_nonneg (α:=X) k]) (P_om_pos h2 k).le)
       exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>norm_sub_le _ _) (h1n.add h2n)
     exact hsub_n.congr (fun k=>by rw [htel k])
 have htel_eq:HasSum (fun k=>T_om a b c d e k - fac*T_om (a+1) b c d (e+1) k) (V 0) :=
   htel_hasSum.congr_fun (fun k=>htel k)
 have heq:=hdiff.unique htel_eq
 rw [tsum_mul_left] at heq
 unfold Omega
 linarith [hV0]
lemma omega_step_L2 {a b c d e:X}
   (h1:ValidOm a b c d e) (h2:ValidOm (a+1) b (c+1) (d+1) e)
   (hacd:a - c - d≠0) :
   Omega a b c d e =
     (a - c)*(a - d)/(a - c - d) -
     (c*d*(1+a - b - e))/((a - c - d)*(1+a - b)*(1+a - e)) *
       Omega (a+1) b (c+1) (d+1) e:=by
 set fac:=-(c*d*(1+a - b - e))/((a - c - d)*(1+a - b)*(1+a - e))
 let U:ℕ → X:=fun k =>
   P_om a b c d e k*(a - c+(k:X))*(a - d+(k:X))/(a - c - d)
 have htel:∀ k:ℕ,T_om a b c d e k - fac*T_om (a+1) b (c+1) (d+1) e k=U k - U (k+1):=by
   intro k
   have hab:1+a - b≠0:=h1.hab.ne'
   have hae:1+a - e≠0:=h1.hae.ne'
   have hc:c≠0:=h1.hc.ne'
   have hd:d≠0:=h1.hd.ne'
   have habk:1+a - b+(k:X)≠0:=by linarith [h1.hab,cast_nonneg (α:=X) k]
   have hack:1+a - c+(k:X)≠0:=by linarith [h1.hac,cast_nonneg (α:=X) k]
   have hadk:1+a - d+(k:X)≠0:=by linarith [h1.had,cast_nonneg (α:=X) k]
   have haek:1+a - e+(k:X)≠0:=by linarith [h1.hae,cast_nonneg (α:=X) k]
   have hP_shift:P_om (a+1) b (c+1) (d+1) e k =
       P_om a b c d e k*((c+k)/c)*((d+k)/d) *
         ((1+a - b)/(1+a - b+k)) *
         ((1+a - e)/(1+a - e+k)):=by
     unfold P_om
     have hpc:poch (c+1) k=poch c k*(c+k)/c:=by
       have h1:=poch_succ c k;have h2:=poch_succ' c k;field_simp;linarith
     have hpd:poch (d+1) k=poch d k*(d+k)/d:=by
       have h1:=poch_succ d k;have h2:=poch_succ' d k;field_simp;linarith
     have hpab:poch (1+(a+1) - b) k=poch (1+a - b) k*(1+a - b+k)/(1+a - b):=by
       have h1:=poch_succ (1+a - b) k;have h2:=poch_succ' (1+a - b) k
       have h3:1+(a+1) - b=1+a - b+1:=by ring
       rw [h3];field_simp;linarith
     have hpae:poch (1+(a+1) - e) k=poch (1+a - e) k*(1+a - e+k)/(1+a - e):=by
       have h1:=poch_succ (1+a - e) k;have h2:=poch_succ' (1+a - e) k
       have h3:1+(a+1) - e=1+a - e+1:=by ring
       rw [h3];field_simp;linarith
     have hpac:1+(a+1) - (c+1)=1+a - c:=by ring
     have hpad:1+(a+1) - (d+1)=1+a - d:=by ring
     rw [hpc,hpd,hpab,hpae,hpac,hpad]
     have hp1:poch (1+a - b) k≠0:=poch_ne_zero h1.hab k
     have hp2:poch (1+a - c) k≠0:=poch_ne_zero h1.hac k
     have hp3:poch (1+a - d) k≠0:=poch_ne_zero h1.had k
     have hp4:poch (1+a - e) k≠0:=poch_ne_zero h1.hae k
     field_simp
   unfold T_om
   dsimp only [U]
   rw [hP_shift,P_om_succ]
   push_cast
   dsimp only [fac]
   field_simp
   ring
 have hU0:U 0=(a - c)*(a - d)/(a - c - d):=by
   dsimp only [U];rw [P_om_zero];simp only [Nat.cast_zero,add_zero,one_mul]
 have hUlim:Tendsto U atTop (nhds 0):=by
   have hlim:=P_om_mul_quad_tendsto_zero h1 (a - c) (a - d)
   simpa [U] using hlim.div_const (a - c - d)
 have hsum1:=(summable_T_om h1).hasSum
 have hsum2:=((summable_T_om h2).mul_left fac).hasSum
 have hdiff:=hsum1.sub hsum2
 have htel_hasSum:HasSum (fun k=>U k - U (k+1)) (U 0):=by
   rw [hasSum_iff_tendsto_nat_of_summable_norm ?_]
   · have hpart:∀ N:ℕ,(∑ k∈range N,(U k - U (k+1)))=U 0 - U N:=fun N=>by
       induction N with
       | zero=>simp
       | succ N ih=>rw [sum_range_succ,ih];ring
     simp_rw [hpart]
     simpa using tendsto_const_nhds.sub hUlim
   · have h1n:Summable (fun k=>‖T_om a b c d e k‖) :=
       (summable_T_om h1).congr (fun k=>by
         rw [norm_of_nonneg]
         unfold T_om;exact mul_nonneg (by linarith [h1.ha,cast_nonneg (α:=X) k]) (P_om_pos h1 k).le)
     have h2n:Summable (fun k=>‖fac*T_om (a+1) b (c+1) (d+1) e k‖) :=
       ((summable_T_om h2).mul_left |fac|).congr (fun k=>by
         rw [norm_mul,Real.norm_eq_abs,norm_of_nonneg]
         unfold T_om;exact mul_nonneg (by linarith [h2.ha,cast_nonneg (α:=X) k]) (P_om_pos h2 k).le)
     exact (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>norm_sub_le _ _) (h1n.add h2n)).congr
       (fun k=>by rw [htel k])
 have htel_eq:=htel_hasSum.congr_fun (fun k=>htel k)
 have heq:=hdiff.unique htel_eq
 rw [tsum_mul_left] at heq
 unfold Omega
 dsimp only [fac] at heq
 have hneg:-(c*d*(1+a - b - e))/((a - c - d)*(1+a - b)*(1+a - e)) =
     -((c*d*(1+a - b - e))/((a - c - d)*(1+a - b)*(1+a - e))):=by ring
 rw [hneg] at heq
 linarith [hU0]
noncomputable def B4_raw (x:X) (k:ℕ):X :=
 (2+3*(k:X)) +
   ((1+x+k)*(1 - x+k)*(3 - x+3*k))/(4*(1+2*k)*(2 - x+2*k)) +
   ((1+x+k)*(1 - x+k)^3)/(8*(1+2*k)*(2+x+2*k)*(2 - x+2*k))
noncomputable def B4_sym (t:X) (k:ℕ):X :=
 (2+3*(k:X)) +
   (((k:X)+1)^2 - t)*((3*(k:X)+3)*(2*(k:X)+2) - t) /
     (4*(2*(k:X)+1)*((2*(k:X)+2)^2 - t)) +
   (((k:X)+1)^2 - t)*(((k:X)+1)^2+t) /
     (8*(2*(k:X)+1)*((2*(k:X)+2)^2 - t))
lemma B4_sym_eq_avg (x:X) (k:ℕ) (hx : |x| < 1) :
   B4_sym (x^2) k=(B4_raw x k+B4_raw (-x) k)/2:=by
 unfold B4_sym B4_raw
 have h1:1+2*(k:X)≠0:=by positivity
 have hx1:-1 < x:=(abs_lt.mp hx).1
 have hx2:x < 1:=(abs_lt.mp hx).2
 have hk:(0:X) ≤ k:=cast_nonneg k
 have h2:2 - x+2*(k:X)≠0:=by linarith
 have h3:2+x+2*(k:X)≠0:=by linarith
 have h2':2 - -x+2*(k:X)≠0:=by linarith
 have h3':2+-x+2*(k:X)≠0:=by linarith
 have h4:(2*(k:X)+2)^2 - x^2=(2 - x+2*(k:X))*(2+x+2*(k:X)):=by ring
 rw [h4]
 have h1':2*(k:X)+1≠0:=by linarith
 field_simp
 ring
def evenPoch (a:X) (m:ℕ) (t:X):X :=
 ∏ j∈range m,((a+(j:X))^2 - t)
lemma evenPoch_eq_mul (a x:X) (m:ℕ) :
   evenPoch a m (x^2)=poch (a+x) m*poch (a - x) m:=by
 unfold evenPoch poch
 rw [← prod_mul_distrib]
 refine Finset.prod_congr rfl (fun j _=>by ring)
lemma evenPoch_zero (a:X) (m:ℕ):evenPoch a m 0=poch a m^2:=by
 unfold evenPoch poch
 simp only [sub_zero]
 rw [Finset.prod_pow]
lemma evenPoch_pos {a t:X} (ha:0 < a) (ht:t < a^2) (m:ℕ) :
   0 < evenPoch a m t:=by
 unfold evenPoch
 refine Finset.prod_pos (fun j _=>?_)
 have hj:(0:X) ≤ j:=cast_nonneg j
 nlinarith
lemma hasDerivAt_evenPoch (a:X) (m:ℕ) (t:X) (hpos:∀ j < m,(a+(j:X))^2 - t≠0) :
   HasDerivAt (evenPoch a m)
     (-evenPoch a m t*∑ j∈range m,1/((a+(j:X))^2 - t)) t:=by
 induction m with
 | zero =>
   simp [evenPoch]
   exact hasDerivAt_const t (1:X)
 | succ m ih =>
   have hprev:∀ j < m,(a+(j:X))^2 - t≠0:=fun j hj=>hpos j (Nat.lt_succ_of_lt hj)
   have hcur:(a+(m:X))^2 - t≠0:=hpos m (Nat.lt_succ_self m)
   have h1:=ih hprev
   have h2:HasDerivAt (fun s=>(a+(m:X))^2 - s) (-1) t :=
     hasDerivAt_const_sub_id ((a+(m:X))^2) t
   have hprod:=h1.mul h2
   have hfn:evenPoch a (m+1)=(evenPoch a m*fun s=>(a+(m:X))^2 - s):=by
     ext s;simp [evenPoch,Finset.prod_range_succ]
   rw [hfn]
   refine hprod.congr_deriv ?_
   rw [sum_range_succ,Pi.mul_apply]
   field_simp
   ring
lemma hasDerivAt_evenPoch_zero {a:X} (ha:0 < a) (m:ℕ) :
   HasDerivAt (evenPoch a m)
     (-(poch a m^2)*∑ j∈range m,1/(a+(j:X))^2) 0:=by
 have h:=hasDerivAt_evenPoch a m 0 (fun j _=>by
   have hpos:0 < a+(j:X):=by linarith [cast_nonneg (α:=X) j]
   have:(a+(j:X))^2 - 0=(a+(j:X))^2:=by ring
   rw [this];exact (pow_pos hpos 2).ne')
 simpa [evenPoch_zero] using h
noncomputable def L4_raw (x:X) (k:ℕ):X :=
 (-1/64:X)^k *
   (poch (1+x) k^3*poch (1 - x) k^3*poch 1 k) /
   (poch (2+x) (2*k)*poch (2 - x) (2*k)*poch (1/2) k*poch (3/2) k^2) *
   B4_raw x k
noncomputable def L4_sym (t:X) (k:ℕ):X :=
 (-1/64:X)^k *
   (evenPoch 1 k t^3*poch 1 k) /
   (evenPoch 2 (2*k) t*poch (1/2) k*poch (3/2) k^2) *
   B4_sym t k
lemma L4_sym_eq_avg (x:X) (k:ℕ) (hx : |x| < 1) :
   L4_sym (x^2) k=(L4_raw x k+L4_raw (-x) k)/2:=by
 unfold L4_sym L4_raw
 rw [B4_sym_eq_avg x k hx,evenPoch_eq_mul,evenPoch_eq_mul]
 have h1:(1+-x)=1 - x:=by ring
 have h2:(1 - -x)=1+x:=by ring
 have h3:(2+-x)=2 - x:=by ring
 have h4:(2 - -x)=2+x:=by ring
 rw [h1,h2,h3,h4]
 ring
lemma wei_eq38_step (x:X) (hx : |x| < 1/2) (m:ℕ) :
   let a:=(2:X)+3*m
   let b:=1+x+m
   let c:=1 - x+m
   let d:=(1:X)+m
   let e:=(1:X)+m
   Omega a b c d e =
     B4_raw x m +
     (-((1+x+m)^3*(1 - x+m)^3*(1+m)) /
       (64*(2+x+2*m)*(3+x+2*m)*(2 - x+2*m)*(3 - x+2*m) *
         (1/2+m)*(3/2+m)^2)) *
       Omega (a+3) (b+1) (c+1) (d+1) (e+1):=by
 intro a b c d e
 have hx1:-(1/2) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/2:=(abs_lt.mp hx).2
 have hm:(0:X) ≤ m:=cast_nonneg m
 have hv0:ValidOm a b c d e :=
   ⟨by dsimp [a];linarith,by dsimp [b];linarith,by dsimp [c];linarith,
    by dsimp [d];linarith,by dsimp [e];linarith,
    by dsimp [a,b];linarith,by dsimp [a,c];linarith,
    by dsimp [a,d];linarith,by dsimp [a,e];linarith,
    by dsimp [a,b,c,d,e];linarith⟩
 have hv1:ValidOm (a+1) b c d (e+1) :=
   ⟨by dsimp [a];linarith,by dsimp [b];linarith,by dsimp [c];linarith,
    by dsimp [d];linarith,by dsimp [e];linarith,
    by dsimp [a,b];linarith,by dsimp [a,c];linarith,
    by dsimp [a,d];linarith,by dsimp [a,e];linarith,
    by dsimp [a,b,c,d,e];linarith⟩
 have hv2:ValidOm (a+2) b (c+1) (d+1) (e+1) :=
   ⟨by dsimp [a];linarith,by dsimp [b];linarith,by dsimp [c];linarith,
    by dsimp [d];linarith,by dsimp [e];linarith,
    by dsimp [a,b];linarith,by dsimp [a,c];linarith,
    by dsimp [a,d];linarith,by dsimp [a,e];linarith,
    by dsimp [a,b,c,d,e];linarith⟩
 have hv2':ValidOm (a+2) (c+1) (d+1) (e+1) b :=
   ⟨hv2.ha,hv2.hc,hv2.hd,hv2.he,hv2.hb,hv2.hac,hv2.had,hv2.hae,hv2.hab,by linarith [hv2.hdelta]⟩
 have hv3':ValidOm (a+3) (c+1) (d+1) (e+1) (b+1) :=
   ⟨by dsimp [a];linarith,by dsimp [c];linarith,by dsimp [d];linarith,
    by dsimp [e];linarith,by dsimp [b];linarith,
    by dsimp [a,c];linarith,by dsimp [a,d];linarith,
    by dsimp [a,e];linarith,by dsimp [a,b];linarith,
    by dsimp [a,b,c,d,e];linarith⟩
 have hS1:=omega_step_S hv0 hv1
 have hL2:=omega_step_L2 hv1 (by simpa [add_assoc,show (1:X)+1=2 by norm_num] using hv2)
   (by dsimp [a,c,d];linarith)
 have hS2:=omega_step_S hv2' (by simpa [add_assoc,show (2:X)+1=3 by norm_num] using hv3')
 have hperm1:Omega (a+2) b (c+1) (d+1) (e+1)=Omega (a+2) (c+1) (d+1) (e+1) b:=by
   rw [Omega_perm_bc,Omega_perm_cd,Omega_perm_de]
 have hperm2:Omega (a+3) (c+1) (d+1) (e+1) (b+1)=Omega (a+3) (b+1) (c+1) (d+1) (e+1):=by
   rw [← Omega_perm_de,← Omega_perm_cd,← Omega_perm_bc]
 rw [hS1,hL2]
 have ha2:a+1+1=a+2:=by ring
 rw [ha2,hperm1,hS2]
 have ha3:a+2+1=a+3:=by ring
 rw [ha3,hperm2]
 unfold B4_raw
 dsimp only [a,b,c,d,e]
 set M:X:=(m:X)
 have hd11:1+2*M≠0:=by linarith
 have hd12:2 - x+2*M≠0:=by linarith
 have hd13:2+x+2*M≠0:=by linarith
 have hd14:3 - x+2*M≠0:=by linarith
 have hd15:3+x+2*M≠0:=by linarith
 have hd16:1/2+M≠0:=by linarith
 have hd17:3/2+M≠0:=by linarith
 have hd18:1+M≠0:=by linarith
 have hd19:1+x+M≠0:=by linarith
 have hd20:2+2*M≠0:=by linarith
 have hd21:3+2*M≠0:=by linarith
 have hr1:1+2*(2+3*M) - (1+x+M) - (1 - x+M) - (1+M) - (1+M)=1+2*M:=by ring
 have hr2:1+(2+3*M) - (1+x+M)=2 - x+2*M:=by ring
 have hr3:1+(2+3*M) - (1 - x+M)=2+x+2*M:=by ring
 have hr4:1+(2+3*M) - (1+M)=2+2*M:=by ring
 have hr5:2+3*M+1 - (1 - x+M) - (1+M)=1+x+M:=by ring
 have hr6:1+(2+3*M+1) - (1+x+M)=3 - x+2*M:=by ring
 have hr7:1+(2+3*M+1) - (1+M+1)=2+2*M:=by ring
 have hr8:1+2*(2+3*M+2) - (1 - x+M+1) - (1+M+1) - (1+M+1) - (1+x+M)=2+2*M:=by ring
 have hr9:1+(2+3*M+2) - (1 - x+M+1)=3+x+2*M:=by ring
 have hr10:1+(2+3*M+2) - (1+M+1)=3+2*M:=by ring
 rw [hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8,hr9,hr10]
 have hpart1 :
     (1+2*(2+3*M) - (1+x+M) - (1 - x+M) - (1+M))*(2+3*M - (1+M))/(1+2*M) +
       (1+M)*(1+(2+3*M) - (1+x+M) - (1 - x+M)) *
         (1+(2+3*M) - (1+x+M) - (1+M)) *
         (1+(2+3*M) - (1 - x+M) - (1+M)) /
         ((2 - x+2*M)*(2+x+2*M)*(2+2*M)*(1+2*M)) *
         ((2+3*M+1 - (1 - x+M))*(2+3*M+1 - (1+M))/(1+x+M) -
           (1 - x+M)*(1+M)*(1+(2+3*M+1) - (1+x+M) - (1+M+1)) /
             ((1+x+M)*(3 - x+2*M)*(2+2*M)) *
             ((1+2*(2+3*M+2) - (1 - x+M+1) - (1+M+1) - (1+M+1)) *
               (2+3*M+2 - (1+x+M))/(2+2*M))) =
     (2+3*M) +
       (1+x+M)*(1 - x+M)*(3 - x+3*M)/(4*(1+2*M)*(2 - x+2*M)) +
       (1+x+M)*(1 - x+M)^3/(8*(1+2*M)*(2+x+2*M)*(2 - x+2*M)):=by
   field_simp
   ring
 have hpart2 :
     (1+M)*(1+(2+3*M) - (1+x+M) - (1 - x+M)) *
         (1+(2+3*M) - (1+x+M) - (1+M)) *
         (1+(2+3*M) - (1 - x+M) - (1+M)) /
         ((2 - x+2*M)*(2+x+2*M)*(2+2*M)*(1+2*M)) *
       (-((1 - x+M)*(1+M)*(1+(2+3*M+1) - (1+x+M) - (1+M+1)) /
           ((1+x+M)*(3 - x+2*M)*(2+2*M))) *
         ((1+x+M)*(1+(2+3*M+2) - (1 - x+M+1) - (1+M+1)) *
           (1+(2+3*M+2) - (1 - x+M+1) - (1+M+1)) *
           (1+(2+3*M+2) - (1+M+1) - (1+M+1)) /
           ((3+x+2*M)*(3+2*M)*(3+2*M)*(2+2*M)))) =
     -((1+x+M)^3*(1 - x+M)^3*(1+M)) /
       (64*(2+x+2*M)*(3+x+2*M)*(2 - x+2*M)*(3 - x+2*M) *
         (1/2+M)*(3/2+M)^2):=by
   field_simp
   ring
 linear_combination hpart1+Omega (2+3*M+3) (1+x+M+1) (1 - x+M+1) (1+M+1) (1+M+1)*hpart2
lemma Omega4_bound (x:X) (hx : |x| < 1/2) (m:ℕ) :
   0 ≤ Omega (2+3*m) (1+x+m) (1 - x+m) (1+m) (1+m) ∧
   Omega (2+3*m) (1+x+m) (1 - x+m) (1+m) (1+m)≤12*((m:X)+1):=by
 have hx1:-(1/2) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/2:=(abs_lt.mp hx).2
 have hm:(0:X) ≤ m:=cast_nonneg m
 set a:=(2:X)+3*m
 set b:=1+x+m
 set c:=1 - x+m
 set d:=(1:X)+m
 have hv:ValidOm a b c d d :=
   ⟨by dsimp [a];linarith,by dsimp [b];linarith,by dsimp [c];linarith,
    by dsimp [d];linarith,by dsimp [d];linarith,
    by dsimp [a,b];linarith,by dsimp [a,c];linarith,
    by dsimp [a,d];linarith,by dsimp [a,d];linarith,
    by dsimp [a,b,c,d];linarith⟩
 have hP_le:∀ k:ℕ,P_om a b c d d k≤1/((k:X)+1)^3:=by
   intro k
   induction k with
   | zero=>simp [P_om_zero]
   | succ k ih =>
     rw [P_om_succ]
     have h1:(b+k)*(c+k)≤(d+k)^2:=by
       dsimp [b,c,d];nlinarith [sq_nonneg x]
     have h2:(1+a - b+k)*(1+a - c+k)≥(1+a - d+k)^2 - 1/4:=by
       dsimp [a,b,c,d];nlinarith [sq_nonneg x]
     have hden_pos:0 < (1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - d+k):=by
       have:=hv.hab;have:=hv.hac;have:=hv.had;positivity
     have hk:(0:X) ≤ k:=cast_nonneg k
     have hrat:(b+k)*(c+k)*(d+k)*(d+k) /
         ((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - d+k)) ≤
         ((k:X)+1)^3/((k:X)+2)^3:=by
       rw [div_le_div_iff₀ hden_pos (by positivity)]
       have hdm:d+k=1+m+k:=rfl
       have hdm2:1+a - d+k=2+2*m+k:=by dsimp [a,d];ring
       have hnum:(b+k)*(c+k)*(d+k)*(d+k)≤(1+m+k)^4:=by
         have:0≤(d+k)^2:=sq_nonneg _
         nlinarith [h1,hdm]
       have hden:((2+2*m+k)^2 - 1/4)*(2+2*m+k)^2 ≤
           (1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - d+k):=by
         have:0≤(1+a - d+k)^2:=sq_nonneg _
         nlinarith [h2,hdm2]
       have hcore:(1+(m:X)+(k:X))^4*((k:X)+2)^3 ≤
           ((2+2*(m:X)+(k:X))^2 - 1/4)*(2+2*(m:X)+(k:X))^2*((k:X)+1)^3:=by
         have hlin:(1+(m:X)+k)*(k+2)≤(2+2*m+k)*(k+1):=by nlinarith
         have hpow4:((1+(m:X)+k)*(k+2))^4≤((2+2*m+k)*(k+1))^4 :=
           pow_le_pow_left₀ (by positivity) hlin 4
         have h4k2:(k+2:X)^2≤(2+2*(m:X)+k)^2 :=
           pow_le_pow_left₀ (by positivity) (by linarith) 2
         have hfrac:(4*((k:X)+2)^2 - 1)*(2+2*(m:X)+k)^2 ≤
             4*((k:X)+2)^2*((2+2*(m:X)+k)^2 - 1/4):=by nlinarith
         have hstep1:(4*((k:X)+2)^2 - 1)*((1+(m:X)+k)^4*((k:X)+2)^4) ≤
             4*((k:X)+2)^2*(((2+2*(m:X)+k)^2 - 1/4)*(2+2*m+k)^2*((k:X)+1)^4):=by
           have h1:(4*((k:X)+2)^2 - 1)*((1+(m:X)+k)^4*((k:X)+2)^4) ≤
               (4*((k:X)+2)^2 - 1)*((2+2*(m:X)+k)^4*((k:X)+1)^4):=by
             have hnn:0≤4*((k:X)+2)^2 - 1:=by nlinarith
             have hpow4':(1+(m:X)+k)^4*((k:X)+2)^4 ≤
                 (2+2*(m:X)+k)^4*((k:X)+1)^4:=by
               simpa [mul_pow] using hpow4
             exact mul_le_mul_of_nonneg_left hpow4' hnn
           have h2:(4*((k:X)+2)^2 - 1)*((2+2*(m:X)+k)^4*((k:X)+1)^4) ≤
               4*((k:X)+2)^2*(((2+2*(m:X)+k)^2 - 1/4)*(2+2*m+k)^2*((k:X)+1)^4):=by
             have hnn:0≤(2+2*(m:X)+k)^2*((k:X)+1)^4:=by positivity
             calc (4*((k:X)+2)^2 - 1)*((2+2*(m:X)+k)^4*((k:X)+1)^4)
                 = ((4*((k:X)+2)^2 - 1)*(2+2*(m:X)+k)^2) *
                     ((2+2*(m:X)+k)^2*((k:X)+1)^4):=by ring
               _≤(4*((k:X)+2)^2*((2+2*(m:X)+k)^2 - 1/4)) *
                     ((2+2*(m:X)+k)^2*((k:X)+1)^4) :=
                     mul_le_mul_of_nonneg_right hfrac hnn
               _ = 4*((k:X)+2)^2*(((2+2*(m:X)+k)^2 - 1/4) *
                     (2+2*m+k)^2*((k:X)+1)^4):=by ring
           exact le_trans h1 h2
         have hpos_fac:0 < 4*((k:X)+2)^2*((k:X)+1):=by positivity
         have hcmp:4*((k:X)+2)^2*((k:X)+1)≤(4*((k:X)+2)^2 - 1)*((k:X)+2):=by
           have hid:(4*((k:X)+2)^2 - 1)*((k:X)+2) - 4*((k:X)+2)^2*((k:X)+1) =
               4*(k:X)^2+15*(k:X)+14:=by ring
           have hnn:0≤4*(k:X)^2+15*(k:X)+14:=by positivity
           linarith
         have hmul:4*((k:X)+2)^2*((k:X)+1)*((1+(m:X)+k)^4*((k:X)+2)^3) ≤
             4*((k:X)+2)^2*((k:X)+1)*(((2+2*(m:X)+k)^2 - 1/4)*(2+2*m+k)^2*((k:X)+1)^3):=by
           have hnn:0≤(1+(m:X)+k)^4*((k:X)+2)^3:=by positivity
           calc 4*((k:X)+2)^2*((k:X)+1)*((1+(m:X)+k)^4*((k:X)+2)^3)
               ≤ (4*((k:X)+2)^2 - 1)*((k:X)+2)*((1+(m:X)+k)^4*((k:X)+2)^3) :=
                 mul_le_mul_of_nonneg_right hcmp hnn
             _ = (4*((k:X)+2)^2 - 1)*((1+(m:X)+k)^4*((k:X)+2)^4):=by ring
             _≤4*((k:X)+2)^2*(((2+2*(m:X)+k)^2 - 1/4)*(2+2*m+k)^2*((k:X)+1)^4):=hstep1
             _ = 4*((k:X)+2)^2*((k:X)+1)*(((2+2*(m:X)+k)^2 - 1/4)*(2+2*m+k)^2*((k:X)+1)^3):=by ring
         exact le_of_mul_le_mul_left hmul hpos_fac
       calc (b+k)*(c+k)*(d+k)*(d+k)*((k:X)+2)^3
           ≤ (1+m+k)^4*((k:X)+2)^3:=mul_le_mul_of_nonneg_right hnum (by positivity)
         _≤((2+2*m+k)^2 - 1/4)*(2+2*m+k)^2*((k:X)+1)^3:=hcore
         _≤(1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - d+k)*((k:X)+1)^3 :=
             mul_le_mul_of_nonneg_right hden (by positivity)
         _ = ((k:X)+1)^3*((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - d+k)):=by ring
     calc P_om a b c d d k*((b+k)*(c+k)*(d+k)*(d+k)) /
           ((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - d+k))
         = P_om a b c d d k*(((b+k)*(c+k)*(d+k)*(d+k)) /
           ((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - d+k))):=by ring
       _≤(1/((k:X)+1)^3)*(((k:X)+1)^3/((k:X)+2)^3) :=
           mul_le_mul ih hrat (div_nonneg (by
             have:=hv.hb;have:=hv.hc;have:=hv.hd;positivity) hden_pos.le) (by positivity)
       _ = 1/(((k+1:ℕ):X)+1)^3:=by
           push_cast
           have:((k:X)+1)^3≠0:=by positivity
           field_simp
           ring
 constructor
 · exact tsum_nonneg (fun k=>by
     unfold T_om;exact mul_nonneg (by dsimp [a];linarith [cast_nonneg (α:=X) k]) (P_om_pos hv k).le)
 · have hbound:∀ k:ℕ,T_om a b c d d k≤3*((m:X)+1)*(1/((k:X)+1)^2):=by
     intro k
     unfold T_om
     have hlin:a+2*(k:X)≤3*((m:X)+1)*((k:X)+1):=by
       dsimp [a];nlinarith [cast_nonneg (α:=X) k]
     calc (a+2*(k:X))*P_om a b c d d k
         ≤ (3*((m:X)+1)*((k:X)+1))*(1/((k:X)+1)^3) :=
           mul_le_mul hlin (hP_le k) (P_om_pos hv k).le (by positivity)
       _ = 3*((m:X)+1)*(1/((k:X)+1)^2):=by
           have:(k:X)+1≠0:=by positivity
           field_simp
   have hsum_sq:Summable (fun k:ℕ=>1/((k:X)+1)^2) :=
     summable_inv_nat_add_one_pow (by norm_num)
   have htsum_le:=(summable_T_om hv).tsum_le_tsum hbound (hsum_sq.mul_left _)
   rw [tsum_mul_left] at htsum_le
   have h2:(∑' k:ℕ,1/((k:X)+1)^2)≤2:=tsum_inv_nat_add_one_sq_le_two
   unfold Omega
   have h12:3*((m:X)+1)*2≤12*((m:X)+1):=by linarith
   have hmul:3*((m:X)+1)*(∑' k:ℕ,1/((k:X)+1)^2)≤3*((m:X)+1)*2 :=
     mul_le_mul_of_nonneg_left h2 (by positivity)
   linarith
noncomputable def M4 (x:X) (m:ℕ):X :=
 (-1/64:X)^m *
   (poch (1+x) m^3*poch (1 - x) m^3*poch 1 m) /
   (poch (2+x) (2*m)*poch (2 - x) (2*m)*poch (1/2) m*poch (3/2) m^2)
lemma M4_zero (x:X):M4 x 0=1:=by simp [M4,poch_zero]
lemma M4_succ (x:X) (m:ℕ) :
   M4 x (m+1) =
     M4 x m *
       (-((1+x+m)^3*(1 - x+m)^3*(1+m)) /
         (64*(2+x+2*m)*(3+x+2*m)*(2 - x+2*m)*(3 - x+2*m) *
           (1/2+m)*(3/2+m)^2)):=by
 unfold M4
 rw [show 2*(m+1)=2*m+1+1 by omega]
 simp only [pow_succ,poch_succ,div_eq_mul_inv,mul_inv]
 push_cast
 ring
lemma M4_abs_le (x:X) (hx : |x| < 1/2) (m:ℕ) :
   |M4 x m| ≤ (1/4:X)^m:=by
 have hx1:-(1/2) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/2:=(abs_lt.mp hx).2
 induction m with
 | zero=>simp [M4_zero]
 | succ m ih =>
   rw [M4_succ,abs_mul,pow_succ (1/4:X) m]
   refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg (by norm_num:(0:X)≤1/4) m)
   have hm:(0:X) ≤ m:=cast_nonneg m
   have hnum_pos:0 < (1+x+m)^3*(1 - x+m)^3*(1+m):=by
     have h1:0 < 1+x+m:=by linarith
     have h2:0 < 1 - x+m:=by linarith
     positivity
   have hden_pos:0 < 64*(2+x+2*m)*(3+x+2*m)*(2 - x+2*m)*(3 - x+2*m) *
       (1/2+m)*(3/2+m)^2:=by
     have h1:0 < 2+x+2*m:=by linarith
     have h2:0 < 3+x+2*m:=by linarith
     have h3:0 < 2 - x+2*m:=by linarith
     have h4:0 < 3 - x+2*m:=by linarith
     positivity
   rw [abs_div,abs_neg,abs_of_pos hnum_pos,abs_of_pos hden_pos,div_le_iff₀ hden_pos]
   have h1:(1+x+m)*(1 - x+m)≤(1+m)^2:=by nlinarith [sq_nonneg x]
   have h1p:((1+x+m)*(1 - x+m))^3≤((1+m)^2)^3:=by
     have ha:0 < 1+x+(m:X):=by linarith
     have hb:0 < 1 - x+(m:X):=by linarith
     exact pow_le_pow_left₀ (by positivity) h1 3
   have h2:3*(1+m)^2≤(2+x+2*m)*(2 - x+2*m):=by nlinarith [sq_nonneg x]
   have h3:4*(1+m)^2≤(3+x+2*m)*(3 - x+2*m):=by nlinarith [sq_nonneg x]
   have h4:(1+(m:X))^3≤4*(1/2+(m:X))*(3/2+(m:X))^2:=by
     have hid:4*(1/2+(m:X))*(3/2+(m:X))^2 - (1+(m:X))^3 =
         3*(m:X)^3+11*(m:X)^2+12*(m:X)+7/2:=by ring
     have hnn:0≤3*(m:X)^3+11*(m:X)^2+12*(m:X)+7/2:=by positivity
     linarith
   have h5:(1+(m:X))^7≤4*(1/2+(m:X))*(3/2+(m:X))^2 *
       ((2+x+2*(m:X))*(2 - x+2*(m:X)))*((3+x+2*(m:X))*(3 - x+2*(m:X)))/12:=by
     have ha:12*(1+(m:X))^4≤((2+x+2*(m:X))*(2 - x+2*(m:X))) *
         ((3+x+2*(m:X))*(3 - x+2*(m:X))):=by
       calc 12*(1+(m:X))^4=(3*(1+(m:X))^2)*(4*(1+(m:X))^2):=by ring
         _≤((2+x+2*(m:X))*(2 - x+2*(m:X))) *
               ((3+x+2*(m:X))*(3 - x+2*(m:X))) :=
             mul_le_mul h2 h3 (by positivity) (by
               have:0 < 2+x+2*(m:X):=by linarith
               have:0 < 2 - x+2*(m:X):=by linarith
               positivity)
     have hb:0≤4*(1/2+(m:X))*(3/2+(m:X))^2:=by positivity
     have hc:12*(1+(m:X))^7≤(4*(1/2+(m:X))*(3/2+(m:X))^2) *
         (((2+x+2*(m:X))*(2 - x+2*(m:X)))*((3+x+2*(m:X))*(3 - x+2*(m:X)))):=by
       calc 12*(1+(m:X))^7=(1+(m:X))^3*(12*(1+(m:X))^4):=by ring
         _≤(4*(1/2+(m:X))*(3/2+(m:X))^2) *
             (((2+x+2*(m:X))*(2 - x+2*(m:X)))*((3+x+2*(m:X))*(3 - x+2*(m:X)))) :=
           mul_le_mul h4 ha (by positivity) hb
     linarith
   have hnum_le:(1+x+m)^3*(1 - x+m)^3*(1+m)≤(1+m)^7:=by
     have:(1+x+m)^3*(1 - x+m)^3=((1+x+m)*(1 - x+m))^3:=by ring
     rw [this]
     nlinarith [h1p]
   calc (1+x+m)^3*(1 - x+m)^3*(1+m)
       ≤ (1+m)^7:=hnum_le
     _≤4*(1/2+m)*(3/2+m)^2 *
         ((2+x+2*m)*(2 - x+2*m))*((3+x+2*m)*(3 - x+2*m))/12:=h5
     _≤(1/4)*(64*(2+x+2*m)*(3+x+2*m)*(2 - x+2*m)*(3 - x+2*m) *
         (1/2+m)*(3/2+m)^2):=by
         have:0≤(1/2+m)*(3/2+m)^2 *
             ((2+x+2*m)*(2 - x+2*m))*((3+x+2*m)*(3 - x+2*m)):=by
           have:=(by linarith:0 < 2+x+2*m)
           have:=(by linarith:0 < 2 - x+2*m)
           have:=(by linarith:0 < 3+x+2*m)
           have:=(by linarith:0 < 3 - x+2*m)
           positivity
         linarith
lemma wei_eq38 (x:X) (hx : |x| < 1/2) :
   HasSum (L4_raw x) (Omega 2 (1+x) (1 - x) 1 1):=by
 have hpart:∀ N:ℕ,
     Omega 2 (1+x) (1 - x) 1 1 =
       (∑ m∈range N,L4_raw x m) +
       M4 x N*Omega (2+3*N) (1+x+N) (1 - x+N) (1+N) (1+N):=by
   intro N
   induction N with
   | zero=>simp [M4_zero]
   | succ N ih =>
     rw [sum_range_succ,ih]
     have hstep:=wei_eq38_step x hx N
     dsimp only at hstep
     have hL:L4_raw x N=M4 x N*B4_raw x N:=rfl
     rw [hstep,mul_add,← hL,← mul_assoc,← M4_succ]
     have h1:(2:X)+3*(N:X)+3=2+3*((N+1:ℕ):X):=by push_cast;ring
     have h2:1+x+(N:X)+1=1+x+((N+1:ℕ):X):=by push_cast;ring
     have h3:1 - x+(N:X)+1=1 - x+((N+1:ℕ):X):=by push_cast;ring
     have h4:(1:X)+(N:X)+1=1+((N+1:ℕ):X):=by push_cast;ring
     rw [h1,h2,h3,h4]
     ring
 have hB_le:∀ m:ℕ,|B4_raw x m| ≤ 10*((m:X)+1):=by
   intro m
   have hx1:-(1/2) < x:=(abs_lt.mp hx).1
   have hx2:x < 1/2:=(abs_lt.mp hx).2
   have hm:(0:X) ≤ m:=cast_nonneg m
   unfold B4_raw
   have ht1:0≤(1+x+m)*(1 - x+m)*(3 - x+3*m)/(4*(1+2*m)*(2 - x+2*m)):=by
     have:0 < 1+x+m:=by linarith
     have:0 < 1 - x+m:=by linarith
     have:0 < 3 - x+3*m:=by linarith
     have:0 < 2 - x+2*m:=by linarith
     positivity
   have ht2:0≤(1+x+m)*(1 - x+m)^3/(8*(1+2*m)*(2+x+2*m)*(2 - x+2*m)):=by
     have:0 < 1+x+m:=by linarith
     have:0 < 1 - x+m:=by linarith
     have:0 < 2+x+2*m:=by linarith
     have:0 < 2 - x+2*m:=by linarith
     positivity
   rw [abs_of_nonneg (by linarith)]
   have hb1:(1+x+m)*(1 - x+m)*(3 - x+3*m)/(4*(1+2*m)*(2 - x+2*m)) ≤
       3*((m:X)+1):=by
     have h2x:0 < 2 - x+2*(m:X):=by linarith
     rw [div_le_iff₀ (by positivity)]
     have h1:(1+x+(m:X))*(1 - x+m)≤((m:X)+1)^2:=by nlinarith [sq_nonneg x]
     have h2:3 - x+3*(m:X)≤4*((m:X)+1):=by linarith
     have h3:(1+2*(m:X))*(2 - x+2*m)≥((m:X)+1)^2:=by nlinarith
     calc (1+x+(m:X))*(1 - x+m)*(3 - x+3*m)
         ≤ ((m:X)+1)^2*(4*((m:X)+1)):=mul_le_mul h1 h2 (by linarith) (by positivity)
       _ = 4*((m:X)+1)*((m:X)+1)^2:=by ring
       _≤3*((m:X)+1)*(4*((1+2*(m:X))*(2 - x+2*m))):=by nlinarith
       _ = 3*((m:X)+1)*(4*(1+2*(m:X))*(2 - x+2*m)):=by ring
   have hb2:(1+x+m)*(1 - x+m)^3/(8*(1+2*m)*(2+x+2*m)*(2 - x+2*m)) ≤
       3*((m:X)+1):=by
     have h2xp:0 < 2+x+2*(m:X):=by linarith
     have h2xm:0 < 2 - x+2*(m:X):=by linarith
     rw [div_le_iff₀ (by positivity)]
     have h1:(1+x+(m:X))*(1 - x+m)≤((m:X)+1)^2:=by nlinarith [sq_nonneg x]
     have h2:(1 - x+(m:X))^2≤(2*((m:X)+1))^2:=by nlinarith
     have h3:(2+x+2*(m:X))*(2 - x+2*m)≥3*((m:X)+1)^2:=by nlinarith
     have h4:(1+2*(m:X))≥((m:X)+1):=by linarith
     calc (1+x+(m:X))*(1 - x+m)^3
         = ((1+x+(m:X))*(1 - x+m))*(1 - x+m)^2:=by ring
       _≤((m:X)+1)^2*(2*((m:X)+1))^2:=mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
       _ = 4*((m:X)+1)*((m:X)+1)*((m:X)+1)^2:=by ring
       _≤3*((m:X)+1)*(8*(1+2*(m:X))*(2+x+2*m)*(2 - x+2*m)):=by
           have:(1+2*(m:X))*((2+x+2*m)*(2 - x+2*m)) ≥
               ((m:X)+1)*(3*((m:X)+1)^2) :=
             mul_le_mul h4 h3 (by positivity) (by positivity)
           nlinarith
   linarith
 have hgeom:Summable (fun m:ℕ=>10*((m:X)+1)*(1/4:X)^m):=by
   have h1:=summable_geometric_of_lt_one (by norm_num:(0:X)≤1/2) (by norm_num:(1/2:X) < 1)
   refine Summable.of_nonneg_of_le (fun m=>by positivity) (fun m=>?_) (h1.mul_left 20)
   have h2m:(m:X)+1≤2*(2:X)^m:=by
     have:m+1≤2*2^m:=by
       induction m with
       | zero=>omega
       | succ m ih=>rw [pow_succ];omega
     exact_mod_cast this
   have h4:(1/4:X)^m=(1/2:X)^m/(2:X)^m:=by
     rw [← div_pow];norm_num
   rw [h4]
   have h2pos:(0:X) < (2:X)^m:=by positivity
   rw [mul_div_assoc',div_le_iff₀ h2pos]
   nlinarith [pow_nonneg (show (0:X)≤1/2 by norm_num) m]
 have hnorm_sum:Summable (fun m=>‖L4_raw x m‖):=by
   refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>?_) hgeom
   show |M4 x m*B4_raw x m| ≤ _
   rw [abs_mul]
   calc |M4 x m| * |B4_raw x m|
       ≤ (1/4:X)^m*(10*((m:X)+1)) :=
         mul_le_mul (M4_abs_le x hx m) (hB_le m) (abs_nonneg _) (by positivity)
     _ = 10*((m:X)+1)*(1/4:X)^m:=by ring
 rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum]
 have hrem:Tendsto (fun N:ℕ=>M4 x N*Omega (2+3*N) (1+x+N) (1 - x+N) (1+N) (1+N))
     atTop (nhds 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   refine squeeze_zero (g:=fun N:ℕ=>12*((N:X)+1)*(1/4:X)^N)
     (fun _=>norm_nonneg _) (fun N=>?_) ?_
   · show |M4 x N*Omega (2+3*N) (1+x+N) (1 - x+N) (1+N) (1+N)| ≤
       12*((N:X)+1)*(1/4:X)^N
     rw [abs_mul,abs_of_nonneg (Omega4_bound x hx N).1]
     calc |M4 x N| * Omega (2+3*N) (1+x+N) (1 - x+N) (1+N) (1+N)
         ≤ (1/4:X)^N*(12*((N:X)+1)) :=
           mul_le_mul (M4_abs_le x hx N) (Omega4_bound x hx N).2 (Omega4_bound x hx N).1 (by positivity)
       _ = 12*((N:X)+1)*(1/4:X)^N:=by ring
   · have h1:=(hgeom.mul_left (12/10:X)).tendsto_atTop_zero
     refine h1.congr (fun N=>by ring)
 have hsub:(fun N:ℕ=>∑ m∈range N,L4_raw x m) =
     (fun N:ℕ=>Omega 2 (1+x) (1 - x) 1 1 -
       M4 x N*Omega (2+3*N) (1+x+N) (1 - x+N) (1+N) (1+N)):=by
   ext N;linarith [hpart N]
 rw [hsub]
 simpa using tendsto_const_nhds.sub hrem
lemma Omega4_rhs (x:X) (hx : |x| < 1/2) :
   Omega 2 (1+x) (1 - x) 1 1 =
     2*(1 - x^2)*∑' k:ℕ,1/(((k:X)+1)*(((k:X)+1)^2 - x^2)):=by
 rw [← tsum_mul_left]
 unfold Omega T_om P_om
 congr 1;ext k
 have hx1:-(1/2) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/2:=(abs_lt.mp hx).2
 have h1:poch (1+x) k/poch (2+x) k=(1+x)/(1+x+k):=by
   have hsucc:=poch_succ (1+x) k
   have hsucc':=poch_succ' (1+x) k
   have hp:poch (2+x) k≠0:=poch_ne_zero (by linarith) k
   have h2:(1+x)+1=2+x:=by ring
   rw [h2] at hsucc'
   have hne:1+x+(k:X)≠0:=by linarith [cast_nonneg (α:=X) k]
   field_simp;linarith
 have h2:poch (1 - x) k/poch (2 - x) k=(1 - x)/(1 - x+k):=by
   have hsucc:=poch_succ (1 - x) k
   have hsucc':=poch_succ' (1 - x) k
   have hp:poch (2 - x) k≠0:=poch_ne_zero (by linarith) k
   have h2':(1 - x)+1=2 - x:=by ring
   rw [h2'] at hsucc'
   have hne:1 - x+(k:X)≠0:=by linarith [cast_nonneg (α:=X) k]
   field_simp;linarith
 have h3:poch 1 k/poch 2 k=1/((k:X)+1):=by
   have hsucc:=poch_succ (1:X) k
   have hsucc':=poch_succ' (1:X) k
   have hp:poch (2:X) k≠0:=poch_ne_zero (by norm_num) k
   have h2':(1:X)+1=2:=by norm_num
   rw [h2'] at hsucc'
   have hne:(k:X)+1≠0:=by positivity
   field_simp;linarith
 have hs1:(1:X)+2 - (1+x)=2 - x:=by ring
 have hs2:(1:X)+2 - (1 - x)=2+x:=by ring
 have hs3:(1:X)+2 - 1=2:=by ring
 rw [hs1,hs2,hs3]
 have hrewrite :
     (2+2*(k:X))*(poch (1+x) k*poch (1 - x) k*poch 1 k*poch 1 k /
       (poch (2 - x) k*poch (2+x) k*poch 2 k*poch 2 k)) =
     (2+2*(k:X))*((poch (1+x) k/poch (2+x) k)*(poch (1 - x) k/poch (2 - x) k) *
       (poch 1 k/poch 2 k)*(poch 1 k/poch 2 k)):=by ring
 rw [hrewrite,h1,h2,h3]
 have hk1:(k:X)+1≠0:=by positivity
 have hne1:1+x+(k:X)≠0:=by linarith [cast_nonneg (α:=X) k]
 have hne2:1 - x+(k:X)≠0:=by linarith [cast_nonneg (α:=X) k]
 have hne3:((k:X)+1)^2 - x^2≠0:=by
   have:((k:X)+1)^2 - x^2=(1+x+(k:X))*(1 - x+(k:X)):=by ring
   rw [this];exact mul_ne_zero hne1 hne2
 field_simp
 ring
lemma wei_eq38_sym_div {t:X} (ht0:0 ≤ t) (ht1:t < 1/4) :
   (∑' k:ℕ,L4_sym t k/(1 - t)) =
     2*∑' k:ℕ,1/(((k:X)+1)*(((k:X)+1)^2 - t)):=by
 set x:=Real.sqrt t
 have hx2:x^2=t:=sq_sqrt ht0
 have hx : |x| < 1/2:=by
   rw [abs_of_nonneg (Real.sqrt_nonneg t)]
   have h1:Real.sqrt t < Real.sqrt (1/4):=Real.sqrt_lt_sqrt ht0 ht1
   have h2:Real.sqrt (1/4:X)=1/2:=by
     rw [show (1/4:X)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
   linarith
 have hnx : |-x| < 1/2:=by rwa [abs_neg]
 have hpos:=wei_eq38 x hx
 have hneg:=wei_eq38 (-x) hnx
 have havg:HasSum (L4_sym t) (Omega 2 (1+x) (1 - x) 1 1):=by
   have hsum:=(hpos.add hneg).div_const 2
   have heq_om:Omega 2 (1+-x) (1 - -x) 1 1=Omega 2 (1+x) (1 - x) 1 1:=by
     have:(1+-x)=1 - x:=by ring
     have:(1 - -x)=1+x:=by ring
     rw [show (1+-x)=1 - x by ring,show (1 - -x)=1+x by ring,Omega_perm_bc]
   rw [heq_om,show (Omega 2 (1+x) (1 - x) 1 1+Omega 2 (1+x) (1 - x) 1 1)/2 =
       Omega 2 (1+x) (1 - x) 1 1 by ring] at hsum
   refine hsum.congr_fun (fun k=>?_)
   rw [← hx2,L4_sym_eq_avg x k (by linarith)]
 have htsum:(∑' k:ℕ,L4_sym t k) =
     2*(1 - t)*∑' k:ℕ,1/(((k:X)+1)*(((k:X)+1)^2 - t)):=by
   rw [havg.tsum_eq,Omega4_rhs x hx,hx2]
 rw [tsum_div_const,htsum]
 have h1t:1 - t≠0:=by linarith
 field_simp
lemma hasDerivAt_L4_div_zero (k:ℕ) :
   HasDerivAt (fun t=>L4_sym t k/(1 - t)) (-(1/4:X)*t4 (k+1)) 0:=by
 set Ck:X:=(-1/64:X)^k*poch 1 k/(poch (1/2) k*poch (3/2) k^2)
 have hfn:(fun t=>L4_sym t k/(1 - t)) =
     (fun t=>Ck*(evenPoch 1 k t^3/evenPoch 2 (2*k) t)*(B4_sym t k/(1 - t))):=by
   ext t;unfold L4_sym;dsimp only [Ck];ring
 rw [hfn]
 have hep1:=hasDerivAt_evenPoch_zero (by norm_num:(0:X) < 1) k
 have hep1_3:=hep1.pow 3
 have hep2:=hasDerivAt_evenPoch_zero (by norm_num:(0:X) < 2) (2*k)
 have hep2_ne:evenPoch 2 (2*k) 0≠0:=by
   rw [evenPoch_zero];exact pow_ne_zero 2 (poch_ne_zero (by norm_num) (2*k))
 have hquot:=hep1_3.div hep2 hep2_ne
 set u:=((k:X)+1)^2
 set v1:=(3*(k:X)+3)*(2*(k:X)+2)
 set d0:=(2*(k:X)+2)^2
 have hd0_ne:d0≠0:=by dsimp [d0];positivity
 have h2k1_ne:(2*(k:X)+1)≠0:=by positivity
 have hB:HasDerivAt (fun t=>B4_sym t k)
     ((-(u+v1)*d0+u*v1)/(4*(2*(k:X)+1)*d0^2) +
      (u^2)/(8*(2*(k:X)+1)*d0^2)) 0:=by
   have hB_pi:(fun t=>B4_sym t k) =
       ((fun _=>(2+3*(k:X))) +
         (((fun t=>u - t)*(fun t=>v1 - t))/fun t=>4*(2*(k:X)+1)*(d0 - t))) +
         (((fun t=>u - t)*(fun t=>u+t))/fun t=>8*(2*(k:X)+1)*(d0 - t)):=by
     ext t;unfold B4_sym;dsimp only [u,v1,d0];simp [Pi.add_apply,Pi.mul_apply,Pi.div_apply]
   rw [hB_pi]
   have hsub_u:HasDerivAt (fun t:X=>u - t) (-1) 0:=hasDerivAt_const_sub_id u 0
   have hadd_u:HasDerivAt (fun t:X=>u+t) 1 0:=hasDerivAt_const_add_id u 0
   have hsub_v1:HasDerivAt (fun t:X=>v1 - t) (-1) 0:=hasDerivAt_const_sub_id v1 0
   have hsub_d0:HasDerivAt (fun t:X=>d0 - t) (-1) 0:=hasDerivAt_const_sub_id d0 0
   have ht1:=(hsub_u.mul hsub_v1).div (hsub_d0.const_mul (4*(2*(k:X)+1)))
     (by simp only [sub_zero];exact mul_ne_zero (mul_ne_zero (by norm_num) h2k1_ne) hd0_ne)
   have ht2:=(hsub_u.mul hadd_u).div (hsub_d0.const_mul (8*(2*(k:X)+1)))
     (by simp only [sub_zero];exact mul_ne_zero (mul_ne_zero (by norm_num) h2k1_ne) hd0_ne)
   have hall:=((hasDerivAt_const 0 (2+3*(k:X))).add ht1).add ht2
   refine hall.congr_deriv ?_
   simp only [Pi.mul_apply,sub_zero,add_zero,zero_add]
   field_simp
   ring
 have h1mt:HasDerivAt (fun t:X=>1 - t) (-1) 0:=hasDerivAt_const_sub_id 1 0
 have hBdiv:=hB.div h1mt (by norm_num)
 have hprod:=(hquot.const_mul Ck).mul hBdiv
 have hprod_eq:(fun t=>Ck*(evenPoch 1 k t^3/evenPoch 2 (2*k) t)*(B4_sym t k/(1 - t))) =
     ((fun y=>Ck*(evenPoch 1 k^3/evenPoch 2 (2*k)) y)*((fun t=>B4_sym t k)/fun t=>1 - t)):=by
   ext t;simp [Pi.mul_apply,Pi.div_apply,Pi.pow_apply]
 rw [hprod_eq]
 refine hprod.congr_deriv ?_
 simp only [Pi.mul_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
 have hsum1:(∑ j∈range k,1/((1:X)+(j:X))^2)=H2 k:=by
   unfold H2;refine sum_congr rfl (fun j _=>by ring)
 have hsum2:(∑ j∈range (2*k),1/((2:X)+(j:X))^2)=H2 (2*k+1) - 1:=by
   have h1:H2 (2*k+1)=1+∑ j∈range (2*k),1/((2:X)+(j:X))^2:=by
     unfold H2
     rw [Finset.sum_range_succ']
     simp only [Nat.cast_zero,zero_add,one_pow,div_one]
     rw [add_comm]
     congr 1
     refine sum_congr rfl (fun j _=>by push_cast;ring)
   linarith
 rw [hsum1,hsum2]
 simp only [evenPoch_zero,sub_zero,div_one,mul_one,mul_neg,neg_mul]
 have hB0:B4_sym 0 k=(77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1)):=by
   unfold B4_sym
   have hk1:(k:X)+1≠0:=by positivity
   have h2k1:2*(k:X)+1≠0:=by positivity
   field_simp
   ring
 rw [hB0]
 have hpref:Ck*(poch 1 k^2)^3/poch 2 (2*k)^2 =
     (-1)^k*32*(2*(k:X)+1) /
       (((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by
   rw [poch_two_mul_two]
   have hrat:=poch_one_div_three_halves k
   rw [poch_three_halves] at hrat
   have h1:poch (1/2) (k+1)=poch (1/2) k*(1/2+(k:X)):=poch_succ (1/2) k
   have hp12:poch (1/2) k≠0:=poch_ne_zero (by norm_num) k
   have hp12s:poch (1/2) (k+1)≠0:=poch_ne_zero (by norm_num) (k+1)
   have hp1:poch 1 k≠0:=poch_ne_zero (by norm_num) k
   have hk1:(k:X)+1≠0:=by positivity
   have hch:(choose (2*(k+1)) (k+1):X)≠0 :=
     Nat.cast_ne_zero.mpr (choose_pos (by omega)).ne'
   have hstep:Ck*(poch 1 k^2)^3/((4:X)^k*poch 1 k*(2*poch (1/2) (k+1)))^2 =
       (-1:X)^k*(1/1024:X)^k*(2*(k:X)+1) *
         (poch 1 k/(2*poch (1/2) (k+1)))^5:=by
     dsimp only [Ck]
     rw [poch_three_halves]
     have h64:(-1/64:X)^k=(-1:X)^k*(1/64:X)^k:=by
       rw [← mul_pow];congr 1;ring
     have h1024:(1/64:X)^k/((4:X)^k)^2=(1/1024:X)^k:=by
       rw [← pow_mul,show k*2=2*k by ring,pow_mul,← div_pow]
       congr 1;norm_num
     have h2k1_eq:(1/2+(k:X))=(2*(k:X)+1)/2:=by ring
     have h1':poch (1/2) k=2*poch (1/2) (k+1)/(2*(k:X)+1):=by
       rw [h1,h2k1_eq];field_simp
     rw [h64,h1']
     have:(4:X)^k≠0:=by positivity
     calc (-1:X)^k*(1/64:X)^k*poch 1 k /
             (2*poch (1/2) (k+1)/(2*(k:X)+1)*(2*poch (1/2) (k+1))^2) *
             (poch 1 k^2)^3/((4:X)^k*poch 1 k*(2*poch (1/2) (k+1)))^2
         = (-1:X)^k*((1/64:X)^k/((4:X)^k)^2)*(2*(k:X)+1) *
             (poch 1 k/(2*poch (1/2) (k+1)))^5:=by field_simp
       _ = (-1:X)^k*(1/1024:X)^k*(2*(k:X)+1) *
             (poch 1 k/(2*poch (1/2) (k+1)))^5:=by rw [h1024]
   rw [poch_three_halves,hstep,hrat]
   have h4pow:(1/1024:X)^k*((4:X)^k)^5=1:=by
     rw [← pow_mul,show k*5=5*k by ring,pow_mul,← mul_pow]
     norm_num
   have:(2*(4:X)^k/(((k:X)+1)*(choose (2*(k+1)) (k+1):X)))^5 =
       32*((4:X)^k)^5/(((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by
     rw [div_pow,mul_pow,mul_pow];norm_num
   rw [this]
   calc (-1:X)^k*(1/1024:X)^k*(2*(k:X)+1) *
           (32*((4:X)^k)^5/(((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5))
       = (-1:X)^k*((1/1024:X)^k*((4:X)^k)^5)*32*(2*(k:X)+1) /
           (((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by ring
     _ = (-1:X)^k*32*(2*(k:X)+1) /
           (((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by rw [h4pow,mul_one]
 unfold t4
 have hsub1:2*(k+1) - 1=2*k+1:=by omega
 have hsub2:k+1 - 1=k:=by omega
 rw [hsub1,hsub2,pow_succ (-1:X) k]
 have hp2ne:poch 2 (2*k)≠0:=poch_ne_zero (by norm_num) (2*k)
 have hsimp_rhs :
     Ck*((-(3*(poch 1 k^2)^2*(poch 1 k^2*H2 k))*poch 2 (2*k)^2 -
           (poch 1 k^2)^3*-(poch 2 (2*k)^2*(H2 (2*k+1) - 1))) /
           (poch 2 (2*k)^2)^2) *
         ((77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1))) +
       Ck*((poch 1 k^2)^3/poch 2 (2*k)^2) *
         (((-(u+v1)*d0+u*v1)/(4*(2*(k:X)+1)*d0^2) +
             u^2/(8*(2*(k:X)+1)*d0^2)) -
           -((77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1)))) =
     (Ck*(poch 1 k^2)^3/poch 2 (2*k)^2) *
       ((H2 (2*k+1) - 3*H2 k)*((77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1))) +
         ((-(u+v1)*d0+u*v1)/(4*(2*(k:X)+1)*d0^2) +
           u^2/(8*(2*(k:X)+1)*d0^2))):=by
   field_simp
   ring
 have hmatch :
     Ck*((-(3*(poch 1 k^2)^2*(poch 1 k^2*H2 k))*poch 2 (2*k)^2 -
           (poch 1 k^2)^3*-(poch 2 (2*k)^2*(H2 (2*k+1) - 1))) /
           (poch 2 (2*k)^2)^2) *
         ((77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1))) +
       Ck*((poch 1 k^2)^3/poch 2 (2*k)^2) *
         (((-(u+v1)*d0+u*v1)/(4*(2*(k:X)+1)*d0^2) +
             u^2/(8*(2*(k:X)+1)*d0^2)) -
           -((77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1)))) =
     -(1/4) *
       ((-1)^k*-1 *
         ((205*((k+1:ℕ):X)^2 - 160*((k+1:ℕ):X)+32) *
           (4*H2 (2*k+1) - 12*H2 k) - 43) /
         (((k+1:ℕ):X)^5*(choose (2*(k+1)) (k+1):X)^5)):=by
   rw [hsimp_rhs,hpref]
   push_cast
   dsimp only [u,v1,d0]
   have hk1:(k:X)+1≠0:=by positivity
   have hch:(choose (2*(k+1)) (k+1):X)≠0 :=
     Nat.cast_ne_zero.mpr (choose_pos (by omega)).ne'
   field_simp
   ring
 calc _ = Ck*((-(3*(poch 1 k^2)^2*(poch 1 k^2*H2 k))*poch 2 (2*k)^2 -
           (poch 1 k^2)^3*-(poch 2 (2*k)^2*(H2 (2*k+1) - 1))) /
           (poch 2 (2*k)^2)^2) *
         ((77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1))) +
       Ck*((poch 1 k^2)^3/poch 2 (2*k)^2) *
         (((-(u+v1)*d0+u*v1)/(4*(2*(k:X)+1)*d0^2) +
             u^2/(8*(2*(k:X)+1)*d0^2)) -
           -((77+250*(k:X)+205*(k:X)^2)/(32*(2*(k:X)+1)))):=by ring
   _ = -(1/4) *
       ((-1)^k*-1 *
         ((205*((k+1:ℕ):X)^2 - 160*((k+1:ℕ):X)+32) *
           (4*H2 (2*k+1) - 12*H2 k) - 43) /
         (((k+1:ℕ):X)^5*(choose (2*(k+1)) (k+1):X)^5)):=hmatch
   _ = _:=by ring
set_option maxHeartbeats 400000 in
lemma L4_div_slope_bound (k:ℕ) {t:X} (ht0:0 < t) (ht1:t≤1/8) :
   ‖(L4_sym t k/(1 - t) - L4_sym 0 k/(1 - 0))/t‖ ≤
     2000*((k:X)+1)^2*(1/4:X)^k:=by
 set f:X → X:=fun s=>L4_sym s k/(1 - s)
 have hf_diff:∀ s∈Icc (0:X) t,
     ∃ d:X,HasDerivAt f d s∧|d| ≤ 2000*((k:X)+1)^2*(1/4:X)^k:=by
   intro s hs
   have hs0:0 ≤ s:=hs.1
   have hs1:s≤1/8:=le_trans hs.2 ht1
   set Ck:X:=(-1/64:X)^k*poch 1 k/(poch (1/2) k*poch (3/2) k^2)
   have hfn:f=fun r=>Ck*(evenPoch 1 k r^3/evenPoch 2 (2*k) r)*(B4_sym r k/(1 - r)):=by
     ext r;dsimp only [f,Ck];unfold L4_sym;ring
   have hep1_pos:0 < evenPoch 1 k s:=evenPoch_pos (by norm_num) (by linarith) k
   have hep2_pos:0 < evenPoch 2 (2*k) s:=evenPoch_pos (by norm_num) (by linarith) (2*k)
   have hep1:=hasDerivAt_evenPoch 1 k s (fun j _=>by
     have hj:(0:X) ≤ j:=cast_nonneg j;nlinarith)
   have hep2:=hasDerivAt_evenPoch 2 (2*k) s (fun j _=>by
     have hj:(0:X) ≤ j:=cast_nonneg j;nlinarith)
   have hquot:=(hep1.pow 3).div hep2 hep2_pos.ne'
   set u:=((k:X)+1)^2
   set v1:=(3*(k:X)+3)*(2*(k:X)+2)
   set d0:=(2*(k:X)+2)^2
   have hds_pos:0 < d0 - s:=by dsimp [d0];nlinarith [cast_nonneg (α:=X) k]
   have h2k1_pos:0 < 2*(k:X)+1:=by positivity
   have hB_eq:(fun r=>B4_sym r k)=fun r =>
       (2+3*(k:X)) +
       ((u - r)*(v1 - r))/(4*(2*(k:X)+1)*(d0 - r)) +
       ((u - r)*(u+r))/(8*(2*(k:X)+1)*(d0 - r)):=by
     ext r;unfold B4_sym;dsimp only [u,v1,d0]
   have hsub_u:HasDerivAt (fun r:X=>u - r) (-1) s:=hasDerivAt_const_sub_id u s
   have hadd_u:HasDerivAt (fun r:X=>u+r) 1 s:=hasDerivAt_const_add_id u s
   have hsub_v1:HasDerivAt (fun r:X=>v1 - r) (-1) s:=hasDerivAt_const_sub_id v1 s
   have hsub_d0:HasDerivAt (fun r:X=>d0 - r) (-1) s:=hasDerivAt_const_sub_id d0 s
   have ht1d:=(hsub_u.mul hsub_v1).div (hsub_d0.const_mul (4*(2*(k:X)+1))) (by positivity)
   have ht2d:=(hsub_u.mul hadd_u).div (hsub_d0.const_mul (8*(2*(k:X)+1))) (by positivity)
   have hBd:=((hasDerivAt_const s (2+3*(k:X))).add ht1d).add ht2d
   have hB_pi:(fun r=>B4_sym r k) =
       ((fun _=>(2+3*(k:X))) +
         (((fun r=>u - r)*(fun r=>v1 - r))/fun r=>4*(2*(k:X)+1)*(d0 - r))) +
         (((fun r=>u - r)*(fun r=>u+r))/fun r=>8*(2*(k:X)+1)*(d0 - r)):=by
     ext r;simp only [Pi.add_apply,Pi.mul_apply,Pi.div_apply];exact congrFun hB_eq r
   rw [← hB_pi] at hBd
   have h1ms:HasDerivAt (fun r:X=>1 - r) (-1) s:=hasDerivAt_const_sub_id 1 s
   have hBdiv:=hBd.div h1ms (by linarith)
   have hprod:=(hquot.const_mul Ck).mul hBdiv
   have hf_pi:f=((fun y=>Ck*(evenPoch 1 k^3/evenPoch 2 (2*k)) y) *
       ((fun r=>B4_sym r k)/fun r=>1 - r)):=by
     ext r;rw [hfn];simp [Pi.mul_apply,Pi.div_apply,Pi.pow_apply]
   rw [← hf_pi] at hprod
   refine ⟨_,hprod,?_⟩
   set y:=Real.sqrt s
   have hy2:y^2=s:=sq_sqrt hs0
   have hy : |y| < 1/2:=by
     rw [abs_of_nonneg (Real.sqrt_nonneg s)]
     have:Real.sqrt s < Real.sqrt (1/4):=Real.sqrt_lt_sqrt hs0 (by linarith)
     have hsq:Real.sqrt (1/4:X)=1/2:=by
       rw [show (1/4:X)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
     linarith
   have hM_eq:Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s)=M4 y k:=by
     dsimp only [Ck];unfold M4
     rw [← hy2,evenPoch_eq_mul,evenPoch_eq_mul];ring
   have hM_le : |Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s)| ≤ (1/4:X)^k:=by
     rw [hM_eq];exact M4_abs_le y hy k
   have hS1_le : |∑ j∈range k,1/((1+(j:X))^2 - s)| ≤ 2*((k:X)+1):=by
     rw [abs_of_nonneg (sum_nonneg (fun j _=>by
       have hj:(0:X) ≤ j:=cast_nonneg j
       have hpos:0 < (1+(j:X))^2 - s:=by nlinarith only [hj,hs1]
       positivity))]
     calc ∑ j∈range k,1/((1+(j:X))^2 - s)
         ≤ ∑ _j∈range k,(2:X):=sum_le_sum (fun j _=>by
           have hj:(0:X) ≤ j:=cast_nonneg j
           rw [div_le_iff₀ (by nlinarith only [hj,hs1])];nlinarith only [hj,hs1])
       _ = 2*(k:X):=by simp [mul_comm]
       _≤2*((k:X)+1):=by linarith
   have hS2_le : |∑ j∈range (2*k),1/((2+(j:X))^2 - s)| ≤ 2*((k:X)+1):=by
     rw [abs_of_nonneg (sum_nonneg (fun j _=>by
       have hj:(0:X) ≤ j:=cast_nonneg j
       have hpos:0 < (2+(j:X))^2 - s:=by nlinarith only [hj,hs1]
       positivity))]
     calc ∑ j∈range (2*k),1/((2+(j:X))^2 - s)
         ≤ ∑ _j∈range (2*k),(1:X):=sum_le_sum (fun j _=>by
           have hj:(0:X) ≤ j:=cast_nonneg j
           rw [div_le_iff₀ (by nlinarith only [hj,hs1])];nlinarith only [hj,hs1])
       _ = 2*(k:X):=by simp
       _≤2*((k:X)+1):=by linarith
   have hB_le : |B4_sym s k| ≤ 10*((k:X)+1):=by
     have hk:(0:X) ≤ k:=cast_nonneg k
     have hden_s:0 < (2*(k:X)+2)^2 - s:=by nlinarith only [hk,hs1]
     unfold B4_sym
     have h1:0≤(((k:X)+1)^2 - s)*((3*(k:X)+3)*(2*(k:X)+2) - s) /
         (4*(2*(k:X)+1)*((2*(k:X)+2)^2 - s)):=by
       have:0≤((k:X)+1)^2 - s:=by nlinarith only [hk,hs1]
       have:0≤(3*(k:X)+3)*(2*(k:X)+2) - s:=by nlinarith only [hk,hs1]
       positivity
     have h2:0≤(((k:X)+1)^2 - s)*(((k:X)+1)^2+s) /
         (8*(2*(k:X)+1)*((2*(k:X)+2)^2 - s)):=by
       have:0≤((k:X)+1)^2 - s:=by nlinarith only [hk,hs1]
       positivity
     rw [abs_of_nonneg (by linarith)]
     have hb1:(((k:X)+1)^2 - s)*((3*(k:X)+3)*(2*(k:X)+2) - s) /
         (4*(2*(k:X)+1)*((2*(k:X)+2)^2 - s))≤3*((k:X)+1):=by
       rw [div_le_iff₀ (by positivity)]
       have ha:((k:X)+1)^2 - s≤((k:X)+1)^2:=by linarith only [hs0]
       have hb:(3*(k:X)+3)*(2*(k:X)+2) - s≤6*((k:X)+1)^2:=by nlinarith only [hk,hs0]
       have hc:3*((k:X)+1)^2≤(2*(k:X)+2)^2 - s:=by nlinarith only [hk,hs1]
       have hd:(k:X)+1≤2*(k:X)+1:=by linarith only [hk]
       have hpos_b:0≤(3*(k:X)+3)*(2*(k:X)+2) - s:=by nlinarith only [hk,hs1]
       calc (((k:X)+1)^2 - s)*((3*(k:X)+3)*(2*(k:X)+2) - s)
           ≤ ((k:X)+1)^2*(6*((k:X)+1)^2):=mul_le_mul ha hb hpos_b (by positivity)
         _≤3*((k:X)+1)*(4*(2*(k:X)+1)*((2*(k:X)+2)^2 - s)):=by
             have hmul:((k:X)+1)*(3*((k:X)+1)^2)≤(2*(k:X)+1)*((2*(k:X)+2)^2 - s) :=
               mul_le_mul hd hc (by positivity) (by positivity)
             have hpow:(0:X)≤((k:X)+1)^4:=by positivity
             nlinarith only [hmul,hpow,hk]
     have hb2:(((k:X)+1)^2 - s)*(((k:X)+1)^2+s) /
         (8*(2*(k:X)+1)*((2*(k:X)+2)^2 - s))≤3*((k:X)+1):=by
       rw [div_le_iff₀ (by positivity)]
       have ha:((k:X)+1)^2 - s≤((k:X)+1)^2:=by linarith only [hs0]
       have hb:((k:X)+1)^2+s≤2*((k:X)+1)^2:=by nlinarith only [hk,hs1]
       have hc:3*((k:X)+1)^2≤(2*(k:X)+2)^2 - s:=by nlinarith only [hk,hs1]
       have hd:(k:X)+1≤2*(k:X)+1:=by linarith only [hk]
       calc (((k:X)+1)^2 - s)*(((k:X)+1)^2+s)
           ≤ ((k:X)+1)^2*(2*((k:X)+1)^2):=mul_le_mul ha hb (by positivity) (by positivity)
         _≤3*((k:X)+1)*(8*(2*(k:X)+1)*((2*(k:X)+2)^2 - s)):=by
             have hmul:((k:X)+1)*(3*((k:X)+1)^2)≤(2*(k:X)+1)*((2*(k:X)+2)^2 - s) :=
               mul_le_mul hd hc (by positivity) (by positivity)
             have hpow:(0:X)≤((k:X)+1)^4:=by positivity
             nlinarith only [hmul,hpow,hk]
     linarith
   set B':=((0+((-1)*(v1 - s)+(u - s)*(-1))*(4*(2*(k:X)+1)*(d0 - s)) -
               (u - s)*(v1 - s)*(4*(2*(k:X)+1)*(-1))) /
               (4*(2*(k:X)+1)*(d0 - s))^2 +
             (((-1)*(u+s)+(u - s)*1)*(8*(2*(k:X)+1)*(d0 - s)) -
               (u - s)*(u+s)*(8*(2*(k:X)+1)*(-1))) /
               (8*(2*(k:X)+1)*(d0 - s))^2)
   have hB'_le : |B'| ≤ 20*((k:X)+1):=by
     have hk:(0:X) ≤ k:=cast_nonneg k
     have hu:u=((k:X)+1)^2:=rfl
     have hv1:v1=6*((k:X)+1)^2:=by dsimp [v1];ring
     have hd0:d0=4*((k:X)+1)^2:=by dsimp [d0];ring
     have hden_ge:3*((k:X)+1)^2 ≤ d0 - s:=by rw [hd0];nlinarith
     have h2k1_ge:(k:X)+1≤2*(k:X)+1:=by linarith
     dsimp only [B']
     have hterm1 : |((0+((-1)*(v1 - s)+(u - s)*(-1))*(4*(2*(k:X)+1)*(d0 - s)) -
         (u - s)*(v1 - s)*(4*(2*(k:X)+1)*(-1))) /
         (4*(2*(k:X)+1)*(d0 - s))^2)| ≤ 10*((k:X)+1):=by
       have hsimpl:(0+((-1)*(v1 - s)+(u - s)*(-1))*(4*(2*(k:X)+1)*(d0 - s)) -
           (u - s)*(v1 - s)*(4*(2*(k:X)+1)*(-1))) /
           (4*(2*(k:X)+1)*(d0 - s))^2 =
           ((-(v1 - s) - (u - s))*(d0 - s)+(u - s)*(v1 - s)) /
           (4*(2*(k:X)+1)*(d0 - s)^2):=by
         field_simp;ring
       have hpos1:0 < 4*(2*(k:X)+1)*(d0 - s)^2 :=
         mul_pos (mul_pos (by norm_num) h2k1_pos) (sq_pos_of_pos hds_pos)
       rw [hsimpl,abs_div,abs_of_pos hpos1,div_le_iff₀ hpos1]
       have hnum : |(-(v1 - s) - (u - s))*(d0 - s)+(u - s)*(v1 - s)| ≤ 40*((k:X)+1)^4:=by
         rw [hu,hv1,hd0]
         have hpol:(-(6*((k:X)+1)^2 - s) - (((k:X)+1)^2 - s))*(4*((k:X)+1)^2 - s) +
             (((k:X)+1)^2 - s)*(6*((k:X)+1)^2 - s) =
             -22*((k:X)+1)^4+8*s*((k:X)+1)^2 - s^2:=by ring
         rw [hpol,abs_le]
         have hk1:(1:X)≤((k:X)+1)^2:=by nlinarith only [hk]
         have hs2:0 ≤ s^2:=sq_nonneg s
         have hs2u:s^2≤1:=by nlinarith only [hs0,hs1]
         constructor <;> nlinarith only [hk1,hs0,hs1,hs2,hs2u]
       have hden:36*((k:X)+1)^5≤4*(2*(k:X)+1)*(d0 - s)^2:=by
         have hsq:(3*((k:X)+1)^2)^2≤(d0 - s)^2:=pow_le_pow_left₀ (by positivity) hden_ge 2
         have hlin:(k:X)+1≤2*(k:X)+1:=by linarith only [hk]
         have hmul:=mul_le_mul hlin hsq (by positivity) (by positivity)
         calc 36*((k:X)+1)^5=4*(((k:X)+1)*(3*((k:X)+1)^2)^2):=by ring
           _≤4*((2*(k:X)+1)*(d0 - s)^2):=by linarith only [hmul]
           _ = 4*(2*(k:X)+1)*(d0 - s)^2:=by ring
       have hk1:(1:X)≤(k:X)+1:=by linarith only [hk]
       have hk4:0≤((k:X)+1)^4:=by positivity
       have h40:40*((k:X)+1)^4≤360*((k:X)+1)^6:=by
         have hsq:(1:X)≤((k:X)+1)^2:=by nlinarith only [hk1]
         nlinarith only [hk4,hsq]
       have h360:360*((k:X)+1)^6≤10*((k:X)+1)*(4*(2*(k:X)+1)*(d0 - s)^2):=by
         calc 360*((k:X)+1)^6=10*((k:X)+1)*(36*((k:X)+1)^5):=by ring
           _≤10*((k:X)+1)*(4*(2*(k:X)+1)*(d0 - s)^2) :=
             mul_le_mul_of_nonneg_left hden (by positivity)
       linarith only [hnum,h40,h360]
     have hterm2 : |((((-1)*(u+s)+(u - s)*1)*(8*(2*(k:X)+1)*(d0 - s)) -
         (u - s)*(u+s)*(8*(2*(k:X)+1)*(-1))) /
         (8*(2*(k:X)+1)*(d0 - s))^2)| ≤ 10*((k:X)+1):=by
       have hsimpl:(((-1)*(u+s)+(u - s)*1)*(8*(2*(k:X)+1)*(d0 - s)) -
           (u - s)*(u+s)*(8*(2*(k:X)+1)*(-1))) /
           (8*(2*(k:X)+1)*(d0 - s))^2 =
           (-2*s*(d0 - s)+(u^2 - s^2))/(8*(2*(k:X)+1)*(d0 - s)^2):=by
         field_simp;ring
       have hpos2:0 < 8*(2*(k:X)+1)*(d0 - s)^2 :=
         mul_pos (mul_pos (by norm_num) h2k1_pos) (sq_pos_of_pos hds_pos)
       rw [hsimpl,abs_div,abs_of_pos hpos2,div_le_iff₀ hpos2]
       have hnum : |-2*s*(d0 - s)+(u^2 - s^2)| ≤ 20*((k:X)+1)^4:=by
         rw [hu,hd0]
         have hpol:-2*s*(4*((k:X)+1)^2 - s)+((((k:X)+1)^2)^2 - s^2) =
             ((k:X)+1)^4 - 8*s*((k:X)+1)^2+s^2:=by ring
         rw [hpol,abs_le]
         have hk1:(1:X)≤((k:X)+1)^2:=by nlinarith only [hk]
         have hs2:0 ≤ s^2:=sq_nonneg s
         have hs2u:s^2≤1:=by nlinarith only [hs0,hs1]
         constructor <;> nlinarith only [hk1,hs0,hs1,hs2,hs2u]
       have hden:72*((k:X)+1)^5≤8*(2*(k:X)+1)*(d0 - s)^2:=by
         have hsq:(3*((k:X)+1)^2)^2≤(d0 - s)^2:=pow_le_pow_left₀ (by positivity) hden_ge 2
         have hlin:(k:X)+1≤2*(k:X)+1:=by linarith only [hk]
         have hmul:=mul_le_mul hlin hsq (by positivity) (by positivity)
         calc 72*((k:X)+1)^5=8*(((k:X)+1)*(3*((k:X)+1)^2)^2):=by ring
           _≤8*((2*(k:X)+1)*(d0 - s)^2):=by linarith only [hmul]
           _ = 8*(2*(k:X)+1)*(d0 - s)^2:=by ring
       have hk1:(1:X)≤(k:X)+1:=by linarith only [hk]
       have hk4:0≤((k:X)+1)^4:=by positivity
       have h20:20*((k:X)+1)^4≤720*((k:X)+1)^6:=by
         have hsq:(1:X)≤((k:X)+1)^2:=by nlinarith only [hk1]
         nlinarith only [hk4,hsq]
       have h720:720*((k:X)+1)^6≤10*((k:X)+1)*(8*(2*(k:X)+1)*(d0 - s)^2):=by
         calc 720*((k:X)+1)^6=10*((k:X)+1)*(72*((k:X)+1)^5):=by ring
           _≤10*((k:X)+1)*(8*(2*(k:X)+1)*(d0 - s)^2) :=
             mul_le_mul_of_nonneg_left hden (by positivity)
       linarith only [hnum,h20,h720]
     exact le_trans (abs_add_le _ _) (by linarith)
   have hfactor :
       Ck*((3*evenPoch 1 k s^2*(-evenPoch 1 k s*∑ j∈range k,1/((1+(j:X))^2 - s)) *
           evenPoch 2 (2*k) s -
         evenPoch 1 k s^3*(-evenPoch 2 (2*k) s*∑ j∈range (2*k),1/((2+(j:X))^2 - s))) /
         evenPoch 2 (2*k) s^2)*(B4_sym s k/(1 - s)) +
       Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s) *
         ((B'*(1 - s) - B4_sym s k*(-1))/(1 - s)^2) =
       (Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s)) *
         (((-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
             ∑ j∈range (2*k),1/((2+(j:X))^2 - s))*B4_sym s k)/(1 - s) +
           (B'*(1 - s)+B4_sym s k)/(1 - s)^2):=by
     have h1ms_ne:1 - s≠0:=by linarith
     have hp2_ne:evenPoch 2 (2*k) s≠0:=hep2_pos.ne'
     field_simp
     ring
   have hEqD :
       Ck*((3*evenPoch 1 k s^(3 - 1)*(-evenPoch 1 k s*∑ j∈range k,1/((1+(j:X))^2 - s)) *
           evenPoch 2 (2*k) s -
         evenPoch 1 k s^3*(-evenPoch 2 (2*k) s*∑ j∈range (2*k),1/((2+(j:X))^2 - s))) /
         evenPoch 2 (2*k) s^2)*(B4_sym s k/(1 - s)) +
       Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s) *
         ((B'*(1 - s) - B4_sym s k*(-1))/(1 - s)^2) =
       (Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s)) *
         (((-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
             ∑ j∈range (2*k),1/((2+(j:X))^2 - s))*B4_sym s k)/(1 - s) +
           (B'*(1 - s)+B4_sym s k)/(1 - s)^2):=by
     simpa using hfactor
   have hnorm_fac :
       |((-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
           ∑ j∈range (2*k),1/((2+(j:X))^2 - s))*B4_sym s k)/(1 - s) +
         (B'*(1 - s)+B4_sym s k)/(1 - s)^2| ≤ 2000*((k:X)+1)^2:=by
     have h1ms_ge:7/8≤1 - s:=by linarith
     have h1ms_le:1 - s≤1:=by linarith
     have h1ms_pos:0 < 1 - s:=by linarith
     have hlog_le : |-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
         ∑ j∈range (2*k),1/((2+(j:X))^2 - s)| ≤ 8*((k:X)+1):=by
       calc |-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
             ∑ j∈range (2*k),1/((2+(j:X))^2 - s)|
           ≤ |-3*∑ j∈range k,1/((1+(j:X))^2 - s)| +
             |∑ j∈range (2*k),1/((2+(j:X))^2 - s)|:=abs_add_le _ _
         _ = 3 * |∑ j∈range k,1/((1+(j:X))^2 - s)| +
             |∑ j∈range (2*k),1/((2+(j:X))^2 - s)|:=by rw [abs_mul];norm_num
         _≤3*(2*((k:X)+1))+2*((k:X)+1):=by linarith
         _ = 8*((k:X)+1):=by ring
     have htA : |((-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
           ∑ j∈range (2*k),1/((2+(j:X))^2 - s))*B4_sym s k)/(1 - s)| ≤
         1000*((k:X)+1)^2:=by
       rw [abs_div,abs_mul,abs_of_pos h1ms_pos,div_le_iff₀ h1ms_pos]
       have hmul:=mul_le_mul hlog_le hB_le (abs_nonneg _) (by positivity)
       nlinarith [sq_nonneg ((k:X)+1)]
     have htB : |(B'*(1 - s)+B4_sym s k)/(1 - s)^2| ≤ 1000*((k:X)+1)^2:=by
       rw [abs_div,abs_of_pos (sq_pos_of_pos h1ms_pos),div_le_iff₀ (sq_pos_of_pos h1ms_pos)]
       have hnum : |B'*(1 - s)+B4_sym s k| ≤ 30*((k:X)+1):=by
         calc |B'*(1 - s)+B4_sym s k|
             ≤ |B'| * |1 - s| + |B4_sym s k|:=by simpa [abs_mul] using abs_add_le (B'*(1 - s)) (B4_sym s k)
           _≤20*((k:X)+1)*1+10*((k:X)+1):=by
               rw [abs_of_pos h1ms_pos]
               have:=mul_le_mul hB'_le h1ms_le h1ms_pos.le (by positivity)
               linarith
           _ = 30*((k:X)+1):=by ring
       have hk1:(1:X)≤(k:X)+1:=by linarith [cast_nonneg (α:=X) k]
       have hsq1:(k:X)+1≤((k:X)+1)^2:=by nlinarith only [hk1]
       have hsq2:49/64≤(1 - s)^2:=by nlinarith only [h1ms_ge]
       nlinarith only [hnum,hsq1,hsq2,hk1]
     exact le_trans (abs_add_le _ _) (by linarith)
   have hprod_bound :
       |(Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s)) *
         (((-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
             ∑ j∈range (2*k),1/((2+(j:X))^2 - s))*B4_sym s k)/(1 - s) +
           (B'*(1 - s)+B4_sym s k)/(1 - s)^2)| ≤
       2000*((k:X)+1)^2*(1/4:X)^k:=by
     rw [abs_mul]
     calc |Ck*(evenPoch 1 k s^3/evenPoch 2 (2*k) s)| *
           |((-3*∑ j∈range k,1/((1+(j:X))^2 - s) +
               ∑ j∈range (2*k),1/((2+(j:X))^2 - s))*B4_sym s k)/(1 - s) +
             (B'*(1 - s)+B4_sym s k)/(1 - s)^2|
         ≤ (1/4:X)^k*(2000*((k:X)+1)^2) :=
           mul_le_mul hM_le hnorm_fac (abs_nonneg _) (by positivity)
       _ = 2000*((k:X)+1)^2*(1/4:X)^k:=by ring
   convert hprod_bound using 2
   rw [← hEqD]
   dsimp only [B']
   simp only [Pi.div_apply,Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat]
   ring
 have hcont:ContinuousOn f (Icc 0 t):=fun s hs=>(hf_diff s hs).choose_spec.1.continuousAt.continuousWithinAt
 have hdiff_ioo:DifferentiableOn X f (Ioo 0 t):=fun s hs =>
   (hf_diff s ⟨hs.1.le,hs.2.le⟩).choose_spec.1.differentiableAt.differentiableWithinAt
 obtain ⟨c,hc,hcmvt⟩:=exists_deriv_eq_slope f ht0 hcont hdiff_ioo
 obtain ⟨d,hd,hdb⟩:=hf_diff c ⟨hc.1.le,hc.2.le⟩
 have heq:deriv f c=d:=hd.deriv
 rw [Real.norm_eq_abs]
 have:(f t - f 0)/t=deriv f c:=by simpa [sub_zero] using hcmvt.symm
 rw [show (L4_sym t k/(1 - t) - L4_sym 0 k/(1 - 0))/t=(f t - f 0)/t from rfl,this,heq]
 exact hdb
theorem eq4:HasSum (fun n:ℕ=>t4 (n+1)) (-8*(riemannZeta 5).re):=by
 have hbound_sum:Summable (fun k:ℕ=>2000*((k:X)+1)^2*(1/4:X)^k):=by
   have h1:=summable_geometric_of_lt_one (by norm_num:(0:X)≤1/2) (by norm_num:(1/2:X) < 1)
   refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun k=>?_) (h1.mul_left 20000)
   have h2k:((k:X)+1)^2≤10*(2:X)^k:=by
     have:(k+1)^2≤10*2^k:=by
       induction k with
       | zero=>omega
       | succ k ih =>
         cases k with
         | zero=>omega
         | succ k =>
           cases k with
           | zero=>omega
           | succ k =>
             have hle:(k+4)^2≤2*(k+3)^2:=by
               have h1:2*(k+3)^2=(k+4)^2+(k^2+4*k+2):=by ring
               omega
             calc (k+4)^2≤2*(k+3)^2:=hle
               _≤2*(10*2^(k+2)):=Nat.mul_le_mul_left 2 ih
               _ = 10*2^(k+3):=by rw [pow_succ];ring
     exact_mod_cast this
   have h4:(1/4:X)^k=(1/2:X)^k/(2:X)^k:=by rw [← div_pow];norm_num
   rw [h4,mul_div_assoc',div_le_iff₀ (by positivity)]
   nlinarith [pow_nonneg (show (0:X)≤1/2 by norm_num) k]
 have hL_pt:∀ k:ℕ,
     Tendsto (fun t:X=>(L4_sym t k/(1 - t) - L4_sym 0 k/(1 - 0))/t)
       (nhdsWithin 0 (Ioi 0)) (nhds (-(1/4:X)*t4 (k+1))):=by
   intro k
   have hd:=(hasDerivAt_L4_div_zero k).tendsto_slope_zero_right
   refine hd.congr' ?_
   filter_upwards [self_mem_nhdsWithin] with t ht
   simp only [smul_eq_mul,zero_add,sub_zero,inv_mul_eq_div]
 have hL_lim :
     Tendsto (fun t:X=>∑' k:ℕ,(L4_sym t k/(1 - t) - L4_sym 0 k/(1 - 0))/t)
       (nhdsWithin 0 (Ioi 0)) (nhds (∑' k:ℕ,-(1/4:X)*t4 (k+1))):=by
   refine tendsto_tsum_of_dominated_convergence hbound_sum hL_pt ?_
   have hmem:Ioc (0:X) (1/8)∈nhdsWithin (0:X) (Ioi 0) :=
     Ioc_mem_nhdsGT (by norm_num)
   filter_upwards [hmem] with t ht k
   exact L4_div_slope_bound k ht.1 ht.2
 have hR_bound:Summable (fun k:ℕ=>4*(1/((k:X)+1)^5)) :=
   (summable_inv_nat_add_one_pow (by norm_num:1 < 5)).mul_left 4
 have hR_lim :
     Tendsto (fun t:X=>∑' k:ℕ,(2:X)/(((k:X)+1)^3*(((k:X)+1)^2 - t)))
       (nhdsWithin 0 (Ioi 0)) (nhds (2*zeta5)):=by
   have hpt:∀ k:ℕ,
       Tendsto (fun t:X=>(2:X)/(((k:X)+1)^3*(((k:X)+1)^2 - t)))
         (nhdsWithin 0 (Ioi 0)) (nhds (2*(1/((k:X)+1)^5))):=by
     intro k
     have hcont:ContinuousAt (fun t:X=>(2:X)/(((k:X)+1)^3*(((k:X)+1)^2 - t))) 0:=by
       refine continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_
       have h1:(0:X) < (k:X)+1:=by positivity
       have:((k:X)+1)^3*(((k:X)+1)^2 - 0)=((k:X)+1)^5:=by ring
       rw [this];exact (pow_pos h1 5).ne'
     have h0:(2:X)/(((k:X)+1)^3*(((k:X)+1)^2 - 0))=2*(1/((k:X)+1)^5):=by
       ring
     rw [← h0]
     exact hcont.tendsto.mono_left nhdsWithin_le_nhds
   have hlim:=tendsto_tsum_of_dominated_convergence hR_bound hpt (by
     have hmem:Ioc (0:X) (1/8)∈nhdsWithin (0:X) (Ioi 0) :=
       Ioc_mem_nhdsGT (by norm_num)
     filter_upwards [hmem] with t ht k
     have hk1:(1:X)≤(k:X)+1:=by linarith [cast_nonneg (α:=X) k]
     have hden_ge:1/2*((k:X)+1)^2≤((k:X)+1)^2 - t:=by nlinarith [ht.2]
     have hpos:0 < ((k:X)+1)^3*(((k:X)+1)^2 - t) :=
       mul_pos (pow_pos (by positivity) 3) (lt_of_lt_of_le (by positivity) hden_ge)
     rw [norm_of_nonneg (by positivity)]
     rw [div_le_iff₀ hpos]
     have h1:4*(1/((k:X)+1)^5)*(((k:X)+1)^3*(((k:X)+1)^2 - t)) ≥
         4*(1/((k:X)+1)^5)*(((k:X)+1)^3*(1/2*((k:X)+1)^2)):=by
       have:0≤4*(1/((k:X)+1)^5)*((k:X)+1)^3:=by positivity
       nlinarith
     have h2:4*(1/((k:X)+1)^5)*(((k:X)+1)^3*(1/2*((k:X)+1)^2))=2:=by
       have:(k:X)+1≠0:=by positivity
       field_simp;ring
     linarith)
   rwa [tsum_mul_left] at hlim
 have hagree:∀ᶠ t:X in nhdsWithin 0 (Ioi 0),
     (∑' k:ℕ,(L4_sym t k/(1 - t) - L4_sym 0 k/(1 - 0))/t) =
     (∑' k:ℕ,(2:X)/(((k:X)+1)^3*(((k:X)+1)^2 - t))):=by
   have hmem:Ioc (0:X) (1/8)∈nhdsWithin (0:X) (Ioi 0) :=
     Ioc_mem_nhdsGT (by norm_num)
   filter_upwards [hmem] with t ht
   have hsum_L:∀ s∈Icc (0:X) (1/8),Summable (fun k=>L4_sym s k/(1 - s)):=by
     intro s hs
     set y:=Real.sqrt s
     have hy2:y^2=s:=sq_sqrt hs.1
     have hy : |y| < 1/2:=by
       rw [abs_of_nonneg (Real.sqrt_nonneg s)]
       have:Real.sqrt s < Real.sqrt (1/4):=Real.sqrt_lt_sqrt hs.1 (by linarith [hs.2])
       have hsq:Real.sqrt (1/4:X)=1/2:=by
         rw [show (1/4:X)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
       linarith
     have hpos:=(wei_eq38 y hy).summable
     have hneg:=(wei_eq38 (-y) (by rwa [abs_neg])).summable
     have havg:Summable (L4_sym s):=by
       refine ((hpos.add hneg).div_const 2).congr (fun k=>?_)
       rw [← hy2,L4_sym_eq_avg y k (by linarith)]
     exact havg.div_const (1 - s)
   have hsum_R:∀ s∈Icc (0:X) (1/8),
       Summable (fun k:ℕ=>1/(((k:X)+1)*(((k:X)+1)^2 - s))):=by
     intro s hs
     refine Summable.of_nonneg_of_le (fun k=>by
       have hk1:(1:X)≤(k:X)+1:=by linarith [cast_nonneg (α:=X) k]
       have:0 < ((k:X)+1)^2 - s:=by nlinarith [hs.2]
       positivity) (fun k=>?_) ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left 2)
     have hk1:(1:X)≤(k:X)+1:=by linarith [cast_nonneg (α:=X) k]
     have hden:1/2*((k:X)+1)^2≤((k:X)+1)^2 - s:=by nlinarith [hs.2]
     have hpos:0 < ((k:X)+1)*(((k:X)+1)^2 - s) :=
       mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hden)
     rw [div_le_iff₀ hpos]
     have:2*(1/((k:X)+1)^3)*(((k:X)+1)*(((k:X)+1)^2 - s)) ≥
         2*(1/((k:X)+1)^3)*(((k:X)+1)*(1/2*((k:X)+1)^2)):=by
       have:0≤2*(1/((k:X)+1)^3)*((k:X)+1):=by positivity
       nlinarith
     have h2:2*(1/((k:X)+1)^3)*(((k:X)+1)*(1/2*((k:X)+1)^2))=1:=by
       have:(k:X)+1≠0:=by positivity
       field_simp
     linarith
   have hLt:=wei_eq38_sym_div ht.1.le (by linarith [ht.2])
   have hL0:=wei_eq38_sym_div le_rfl (by norm_num)
   rw [tsum_div_const,(hsum_L t ⟨ht.1.le,ht.2⟩).tsum_sub (hsum_L 0 ⟨le_rfl,by norm_num⟩),hLt,hL0]
   rw [← mul_sub,← (hsum_R t ⟨ht.1.le,ht.2⟩).tsum_sub (hsum_R 0 ⟨le_rfl,by norm_num⟩)]
   rw [← tsum_mul_left,← tsum_div_const]
   congr 1;ext k
   have hk1:(k:X)+1≠0:=by positivity
   have hne:((k:X)+1)^2 - t≠0:=by
     have:(1:X)≤(k:X)+1:=by linarith [cast_nonneg (α:=X) k]
     nlinarith [ht.2]
   have htne:t≠0:=ht.1.ne'
   have hne0:((k:X)+1)^2 - 0≠0:=by rw [sub_zero];positivity
   field_simp
   ring
 have heq_lim:(∑' k:ℕ,-(1/4:X)*t4 (k+1))=2*zeta5 :=
   tendsto_nhds_unique (hL_lim.congr' hagree) hR_lim
 have ht4_sum:Summable (fun k:ℕ=>-(1/4:X)*t4 (k+1)):=by
   refine Summable.of_norm_bounded hbound_sum (fun k=>?_)
   have hle:∀ᶠ t:X in nhdsWithin 0 (Ioi 0),
       ‖(L4_sym t k/(1 - t) - L4_sym 0 k/(1 - 0))/t‖ ≤
         2000*((k:X)+1)^2*(1/4:X)^k:=by
     filter_upwards [Ioc_mem_nhdsGT (show (0:X) < 1/8 by norm_num)] with t ht
     exact L4_div_slope_bound k ht.1 ht.2
   exact le_of_tendsto (hL_pt k).norm hle
 have ht4_s:Summable (fun k:ℕ=>t4 (k+1)):=by
   have h:=ht4_sum.mul_left (-4:X)
   refine h.congr (fun k=>by ring)
 rw [tsum_mul_left] at heq_lim
 have hval:(∑' k:ℕ,t4 (k+1))=-8*(riemannZeta 5).re:=by
   rw [riemannZeta_five_re];linarith
 rw [← hval]
 exact ht4_s.hasSum
end MO436279
-- Step proof (proverF2r for @YevhenDiachenko0): the copied theorem eq4 gives the HasSum; take its tsum.
theorem OMA.solution : OMA.R_mo_436279_R1.H1 := MO436279.eq4.tsum_eq
