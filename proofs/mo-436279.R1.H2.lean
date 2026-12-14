import OMAReductions.R_mo_436279_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-436279.lean (author @queelius)
-- The declarations below are copied from that merged proof (the dependency closure of MO436279.eq5 and MO436279.eq6), followed by this step's proof.
-- Every copied theorem/lemma is declared with `def` (same statement and proof) so that the checker elaborates them one at a time instead of in parallel, which keeps peak memory low.
-- Changed for memory only (statements unchanged), as in the merged-step proof of mo-436279.R1.H1: in P_om_sq_mul_pow5_eventually_anti some nlinarith calls get explicit hints and the final ring step is applied to generic atoms; in omega_step_S one field_simp and two ring steps are applied to generic atoms.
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
noncomputable def zeta3:X:=∑' n:ℕ,1/((n:X)+1)^3
noncomputable def zeta5:X:=∑' n:ℕ,1/((n:X)+1)^5
def summable_inv_nat_add_one_pow {p:ℕ} (hp:1 < p) :
   Summable (fun n:ℕ=>1/((n:X)+1)^p):=by
 have h1:Summable (fun n:ℕ=>1/(n:X)^p):=by
   simpa [one_div] using Real.summable_nat_pow_inv.mpr hp
 have h2:=(summable_nat_add_iff 1).mpr h1
 simpa [Nat.cast_add,Nat.cast_one] using h2
def riemannZeta_five_re:(riemannZeta 5).re=zeta5:=by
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
def tsum_odd_pow_five :
   (∑' n:ℕ,1/(2*(n:X)+1)^5)=31/32*zeta5:=by
 let f:ℕ → X:=fun n=>1/(n:X)^5
 have hs:Summable f:=by
   change Summable (fun n:ℕ=>1/(n:X)^5)
   simp only [one_div];exact Real.summable_nat_pow_inv.mpr (by norm_num:1 < 5)
 have hse:Summable (fun n:ℕ=>f (2*n)):=hs.comp_injective (fun _ _ h=>by omega)
 have hso:Summable (fun n:ℕ=>f (2*n+1)):=hs.comp_injective (fun _ _ h=>by omega)
 have hsplit:(∑' n:ℕ,f (2*n))+(∑' n:ℕ,f (2*n+1))=∑' n:ℕ,f n :=
   tsum_even_add_odd hse hso
 have heven:(∑' n:ℕ,f (2*n))=(1/32)*∑' n:ℕ,f n:=by
   rw [← tsum_mul_left]
   congr 1;ext n;dsimp only [f];push_cast;ring
 have h0:(∑' n:ℕ,f n)=zeta5:=by
   rw [hs.tsum_eq_zero_add]
   simp [f,zeta5,Nat.cast_add,Nat.cast_one]
 have hodd:(∑' n:ℕ,f (2*n+1))=∑' n:ℕ,1/(2*(n:X)+1)^5:=by
   congr 1;ext n;dsimp only [f];push_cast;ring
 rw [heven,h0,hodd] at hsplit
 linarith
def tsum_odd_pow_three :
   (∑' n:ℕ,1/(2*(n:X)+1)^3)=7/8*zeta3:=by
 let f:ℕ → X:=fun n=>1/(n:X)^3
 have hs:Summable f:=by
   change Summable (fun n:ℕ=>1/(n:X)^3)
   simp only [one_div];exact Real.summable_nat_pow_inv.mpr (by norm_num:1 < 3)
 have hse:Summable (fun n:ℕ=>f (2*n)):=hs.comp_injective (fun _ _ h=>by omega)
 have hso:Summable (fun n:ℕ=>f (2*n+1)):=hs.comp_injective (fun _ _ h=>by omega)
 have hsplit:(∑' n:ℕ,f (2*n))+(∑' n:ℕ,f (2*n+1))=∑' n:ℕ,f n :=
   tsum_even_add_odd hse hso
 have heven:(∑' n:ℕ,f (2*n))=(1/8)*∑' n:ℕ,f n:=by
   rw [← tsum_mul_left]
   congr 1;ext n;dsimp only [f];push_cast;ring
 have h0:(∑' n:ℕ,f n)=zeta3:=by
   rw [hs.tsum_eq_zero_add]
   simp [f,zeta3,Nat.cast_add,Nat.cast_one]
 have hodd:(∑' n:ℕ,f (2*n+1))=∑' n:ℕ,1/(2*(n:X)+1)^3:=by
   congr 1;ext n;dsimp only [f];push_cast;ring
 rw [heven,h0,hodd] at hsplit
 linarith
def tsum_inv_nat_add_one_sq_le_two :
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
def poch_zero (a:X):poch a 0=1:=by simp [poch]
def poch_succ (a:X) (k:ℕ):poch a (k+1)=poch a k*(a+(k:X)):=by
 simp [poch,Finset.prod_range_succ]
def poch_succ' (a:X) (k:ℕ):poch a (k+1)=a*poch (a+1) k:=by
 induction k with
 | zero=>simp [poch]
 | succ k ih =>
   rw [poch_succ,ih,poch_succ]
   push_cast;ring
def poch_add (a:X) (m n:ℕ):poch a (m+n)=poch a m*poch (a+m) n:=by
 induction n with
 | zero=>simp [poch_zero]
 | succ n ih =>
   rw [← Nat.add_assoc,poch_succ,ih,poch_succ]
   push_cast;ring
def poch_pos {a:X} (ha:0 < a) (k:ℕ):0 < poch a k:=by
 unfold poch
 refine Finset.prod_pos (fun j _=>?_)
 linarith [cast_nonneg (α:=X) j]
def poch_ne_zero {a:X} (ha:0 < a) (k:ℕ):poch a k≠0 :=
 (poch_pos ha k).ne'
def poch_one (k:ℕ):poch 1 k=(k.factorial:X):=by
 induction k with
 | zero=>simp [poch]
 | succ k ih =>
   rw [poch_succ,ih,factorial_succ]
   push_cast;ring
def poch_half (k:ℕ) :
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
def poch_three_halves (k:ℕ) :
   poch (3/2) k=2*poch (1/2) (k+1):=by
 have h:=poch_succ' (1/2:X) k
 have h1:(1/2:X)+1=3/2:=by norm_num
 rw [h1] at h
 linarith
def poch_one_div_three_halves (k:ℕ) :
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
def P_om_zero (a b c d e:X):P_om a b c d e 0=1:=by
 simp [P_om,poch_zero]
def P_om_pos {a b c d e:X} (h:ValidOm a b c d e) (k:ℕ):0 < P_om a b c d e k:=by
 unfold P_om
 exact div_pos (mul_pos (mul_pos (mul_pos (poch_pos h.hb k) (poch_pos h.hc k)) (poch_pos h.hd k)) (poch_pos h.he k))
   (mul_pos (mul_pos (mul_pos (poch_pos h.hab k) (poch_pos h.hac k)) (poch_pos h.had k)) (poch_pos h.hae k))
def P_om_succ (a b c d e:X) (k:ℕ) :
   P_om a b c d e (k+1) =
     P_om a b c d e k *
       ((b+k)*(c+k)*(d+k)*(e+k)) /
       ((1+a - b+k)*(1+a - c+k)*(1+a - d+k)*(1+a - e+k)):=by
 unfold P_om
 simp only [poch_succ,div_eq_mul_inv,mul_inv]
 ring
def hasDerivAt_const_sub_id (c t:X):HasDerivAt (fun r:X=>c - r) (-1) t:=by
 simpa using (hasDerivAt_id t).const_sub c
set_option maxHeartbeats 400000 in
def P_om_sq_mul_pow5_eventually_anti {a b c d e:X} (h:ValidOm a b c d e) :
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
def P_om_bound {a b c d e:X} (h:ValidOm a b c d e) :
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
def P_om_mul_quad_tendsto_zero {a b c d e:X} (h:ValidOm a b c d e) (A B:X) :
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
def summable_T_om {a b c d e:X} (h:ValidOm a b c d e) :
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
def Omega_perm_bc (a b c d e:X):Omega a b c d e=Omega a c b d e:=by
 unfold Omega T_om P_om;congr 1;ext k;ring
def Omega_perm_cd (a b c d e:X):Omega a b c d e=Omega a b d c e:=by
 unfold Omega T_om P_om;congr 1;ext k;ring
def Omega_perm_de (a b c d e:X):Omega a b c d e=Omega a b c e d:=by
 unfold Omega T_om P_om;congr 1;ext k;ring
set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
def omega_step_S {a b c d e:X}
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
def omega_step_L2 {a b c d e:X}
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
def evenPoch (a:X) (m:ℕ) (t:X):X :=
 ∏ j∈range m,((a+(j:X))^2 - t)
def evenPoch_eq_mul (a x:X) (m:ℕ) :
   evenPoch a m (x^2)=poch (a+x) m*poch (a - x) m:=by
 unfold evenPoch poch
 rw [← prod_mul_distrib]
 refine Finset.prod_congr rfl (fun j _=>by ring)
def evenPoch_zero (a:X) (m:ℕ):evenPoch a m 0=poch a m^2:=by
 unfold evenPoch poch
 simp only [sub_zero]
 rw [Finset.prod_pow]
def evenPoch_pos {a t:X} (ha:0 < a) (ht:t < a^2) (m:ℕ) :
   0 < evenPoch a m t:=by
 unfold evenPoch
 refine Finset.prod_pos (fun j _=>?_)
 have hj:(0:X) ≤ j:=cast_nonneg j
 nlinarith
def hasDerivAt_evenPoch (a:X) (m:ℕ) (t:X) (hpos:∀ j < m,(a+(j:X))^2 - t≠0) :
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
def hasDerivAt_evenPoch_zero {a:X} (ha:0 < a) (m:ℕ) :
   HasDerivAt (evenPoch a m)
     (-(poch a m^2)*∑ j∈range m,1/(a+(j:X))^2) 0:=by
 have h:=hasDerivAt_evenPoch a m 0 (fun j _=>by
   have hpos:0 < a+(j:X):=by linarith [cast_nonneg (α:=X) j]
   have:(a+(j:X))^2 - 0=(a+(j:X))^2:=by ring
   rw [this];exact (pow_pos hpos 2).ne')
 simpa [evenPoch_zero] using h
noncomputable def W5 (x:X) (m:ℕ):X :=
 (poch (1/2) m*poch (1/2 - x) m*poch (1/2+x) m) /
   (poch (3/2) m*poch (3/2 - x) m*poch (3/2+x) m)
def W5_zero (x:X):W5 x 0=1:=by simp [W5,poch_zero]
def W5_succ (x:X) (m:ℕ) :
   W5 x (m+1) =
     W5 x m*(((1/2+(m:X))*(1/2 - x+m)*(1/2+x+m)) /
       ((3/2+m)*(3/2 - x+m)*(3/2+x+m))):=by
 unfold W5
 simp only [poch_succ,div_eq_mul_inv,mul_inv]
 ring
def W5_closed (x:X) (hx : |x| < 1/4) (m:ℕ) :
   W5 x m=(1 - 4*x^2)/((2*(m:X)+1)*((2*(m:X)+1)^2 - 4*x^2)):=by
 have hx1:-(1/4) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/4:=(abs_lt.mp hx).2
 have h1:poch (1/2) m/poch (3/2) m=(1/2)/(1/2+(m:X)):=by
   have hs:=poch_succ (1/2:X) m
   have hs':=poch_succ' (1/2:X) m
   have h12:(1/2:X)+1=3/2:=by norm_num
   rw [h12] at hs'
   have hp:poch (3/2) m≠0:=poch_ne_zero (by norm_num) m
   have hne:(1/2:X)+(m:X)≠0:=by positivity
   rw [div_eq_div_iff hp hne];linarith
 have h2:poch (1/2 - x) m/poch (3/2 - x) m=(1/2 - x)/(1/2 - x+(m:X)):=by
   have hs:=poch_succ (1/2 - x) m
   have hs':=poch_succ' (1/2 - x) m
   have h12:(1/2 - x)+1=3/2 - x:=by ring
   rw [h12] at hs'
   have hp:poch (3/2 - x) m≠0:=poch_ne_zero (by linarith) m
   have hne:1/2 - x+(m:X)≠0:=by linarith [cast_nonneg (α:=X) m]
   rw [div_eq_div_iff hp hne];linarith
 have h3:poch (1/2+x) m/poch (3/2+x) m=(1/2+x)/(1/2+x+(m:X)):=by
   have hs:=poch_succ (1/2+x) m
   have hs':=poch_succ' (1/2+x) m
   have h12:(1/2+x)+1=3/2+x:=by ring
   rw [h12] at hs'
   have hp:poch (3/2+x) m≠0:=poch_ne_zero (by linarith) m
   have hne:1/2+x+(m:X)≠0:=by linarith [cast_nonneg (α:=X) m]
   rw [div_eq_div_iff hp hne];linarith
 have hrew:W5 x m =
     (poch (1/2) m/poch (3/2) m) *
     (poch (1/2 - x) m/poch (3/2 - x) m) *
     (poch (1/2+x) m/poch (3/2+x) m):=by unfold W5;ring
 rw [hrew,h1,h2,h3]
 have hm:(0:X) ≤ m:=cast_nonneg m
 have ha_eq:(1/2:X)+(m:X)=(2*(m:X)+1)/2:=by ring
 have hb_eq:1/2 - x+(m:X)=(2*(m:X)+1 - 2*x)/2:=by ring
 have hc_eq:1/2+x+(m:X)=(2*(m:X)+1+2*x)/2:=by ring
 have hd:2*(m:X)+1≠0:=by linarith
 have he:(2*(m:X)+1)^2 - 4*x^2=(2*(m:X)+1 - 2*x)*(2*(m:X)+1+2*x):=by ring
 have he1:2*(m:X)+1 - 2*x≠0:=by linarith
 have he2:2*(m:X)+1+2*x≠0:=by linarith
 rw [ha_eq,hb_eq,hc_eq,he]
 field_simp [hd,he1,he2]
 ring
def Omega_whipple_step_eq5 (x:X) (hx : |x| < 1/4) (m:ℕ) :
   Omega (3/2+m) (1+x) (1 - x) 1 (1/2+m) =
     2 +
     (((1/2+(m:X))*(1/2 - x+m)*(1/2+x+m)) /
       ((3/2+m)*(3/2 - x+m)*(3/2+x+m))) *
       Omega (3/2+(m+1:ℕ)) (1+x) (1 - x) 1 (1/2+(m+1:ℕ)):=by
 have hx1:-(1/4) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/4:=(abs_lt.mp hx).2
 set M:X:=(m:X)
 have hm:(0:X) ≤ M:=cast_nonneg m
 have hv1:ValidOm (3/2+M) (1+x) (1 - x) 1 (1/2+M) :=
   ⟨by linarith,by linarith,by linarith,by norm_num,by linarith,
    by linarith,by linarith,by linarith,by linarith,by linarith⟩
 have hv2:ValidOm (3/2+M+1) (1+x) (1 - x) 1 (1/2+M+1) :=
   ⟨by linarith,by linarith,by linarith,by norm_num,by linarith,
    by linarith,by linarith,by linarith,by linarith,by linarith⟩
 have hS:=omega_step_S hv1 hv2
 have hcast1:(3/2:X)+((m+1:ℕ):X)=3/2+M+1:=by push_cast;dsimp [M];ring
 have hcast2:(1/2:X)+((m+1:ℕ):X)=1/2+M+1:=by push_cast;dsimp [M];ring
 rw [hcast1,hcast2,hS]
 have hd1:1+2*(3/2+M) - (1+x) - (1 - x) - 1 - (1/2+M)=1/2+M:=by ring
 have hd2:1+(3/2+M) - (1+x)=3/2 - x+M:=by ring
 have hd3:1+(3/2+M) - (1 - x)=3/2+x+M:=by ring
 have hd4:1+(3/2+M) - 1=3/2+M:=by ring
 have hd5:1+(3/2+M) - (1+x) - (1 - x)=1/2+M:=by ring
 have hd6:1+(3/2+M) - (1+x) - 1=1/2 - x+M:=by ring
 have hd7:1+(3/2+M) - (1 - x) - 1=1/2+x+M:=by ring
 have hd8:1+2*(3/2+M) - (1+x) - (1 - x) - 1=1+2*M:=by ring
 have hd9:3/2+M - (1/2+M)=1:=by ring
 rw [hd1,hd5,hd6,hd7,hd8,hd9,hd2,hd3,hd4]
 have ha:(1/2:X)+M≠0:=by linarith
 have hb:(3/2:X)+M≠0:=by linarith
 have hc:3/2 - x+M≠0:=by linarith
 have hd:3/2+x+M≠0:=by linarith
 have hc1:(1+2*M)*1/(1/2+M)=2:=by field_simp
 have hc2:(1/2+M)*(1/2+M)*(1/2 - x+M)*(1/2+x+M) /
     ((3/2 - x+M)*(3/2+x+M)*(3/2+M)*(1/2+M)) =
     (1/2+M)*(1/2 - x+M)*(1/2+x+M) /
       ((3/2+M)*(3/2 - x+M)*(3/2+x+M)):=by
   field_simp
 rw [hc1,hc2]
def Omega_whipple_bound_eq5 (x:X) (hx : |x| < 1/4) (m:ℕ) (hm1:1 ≤ m) :
   0 ≤ Omega (3/2+m) (1+x) (1 - x) 1 (1/2+m) ∧
   Omega (3/2+m) (1+x) (1 - x) 1 (1/2+m)≤10*((m:X)+1):=by
 have hx1:-(1/4) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/4:=(abs_lt.mp hx).2
 have hm:(1:X) ≤ m:=by exact_mod_cast hm1
 set a:=(3/2:X)+m
 have hv:ValidOm a (1+x) (1 - x) 1 (1/2+m) :=
   ⟨by dsimp [a];linarith,by linarith,by linarith,by norm_num,by linarith,
    by dsimp [a];linarith,by dsimp [a];linarith,by dsimp [a];linarith,by dsimp [a];linarith,
    by dsimp [a];linarith⟩
 have hP_le:∀ k:ℕ,P_om a (1+x) (1 - x) 1 (1/2+m) k≤1/((k:X)+1)^3:=by
   intro k
   induction k with
   | zero=>simp [P_om_zero]
   | succ k ih =>
     rw [P_om_succ]
     have hk:(0:X) ≤ k:=cast_nonneg k
     have hden_pos:0 < (1+a - (1+x)+k)*(1+a - (1 - x)+k) *
         (1+a - 1+k)*(1+a - (1/2+m)+k):=by
       have h1:0 < 1+a - (1+x)+k:=by dsimp [a];linarith
       have h2:0 < 1+a - (1 - x)+k:=by dsimp [a];linarith
       have h3:0 < 1+a - 1+k:=by dsimp [a];linarith
       have h4:0 < 1+a - (1/2+m)+k:=by dsimp [a];linarith
       positivity
     have hrat:(1+x+k)*(1 - x+k)*(1+k)*(1/2+m+k) /
         ((1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k)*(1+a - (1/2+m)+k)) ≤
         ((k:X)+1)^3/((k:X)+2)^3:=by
       rw [div_le_div_iff₀ hden_pos (by positivity)]
       have h1:(1+x+(k:X))*(1 - x+k)≤((k:X)+1)^2:=by nlinarith [sq_nonneg x]
       have h2:((k:X)+2)^2≤(1+a - (1+x)+k)*(1+a - (1 - x)+k):=by
         dsimp [a];nlinarith [sq_nonneg x]
       have h3:(1/2+(m:X)+k)≤1+a - 1+k:=by dsimp [a];linarith
       have h4:1+a - (1/2+(m:X))+k=(k:X)+2:=by dsimp [a];ring
       have hnum:(1+x+(k:X))*(1 - x+k)*(1+k)*(1/2+m+k) ≤
           ((k:X)+1)^3*(1/2+m+k):=by
         have:0≤(1+(k:X))*(1/2+m+k):=by positivity
         calc (1+x+(k:X))*(1 - x+k)*(1+k)*(1/2+m+k)
             = ((1+x+(k:X))*(1 - x+k))*((1+k)*(1/2+m+k)):=by ring
           _≤((k:X)+1)^2*((1+k)*(1/2+m+k)):=mul_le_mul_of_nonneg_right h1 this
           _ = ((k:X)+1)^3*(1/2+m+k):=by ring
       have hden:((k:X)+2)^3*(1/2+m+k) ≤
           (1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k)*(1+a - (1/2+m)+k):=by
         rw [h4]
         have ha:((k:X)+2)^2*(1/2+m+k) ≤
             (1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k) :=
           mul_le_mul h2 h3 (by positivity) (by
             have:0 < 1+a - (1+x)+k:=by dsimp [a];linarith
             have:0 < 1+a - (1 - x)+k:=by dsimp [a];linarith
             positivity)
         calc ((k:X)+2)^3*(1/2+m+k)
             = (((k:X)+2)^2*(1/2+m+k))*((k:X)+2):=by ring
           _≤((1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k))*((k:X)+2) :=
               mul_le_mul_of_nonneg_right ha (by positivity)
       calc (1+x+(k:X))*(1 - x+k)*(1+k)*(1/2+m+k)*((k:X)+2)^3
           ≤ ((k:X)+1)^3*(1/2+m+k)*((k:X)+2)^3 :=
             mul_le_mul_of_nonneg_right hnum (by positivity)
         _ = (((k:X)+2)^3*(1/2+m+k))*((k:X)+1)^3:=by ring
         _≤(1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k) *
             (1+a - (1/2+m)+k)*((k:X)+1)^3 :=
             mul_le_mul_of_nonneg_right hden (by positivity)
         _ = ((k:X)+1)^3*((1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k) *
             (1+a - (1/2+m)+k)):=by ring
     calc P_om a (1+x) (1 - x) 1 (1/2+m) k *
             ((1+x+k)*(1 - x+k)*(1+k)*(1/2+m+k)) /
             ((1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k)*(1+a - (1/2+m)+k))
         = P_om a (1+x) (1 - x) 1 (1/2+m) k *
             (((1+x+k)*(1 - x+k)*(1+k)*(1/2+m+k)) /
             ((1+a - (1+x)+k)*(1+a - (1 - x)+k)*(1+a - 1+k)*(1+a - (1/2+m)+k))):=by ring
       _≤(1/((k:X)+1)^3)*(((k:X)+1)^3/((k:X)+2)^3) :=
           mul_le_mul ih hrat (div_nonneg (by
             have:0 < 1+x+(k:X):=by linarith
             have:0 < 1 - x+(k:X):=by linarith
             positivity) hden_pos.le) (by positivity)
       _ = 1/(((k+1:ℕ):X)+1)^3:=by
           push_cast
           have:((k:X)+1)^3≠0:=by positivity
           field_simp
           ring
 constructor
 · exact tsum_nonneg (fun k=>by
     unfold T_om;exact mul_nonneg (by dsimp [a];linarith [cast_nonneg (α:=X) k]) (P_om_pos hv k).le)
 · have hbound:∀ k:ℕ,T_om a (1+x) (1 - x) 1 (1/2+m) k ≤
       3*((m:X)+1)*(1/((k:X)+1)^2):=by
     intro k;unfold T_om
     have hlin:a+2*(k:X)≤3*((m:X)+1)*((k:X)+1):=by
       dsimp [a];nlinarith [cast_nonneg (α:=X) k]
     calc (a+2*(k:X))*P_om a (1+x) (1 - x) 1 (1/2+m) k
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
   have hmul:3*((m:X)+1)*(∑' k:ℕ,1/((k:X)+1)^2)≤3*((m:X)+1)*2 :=
     mul_le_mul_of_nonneg_left h2 (by positivity)
   linarith
def wei_eq_lla (x:X) (hx : |x| < 1/4) :
   2*Omega (3/2) (1/2) (1+x) (1 - x) 1 =
     4*(1 - 4*x^2)*∑' m:ℕ,1/((2*(m:X)+1)*((2*(m:X)+1)^2 - 4*x^2)):=by
 have hperm:Omega (3/2) (1/2) (1+x) (1 - x) 1=Omega (3/2) (1+x) (1 - x) 1 (1/2):=by
   rw [Omega_perm_bc,Omega_perm_cd,Omega_perm_de]
 rw [hperm]
 have hpart:∀ N:ℕ,
     Omega (3/2) (1+x) (1 - x) 1 (1/2) =
       (∑ m∈range N,2*W5 x m) +
       W5 x N*Omega (3/2+N) (1+x) (1 - x) 1 (1/2+N):=by
   intro N
   induction N with
   | zero=>simp [W5_zero]
   | succ N ih =>
     rw [sum_range_succ,ih,Omega_whipple_step_eq5 x hx N,mul_add,← mul_assoc,← W5_succ]
     ring
 have hx1:-(1/4) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/4:=(abs_lt.mp hx).2
 have hW_pos:∀ m:ℕ,0 ≤ W5 x m:=by
   intro m;rw [W5_closed x hx m]
   have h1:0 < 1 - 4*x^2:=by nlinarith
   have h2:0 < (2*(m:X)+1)^2 - 4*x^2:=by nlinarith [cast_nonneg (α:=X) m]
   positivity
 have hW_le:∀ m:ℕ,W5 x m≤2/((m:X)+1)^3:=by
   intro m;rw [W5_closed x hx m]
   have hm:(0:X) ≤ m:=cast_nonneg m
   have hden_pos:0 < (2*(m:X)+1)*((2*(m:X)+1)^2 - 4*x^2):=by
     have:0 < (2*(m:X)+1)^2 - 4*x^2:=by nlinarith
     positivity
   rw [div_le_div_iff₀ hden_pos (by positivity)]
   have h1:1 - 4*x^2≤1:=by nlinarith
   have h2:1/2*((m:X)+1)^3≤(2*(m:X)+1)*((2*(m:X)+1)^2 - 4*x^2):=by
     have ha:(2*(m:X)+1)^2 - 4*x^2≥3/4*((m:X)+1)^2:=by nlinarith
     have hb:(2*(m:X)+1)≥(m:X)+1:=by linarith
     have hc:=mul_le_mul hb ha (by positivity) (by positivity)
     nlinarith [pow_nonneg (show (0:X)≤(m:X)+1 by positivity) 3]
   nlinarith [pow_nonneg (show (0:X)≤(m:X)+1 by positivity) 3]
 have hW_sum:Summable (fun m=>2*W5 x m):=by
   refine Summable.of_nonneg_of_le (fun m=>by linarith [hW_pos m]) (fun m=>?_)
     ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left 4)
   calc 2*W5 x m≤2*(2/((m:X)+1)^3):=by linarith [hW_le m]
     _ = 4*(1/((m:X)+1)^3):=by ring
 have hrem:Tendsto (fun N:ℕ=>W5 x N*Omega (3/2+N) (1+x) (1 - x) 1 (1/2+N)) atTop (nhds 0):=by
   refine squeeze_zero' (g:=fun N:ℕ=>20/((N:X)+1)^2) ?_ ?_ ?_
   · filter_upwards [eventually_ge_atTop 1] with N hN
     exact mul_nonneg (hW_pos N) (Omega_whipple_bound_eq5 x hx N hN).1
   · filter_upwards [eventually_ge_atTop 1] with N hN
     calc W5 x N*Omega (3/2+N) (1+x) (1 - x) 1 (1/2+N)
         ≤ (2/((N:X)+1)^3)*(10*((N:X)+1)) :=
           mul_le_mul (hW_le N) (Omega_whipple_bound_eq5 x hx N hN).2
             (Omega_whipple_bound_eq5 x hx N hN).1 (by positivity)
       _ = 20/((N:X)+1)^2:=by
           have:(N:X)+1≠0:=by positivity
           field_simp
           ring
   · have h1:=((summable_inv_nat_add_one_pow (by norm_num:1 < 2)).mul_left 20).tendsto_atTop_zero
     refine h1.congr (fun N=>by ring)
 have hhas:HasSum (fun m=>2*W5 x m) (Omega (3/2) (1+x) (1 - x) 1 (1/2)):=by
   rw [hasSum_iff_tendsto_nat_of_nonneg (fun m=>by linarith [hW_pos m])]
   have hsub:(fun N:ℕ=>∑ m∈range N,2*W5 x m) =
       (fun N:ℕ=>Omega (3/2) (1+x) (1 - x) 1 (1/2) -
         W5 x N*Omega (3/2+N) (1+x) (1 - x) 1 (1/2+N)):=by
     ext N;linarith [hpart N]
   rw [hsub]
   simpa using tendsto_const_nhds.sub hrem
 rw [← hhas.tsum_eq,← tsum_mul_left,← tsum_mul_left]
 congr 1;ext m
 rw [W5_closed x hx m]
 ring
noncomputable def B5 (t:X) (k:ℕ):X :=
 (3+4*(k:X))+2*(((k:X)+1)^2 - t)/(1+2*(k:X))
noncomputable def M5 (t:X) (k:ℕ):X :=
 (-1/4:X)^k *
   (evenPoch 1 k t^2*poch 1 k) /
   (evenPoch (3/2) k t*poch (1/2) k*poch (3/2) k^2)
noncomputable def L5 (t:X) (k:ℕ):X:=M5 t k*B5 t k
def M5_zero (t:X):M5 t 0=1:=by simp [M5,evenPoch,poch_zero]
def M5_succ (t:X) (k:ℕ) :
   M5 t (k+1) =
     M5 t k*(-((((k:X)+1)^2 - t)^2*((k:X)+1)) /
       (4*((3/2+(k:X))^2 - t)*(1/2+(k:X))*(3/2+(k:X))^2)):=by
 unfold M5 evenPoch
 simp only [pow_succ,poch_succ,Finset.prod_range_succ,div_eq_mul_inv,mul_inv]
 ring
def M5_abs_le {t:X} (ht0:0 ≤ t) (ht1:t≤1/16) (k:ℕ) :
   |M5 t k| ≤ (1/2:X)^k:=by
 induction k with
 | zero=>simp [M5_zero]
 | succ k ih =>
   rw [M5_succ,abs_mul,pow_succ (1/2:X) k]
   refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg (by norm_num) k)
   have hk:(0:X) ≤ k:=cast_nonneg k
   have hnum_pos:0 < (((k:X)+1)^2 - t)^2*((k:X)+1):=by
     have:0 < ((k:X)+1)^2 - t:=by nlinarith
     positivity
   have hden_pos:0 < 4*((3/2+(k:X))^2 - t)*(1/2+(k:X))*(3/2+(k:X))^2:=by
     have:0 < (3/2+(k:X))^2 - t:=by nlinarith
     positivity
   rw [abs_div,abs_neg,abs_of_pos hnum_pos,abs_of_pos hden_pos,div_le_iff₀ hden_pos]
   have h1:((k:X)+1)^2 - t≤((k:X)+1)^2:=by linarith
   have h1sq:(((k:X)+1)^2 - t)^2≤((k:X)+1)^4:=by
     have:=pow_le_pow_left₀ (by nlinarith:0≤((k:X)+1)^2 - t) h1 2
     simpa [← pow_mul] using this
   have h2:((k:X)+1)^2≤(3/2+(k:X))^2 - t:=by nlinarith
   have h3:((k:X)+1)^3≤2*(1/2+(k:X))*(3/2+(k:X))^2:=by nlinarith
   have hmul:((k:X)+1)^5≤2*(1/2+(k:X))*(3/2+(k:X))^2*((3/2+(k:X))^2 - t):=by
     calc ((k:X)+1)^5=((k:X)+1)^3*((k:X)+1)^2:=by ring
       _≤(2*(1/2+(k:X))*(3/2+(k:X))^2)*((3/2+(k:X))^2 - t) :=
         mul_le_mul h3 h2 (by positivity) (by positivity)
   nlinarith
def wei_eq_kk_step (x:X) (hx : |x| < 1/4) (m:ℕ) :
   2*Omega (3/2+2*m) (1/2) (1+x+m) (1 - x+m) (1+m) =
     B5 (x^2) m +
     (-((((m:X)+1)^2 - x^2)^2*((m:X)+1)) /
       (4*((3/2+(m:X))^2 - x^2)*(1/2+(m:X))*(3/2+(m:X))^2)) *
       (2*Omega (3/2+2*(m+1:ℕ)) (1/2) (1+x+(m+1:ℕ)) (1 - x+(m+1:ℕ)) (1+(m+1:ℕ))):=by
 have hx1:-(1/4) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/4:=(abs_lt.mp hx).2
 set M:X:=(m:X)
 have hm:0 ≤ M:=cast_nonneg m
 have hv0:ValidOm (3/2+2*M) (1/2) (1+x+M) (1 - x+M) (1+M) :=
   ⟨by linarith,by norm_num,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith,by linarith⟩
 have hv1:ValidOm (3/2+2*M+1) (1/2) (1+x+M) (1 - x+M) (1+M+1) :=
   ⟨by linarith,by norm_num,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith,by linarith⟩
 have hv2:ValidOm (3/2+2*M+1+1) (1/2) (1+x+M+1) (1 - x+M+1) (1+M+1) :=
   ⟨by linarith,by norm_num,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith,by linarith⟩
 have hS:=omega_step_S hv0 hv1
 have hL2:=omega_step_L2 hv1 hv2 (by linarith)
 have hc1:(3/2:X)+2*((m+1:ℕ):X)=3/2+2*M+1+1:=by push_cast;ring
 have hc2:1+x+((m+1:ℕ):X)=1+x+M+1:=by push_cast;ring
 have hc3:1 - x+((m+1:ℕ):X)=1 - x+M+1:=by push_cast;ring
 have hc4:(1:X)+((m+1:ℕ):X)=1+M+1:=by push_cast;ring
 rw [hc1,hc2,hc3,hc4,hS,hL2]
 unfold B5
 have hr1:1+2*(3/2+2*M) - 1/2 - (1+x+M) - (1 - x+M) - (1+M)=1/2+M:=by ring
 have hr2:1+(3/2+2*M) - 1/2=2+2*M:=by ring
 have hr3:1+(3/2+2*M) - (1+x+M)=3/2 - x+M:=by ring
 have hr4:1+(3/2+2*M) - (1 - x+M)=3/2+x+M:=by ring
 have hr5:3/2+2*M+1 - (1+x+M) - (1 - x+M)=1/2:=by ring
 have hr6:1+(3/2+2*M+1) - 1/2=3+2*M:=by ring
 have hr7:1+(3/2+2*M+1) - (1+M+1)=3/2+M:=by ring
 rw [hr1,hr2,hr3,hr4,hr5,hr6,hr7]
 have hd1:(1/2:X)+M≠0:=by linarith
 have hd2:2+2*M≠0:=by linarith
 have hd3:3/2 - x+M≠0:=by linarith
 have hd4:3/2+x+M≠0:=by linarith
 have hd5:3+2*M≠0:=by linarith
 have hd6:3/2+M≠0:=by linarith
 have hd7:1+2*M≠0:=by linarith
 have hd8:(3/2+M)^2 - x^2≠0:=by nlinarith
 have hp1 :
     2*((1+2*(3/2+2*M) - 1/2 - (1+x+M) - (1 - x+M))*(3/2+2*M - (1+M))/(1/2+M) +
       (1+M)*(1+(3/2+2*M) - 1/2 - (1+x+M)) *
         (1+(3/2+2*M) - 1/2 - (1 - x+M)) *
         (1+(3/2+2*M) - (1+x+M) - (1 - x+M)) /
         ((2+2*M)*(3/2 - x+M)*(3/2+x+M)*(1/2+M)) *
         ((3/2+2*M+1 - (1+x+M))*(3/2+2*M+1 - (1 - x+M))/(1/2))) =
     (3+4*M)+2*((M+1)^2 - x^2)/(1+2*M):=by
   have hn1:3/2+2*M+1 - (1+x+M)=3/2 - x+M:=by ring
   have hn2:3/2+2*M+1 - (1 - x+M)=3/2+x+M:=by ring
   have hm1:(1/2:X)+M=(1+2*M)/2:=by ring
   have hm2:2+2*M=2*(1+M):=by ring
   have h1M:1+M≠0:=by linarith
   rw [hn1,hn2,hm1,hm2]
   set p:=3/2 - x+M
   set q:=3/2+x+M
   have hp0:p≠0:=hd3
   have hq0:q≠0:=hd4
   field_simp [hp0,hq0,hd7,h1M]
   ring
 have hp2 :
     (1+M)*(1+(3/2+2*M) - 1/2 - (1+x+M)) *
         (1+(3/2+2*M) - 1/2 - (1 - x+M)) *
         (1+(3/2+2*M) - (1+x+M) - (1 - x+M)) /
         ((2+2*M)*(3/2 - x+M)*(3/2+x+M)*(1/2+M)) *
       (-((1+x+M)*(1 - x+M)*(1+(3/2+2*M+1) - 1/2 - (1+M+1)) /
           ((1/2)*(3+2*M)*(3/2+M)))) =
     -(((M+1)^2 - x^2)^2*(M+1)) /
       (4*((3/2+M)^2 - x^2)*(1/2+M)*(3/2+M)^2):=by
   have hfac:(3/2+M)^2 - x^2=(3/2 - x+M)*(3/2+x+M):=by ring
   rw [hfac]
   field_simp;ring
 linear_combination hp1+2*Omega (3/2+2*M+1+1) (1/2) (1+x+M+1) (1 - x+M+1) (1+M+1)*hp2
def Omega5_bound (x:X) (hx : |x| < 1/4) (m:ℕ) (hm1:1 ≤ m) :
   0 ≤ Omega (3/2+2*m) (1/2) (1+x+m) (1 - x+m) (1+m) ∧
   Omega (3/2+2*m) (1/2) (1+x+m) (1 - x+m) (1+m)≤10*((m:X)+1):=by
 have hx1:-(1/4) < x:=(abs_lt.mp hx).1
 have hx2:x < 1/4:=(abs_lt.mp hx).2
 have hm:(1:X) ≤ m:=by exact_mod_cast hm1
 set a:=(3/2:X)+2*m
 have hv:ValidOm a (1/2) (1+x+m) (1 - x+m) (1+m) :=
   ⟨by dsimp [a];linarith,by norm_num,by linarith,by linarith,by linarith,
    by dsimp [a];linarith,by dsimp [a];linarith,by dsimp [a];linarith,by dsimp [a];linarith,
    by dsimp [a];linarith⟩
 have hP_le:∀ k:ℕ,P_om a (1/2) (1+x+m) (1 - x+m) (1+m) k≤1/((k:X)+1)^3:=by
   intro k
   induction k with
   | zero=>simp [P_om_zero]
   | succ k ih =>
     rw [P_om_succ]
     have hk:(0:X) ≤ k:=cast_nonneg k
     have hden_pos:0 < (1+a - 1/2+k)*(1+a - (1+x+m)+k) *
         (1+a - (1 - x+m)+k)*(1+a - (1+m)+k):=by
       have h1p:0 < 1+a - 1/2+k:=by dsimp [a];linarith
       have h2p:0 < 1+a - (1+x+m)+k:=by dsimp [a];linarith
       have h3p:0 < 1+a - (1 - x+m)+k:=by dsimp [a];linarith
       have h4p:0 < 1+a - (1+m)+k:=by dsimp [a];linarith
       positivity
     have hrat:(1/2+k)*(1+x+m+k)*(1 - x+m+k)*(1+m+k) /
         ((1+a - 1/2+k)*(1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k)*(1+a - (1+m)+k)) ≤
         ((k:X)+1)^3/((k:X)+2)^3:=by
       rw [div_le_div_iff₀ hden_pos (by positivity)]
       have h1:(1+x+(m:X)+k)*(1 - x+m+k)≤(1+m+k)^2:=by
         have:(1+m+k)^2 - (1+x+(m:X)+k)*(1 - x+m+k)=x^2:=by ring
         nlinarith [sq_nonneg x]
       have h2:(3/2+(m:X)+k)^2 - 1/16 ≤
           (1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k):=by
         have:(1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k) -
             ((3/2+(m:X)+k)^2 - 1/16)=1/16 - x^2:=by dsimp [a];ring
         nlinarith [sq_nonneg x]
       have h3:1+a - 1/2+k=2+2*(m:X)+k:=by dsimp [a];ring
       have h4:1+a - (1+m)+k=3/2+(m:X)+k:=by dsimp [a];ring
       have hfa:(1+(m:X)+k)*(k+2)≤(2+2*m+k)*(k+1):=by nlinarith
       have hfb:(1/2+k)*(1+(m:X)+k)^2*(k+2)^2 ≤
           ((3/2+(m:X)+k)^2 - 1/16)*(3/2+m+k)*(k+1)^2:=by
         set u:X:=(m:X) - 1
         have hu:0 ≤ u:=by linarith
         have hm_eq:(m:X)=u+1:=by dsimp [u];ring
         rw [hm_eq]
         have hid :
             ((3/2+(u+1)+k)^2 - 1/16)*(3/2+(u+1)+k)*(k+1)^2 -
             (1/2+k)*(1+(u+1)+k)^2*(k+2)^2 =
             (239/32+141/8*k+523/32*k^2+107/16*k^3+k^4) +
             u*(171/16+195/8*k+347/16*k^2+8*k^3+k^4) +
             u^2*(11/2+12*k+9*k^2+2*k^3) +
             u^3*(k+1)^2:=by ring
         have hnn:0≤(239/32+141/8*k+523/32*k^2+107/16*k^3+k^4) +
             u*(171/16+195/8*k+347/16*k^2+8*k^3+k^4) +
             u^2*(11/2+12*k+9*k^2+2*k^3) +
             u^3*(k+1)^2:=by positivity
         linarith
       have hprod:=mul_le_mul hfa hfb
         (show 0≤(1/2+k)*(1+(m:X)+k)^2*(k+2)^2 by positivity)
         (show 0≤(2+2*(m:X)+k)*(k+1) by positivity)
       have hnum:(1/2+k)*(1+x+(m:X)+k)*(1 - x+m+k)*(1+m+k) ≤
           (1/2+k)*(1+m+k)^3:=by
         calc (1/2+k)*(1+x+(m:X)+k)*(1 - x+m+k)*(1+m+k)
             = ((1/2+k)*(1+m+k))*((1+x+(m:X)+k)*(1 - x+m+k)):=by ring
           _≤((1/2+k)*(1+m+k))*(1+m+k)^2 :=
               mul_le_mul_of_nonneg_left h1 (by positivity)
           _ = (1/2+k)*(1+m+k)^3:=by ring
       have hden:(2+2*(m:X)+k)*((3/2+m+k)^2 - 1/16)*(3/2+m+k) ≤
           (1+a - 1/2+k)*(1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k)*(1+a - (1+m)+k):=by
         rw [h3,h4]
         calc (2+2*(m:X)+k)*((3/2+m+k)^2 - 1/16)*(3/2+m+k)
             = ((2+2*(m:X)+k)*(3/2+m+k))*((3/2+m+k)^2 - 1/16):=by ring
           _≤((2+2*(m:X)+k)*(3/2+m+k)) *
                 ((1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k)) :=
               mul_le_mul_of_nonneg_left h2 (by positivity)
           _ = (2+2*(m:X)+k)*(1+a - (1+x+m)+k) *
                 (1+a - (1 - x+m)+k)*(3/2+m+k):=by ring
       calc (1/2+k)*(1+x+(m:X)+k)*(1 - x+m+k)*(1+m+k)*(k+2)^3
           ≤ (1/2+k)*(1+m+k)^3*(k+2)^3 :=
             mul_le_mul_of_nonneg_right hnum (by positivity)
         _ = ((1+m+k)*(k+2))*((1/2+k)*(1+m+k)^2*(k+2)^2):=by ring
         _≤((2+2*m+k)*(k+1))*(((3/2+m+k)^2 - 1/16)*(3/2+m+k)*(k+1)^2):=hprod
         _ = (2+2*m+k)*((3/2+m+k)^2 - 1/16)*(3/2+m+k)*(k+1)^3:=by ring
         _≤(1+a - 1/2+k)*(1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k) *
             (1+a - (1+m)+k)*(k+1)^3 :=
             mul_le_mul_of_nonneg_right hden (by positivity)
         _ = ((k:X)+1)^3*((1+a - 1/2+k)*(1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k) *
             (1+a - (1+m)+k)):=by ring
     calc P_om a (1/2) (1+x+m) (1 - x+m) (1+m) k *
             ((1/2+k)*(1+x+m+k)*(1 - x+m+k)*(1+m+k)) /
             ((1+a - 1/2+k)*(1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k)*(1+a - (1+m)+k))
         = P_om a (1/2) (1+x+m) (1 - x+m) (1+m) k *
             (((1/2+k)*(1+x+m+k)*(1 - x+m+k)*(1+m+k)) /
             ((1+a - 1/2+k)*(1+a - (1+x+m)+k)*(1+a - (1 - x+m)+k)*(1+a - (1+m)+k))):=by ring
       _≤(1/((k:X)+1)^3)*(((k:X)+1)^3/((k:X)+2)^3) :=
           mul_le_mul ih hrat (div_nonneg (by
             have:0 < 1+x+(m:X)+k:=by linarith
             have:0 < 1 - x+(m:X)+k:=by linarith
             positivity) hden_pos.le) (by positivity)
       _ = 1/(((k+1:ℕ):X)+1)^3:=by
           push_cast
           have:((k:X)+1)^3≠0:=by positivity
           field_simp
           ring
 constructor
 · exact tsum_nonneg (fun k=>by
     unfold T_om;exact mul_nonneg (by dsimp [a];linarith [cast_nonneg (α:=X) k]) (P_om_pos hv k).le)
 · have hbound:∀ k:ℕ,T_om a (1/2) (1+x+m) (1 - x+m) (1+m) k ≤
       3*((m:X)+1)*(1/((k:X)+1)^2):=by
     intro k;unfold T_om
     have hlin:a+2*(k:X)≤3*((m:X)+1)*((k:X)+1):=by
       dsimp [a];nlinarith [cast_nonneg (α:=X) k]
     calc (a+2*(k:X))*P_om a (1/2) (1+x+m) (1 - x+m) (1+m) k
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
   have hmul:3*((m:X)+1)*(∑' k:ℕ,1/((k:X)+1)^2)≤3*((m:X)+1)*2 :=
     mul_le_mul_of_nonneg_left h2 (by positivity)
   linarith
def wei_eq315_div {t:X} (ht0:0 ≤ t) (ht1:t≤1/32) :
   (∑' k:ℕ,L5 t k/(1 - 4*t)) =
     4*∑' m:ℕ,1/((2*(m:X)+1)*((2*(m:X)+1)^2 - 4*t)):=by
 set x:=Real.sqrt t
 have hx2:x^2=t:=sq_sqrt ht0
 have hx : |x| < 1/4:=by
   rw [abs_of_nonneg (Real.sqrt_nonneg t)]
   have h1:Real.sqrt t < Real.sqrt (1/16):=Real.sqrt_lt_sqrt ht0 (by linarith)
   have h2:Real.sqrt (1/16:X)=1/4:=by
     rw [show (1/16:X)=(1/4)^2 by norm_num,sqrt_sq (by norm_num)]
   linarith
 have hpart:∀ N:ℕ,
     2*Omega (3/2) (1/2) (1+x) (1 - x) 1 =
       (∑ k∈range N,L5 t k) +
       M5 t N*(2*Omega (3/2+2*N) (1/2) (1+x+N) (1 - x+N) (1+N)):=by
   intro N
   induction N with
   | zero=>simp [M5_zero]
   | succ N ih =>
     rw [sum_range_succ,ih,wei_eq_kk_step x hx N,hx2]
     have hL:L5 t N=M5 t N*B5 t N:=rfl
     rw [mul_add,← hL,← mul_assoc,← M5_succ]
     ring
 have hB_le:∀ k:ℕ,|B5 t k| ≤ 8*((k:X)+1):=by
   intro k;unfold B5
   have hk:(0:X) ≤ k:=cast_nonneg k
   have h1:0≤2*(((k:X)+1)^2 - t)/(1+2*(k:X)):=by
     have:0≤((k:X)+1)^2 - t:=by nlinarith
     positivity
   rw [abs_of_nonneg (by linarith)]
   have h2:2*(((k:X)+1)^2 - t)/(1+2*(k:X))≤2*((k:X)+1):=by
     rw [div_le_iff₀ (by positivity)]
     nlinarith
   linarith
 have hgeom:Summable (fun k:ℕ=>8*((k:X)+1)*(1/2:X)^k):=by
   have h1:=summable_geometric_of_lt_one (by norm_num:(0:X)≤3/4) (by norm_num:(3/4:X) < 1)
   refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun k=>?_) (h1.mul_left 32)
   have h32:(k:X)+1≤4*(3/2:X)^k:=by
     induction k with
     | zero=>norm_num
     | succ k ih =>
       by_cases hk0:k=0
       · subst hk0;norm_num
       · have hk1:(1:X) ≤ k:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
         rw [pow_succ (3/2:X) k]
         push_cast
         nlinarith
   have hdiv:(1/2:X)^k=(3/4:X)^k/(3/2:X)^k:=by
     rw [← div_pow];norm_num
   rw [hdiv,mul_div_assoc',div_le_iff₀ (by positivity)]
   nlinarith [pow_nonneg (show (0:X)≤3/4 by norm_num) k]
 have hnorm_sum:Summable (fun k=>‖L5 t k‖):=by
   refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_) hgeom
   show |M5 t k*B5 t k| ≤ _
   rw [abs_mul]
   calc |M5 t k| * |B5 t k| ≤ (1/2:X)^k*(8*((k:X)+1)) :=
         mul_le_mul (M5_abs_le ht0 (by linarith) k) (hB_le k) (abs_nonneg _) (by positivity)
     _ = 8*((k:X)+1)*(1/2:X)^k:=by ring
 have hrem:Tendsto (fun N:ℕ=>M5 t N*(2*Omega (3/2+2*N) (1/2) (1+x+N) (1 - x+N) (1+N)))
     atTop (nhds 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   refine squeeze_zero' (g:=fun N:ℕ=>20*((N:X)+1)*(1/2:X)^N)
     (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ ?_
   · filter_upwards [eventually_ge_atTop 1] with N hN
     show |M5 t N*(2*Omega (3/2+2*N) (1/2) (1+x+N) (1 - x+N) (1+N))| ≤ _
     have hb:=Omega5_bound x hx N hN
     have h2om:0≤2*Omega (3/2+2*N) (1/2) (1+x+N) (1 - x+N) (1+N):=by linarith [hb.1]
     rw [abs_mul,abs_of_nonneg h2om]
     calc |M5 t N| * (2*Omega (3/2+2*N) (1/2) (1+x+N) (1 - x+N) (1+N))
         ≤ (1/2:X)^N*(20*((N:X)+1)) :=
           mul_le_mul (M5_abs_le ht0 (by linarith) N) (by linarith [hb.2]) (by linarith [hb.1]) (by positivity)
       _ = 20*((N:X)+1)*(1/2:X)^N:=by ring
   · exact ((hgeom.mul_left (20/8:X)).tendsto_atTop_zero).congr (fun N=>by ring)
 have hhas:HasSum (L5 t) (2*Omega (3/2) (1/2) (1+x) (1 - x) 1):=by
   rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum]
   have hsub:(fun N:ℕ=>∑ k∈range N,L5 t k) =
       (fun N:ℕ=>2*Omega (3/2) (1/2) (1+x) (1 - x) 1 -
         M5 t N*(2*Omega (3/2+2*N) (1/2) (1+x+N) (1 - x+N) (1+N))):=by
     ext N;linarith [hpart N]
   rw [hsub]
   simpa using tendsto_const_nhds.sub hrem
 rw [tsum_div_const,hhas.tsum_eq,wei_eq_lla x hx,hx2]
 have h14t:1 - 4*t≠0:=by linarith
 field_simp
def hasDerivAt_L5_div_zero (k:ℕ) :
   HasDerivAt (fun t=>L5 t k/(1 - 4*t)) (-(1/8:X)*t5 (k+1)) 0:=by
 set Ck:X:=(-1/4:X)^k*poch 1 k/(poch (1/2) k*poch (3/2) k^2)
 have hfn:(fun t=>L5 t k/(1 - 4*t)) =
     ((fun y=>Ck*(evenPoch 1 k^2/evenPoch (3/2) k) y) *
       ((fun t=>B5 t k)/fun t=>1 - 4*t)):=by
   ext t;unfold L5 M5;dsimp only [Ck];simp [Pi.mul_apply,Pi.div_apply,Pi.pow_apply];ring
 rw [hfn]
 have hep1:=hasDerivAt_evenPoch_zero (by norm_num:(0:X) < 1) k
 have hep32:=hasDerivAt_evenPoch_zero (by norm_num:(0:X) < 3/2) k
 have hep32_ne:evenPoch (3/2) k 0≠0:=by
   rw [evenPoch_zero];exact pow_ne_zero 2 (poch_ne_zero (by norm_num) k)
 have hquot:=(hep1.pow 2).div hep32 hep32_ne
 have hB:HasDerivAt (fun t=>B5 t k) (-2/(1+2*(k:X))) 0:=by
   have hBeq:(fun t=>B5 t k)=fun t =>
       ((3+4*(k:X))+2*((k:X)+1)^2/(1+2*(k:X))) +
       (-2/(1+2*(k:X)))*t:=by
     ext t;unfold B5;ring
   rw [hBeq]
   simpa using ((hasDerivAt_id (0:X)).const_mul (-2/(1+2*(k:X)))).const_add
     ((3+4*(k:X))+2*((k:X)+1)^2/(1+2*(k:X)))
 have h1m4t:HasDerivAt (fun t:X=>1 - 4*t) (-4) 0:=by
   simpa using ((hasDerivAt_id (0:X)).const_mul (4:X)).const_sub (1:X)
 have hprod:=(hquot.const_mul Ck).mul (hB.div h1m4t (by norm_num))
 refine hprod.congr_deriv ?_
 simp only [Pi.mul_apply,Pi.div_apply,Pi.pow_apply,evenPoch_zero,mul_zero,sub_zero,div_one,one_pow,
   Nat.cast_ofNat,Nat.reduceSub,pow_one]
 have hsum1:(∑ j∈range k,1/((1:X)+(j:X))^2)=H2 k:=by
   unfold H2;refine sum_congr rfl (fun j _=>by ring)
 have hsum32:(∑ j∈range k,1/((3/2:X)+(j:X))^2) =
     4*H2 (2*k+1) - H2 k - 4:=by
   have hind:∀ n:ℕ,4*H2 (2*n+1) - H2 n - 4 =
       ∑ j∈range n,1/((3/2:X)+(j:X))^2:=by
     intro n
     induction n with
     | zero=>unfold H2;norm_num
     | succ n ih =>
       rw [sum_range_succ,← ih]
       have hA:H2 (2*(n+1)+1) =
           H2 (2*n+1)+1/(2*(n:X)+2)^2+1/(2*(n:X)+3)^2:=by
         unfold H2
         rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega,
             sum_range_succ,sum_range_succ]
         push_cast;ring
       have hB:H2 (n+1)=H2 n+1/((n:X)+1)^2:=by
         unfold H2;rw [sum_range_succ]
       rw [hA,hB]
       have h1:(n:X)+1≠0:=by positivity
       have h2:2*(n:X)+3≠0:=by positivity
       have h3:(3/2:X)+(n:X)≠0:=by positivity
       field_simp
       ring
   exact (hind k).symm
 rw [hsum1,hsum32]
 have hB0:B5 0 k=(5+14*(k:X)+10*(k:X)^2)/(1+2*(k:X)):=by
   unfold B5
   have:1+2*(k:X)≠0:=by positivity
   field_simp
   ring
 rw [hB0]
 have hpref:Ck*(poch 1 k^2)^2/poch (3/2) k^2 =
     (-256:X)^k*32*(2*(k:X)+1) /
       (((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by
   dsimp only [Ck]
   have hrat:=poch_one_div_three_halves k
   have h12:poch (1/2) k=poch (3/2) k/(2*(k:X)+1):=by
     rw [poch_three_halves,poch_succ]
     have:2*(k:X)+1≠0:=by positivity
     field_simp;ring
   have hp32:poch (3/2) k≠0:=poch_ne_zero (by norm_num) k
   have h2k1:2*(k:X)+1≠0:=by positivity
   have hstep:(-1/4:X)^k*poch 1 k/(poch (1/2) k*poch (3/2) k^2) *
       (poch 1 k^2)^2/poch (3/2) k^2 =
       (-1/4:X)^k*(2*(k:X)+1)*(poch 1 k/poch (3/2) k)^5:=by
     rw [h12];field_simp
   rw [hstep,hrat]
   have hpow:(-1/4:X)^k*((4:X)^k)^5=(-256:X)^k:=by
     rw [← pow_mul,show k*5=5*k by ring,pow_mul,← mul_pow]
     congr 1;norm_num
   have hk1:(k:X)+1≠0:=by positivity
   have hch:(choose (2*(k+1)) (k+1):X)≠0 :=
     Nat.cast_ne_zero.mpr (choose_pos (by omega)).ne'
   have h5:(2*(4:X)^k/(((k:X)+1)*(choose (2*(k+1)) (k+1):X)))^5 =
       32*((4:X)^k)^5/(((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by
     rw [div_pow,mul_pow,mul_pow];norm_num
   rw [h5]
   calc (-1/4:X)^k*(2*(k:X)+1) *
           (32*((4:X)^k)^5/(((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5))
       = ((-1/4:X)^k*((4:X)^k)^5)*32*(2*(k:X)+1) /
           (((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by ring
     _ = (-256:X)^k*32*(2*(k:X)+1) /
           (((k:X)+1)^5*(choose (2*(k+1)) (k+1):X)^5):=by rw [hpow]
 unfold t5
 have hsub1:2*(k+1) - 1=2*k+1:=by omega
 have hsub2:k+1 - 1=k:=by omega
 rw [hsub1,hsub2,pow_succ (-256:X) k]
 have hp32:poch (3/2) k≠0:=poch_ne_zero (by norm_num) k
 have h2k1:1+2*(k:X)≠0:=by positivity
 have hk1:(k:X)+1≠0:=by positivity
 have hch:(choose (2*(k+1)) (k+1):X)≠0 :=
   Nat.cast_ne_zero.mpr (choose_pos (by omega)).ne'
 have hsimp :
     Ck*((2*poch 1 k^2*(-poch 1 k^2*H2 k)*poch (3/2) k^2 -
           (poch 1 k^2)^2*(-poch (3/2) k^2*(4*H2 (2*k+1) - H2 k - 4))) /
           (poch (3/2) k^2)^2) *
         ((5+14*(k:X)+10*(k:X)^2)/(1+2*(k:X))) +
       Ck*((poch 1 k^2)^2/poch (3/2) k^2) *
         (-2/(1+2*(k:X))*1 - (5+14*(k:X)+10*(k:X)^2)/(1+2*(k:X))*-4) =
     (Ck*(poch 1 k^2)^2/poch (3/2) k^2) *
       (((5+14*(k:X)+10*(k:X)^2)*(4*H2 (2*k+1) - 3*H2 k) - 2)/(1+2*(k:X))):=by
   field_simp;ring
 rw [hsimp,hpref]
 push_cast
 field_simp
 ring
def L5_div_slope_bound (k:ℕ) {t:X} (ht0:0 < t) (ht1:t≤1/32) :
   ‖(L5 t k/(1 - 4*t) - L5 0 k/(1 - 4*0))/t‖ ≤
     2000*((k:X)+1)^2*(1/2:X)^k:=by
 set f:X → X:=fun s=>L5 s k/(1 - 4*s)
 have hf_diff:∀ s∈Icc (0:X) t,
     ∃ d:X,HasDerivAt f d s∧|d| ≤ 2000*((k:X)+1)^2*(1/2:X)^k:=by
   intro s hs
   have hs0:0 ≤ s:=hs.1
   have hs1:s≤1/32:=le_trans hs.2 ht1
   set Ck:X:=(-1/4:X)^k*poch 1 k/(poch (1/2) k*poch (3/2) k^2)
   have hf_pi:f=((fun y=>Ck*(evenPoch 1 k^2/evenPoch (3/2) k) y) *
       ((fun r=>B5 r k)/fun r=>1 - 4*r)):=by
     ext r;dsimp only [f,Ck];unfold L5 M5;simp [Pi.mul_apply,Pi.div_apply,Pi.pow_apply];ring
   have hep1:=hasDerivAt_evenPoch 1 k s (fun j _=>by
     have hj:(0:X) ≤ j:=cast_nonneg j;nlinarith)
   have hep32:=hasDerivAt_evenPoch (3/2) k s (fun j _=>by
     have hj:(0:X) ≤ j:=cast_nonneg j;nlinarith)
   have hep32_pos:0 < evenPoch (3/2) k s:=evenPoch_pos (by norm_num) (by linarith) k
   have hquot:=(hep1.pow 2).div hep32 hep32_pos.ne'
   have hB:HasDerivAt (fun r=>B5 r k) (-2/(1+2*(k:X))) s:=by
     have hBeq:(fun r=>B5 r k)=fun r =>
         ((3+4*(k:X))+2*((k:X)+1)^2/(1+2*(k:X))) +
         (-2/(1+2*(k:X)))*r:=by ext r;unfold B5;ring
     rw [hBeq]
     simpa using ((hasDerivAt_id s).const_mul (-2/(1+2*(k:X)))).const_add
       ((3+4*(k:X))+2*((k:X)+1)^2/(1+2*(k:X)))
   have h1m4s:HasDerivAt (fun r:X=>1 - 4*r) (-4) s:=by
     simpa using ((hasDerivAt_id s).const_mul (4:X)).const_sub (1:X)
   have hprod:=(hquot.const_mul Ck).mul (hB.div h1m4s (by linarith))
   rw [← hf_pi] at hprod
   refine ⟨_,hprod,?_⟩
   have hM_eq:Ck*(evenPoch 1 k s^2/evenPoch (3/2) k s)=M5 s k:=by
     dsimp only [Ck];unfold M5;ring
   have hM_le : |Ck*(evenPoch 1 k s^2/evenPoch (3/2) k s)| ≤ (1/2:X)^k:=by
     rw [hM_eq];exact M5_abs_le hs0 (by linarith) k
   have hS1_le : |∑ j∈range k,1/((1+(j:X))^2 - s)| ≤ 2*((k:X)+1):=by
     rw [abs_of_nonneg (sum_nonneg (fun j _=>by
       have hj:(0:X) ≤ j:=cast_nonneg j
       have hpos:0 < (1+(j:X))^2 - s:=by nlinarith
       positivity))]
     calc ∑ j∈range k,1/((1+(j:X))^2 - s)
         ≤ ∑ _j∈range k,(2:X):=sum_le_sum (fun j _=>by
           have hj:(0:X) ≤ j:=cast_nonneg j
           rw [div_le_iff₀ (by nlinarith)];nlinarith)
       _ = 2*(k:X):=by simp [mul_comm]
       _≤2*((k:X)+1):=by linarith
   have hS2_le : |∑ j∈range k,1/((3/2+(j:X))^2 - s)| ≤ ((k:X)+1):=by
     rw [abs_of_nonneg (sum_nonneg (fun j _=>by
       have hj:(0:X) ≤ j:=cast_nonneg j
       have hpos:0 < (3/2+(j:X))^2 - s:=by nlinarith
       positivity))]
     calc ∑ j∈range k,1/((3/2+(j:X))^2 - s)
         ≤ ∑ _j∈range k,(1:X):=sum_le_sum (fun j _=>by
           have hj:(0:X) ≤ j:=cast_nonneg j
           rw [div_le_iff₀ (by nlinarith)];nlinarith)
       _ = (k:X):=by simp
       _≤(k:X)+1:=by linarith
   have hB_le : |B5 s k| ≤ 8*((k:X)+1):=by
     unfold B5
     have hk:(0:X) ≤ k:=cast_nonneg k
     have h1:0≤2*(((k:X)+1)^2 - s)/(1+2*(k:X)):=by
       have:0≤((k:X)+1)^2 - s:=by nlinarith
       positivity
     rw [abs_of_nonneg (by linarith)]
     have h2:2*(((k:X)+1)^2 - s)/(1+2*(k:X))≤2*((k:X)+1):=by
       rw [div_le_iff₀ (by positivity)];nlinarith
     linarith
   simp only [Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
   have hfactor :
       Ck*((2*evenPoch 1 k s*(-evenPoch 1 k s*∑ j∈range k,1/((1+(j:X))^2 - s)) *
             evenPoch (3/2) k s -
           evenPoch 1 k s^2*(-evenPoch (3/2) k s*∑ j∈range k,1/((3/2+(j:X))^2 - s))) /
           evenPoch (3/2) k s^2)*(B5 s k/(1 - 4*s)) +
         Ck*(evenPoch 1 k s^2/evenPoch (3/2) k s) *
           ((-2/(1+2*(k:X))*(1 - 4*s) - B5 s k*-4)/(1 - 4*s)^2) =
       (Ck*(evenPoch 1 k s^2/evenPoch (3/2) k s)) *
         (((-2*∑ j∈range k,1/((1+(j:X))^2 - s) +
             ∑ j∈range k,1/((3/2+(j:X))^2 - s))*B5 s k)/(1 - 4*s) +
           (-2/(1+2*(k:X))*(1 - 4*s)+4*B5 s k)/(1 - 4*s)^2):=by
     have h1m4s_ne:1 - 4*s≠0:=by linarith
     have hp_ne:evenPoch (3/2) k s≠0:=hep32_pos.ne'
     field_simp;ring
   rw [hfactor,abs_mul]
   have hnorm_fac :
       |((-2*∑ j∈range k,1/((1+(j:X))^2 - s) +
           ∑ j∈range k,1/((3/2+(j:X))^2 - s))*B5 s k)/(1 - 4*s) +
         (-2/(1+2*(k:X))*(1 - 4*s)+4*B5 s k)/(1 - 4*s)^2| ≤
       2000*((k:X)+1)^2:=by
     have h14p:0 < 1 - 4*s:=by linarith
     have h14ge:7/8≤1 - 4*s:=by linarith
     have h14le:1 - 4*s≤1:=by linarith
     have hlog : |-2*∑ j∈range k,1/((1+(j:X))^2 - s) +
         ∑ j∈range k,1/((3/2+(j:X))^2 - s)| ≤ 5*((k:X)+1):=by
       calc _ ≤ |-2*∑ j∈range k,1/((1+(j:X))^2 - s)| +
             |∑ j∈range k,1/((3/2+(j:X))^2 - s)|:=abs_add_le _ _
         _ = 2 * |∑ j∈range k,1/((1+(j:X))^2 - s)| +
             |∑ j∈range k,1/((3/2+(j:X))^2 - s)|:=by rw [abs_mul];norm_num
         _≤2*(2*((k:X)+1))+((k:X)+1):=by linarith
         _ = 5*((k:X)+1):=by ring
     have htA : |((-2*∑ j∈range k,1/((1+(j:X))^2 - s) +
           ∑ j∈range k,1/((3/2+(j:X))^2 - s))*B5 s k)/(1 - 4*s)| ≤
         1000*((k:X)+1)^2:=by
       rw [abs_div,abs_mul,abs_of_pos h14p,div_le_iff₀ h14p]
       have:=mul_le_mul hlog hB_le (abs_nonneg _) (by positivity)
       nlinarith [sq_nonneg ((k:X)+1)]
     have htB : |(-2/(1+2*(k:X))*(1 - 4*s)+4*B5 s k)/(1 - 4*s)^2| ≤
         1000*((k:X)+1)^2:=by
       rw [abs_div,abs_of_pos (sq_pos_of_pos h14p),div_le_iff₀ (sq_pos_of_pos h14p)]
       have h1 : |-2/(1+2*(k:X))*(1 - 4*s)| ≤ 2:=by
         rw [abs_mul,abs_div,abs_of_pos (by positivity:0 < 1+2*(k:X)),abs_of_pos h14p]
         have : |-2| / (1+2*(k:X))≤2:=by
           norm_num;rw [div_le_iff₀ (by positivity)];linarith [cast_nonneg (α:=X) k]
         nlinarith
       have hnum : |-2/(1+2*(k:X))*(1 - 4*s)+4*B5 s k| ≤ 34*((k:X)+1):=by
         have:=abs_add_le (-2/(1+2*(k:X))*(1 - 4*s)) (4*B5 s k)
         have h4B : |4*B5 s k| ≤ 32*((k:X)+1):=by rw [abs_mul];norm_num;linarith
         linarith [cast_nonneg (α:=X) k]
       have hk1:(1:X)≤(k:X)+1:=by linarith [cast_nonneg (α:=X) k]
       have hsq1:(k:X)+1≤((k:X)+1)^2:=by nlinarith only [hk1]
       have hsq2:49/64≤(1 - 4*s)^2:=by nlinarith only [h14ge]
       nlinarith only [hnum,hsq1,hsq2,hk1]
     exact le_trans (abs_add_le _ _) (by linarith)
   calc |Ck*(evenPoch 1 k s^2/evenPoch (3/2) k s)| * _
       ≤ (1/2:X)^k*(2000*((k:X)+1)^2):=mul_le_mul hM_le hnorm_fac (abs_nonneg _) (by positivity)
     _ = 2000*((k:X)+1)^2*(1/2:X)^k:=by ring
 have hcont:ContinuousOn f (Icc 0 t):=fun s hs=>(hf_diff s hs).choose_spec.1.continuousAt.continuousWithinAt
 have hdiff_ioo:DifferentiableOn X f (Ioo 0 t):=fun s hs =>
   (hf_diff s ⟨hs.1.le,hs.2.le⟩).choose_spec.1.differentiableAt.differentiableWithinAt
 obtain ⟨c,hc,hcmvt⟩:=exists_deriv_eq_slope f ht0 hcont hdiff_ioo
 obtain ⟨d,hd,hdb⟩:=hf_diff c ⟨hc.1.le,hc.2.le⟩
 rw [Real.norm_eq_abs]
 have:(f t - f 0)/t=deriv f c:=by simpa [sub_zero] using hcmvt.symm
 rw [show (L5 t k/(1 - 4*t) - L5 0 k/(1 - 4*0))/t=(f t - f 0)/t from rfl,this,hd.deriv]
 exact hdb
def eq5:HasSum (fun n:ℕ=>t5 (n+1)) (-124*(riemannZeta 5).re):=by
 have hbound_sum:Summable (fun k:ℕ=>2000*((k:X)+1)^2*(1/2:X)^k):=by
   have h1:=summable_geometric_of_lt_one (by norm_num:(0:X)≤3/4) (by norm_num:(3/4:X) < 1)
   refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun k=>?_) (h1.mul_left 80000)
   have h32:((k:X)+1)^2≤40*(3/2:X)^k:=by
     have hind:∀ n:ℕ,((n:X)+1)^2≤40*(3/2:X)^n:=by
       intro n
       induction n with
       | zero=>norm_num
       | succ n ih =>
         by_cases hn:n≤4
         · interval_cases n <;> norm_num
         · push_cast
           have hn5:(5:X) ≤ n:=by exact_mod_cast (show 5 ≤ n by omega)
           have hstep:((n:X)+1+1)^2≤(3/2:X)*((n:X)+1)^2:=by nlinarith
           rw [pow_succ (3/2:X) n];nlinarith
     exact hind k
   have hdiv:(1/2:X)^k=(3/4:X)^k/(3/2:X)^k:=by rw [← div_pow];norm_num
   rw [hdiv,mul_div_assoc',div_le_iff₀ (by positivity)]
   nlinarith [pow_nonneg (show (0:X)≤3/4 by norm_num) k]
 have hL_pt:∀ k:ℕ,
     Tendsto (fun t:X=>(L5 t k/(1 - 4*t) - L5 0 k/(1 - 4*0))/t)
       (nhdsWithin 0 (Ioi 0)) (nhds (-(1/8:X)*t5 (k+1))):=by
   intro k
   have hd:=(hasDerivAt_L5_div_zero k).tendsto_slope_zero_right
   refine hd.congr' ?_
   filter_upwards [self_mem_nhdsWithin] with t ht
   simp only [smul_eq_mul,zero_add,sub_zero,inv_mul_eq_div]
 have hL_lim :
     Tendsto (fun t:X=>∑' k:ℕ,(L5 t k/(1 - 4*t) - L5 0 k/(1 - 4*0))/t)
       (nhdsWithin 0 (Ioi 0)) (nhds (∑' k:ℕ,-(1/8:X)*t5 (k+1))):=by
   refine tendsto_tsum_of_dominated_convergence hbound_sum hL_pt ?_
   filter_upwards [Ioc_mem_nhdsGT (show (0:X) < 1/32 by norm_num)] with t ht k
   exact L5_div_slope_bound k ht.1 ht.2
 have hodd5_sum:Summable (fun m:ℕ=>1/(2*(m:X)+1)^5):=by
   refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun m=>?_)
     (summable_inv_nat_add_one_pow (by norm_num:1 < 5))
   exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [cast_nonneg (α:=X) m]) 5)
 have hR_lim :
     Tendsto (fun t:X=>∑' m:ℕ,(16:X)/((2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*t)))
       (nhdsWithin 0 (Ioi 0)) (nhds (31/2*zeta5)):=by
   have hpt:∀ m:ℕ,
       Tendsto (fun t:X=>(16:X)/((2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*t)))
         (nhdsWithin 0 (Ioi 0)) (nhds (16*(1/(2*(m:X)+1)^5))):=by
     intro m
     have hcont:ContinuousAt
         (fun t:X=>(16:X)/((2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*t))) 0:=by
       refine continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))) ?_
       have h1:(0:X) < 2*(m:X)+1:=by positivity
       have:(2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*0)=(2*(m:X)+1)^5:=by ring
       rw [this];exact (pow_pos h1 5).ne'
     have h0:(16:X)/((2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*0)) =
         16*(1/(2*(m:X)+1)^5):=by ring
     rw [← h0]
     exact hcont.tendsto.mono_left nhdsWithin_le_nhds
   have hlim:=tendsto_tsum_of_dominated_convergence (hodd5_sum.mul_left 32) hpt (by
     filter_upwards [Ioc_mem_nhdsGT (show (0:X) < 1/32 by norm_num)] with t ht m
     have hm1:(1:X)≤2*(m:X)+1:=by linarith [cast_nonneg (α:=X) m]
     have hden_ge:1/2*(2*(m:X)+1)^2≤(2*(m:X)+1)^2 - 4*t:=by nlinarith [ht.2]
     have hpos:0 < (2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*t) :=
       mul_pos (pow_pos (by positivity) 3) (lt_of_lt_of_le (by positivity) hden_ge)
     rw [norm_of_nonneg (by positivity),div_le_iff₀ hpos]
     have h1:32*(1/(2*(m:X)+1)^5)*((2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*t)) ≥
         32*(1/(2*(m:X)+1)^5)*((2*(m:X)+1)^3*(1/2*(2*(m:X)+1)^2)):=by
       have:0≤32*(1/(2*(m:X)+1)^5)*(2*(m:X)+1)^3:=by positivity
       nlinarith
     have h2:32*(1/(2*(m:X)+1)^5)*((2*(m:X)+1)^3*(1/2*(2*(m:X)+1)^2))=16:=by
       have hm0:2*(m:X)+1≠0:=by positivity
       rw [show (32:X)*(1/(2*(m:X)+1)^5)*((2*(m:X)+1)^3*(1/2*(2*(m:X)+1)^2)) =
           16*((2*(m:X)+1)^5/(2*(m:X)+1)^5) by ring,div_self (pow_ne_zero 5 hm0),mul_one]
     linarith)
   rw [tsum_mul_left,tsum_odd_pow_five] at hlim
   simpa [show (16:X)*(31/32*zeta5)=31/2*zeta5 by ring] using hlim
 have hagree:∀ᶠ t:X in nhdsWithin 0 (Ioi 0),
     (∑' k:ℕ,(L5 t k/(1 - 4*t) - L5 0 k/(1 - 4*0))/t) =
     (∑' m:ℕ,(16:X)/((2*(m:X)+1)^3*((2*(m:X)+1)^2 - 4*t))):=by
   filter_upwards [Ioc_mem_nhdsGT (show (0:X) < 1/32 by norm_num)] with t ht
   have hsum_L:∀ s∈Icc (0:X) (1/32),Summable (fun k=>L5 s k/(1 - 4*s)):=by
     intro s hs
     have hnorm:Summable (fun k=>‖L5 s k‖):=by
       have hB:∀ k:ℕ,|B5 s k| ≤ 8*((k:X)+1):=by
         intro k;unfold B5
         have:0≤((k:X)+1)^2 - s:=by nlinarith [hs.2,cast_nonneg (α:=X) k]
         have:0≤2*(((k:X)+1)^2 - s)/(1+2*(k:X)):=by positivity
         rw [abs_of_nonneg (by linarith [cast_nonneg (α:=X) k])]
         have h2:2*(((k:X)+1)^2 - s)/(1+2*(k:X))≤2*((k:X)+1):=by
           rw [div_le_iff₀ (by positivity)];nlinarith [hs.1,cast_nonneg (α:=X) k]
         linarith
       refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_) (hbound_sum.mul_left (1/250:X))
       show |M5 s k*B5 s k| ≤ _
       rw [abs_mul]
       have hk1:(1:X)≤(k:X)+1:=by linarith [cast_nonneg (α:=X) k]
       calc |M5 s k| * |B5 s k| ≤ (1/2:X)^k*(8*((k:X)+1)) :=
             mul_le_mul (M5_abs_le hs.1 (by linarith [hs.2]) k) (hB k) (abs_nonneg _) (by positivity)
         _ = 8*((k:X)+1)*(1/2:X)^k:=by ring
         _≤8*((k:X)+1)^2*(1/2:X)^k:=by
             have hsq:(k:X)+1≤((k:X)+1)^2:=by nlinarith
             exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (pow_nonneg (by norm_num) k)
         _ = (1/250)*(2000*((k:X)+1)^2*(1/2:X)^k):=by ring
     exact hnorm.of_norm.div_const (1 - 4*s)
   have hsum_R:∀ s∈Icc (0:X) (1/32),
       Summable (fun m:ℕ=>1/((2*(m:X)+1)*((2*(m:X)+1)^2 - 4*s))):=by
     intro s hs
     refine Summable.of_nonneg_of_le (fun m=>by
       have:0 < (2*(m:X)+1)^2 - 4*s:=by nlinarith [hs.2,cast_nonneg (α:=X) m]
       positivity) (fun m=>?_) ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left 2)
     have hm1:(1:X)≤2*(m:X)+1:=by linarith [cast_nonneg (α:=X) m]
     have hden:1/2*((m:X)+1)^3≤(2*(m:X)+1)*((2*(m:X)+1)^2 - 4*s):=by
       have ha:(2*(m:X)+1)^2 - 4*s≥1/2*((m:X)+1)^2:=by nlinarith [hs.2,cast_nonneg (α:=X) m]
       have hb:2*(m:X)+1≥(m:X)+1:=by linarith [cast_nonneg (α:=X) m]
       have:=mul_le_mul hb ha (by positivity) (by positivity)
       nlinarith [pow_nonneg (show (0:X)≤(m:X)+1 by positivity) 3]
     have hpos:0 < (2*(m:X)+1)*((2*(m:X)+1)^2 - 4*s) :=
       lt_of_lt_of_le (by positivity) hden
     rw [div_le_iff₀ hpos]
     have h2:2*(1/((m:X)+1)^3)*(1/2*((m:X)+1)^3)=1:=by
       have:(m:X)+1≠0:=by positivity
       field_simp
     nlinarith [show 0≤2*(1/((m:X)+1)^3) by positivity]
   have hLt:=wei_eq315_div ht.1.le ht.2
   have hL0:=wei_eq315_div le_rfl (by norm_num)
   rw [tsum_div_const,(hsum_L t ⟨ht.1.le,ht.2⟩).tsum_sub (hsum_L 0 ⟨le_rfl,by norm_num⟩),hLt,hL0]
   rw [← mul_sub,← (hsum_R t ⟨ht.1.le,ht.2⟩).tsum_sub (hsum_R 0 ⟨le_rfl,by norm_num⟩)]
   rw [← tsum_mul_left,← tsum_div_const]
   congr 1;ext m
   have hm1:2*(m:X)+1≠0:=by positivity
   have hne:(2*(m:X)+1)^2 - 4*t≠0:=by
     have:(1:X)≤2*(m:X)+1:=by linarith [cast_nonneg (α:=X) m]
     nlinarith [ht.2]
   have htne:t≠0:=ht.1.ne'
   field_simp
   ring
 have heq_lim:(∑' k:ℕ,-(1/8:X)*t5 (k+1))=31/2*zeta5 :=
   tendsto_nhds_unique (hL_lim.congr' hagree) hR_lim
 have ht5_sum:Summable (fun k:ℕ=>-(1/8:X)*t5 (k+1)):=by
   refine Summable.of_norm_bounded hbound_sum (fun k=>?_)
   have hle:∀ᶠ t:X in nhdsWithin 0 (Ioi 0),
       ‖(L5 t k/(1 - 4*t) - L5 0 k/(1 - 4*0))/t‖ ≤
         2000*((k:X)+1)^2*(1/2:X)^k:=by
     filter_upwards [Ioc_mem_nhdsGT (show (0:X) < 1/32 by norm_num)] with t ht
     exact L5_div_slope_bound k ht.1 ht.2
   exact le_of_tendsto (hL_pt k).norm hle
 have ht5_s:Summable (fun k:ℕ=>t5 (k+1)):=by
   have h:=ht5_sum.mul_left (-8:X)
   refine h.congr (fun k=>by ring)
 rw [tsum_mul_left] at heq_lim
 have hval:(∑' k:ℕ,t5 (k+1))=-124*(riemannZeta 5).re:=by
   rw [riemannZeta_five_re];linarith
 rw [← hval]
 exact ht5_s.hasSum
def Gamma_add_nat_eq_poch_mul (a:X) (k:ℕ) (h:∀ j < k,a+(j:X)≠0) :
   Gamma (a+(k:X))=poch a k*Gamma a:=by
 induction k with
 | zero=>simp [poch_zero]
 | succ k ih =>
   have hprev:∀ j < k,a+(j:X)≠0:=fun j hj=>h j (Nat.lt_succ_of_lt hj)
   have hk:a+(k:X)≠0:=h k (Nat.lt_succ_self k)
   have hstep:a+((k+1:ℕ):X)=(a+(k:X))+1:=by push_cast;ring
   rw [hstep,Gamma_add_one hk,ih hprev,poch_succ]
   ring
def Gamma_sub_nat_mul_poch (a:X) (n:ℕ) (h:∀ j < n,a - ((j:X)+1)≠0) :
   Gamma a=(-1:X)^n*poch (1 - a) n*Gamma (a - (n:X)):=by
 induction n with
 | zero=>simp [poch_zero]
 | succ n ih =>
   have hprev:∀ j < n,a - ((j:X)+1)≠0:=fun j hj=>h j (Nat.lt_succ_of_lt hj)
   have hn:a - ((n:X)+1)≠0:=h n (Nat.lt_succ_self n)
   have hstep:a - (n:X)=(a - ((n+1:ℕ):X))+1:=by push_cast;ring
   have hne:a - ((n+1:ℕ):X)≠0:=by push_cast;exact hn
   rw [ih hprev,hstep,Gamma_add_one hne,pow_succ,poch_succ]
   push_cast
   ring
def Gamma_eq_integral_pos {z:X} (hz:0 < z) :
   Gamma z=∫ t in Ioi (0:X),exp (-t)*t^(z - 1) :=
 Real.Gamma_eq_integral hz
def integrableOn_Gamma_kernel {z:X} (hz:0 < z) :
   IntegrableOn (fun t:X=>exp (-t)*t^(z - 1)) (Ioi 0) :=
 Real.GammaIntegral_convergent hz
def Gamma_log_convex {x y θ:X} (hx:0 < x) (hy:0 < y) (hθ0:0≤θ) (hθ1:θ≤1) :
   Gamma ((1 - θ)*x+θ*y) ≤ Gamma x^(1 - θ)*Gamma y^θ:=by
 have hGx:0 < Gamma x:=Gamma_pos_of_pos hx
 have hGy:0 < Gamma y:=Gamma_pos_of_pos hy
 have hz:0 < (1 - θ)*x+θ*y:=by
   by_cases h0:θ=0
   · subst h0;linarith
   · have hθp:0 < θ:=lt_of_le_of_ne hθ0 (Ne.symm h0)
     nlinarith
 have hGx1:0 < Gamma x^(1 - θ):=rpow_pos_of_pos hGx _
 have hGy1:0 < Gamma y^θ:=rpow_pos_of_pos hGy _
 suffices hdiv:Gamma ((1 - θ)*x+θ*y)/(Gamma x^(1 - θ)*Gamma y^θ)≤1 by
   rwa [div_le_one (mul_pos hGx1 hGy1)] at hdiv
 rw [Gamma_eq_integral_pos hz,← integral_div]
 have hle:∀ t∈Ioi (0:X),
     exp (-t)*t^(((1 - θ)*x+θ*y) - 1)/(Gamma x^(1 - θ)*Gamma y^θ) ≤
     (1 - θ)*(exp (-t)*t^(x - 1)/Gamma x) +
       θ*(exp (-t)*t^(y - 1)/Gamma y):=by
   intro t ht
   have ht0:0 < t:=ht
   have hA:0 ≤ exp (-t)*t^(x - 1)/Gamma x:=by positivity
   have hB:0 ≤ exp (-t)*t^(y - 1)/Gamma y:=by positivity
   have hyoung:=Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hθ1) hθ0 hA hB (by ring)
   have hrew :
       (exp (-t)*t^(x - 1)/Gamma x)^(1 - θ) *
         (exp (-t)*t^(y - 1)/Gamma y)^θ =
       exp (-t)*t^(((1 - θ)*x+θ*y) - 1)/(Gamma x^(1 - θ)*Gamma y^θ):=by
     rw [div_rpow (by positivity) hGx.le,div_rpow (by positivity) hGy.le,
         mul_rpow (Real.exp_pos _).le (rpow_nonneg ht0.le _),
         mul_rpow (Real.exp_pos _).le (rpow_nonneg ht0.le _),
         ← rpow_mul ht0.le,← rpow_mul ht0.le]
     have hexp:exp (-t)^(1 - θ)*exp (-t)^θ=exp (-t):=by
       rw [← rpow_add (Real.exp_pos _)];simp
     have htp:t^((x - 1)*(1 - θ))*t^((y - 1)*θ)=t^(((1 - θ)*x+θ*y) - 1):=by
       rw [← rpow_add ht0];congr 1;ring
     calc (exp (-t)^(1 - θ)*t^((x - 1)*(1 - θ)))/Gamma x^(1 - θ) *
             ((exp (-t)^θ*t^((y - 1)*θ))/Gamma y^θ)
         = (exp (-t)^(1 - θ)*exp (-t)^θ) *
             (t^((x - 1)*(1 - θ))*t^((y - 1)*θ)) /
             (Gamma x^(1 - θ)*Gamma y^θ):=by ring
       _ = exp (-t)*t^(((1 - θ)*x+θ*y) - 1) /
             (Gamma x^(1 - θ)*Gamma y^θ):=by rw [hexp,htp]
   linarith [hyoung]
 have hintL:IntegrableOn (fun t:X=>exp (-t)*t^(((1 - θ)*x+θ*y) - 1) /
     (Gamma x^(1 - θ)*Gamma y^θ)) (Ioi 0) :=
   (integrableOn_Gamma_kernel hz).div_const _
 have hintR1:IntegrableOn (fun t:X=>(1 - θ)*(exp (-t)*t^(x - 1)/Gamma x)) (Ioi 0) :=
   ((integrableOn_Gamma_kernel hx).div_const _).const_mul _
 have hintR2:IntegrableOn (fun t:X=>θ*(exp (-t)*t^(y - 1)/Gamma y)) (Ioi 0) :=
   ((integrableOn_Gamma_kernel hy).div_const _).const_mul _
 have hmono :
     (∫ t in Ioi (0:X),exp (-t)*t^(((1 - θ)*x+θ*y) - 1) /
         (Gamma x^(1 - θ)*Gamma y^θ)) ≤
     ∫ t in Ioi (0:X),((1 - θ)*(exp (-t)*t^(x - 1)/Gamma x) +
         θ*(exp (-t)*t^(y - 1)/Gamma y)) :=
   setIntegral_mono_on hintL (hintR1.add hintR2) measurableSet_Ioi hle
 have hRval :
     (∫ t in Ioi (0:X),((1 - θ)*(exp (-t)*t^(x - 1)/Gamma x) +
         θ*(exp (-t)*t^(y - 1)/Gamma y)))=1:=by
   rw [integral_add hintR1 hintR2,integral_const_mul,integral_const_mul,
       integral_div,integral_div,← Gamma_eq_integral_pos hx,← Gamma_eq_integral_pos hy,
       div_self hGx.ne',div_self hGy.ne']
   ring
 linarith
def wendel_bounds {n:ℕ} (hn:1 ≤ n) {θ:X} (hθ0:0≤θ) (hθ1:θ≤1) :
   ((n:X) - 1+θ)^θ ≤ Gamma ((n:X)+θ)/Gamma (n:X) ∧
   Gamma ((n:X)+θ)/Gamma (n:X)≤(n:X)^θ:=by
 have hn_pos:(0:X) < n:=by exact_mod_cast hn
 have hGn_pos:0 < Gamma (n:X):=Gamma_pos_of_pos hn_pos
 constructor
 · by_cases hθz:θ=0
   · subst hθz;simp [div_self hGn_pos.ne']
   · have hθp:0 < θ:=lt_of_le_of_ne hθ0 (Ne.symm hθz)
     have hn1:(1:X) ≤ n:=by exact_mod_cast hn
     have hx_pos:0 < (n:X) - 1+θ:=by linarith
     have hy_pos:0 < (n:X)+θ:=by linarith
     have hconv:=Gamma_log_convex hx_pos hy_pos (sub_nonneg.mpr hθ1) (by linarith)
     have hcomb:(1 - (1 - θ))*((n:X) - 1+θ)+(1 - θ)*((n:X)+θ)=(n:X):=by ring
     rw [hcomb,sub_sub_cancel] at hconv
     have hstep:Gamma ((n:X)+θ)=((n:X) - 1+θ)*Gamma ((n:X) - 1+θ):=by
       have:(n:X)+θ=((n:X) - 1+θ)+1:=by ring
       rw [this,Gamma_add_one hx_pos.ne']
     have hG1:Gamma ((n:X) - 1+θ)=Gamma ((n:X)+θ)/((n:X) - 1+θ):=by
       rw [hstep];field_simp
     rw [hG1,div_rpow (Gamma_pos_of_pos hy_pos).le hx_pos.le] at hconv
     have hcombine :
         Gamma ((n:X)+θ)^θ/((n:X) - 1+θ)^θ*Gamma ((n:X)+θ)^(1 - θ) =
         Gamma ((n:X)+θ)/((n:X) - 1+θ)^θ:=by
       rw [div_mul_eq_mul_div,← rpow_add (Gamma_pos_of_pos hy_pos)]
       simp
     rw [hcombine] at hconv
     rw [le_div_iff₀ hGn_pos]
     rw [le_div_iff₀ (rpow_pos_of_pos hx_pos θ)] at hconv
     linarith
 · have hconv:=Gamma_log_convex hn_pos (by linarith:0 < (n:X)+1) hθ0 hθ1
   have hcomb:(1 - θ)*(n:X)+θ*((n:X)+1)=(n:X)+θ:=by ring
   rw [hcomb,Gamma_add_one hn_pos.ne',mul_rpow hn_pos.le hGn_pos.le] at hconv
   have hcombine:Gamma (n:X)^(1 - θ)*((n:X)^θ*Gamma (n:X)^θ) =
       (n:X)^θ*Gamma (n:X):=by
     calc Gamma (n:X)^(1 - θ)*((n:X)^θ*Gamma (n:X)^θ)
         = (n:X)^θ*(Gamma (n:X)^(1 - θ)*Gamma (n:X)^θ):=by ring
       _ = (n:X)^θ*Gamma (n:X):=by rw [← rpow_add hGn_pos];simp
   rw [hcombine] at hconv
   rwa [div_le_iff₀ hGn_pos]
def tendsto_Gamma_add_div_Gamma_rpow_unit {θ:X} (hθ0:0≤θ) (hθ1:θ≤1) :
   Tendsto (fun n:ℕ=>Gamma ((n:X)+θ)/(Gamma (n:X)*(n:X)^θ)) atTop (nhds 1):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n:ℕ=>(1 - (1 - θ)/(n:X))^θ)
     (h:=fun _=>(1:X)) ?_ tendsto_const_nhds ?_ ?_
 · have h1:Tendsto (fun n:ℕ=>(1:X) - (1 - θ)/(n:X)) atTop (nhds (1 - 0)) :=
     tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
   have h2:Tendsto (fun n:ℕ=>((1:X) - (1 - θ)/(n:X))^θ) atTop (nhds ((1 - 0)^θ)) :=
     (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (by norm_num:(1:X) - 0≠0))).tendsto.comp h1
   simpa using h2
 · filter_upwards [eventually_ge_atTop 2] with n hn
   have hn_pos:(0:X) < n:=by exact_mod_cast (show 0 < n by omega)
   have hwb:=(wendel_bounds (show 1 ≤ n by omega) hθ0 hθ1).1
   have hrew:(1 - (1 - θ)/(n:X))^θ=((n:X) - 1+θ)^θ/(n:X)^θ:=by
     have hn2:(2:X) ≤ n:=by exact_mod_cast hn
     rw [← div_rpow (by linarith) hn_pos.le]
     congr 1;field_simp;ring
   rw [hrew,div_mul_eq_div_div]
   exact div_le_div_of_nonneg_right hwb (rpow_pos_of_pos hn_pos θ).le
 · filter_upwards [eventually_ge_atTop 1] with n hn
   have hn_pos:(0:X) < n:=by exact_mod_cast hn
   have hwb:=(wendel_bounds hn hθ0 hθ1).2
   rw [div_mul_eq_div_div,div_le_one (rpow_pos_of_pos hn_pos θ)]
   exact hwb
def tendsto_Gamma_add_div_Gamma_rpow (α:X) :
   Tendsto (fun n:ℕ=>Gamma ((n:X)+α)/(Gamma (n:X)*(n:X)^α)) atTop (nhds 1):=by
 have hshift_one:∀ β:X,
     Tendsto (fun n:ℕ=>Gamma ((n:X)+β)/(Gamma (n:X)*(n:X)^β)) atTop (nhds 1) →
     Tendsto (fun n:ℕ=>Gamma ((n:X)+(β+1))/(Gamma (n:X)*(n:X)^(β+1))) atTop (nhds 1):=by
   intro β hβ
   have hrat:Tendsto (fun n:ℕ=>((n:X)+β)/(n:X)) atTop (nhds 1):=by
     have h1:Tendsto (fun n:ℕ=>(1:X)+β/(n:X)) atTop (nhds (1+0)) :=
       tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
     refine (by simpa using h1:Tendsto (fun n:ℕ=>(1:X)+β/(n:X)) atTop (nhds 1)).congr' ?_
     filter_upwards [eventually_ge_atTop 1] with n hn
     have hn0:(n:X)≠0:=Nat.cast_ne_zero.mpr (by omega)
     field_simp
   have hprod:=hrat.mul hβ
   rw [one_mul] at hprod
   refine hprod.congr' ?_
   filter_upwards [eventually_ge_atTop (Nat.ceil (|β| + 2))] with n hn
   have hn_pos:(0:X) < n:=by
     have : |β| + 2≤(n:X):=Nat.le_of_ceil_le hn
     linarith [abs_nonneg β]
   have hnb_pos:0 < (n:X)+β:=by
     have : |β| + 2≤(n:X):=Nat.le_of_ceil_le hn
     linarith [neg_abs_le β]
   have h1:(n:X)+(β+1)=((n:X)+β)+1:=by ring
   rw [h1,Gamma_add_one hnb_pos.ne',rpow_add hn_pos,rpow_one]
   have hGn:Gamma (n:X)≠0:=(Gamma_pos_of_pos hn_pos).ne'
   have hnr:(n:X)^β≠0:=(rpow_pos_of_pos hn_pos β).ne'
   field_simp
 have hshift_neg:∀ β:X,
     Tendsto (fun n:ℕ=>Gamma ((n:X)+β)/(Gamma (n:X)*(n:X)^β)) atTop (nhds 1) →
     Tendsto (fun n:ℕ=>Gamma ((n:X)+(β - 1))/(Gamma (n:X)*(n:X)^(β - 1))) atTop (nhds 1):=by
   intro β hβ
   have hrat:Tendsto (fun n:ℕ=>(n:X)/((n:X)+β - 1)) atTop (nhds 1):=by
     have h1:Tendsto (fun n:ℕ=>(1:X)/(1+(β - 1)/(n:X))) atTop (nhds (1/(1+0))) :=
       tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
         (by norm_num)
     refine (by simpa using h1:Tendsto (fun n:ℕ=>(1:X)/(1+(β - 1)/(n:X))) atTop (nhds 1)).congr' ?_
     filter_upwards [eventually_ge_atTop (Nat.ceil (|β| + 3))] with n hn
     have hn_pos:(0:X) < n:=by
       have : |β| + 3≤(n:X):=Nat.le_of_ceil_le hn;linarith [abs_nonneg β]
     have hden:(n:X)+β - 1≠0:=by
       have : |β| + 3≤(n:X):=Nat.le_of_ceil_le hn;linarith [neg_abs_le β]
     have hden2:1+(β - 1)/(n:X)≠0:=by
       intro h0
       have hmul:=congrArg (·*(n:X)) h0
       simp only [zero_mul,add_mul,one_mul,div_mul_cancel₀ _ hn_pos.ne'] at hmul
       exact hden (by linarith)
     rw [div_eq_div_iff hden2 hden];field_simp [hn_pos.ne'];ring
   have hprod:=hrat.mul hβ
   rw [one_mul] at hprod
   refine hprod.congr' ?_
   filter_upwards [eventually_ge_atTop (Nat.ceil (|β| + 3))] with n hn
   have hn_pos:(0:X) < n:=by
     have : |β| + 3≤(n:X):=Nat.le_of_ceil_le hn;linarith [abs_nonneg β]
   have hnb1:0 < (n:X)+β - 1:=by
     have : |β| + 3≤(n:X):=Nat.le_of_ceil_le hn;linarith [neg_abs_le β]
   have h1:(n:X)+β=((n:X)+(β - 1))+1:=by ring
   have h2:(n:X)+(β - 1)≠0:=by linarith
   have hG:=Gamma_add_one h2
   rw [← h1] at hG
   rw [Real.rpow_sub hn_pos,rpow_one]
   have hGn:Gamma (n:X)≠0:=(Gamma_pos_of_pos hn_pos).ne'
   have hnr:(n:X)^β≠0:=(rpow_pos_of_pos hn_pos β).ne'
   have hGsub:Gamma ((n:X)+(β - 1))=Gamma ((n:X)+β)/((n:X)+β - 1):=by
     rw [hG];field_simp;ring
   rw [hGsub]
   field_simp
 set k:ℤ:=Int.floor α
 set θ:X:=α - (k:X)
 have hθ0:0≤θ:=sub_nonneg.mpr (Int.floor_le α)
 have hθ1:θ≤1:=by linarith [Int.lt_floor_add_one α]
 have hbase:=tendsto_Gamma_add_div_Gamma_rpow_unit hθ0 hθ1
 have hα:α=θ+(k:X):=by dsimp [θ];ring
 rw [hα]
 induction k using Int.induction_on with
 | zero=>simpa using hbase
 | succ m ih =>
   have heq:θ+(((m:ℤ)+1:ℤ):X)=(θ+(m:ℤ))+1:=by push_cast;ring
   rw [heq];exact hshift_one _ ih
 | pred m ih =>
   have heq:θ+(((-(m:ℤ) - 1:ℤ):X))=(θ+(-(m:ℤ):ℤ)) - 1:=by push_cast;ring
   rw [heq];exact hshift_neg _ ih
def tendsto_Gamma_add_div_Gamma_add (α β:X) :
   Tendsto (fun n:ℕ=>Gamma ((n:X)+α)/(Gamma ((n:X)+β)*(n:X)^(α - β)))
     atTop (nhds 1):=by
 have h:=(tendsto_Gamma_add_div_Gamma_rpow α).div (tendsto_Gamma_add_div_Gamma_rpow β) one_ne_zero
 rw [div_one] at h
 refine h.congr' ?_
 filter_upwards [eventually_ge_atTop (Nat.ceil (|β| + 2))] with n hn
 have hn_pos:(0:X) < n:=by
   have : |β| + 2≤(n:X):=Nat.le_of_ceil_le hn;linarith [abs_nonneg β]
 have hnb_pos:0 < (n:X)+β:=by
   have : |β| + 2≤(n:X):=Nat.le_of_ceil_le hn;linarith [neg_abs_le β]
 have hGn:Gamma (n:X)≠0:=(Gamma_pos_of_pos hn_pos).ne'
 have hGb:Gamma ((n:X)+β)≠0:=(Gamma_pos_of_pos hnb_pos).ne'
 have hna:(n:X)^α≠0:=(rpow_pos_of_pos hn_pos α).ne'
 have hnb:(n:X)^β≠0:=(rpow_pos_of_pos hn_pos β).ne'
 dsimp only [Pi.div_apply]
 rw [Real.rpow_sub hn_pos]
 field_simp [hGn,hGb,hna,hnb]
def summable_norm_2F1_one {a b c:X} (hc:0 < c) (hcab:0 < c - a - b) :
   Summable (fun k:ℕ=>‖poch a k*poch b k/((k.factorial:X)*poch c k)‖):=by
 set K:ℕ:=Nat.ceil (|a| + |b| + 2)
 rw [← summable_nat_add_iff K]
 have haK:0 < a+(K:X):=by
   have : |a| + |b| + 2≤(K:X):=Nat.le_ceil _;linarith [neg_abs_le a,abs_nonneg b]
 have hbK:0 < b+(K:X):=by
   have : |a| + |b| + 2≤(K:X):=Nat.le_ceil _;linarith [neg_abs_le b,abs_nonneg a]
 have hcK:0 < c+(K:X):=by positivity
 have h1K:0 < (1:X)+(K:X):=by positivity
 set C0:X:=|poch a K*poch b K/((K.factorial:X)*poch c K)| *
     (Gamma (1+K)*Gamma (c+K)/(Gamma (a+K)*Gamma (b+K)))
 have hlim1:=tendsto_Gamma_add_div_Gamma_add (a+K) (1+K)
 have hlim2:=tendsto_Gamma_add_div_Gamma_add (b+K) (c+K)
 have hlim:=hlim1.mul hlim2
 rw [mul_one] at hlim
 have hev:∀ᶠ k:ℕ in atTop,
     |Gamma ((k:X)+(a+K))/(Gamma ((k:X)+(1+K))*(k:X)^((a+K) - (1+K))) *
      (Gamma ((k:X)+(b+K))/(Gamma ((k:X)+(c+K))*(k:X)^((b+K) - (c+K))))| ≤ 2:=by
   have:=(tendsto_order.mp hlim.norm).2 (2:X) (by norm_num)
   filter_upwards [this] with k hk
   exact hk.le
 have hsum_p:Summable (fun k:ℕ=>((k:X)^(1+(c - a - b)))⁻¹) :=
   Real.summable_nat_rpow_inv.mpr (by linarith)
 refine Summable.of_norm_bounded_eventually (g:=fun k:ℕ=>(2 * |C0| + 1)*((k:X)^(1+(c - a - b)))⁻¹)
   (hsum_p.mul_left _) ?_
 rw [Nat.cofinite_eq_atTop]
 filter_upwards [hev,eventually_ge_atTop 1] with k hk hk1
 have hk_pos:(0:X) < k:=by exact_mod_cast hk1
 rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
 have hpoch_a:poch a (k+K)=poch a K*poch (a+K) k:=by rw [add_comm,poch_add]
 have hpoch_b:poch b (k+K)=poch b K*poch (b+K) k:=by rw [add_comm,poch_add]
 have hpoch_c:poch c (k+K)=poch c K*poch (c+K) k:=by rw [add_comm,poch_add]
 have hfac:((k+K).factorial:X)=(K.factorial:X)*poch (1+K) k:=by
   rw [← poch_one,← poch_one,add_comm,poch_add]
 have hGa:poch (a+K) k=Gamma ((k:X)+(a+K))/Gamma (a+K):=by
   rw [add_comm (k:X) (a+K),Gamma_add_nat_eq_poch_mul (a+K) k (fun j _=>by positivity),
       mul_div_cancel_right₀ _ (Gamma_pos_of_pos haK).ne']
 have hGb:poch (b+K) k=Gamma ((k:X)+(b+K))/Gamma (b+K):=by
   rw [add_comm (k:X) (b+K),Gamma_add_nat_eq_poch_mul (b+K) k (fun j _=>by positivity),
       mul_div_cancel_right₀ _ (Gamma_pos_of_pos hbK).ne']
 have hGc:poch (c+K) k=Gamma ((k:X)+(c+K))/Gamma (c+K):=by
   rw [add_comm (k:X) (c+K),Gamma_add_nat_eq_poch_mul (c+K) k (fun j _=>by positivity),
       mul_div_cancel_right₀ _ (Gamma_pos_of_pos hcK).ne']
 have hG1:poch (1+K) k=Gamma ((k:X)+(1+K))/Gamma (1+K):=by
   rw [add_comm (k:X) (1+K),Gamma_add_nat_eq_poch_mul (1+K) k (fun j _=>by positivity),
       mul_div_cancel_right₀ _ (Gamma_pos_of_pos h1K).ne']
 have hexp:(k:X)^((a+K) - (1+K))*(k:X)^((b+K) - (c+K)) =
     ((k:X)^(1+(c - a - b)))⁻¹:=by
   rw [← rpow_add hk_pos,← rpow_neg hk_pos.le]
   congr 1;ring
 have hrew :
     |poch a (k+K)*poch b (k+K)/(((k+K).factorial:X)*poch c (k+K))| =
     C0 * |Gamma ((k:X)+(a+K))/(Gamma ((k:X)+(1+K))*(k:X)^((a+K) - (1+K))) *
       (Gamma ((k:X)+(b+K))/(Gamma ((k:X)+(c+K))*(k:X)^((b+K) - (c+K))))| *
       ((k:X)^(1+(c - a - b)))⁻¹:=by
   rw [hpoch_a,hpoch_b,hpoch_c,hfac,hGa,hGb,hGc,hG1]
   have hC0_nn:0 ≤ Gamma (1+K)*Gamma (c+K)/(Gamma (a+K)*Gamma (b+K)):=by
     have:=Gamma_pos_of_pos h1K;have:=Gamma_pos_of_pos hcK
     have:=Gamma_pos_of_pos haK;have:=Gamma_pos_of_pos hbK
     positivity
   have hpow_pos:0 < (k:X)^((a+K) - (1+K))*(k:X)^((b+K) - (c+K)):=by positivity
   have hpow_inv_pos:0 < ((k:X)^(1+(c - a - b)))⁻¹:=by positivity
   rw [← hexp,← abs_of_pos hpow_pos]
   dsimp only [C0]
   rw [← abs_of_nonneg hC0_nn,← abs_mul,← abs_mul,← abs_mul]
   congr 1
   have h1:Gamma (a+K)≠0:=(Gamma_pos_of_pos haK).ne'
   have h2:Gamma (b+K)≠0:=(Gamma_pos_of_pos hbK).ne'
   have h3:Gamma (c+K)≠0:=(Gamma_pos_of_pos hcK).ne'
   have h4:Gamma (1+K)≠0:=(Gamma_pos_of_pos h1K).ne'
   have h5:Gamma ((k:X)+(c+K))≠0:=(Gamma_pos_of_pos (by positivity)).ne'
   have h6:Gamma ((k:X)+(1+K))≠0:=(Gamma_pos_of_pos (by positivity)).ne'
   have h7:(k:X)^((a+K) - (1+K))≠0:=(rpow_pos_of_pos hk_pos _).ne'
   have h8:(k:X)^((b+K) - (c+K))≠0:=(rpow_pos_of_pos hk_pos _).ne'
   field_simp
 rw [hrew]
 have hC0_nn:0 ≤ C0:=by
   dsimp only [C0]
   have:=Gamma_pos_of_pos h1K;have:=Gamma_pos_of_pos hcK
   have:=Gamma_pos_of_pos haK;have:=Gamma_pos_of_pos hbK
   positivity
 have hle1:C0 * |Gamma ((k:X)+(a+K))/(Gamma ((k:X)+(1+K))*(k:X)^((a+K) - (1+K))) *
     (Gamma ((k:X)+(b+K))/(Gamma ((k:X)+(c+K))*(k:X)^((b+K) - (c+K))))| ≤
     2 * |C0| + 1:=by
   rw [abs_of_nonneg hC0_nn]
   nlinarith [hk]
 exact mul_le_mul_of_nonneg_right hle1 (by positivity)
set_option maxHeartbeats 400000 in
def gauss_2F1_one {a b c:X} (hc:0 < c) (hcab:0 < c - a - b) (hca:0 < c - a) (hcb:0 < c - b) :
   HasSum (fun k:ℕ=>poch a k*poch b k/((k.factorial:X)*poch c k))
     (Gamma c*Gamma (c - a - b)/(Gamma (c - a)*Gamma (c - b))):=by
 have hstep:∀ d:X,0 < d → 0 < d - a - b → 0 < d - a → 0 < d - b →
     (∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch d k)) =
     ((d - a)*(d - b)/(d*(d - a - b))) *
       (∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch (d+1) k)):=by
   intro d hd hdab hda hdb
   set t:ℕ → X:=fun k=>poch a k*poch b k/((k.factorial:X)*poch d k)
   set t1:ℕ → X:=fun k=>poch a k*poch b k/((k.factorial:X)*poch (d+1) k)
   set W:ℕ → X:=fun k=>(k:X)/(d - a - b)*t k
   have htel:∀ k:ℕ,t k - ((d - a)*(d - b)/(d*(d - a - b)))*t1 k=W k - W (k+1):=by
     intro k
     dsimp only [t,t1,W]
     have hd1:poch (d+1) k=poch d k*(d+(k:X))/d:=by
       have h1:=poch_succ d k
       have h2:=poch_succ' d k
       field_simp [hd.ne'];linarith
     rw [hd1,factorial_succ,poch_succ a k,poch_succ b k,poch_succ d k]
     push_cast
     have hfac:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
     have hpd:poch d k≠0:=poch_ne_zero hd k
     have hdk:d+(k:X)≠0:=by positivity
     have hk1:(k:X)+1≠0:=by positivity
     field_simp [hd.ne',hdab.ne',hfac,hpd,hdk,hk1]
     ring
   have hW0:W 0=0:=by simp [W]
   have hWlim:Tendsto W atTop (nhds 0):=by
     rw [tendsto_zero_iff_norm_tendsto_zero]
     set K:ℕ:=Nat.ceil (|a| + |b| + 2)
     rw [← tendsto_add_atTop_iff_nat K]
     have haK:0 < a+(K:X):=by
       have : |a| + |b| + 2≤(K:X):=Nat.le_ceil _;linarith [neg_abs_le a,abs_nonneg b]
     have hbK:0 < b+(K:X):=by
       have : |a| + |b| + 2≤(K:X):=Nat.le_ceil _;linarith [neg_abs_le b,abs_nonneg a]
     have hdK:0 < d+(K:X):=by positivity
     have h1K:0 < (1:X)+(K:X):=by positivity
     set C0:X:=|poch a K*poch b K/((K.factorial:X)*poch d K)| *
         (Gamma (1+K)*Gamma (d+K)/(Gamma (a+K)*Gamma (b+K)))
     have hlim_prod:=(tendsto_Gamma_add_div_Gamma_add (a+K) (1+K)).mul
         (tendsto_Gamma_add_div_Gamma_add (b+K) (d+K))
     rw [mul_one] at hlim_prod
     have hev:∀ᶠ k:ℕ in atTop,
         |Gamma ((k:X)+(a+K))/(Gamma ((k:X)+(1+K))*(k:X)^((a+K) - (1+K))) *
          (Gamma ((k:X)+(b+K))/(Gamma ((k:X)+(d+K))*(k:X)^((b+K) - (d+K))))| ≤ 2:=by
       have:=(tendsto_order.mp hlim_prod.norm).2 (2:X) (by norm_num)
       filter_upwards [this] with k hk;exact hk.le
     have hpow_zero:Tendsto (fun k:ℕ=>((k:X)^(d - a - b))⁻¹) atTop (nhds 0) :=
       tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hdab).comp tendsto_natCast_atTop_atTop)
     refine squeeze_zero' (g:=fun k:ℕ=>((2*(K:X)+2)*(2 * |C0| + 1)/(d - a - b)) *
         ((k:X)^(d - a - b))⁻¹) (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
         (by simpa using hpow_zero.const_mul _)
     filter_upwards [hev,eventually_ge_atTop 1] with k hk hk1
     have hk_pos:(0:X) < k:=by exact_mod_cast hk1
     rw [Real.norm_eq_abs]
     dsimp only [W,t]
     rw [abs_mul,abs_div,abs_of_nonneg (cast_nonneg _),abs_of_pos hdab]
     have hkK:((k+K:ℕ):X)≤(2*(K:X)+2)*(k:X):=by
       push_cast
       have hk1r:(1:X) ≤ k:=by exact_mod_cast hk1
       nlinarith [cast_nonneg (α:=X) K]
     have hpoch_a:poch a (k+K)=poch a K*poch (a+K) k:=by rw [add_comm,poch_add]
     have hpoch_b:poch b (k+K)=poch b K*poch (b+K) k:=by rw [add_comm,poch_add]
     have hpoch_d:poch d (k+K)=poch d K*poch (d+K) k:=by rw [add_comm,poch_add]
     have hfac:((k+K).factorial:X)=(K.factorial:X)*poch (1+K) k:=by
       rw [← poch_one,← poch_one,add_comm,poch_add]
     have hGa:poch (a+K) k=Gamma ((k:X)+(a+K))/Gamma (a+K):=by
       rw [add_comm (k:X) (a+K),Gamma_add_nat_eq_poch_mul (a+K) k (fun j _=>by positivity),
           mul_div_cancel_right₀ _ (Gamma_pos_of_pos haK).ne']
     have hGb:poch (b+K) k=Gamma ((k:X)+(b+K))/Gamma (b+K):=by
       rw [add_comm (k:X) (b+K),Gamma_add_nat_eq_poch_mul (b+K) k (fun j _=>by positivity),
           mul_div_cancel_right₀ _ (Gamma_pos_of_pos hbK).ne']
     have hGd:poch (d+K) k=Gamma ((k:X)+(d+K))/Gamma (d+K):=by
       rw [add_comm (k:X) (d+K),Gamma_add_nat_eq_poch_mul (d+K) k (fun j _=>by positivity),
           mul_div_cancel_right₀ _ (Gamma_pos_of_pos hdK).ne']
     have hG1:poch (1+K) k=Gamma ((k:X)+(1+K))/Gamma (1+K):=by
       rw [add_comm (k:X) (1+K),Gamma_add_nat_eq_poch_mul (1+K) k (fun j _=>by positivity),
           mul_div_cancel_right₀ _ (Gamma_pos_of_pos h1K).ne']
     have hexp:(k:X)^((a+K) - (1+K))*(k:X)^((b+K) - (d+K)) =
         ((k:X)^(1+(d - a - b)))⁻¹:=by
       rw [← rpow_add hk_pos,← rpow_neg hk_pos.le];congr 1;ring
     have ht_le : |poch a (k+K)*poch b (k+K)/(((k+K).factorial:X)*poch d (k+K))| ≤
         (2 * |C0| + 1)*((k:X)^(1+(d - a - b)))⁻¹:=by
       have hrew :
           |poch a (k+K)*poch b (k+K)/(((k+K).factorial:X)*poch d (k+K))| =
           C0 * |Gamma ((k:X)+(a+K))/(Gamma ((k:X)+(1+K))*(k:X)^((a+K) - (1+K))) *
             (Gamma ((k:X)+(b+K))/(Gamma ((k:X)+(d+K))*(k:X)^((b+K) - (d+K))))| *
             ((k:X)^(1+(d - a - b)))⁻¹:=by
         rw [hpoch_a,hpoch_b,hpoch_d,hfac,hGa,hGb,hGd,hG1]
         have hC0_nn:0 ≤ Gamma (1+K)*Gamma (d+K)/(Gamma (a+K)*Gamma (b+K)):=by
           have:=Gamma_pos_of_pos h1K;have:=Gamma_pos_of_pos hdK
           have:=Gamma_pos_of_pos haK;have:=Gamma_pos_of_pos hbK;positivity
         have hpow_pos:0 < (k:X)^((a+K) - (1+K))*(k:X)^((b+K) - (d+K)):=by positivity
         rw [← hexp,← abs_of_pos hpow_pos]
         dsimp only [C0];rw [← abs_of_nonneg hC0_nn,← abs_mul,← abs_mul,← abs_mul];congr 1
         have h1:Gamma (a+K)≠0:=(Gamma_pos_of_pos haK).ne'
         have h2:Gamma (b+K)≠0:=(Gamma_pos_of_pos hbK).ne'
         have h3:Gamma (d+K)≠0:=(Gamma_pos_of_pos hdK).ne'
         have h4:Gamma (1+K)≠0:=(Gamma_pos_of_pos h1K).ne'
         have h5:Gamma ((k:X)+(d+K))≠0:=(Gamma_pos_of_pos (by positivity)).ne'
         have h6:Gamma ((k:X)+(1+K))≠0:=(Gamma_pos_of_pos (by positivity)).ne'
         have h7:(k:X)^((a+K) - (1+K))≠0:=(rpow_pos_of_pos hk_pos _).ne'
         have h8:(k:X)^((b+K) - (d+K))≠0:=(rpow_pos_of_pos hk_pos _).ne'
         field_simp
       rw [hrew]
       have hC0_nn:0 ≤ C0:=by
         dsimp only [C0]
         have:=Gamma_pos_of_pos h1K;have:=Gamma_pos_of_pos hdK
         have:=Gamma_pos_of_pos haK;have:=Gamma_pos_of_pos hbK;positivity
       have hle1:C0 * |Gamma ((k:X)+(a+K))/(Gamma ((k:X)+(1+K))*(k:X)^((a+K) - (1+K))) *
           (Gamma ((k:X)+(b+K))/(Gamma ((k:X)+(d+K))*(k:X)^((b+K) - (d+K))))| ≤
           2 * |C0| + 1:=by rw [abs_of_nonneg hC0_nn];nlinarith [hk]
       exact mul_le_mul_of_nonneg_right hle1 (by positivity)
     have hkrpow:(k:X)*((k:X)^(1+(d - a - b)))⁻¹=((k:X)^(d - a - b))⁻¹:=by
       rw [rpow_add hk_pos,rpow_one,mul_inv,← mul_assoc,mul_inv_cancel₀ hk_pos.ne',one_mul]
     calc ((k+K:ℕ):X)/(d - a - b) *
             |poch a (k+K)*poch b (k+K)/(((k+K).factorial:X)*poch d (k+K))|
         ≤ ((2*(K:X)+2)*(k:X)/(d - a - b))*((2 * |C0| + 1)*((k:X)^(1+(d - a - b)))⁻¹) :=
           mul_le_mul (div_le_div_of_nonneg_right hkK hdab.le) ht_le (abs_nonneg _) (by positivity)
       _ = ((2*(K:X)+2)*(2 * |C0| + 1)/(d - a - b))*((k:X)*((k:X)^(1+(d - a - b)))⁻¹):=by ring
       _ = ((2*(K:X)+2)*(2 * |C0| + 1)/(d - a - b))*((k:X)^(d - a - b))⁻¹:=by rw [hkrpow]
   have hs0:=(summable_norm_2F1_one hd hdab).of_norm
   have hd1p:0 < d+1:=by linarith
   have hd1ab:0 < d+1 - a - b:=by linarith
   have hs1:=(summable_norm_2F1_one hd1p hd1ab).of_norm
   have hdiff_has:HasSum (fun k=>t k - ((d - a)*(d - b)/(d*(d - a - b)))*t1 k) 0:=by
     have hpart:∀ N:ℕ,(∑ k∈range N,(t k - ((d - a)*(d - b)/(d*(d - a - b)))*t1 k)) =
         -W N:=fun N=>by
       induction N with
       | zero=>simp [hW0]
       | succ N ih=>rw [sum_range_succ,ih,htel N];ring
     rw [hasSum_iff_tendsto_nat_of_summable_norm]
     · simp_rw [hpart];simpa using hWlim.neg
     · set coef:=(d - a)*(d - b)/(d*(d - a - b))
       have hdom:Summable (fun k:ℕ=>‖t k‖ + |coef| * ‖t1 k‖) :=
         (summable_norm_2F1_one hd hdab).add ((summable_norm_2F1_one hd1p hd1ab).mul_left |coef|)
       refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_) hdom
       calc ‖t k - coef*t1 k‖≤‖t k‖+‖coef*t1 k‖:=norm_sub_le _ _
         _ = ‖t k‖ + |coef| * ‖t1 k‖:=by rw [norm_mul,Real.norm_eq_abs coef]
   have hdiff_eq:=hdiff_has.tsum_eq
   rw [hs0.tsum_sub (hs1.mul_left _),tsum_mul_left] at hdiff_eq
   linarith
 have hiter:∀ N:ℕ,
     (∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch c k)) =
     (poch (c - a) N*poch (c - b) N/(poch c N*poch (c - a - b) N)) *
       (∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch (c+(N:X)) k)):=by
   intro N
   induction N with
   | zero=>simp [poch_zero]
   | succ N ih =>
     rw [ih,hstep (c+(N:X)) (by positivity) (by linarith [cast_nonneg (α:=X) N,hcab])
         (by linarith [cast_nonneg (α:=X) N,hca]) (by linarith [cast_nonneg (α:=X) N,hcb])]
     have hcast:c+((N+1:ℕ):X)=c+(N:X)+1:=by push_cast;ring
     have hab1:c+(N:X) - a - b=(c - a - b)+(N:X):=by ring
     have ha1:c+(N:X) - a=(c - a)+(N:X):=by ring
     have hb1:c+(N:X) - b=(c - b)+(N:X):=by ring
     rw [hcast,poch_succ (c - a) N,poch_succ (c - b) N,poch_succ c N,poch_succ (c - a - b) N,hab1,ha1,hb1]
     rw [← mul_assoc,div_mul_div_comm]
     congr 1;congr 1 <;> ring
 have hF_lim:Tendsto (fun N:ℕ=>∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch (c+(N:X)) k))
     atTop (nhds 1):=by
   have hnorm_c:=summable_norm_2F1_one hc hcab
   have htail_sum:Summable (fun k:ℕ=>‖poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch c (k+1))‖) :=
     (summable_nat_add_iff 1).mpr hnorm_c
   set M:=∑' k:ℕ,‖poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch c (k+1))‖
   have hM_nn:0 ≤ M:=tsum_nonneg (fun _=>norm_nonneg _)
   rw [Metric.tendsto_atTop]
   intro ε hε
   obtain ⟨N0,hN0⟩:=exists_nat_gt (c*M/ε)
   refine ⟨N0,fun N hN=>?_⟩
   rw [Real.dist_eq]
   have hsN:=(summable_norm_2F1_one (a:=a) (b:=b) (by positivity:0 < c+(N:X))
     (by linarith [cast_nonneg (α:=X) N,hcab])).of_norm
   rw [hsN.tsum_eq_zero_add]
   simp only [poch_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,add_sub_cancel_left]
   have hterm_le:∀ k:ℕ,
       ‖poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch (c+(N:X)) (k+1))‖ ≤
       (c/(c+(N:X)))*‖poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch c (k+1))‖:=by
     intro k
     have hpoch_le:poch c (k+1)/poch (c+(N:X)) (k+1) ≤ c/(c+(N:X)):=by
       rw [poch_succ',poch_succ']
       have hrat1:poch (c+1) k/poch (c+(N:X)+1) k≤1:=by
         rw [div_le_one (poch_pos (by positivity) k)]
         unfold poch
         exact prod_le_prod (fun j _=>by positivity) (fun j _=>by linarith [cast_nonneg (α:=X) N])
       calc c*poch (c+1) k/((c+(N:X))*poch (c+(N:X)+1) k)
           = (c/(c+(N:X)))*(poch (c+1) k/poch (c+(N:X)+1) k):=by rw [mul_div_mul_comm]
         _≤(c/(c+(N:X)))*1:=mul_le_mul_of_nonneg_left hrat1 (by positivity)
         _ = c/(c+(N:X)):=mul_one _
     have hpc:0 < poch c (k+1):=poch_pos hc (k+1)
     have hpcN:0 < poch (c+(N:X)) (k+1):=poch_pos (by positivity) (k+1)
     rw [Real.norm_eq_abs,Real.norm_eq_abs]
     have hrew:poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch (c+(N:X)) (k+1)) =
         (poch c (k+1)/poch (c+(N:X)) (k+1)) *
         (poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch c (k+1))):=by
       field_simp [hpc.ne',hpcN.ne']
     rw [hrew,abs_mul,abs_of_pos (div_pos hpc hpcN)]
     exact mul_le_mul_of_nonneg_right hpoch_le (abs_nonneg _)
   have htsum_N_norm:Summable (fun k:ℕ =>
       ‖poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch (c+(N:X)) (k+1))‖) :=
     (summable_nat_add_iff 1).mpr (summable_norm_2F1_one (a:=a) (b:=b) (by positivity) (by linarith [cast_nonneg (α:=X) N,hcab]))
   calc |∑' k:ℕ,poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch (c+(N:X)) (k+1))|
       = ‖∑' k:ℕ,poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch (c+(N:X)) (k+1))‖ :=
         (Real.norm_eq_abs _).symm
     _≤∑' k:ℕ,‖poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch (c+(N:X)) (k+1))‖ :=
         norm_tsum_le_tsum_norm htsum_N_norm
     _≤∑' k:ℕ,(c/(c+(N:X))) *
           ‖poch a (k+1)*poch b (k+1)/(((k+1).factorial:X)*poch c (k+1))‖ :=
         htsum_N_norm.tsum_le_tsum hterm_le (htail_sum.mul_left _)
     _ = (c/(c+(N:X)))*M:=tsum_mul_left
     _ < ε:=by
         have hN_ge:(N0:X)≤(N:X):=by exact_mod_cast hN
         have hden:0 < c+(N:X):=by positivity
         rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
         have h1:c*M < ε*(N0:X):=by rw [div_lt_iff₀ hε] at hN0;linarith
         nlinarith
 have hP_lim:Tendsto (fun N:ℕ=>poch (c - a) N*poch (c - b) N/(poch c N*poch (c - a - b) N))
     atTop (nhds (Gamma c*Gamma (c - a - b)/(Gamma (c - a)*Gamma (c - b)))):=by
   have h1:=tendsto_Gamma_add_div_Gamma_add (c - a) c
   have h2:=tendsto_Gamma_add_div_Gamma_add (c - b) (c - a - b)
   have hprod:=(h1.mul h2).const_mul (Gamma c*Gamma (c - a - b)/(Gamma (c - a)*Gamma (c - b)))
   rw [mul_one,mul_one] at hprod
   refine hprod.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hN_pos:(0:X) < N:=by exact_mod_cast hN
   have hp1:poch (c - a) N=Gamma ((N:X)+(c - a))/Gamma (c - a):=by
     rw [add_comm,Gamma_add_nat_eq_poch_mul (c - a) N (fun j _=>by positivity),
         mul_div_cancel_right₀ _ (Gamma_pos_of_pos hca).ne']
   have hp2:poch (c - b) N=Gamma ((N:X)+(c - b))/Gamma (c - b):=by
     rw [add_comm,Gamma_add_nat_eq_poch_mul (c - b) N (fun j _=>by positivity),
         mul_div_cancel_right₀ _ (Gamma_pos_of_pos hcb).ne']
   have hp3:poch c N=Gamma ((N:X)+c)/Gamma c:=by
     rw [add_comm,Gamma_add_nat_eq_poch_mul c N (fun j _=>by positivity),
         mul_div_cancel_right₀ _ (Gamma_pos_of_pos hc).ne']
   have hp4:poch (c - a - b) N=Gamma ((N:X)+(c - a - b))/Gamma (c - a - b):=by
     rw [add_comm,Gamma_add_nat_eq_poch_mul (c - a - b) N (fun j _=>by positivity),
         mul_div_cancel_right₀ _ (Gamma_pos_of_pos hcab).ne']
   have hexp:(N:X)^((c - a) - c)*(N:X)^((c - b) - (c - a - b))=1:=by
     rw [← rpow_add hN_pos];simp
   rw [hp1,hp2,hp3,hp4]
   have hG1:Gamma (c - a)≠0:=(Gamma_pos_of_pos hca).ne'
   have hG2:Gamma (c - b)≠0:=(Gamma_pos_of_pos hcb).ne'
   have hG3:Gamma c≠0:=(Gamma_pos_of_pos hc).ne'
   have hG4:Gamma (c - a - b)≠0:=(Gamma_pos_of_pos hcab).ne'
   have hG5:Gamma ((N:X)+c)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
   have hG6:Gamma ((N:X)+(c - a - b))≠0:=(Gamma_pos_of_pos (by positivity)).ne'
   have hN1:(N:X)^((c - a) - c)≠0:=(rpow_pos_of_pos hN_pos _).ne'
   have hN2:(N:X)^((c - b) - (c - a - b))≠0:=(rpow_pos_of_pos hN_pos _).ne'
   calc Gamma c*Gamma (c - a - b)/(Gamma (c - a)*Gamma (c - b)) *
           (Gamma ((N:X)+(c - a))/(Gamma ((N:X)+c)*(N:X)^((c - a) - c)) *
             (Gamma ((N:X)+(c - b))/(Gamma ((N:X)+(c - a - b))*(N:X)^((c - b) - (c - a - b)))))
       = (Gamma ((N:X)+(c - a))/Gamma (c - a)*(Gamma ((N:X)+(c - b))/Gamma (c - b)) /
           (Gamma ((N:X)+c)/Gamma c*(Gamma ((N:X)+(c - a - b))/Gamma (c - a - b)))) /
           ((N:X)^((c - a) - c)*(N:X)^((c - b) - (c - a - b))):=by field_simp
     _ = Gamma ((N:X)+(c - a))/Gamma (c - a)*(Gamma ((N:X)+(c - b))/Gamma (c - b)) /
           (Gamma ((N:X)+c)/Gamma c*(Gamma ((N:X)+(c - a - b))/Gamma (c - a - b))):=by
         rw [hexp,div_one]
 have htot:=hP_lim.mul hF_lim
 rw [mul_one] at htot
 have hconst:(fun _:ℕ=>∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch c k)) =
     (fun N:ℕ=>(poch (c - a) N*poch (c - b) N/(poch c N*poch (c - a - b) N)) *
       (∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch (c+(N:X)) k))) :=
   funext hiter
 have heq:(∑' k:ℕ,poch a k*poch b k/((k.factorial:X)*poch c k)) =
     Gamma c*Gamma (c - a - b)/(Gamma (c - a)*Gamma (c - b)) :=
   tendsto_nhds_unique (hconst ▸ tendsto_const_nhds) htot
 rw [← heq]
 exact (summable_norm_2F1_one hc hcab).of_norm.hasSum
def clausen_coeff {a b:X} (h2ab:∀ k:ℕ,(k:X)+2*a+2*b≠0)
   (hc_ne:∀ k:ℕ,(k:X)+(a+b+1/2)≠0) (k:ℕ) :
   (∑ j∈range (k+1),
     (poch a j*poch b j/((j.factorial:X)*poch (a+b+1/2) j)) *
     (poch a (k - j)*poch b (k - j)/(((k - j).factorial:X)*poch (a+b+1/2) (k - j)))) =
   poch (2*a) k*poch (2*b) k*poch (a+b) k /
     ((k.factorial:X)*poch (2*a+2*b) k*poch (a+b+1/2) k):=by
 set c:X:=a+b+1/2
 set f:ℕ → X:=fun j=>poch a j*poch b j/((j.factorial:X)*poch c j)
 have hf_rec:∀ j:ℕ,((j:X)+1)*((j:X)+c)*f (j+1)=((j:X)+a)*((j:X)+b)*f j:=by
   intro j;dsimp only [f]
   rw [poch_succ a j,poch_succ b j,poch_succ c j,factorial_succ]
   push_cast
   have hfac:(j.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero j)
   have hpc:poch c j≠0:=by
     unfold poch;rw [prod_ne_zero_iff];intro i _;rw [add_comm];exact hc_ne i
   have hj1:(j:X)+1≠0:=by positivity
   have hjc:c+(j:X)≠0:=by rw [add_comm];exact hc_ne j
   field_simp [hfac,hpc,hj1,hjc];ring
 set u:ℕ → X:=fun n=>∑ j∈range (n+1),f j*f (n - j)
 set p:ℕ → X:=fun n=>∑ j∈range (n+1),(j:X)*((n - j:ℕ):X)*f j*f (n - j)
 set h:ℕ → X:=fun n=>∑ j∈range (n+1),(j:X)*((j:X) - 1)*f j*f (n - j)
 have hsym_g:∀ n:ℕ,(∑ j∈range (n+1),(j:X)*f j*f (n - j))=((n:X)/2)*u n:=by
   intro n
   have hrev:(∑ j∈range (n+1),(j:X)*f j*f (n - j)) =
       ∑ j∈range (n+1),((n - j:ℕ):X)*f j*f (n - j):=by
     rw [← Finset.sum_range_reflect (fun j=>(j:X)*f j*f (n - j)) (n+1)]
     refine sum_congr rfl (fun j hj=>?_)
     have hj':j ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
     have h1:n+1 - 1 - j=n - j:=by omega
     have h2:n - (n - j)=j:=by omega
     rw [h1,h2];ring
   have hadd:2*(∑ j∈range (n+1),(j:X)*f j*f (n - j))=(n:X)*u n:=by
     calc 2*(∑ j∈range (n+1),(j:X)*f j*f (n - j))
         = (∑ j∈range (n+1),(j:X)*f j*f (n - j)) +
           (∑ j∈range (n+1),((n - j:ℕ):X)*f j*f (n - j)):=by rw [← hrev];ring
       _ = ∑ j∈range (n+1),((j:X)+((n - j:ℕ):X))*(f j*f (n - j)):=by
           rw [← sum_add_distrib];refine sum_congr rfl (fun _ _=>by ring)
       _ = ∑ j∈range (n+1),(n:X)*(f j*f (n - j)):=by
           refine sum_congr rfl (fun j hj=>?_)
           have hj':j ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
           rw [Nat.cast_sub hj'];ring
       _ = (n:X)*u n:=by rw [← mul_sum]
   linarith
 have hsym_p:∀ n:ℕ,
     (∑ j∈range (n+1),(j:X)*((j:X) - 1)*((n - j:ℕ):X)*f j*f (n - j)) =
     (((n:X) - 2)/2)*p n:=by
   intro n
   have hrev:(∑ j∈range (n+1),(j:X)*((j:X) - 1)*((n - j:ℕ):X)*f j*f (n - j)) =
       ∑ j∈range (n+1),((n - j:ℕ):X)*(((n - j:ℕ):X) - 1)*(j:X)*f j*f (n - j):=by
     rw [← Finset.sum_range_reflect (fun j=>(j:X)*((j:X) - 1)*((n - j:ℕ):X)*f j*f (n - j)) (n+1)]
     refine sum_congr rfl (fun j hj=>?_)
     have hj':j ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
     have h1:n+1 - 1 - j=n - j:=by omega
     have h2:n - (n - j)=j:=by omega
     rw [h1,h2];ring
   have hadd:2*(∑ j∈range (n+1),(j:X)*((j:X) - 1)*((n - j:ℕ):X)*f j*f (n - j)) =
       ((n:X) - 2)*p n:=by
     calc 2*(∑ j∈range (n+1),(j:X)*((j:X) - 1)*((n - j:ℕ):X)*f j*f (n - j))
         = (∑ j∈range (n+1),(j:X)*((j:X) - 1)*((n - j:ℕ):X)*f j*f (n - j)) +
           (∑ j∈range (n+1),((n - j:ℕ):X)*(((n - j:ℕ):X) - 1)*(j:X)*f j*f (n - j)):=by
           rw [← hrev];ring
       _ = ∑ j∈range (n+1),(((j:X) - 1)+(((n - j:ℕ):X) - 1)) *
             ((j:X)*((n - j:ℕ):X)*f j*f (n - j)):=by
           rw [← sum_add_distrib];refine sum_congr rfl (fun _ _=>by ring)
       _ = ∑ j∈range (n+1),((n:X) - 2)*((j:X)*((n - j:ℕ):X)*f j*f (n - j)):=by
           refine sum_congr rfl (fun j hj=>?_)
           have hj':j ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
           rw [Nat.cast_sub hj'];ring
       _ = ((n:X) - 2)*p n:=by rw [← mul_sum]
   linarith
 have hid0:∀ n:ℕ,h n+p n=(n:X)*((n:X) - 1)/2*u n:=by
   intro n
   have hsum:h n+p n=((n:X) - 1)*(∑ j∈range (n+1),(j:X)*f j*f (n - j)):=by
     dsimp only [h,p]
     rw [← sum_add_distrib,mul_sum]
     refine sum_congr rfl (fun j hj=>?_)
     have hj':j ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
     rw [Nat.cast_sub hj'];ring
   rw [hsum,hsym_g n];ring
 have hid1:∀ n:ℕ,h (n+1)+c*(((n:X)+1)/2)*u (n+1) =
     h n+((a+b+1)*((n:X)/2)+a*b)*u n:=by
   intro n
   have hL:(∑ j∈range (n+1),((j:X)+1)*((j:X)+c)*f (j+1)*f (n - j)) =
       h (n+1)+c*(((n:X)+1)/2)*u (n+1):=by
     have hshift:(∑ j∈range (n+1),((j:X)+1)*((j:X)+c)*f (j+1)*f (n - j)) =
         ∑ i∈range (n+2),(i:X)*(((i:X) - 1)+c)*f i*f (n+1 - i):=by
       symm
       rw [Finset.sum_range_succ' (fun i:ℕ=>(i:X)*(((i:X) - 1)+c)*f i*f (n+1 - i)) (n+1)]
       simp only [Nat.cast_zero,zero_mul,add_zero]
       refine sum_congr rfl (fun j _=>?_)
       have:n+1 - (j+1)=n - j:=by omega
       rw [this];push_cast;ring
     rw [hshift]
     have hsplit:(∑ i∈range (n+2),(i:X)*(((i:X) - 1)+c)*f i*f (n+1 - i)) =
         h (n+1)+c*(∑ i∈range (n+2),(i:X)*f i*f (n+1 - i)):=by
       dsimp only [h];rw [mul_sum,← sum_add_distrib]
       refine sum_congr rfl (fun _ _=>by ring)
     rw [hsplit,hsym_g (n+1)];push_cast;ring
   have hR:(∑ j∈range (n+1),((j:X)+a)*((j:X)+b)*f j*f (n - j)) =
       h n+((a+b+1)*((n:X)/2)+a*b)*u n:=by
     have hsplit:(∑ j∈range (n+1),((j:X)+a)*((j:X)+b)*f j*f (n - j)) =
         h n+(a+b+1)*(∑ j∈range (n+1),(j:X)*f j*f (n - j))+a*b*u n:=by
       dsimp only [h,u];rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
       refine sum_congr rfl (fun _ _=>by ring)
     rw [hsplit,hsym_g n];ring
   rw [← hL,← hR]
   refine sum_congr rfl (fun j _=>by rw [hf_rec j])
 have hid2:∀ n:ℕ,((n:X)/2+a+b)*(p (n+1) - p n)=a*b*((n:X)/2)*u n:=by
   intro n
   have hL:(∑ j∈range (n+1),((j:X)+1)*((j:X)+c)*f (j+1)*(((n - j:ℕ):X)*f (n - j))) =
       (((n:X) - 1)/2+c)*p (n+1):=by
     have hshift:(∑ j∈range (n+1),((j:X)+1)*((j:X)+c)*f (j+1)*(((n - j:ℕ):X)*f (n - j))) =
         ∑ i∈range (n+2),(i:X)*(((i:X) - 1)+c)*((n+1 - i:ℕ):X)*f i*f (n+1 - i):=by
       symm
       rw [Finset.sum_range_succ' (fun i:ℕ=>(i:X)*(((i:X) - 1)+c)*((n+1 - i:ℕ):X)*f i*f (n+1 - i)) (n+1)]
       simp only [Nat.cast_zero,zero_mul,add_zero]
       refine sum_congr rfl (fun j _=>?_)
       have:n+1 - (j+1)=n - j:=by omega
       rw [this];push_cast;ring
     rw [hshift]
     have hsplit:(∑ i∈range (n+2),(i:X)*(((i:X) - 1)+c)*((n+1 - i:ℕ):X)*f i*f (n+1 - i)) =
         (∑ i∈range (n+2),(i:X)*((i:X) - 1)*((n+1 - i:ℕ):X)*f i*f (n+1 - i)) +
         c*p (n+1):=by
       dsimp only [p];rw [mul_sum,← sum_add_distrib]
       refine sum_congr rfl (fun _ _=>by ring)
     rw [hsplit,hsym_p (n+1)];push_cast;ring
   have hR:(∑ j∈range (n+1),((j:X)+a)*((j:X)+b)*f j*(((n - j:ℕ):X)*f (n - j))) =
       ((n:X)/2+a+b)*p n+a*b*((n:X)/2)*u n:=by
     have hsym_ng:(∑ j∈range (n+1),((n - j:ℕ):X)*f j*f (n - j))=((n:X)/2)*u n:=by
       have h1:(∑ j∈range (n+1),(j:X)*f j*f (n - j)) +
           (∑ j∈range (n+1),((n - j:ℕ):X)*f j*f (n - j))=(n:X)*u n:=by
         dsimp only [u];rw [← sum_add_distrib,mul_sum]
         refine sum_congr rfl (fun j hj=>?_)
         have hj':j ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
         rw [Nat.cast_sub hj'];ring
       linarith [hsym_g n]
     have hsplit:(∑ j∈range (n+1),((j:X)+a)*((j:X)+b)*f j*(((n - j:ℕ):X)*f (n - j))) =
         (∑ j∈range (n+1),(j:X)*((j:X) - 1)*((n - j:ℕ):X)*f j*f (n - j)) +
         (a+b+1)*p n+a*b*(∑ j∈range (n+1),((n - j:ℕ):X)*f j*f (n - j)):=by
       dsimp only [p];rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
       refine sum_congr rfl (fun _ _=>by ring)
     rw [hsplit,hsym_p n,hsym_ng];ring
   have heq:(((n:X) - 1)/2+c)*p (n+1) =
       ((n:X)/2+a+b)*p n+a*b*((n:X)/2)*u n:=by
     rw [← hL,← hR]
     refine sum_congr rfl (fun j _=>by rw [hf_rec j])
   have hc_eq:((n:X) - 1)/2+c=(n:X)/2+a+b:=by dsimp [c];ring
   rw [hc_eq] at heq
   linarith
 have hu_rec:∀ n:ℕ,((n:X)+2*a+2*b)*((n:X)+1)*((n:X)+c)*u (n+1) =
     ((n:X)+2*a)*((n:X)+2*b)*((n:X)+a+b)*u n:=by
   intro n
   have h0n:=hid0 n
   have h0s:=hid0 (n+1)
   push_cast at h0s
   have h1n:=hid1 n
   have h2n:=hid2 n
   have hpdiff:p (n+1) - p n =
       ((n:X)+1)*((n:X)+c)/2*u (n+1) - ((n:X)*((n:X)+a+b)/2+a*b)*u n:=by
     linarith
   rw [hpdiff] at h2n
   linear_combination 4*h2n
 change u k=_
 induction k with
 | zero=>simp [u,f,poch_zero]
 | succ k ih =>
   have hrec:=hu_rec k
   rw [ih] at hrec
   have hne1:(k:X)+2*a+2*b≠0:=h2ab k
   have hne2:(k:X)+1≠0:=by positivity
   have hne3:(k:X)+c≠0:=hc_ne k
   have hfac:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
   have hp2ab:poch (2*a+2*b) k≠0:=by
     unfold poch;rw [prod_ne_zero_iff];intro i _;rw [add_comm,← add_assoc];exact h2ab i
   have hpc:poch c k≠0:=by
     unfold poch;rw [prod_ne_zero_iff];intro i _;rw [add_comm];exact hc_ne i
   have hprod_ne:((k:X)+2*a+2*b)*((k:X)+1)*((k:X)+c)≠0:=by
     exact mul_ne_zero (mul_ne_zero hne1 hne2) hne3
   rw [poch_succ (2*a) k,poch_succ (2*b) k,poch_succ (a+b) k,
       poch_succ (2*a+2*b) k,poch_succ c k,factorial_succ]
   push_cast
   apply mul_left_cancel₀ hprod_ne
   rw [hrec]
   have hne1':2*a+2*b+(k:X)≠0:=by rw [add_comm,← add_assoc];exact h2ab k
   have hne3':c+(k:X)≠0:=by rw [add_comm];exact hc_ne k
   have hden1:(k.factorial:X)*poch (2*a+2*b) k*poch c k≠0 :=
     mul_ne_zero (mul_ne_zero hfac hp2ab) hpc
   have hden2:(((k:X)+1)*(k.factorial:X))*(poch (2*a+2*b) k*(2*a+2*b+(k:X))) *
       (poch c k*(c+(k:X)))≠0 :=
     mul_ne_zero (mul_ne_zero (mul_ne_zero hne2 hfac) (mul_ne_zero hp2ab hne1')) (mul_ne_zero hpc hne3')
   rw [mul_div_assoc',mul_div_assoc',div_eq_div_iff hden1 hden2]
   ring
noncomputable def W_term (x d:X) (m:ℕ):X :=
 poch (1+2*x - d) m*poch (1 - 2*x - d) m*poch (1 - d) m /
   (((m+1).factorial:X)*poch (1 - 2*d) m*poch (1/2 - d) (m+1))
noncomputable def W_closed (x d:X):X :=
 (2/(d^2 - 4*x^2)) *
   ((Gamma (1/2)*Gamma (1/2 - d) /
     (Gamma (1/2+x - d/2)*Gamma (1/2 - x - d/2)))^2 - 1)
def watson_id {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) :
   HasSum (fun m:ℕ=>W_term x d m) (W_closed x d):=by
 set a:X:=x - d/2
 set b:X:=-x - d/2
 set c:X:=1/2 - d
 have hcab_eq:a+b+1/2=c:=by dsimp [a,b,c];ring
 have hc_pos:0 < c:=by dsimp [c];linarith
 have hcab_pos:0 < c - a - b:=by dsimp [a,b,c];linarith
 have hca_pos:0 < c - a:=by dsimp [a,c];linarith
 have hcb_pos:0 < c - b:=by dsimp [b,c];linarith
 have hgauss:=gauss_2F1_one hc_pos hcab_pos hca_pos hcb_pos
 have hnorm:=summable_norm_2F1_one hc_pos hcab_pos
 set f:ℕ → X:=fun k=>poch a k*poch b k/((k.factorial:X)*poch c k)
 have hcauchy:HasSum (fun k:ℕ=>∑ j∈range (k+1),f j*f (k - j))
     ((Gamma c*Gamma (c - a - b)/(Gamma (c - a)*Gamma (c - b)))^2):=by
   have hcp:=hasSum_sum_range_mul_of_summable_norm hnorm hnorm
   rw [sq,← hgauss.tsum_eq]
   exact hcp
 have h2ab:∀ k:ℕ,(k:X)+2*a+2*b≠0:=by
   intro k
   have h1:(k:X)+2*a+2*b=(k:X) - 2*d:=by dsimp [a,b];ring
   rw [h1]
   cases k with
   | zero=>simp;linarith
   | succ k=>push_cast;linarith [cast_nonneg (α:=X) k]
 have hc_ne:∀ k:ℕ,(k:X)+(a+b+1/2)≠0:=by
   intro k;rw [hcab_eq];linarith [cast_nonneg (α:=X) k]
 have h3F2:HasSum (fun k:ℕ =>
     poch (2*a) k*poch (2*b) k*poch (a+b) k /
       ((k.factorial:X)*poch (2*a+2*b) k*poch c k))
     ((Gamma (1/2)*Gamma (1/2 - d) /
       (Gamma (1/2+x - d/2)*Gamma (1/2 - x - d/2)))^2):=by
   have hval:Gamma c*Gamma (c - a - b)/(Gamma (c - a)*Gamma (c - b)) =
       Gamma (1/2)*Gamma (1/2 - d) /
         (Gamma (1/2+x - d/2)*Gamma (1/2 - x - d/2)):=by
     have h1:c - a - b=1/2:=by dsimp [a,b,c];ring
     have h2:c - a=1/2 - x - d/2:=by dsimp [a,c];ring
     have h3:c - b=1/2+x - d/2:=by dsimp [b,c];ring
     rw [h1,h2,h3];ring
   rw [← hval]
   refine hcauchy.congr_fun (fun k=>?_)
   have hcl:=clausen_coeff h2ab hc_ne k
   rw [hcab_eq] at hcl
   exact hcl.symm
 have hshift:=(hasSum_nat_add_iff' 1).mpr h3F2
 simp only [Finset.sum_range_one,poch_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] at hshift
 have hne_pref:(d^2 - 4*x^2)/2≠0:=by nlinarith
 have hscaled:=hshift.mul_left (2/(d^2 - 4*x^2))
 refine hscaled.congr_fun (fun m=>?_)
 have h2a:2*a=2*x - d:=by dsimp [a];ring
 have h2b:2*b=-2*x - d:=by dsimp [b];ring
 have hab:a+b=-d:=by dsimp [a,b];ring
 have h2ab':2*a+2*b=-2*d:=by dsimp [a,b];ring
 rw [h2ab',h2a,h2b,hab]
 rw [poch_succ' (2*x - d) m,poch_succ' (-2*x - d) m,poch_succ' (-d) m,poch_succ' (-2*d) m]
 have h1:2*x - d+1=1+2*x - d:=by ring
 have h2:-2*x - d+1=1 - 2*x - d:=by ring
 have h3:-d+1=1 - d:=by ring
 have h4:-2*d+1=1 - 2*d:=by ring
 rw [h1,h2,h3,h4]
 dsimp only [W_term,c]
 have hd_ne:d≠0:=hd0.ne'
 have hdx_ne:d^2 - 4*x^2≠0:=by nlinarith
 have hfac:((m+1).factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero _)
 have hp1:poch (1 - 2*d) m≠0:=poch_ne_zero (by linarith) m
 have hp2:poch (1/2 - d) (m+1)≠0:=poch_ne_zero (by linarith) (m+1)
 have hden1:(d^2 - 4*x^2)*(((m+1).factorial:X)*(-2*d*poch (1 - 2*d) m)*poch (1/2 - d) (m+1))≠0 :=
   mul_ne_zero hdx_ne (mul_ne_zero (mul_ne_zero hfac (mul_ne_zero (by linarith) hp1)) hp2)
 have hden2:((m+1).factorial:X)*poch (1 - 2*d) m*poch (1/2 - d) (m+1)≠0 :=
   mul_ne_zero (mul_ne_zero hfac hp1) hp2
 rw [← mul_div_mul_comm (2:X),div_eq_div_iff hden2 hden1]
 ring
noncomputable def A_term (x d:X) (m:ℕ):X :=
 poch (1+2*x - d) m*poch (1 - 2*x - d) m*poch (1 - d) m /
   (poch (1+d) m*poch (1 - 3*d) (m+1)*poch (1/2 - d) (m+1))
noncomputable def P_ex9 (x d:X) (m:ℕ):X :=
 -(4*x^2*((m:X) - d) - 13 - 51*((m:X) - 1 - d) -
   66*((m:X) - 1 - d)^2 - 28*((m:X) - 1 - d)^3)
noncomputable def B_term (x d:X) (m:ℕ):X :=
 P_ex9 x d m*(-1:X)^m *
   poch (1 - d) (m - 1)^2*poch (1 - x - d) (m - 1)*poch (1+x - d) (m - 1) *
   poch (1+2*x - d) (m - 1)*poch (1 - 2*x - d) (m - 1) /
   (4*poch (1 - 3*d) (3*m)*poch (1/2+x - d) m*poch (1/2 - x - d) m*poch (1/2 - d) m)
noncomputable def C_closed (x d:X):X :=
 Gamma (d+1)*Gamma (1 - 3*d)*Gamma (1/2) *
   Gamma (1/2+x - d)*Gamma (1/2 - x - d)*Gamma (1/2 - d) /
   (2*Gamma (1 - x - d)*Gamma (1+x - d)*Gamma (1 - d) *
     Gamma (1+2*x - d)*Gamma (1 - 2*x - d))
noncomputable def pref_ex9 (x d:X):X :=
 Gamma (-x+d+1/2)*Gamma (x+d+1/2) *
   Gamma (1 - d)*Gamma (1+2*x - d)*Gamma (1 - 2*x - d) /
   (Gamma (x+d)*Gamma (-x+d) *
     Gamma (1+d)*Gamma (1 - 3*d)*Gamma (1/2 - d))
noncomputable def f_ex9 (x d:X) (n k:ℕ):X :=
 Gamma (-x+d - (n:X)+1/2)*Gamma (x+d - (n:X)+1/2) *
   Gamma (-d+(k:X)+(n:X)+1)*Gamma (2*x - d+(k:X)+(n:X)+1) *
   Gamma (-2*x - d+(k:X)+(n:X)+1) /
   (Gamma (x+d - (n:X))*Gamma (-x+d - (n:X)) *
     Gamma (d+(k:X) - (n:X)+1)*Gamma (-3*d+(k:X)+3*(n:X)+2) *
     Gamma (-d+(k:X)+(n:X)+3/2))
noncomputable def Q_ex9 (x d:X) (n k:ℕ):X :=
 (d+(k:X) - (n:X)) *
   (4*x^2*(1+((n:X) - d) - (k:X)) -
     (13+17*(k:X)+6*(k:X)^2) -
     (51+44*(k:X)+8*(k:X)^2)*((n:X) - d) -
     (66+28*(k:X))*((n:X) - d)^2 -
     28*((n:X) - d)^3)
noncomputable def D_ex9 (x d:X) (n k:ℕ):X :=
 4*(-x+d - (n:X) - 1/2)*(x+d - (n:X) - 1/2) *
   (-3*d+(k:X)+3*(n:X)+2)*(-3*d+(k:X)+3*(n:X)+3)
noncomputable def g_ex9 (x d:X) (n k:ℕ):X :=
 (Q_ex9 x d n k/D_ex9 x d n k)*f_ex9 x d n k
def Gamma_ne_zero_of_not_int {z:X} (hz:∀ m:ℕ,z≠-(m:X)):Gamma z≠0 :=
 Real.Gamma_ne_zero hz
def sub_nat_ne_zero_of_Ioo {y:X} (hy0:0 < y) (hy1:y < 1) (n:ℕ) :
   y - (n:X)≠0:=by
 intro h
 have h1:y=(n:X):=by linarith
 cases n with
 | zero=>simp at h1;linarith
 | succ n =>
   have:(1:X)≤((n+1:ℕ):X):=by exact_mod_cast succ_pos n
   linarith
def pref_ex9_ne_zero {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) :
   pref_ex9 x d≠0:=by
 unfold pref_ex9
 have h1:Gamma (-x+d+1/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h2:Gamma (x+d+1/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h3:Gamma (1 - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h4:Gamma (1+2*x - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h5:Gamma (1 - 2*x - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h6:Gamma (x+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h7:Gamma (-x+d)≠0:=by
   refine Gamma_ne_zero_of_not_int (fun m=>?_)
   have hlt:-x+d < 0:=by linarith
   have hgt:-1 < -x+d:=by linarith
   cases m with
   | zero=>simp;linarith
   | succ m =>
     have:(1:X)≤((m+1:ℕ):X):=by exact_mod_cast succ_pos m
     linarith
 have h8:Gamma (1+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h9:Gamma (1 - 3*d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have h10:Gamma (1/2 - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 positivity
set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
def wz_ex9 {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) (n k:ℕ) :
   f_ex9 x d (n+1) k - f_ex9 x d n k=g_ex9 x d n (k+1) - g_ex9 x d n k:=by
 have hn:(0:X) ≤ n:=cast_nonneg n
 have hk:(0:X) ≤ k:=cast_nonneg k
 have ha1:-x+d - (n:X) - 1/2≠0:=by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < -x+d+1/2) (by linarith:-x+d+1/2 < 1) (n+1)
   push_cast at h0;exact fun h=>h0 (by linarith)
 have ha2:x+d - (n:X) - 1/2≠0:=by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d+1/2) (by linarith:x+d+1/2 < 1) (n+1)
   push_cast at h0;exact fun h=>h0 (by linarith)
 have ha3:x+d - (n:X) - 1≠0:=by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d) (by linarith:x+d < 1) (n+1)
   push_cast at h0;exact fun h=>h0 (by linarith)
 have ha4:-x+d - (n:X) - 1≠0:=by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < 1 - x+d) (by linarith:1 - x+d < 1) (n+2)
   push_cast at h0;exact fun h=>h0 (by linarith)
 have ha5:d+(k:X) - (n:X)≠0:=by
   by_cases hkn:n ≤ k
   · have:(n:X) ≤ k:=by exact_mod_cast hkn
     linarith
   · have:d+(k:X) - (n:X)=d - ((n - k:ℕ):X):=by rw [Nat.cast_sub (by omega)];ring
     rw [this];exact sub_nat_ne_zero_of_Ioo hd0 (by linarith) (n - k)
 have ha6:d+(k:X) - (n:X)+1≠0:=by
   by_cases hkn:n ≤ k+1
   · have:(n:X)≤(k:X)+1:=by exact_mod_cast hkn
     linarith
   · have:d+(k:X) - (n:X)+1=d - ((n - (k+1):ℕ):X):=by
       rw [Nat.cast_sub (by omega)];push_cast;ring
     rw [this];exact sub_nat_ne_zero_of_Ioo hd0 (by linarith) (n - (k+1))
 have hb1:0 < -d+(k:X)+(n:X)+1:=by linarith
 have hb2:0 < 2*x - d+(k:X)+(n:X)+1:=by linarith
 have hb3:0 < -2*x - d+(k:X)+(n:X)+1:=by linarith
 have hb4:0 < -3*d+(k:X)+3*(n:X)+2:=by linarith
 have hb5:0 < -3*d+(k:X)+3*(n:X)+3:=by linarith
 have hb6:0 < -3*d+(k:X)+3*(n:X)+4:=by linarith
 have hb7:0 < -d+(k:X)+(n:X)+3/2:=by linarith
 have hG1:Gamma (-x+d - ((n+1:ℕ):X)+1/2) =
     Gamma (-x+d - (n:X)+1/2)/(-x+d - (n:X) - 1/2):=by
   have heq:-x+d - (n:X)+1/2=(-x+d - ((n+1:ℕ):X)+1/2)+1:=by push_cast;ring
   have heq':-x+d - ((n+1:ℕ):X)+1/2=-x+d - (n:X) - 1/2:=by push_cast;ring
   rw [heq,Gamma_add_one (by rw [heq'];exact ha1),heq',mul_div_cancel_left₀ _ ha1]
 have hG2:Gamma (x+d - ((n+1:ℕ):X)+1/2) =
     Gamma (x+d - (n:X)+1/2)/(x+d - (n:X) - 1/2):=by
   have heq:x+d - (n:X)+1/2=(x+d - ((n+1:ℕ):X)+1/2)+1:=by push_cast;ring
   have heq':x+d - ((n+1:ℕ):X)+1/2=x+d - (n:X) - 1/2:=by push_cast;ring
   rw [heq,Gamma_add_one (by rw [heq'];exact ha2),heq',mul_div_cancel_left₀ _ ha2]
 have hG3:Gamma (x+d - ((n+1:ℕ):X)) =
     Gamma (x+d - (n:X))/(x+d - (n:X) - 1):=by
   have h:=Gamma_add_one ha3
   rw [show x+d - (n:X) - 1+1=x+d - (n:X) by ring] at h
   rw [show x+d - ((n+1:ℕ):X)=x+d - (n:X) - 1 by push_cast;ring,h,mul_div_cancel_left₀ _ ha3]
 have hG4:Gamma (-x+d - ((n+1:ℕ):X)) =
     Gamma (-x+d - (n:X))/(-x+d - (n:X) - 1):=by
   have h:=Gamma_add_one ha4
   rw [show -x+d - (n:X) - 1+1=-x+d - (n:X) by ring] at h
   rw [show -x+d - ((n+1:ℕ):X)=-x+d - (n:X) - 1 by push_cast;ring,h,mul_div_cancel_left₀ _ ha4]
 have hG5:Gamma (d+(k:X) - ((n+1:ℕ):X)+1) =
     Gamma (d+(k:X) - (n:X)+1)/(d+(k:X) - (n:X)):=by
   have h:=Gamma_add_one ha5
   rw [show d+(k:X) - ((n+1:ℕ):X)+1=d+(k:X) - (n:X) by push_cast;ring,h,
       mul_div_cancel_left₀ _ ha5]
 have hG6:Gamma (d+((k+1:ℕ):X) - (n:X)+1) =
     (d+(k:X) - (n:X)+1)*Gamma (d+(k:X) - (n:X)+1):=by
   have heq:d+((k+1:ℕ):X) - (n:X)+1=(d+(k:X) - (n:X)+1)+1:=by push_cast;ring
   rw [heq,Gamma_add_one ha6]
 have hG7:Gamma (-d+(k:X)+((n+1:ℕ):X)+1) =
     (-d+(k:X)+(n:X)+1)*Gamma (-d+(k:X)+(n:X)+1):=by
   have heq:-d+(k:X)+((n+1:ℕ):X)+1=(-d+(k:X)+(n:X)+1)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb1.ne']
 have hG7':Gamma (-d+((k+1:ℕ):X)+(n:X)+1) =
     (-d+(k:X)+(n:X)+1)*Gamma (-d+(k:X)+(n:X)+1):=by
   have heq:-d+((k+1:ℕ):X)+(n:X)+1=(-d+(k:X)+(n:X)+1)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb1.ne']
 have hG8:Gamma (2*x - d+(k:X)+((n+1:ℕ):X)+1) =
     (2*x - d+(k:X)+(n:X)+1)*Gamma (2*x - d+(k:X)+(n:X)+1):=by
   have heq:2*x - d+(k:X)+((n+1:ℕ):X)+1=(2*x - d+(k:X)+(n:X)+1)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb2.ne']
 have hG8':Gamma (2*x - d+((k+1:ℕ):X)+(n:X)+1) =
     (2*x - d+(k:X)+(n:X)+1)*Gamma (2*x - d+(k:X)+(n:X)+1):=by
   have heq:2*x - d+((k+1:ℕ):X)+(n:X)+1=(2*x - d+(k:X)+(n:X)+1)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb2.ne']
 have hG9:Gamma (-2*x - d+(k:X)+((n+1:ℕ):X)+1) =
     (-2*x - d+(k:X)+(n:X)+1)*Gamma (-2*x - d+(k:X)+(n:X)+1):=by
   have heq:-2*x - d+(k:X)+((n+1:ℕ):X)+1=(-2*x - d+(k:X)+(n:X)+1)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb3.ne']
 have hG9':Gamma (-2*x - d+((k+1:ℕ):X)+(n:X)+1) =
     (-2*x - d+(k:X)+(n:X)+1)*Gamma (-2*x - d+(k:X)+(n:X)+1):=by
   have heq:-2*x - d+((k+1:ℕ):X)+(n:X)+1=(-2*x - d+(k:X)+(n:X)+1)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb3.ne']
 have hG10:Gamma (-3*d+(k:X)+3*((n+1:ℕ):X)+2) =
     (-3*d+(k:X)+3*(n:X)+4)*(-3*d+(k:X)+3*(n:X)+3) *
       (-3*d+(k:X)+3*(n:X)+2)*Gamma (-3*d+(k:X)+3*(n:X)+2):=by
   have heq1:-3*d+(k:X)+3*((n+1:ℕ):X)+2=(-3*d+(k:X)+3*(n:X)+4)+1:=by push_cast;ring
   have heq2:-3*d+(k:X)+3*(n:X)+4=(-3*d+(k:X)+3*(n:X)+3)+1:=by ring
   have heq3:-3*d+(k:X)+3*(n:X)+3=(-3*d+(k:X)+3*(n:X)+2)+1:=by ring
   rw [heq1,Gamma_add_one hb6.ne',heq2,Gamma_add_one hb5.ne',heq3,Gamma_add_one hb4.ne']
   ring
 have hG10':Gamma (-3*d+((k+1:ℕ):X)+3*(n:X)+2) =
     (-3*d+(k:X)+3*(n:X)+2)*Gamma (-3*d+(k:X)+3*(n:X)+2):=by
   have heq:-3*d+((k+1:ℕ):X)+3*(n:X)+2=(-3*d+(k:X)+3*(n:X)+2)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb4.ne']
 have hG11:Gamma (-d+(k:X)+((n+1:ℕ):X)+3/2) =
     (-d+(k:X)+(n:X)+3/2)*Gamma (-d+(k:X)+(n:X)+3/2):=by
   have heq:-d+(k:X)+((n+1:ℕ):X)+3/2=(-d+(k:X)+(n:X)+3/2)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb7.ne']
 have hG11':Gamma (-d+((k+1:ℕ):X)+(n:X)+3/2) =
     (-d+(k:X)+(n:X)+3/2)*Gamma (-d+(k:X)+(n:X)+3/2):=by
   have heq:-d+((k+1:ℕ):X)+(n:X)+3/2=(-d+(k:X)+(n:X)+3/2)+1:=by push_cast;ring
   rw [heq,Gamma_add_one hb7.ne']
 have hfn1:f_ex9 x d (n+1) k =
     ((x+d - (n:X) - 1)*(-x+d - (n:X) - 1)*(d+(k:X) - (n:X)) *
       (-d+(k:X)+(n:X)+1)*(2*x - d+(k:X)+(n:X)+1) *
       (-2*x - d+(k:X)+(n:X)+1) /
     ((-x+d - (n:X) - 1/2)*(x+d - (n:X) - 1/2) *
       (-3*d+(k:X)+3*(n:X)+4)*(-3*d+(k:X)+3*(n:X)+3) *
       (-3*d+(k:X)+3*(n:X)+2)*(-d+(k:X)+(n:X)+3/2)))*f_ex9 x d n k:=by
   unfold f_ex9
   rw [hG1,hG2,hG3,hG4,hG5,hG7,hG8,hG9,hG10,hG11]
   have haux:∀ (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7:X),
       a1≠0 → a2≠0 → a3≠0 → a4≠0 → a5≠0 → b4≠0 → b5≠0 → b6≠0 → b7≠0 →
       g1/a1*(g2/a2)*(b1*g3)*(b2*g4)*(b3*g5) /
         (g6/a3*(g7/a4)*(g8/a5)*(b6*b5*b4*g9)*(b7*g10)) =
       a3*a4*a5*b1*b2*b3/(a1*a2*b6*b5*b4*b7) *
         (g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10)):=by
     intro g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7
       _ _ _ _ _ _ _ _ _
     simp only [div_eq_mul_inv,mul_inv,inv_inv]
     ring
   exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     ha1 ha2 ha3 ha4 ha5 hb4.ne' hb5.ne' hb6.ne' hb7.ne'
 have hfk1:f_ex9 x d n (k+1) =
     ((-d+(k:X)+(n:X)+1)*(2*x - d+(k:X)+(n:X)+1) *
       (-2*x - d+(k:X)+(n:X)+1) /
     ((d+(k:X) - (n:X)+1)*(-3*d+(k:X)+3*(n:X)+2) *
       (-d+(k:X)+(n:X)+3/2)))*f_ex9 x d n k:=by
   unfold f_ex9
   rw [hG6,hG7',hG8',hG9',hG10',hG11']
   have haux:∀ (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 a6 b1 b2 b3 b4 b7:X),
       a6≠0 → b4≠0 → b7≠0 →
       g1*g2*(b1*g3)*(b2*g4)*(b3*g5) /
         (g6*g7*(a6*g8)*(b4*g9)*(b7*g10)) =
       b1*b2*b3/(a6*b4*b7)*(g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10)):=by
     intro g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 a6 b1 b2 b3 b4 b7 _ _ _
     simp only [div_eq_mul_inv,mul_inv,inv_inv]
     ring
   exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha6 hb4.ne' hb7.ne'
 unfold g_ex9
 rw [hfn1,hfk1]
 have hrat :
     ((x+d - (n:X) - 1)*(-x+d - (n:X) - 1)*(d+(k:X) - (n:X)) *
       (-d+(k:X)+(n:X)+1)*(2*x - d+(k:X)+(n:X)+1) *
       (-2*x - d+(k:X)+(n:X)+1) /
     ((-x+d - (n:X) - 1/2)*(x+d - (n:X) - 1/2) *
       (-3*d+(k:X)+3*(n:X)+4)*(-3*d+(k:X)+3*(n:X)+3) *
       (-3*d+(k:X)+3*(n:X)+2)*(-d+(k:X)+(n:X)+3/2))) - 1 =
     (Q_ex9 x d n (k+1)/D_ex9 x d n (k+1)) *
       ((-d+(k:X)+(n:X)+1)*(2*x - d+(k:X)+(n:X)+1) *
         (-2*x - d+(k:X)+(n:X)+1) /
       ((d+(k:X) - (n:X)+1)*(-3*d+(k:X)+3*(n:X)+2) *
         (-d+(k:X)+(n:X)+3/2))) -
     Q_ex9 x d n k/D_ex9 x d n k:=by
   unfold Q_ex9 D_ex9
   push_cast
   set u:X:=(n:X) - d
   have h1:-x+d - (n:X) - 1/2=-x - u - 1/2:=by dsimp [u];ring
   have h2:x+d - (n:X) - 1/2=x - u - 1/2:=by dsimp [u];ring
   have h3:x+d - (n:X) - 1=x - u - 1:=by dsimp [u];ring
   have h4:-x+d - (n:X) - 1=-x - u - 1:=by dsimp [u];ring
   have h5:d+(k:X) - (n:X)=(k:X) - u:=by dsimp [u];ring
   have h6:d+(k:X) - (n:X)+1=(k:X) - u+1:=by dsimp [u];ring
   have h7:d+((k:X)+1) - (n:X)=(k:X) - u+1:=by dsimp [u];ring
   have h8:-d+(k:X)+(n:X)+1=u+(k:X)+1:=by dsimp [u];ring
   have h9:2*x - d+(k:X)+(n:X)+1=2*x+u+(k:X)+1:=by dsimp [u];ring
   have h10:-2*x - d+(k:X)+(n:X)+1=-2*x+u+(k:X)+1:=by dsimp [u];ring
   have h11:-3*d+(k:X)+3*(n:X)+2=3*u+(k:X)+2:=by dsimp [u];ring
   have h12:-3*d+(k:X)+3*(n:X)+3=3*u+(k:X)+3:=by dsimp [u];ring
   have h13:-3*d+(k:X)+3*(n:X)+4=3*u+(k:X)+4:=by dsimp [u];ring
   have h14:-3*d+((k:X)+1)+3*(n:X)+2=3*u+(k:X)+3:=by dsimp [u];ring
   have h15:-3*d+((k:X)+1)+3*(n:X)+3=3*u+(k:X)+4:=by dsimp [u];ring
   have h16:-d+(k:X)+(n:X)+3/2=u+(k:X)+3/2:=by dsimp [u];ring
   rw [h1,h2,h3,h4,h6,h5,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
   have ha1':-x - u - 1/2≠0:=by rw [← h1];exact ha1
   have ha2':x - u - 1/2≠0:=by rw [← h2];exact ha2
   have ha6':(k:X) - u+1≠0:=by rw [← h6];exact ha6
   have hb4':3*u+(k:X)+2≠0:=by rw [← h11];exact hb4.ne'
   have hb5':3*u+(k:X)+3≠0:=by rw [← h12];exact hb5.ne'
   have hb6':3*u+(k:X)+4≠0:=by rw [← h13];exact hb6.ne'
   have hb7':u+(k:X)+3/2≠0:=by rw [← h16];exact hb7.ne'
   have hpoly :
       ((x - u - 1)*(-x - u - 1)*((k:X) - u) *
           (u+(k:X)+1)*(2*x+u+(k:X)+1)*(-2*x+u+(k:X)+1) -
         (-x - u - 1/2)*(x - u - 1/2) *
           (3*u+(k:X)+4)*(3*u+(k:X)+3)*(3*u+(k:X)+2)*(u+(k:X)+3/2))*4 =
       (4*x^2*(1+u - ((k:X)+1)) - (13+17*((k:X)+1)+6*((k:X)+1)^2) -
           (51+44*((k:X)+1)+8*((k:X)+1)^2)*u - (66+28*((k:X)+1))*u^2 - 28*u^3) *
         ((u+(k:X)+1)*(2*x+u+(k:X)+1)*(-2*x+u+(k:X)+1)) -
       ((k:X) - u)*(4*x^2*(1+u - (k:X)) - (13+17*(k:X)+6*(k:X)^2) -
           (51+44*(k:X)+8*(k:X)^2)*u - (66+28*(k:X))*u^2 - 28*u^3) *
         (3*u+(k:X)+4)*(u+(k:X)+3/2):=by ring
   have hrat_aux:∀ (a1 a2 a6 b4 b5 b6 b7 n1 q1 m q0:X),
       a1≠0 → a2≠0 → a6≠0 → b4≠0 → b5≠0 → b6≠0 → b7≠0 →
       (n1 - a1*a2*b6*b5*b4*b7)*4=q1*m - q0*b6*b7 →
       n1/(a1*a2*b6*b5*b4*b7) - 1 =
         (a6*q1/(4*a1*a2*b5*b6))*(m/(a6*b4*b7)) - q0/(4*a1*a2*b4*b5):=by
     intro a1 a2 a6 b4 b5 b6 b7 n1 q1 m q0 h1 h2 h6 h4 h5 h6' h7 hp
     field_simp [h1,h2,h6,h4,h5,h6',h7]
     linear_combination hp
   exact hrat_aux _ _ _ _ _ _ _ _ _ _ _ ha1' ha2' ha6' hb4' hb5' hb6' hb7' hpoly
 calc _ = ((x+d - (n:X) - 1)*(-x+d - (n:X) - 1)*(d+(k:X) - (n:X)) *
           (-d+(k:X)+(n:X)+1)*(2*x - d+(k:X)+(n:X)+1) *
           (-2*x - d+(k:X)+(n:X)+1) /
         ((-x+d - (n:X) - 1/2)*(x+d - (n:X) - 1/2) *
           (-3*d+(k:X)+3*(n:X)+4)*(-3*d+(k:X)+3*(n:X)+3) *
           (-3*d+(k:X)+3*(n:X)+2)*(-d+(k:X)+(n:X)+3/2)) - 1)*f_ex9 x d n k:=by ring
   _ = ((Q_ex9 x d n (k+1)/D_ex9 x d n (k+1)) *
         ((-d+(k:X)+(n:X)+1)*(2*x - d+(k:X)+(n:X)+1) *
           (-2*x - d+(k:X)+(n:X)+1) /
         ((d+(k:X) - (n:X)+1)*(-3*d+(k:X)+3*(n:X)+2) *
           (-d+(k:X)+(n:X)+3/2))) -
       Q_ex9 x d n k/D_ex9 x d n k)*f_ex9 x d n k:=by rw [hrat]
   _ = _:=by ring
def f_ex9_zero_eq {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) (m:ℕ) :
   f_ex9 x d 0 m=pref_ex9 x d*A_term x d m:=by
 unfold f_ex9 pref_ex9 A_term
 simp only [Nat.cast_zero,sub_zero,add_zero,mul_zero]
 have h1:-d+(m:X)+1=(1 - d)+(m:X):=by ring
 have h2:2*x - d+(m:X)+1=(1+2*x - d)+(m:X):=by ring
 have h3:-2*x - d+(m:X)+1=(1 - 2*x - d)+(m:X):=by ring
 have h4:d+(m:X)+1=(1+d)+(m:X):=by ring
 have h5:-3*d+(m:X)+2=(1 - 3*d)+((m+1:ℕ):X):=by push_cast;ring
 have h6:-d+(m:X)+3/2=(1/2 - d)+((m+1:ℕ):X):=by push_cast;ring
 rw [h1,h2,h3,h4,h5,h6]
 rw [Gamma_add_nat_eq_poch_mul (1 - d) m (fun j _=>by linarith [cast_nonneg (α:=X) j]),
     Gamma_add_nat_eq_poch_mul (1+2*x - d) m (fun j _=>by linarith [cast_nonneg (α:=X) j]),
     Gamma_add_nat_eq_poch_mul (1 - 2*x - d) m (fun j _=>by linarith [cast_nonneg (α:=X) j]),
     Gamma_add_nat_eq_poch_mul (1+d) m (fun j _=>by linarith [cast_nonneg (α:=X) j]),
     Gamma_add_nat_eq_poch_mul (1 - 3*d) (m+1) (fun j _=>by linarith [cast_nonneg (α:=X) j]),
     Gamma_add_nat_eq_poch_mul (1/2 - d) (m+1) (fun j _=>by linarith [cast_nonneg (α:=X) j])]
 ring
set_option maxHeartbeats 400000 in
def g_ex9_zero_eq {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) (n:ℕ) :
   g_ex9 x d n 0=pref_ex9 x d*d*B_term x d (n+1):=by
 unfold g_ex9 Q_ex9 D_ex9 f_ex9 pref_ex9 B_term P_ex9
 simp only [Nat.cast_zero,add_zero,zero_add,sub_zero,mul_zero,zero_pow (by norm_num:2≠0),Nat.add_sub_cancel]
 have hs1:=Gamma_sub_nat_mul_poch (-x+d+1/2) n (fun j _=>by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < -x+d+1/2) (by linarith:-x+d+1/2 < 1) (j+1)
   push_cast at h0;exact fun h=>h0 (by linarith))
 have hs2:=Gamma_sub_nat_mul_poch (x+d+1/2) n (fun j _=>by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d+1/2) (by linarith:x+d+1/2 < 1) (j+1)
   push_cast at h0;exact fun h=>h0 (by linarith))
 have hs3:=Gamma_sub_nat_mul_poch (x+d) n (fun j _=>by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d) (by linarith:x+d < 1) (j+1)
   push_cast at h0;exact fun h=>h0 (by linarith))
 have hs4:=Gamma_sub_nat_mul_poch (-x+d) n (fun j _=>by
   have h0:=sub_nat_ne_zero_of_Ioo (by linarith:0 < 1 - x+d) (by linarith:1 - x+d < 1) (j+2)
   push_cast at h0;exact fun h=>h0 (by linarith))
 have hs5:=Gamma_sub_nat_mul_poch (1+d) n (fun j _=>by
   have h0:=sub_nat_ne_zero_of_Ioo hd0 (by linarith:d < 1) j
   exact fun h=>h0 (by linarith))
 have hr1:1 - (-x+d+1/2)=1/2+x - d:=by ring
 have hr2:1 - (x+d+1/2)=1/2 - x - d:=by ring
 have hr3:1 - (x+d)=1 - x - d:=by ring
 have hr4:1 - (-x+d)=1+x - d:=by ring
 have hr5:1 - (1+d)=-d:=by ring
 rw [hr1] at hs1;rw [hr2] at hs2;rw [hr3] at hs3;rw [hr4] at hs4;rw [hr5] at hs5
 have hp1:Gamma (-x+d - (n:X)+1/2) =
     Gamma (-x+d+1/2)/((-1:X)^n*poch (1/2+x - d) n):=by
   have harg:-x+d - (n:X)+1/2=-x+d+1/2 - (n:X):=by ring
   rw [harg,hs1,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
 have hp2:Gamma (x+d - (n:X)+1/2) =
     Gamma (x+d+1/2)/((-1:X)^n*poch (1/2 - x - d) n):=by
   have harg:x+d - (n:X)+1/2=x+d+1/2 - (n:X):=by ring
   rw [harg,hs2,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
 have hp3:Gamma (x+d - (n:X)) =
     Gamma (x+d)/((-1:X)^n*poch (1 - x - d) n):=by
   rw [hs3,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
 have hp4:Gamma (-x+d - (n:X)) =
     Gamma (-x+d)/((-1:X)^n*poch (1+x - d) n):=by
   rw [hs4,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
 have hp5:Gamma (d - (n:X)+1) =
     Gamma (1+d)/((-1:X)^n*poch (-d) n):=by
   have harg:d - (n:X)+1=1+d - (n:X):=by ring
   have hne:(-1:X)^n*poch (-d) n≠0:=by
     refine mul_ne_zero (pow_ne_zero n (by norm_num)) ?_
     unfold poch;rw [prod_ne_zero_iff];intro j _
     cases j with
     | zero=>simp;linarith
     | succ j=>push_cast;linarith [cast_nonneg (α:=X) j]
   rw [harg,hs5,mul_div_cancel_left₀ _ hne]
 have hpoch_d:(d - (n:X))*poch (-d) n=d*poch (1 - d) n:=by
   have h1:=poch_succ (-d) n
   have h2:=poch_succ' (-d) n
   have h3:-d+1=1 - d:=by ring
   rw [h3] at h2
   linarith
 have hG_a:Gamma (-d+(n:X)+1)=poch (1 - d) n*Gamma (1 - d):=by
   have:-d+(n:X)+1=(1 - d)+(n:X):=by ring
   rw [this];exact Gamma_add_nat_eq_poch_mul (1 - d) n (fun j _=>by linarith [cast_nonneg (α:=X) j])
 have hG_b:Gamma (2*x - d+(n:X)+1)=poch (1+2*x - d) n*Gamma (1+2*x - d):=by
   have:2*x - d+(n:X)+1=(1+2*x - d)+(n:X):=by ring
   rw [this];exact Gamma_add_nat_eq_poch_mul (1+2*x - d) n (fun j _=>by linarith [cast_nonneg (α:=X) j])
 have hG_c:Gamma (-2*x - d+(n:X)+1)=poch (1 - 2*x - d) n*Gamma (1 - 2*x - d):=by
   have:-2*x - d+(n:X)+1=(1 - 2*x - d)+(n:X):=by ring
   rw [this];exact Gamma_add_nat_eq_poch_mul (1 - 2*x - d) n (fun j _=>by linarith [cast_nonneg (α:=X) j])
 have hG_d:Gamma (-3*d+3*(n:X)+2)=poch (1 - 3*d) (3*n+1)*Gamma (1 - 3*d):=by
   have:-3*d+3*(n:X)+2=(1 - 3*d)+((3*n+1:ℕ):X):=by push_cast;ring
   rw [this];exact Gamma_add_nat_eq_poch_mul (1 - 3*d) (3*n+1) (fun j _=>by linarith [cast_nonneg (α:=X) j])
 have hG_e:Gamma (-d+(n:X)+3/2)=poch (1/2 - d) (n+1)*Gamma (1/2 - d):=by
   have:-d+(n:X)+3/2=(1/2 - d)+((n+1:ℕ):X):=by push_cast;ring
   rw [this];exact Gamma_add_nat_eq_poch_mul (1/2 - d) (n+1) (fun j _=>by linarith [cast_nonneg (α:=X) j])
 have hp3m:poch (1 - 3*d) (3*(n+1)) =
     poch (1 - 3*d) (3*n+1)*(-3*d+3*(n:X)+2)*(-3*d+3*(n:X)+3):=by
   rw [show 3*(n+1)=(3*n+1)+1+1 by omega,poch_succ,poch_succ]
   push_cast;ring
 have hpx1:poch (1/2+x - d) (n+1)=poch (1/2+x - d) n*(-(-x+d - (n:X) - 1/2)):=by
   rw [poch_succ];ring
 have hpx2:poch (1/2 - x - d) (n+1)=poch (1/2 - x - d) n*(-(x+d - (n:X) - 1/2)):=by
   rw [poch_succ];ring
 rw [hp1,hp2,hp3,hp4,hp5,hG_a,hG_b,hG_c,hG_d,hG_e,hp3m,hpx1,hpx2,pow_succ (-1:X) n]
 push_cast
 have hne1:(-1:X)^n≠0:=pow_ne_zero n (by norm_num)
 have hne2:poch (1/2+x - d) n≠0:=poch_ne_zero (by linarith) n
 have hne3:poch (1/2 - x - d) n≠0:=poch_ne_zero (by linarith) n
 have hne4:poch (1 - x - d) n≠0:=poch_ne_zero (by linarith) n
 have hne5:poch (1+x - d) n≠0:=poch_ne_zero (by linarith) n
 have hne6:poch (-d) n≠0:=by
   unfold poch;rw [prod_ne_zero_iff];intro j _
   cases j with
   | zero=>simp;linarith
   | succ j=>push_cast;linarith [cast_nonneg (α:=X) j]
 have hne7:-x+d - (n:X) - 1/2≠0:=by
   have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < -x+d+1/2) (by linarith:-x+d+1/2 < 1) (n+1)
   push_cast at this;linarith
 have hne8:x+d - (n:X) - 1/2≠0:=by
   have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d+1/2) (by linarith:x+d+1/2 < 1) (n+1)
   push_cast at this;linarith
 have hne9:-3*d+3*(n:X)+2≠0:=by linarith [cast_nonneg (α:=X) n]
 have hne10:-3*d+3*(n:X)+3≠0:=by linarith [cast_nonneg (α:=X) n]
 have hne11:poch (1 - 3*d) (3*n+1)≠0:=poch_ne_zero (by linarith) (3*n+1)
 have hne12:poch (1/2 - d) (n+1)≠0:=poch_ne_zero (by linarith) (n+1)
 have hGne1:Gamma (x+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have hGne2:Gamma (-x+d)≠0:=by
   refine Gamma_ne_zero_of_not_int (fun m=>?_)
   cases m with
   | zero=>simp;linarith
   | succ m =>
     have:(1:X)≤((m+1:ℕ):X):=by exact_mod_cast succ_pos m
     linarith
 have hGne3:Gamma (1+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have hGne4:Gamma (1 - 3*d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have hGne5:Gamma (1/2 - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have hP_eq:-(4*x^2*((n:X)+1 - d) - 13 - 51*((n:X)+1 - 1 - d) -
       66*((n:X)+1 - 1 - d)^2 - 28*((n:X)+1 - 1 - d)^3) =
     -(4*x^2*(1+((n:X) - d)) - 13 - 51*((n:X) - d) - 66*((n:X) - d)^2 -
       28*((n:X) - d)^3):=by ring
 rw [hP_eq]
 have haux:∀ (Ppoly sgn d_val dn g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 p1 p2 p3 p4 p5 p6 p7 p8 p9 pm c7 c8 c9 c10:X),
     sgn≠0 → p7≠0 → p8≠0 → p2≠0 → p3≠0 → pm≠0 → c7≠0 → c8≠0 → c9≠0 → c10≠0 →
     p6≠0 → p9≠0 → g6≠0 → g7≠0 → g8≠0 → g9≠0 → g10≠0 →
     dn*pm=d_val*p1 →
     (dn*Ppoly/(4*c7*c8*c9*c10)) *
       (g1/(sgn*p7)*(g2/(sgn*p8))*(p1*g3)*(p4*g4)*(p5*g5) /
         (g6/(sgn*p2)*(g7/(sgn*p3))*(g8/(sgn*pm))*(p6*g9)*(p9*g10))) =
     g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10)*d_val *
       (-Ppoly*(sgn*-1)*p1^2*p2*p3*p4*p5 /
         (4*(p6*c9*c10)*(p7*-c7)*(p8*-c8)*p9)):=by
   intro Ppoly sgn d_val dn g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 p1 p2 p3 p4 p5 p6 p7 p8 p9 pm c7 c8 c9 c10
     hsgn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdn
   have hsgn1:sgn*sgn⁻¹=1:=mul_inv_cancel₀ hsgn
   have hsgn2:sgn⁻¹*sgn=1:=inv_mul_cancel₀ hsgn
   have hL :
       (dn*Ppoly/(4*c7*c8*c9*c10)) *
         (g1/(sgn*p7)*(g2/(sgn*p8))*(p1*g3)*(p4*g4)*(p5*g5) /
           (g6/(sgn*p2)*(g7/(sgn*p3))*(g8/(sgn*pm))*(p6*g9)*(p9*g10))) =
       (dn*pm)*(Ppoly*g1*g2*g3*g4*g5*p1*p2*p3*p4*p5*sgn) /
         (4*c7*c8*c9*c10*g6*g7*g8*g9*g10*p6*p7*p8*p9):=by
     simp only [div_eq_mul_inv,mul_inv,inv_inv]
     have hpow:sgn⁻¹*sgn⁻¹*(sgn*sgn*sgn)=sgn:=by
       calc sgn⁻¹*sgn⁻¹*(sgn*sgn*sgn)=(sgn⁻¹*sgn)*(sgn⁻¹*sgn)*sgn:=by ring
         _ = sgn:=by rw [hsgn2,one_mul,one_mul]
     linear_combination
       (dn*pm*Ppoly*g1*g2*g3*g4*g5*p1*p2*p3*p4*p5 *
         (4:X)⁻¹*c7⁻¹*c8⁻¹*c9⁻¹*c10⁻¹*g6⁻¹*g7⁻¹*g8⁻¹*g9⁻¹*g10⁻¹*p6⁻¹*p7⁻¹*p8⁻¹*p9⁻¹)*hpow
   have hR :
       g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10)*d_val *
         (-Ppoly*(sgn*-1)*p1^2*p2*p3*p4*p5 /
           (4*(p6*c9*c10)*(p7*-c7)*(p8*-c8)*p9)) =
       (d_val*p1)*(Ppoly*g1*g2*g3*g4*g5*p1*p2*p3*p4*p5*sgn) /
         (4*c7*c8*c9*c10*g6*g7*g8*g9*g10*p6*p7*p8*p9):=by
     simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_neg]
     ring
   rw [hL,hR,hdn]
 exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   hne1 hne2 hne3 hne4 hne5 hne6 hne7 hne8 hne9 hne10 hne11 hne12
   hGne1 hGne2 hGne3 hGne4 hGne5 hpoch_d
def beta_Ioo_nat {d:X} (hd:0 < d) (k:ℕ) :
   (∫ s in Ioo (0:X) 1,(1 - s)^k*s^(d - 1)) =
     (k.factorial:X)/(d*poch (1+d) k):=by
 have hint:∀ n:ℕ,IntegrableOn (fun s:X=>(1 - s)^n*s^(d - 1)) (Ioo 0 1):=by
   intro n
   have hbase:IntegrableOn (fun s:X=>s^(d - 1)) (Ioo 0 1):=by
     have hi:IntervalIntegrable (fun s:X=>s^(d - 1)) volume 0 1 :=
       intervalIntegral.intervalIntegrable_rpow' (by linarith)
     exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi
   refine hbase.mono' ?_ ?_
   · exact ((continuousOn_const.sub continuousOn_id).pow n |>.mul
       (continuousOn_id.rpow_const (fun s hs=>Or.inl (ne_of_gt hs.1)))).aestronglyMeasurable
       measurableSet_Ioo
   · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (by linarith [hs.2]) n),
         abs_of_nonneg (rpow_nonneg hs.1.le _)]
     have h1:(1 - s)^n≤1:=pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
     nlinarith [rpow_nonneg hs.1.le (d - 1)]
 induction k with
 | zero =>
   simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,poch_zero,mul_one]
   rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
       ← intervalIntegral.integral_of_le (by norm_num:(0:X)≤1)]
   have h:=integral_rpow (a:=(0:X)) (b:=1) (r:=d - 1) (Or.inl (by linarith))
   simpa [sub_add_cancel,Real.one_rpow,Real.zero_rpow hd.ne'] using h
 | succ k ih =>
   have hstep:(d+(k:X)+1)*(∫ s in Ioo (0:X) 1,(1 - s)^(k+1)*s^(d - 1)) =
       ((k:X)+1)*(∫ s in Ioo (0:X) 1,(1 - s)^k*s^(d - 1)):=by
     have hftc:∀ ε:X,0 < ε → ε < 1 →
         (∫ s in ε..1,((d+(k:X)+1)*((1 - s)^(k+1)*s^(d - 1)) -
           ((k:X)+1)*((1 - s)^k*s^(d - 1))))=-((1 - ε)^(k+1)*ε^d):=by
       intro ε hε0 hε1
       have hderiv:∀ s∈Set.uIcc ε 1,
           HasDerivAt (fun r:X=>(1 - r)^(k+1)*r^d)
             ((d+(k:X)+1)*((1 - s)^(k+1)*s^(d - 1)) -
               ((k:X)+1)*((1 - s)^k*s^(d - 1))) s:=by
         intro s hs
         rw [Set.uIcc_of_le hε1.le] at hs
         have hs_pos:0 < s:=lt_of_lt_of_le hε0 hs.1
         have hd1:HasDerivAt (fun r:X=>(1 - r)^(k+1)) (-(((k:X)+1)*(1 - s)^k)) s:=by
           have h:=((hasDerivAt_const s (1:X)).sub (hasDerivAt_id s)).pow (k+1)
           refine h.congr_deriv ?_
           simp only [Pi.sub_apply,id_eq];push_cast;ring
         have hd2:HasDerivAt (fun r:X=>r^d) (d*s^(d - 1)) s :=
           Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
         refine (hd1.mul hd2).congr_deriv ?_
         have hsd:s^d=s*s^(d - 1):=by
           rw [← Real.rpow_one_add' hs_pos.le (by linarith)];congr 1;ring
         rw [pow_succ (1 - s) k,hsd];ring
       have hcont:ContinuousOn (fun s:X=>(d+(k:X)+1)*((1 - s)^(k+1)*s^(d - 1)) -
           ((k:X)+1)*((1 - s)^k*s^(d - 1))) (Set.uIcc ε 1):=by
         rw [Set.uIcc_of_le hε1.le]
         refine (continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow (k+1)).mul
           (continuousOn_id.rpow_const (fun s hs=>Or.inl (lt_of_lt_of_le hε0 hs.1).ne')))).sub
           (continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow k).mul
           (continuousOn_id.rpow_const (fun s hs=>Or.inl (lt_of_lt_of_le hε0 hs.1).ne'))))
       have hval:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
       simpa [sub_self,zero_pow (Nat.succ_ne_zero k)] using hval
     set g:X → X:=fun s=>(d+(k:X)+1)*((1 - s)^(k+1)*s^(d - 1)) -
         ((k:X)+1)*((1 - s)^k*s^(d - 1))
     have hg_int:IntegrableOn g (Ioo 0 1) :=
       ((hint (k+1)).const_mul _).sub ((hint k).const_mul _)
     have hlimL:Tendsto (fun ε:X=>∫ s in ε..1,g s) (nhdsWithin 0 (Ioi 0))
         (nhds (∫ s in Ioo (0:X) 1,g s)):=by
       have hlim_ind:Tendsto (fun ε:X=>∫ s in Ioo (0:X) 1,Set.indicator (Ioc ε 1) g s)
           (nhdsWithin 0 (Ioi 0)) (nhds (∫ s in Ioo (0:X) 1,g s)):=by
         refine tendsto_integral_filter_of_dominated_convergence (fun s=>‖g s‖) ?_ ?_ hg_int.norm ?_
         · exact Eventually.of_forall (fun ε=>hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
         · exact Eventually.of_forall (fun ε=>Eventually.of_forall (fun s=>by
             by_cases hs:s∈Ioc ε 1
             · simp [indicator_of_mem hs]
             · simp [indicator_of_notMem hs,norm_nonneg]))
         · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
           refine tendsto_const_nhds.congr' ?_
           filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
           exact (indicator_of_mem (s:=Ioc ε 1) ⟨hε.2,hs.2.le⟩ g).symm
       refine hlim_ind.congr' ?_
       filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1)] with ε hε
       rw [intervalIntegral.integral_of_le hε.2.le,← setIntegral_congr_set Ioo_ae_eq_Ioc,
           setIntegral_indicator measurableSet_Ioc]
       congr 2;ext s;simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioo]
       exact ⟨fun h=>⟨h.2.1,h.1.2⟩,fun h=>⟨⟨lt_trans hε.1 h.1,h.2⟩,⟨h.1,h.2.le⟩⟩⟩
     have hlimR:Tendsto (fun ε:X=>-((1 - ε)^(k+1)*ε^d)) (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
       have h1:Tendsto (fun ε:X=>(1 - ε)^(k+1)) (nhdsWithin 0 (Ioi 0)) (nhds ((1 - 0)^(k+1))) :=
         (((continuousAt_const.sub continuousAt_id).pow (k+1)).tendsto).mono_left nhdsWithin_le_nhds
       have h2:Tendsto (fun ε:X=>ε^d) (nhdsWithin 0 (Ioi 0)) (nhds (0^d)) :=
         ((Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto).mono_left nhdsWithin_le_nhds
       simpa [Real.zero_rpow hd.ne'] using (h1.mul h2).neg
     have hzero:(∫ s in Ioo (0:X) 1,g s)=0:=by
       refine tendsto_nhds_unique hlimL (hlimR.congr' ?_)
       filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1)] with ε hε
       exact (hftc ε hε.1 hε.2).symm
     rw [integral_sub ((hint (k+1)).const_mul _) ((hint k).const_mul _),
         integral_const_mul,integral_const_mul] at hzero
     linarith
   rw [factorial_succ,poch_succ]
   push_cast
   have hdk:d+(k:X)+1≠0:=by positivity
   have hdk':1+d+(k:X)=d+(k:X)+1:=by ring
   rw [ih] at hstep
   rw [hdk']
   have hd_ne:d≠0:=hd.ne'
   have hp_ne:poch (1+d) k≠0:=poch_ne_zero (by positivity) k
   apply mul_left_cancel₀ hdk
   rw [hstep]
   field_simp [hdk,hd_ne,hp_ne]
def lintegral_comp_mul_left_pos {c:X} (hc:0 < c) {f:X → ENNReal} (hf:Measurable f) :
   (∫⁻ y,f y)=ofReal c*∫⁻ w,f (c*w):=by
 have hmap:(volume:Measure X)=ofReal c • Measure.map (fun w:X=>c*w) volume:=by
   refine Measure.ext_of_Ioc _ _ (fun a b hab=>?_)
   rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) measurableSet_Ioc]
   have hpre:(fun w:X=>c*w) ⁻¹' Ioc a b=Ioc (a/c) (b/c):=by
     ext w;simp only [Set.mem_preimage,Set.mem_Ioc]
     exact ⟨fun h=>⟨(div_lt_iff₀' hc).mpr h.1,(le_div_iff₀' hc).mpr h.2⟩,
            fun h=>⟨(div_lt_iff₀' hc).mp h.1,(le_div_iff₀' hc).mp h.2⟩⟩
   rw [hpre,Real.volume_Ioc,Real.volume_Ioc,← ofReal_mul hc.le]
   congr 1;field_simp [hc.ne']
 conv_lhs=>rw [hmap]
 rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hf (by fun_prop)]
def beta_Ioi_eq {α β:X} (hα:0 < α) (hβ:0 < β) :
   (∫ w in Ioi (0:X),w^(β - 1)*(1+w)^(-(α+β))) =
     Gamma α*Gamma β/Gamma (α+β):=by
 have hG_lin:∀ z:X,0 < z →
     (∫⁻ x in Ioi (0:X),ofReal (exp (-x)*x^(z - 1)))=ofReal (Gamma z):=by
   intro z hz
   rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Gamma_kernel hz)
     (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;have hx0:0 < x:=hx;positivity),
     Gamma_eq_integral_pos hz]
 have hscale:∀ c:X,0 < c → ∀ g:X → ENNReal,Measurable g →
     (∫⁻ y in Ioi (0:X),g y)=ofReal c*(∫⁻ w in Ioi (0:X),g (c*w)):=by
   intro c hc g hg
   have h1:(∫⁻ y in Ioi (0:X),g y)=∫⁻ y,Set.indicator (Ioi (0:X)) g y :=
     (lintegral_indicator measurableSet_Ioi g).symm
   rw [h1,lintegral_comp_mul_left_pos hc (hg.indicator measurableSet_Ioi),← lintegral_indicator measurableSet_Ioi]
   congr 2;ext w
   by_cases hw:0 < w
   · have hcw:0 < c*w:=mul_pos hc hw
     simp [indicator_of_mem (show w∈Ioi (0:X) from hw),
           indicator_of_mem (show c*w∈Ioi (0:X) from hcw)]
   · have hcw:¬ (0 < c*w):=fun h=>hw (pos_of_mul_pos_right h hc.le)
     simp [indicator_of_notMem (show w∉Ioi (0:X) from hw),
           indicator_of_notMem (show c*w∉Ioi (0:X) from hcw)]
 have hprod :
     ofReal (Gamma α)*ofReal (Gamma β) =
     ofReal (Gamma (α+β)) *
       (∫⁻ w in Ioi (0:X),ofReal (w^(β - 1)*(1+w)^(-(α+β)))):=by
   rw [← hG_lin α hα,← hG_lin β hβ]
   have hstep1 :
       (∫⁻ x in Ioi (0:X),ofReal (exp (-x)*x^(α - 1)) *
         ∫⁻ y in Ioi (0:X),ofReal (exp (-y)*y^(β - 1))) =
       ∫⁻ x in Ioi (0:X),∫⁻ w in Ioi (0:X),
         ofReal (exp (-(1+w)*x)*x^(α+β - 1)*w^(β - 1)):=by
     refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx=>?_)
     have hx0:0 < x:=hx
     rw [hscale x hx0 _ (by fun_prop),← lintegral_const_mul _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
     refine setLIntegral_congr_fun measurableSet_Ioi (fun w hw=>?_)
     have hw0:0 < w:=hw
     rw [← ofReal_mul (by positivity),← ofReal_mul (by positivity)]
     congr 1
     rw [mul_rpow hx0.le hw0.le]
     have hexp:exp (-x)*exp (-(x*w))=exp (-(1+w)*x):=by
       rw [← Real.exp_add];congr 1;ring
     have hxp:x^(α - 1)*x*x^(β - 1)=x^(α+β - 1):=by
       calc x^(α - 1)*x*x^(β - 1)
           = x^(α - 1)*x^(1:X)*x^(β - 1):=by rw [rpow_one]
         _ = x^((α - 1)+1+(β - 1)):=by rw [← rpow_add hx0,← rpow_add hx0]
         _ = x^(α+β - 1):=by congr 1;ring
     calc exp (-x)*x^(α - 1)*(x*(exp (-(x*w))*(x^(β - 1)*w^(β - 1))))
         = (exp (-x)*exp (-(x*w)))*(x^(α - 1)*x*x^(β - 1))*w^(β - 1):=by ring
       _ = exp (-(1+w)*x)*x^(α+β - 1)*w^(β - 1):=by rw [hexp,hxp]
   have hmul_comm :
       (∫⁻ x in Ioi (0:X),ofReal (exp (-x)*x^(α - 1))) *
       (∫⁻ y in Ioi (0:X),ofReal (exp (-y)*y^(β - 1))) =
       ∫⁻ x in Ioi (0:X),ofReal (exp (-x)*x^(α - 1)) *
         ∫⁻ y in Ioi (0:X),ofReal (exp (-y)*y^(β - 1)):=by
     rw [lintegral_mul_const _ (by fun_prop)]
   rw [hmul_comm,hstep1,lintegral_lintegral_swap (by fun_prop)]
   rw [← lintegral_const_mul _ (by fun_prop)]
   refine setLIntegral_congr_fun measurableSet_Ioi (fun w hw=>?_)
   have hw0:0 < w:=hw
   have h1w:0 < 1+w:=by linarith
   rw [← hG_lin (α+β) (by linarith)]
   conv_rhs=>rw [hscale (1+w) h1w _ (by fun_prop),← lintegral_const_mul _ (by fun_prop),
       ← lintegral_mul_const _ (by fun_prop)]
   refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx=>?_)
   have hx0:0 < x:=hx
   rw [← ofReal_mul (by positivity),← ofReal_mul (by positivity)]
   congr 1
   rw [mul_rpow h1w.le hx0.le]
   have h1wp:(1+w)*(1+w)^(α+β - 1)*(1+w)^(-(α+β))=1:=by
     calc (1+w)*(1+w)^(α+β - 1)*(1+w)^(-(α+β))
         = (1+w)^(1:X)*(1+w)^(α+β - 1)*(1+w)^(-(α+β)):=by rw [rpow_one]
       _ = (1+w)^((1:X)+(α+β - 1)+-(α+β)):=by rw [← rpow_add h1w,← rpow_add h1w]
       _ = 1:=by simp
   calc exp (-(1+w)*x)*x^(α+β - 1)*w^(β - 1)
       = (1+w)*(1+w)^(α+β - 1)*(1+w)^(-(α+β)) *
           (exp (-((1+w)*x))*x^(α+β - 1)*w^(β - 1)):=by rw [h1wp,one_mul];ring
     _ = (1+w)*(exp (-((1+w)*x))*((1+w)^(α+β - 1)*x^(α+β - 1))) *
           (w^(β - 1)*(1+w)^(-(α+β))):=by ring
 have hfin:(∫⁻ w in Ioi (0:X),ofReal (w^(β - 1)*(1+w)^(-(α+β)))) =
     ofReal (Gamma α*Gamma β/Gamma (α+β)):=by
   have hGa:=Gamma_pos_of_pos hα
   have hGb:=Gamma_pos_of_pos hβ
   have hGab:=Gamma_pos_of_pos (by linarith:0 < α+β)
   have hne0:ofReal (Gamma (α+β))≠0:=(ENNReal.ofReal_pos.mpr hGab).ne'
   have hneT:ofReal (Gamma (α+β))≠⊤:=ENNReal.ofReal_ne_top
   rw [← ofReal_mul hGa.le] at hprod
   refine (ENNReal.mul_right_inj hne0 hneT).mp ?_
   rw [← hprod,← ofReal_mul hGab.le,mul_div_cancel₀ _ hGab.ne']
 have hint:IntegrableOn (fun w:X=>w^(β - 1)*(1+w)^(-(α+β))) (Ioi 0):=by
   have hc:ContinuousOn (fun w:X=>w^(β - 1)*(1+w)^(-(α+β))) (Ioi 0) :=
     (continuousOn_id.rpow_const (fun w hw=>Or.inl (ne_of_gt hw))).mul
       ((continuousOn_const.add continuousOn_id).rpow_const
         (fun w hw=>Or.inl (by simp only [Pi.add_apply,id_eq];have hw0:0 < w:=hw;exact ne_of_gt (by linarith))))
   refine ⟨hc.aestronglyMeasurable measurableSet_Ioi,?_⟩
   rw [hasFiniteIntegral_iff_ofReal (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw;have hw0:0 < w:=hw;positivity)]
   rw [hfin];exact ENNReal.ofReal_lt_top
 have hEq:=ofReal_integral_eq_lintegral_ofReal hint
   (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw;have hw0:0 < w:=hw;positivity)
 rw [hfin] at hEq
 have hRnn:0 ≤ Gamma α*Gamma β/Gamma (α+β):=by
   have:=Gamma_pos_of_pos hα;have:=Gamma_pos_of_pos hβ
   have:=Gamma_pos_of_pos (by linarith:0 < α+β);positivity
 have hLnn:0≤∫ w in Ioi (0:X),w^(β - 1)*(1+w)^(-(α+β)) :=
   setIntegral_nonneg measurableSet_Ioi (fun w hw=>by have hw0:0 < w:=hw;positivity)
 exact (ENNReal.ofReal_eq_ofReal_iff hLnn hRnn).mp hEq
def hasSum_one_sub_rpow_neg {γ z:X} (hγ:0 < γ) (hz0:0 ≤ z) (hz1:z < 1) :
   HasSum (fun k:ℕ=>poch γ k/(k.factorial:X)*z^k) ((1 - z)^(-γ)):=by
 have hsumm:∀ r:X,0 ≤ r → r < 1 →
     ∀ α:X,0 < α → Summable (fun k:ℕ=>poch α k/(k.factorial:X)*r^k):=by
   intro r hr0 hr1 α hα
   set ρ:X:=(r+1)/2
   have hρ0:0 < ρ:=by dsimp [ρ];linarith
   have hρ1:ρ < 1:=by dsimp [ρ];linarith
   have hratio:∀ᶠ k:ℕ in atTop,
       (poch α (k+1)/((k+1).factorial:X)*r^(k+1)) /
       (poch α k/(k.factorial:X)*r^k)≤ρ:=by
     by_cases hrz:r=0
     · subst hrz;filter_upwards [eventually_ge_atTop 1] with k hk
       simp [zero_pow (by omega:k≠0),hρ0.le]
     · have hrp:0 < r:=lt_of_le_of_ne hr0 (Ne.symm hrz)
       filter_upwards [eventually_ge_atTop (Nat.ceil (2*α/(1 - r)+1))] with k hk
       rw [poch_succ,factorial_succ,pow_succ]
       push_cast
       have hp:poch α k≠0:=poch_ne_zero hα k
       have hf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
       have hrk:r^k≠0:=pow_ne_zero k hrp.ne'
       have hk1:(k:X)+1≠0:=by positivity
       have hrew:(poch α k*(α+(k:X))/(((k:X)+1)*(k.factorial:X))*(r^k*r)) /
           (poch α k/(k.factorial:X)*r^k)=(α+(k:X))/((k:X)+1)*r:=by
         field_simp [hp,hf,hrk,hk1]
       rw [hrew,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
       have hk_ge:2*α/(1 - r)+1≤(k:X):=Nat.le_of_ceil_le hk
       have h1mr:0 < 1 - r:=by linarith
       have hα_le:2*α≤((k:X) - 1)*(1 - r):=by
         have:2*α/(1 - r)≤(k:X) - 1:=by linarith
         rwa [div_le_iff₀ h1mr] at this
       dsimp [ρ];nlinarith
   obtain ⟨K,hK⟩:=eventually_atTop.mp hratio
   have hbound:∀ n:ℕ,poch α (n+K)/((n+K).factorial:X)*r^(n+K) ≤
       (poch α K/(K.factorial:X)*r^K)*ρ^n:=by
     intro n
     induction n with
     | zero=>simp
     | succ n ih =>
       have hstep:=hK (n+K) (by omega)
       have hprev_nn:0 ≤ poch α (n+K)/((n+K).factorial:X)*r^(n+K):=by
         have:=poch_pos hα (n+K);positivity
       rw [Nat.succ_add,pow_succ]
       by_cases hpz:poch α (n+K)/((n+K).factorial:X)*r^(n+K)=0
       ·
         have hrz:r=0:=by
           have hp:=(poch_pos hα (n+K)).ne'
           have hf:((n+K).factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero _)
           have:r^(n+K)=0:=by
             rcases mul_eq_zero.mp hpz with h1 | h2
             · exact absurd h1 (div_ne_zero hp hf)
             · exact h2
           exact eq_zero_of_pow_eq_zero this
         subst hrz;simp only [zero_pow (Nat.succ_ne_zero _),mul_zero];exact mul_nonneg (by have:=poch_pos hα K;positivity) (pow_nonneg hρ0.le _)
       · have hprev_pos:0 < poch α (n+K)/((n+K).factorial:X)*r^(n+K) :=
           lt_of_le_of_ne hprev_nn (Ne.symm hpz)
         rw [div_le_iff₀ hprev_pos] at hstep
         calc poch α (n+K+1)/((n+K+1).factorial:X)*r^(n+K+1)
             ≤ ρ*(poch α (n+K)/((n+K).factorial:X)*r^(n+K)):=hstep
           _≤ρ*((poch α K/(K.factorial:X)*r^K)*ρ^n) :=
               mul_le_mul_of_nonneg_left ih hρ0.le
           _ = (poch α K/(K.factorial:X)*r^K)*(ρ^n*ρ):=by ring
   rw [← summable_nat_add_iff K]
   refine Summable.of_nonneg_of_le (fun n=>by have:=poch_pos hα (n+K);positivity) hbound
     ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left _)
 set S:X → X:=fun y=>∑' k:ℕ,poch γ k/(k.factorial:X)*y^k
 set R:X:=(z+1)/2
 have hR0:0 < R:=by dsimp [R];linarith
 have hR1:R < 1:=by dsimp [R];linarith
 have hS_deriv:∀ y∈Icc (0:X) z,
     HasDerivAt S (∑' k:ℕ,poch γ (k+1)/(k.factorial:X)*y^k) y:=by
   intro y hy
   have hsum_d:Summable (fun k:ℕ=>(poch γ k/(k.factorial:X))*((k:X)*R^(k - 1))):=by
     have h1:=hsumm R hR0.le hR1 (γ+1) (by linarith)
     rw [← summable_nat_add_iff 1]
     refine (h1.mul_left γ).congr (fun k=>?_)
     rw [poch_succ' γ k,factorial_succ]
     push_cast
     have hk1:(k:X)+1≠0:=by positivity
     have hf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
     field_simp [hk1,hf]
   have hhd:=hasDerivAt_tsum_of_isPreconnected (g:=fun k y=>poch γ k/(k.factorial:X)*y^k)
     (g':=fun k y=>poch γ k/(k.factorial:X)*((k:X)*y^(k - 1)))
     (u:=fun k=>(poch γ k/(k.factorial:X))*((k:X)*R^(k - 1)))
     (t:=Ioo (-R) R) (y₀:=0) (y:=y)
     hsum_d isOpen_Ioo isPreconnected_Ioo
     (fun k x _=>by simpa [mul_assoc] using (hasDerivAt_pow k x).const_mul (poch γ k/(k.factorial:X)))
     (fun k x hx=>by
       rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (div_pos (poch_pos hγ k) (by positivity)),
           abs_of_nonneg (cast_nonneg k),abs_pow]
       have hxR : |x| ≤ R:=(abs_lt.mpr hx).le
       exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxR _)
         (cast_nonneg k)) (by have:=poch_pos hγ k;positivity))
     (⟨by linarith [hR0],hR0⟩:(0:X)∈Ioo (-R) R)
     (by
       have:(fun k:ℕ=>poch γ k/(k.factorial:X)*(0:X)^k) =
           fun k=>if k=0 then 1 else 0:=by
         ext k;cases k with
         | zero=>simp [poch_zero]
         | succ k=>simp [zero_pow (Nat.succ_ne_zero k)]
       rw [this];exact summable_of_ne_finset_zero (s:={0}) (fun k hk=>by simp at hk;simp [hk]))
     (⟨by linarith [hy.1,hR0],by dsimp [R];linarith [hy.2,hz1]⟩:y∈Ioo (-R) R)
   refine hhd.congr_deriv ?_
   have hsum_k:Summable (fun k:ℕ=>poch γ k/(k.factorial:X)*((k:X)*y^(k - 1))):=by
     refine Summable.of_norm_bounded hsum_d (fun k=>?_)
     rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (div_pos (poch_pos hγ k) (by positivity)),
         abs_of_nonneg (cast_nonneg k),abs_pow,abs_of_nonneg hy.1]
     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
       (pow_le_pow_left₀ hy.1 (by dsimp [R];linarith [hy.2]) _) (cast_nonneg k))
       (by have:=poch_pos hγ k;positivity)
   rw [hsum_k.tsum_eq_zero_add]
   simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add]
   refine tsum_congr (fun k=>?_)
   rw [factorial_succ];simp only [Nat.add_sub_cancel];push_cast
   have hk1:(k:X)+1≠0:=by positivity
   have hf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
   field_simp [hk1,hf]
 have hode:∀ y∈Icc (0:X) z,
     HasDerivAt (fun r=>(1 - r)^γ*S r) 0 y:=by
   intro y hy
   have h1y:0 < 1 - y:=by linarith [hy.2]
   have hd1:HasDerivAt (fun r:X=>(1 - r)^γ) (-(γ*(1 - y)^(γ - 1))) y:=by
     have h:=((hasDerivAt_const y (1:X)).sub (hasDerivAt_id y)).rpow_const (p:=γ) (Or.inl h1y.ne')
     refine h.congr_deriv ?_;simp only [Pi.sub_apply,id_eq];ring
   have hd2:=hS_deriv y hy
   refine (hd1.mul hd2).congr_deriv ?_
   have hs1:Summable (fun k:ℕ=>poch γ (k+1)/(k.factorial:X)*y^k):=by
     have h:=(hsumm y hy.1 (by linarith [hy.2]) (γ+1) (by linarith)).mul_left γ
     refine h.congr (fun k=>?_);rw [poch_succ'];ring
   have hs2:Summable (fun k:ℕ=>poch γ k/(k.factorial:X)*y^k) :=
     hsumm y hy.1 (by linarith [hy.2]) γ hγ
   have hmul_eq:(1 - y)*(∑' k:ℕ,poch γ (k+1)/(k.factorial:X)*y^k)=γ*S y:=by
     rw [sub_mul,one_mul,← tsum_mul_left,← hs1.tsum_sub (hs1.mul_left y)]
     have hshift:(∑' k:ℕ,y*(poch γ (k+1)/(k.factorial:X)*y^k)) =
         ∑' k:ℕ,(k:X)*(poch γ k/(k.factorial:X)*y^k):=by
       have hs_shift:Summable (fun k:ℕ=>(k:X)*(poch γ k/(k.factorial:X)*y^k)):=by
         rw [← summable_nat_add_iff 1]
         refine (hs1.mul_left y).congr (fun k=>?_)
         rw [factorial_succ,pow_succ];push_cast
         have hk1:(k:X)+1≠0:=by positivity
         have hf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
         field_simp [hk1,hf]
       rw [hs_shift.tsum_eq_zero_add]
       simp only [Nat.cast_zero,zero_mul,zero_add]
       refine tsum_congr (fun k=>?_)
       rw [factorial_succ,pow_succ];push_cast
       have hk1:(k:X)+1≠0:=by positivity
       have hf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
       field_simp [hk1,hf]
     rw [hs1.tsum_sub (hs1.mul_left y),hshift]
     have hs_k:Summable (fun k:ℕ=>(k:X)*(poch γ k/(k.factorial:X)*y^k)):=by
       rw [← summable_nat_add_iff 1]
       refine (hs1.mul_left y).congr (fun k=>?_)
       rw [factorial_succ,pow_succ];push_cast
       have hk1:(k:X)+1≠0:=by positivity
       have hf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
       field_simp [hk1,hf]
     rw [← hs1.tsum_sub hs_k,← tsum_mul_left]
     refine tsum_congr (fun k=>?_)
     rw [poch_succ];ring
   have h1yg:(1 - y)^γ=(1 - y)*(1 - y)^(γ - 1):=by
     rw [← Real.rpow_one_add' h1y.le (by linarith)];congr 1;ring
   calc -(γ*(1 - y)^(γ - 1))*S y+(1 - y)^γ*(∑' k:ℕ,poch γ (k+1)/(k.factorial:X)*y^k)
       = (1 - y)^(γ - 1)*((1 - y)*(∑' k:ℕ,poch γ (k+1)/(k.factorial:X)*y^k) - γ*S y):=by
         rw [h1yg];ring
     _ = 0:=by rw [hmul_eq,sub_self,mul_zero]
 have hconst:(1 - z)^γ*S z=(1 - 0)^γ*S 0:=by
   by_cases hzz:z=0
   · subst hzz;rfl
   · have hz_pos:0 < z:=lt_of_le_of_ne hz0 (Ne.symm hzz)
     have hcont:ContinuousOn (fun r=>(1 - r)^γ*S r) (Icc 0 z) :=
       fun r hr=>(hode r hr).continuousAt.continuousWithinAt
     have hdiff:DifferentiableOn X (fun r=>(1 - r)^γ*S r) (Ioo 0 z) :=
       fun r hr=>(hode r ⟨hr.1.le,hr.2.le⟩).differentiableAt.differentiableWithinAt
     have hderiv0:∀ r∈Ioo (0:X) z,deriv (fun r=>(1 - r)^γ*S r) r=0 :=
       fun r hr=>(hode r ⟨hr.1.le,hr.2.le⟩).deriv
     obtain ⟨c,hc,hcmvt⟩:=exists_deriv_eq_slope (fun r=>(1 - r)^γ*S r) hz_pos hcont hdiff
     have hzero:((1 - z)^γ*S z - (1 - 0)^γ*S 0)/(z - 0)=0:=by
       rw [← hcmvt];exact hderiv0 c hc
     rw [sub_zero,div_eq_zero_iff] at hzero
     rcases hzero with h1 | h2
     · rw [sub_zero];linarith
     · exact absurd h2 (by rw [sub_zero];exact hz_pos.ne')
 have hS0:S 0=1:=by
   dsimp only [S]
   rw [(hsumm 0 le_rfl (by norm_num) γ hγ).tsum_eq_zero_add]
   simp [poch_zero,zero_pow (Nat.succ_ne_zero _)]
 have h1z:0 < 1 - z:=by linarith
 have hSz:S z=(1 - z)^(-γ):=by
   rw [hS0,sub_zero,Real.one_rpow,mul_one] at hconst
   rw [rpow_neg h1z.le,← one_div,eq_div_iff (rpow_pos_of_pos h1z γ).ne',mul_comm]
   exact hconst
 rw [← hSz]
 exact (hsumm z hz0 hz1 γ hγ).hasSum
def summable_norm_f_ex9 {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) (n:ℕ) :
   Summable (fun k:ℕ=>‖f_ex9 x d n k‖):=by
 set c_n:X:=Gamma (-x+d - (n:X)+1/2)*Gamma (x+d - (n:X)+1/2) /
     (Gamma (x+d - (n:X))*Gamma (-x+d - (n:X)))
 have hlim1:=tendsto_Gamma_add_div_Gamma_add ((n:X)+1 - d) (1+d - (n:X))
 have hlim2:=tendsto_Gamma_add_div_Gamma_add ((n:X)+1+2*x - d) (3*(n:X)+2 - 3*d)
 have hlim3:=tendsto_Gamma_add_div_Gamma_add ((n:X)+1 - 2*x - d) ((n:X)+3/2 - d)
 have hlim:=(hlim1.mul hlim2).mul hlim3
 rw [mul_one,mul_one] at hlim
 have hev:∀ᶠ k:ℕ in atTop,
     |Gamma ((k:X)+((n:X)+1 - d)) /
         (Gamma ((k:X)+(1+d - (n:X)))*(k:X)^(((n:X)+1 - d) - (1+d - (n:X)))) *
      (Gamma ((k:X)+((n:X)+1+2*x - d)) /
         (Gamma ((k:X)+(3*(n:X)+2 - 3*d)) *
           (k:X)^(((n:X)+1+2*x - d) - (3*(n:X)+2 - 3*d)))) *
      (Gamma ((k:X)+((n:X)+1 - 2*x - d)) /
         (Gamma ((k:X)+((n:X)+3/2 - d)) *
           (k:X)^(((n:X)+1 - 2*x - d) - ((n:X)+3/2 - d))))| ≤ 2:=by
   have:=(tendsto_order.mp hlim.norm).2 (2:X) (by norm_num)
   filter_upwards [this] with k hk;exact hk.le
 have hsum_p:Summable (fun k:ℕ=>((k:X)^(3/2:X))⁻¹) :=
   Real.summable_nat_rpow_inv.mpr (by norm_num)
 refine Summable.of_norm_bounded_eventually (g:=fun k:ℕ=>(2 * |c_n| + 1)*((k:X)^(3/2:X))⁻¹)
   (hsum_p.mul_left _) ?_
 rw [Nat.cofinite_eq_atTop]
 filter_upwards [hev,eventually_ge_atTop (n+2)] with k hk hkn
 have hk_pos:(0:X) < k:=by exact_mod_cast (show 0 < k by omega)
 have hkn_r:(n:X)+2≤(k:X):=by exact_mod_cast hkn
 rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
 have hG_rew:f_ex9 x d n k =
     c_n *
     (Gamma ((k:X)+((n:X)+1 - d)) /
         (Gamma ((k:X)+(1+d - (n:X)))*(k:X)^(((n:X)+1 - d) - (1+d - (n:X)))) *
      (Gamma ((k:X)+((n:X)+1+2*x - d)) /
         (Gamma ((k:X)+(3*(n:X)+2 - 3*d)) *
           (k:X)^(((n:X)+1+2*x - d) - (3*(n:X)+2 - 3*d)))) *
      (Gamma ((k:X)+((n:X)+1 - 2*x - d)) /
         (Gamma ((k:X)+((n:X)+3/2 - d)) *
           (k:X)^(((n:X)+1 - 2*x - d) - ((n:X)+3/2 - d))))) *
     ((k:X)^(3/2:X))⁻¹:=by
   unfold f_ex9
   dsimp only [c_n]
   have ha1:-d+(k:X)+(n:X)+1=(k:X)+((n:X)+1 - d):=by ring
   have ha2:2*x - d+(k:X)+(n:X)+1=(k:X)+((n:X)+1+2*x - d):=by ring
   have ha3:-2*x - d+(k:X)+(n:X)+1=(k:X)+((n:X)+1 - 2*x - d):=by ring
   have ha4:d+(k:X) - (n:X)+1=(k:X)+(1+d - (n:X)):=by ring
   have ha5:-3*d+(k:X)+3*(n:X)+2=(k:X)+(3*(n:X)+2 - 3*d):=by ring
   have ha6:-d+(k:X)+(n:X)+3/2=(k:X)+((n:X)+3/2 - d):=by ring
   rw [ha1,ha2,ha3,ha4,ha5,ha6]
   have hexp :
       (k:X)^(((n:X)+1 - d) - (1+d - (n:X))) *
       (k:X)^(((n:X)+1+2*x - d) - (3*(n:X)+2 - 3*d)) *
       (k:X)^(((n:X)+1 - 2*x - d) - ((n:X)+3/2 - d))=((k:X)^(3/2:X))⁻¹:=by
     rw [← rpow_add hk_pos,← rpow_add hk_pos,← rpow_neg hk_pos.le]
     congr 1;ring
   have hp1:(k:X)^(((n:X)+1 - d) - (1+d - (n:X)))≠0:=(rpow_pos_of_pos hk_pos _).ne'
   have hp2:(k:X)^(((n:X)+1+2*x - d) - (3*(n:X)+2 - 3*d))≠0:=(rpow_pos_of_pos hk_pos _).ne'
   have hp3:(k:X)^(((n:X)+1 - 2*x - d) - ((n:X)+3/2 - d))≠0:=(rpow_pos_of_pos hk_pos _).ne'
   have hg1:Gamma ((k:X)+(1+d - (n:X)))≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hg2:Gamma ((k:X)+(3*(n:X)+2 - 3*d))≠0:=(Gamma_pos_of_pos (by linarith [cast_nonneg (α:=X) n])).ne'
   have hg3:Gamma ((k:X)+((n:X)+3/2 - d))≠0:=(Gamma_pos_of_pos (by linarith [cast_nonneg (α:=X) n])).ne'
   have haux:∀ (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 p1 p2 p3:X),
       p1≠0 → p2≠0 → p3≠0 → g8≠0 → g9≠0 → g10≠0 →
       g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10) =
       g1*g2/(g6*g7)*(g3/(g8*p1)*(g4/(g9*p2))*(g5/(g10*p3)))*(p1*p2*p3):=by
     intro g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 p1 p2 p3 hp1 hp2 hp3 hg8 hg9 hg10
     field_simp [hp1,hp2,hp3,hg8,hg9,hg10]
   rw [← hexp]
   exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp2 hp3 hg1 hg2 hg3
 rw [hG_rew,abs_mul,abs_mul,abs_of_nonneg (by positivity:0≤((k:X)^(3/2:X))⁻¹)]
 exact mul_le_mul_of_nonneg_right (by nlinarith [hk,abs_nonneg c_n]) (by positivity)
set_option maxHeartbeats 800000 in
def tendsto_g_ex9_atTop_zero {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) (n:ℕ) :
   Tendsto (fun k:ℕ=>g_ex9 x d n k) atTop (nhds 0):=by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 set c_n:X:=Gamma (-x+d - (n:X)+1/2)*Gamma (x+d - (n:X)+1/2) /
     (Gamma (x+d - (n:X))*Gamma (-x+d - (n:X)))
 have hlim1:=tendsto_Gamma_add_div_Gamma_add ((n:X)+1 - d) (1+d - (n:X))
 have hlim2:=tendsto_Gamma_add_div_Gamma_add ((n:X)+1+2*x - d) (3*(n:X)+2 - 3*d)
 have hlim3:=tendsto_Gamma_add_div_Gamma_add ((n:X)+1 - 2*x - d) ((n:X)+3/2 - d)
 have hlim:=(hlim1.mul hlim2).mul hlim3
 rw [mul_one,mul_one] at hlim
 have hev_f:∀ᶠ k:ℕ in atTop,|f_ex9 x d n k| ≤ (2 * |c_n| + 1)*((k:X)^(3/2:X))⁻¹:=by
   have hev:=(tendsto_order.mp hlim.norm).2 (2:X) (by norm_num)
   filter_upwards [hev,eventually_ge_atTop (n+2)] with k hk hkn
   have hk_pos:(0:X) < k:=by exact_mod_cast (show 0 < k by omega)
   have hkn_r:(n:X)+2≤(k:X):=by exact_mod_cast hkn
   have hG_rew:f_ex9 x d n k =
       c_n *
       (Gamma ((k:X)+((n:X)+1 - d)) /
           (Gamma ((k:X)+(1+d - (n:X)))*(k:X)^(((n:X)+1 - d) - (1+d - (n:X)))) *
        (Gamma ((k:X)+((n:X)+1+2*x - d)) /
           (Gamma ((k:X)+(3*(n:X)+2 - 3*d)) *
             (k:X)^(((n:X)+1+2*x - d) - (3*(n:X)+2 - 3*d)))) *
        (Gamma ((k:X)+((n:X)+1 - 2*x - d)) /
           (Gamma ((k:X)+((n:X)+3/2 - d)) *
             (k:X)^(((n:X)+1 - 2*x - d) - ((n:X)+3/2 - d))))) *
       ((k:X)^(3/2:X))⁻¹:=by
     unfold f_ex9;dsimp only [c_n]
     have ha1:-d+(k:X)+(n:X)+1=(k:X)+((n:X)+1 - d):=by ring
     have ha2:2*x - d+(k:X)+(n:X)+1=(k:X)+((n:X)+1+2*x - d):=by ring
     have ha3:-2*x - d+(k:X)+(n:X)+1=(k:X)+((n:X)+1 - 2*x - d):=by ring
     have ha4:d+(k:X) - (n:X)+1=(k:X)+(1+d - (n:X)):=by ring
     have ha5:-3*d+(k:X)+3*(n:X)+2=(k:X)+(3*(n:X)+2 - 3*d):=by ring
     have ha6:-d+(k:X)+(n:X)+3/2=(k:X)+((n:X)+3/2 - d):=by ring
     rw [ha1,ha2,ha3,ha4,ha5,ha6]
     have hexp :
         (k:X)^(((n:X)+1 - d) - (1+d - (n:X))) *
         (k:X)^(((n:X)+1+2*x - d) - (3*(n:X)+2 - 3*d)) *
         (k:X)^(((n:X)+1 - 2*x - d) - ((n:X)+3/2 - d))=((k:X)^(3/2:X))⁻¹:=by
       rw [← rpow_add hk_pos,← rpow_add hk_pos,← rpow_neg hk_pos.le];congr 1;ring
     have hp1:(k:X)^(((n:X)+1 - d) - (1+d - (n:X)))≠0:=(rpow_pos_of_pos hk_pos _).ne'
     have hp2:(k:X)^(((n:X)+1+2*x - d) - (3*(n:X)+2 - 3*d))≠0:=(rpow_pos_of_pos hk_pos _).ne'
     have hp3:(k:X)^(((n:X)+1 - 2*x - d) - ((n:X)+3/2 - d))≠0:=(rpow_pos_of_pos hk_pos _).ne'
     have hg1:Gamma ((k:X)+(1+d - (n:X)))≠0:=(Gamma_pos_of_pos (by linarith)).ne'
     have hg2:Gamma ((k:X)+(3*(n:X)+2 - 3*d))≠0:=(Gamma_pos_of_pos (by linarith [cast_nonneg (α:=X) n])).ne'
     have hg3:Gamma ((k:X)+((n:X)+3/2 - d))≠0:=(Gamma_pos_of_pos (by linarith [cast_nonneg (α:=X) n])).ne'
     have haux:∀ (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 p1 p2 p3:X),
         p1≠0 → p2≠0 → p3≠0 → g8≠0 → g9≠0 → g10≠0 →
         g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10) =
         g1*g2/(g6*g7)*(g3/(g8*p1)*(g4/(g9*p2))*(g5/(g10*p3)))*(p1*p2*p3):=by
       intro g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 p1 p2 p3 hp1 hp2 hp3 hg8 hg9 hg10
       field_simp [hp1,hp2,hp3,hg8,hg9,hg10]
     rw [← hexp]
     exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp2 hp3 hg1 hg2 hg3
   rw [hG_rew,abs_mul,abs_mul,abs_of_nonneg (by positivity:0≤((k:X)^(3/2:X))⁻¹)]
   rw [Real.norm_eq_abs] at hk
   exact mul_le_mul_of_nonneg_right (by nlinarith [hk,abs_nonneg c_n]) (by positivity)
 set D0:X:=|4*(-x+d - (n:X) - 1/2)*(x+d - (n:X) - 1/2)|
 have hD0_pos:0 < D0:=by
   dsimp only [D0]
   have h1:-x+d - (n:X) - 1/2 < 0:=by linarith [cast_nonneg (α:=X) n]
   have h2:x+d - (n:X) - 1/2 < 0:=by linarith [cast_nonneg (α:=X) n]
   rw [abs_pos];exact mul_ne_zero (mul_ne_zero (by norm_num) h1.ne) h2.ne
 set M_n:X:=(400*((n:X)+1)^4)/D0
 have hpow_zero:Tendsto (fun k:ℕ=>((k:X)^(1/2:X))⁻¹) atTop (nhds 0) :=
   tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num:(0:X) < 1/2)).comp tendsto_natCast_atTop_atTop)
 refine squeeze_zero' (g:=fun k:ℕ=>(M_n*(2 * |c_n| + 1))*((k:X)^(1/2:X))⁻¹)
   (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ (by simpa using hpow_zero.const_mul _)
 filter_upwards [hev_f,eventually_ge_atTop (n+2)] with k hfk hkn
 have hk_pos:(0:X) < k:=by exact_mod_cast (show 0 < k by omega)
 have hkn_r:(n:X)+2≤(k:X):=by exact_mod_cast hkn
 have hn_nn:(0:X) ≤ n:=cast_nonneg n
 have hQD : |Q_ex9 x d n k/D_ex9 x d n k| ≤ M_n*(k:X):=by
   rw [abs_div]
   have hD_ge:D0*(k:X)^2 ≤ |D_ex9 x d n k|:=by
     unfold D_ex9
     have hrew:4*(-x+d - (n:X) - 1/2)*(x+d - (n:X) - 1/2) *
         (-3*d+(k:X)+3*(n:X)+2)*(-3*d+(k:X)+3*(n:X)+3) =
         (4*(-x+d - (n:X) - 1/2)*(x+d - (n:X) - 1/2)) *
         ((-3*d+(k:X)+3*(n:X)+2)*(-3*d+(k:X)+3*(n:X)+3)):=by ring
     have h1_pos:0 < -3*d+(k:X)+3*(n:X)+2:=by linarith
     have h2_pos:0 < -3*d+(k:X)+3*(n:X)+3:=by linarith
     rw [hrew,abs_mul,abs_of_pos (mul_pos h1_pos h2_pos)]
     have hk2:(k:X)^2≤(-3*d+(k:X)+3*(n:X)+2)*(-3*d+(k:X)+3*(n:X)+3):=by
       have h1:(k:X)≤-3*d+(k:X)+3*(n:X)+2:=by linarith
       have h2:(k:X)≤-3*d+(k:X)+3*(n:X)+3:=by linarith
       nlinarith
     exact mul_le_mul_of_nonneg_left hk2 hD0_pos.le
   have hQ_le : |Q_ex9 x d n k| ≤ 400*((n:X)+1)^4*(k:X)^3:=by
     unfold Q_ex9;rw [abs_mul]
     have hn0:(0:X) ≤ n:=cast_nonneg n
     have hf1 : |d+(k:X) - (n:X)| ≤ 2*(k:X):=by rw [abs_of_pos (by linarith)];linarith
     set u:X:=(n:X) - d
     have hu_le : |u| ≤ (n:X)+1:=by dsimp [u];rw [abs_le];constructor <;> linarith
     have hu2 : |u| ^ 2≤((n:X)+1)^2:=pow_le_pow_left₀ (abs_nonneg u) hu_le 2
     have hu3 : |u| ^ 3≤((n:X)+1)^3:=pow_le_pow_left₀ (abs_nonneg u) hu_le 3
     have hn1:(1:X)≤(n:X)+1:=by linarith
     have htri : |4*x^2*(1+u - (k:X)) - (13+17*(k:X)+6*(k:X)^2) -
         (51+44*(k:X)+8*(k:X)^2)*u - (66+28*(k:X))*u^2 - 28*u^3| ≤
         200*((n:X)+1)^4*(k:X)^2:=by
       have hsum_abs:∀ a1 a2 a3 a4 a5:X,
           |a1 - a2 - a3 - a4 - a5| ≤ |a1| + |a2| + |a3| + |a4| + |a5|:=fun a1 a2 a3 a4 a5=>by
         have:=abs_sub (a1 - a2 - a3 - a4) a5
         have:=abs_sub (a1 - a2 - a3) a4
         have:=abs_sub (a1 - a2) a3
         have:=abs_sub a1 a2
         linarith
       have hk2_ge:(2:X) ≤ k:=by linarith
       have hk2_sq:(4:X)≤(k:X)^2:=by nlinarith
       have hA1 : |4*x^2*(1+u - (k:X))| ≤ 2*((n:X)+1)*(k:X)^2:=by
         rw [abs_mul,abs_of_nonneg (by positivity:0≤4*x^2)]
         have hx4:4*x^2≤1:=by nlinarith
         have hsub : |1+u - (k:X)| ≤ 2*((n:X)+1)*(k:X)^2:=by
           rw [abs_le];constructor <;> (dsimp [u];nlinarith)
         nlinarith [abs_nonneg (1+u - (k:X))]
       have hA2' : |13+17*(k:X)+6*(k:X)^2| ≤ 18*(k:X)^2:=by
         rw [abs_of_pos (by positivity)];nlinarith
       have hA3' : |(51+44*(k:X)+8*(k:X)^2)*u| ≤ 43*((n:X)+1)*(k:X)^2:=by
         rw [abs_mul,abs_of_pos (by positivity:0 < 51+44*(k:X)+8*(k:X)^2)]
         have:51+44*(k:X)+8*(k:X)^2≤43*(k:X)^2:=by nlinarith
         calc (51+44*(k:X)+8*(k:X)^2) * |u| ≤ (43*(k:X)^2)*((n:X)+1) :=
               mul_le_mul this hu_le (abs_nonneg u) (by positivity)
           _ = 43*((n:X)+1)*(k:X)^2:=by ring
       have hA4' : |(66+28*(k:X))*u^2| ≤ 31*((n:X)+1)^2*(k:X)^2:=by
         rw [abs_mul,abs_of_pos (by positivity:0 < 66+28*(k:X)),abs_pow]
         have:66+28*(k:X)≤31*(k:X)^2:=by nlinarith
         calc (66+28*(k:X)) * |u| ^ 2≤(31*(k:X)^2)*((n:X)+1)^2 :=
               mul_le_mul this hu2 (by positivity) (by positivity)
           _ = 31*((n:X)+1)^2*(k:X)^2:=by ring
       have hA5 : |28*u^3| ≤ 28*((n:X)+1)^3*(k:X)^2:=by
         rw [abs_mul,abs_of_pos (by norm_num:(0:X) < 28),abs_pow]
         have:28 * |u| ^ 3≤28*((n:X)+1)^3:=by linarith
         nlinarith [pow_nonneg (by linarith:0≤(n:X)+1) 3]
       have hpow1:(1:X)≤((n:X)+1)^4:=one_le_pow₀ hn1
       have hpow2:(n:X)+1≤((n:X)+1)^4:=by
         have:(1:X)≤((n:X)+1)^3:=one_le_pow₀ hn1;nlinarith
       have hpow3:((n:X)+1)^2≤((n:X)+1)^4:=by
         have:(1:X)≤((n:X)+1)^2:=one_le_pow₀ hn1;nlinarith [sq_nonneg ((n:X)+1)]
       have hpow4:((n:X)+1)^3≤((n:X)+1)^4:=by
         nlinarith [pow_nonneg (by linarith:0≤(n:X)+1) 3]
       have hk2_nn:0≤(k:X)^2:=sq_nonneg _
       refine le_trans (hsum_abs _ _ _ _ _) ?_
       nlinarith [hA1,hA2',hA3',hA4',hA5,hpow1,hpow2,hpow3,hpow4,hk2_nn]
     calc |d+(k:X) - (n:X)| * _≤(2*(k:X))*(200*((n:X)+1)^4*(k:X)^2) :=
           mul_le_mul hf1 htri (abs_nonneg _) (by positivity)
       _ = 400*((n:X)+1)^4*(k:X)^3:=by ring
   have hD_pos:0 < |D_ex9 x d n k|:=lt_of_lt_of_le (mul_pos hD0_pos (sq_pos_of_pos hk_pos)) hD_ge
   rw [div_le_iff₀ hD_pos]
   calc |Q_ex9 x d n k| ≤ 400*((n:X)+1)^4*(k:X)^3:=hQ_le
     _ = M_n*(k:X)*(D0*(k:X)^2):=by dsimp only [M_n];field_simp [hD0_pos.ne']
     _ ≤ M_n*(k:X) * |D_ex9 x d n k|:=mul_le_mul_of_nonneg_left hD_ge (by positivity)
 rw [Real.norm_eq_abs];unfold g_ex9;rw [abs_mul]
 have hkrpow:(k:X)*((k:X)^(3/2:X))⁻¹=((k:X)^(1/2:X))⁻¹:=by
   have h1:(k:X)^(3/2:X)=(k:X)*(k:X)^(1/2:X):=by
     rw [← Real.rpow_one_add' hk_pos.le (by norm_num)];congr 1;norm_num
   rw [h1,mul_inv,← mul_assoc,mul_inv_cancel₀ hk_pos.ne',one_mul]
 calc |Q_ex9 x d n k/D_ex9 x d n k| * |f_ex9 x d n k|
     ≤ (M_n*(k:X))*((2 * |c_n| + 1)*((k:X)^(3/2:X))⁻¹) :=
       mul_le_mul hQD hfk (abs_nonneg _) (by positivity)
   _ = M_n*(2 * |c_n| + 1)*((k:X)*((k:X)^(3/2:X))⁻¹):=by ring
   _ = M_n*(2 * |c_n| + 1)*((k:X)^(1/2:X))⁻¹:=by rw [hkrpow]
def S_ex9_telescope {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) (N:ℕ) :
   (∑' k:ℕ,f_ex9 x d 0 k) =
     (∑ n∈range N,g_ex9 x d n 0)+(∑' k:ℕ,f_ex9 x d N k):=by
 have hstep:∀ n:ℕ,(∑' k:ℕ,f_ex9 x d n k)=g_ex9 x d n 0+(∑' k:ℕ,f_ex9 x d (n+1) k):=by
   intro n
   have hs1:=(summable_norm_f_ex9 hx0 hx1 hd0 hd1 n).of_norm
   have hs2:=(summable_norm_f_ex9 hx0 hx1 hd0 hd1 (n+1)).of_norm
   have hdiff_has:HasSum (fun k=>f_ex9 x d (n+1) k - f_ex9 x d n k) (-g_ex9 x d n 0):=by
     have hpart:∀ K:ℕ,(∑ k∈range K,(f_ex9 x d (n+1) k - f_ex9 x d n k)) =
         g_ex9 x d n K - g_ex9 x d n 0:=fun K=>by
       induction K with
       | zero=>simp
       | succ K ih=>rw [sum_range_succ,ih,wz_ex9 hx0 hx1 hd0 hd1 n K];ring
     rw [hasSum_iff_tendsto_nat_of_summable_norm]
     · simp_rw [hpart]
       simpa using (tendsto_g_ex9_atTop_zero hx0 hx1 hd0 hd1 n).sub tendsto_const_nhds
     · refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>norm_sub_le _ _)
         ((summable_norm_f_ex9 hx0 hx1 hd0 hd1 (n+1)).add (summable_norm_f_ex9 hx0 hx1 hd0 hd1 n))
   have heq:=hdiff_has.tsum_eq
   rw [hs2.tsum_sub hs1] at heq
   linarith
 induction N with
 | zero=>simp
 | succ N ih =>
   rw [sum_range_succ,ih,hstep N]
   ring
def unif_poch_ratio {A B C D:X} (hsum:A+B=C+D) :
   ∃ (N0:ℕ) (K:X),0 ≤ K∧∀ n:ℕ,N0 ≤ n → ∀ k:ℕ,
     |poch (A+2*(n:X)) k*poch (B+2*(n:X)) k /
       (poch (C+2*(n:X)) k*poch (D+2*(n:X)) k) - 1| ≤ K/(n:X):=by
 set L:X:=|A*B - C*D| + 1
 have hL_pos:0 < L:=by dsimp [L];linarith [abs_nonneg (A*B - C*D)]
 set N0:ℕ:=Nat.ceil (|A| + |B| + |C| + |D| + 16*L+10)
 refine ⟨N0,16*L,by positivity,fun n hn k=>?_⟩
 have hn_r : |A| + |B| + |C| + |D| + 16*L+10≤(n:X) :=
   le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
 have hn_pos:(0:X) < n:=by linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D]
 have hsum_tail:(∑ j∈range k,1/((n:X)+(j:X))^2)≤2/(n:X):=by
   have htel:∀ m:ℕ,(∑ j∈range m,1/((n:X)+(j:X))^2) ≤
       2/(n:X) - 2/((n:X)+(m:X)):=by
     intro m
     induction m with
     | zero=>simp
     | succ m ih =>
       rw [sum_range_succ]
       have h2step:1/((n:X)+(m:X))^2 ≤
           2/((n:X)+(m:X)) - 2/((n:X)+((m+1:ℕ):X)):=by
         push_cast
         have h1:0 < (n:X)+(m:X):=by positivity
         have h2:0 < (n:X)+((m:X)+1):=by positivity
         rw [div_sub_div _ _ h1.ne' h2.ne',div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)]
         have:(1:X)≤(n:X)+(m:X):=by
           linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D,cast_nonneg (α:=X) m]
         nlinarith
       linarith
   have hnn:0≤2/((n:X)+(k:X)):=by positivity
   linarith [htel k]
 set r:ℕ → X:=fun j =>
   (A+2*(n:X)+(j:X))*(B+2*(n:X)+(j:X)) /
     ((C+2*(n:X)+(j:X))*(D+2*(n:X)+(j:X)))
 have hprod_eq:poch (A+2*(n:X)) k*poch (B+2*(n:X)) k /
     (poch (C+2*(n:X)) k*poch (D+2*(n:X)) k)=∏ j∈range k,r j:=by
   unfold poch;dsimp only [r]
   rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib]
 rw [hprod_eq]
 have hr_bounds:∀ j:ℕ,
     (1+2*L/((n:X)+(j:X))^2)⁻¹ ≤ r j ∧
     r j≤1+L/((n:X)+(j:X))^2:=by
   intro j
   have hj:(0:X) ≤ j:=cast_nonneg j
   have hC_ge:(n:X)+(j:X) ≤ C+2*(n:X)+(j:X):=by
     linarith [neg_abs_le C,abs_nonneg A,abs_nonneg B,abs_nonneg D]
   have hD_ge:(n:X)+(j:X) ≤ D+2*(n:X)+(j:X):=by
     linarith [neg_abs_le D,abs_nonneg A,abs_nonneg B,abs_nonneg C]
   have hC_pos:0 < C+2*(n:X)+(j:X):=by linarith
   have hD_pos:0 < D+2*(n:X)+(j:X):=by linarith
   have hdiff:r j - 1=(A*B - C*D)/((C+2*(n:X)+(j:X))*(D+2*(n:X)+(j:X))):=by
     dsimp only [r]
     field_simp [hC_pos.ne',hD_pos.ne']
     linear_combination (2*(n:X)+(j:X))*hsum
   have hden_ge:((n:X)+(j:X))^2≤(C+2*(n:X)+(j:X))*(D+2*(n:X)+(j:X)):=by
     calc ((n:X)+(j:X))^2=((n:X)+(j:X))*((n:X)+(j:X)):=sq _
       _≤(C+2*(n:X)+(j:X))*(D+2*(n:X)+(j:X)) :=
         mul_le_mul hC_ge hD_ge (by positivity) hC_pos.le
   have habs : |r j - 1| ≤ L/((n:X)+(j:X))^2:=by
     rw [hdiff,abs_div,abs_of_pos (mul_pos hC_pos hD_pos)]
     calc |A*B - C*D| / ((C+2*(n:X)+(j:X))*(D+2*(n:X)+(j:X)))
         ≤ L/((C+2*(n:X)+(j:X))*(D+2*(n:X)+(j:X))) :=
           div_le_div_of_nonneg_right (by dsimp [L];linarith) (mul_pos hC_pos hD_pos).le
       _ ≤ L/((n:X)+(j:X))^2:=div_le_div_of_nonneg_left hL_pos.le (by positivity) hden_ge
   have hu_le:L/((n:X)+(j:X))^2≤1/2:=by
     rw [div_le_iff₀ (by positivity)]
     have hj0:(0:X) ≤ j:=cast_nonneg j
     have:(1:X)≤(n:X)+(j:X):=by linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D]
     have:2*L≤(n:X)+(j:X):=by linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D]
     nlinarith
   constructor
   · have hlo:1 - L/((n:X)+(j:X))^2 ≤ r j:=by linarith [(abs_le.mp habs).1]
     have hinv:(1+2*L/((n:X)+(j:X))^2)⁻¹≤1 - L/((n:X)+(j:X))^2:=by
       rw [inv_le_iff_one_le_mul₀ (by positivity)]
       set u:=L/((n:X)+(j:X))^2
       have hu0:0 ≤ u:=by positivity
       have hu1:u≤1/2:=hu_le
       have h2u:2*L/((n:X)+(j:X))^2=2*u:=by dsimp [u];ring
       rw [h2u];nlinarith
     linarith
   · linarith [(abs_le.mp habs).2]
 have hup:(∏ j∈range k,r j) ≤ exp (2*L/(n:X)):=by
   calc (∏ j∈range k,r j)
       ≤ ∏ j∈range k,exp (L/((n:X)+(j:X))^2):=by
         refine prod_le_prod (fun j _=>le_trans (by positivity) (hr_bounds j).1) (fun j _=>?_)
         exact le_trans (hr_bounds j).2 (by linarith [Real.add_one_le_exp (L/((n:X)+(j:X))^2)])
     _ = exp (∑ j∈range k,L/((n:X)+(j:X))^2):=(Real.exp_sum _ _).symm
     _ ≤ exp (2*L/(n:X)):=by
         apply Real.exp_le_exp.mpr
         have heq:(∑ j∈range k,L/((n:X)+(j:X))^2) =
             L*∑ j∈range k,1/((n:X)+(j:X))^2:=by
           rw [mul_sum];refine sum_congr rfl (fun _ _=>by ring)
         rw [heq]
         calc L*(∑ j∈range k,1/((n:X)+(j:X))^2)
             ≤ L*(2/(n:X)):=mul_le_mul_of_nonneg_left hsum_tail hL_pos.le
           _ = 2*L/(n:X):=by ring
 have hlo:exp (-(4*L/(n:X)))≤∏ j∈range k,r j:=by
   have hinv:(∏ j∈range k,(1+2*L/((n:X)+(j:X))^2)) ≤ exp (4*L/(n:X)):=by
     calc (∏ j∈range k,(1+2*L/((n:X)+(j:X))^2))
         ≤ ∏ j∈range k,exp (2*L/((n:X)+(j:X))^2) :=
           prod_le_prod (fun _ _=>by positivity)
             (fun j _=>by linarith [Real.add_one_le_exp (2*L/((n:X)+(j:X))^2)])
       _ = exp (∑ j∈range k,2*L/((n:X)+(j:X))^2):=(Real.exp_sum _ _).symm
       _ ≤ exp (4*L/(n:X)):=by
           apply Real.exp_le_exp.mpr
           have heq:(∑ j∈range k,2*L/((n:X)+(j:X))^2) =
               (2*L)*∑ j∈range k,1/((n:X)+(j:X))^2:=by
             rw [mul_sum];refine sum_congr rfl (fun _ _=>by ring)
           rw [heq]
           calc (2*L)*(∑ j∈range k,1/((n:X)+(j:X))^2)
               ≤ (2*L)*(2/(n:X)):=mul_le_mul_of_nonneg_left hsum_tail (by positivity)
             _ = 4*L/(n:X):=by ring
   calc exp (-(4*L/(n:X)))=(exp (4*L/(n:X)))⁻¹:=Real.exp_neg _
     _≤(∏ j∈range k,(1+2*L/((n:X)+(j:X))^2))⁻¹ :=
         inv_anti₀ (Finset.prod_pos (fun _ _=>by positivity)) hinv
     _ = ∏ j∈range k,(1+2*L/((n:X)+(j:X))^2)⁻¹:=(Finset.prod_inv_distrib _).symm
     _≤∏ j∈range k,r j :=
         prod_le_prod (fun _ _=>by positivity) (fun j _=>(hr_bounds j).1)
 have ht_le:4*L/(n:X)≤1/2:=by
   rw [div_le_iff₀ hn_pos];linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D]
 have ht2_le:2*L/(n:X)≤1/4:=by
   have:2*L/(n:X)=(1/2)*(4*L/(n:X)):=by ring
   linarith
 have hexp_up:exp (2*L/(n:X)) - 1≤4*L/(n:X):=by
   have h1:1 - 2*L/(n:X) ≤ exp (-(2*L/(n:X))):=by
     linarith [Real.add_one_le_exp (-(2*L/(n:X)))]
   have hpos:0 < 1 - 2*L/(n:X):=by linarith
   have h2:exp (2*L/(n:X))≤(1 - 2*L/(n:X))⁻¹:=by
     rw [← inv_inv (exp (2*L/(n:X))),← Real.exp_neg]
     exact inv_anti₀ hpos h1
   have h3:(1 - 2*L/(n:X))⁻¹ - 1≤4*L/(n:X):=by
     rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hpos]
     set t:=2*L/(n:X)
     have ht0:0 ≤ t:=by positivity
     have ht1:t≤1/4:=ht2_le
     have h4t:4*L/(n:X)=2*t:=by dsimp [t];ring
     rw [h4t];nlinarith
   linarith
 have hexp_lo:1 - exp (-(4*L/(n:X)))≤4*L/(n:X):=by
   linarith [Real.add_one_le_exp (-(4*L/(n:X)))]
 rw [abs_le]
 have h4le16:4*L/(n:X)≤16*L/(n:X):=by
   have:0 ≤ L/(n:X):=by positivity
   have h4:4*L/(n:X)=4*(L/(n:X)):=by ring
   have h16:16*L/(n:X)=16*(L/(n:X)):=by ring
   linarith
 constructor <;> linarith
set_option maxHeartbeats 1000000 in
def tendsto_S_ex9_head_zero {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) :
   Tendsto (fun n:ℕ=>∑ k∈range n,f_ex9 x d n k/pref_ex9 x d) atTop (nhds 0):=by
 have hgeom:Tendsto (fun n:ℕ=>1000*((n:X)+1)^5*(3/4:X)^n) atTop (nhds 0):=by
   have h1:=summable_geometric_of_lt_one (by norm_num:(0:X)≤7/8) (by norm_num:(7/8:X) < 1)
   have hpow_lim:Tendsto (fun n:ℕ=>((n:X)+1)^5*(3/4:X)^n) atTop (nhds 0):=by
     have h0:Tendsto (fun n:ℕ=>((n:X)^5)*(3/4:X)^n) atTop (nhds 0):=by
       have hraw:=tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num:(1:X) < 4/3)
       refine hraw.congr (fun n=>?_)
       rw [div_eq_mul_inv,← inv_pow,inv_div]
     have h2:=(h0.comp (tendsto_add_atTop_nat 1)).const_mul (4/3:X)
     rw [mul_zero] at h2
     refine h2.congr (fun n=>?_)
     simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
     ring
   simpa [mul_assoc] using hpow_lim.const_mul (1000:X)
 rw [tendsto_zero_iff_norm_tendsto_zero]
 refine squeeze_zero' (g:=fun n:ℕ=>1000*((n:X)+1)^5*(3/4:X)^n)
   (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hgeom
 filter_upwards [eventually_ge_atTop 1] with n hn
 rw [Real.norm_eq_abs]
 have hterm_le:∀ k∈range n,
     |f_ex9 x d n k/pref_ex9 x d| ≤ 1000*((n:X)+1)^4*(3/4:X)^n:=by
   intro k hk
   have hkn:k < n:=Finset.mem_range.mp hk
   set r:ℕ:=n - k
   have hr1:1 ≤ r:=by omega
   set m:ℕ:=n+k
   have hs1:=Gamma_sub_nat_mul_poch (-x+d+1/2) n (fun j _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < -x+d+1/2) (by linarith:-x+d+1/2 < 1) (j+1)
     push_cast at this;linarith)
   have hs2:=Gamma_sub_nat_mul_poch (x+d+1/2) n (fun j _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d+1/2) (by linarith:x+d+1/2 < 1) (j+1)
     push_cast at this;linarith)
   have hs3:=Gamma_sub_nat_mul_poch (x+d) n (fun j _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d) (by linarith:x+d < 1) (j+1)
     push_cast at this;linarith)
   have hs4:=Gamma_sub_nat_mul_poch (-x+d) n (fun j _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < 1 - x+d) (by linarith:1 - x+d < 1) (j+2)
     push_cast at this;linarith)
   have hs5:=Gamma_sub_nat_mul_poch (1+d) r (fun j _=>by
     have:=sub_nat_ne_zero_of_Ioo hd0 (by linarith:d < 1) j
     exact fun h=>this (by linarith))
   have hr1_eq:1 - (-x+d+1/2)=1/2+x - d:=by ring
   have hr2_eq:1 - (x+d+1/2)=1/2 - x - d:=by ring
   have hr3_eq:1 - (x+d)=1 - x - d:=by ring
   have hr4_eq:1 - (-x+d)=1+x - d:=by ring
   have hr5_eq:1 - (1+d)=-d:=by ring
   rw [hr1_eq] at hs1;rw [hr2_eq] at hs2;rw [hr3_eq] at hs3;rw [hr4_eq] at hs4;rw [hr5_eq] at hs5
   have hpoch_r:poch (-d) r=(-d)*poch (1 - d) (r - 1):=by
     have hr_eq:r=(r - 1)+1:=by omega
     conv_lhs=>rw [hr_eq,poch_succ']
     have:-d+1=1 - d:=by ring
     rw [this]
   have hratio : |f_ex9 x d n k/pref_ex9 x d| =
       (poch (1 - x - d) n*poch (1+x - d) n/(poch (1/2+x - d) n*poch (1/2 - x - d) n)) *
       (d*poch (1 - d) (r - 1)) *
       (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
         (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1))):=by
     have harg1:-x+d - (n:X)+1/2=-x+d+1/2 - (n:X):=by ring
     have harg2:x+d - (n:X)+1/2=x+d+1/2 - (n:X):=by ring
     have harg5:d+(k:X) - (n:X)+1=1+d - (r:X):=by
       dsimp [r];rw [Nat.cast_sub hkn.le];ring
     have hGa:Gamma (-d+(k:X)+(n:X)+1)=poch (1 - d) m*Gamma (1 - d):=by
       have:-d+(k:X)+(n:X)+1=(1 - d)+(m:X):=by dsimp [m];push_cast;ring
       rw [this];exact Gamma_add_nat_eq_poch_mul (1 - d) m (fun j _=>by linarith [cast_nonneg (α:=X) j])
     have hGb:Gamma (2*x - d+(k:X)+(n:X)+1)=poch (1+2*x - d) m*Gamma (1+2*x - d):=by
       have:2*x - d+(k:X)+(n:X)+1=(1+2*x - d)+(m:X):=by dsimp [m];push_cast;ring
       rw [this];exact Gamma_add_nat_eq_poch_mul (1+2*x - d) m (fun j _=>by linarith [cast_nonneg (α:=X) j])
     have hGc:Gamma (-2*x - d+(k:X)+(n:X)+1)=poch (1 - 2*x - d) m*Gamma (1 - 2*x - d):=by
       have:-2*x - d+(k:X)+(n:X)+1=(1 - 2*x - d)+(m:X):=by dsimp [m];push_cast;ring
       rw [this];exact Gamma_add_nat_eq_poch_mul (1 - 2*x - d) m (fun j _=>by linarith [cast_nonneg (α:=X) j])
     have hGd:Gamma (-3*d+(k:X)+3*(n:X)+2) =
         poch (1 - 3*d) (3*n+k+1)*Gamma (1 - 3*d):=by
       have:-3*d+(k:X)+3*(n:X)+2=(1 - 3*d)+((3*n+k+1:ℕ):X):=by push_cast;ring
       rw [this];exact Gamma_add_nat_eq_poch_mul (1 - 3*d) (3*n+k+1) (fun j _=>by linarith [cast_nonneg (α:=X) j])
     have hGe:Gamma (-d+(k:X)+(n:X)+3/2)=poch (1/2 - d) (m+1)*Gamma (1/2 - d):=by
       have:-d+(k:X)+(n:X)+3/2=(1/2 - d)+((m+1:ℕ):X):=by dsimp [m];push_cast;ring
       rw [this];exact Gamma_add_nat_eq_poch_mul (1/2 - d) (m+1) (fun j _=>by linarith [cast_nonneg (α:=X) j])
     have hquot_eq:f_ex9 x d n k/pref_ex9 x d =
         (-1:X)^r*(-d) *
         ((poch (1 - x - d) n*poch (1+x - d) n/(poch (1/2+x - d) n*poch (1/2 - x - d) n)) *
           poch (1 - d) (r - 1) *
           (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
             (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1)))):=by
       unfold f_ex9 pref_ex9
       rw [harg1,harg2,harg5,hGa,hGb,hGc,hGd,hGe]
       have hp1:Gamma (-x+d+1/2 - (n:X)) =
           Gamma (-x+d+1/2)/((-1:X)^n*poch (1/2+x - d) n):=by
         rw [hs1,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
       have hp2:Gamma (x+d+1/2 - (n:X)) =
           Gamma (x+d+1/2)/((-1:X)^n*poch (1/2 - x - d) n):=by
         rw [hs2,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
       have hp3:Gamma (x+d - (n:X)) =
           Gamma (x+d)/((-1:X)^n*poch (1 - x - d) n):=by
         rw [hs3,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
       have hp4:Gamma (-x+d - (n:X)) =
           Gamma (-x+d)/((-1:X)^n*poch (1+x - d) n):=by
         rw [hs4,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
       have hp5:Gamma (1+d - (r:X)) =
           Gamma (1+d)/((-1:X)^r*(-d)*poch (1 - d) (r - 1)):=by
         rw [hs5,hpoch_r,← mul_assoc]
         have hne:(-1:X)^r*(-d)*poch (1 - d) (r - 1)≠0 :=
           mul_ne_zero (mul_ne_zero (pow_ne_zero r (by norm_num)) (by linarith)) (poch_ne_zero (by linarith) _)
         rw [mul_div_cancel_left₀ _ hne]
       rw [hp1,hp2,hp3,hp4,hp5]
       have hG1:Gamma (-x+d+1/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG2:Gamma (x+d+1/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG3:Gamma (1 - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG4:Gamma (1+2*x - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG5:Gamma (1 - 2*x - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG6:Gamma (x+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG7:Gamma (-x+d)≠0:=by
         refine Gamma_ne_zero_of_not_int (fun j=>?_)
         cases j with
         | zero=>simp;linarith
         | succ j =>
           have:(1:X)≤((j+1:ℕ):X):=by exact_mod_cast succ_pos j
           linarith
       have hG8:Gamma (1+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG9:Gamma (1 - 3*d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hG10:Gamma (1/2 - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
       have hpow_ne:(-1:X)^n≠0:=pow_ne_zero n (by norm_num)
       have hpowr_ne:(-1:X)^r≠0:=pow_ne_zero r (by norm_num)
       have hp_a:poch (1/2+x - d) n≠0:=poch_ne_zero (by linarith) n
       have hp_b:poch (1/2 - x - d) n≠0:=poch_ne_zero (by linarith) n
       have hp_c:poch (1 - x - d) n≠0:=poch_ne_zero (by linarith) n
       have hp_d:poch (1+x - d) n≠0:=poch_ne_zero (by linarith) n
       have hp_e:poch (1 - d) (r - 1)≠0:=poch_ne_zero (by linarith) (r - 1)
       have hp_f:poch (1 - 3*d) (3*n+k+1)≠0:=poch_ne_zero (by linarith) (3*n+k+1)
       have hp_g:poch (1/2 - d) (m+1)≠0:=poch_ne_zero (by linarith) (m+1)
       have haux:∀ (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 sn sr md q1 q2 q3 q4 q5 q6 q7 q8 q9 q10:X),
           g1≠0 → g2≠0 → g3≠0 → g4≠0 → g5≠0 → g6≠0 → g7≠0 → g8≠0 → g9≠0 → g10≠0 →
           sn≠0 → sr≠0 → md≠0 → q1≠0 → q2≠0 → q3≠0 → q4≠0 → q5≠0 → q9≠0 → q10≠0 →
           (g1/(sn*q1)*(g2/(sn*q2))*(q6*g3)*(q7*g4)*(q8*g5) /
             (g6/(sn*q3)*(g7/(sn*q4))*(g8/(sr*md*q5))*(q9*g9)*(q10*g10))) /
           (g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10)) =
           sr*md*(q3*q4/(q1*q2)*q5*(q6*q7*q8/(q9*q10))):=by
         intro g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 sn sr md q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
           h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsn hsr hmd hq1 hq2 hq3 hq4 hq5 hq9 hq10
         field_simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,hsn,hsr,hmd,hq1,hq2,hq3,hq4,hq5,hq9,hq10]
       exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         hG1 hG2 hG3 hG4 hG5 hG6 hG7 hG8 hG9 hG10 hpow_ne hpowr_ne (by linarith:-d≠0)
         hp_a hp_b hp_c hp_d hp_e hp_f hp_g
     rw [hquot_eq,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_neg,abs_of_pos hd0]
     have hpos:0 < (poch (1 - x - d) n*poch (1+x - d) n/(poch (1/2+x - d) n*poch (1/2 - x - d) n)) *
         poch (1 - d) (r - 1) *
         (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
           (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1))):=by
       have:=poch_pos (by linarith:0 < 1 - x - d) n
       have:=poch_pos (by linarith:0 < 1+x - d) n
       have:=poch_pos (by linarith:0 < 1/2+x - d) n
       have:=poch_pos (by linarith:0 < 1/2 - x - d) n
       have:=poch_pos (by linarith:0 < 1 - d) (r - 1)
       have:=poch_pos (by linarith:0 < 1 - d) m
       have:=poch_pos (by linarith:0 < 1+2*x - d) m
       have:=poch_pos (by linarith:0 < 1 - 2*x - d) m
       have:=poch_pos (by linarith:0 < 1 - 3*d) (3*n+k+1)
       have:=poch_pos (by linarith:0 < 1/2 - d) (m+1)
       positivity
     rw [abs_of_pos hpos];ring
   rw [hratio]
   have hRn:poch (1 - x - d) n*poch (1+x - d) n /
       (poch (1/2+x - d) n*poch (1/2 - x - d) n)≤16*((n:X)+1)^2:=by
     have hfac:∀ (m':ℕ) (u:X),1/4 ≤ u → u≤3/4 →
         poch (u+1/2) m'/poch u m'≤4*((m':X)+1):=by
       intro m' u hu1 hu2
       induction m' with
       | zero=>simp [poch_zero]
       | succ t ih =>
         rw [poch_succ,poch_succ]
         by_cases ht:t=0
         · subst ht;simp [poch_zero]
           rw [div_le_iff₀ (by linarith)];linarith
         · have ht1:(1:X) ≤ t:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
           have hstep:(u+1/2+(t:X))/(u+(t:X))≤((t:X)+2)/((t:X)+1):=by
             rw [div_le_div_iff₀ (by linarith) (by positivity)]
             nlinarith
           calc poch (u+1/2) t*(u+1/2+(t:X))/(poch u t*(u+(t:X)))
               = (poch (u+1/2) t/poch u t)*((u+1/2+(t:X))/(u+(t:X))):=by
                 simp only [div_eq_mul_inv,mul_inv];ring
             _≤(4*((t:X)+1))*(((t:X)+2)/((t:X)+1)) :=
                 mul_le_mul ih hstep (by have:0 < u+(t:X):=(by linarith);positivity) (by positivity)
             _ = 4*(((t+1:ℕ):X)+1):=by
                 push_cast;field_simp [show (t:X)+1≠0 by positivity];ring
     have hA:=hfac n (1/2 - x - d) (by linarith) (by linarith)
     have hB:=hfac n (1/2+x - d) (by linarith) (by linarith)
     have heqA:1/2 - x - d+1/2=1 - x - d:=by ring
     have heqB:1/2+x - d+1/2=1+x - d:=by ring
     rw [heqA] at hA;rw [heqB] at hB
     have hnnA:0 ≤ poch (1 - x - d) n/poch (1/2 - x - d) n :=
       div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) n).le
     have hnnB:0 ≤ poch (1+x - d) n/poch (1/2+x - d) n :=
       div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) n).le
     calc poch (1 - x - d) n*poch (1+x - d) n/(poch (1/2+x - d) n*poch (1/2 - x - d) n)
         = (poch (1 - x - d) n/poch (1/2 - x - d) n)*(poch (1+x - d) n/poch (1/2+x - d) n):=by ring
       _≤(4*((n:X)+1))*(4*((n:X)+1)):=mul_le_mul hA hB hnnB (by positivity)
       _ = 16*((n:X)+1)^2:=by ring
   have h2x:poch (1+2*x - d) m*poch (1 - 2*x - d) m ≤ poch (1 - d) m^2:=by
     unfold poch;rw [← prod_mul_distrib,sq,← prod_mul_distrib]
     refine prod_le_prod (fun j _=>by
       have h1:0 < 1+2*x - d+(j:X):=by linarith [cast_nonneg (α:=X) j]
       have h2:0 < 1 - 2*x - d+(j:X):=by linarith [cast_nonneg (α:=X) j]
       positivity) (fun j _=>by nlinarith [sq_nonneg x])
   have h12:poch (1 - d) m/poch (1/2 - d) (m+1)≤4:=by
     rw [poch_succ',div_le_iff₀ (mul_pos (by linarith) (poch_pos (by linarith) m))]
     have hle:poch (1 - d) m ≤ poch (1/2 - d+1) m:=by
       unfold poch
       exact prod_le_prod (fun j _=>by linarith [cast_nonneg (α:=X) j])
         (fun j _=>by linarith)
     have h4:(1:X)≤4*(1/2 - d):=by linarith
     nlinarith [poch_pos (by linarith:0 < 1/2 - d+1) m]
   have h3blk:poch (1 - d) (r - 1)*poch (1 - d) m^2/poch (1 - 3*d) (3*n+k+1) ≤
       ((n:X)+1)*(2*(n:X)+1)*(3/4:X)^n:=by
     have hlen:3*n+k+1=((r - 1)+m)+m+2:=by dsimp [r,m];omega
     rw [hlen,poch_add (1 - 3*d) (((r - 1)+m)+m) 2,
         poch_add (1 - 3*d) ((r - 1)+m) m,poch_add (1 - 3*d) (r - 1) m]
     have hb_ratio:∀ (a0:X) (t:ℕ),1 - 3*d ≤ a0 →
         poch (1 - d) t/poch a0 t≤(t:X)+1:=by
       intro a0 t ha0
       induction t with
       | zero=>simp [poch_zero]
       | succ t ih =>
         rw [poch_succ,poch_succ]
         have hstep:(1 - d+(t:X))/(a0+(t:X))≤((t:X)+2)/((t:X)+1):=by
           have h1:0 < a0+(t:X):=by linarith [cast_nonneg (α:=X) t]
           rw [div_le_div_iff₀ h1 (by positivity)]
           have ht:(0:X) ≤ t:=cast_nonneg t
           nlinarith
         calc poch (1 - d) t*(1 - d+(t:X))/(poch a0 t*(a0+(t:X)))
             = (poch (1 - d) t/poch a0 t)*((1 - d+(t:X))/(a0+(t:X))):=by
               simp only [div_eq_mul_inv,mul_inv];ring
           _≤((t:X)+1)*(((t:X)+2)/((t:X)+1)) :=
               mul_le_mul ih hstep (div_nonneg (by linarith [cast_nonneg (α:=X) t])
                 (by linarith [cast_nonneg (α:=X) t])) (by positivity)
           _ = ((t+1:ℕ):X)+1:=by push_cast;field_simp [show (t:X)+1≠0 by positivity];ring
     have hB1:poch (1 - d) (r - 1)/poch (1 - 3*d) (r - 1)≤(n:X)+1 :=
       le_trans (hb_ratio (1 - 3*d) (r - 1) le_rfl) (by
         have:(r - 1:ℕ) ≤ n:=by dsimp [r];omega
         have:((r - 1:ℕ):X) ≤ n:=by exact_mod_cast this
         linarith)
     have hB2:poch (1 - d) m/poch (1 - 3*d+((r - 1:ℕ):X)) m≤2*(n:X)+1 :=
       le_trans (hb_ratio _ m (by linarith [cast_nonneg (α:=X) (r - 1)])) (by
         have:m≤2*n:=by dsimp [m];omega
         have:(m:X)≤2*(n:X):=by exact_mod_cast this
         linarith)
     have hB3:poch (1 - d) m/poch (1 - 3*d+(((r - 1)+m:ℕ):X)) m≤(3/4:X)^n:=by
       have hrm:(r - 1)+m=2*n - 1:=by dsimp [r,m];omega
       rw [hrm]
       have hpow_m:poch (1 - d) m/poch (1 - 3*d+((2*n - 1:ℕ):X)) m≤(3/4:X)^m:=by
         unfold poch
         rw [← prod_div_distrib,show (3/4:X)^m=∏ _j∈range m,(3/4:X) by rw [Finset.prod_const,Finset.card_range]]
         refine prod_le_prod (fun j _=>div_nonneg (by linarith [cast_nonneg (α:=X) j])
           (by linarith [cast_nonneg (α:=X) j,cast_nonneg (α:=X) (2*n - 1)])) (fun j hj=>?_)
         have hjm:j < m:=Finset.mem_range.mp hj
         have h2n1:((2*n - 1:ℕ):X)=2*(n:X) - 1:=by
           rw [Nat.cast_sub (by omega)];push_cast;ring
         rw [h2n1,div_le_iff₀ (by linarith [cast_nonneg (α:=X) j,(show (1:X) ≤ n by exact_mod_cast hn)])]
         have hj_le:(j:X)≤2*(n:X) - 2:=by
           have:j+2≤2*n:=by dsimp [m] at hjm;omega
           have:(j:X)+2≤2*(n:X):=by exact_mod_cast this
           linarith
         have hn1:(1:X) ≤ n:=by exact_mod_cast hn
         linarith
       exact le_trans hpow_m (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [m];omega))
     have hB4:1 ≤ poch (1 - 3*d+(((r - 1)+m)+m:ℕ)) 2:=by
       rw [poch_succ,poch_succ,poch_zero,one_mul]
       have h1:(1:X)≤1 - 3*d+((((r - 1)+m)+m:ℕ):X):=by
         have:1≤((r - 1)+m)+m:=by dsimp [r,m];omega
         have:(1:X)≤((((r - 1)+m)+m:ℕ):X):=by exact_mod_cast this
         linarith
       nlinarith
     have hB1_nn:0 ≤ poch (1 - d) (r - 1)/poch (1 - 3*d) (r - 1) :=
       div_nonneg (poch_pos (by linarith) _).le (poch_pos (by linarith) _).le
     have hB2_nn:0 ≤ poch (1 - d) m/poch (1 - 3*d+((r - 1:ℕ):X)) m :=
       div_nonneg (poch_pos (by linarith) _).le (poch_pos (by linarith [cast_nonneg (α:=X) (r - 1)]) _).le
     have hB3_nn:0 ≤ poch (1 - d) m/poch (1 - 3*d+(((r - 1)+m:ℕ):X)) m :=
       div_nonneg (poch_pos (by linarith) _).le (poch_pos (by linarith [cast_nonneg (α:=X) ((r - 1)+m)]) _).le
     calc poch (1 - d) (r - 1)*poch (1 - d) m^2 /
             (poch (1 - 3*d) (r - 1)*poch (1 - 3*d+((r - 1:ℕ):X)) m *
               poch (1 - 3*d+(((r - 1)+m:ℕ):X)) m *
               poch (1 - 3*d+((((r - 1)+m)+m:ℕ):X)) 2)
         = (poch (1 - d) (r - 1)/poch (1 - 3*d) (r - 1)) *
           (poch (1 - d) m/poch (1 - 3*d+((r - 1:ℕ):X)) m) *
           (poch (1 - d) m/poch (1 - 3*d+(((r - 1)+m:ℕ):X)) m) /
           poch (1 - 3*d+((((r - 1)+m)+m:ℕ):X)) 2:=by
             simp only [div_eq_mul_inv,mul_inv];ring
       _≤(poch (1 - d) (r - 1)/poch (1 - 3*d) (r - 1)) *
           (poch (1 - d) m/poch (1 - 3*d+((r - 1:ℕ):X)) m) *
           (poch (1 - d) m/poch (1 - 3*d+(((r - 1)+m:ℕ):X)) m) :=
           div_le_self (by positivity) hB4
       _≤(((n:X)+1)*(2*(n:X)+1))*(3/4:X)^n :=
           mul_le_mul (mul_le_mul hB1 hB2 hB2_nn (by positivity)) hB3 hB3_nn (by positivity)
       _ = ((n:X)+1)*(2*(n:X)+1)*(3/4:X)^n:=by ring
   have hd_le1:d≤1:=by linarith
   have hcomb1:poch (1 - d) (r - 1) *
       (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
         (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1))) ≤
       4*(((n:X)+1)*(2*(n:X)+1)*(3/4:X)^n):=by
     have hden_pos:0 < poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1) :=
       mul_pos (poch_pos (by linarith) _) (poch_pos (by linarith) _)
     calc poch (1 - d) (r - 1) *
             (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
               (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1)))
         ≤ poch (1 - d) (r - 1) *
             (poch (1 - d) m*poch (1 - d) m^2 /
               (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1))):=by
           refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden_pos.le) (poch_pos (by linarith) _).le
           have:poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m =
               poch (1 - d) m*(poch (1+2*x - d) m*poch (1 - 2*x - d) m):=by ring
           rw [this]
           exact mul_le_mul_of_nonneg_left h2x (poch_pos (by linarith) _).le
       _ = (poch (1 - d) m/poch (1/2 - d) (m+1)) *
             (poch (1 - d) (r - 1)*poch (1 - d) m^2/poch (1 - 3*d) (3*n+k+1)):=by
             simp only [div_eq_mul_inv,mul_inv];ring
       _≤4*(((n:X)+1)*(2*(n:X)+1)*(3/4:X)^n) :=
           mul_le_mul h12 h3blk (by
             have:=poch_pos (by linarith:0 < 1 - d) (r - 1)
             have:=poch_pos (by linarith:0 < 1 - d) m
             have:=poch_pos (by linarith:0 < 1 - 3*d) (3*n+k+1)
             positivity) (by norm_num)
   have hRnn:0 ≤ poch (1 - x - d) n*poch (1+x - d) n /
       (poch (1/2+x - d) n*poch (1/2 - x - d) n):=by
     have:=poch_pos (by linarith:0 < 1 - x - d) n
     have:=poch_pos (by linarith:0 < 1+x - d) n
     have:=poch_pos (by linarith:0 < 1/2+x - d) n
     have:=poch_pos (by linarith:0 < 1/2 - x - d) n
     positivity
   have hmid_nn:0 ≤ poch (1 - d) (r - 1) *
       (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
         (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1))):=by
     have:=poch_pos (by linarith:0 < 1 - d) (r - 1)
     have:=poch_pos (by linarith:0 < 1 - d) m
     have:=poch_pos (by linarith:0 < 1+2*x - d) m
     have:=poch_pos (by linarith:0 < 1 - 2*x - d) m
     have:=poch_pos (by linarith:0 < 1 - 3*d) (3*n+k+1)
     have:=poch_pos (by linarith:0 < 1/2 - d) (m+1)
     positivity
   calc (poch (1 - x - d) n*poch (1+x - d) n/(poch (1/2+x - d) n*poch (1/2 - x - d) n)) *
           (d*poch (1 - d) (r - 1)) *
           (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
             (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1)))
       = d*((poch (1 - x - d) n*poch (1+x - d) n/(poch (1/2+x - d) n*poch (1/2 - x - d) n)) *
           (poch (1 - d) (r - 1) *
             (poch (1 - d) m*poch (1+2*x - d) m*poch (1 - 2*x - d) m /
               (poch (1 - 3*d) (3*n+k+1)*poch (1/2 - d) (m+1))))):=by ring
     _≤1*((16*((n:X)+1)^2)*(4*(((n:X)+1)*(2*(n:X)+1)*(3/4:X)^n))) :=
         mul_le_mul hd_le1 (mul_le_mul hRn hcomb1 hmid_nn (by positivity)) (mul_nonneg hRnn hmid_nn) (by norm_num)
     _≤1000*((n:X)+1)^4*(3/4:X)^n:=by
         have h2n1:2*(n:X)+1≤2*((n:X)+1):=by linarith
         have hpow_nn:0≤((n:X)+1)^3*(3/4:X)^n:=by positivity
         calc 1*((16*((n:X)+1)^2)*(4*(((n:X)+1)*(2*(n:X)+1)*(3/4:X)^n)))
             = 64*(2*(n:X)+1)*(((n:X)+1)^3*(3/4:X)^n):=by ring
           _≤64*(2*((n:X)+1))*(((n:X)+1)^3*(3/4:X)^n) :=
               mul_le_mul_of_nonneg_right (by linarith) hpow_nn
           _≤1000*((n:X)+1)^4*(3/4:X)^n:=by
               have:0≤((n:X)+1)^4*(3/4:X)^n:=by positivity
               linarith
 calc |∑ k∈range n,f_ex9 x d n k/pref_ex9 x d|
     ≤ ∑ k∈range n,|f_ex9 x d n k/pref_ex9 x d|:=Finset.abs_sum_le_sum_abs _ _
   _≤∑ _k∈range n,(1000*((n:X)+1)^4*(3/4:X)^n):=sum_le_sum hterm_le
   _ = (n:X)*(1000*((n:X)+1)^4*(3/4:X)^n):=by simp
   _≤((n:X)+1)*(1000*((n:X)+1)^4*(3/4:X)^n) :=
       mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   _ = 1000*((n:X)+1)^5*(3/4:X)^n:=by ring
def tendsto_one_add_div_rpow_exp (u c:X) :
   Tendsto (fun n:ℕ=>(1+u/(2*(n:X)))^(-(2*(n:X)+c))) atTop (nhds (exp (-u))):=by
 have hlog:Tendsto (fun n:ℕ=>(-(2*(n:X)+c))*log (1+u/(2*(n:X)))) atTop (nhds (-u)):=by
   by_cases hu:u=0
   · subst hu;simp
   · have hder:=(Real.hasDerivAt_log (by norm_num:(1:X)≠0)).tendsto_slope_zero
     have hseq:Tendsto (fun n:ℕ=>u/(2*(n:X))) atTop (nhdsWithin 0 {(0:X)}ᶜ):=by
       rw [tendsto_nhdsWithin_iff]
       refine ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)),?_⟩
       filter_upwards [eventually_ge_atTop 1] with n hn
       simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
       exact div_ne_zero hu (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
     have hcomp:=hder.comp hseq
     simp only [Real.log_one,sub_zero,inv_one,smul_eq_mul,Function.comp_apply] at hcomp
     have h1:Tendsto (fun n:ℕ=>(-(1+c/(2*(n:X))))*u*((u/(2*(n:X)))⁻¹*log (1+u/(2*(n:X)))))
         atTop (nhds ((-(1+0))*u*1)):=by
       refine ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
         (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))).neg.mul_const u).mul hcomp
     simp only [add_zero,neg_mul,one_mul,mul_one] at h1
     refine h1.congr' ?_
     filter_upwards [eventually_ge_atTop 1] with n hn
     have hn0:(n:X)≠0:=Nat.cast_ne_zero.mpr (by omega)
     field_simp [hu,hn0]
 have hexp:=(Real.continuous_exp.tendsto (-u)).comp hlog
 refine hexp.congr' ?_
 filter_upwards [eventually_ge_atTop (Nat.ceil (|u| + 1))] with n hn
 have hn_r : |u| + 1≤(n:X):=le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
 have hpos:0 < 1+u/(2*(n:X)):=by
   have hn_pos:(0:X) < n:=by linarith [abs_nonneg u]
   rw [show 1+u/(2*(n:X))=(2*(n:X)+u)/(2*(n:X)) by field_simp [hn_pos.ne']]
   exact div_pos (by linarith [neg_abs_le u]) (by positivity)
 rw [Function.comp_apply,Real.rpow_def_of_pos hpos,mul_comm (log _)]
def bernoulli_rpow_le {u c:X} (hu:0 ≤ u) (hc:0 ≤ c) {n:ℕ} (hn:1 ≤ n) :
   (1+u/(2*(n:X)))^(-(2*(n:X)+c))≤(1+u/2)^(-2:X):=by
 have hn_pos:(0:X) < n:=by exact_mod_cast hn
 have h1:0 < 1+u/(2*(n:X)):=by positivity
 have h2:0 < 1+u/2:=by positivity
 have hbern:1+u/2≤(1+u/(2*(n:X)))^n:=by
   have hb:=one_add_mul_le_pow (by linarith [show 0 ≤ u/(2*(n:X)) by positivity]:(-2:X) ≤ u/(2*(n:X))) n
   have heq:(n:X)*(u/(2*(n:X)))=u/2:=by field_simp [hn_pos.ne']
   linarith [hb]
 have hsq:(1+u/2)^(2:X)≤(1+u/(2*(n:X)))^(2*(n:X)+c):=by
   calc (1+u/2)^(2:X)=(1+u/2)^(2:ℕ):=Real.rpow_two _
     _≤((1+u/(2*(n:X)))^n)^(2:ℕ):=pow_le_pow_left₀ h2.le hbern 2
     _ = (1+u/(2*(n:X)))^(2*n:ℕ):=by rw [← pow_mul,mul_comm n 2]
     _ = (1+u/(2*(n:X)))^(2*(n:X)):=by rw [← rpow_natCast];congr 1;push_cast;ring
     _≤(1+u/(2*(n:X)))^(2*(n:X)+c) :=
         Real.rpow_le_rpow_of_exponent_le (by linarith [show 0 ≤ u/(2*(n:X)) by positivity]) (by linarith)
 rw [rpow_neg h1.le,rpow_neg h2.le]
 exact inv_anti₀ (rpow_pos_of_pos h2 2) hsq
def integrableOn_rpow_dom {α:X} (hα0:0 < α) (hα1:α < 2) :
   IntegrableOn (fun u:X=>u^(α - 1)*(1+u/2)^(-2:X)) (Ioi 0):=by
 have hcont:ContinuousOn (fun u:X=>u^(α - 1)*(1+u/2)^(-2:X)) (Ioi 0) :=
   (continuousOn_id.rpow_const (fun u hu=>Or.inl (ne_of_gt hu))).mul
     ((continuousOn_const.add (continuousOn_id.div_const 2)).rpow_const
       (fun u hu=>Or.inl (by dsimp;have hu0:0 < u:=hu;exact ne_of_gt (by linarith))))
 refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi,?_⟩
 rw [hasFiniteIntegral_iff_ofReal (by
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
   have hu0:0 < u:=hu;positivity)]
 have hscale :
     (∫⁻ u in Ioi (0:X),ofReal (u^(α - 1)*(1+u/2)^(-2:X))) =
     ofReal (2^α)*∫⁻ w in Ioi (0:X),ofReal (w^(α - 1)*(1+w)^(-(2:X))):=by
   have h1:(∫⁻ u in Ioi (0:X),ofReal (u^(α - 1)*(1+u/2)^(-2:X))) =
       ∫⁻ u,Set.indicator (Ioi (0:X)) (fun u=>ofReal (u^(α - 1)*(1+u/2)^(-2:X))) u :=
     (lintegral_indicator measurableSet_Ioi _).symm
   have hmeas:Measurable (Set.indicator (Ioi (0:X)) (fun u=>ofReal (u^(α - 1)*(1+u/2)^(-2:X)))) :=
     (by fun_prop:Measurable _).indicator measurableSet_Ioi
   have hmeas2:Measurable (fun w:X=>Set.indicator (Ioi (0:X)) (fun u=>ofReal (u^(α - 1)*(1+u/2)^(-2:X))) (2*w)) :=
     hmeas.comp (measurable_const.mul measurable_id)
   rw [h1,lintegral_comp_mul_left_pos (by norm_num:(0:X) < 2) hmeas,
       ← lintegral_const_mul _ hmeas2,
       ← lintegral_const_mul _ (by fun_prop)]
   rw [← lintegral_indicator measurableSet_Ioi]
   congr 1;ext w
   by_cases hw:0 < w
   · have h2w:0 < 2*w:=by linarith
     simp only [indicator_of_mem (show w∈Ioi (0:X) from hw),
       indicator_of_mem (show 2*w∈Ioi (0:X) from h2w)]
     rw [← ofReal_mul (by norm_num),← ofReal_mul (by positivity)]
     congr 1
     rw [mul_rpow (by norm_num:(0:X)≤2) hw.le]
     have h2a:2*(2:X)^(α - 1)=(2:X)^α:=by
       rw [← Real.rpow_one_add' (by norm_num) (by linarith)];congr 1;ring
     have hdiv:2*w/2=w:=by ring
     rw [hdiv];linear_combination (w^(α - 1)*(1+w)^(-2:X))*h2a
   · have h2w:¬ (0 < 2*w):=fun h=>hw (by linarith)
     simp [indicator_of_notMem (show w∉Ioi (0:X) from hw),
       indicator_of_notMem (show 2*w∉Ioi (0:X) from h2w)]
 rw [hscale]
 have hsplit:(∫⁻ w in Ioi (0:X),ofReal (w^(α - 1)*(1+w)^(-2:X))) ≤
     (∫⁻ w in Ioo (0:X) 1,ofReal (w^(α - 1))) +
     (∫⁻ w in Set.Ici (1:X),ofReal (w^(α - 3))):=by
   have hunion:Ioi (0:X)=Ioo 0 1 ∪ Set.Ici 1:=by
     ext w;simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo,Set.mem_Ici]
     exact ⟨fun h=>by by_cases h1:w < 1;exact Or.inl ⟨h,h1⟩;exact Or.inr (not_lt.mp h1),
            fun h=>h.elim (fun h=>h.1) (fun h=>by linarith)⟩
   rw [hunion,lintegral_union measurableSet_Ici (Set.disjoint_left.mpr (fun w h1 h2=>not_le.mpr h1.2 h2))]
   refine add_le_add ?_ ?_
   · refine lintegral_mono_ae ?_
     exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw=>by
       apply ofReal_le_ofReal
       have h1:(1+w)^(-2:X)≤1:=by
         rw [rpow_neg (by linarith [hw.1])]
         exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hw.1]) (by norm_num))
       nlinarith [rpow_nonneg hw.1.le (α - 1)])
   · refine lintegral_mono_ae ?_
     exact (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun w hw=>by
       apply ofReal_le_ofReal
       have hw0:0 < w:=by linarith [Set.mem_Ici.mp hw]
       have h1:(1+w)^(-2:X) ≤ w^(-2:X):=by
         rw [rpow_neg (by linarith),rpow_neg hw0.le]
         exact inv_anti₀ (rpow_pos_of_pos hw0 2) (Real.rpow_le_rpow hw0.le (by linarith) (by norm_num))
       calc w^(α - 1)*(1+w)^(-2:X) ≤ w^(α - 1)*w^(-2:X) :=
             mul_le_mul_of_nonneg_left h1 (rpow_nonneg hw0.le _)
         _ = w^(α - 3):=by rw [← rpow_add hw0];congr 1;ring)
 refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨?_,?_⟩))
 · have hi:IntegrableOn (fun w:X=>w^(α - 1)) (Ioo 0 1) :=
     (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
       (intervalIntegral.intervalIntegrable_rpow' (by linarith))
   rw [← hasFiniteIntegral_iff_ofReal (by
     filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
     have hw0:0 < w:=hw.1;positivity)]
   exact hi.2
 · have hi:IntegrableOn (fun w:X=>w^(α - 3)) (Ioi 1) :=
     integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
   rw [← setLIntegral_congr Ioi_ae_eq_Ici,
       ← hasFiniteIntegral_iff_ofReal (by
         filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
         have hw0:0 < w:=lt_trans zero_lt_one hw;positivity)]
   exact hi.2
def tendsto_J_ex9 {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) :
   Tendsto (fun n:ℕ =>
     ∫ v in Ioi (0:X),
       (∫ u in Ioo (0:X) (4*(n:X)^2/v),
         u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) *
       (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2))))
     atTop (nhds (Gamma d*Gamma (1/2))):=by
 set Cu:X:=∫ u in Ioi (0:X),u^(d - 1)*(1+u/2)^(-2:X)
 have hdom_u:IntegrableOn (fun u:X=>u^(d - 1)*(1+u/2)^(-2:X)) (Ioi 0) :=
   integrableOn_rpow_dom hd0 (by linarith)
 have hdom_v:IntegrableOn (fun v:X=>v^((1/2:X) - 1)*(1+v/2)^(-2:X)) (Ioi 0) :=
   integrableOn_rpow_dom (by norm_num) (by norm_num)
 have hCu_nn:0 ≤ Cu:=setIntegral_nonneg measurableSet_Ioi (fun u hu=>by have hu0:0 < u:=hu;positivity)
 set Iu:ℕ → X → X:=fun n v =>
   ∫ u in Ioo (0:X) (4*(n:X)^2/v),
     u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))
 have hIu_eq_ind:∀ n:ℕ,1 ≤ n → ∀ v:X,0 < v →
     Iu n v=∫ u in Ioi (0:X),
       Set.indicator (Iio (4*(n:X)^2/v))
         (fun u=>u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) u:=by
   intro n _ v _
   dsimp only [Iu]
   rw [setIntegral_indicator measurableSet_Iio,Set.Ioi_inter_Iio]
 have hIu_bound:∀ n:ℕ,1 ≤ n → ∀ v:X,0 < v → 0 ≤ Iu n v∧Iu n v ≤ Cu:=by
   intro n hn v hv
   rw [hIu_eq_ind n hn v hv]
   constructor
   · refine setIntegral_nonneg measurableSet_Ioi (fun u hu=>?_)
     by_cases hmem:u∈Iio (4*(n:X)^2/v)
     · rw [indicator_of_mem hmem]
       have hu0:0 < u:=hu
       have:0 < 1+u/(2*(n:X)):=by positivity
       positivity
     · rw [indicator_of_notMem hmem]
   · have hint_n:IntegrableOn (Set.indicator (Iio (4*(n:X)^2/v))
         (fun u=>u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2)))) (Ioi 0):=by
       refine hdom_u.mono' ?_ ?_
       · have hc:ContinuousOn (fun u:X=>u^(d - 1) *
             (1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioi 0) :=
           (continuousOn_id.rpow_const (fun u hu=>Or.inl (ne_of_gt hu))).mul
             ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
               (fun u hu=>Or.inl (by dsimp;have hu0:0 < u:=hu;have hnn:0 ≤ u/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
         exact (hc.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Iio
       · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
         have hu0:0 < u:=hu
         by_cases hmem:u∈Iio (4*(n:X)^2/v)
         · rw [indicator_of_mem hmem,norm_of_nonneg (by positivity)]
           have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu0.le (by linarith) hn
           rw [show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
           exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu0.le _)
         · rw [indicator_of_notMem hmem,norm_zero];positivity
     refine setIntegral_mono_on hint_n hdom_u measurableSet_Ioi (fun u hu=>?_)
     have hu0:0 < u:=hu
     by_cases hmem:u∈Iio (4*(n:X)^2/v)
     · rw [indicator_of_mem hmem]
       have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu0.le (by linarith) hn
       rw [show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
       exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu0.le _)
     · rw [indicator_of_notMem hmem];positivity
 have hIu_lim:∀ v:X,0 < v → Tendsto (fun n:ℕ=>Iu n v) atTop (nhds (Gamma d)):=by
   intro v hv
   have hlim_ind:Tendsto (fun n:ℕ=>∫ u in Ioi (0:X),
       Set.indicator (Iio (4*(n:X)^2/v))
         (fun u=>u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) u)
       atTop (nhds (∫ u in Ioi (0:X),u^(d - 1)*exp (-u))):=by
     refine tendsto_integral_of_dominated_convergence (fun u=>u^(d - 1)*(1+u/2)^(-2:X))
       ?_ hdom_u ?_ ?_
     · intro n
       have hc:ContinuousOn (fun u:X=>u^(d - 1) *
           (1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioi 0) :=
         (continuousOn_id.rpow_const (fun u hu=>Or.inl (ne_of_gt hu))).mul
           ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
             (fun u hu=>Or.inl (by dsimp;have hu0:0 < u:=hu;have hnn:0 ≤ u/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
       exact (hc.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Iio
     · intro n
       filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
       have hu0:0 < u:=hu
       cases n with
       | zero =>
         have hnot:u∉Iio (4*((0:ℕ):X)^2/v):=by simp [Set.mem_Iio];linarith
         rw [indicator_of_notMem hnot,norm_zero];positivity
       | succ m =>
         by_cases hmem:u∈Iio (4*((m+1:ℕ):X)^2/v)
         · rw [indicator_of_mem hmem,norm_of_nonneg (by positivity)]
           have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu0.le (by linarith) (succ_pos m)
           rw [show -(2*((m+1:ℕ):X)+2*x - d+1/2)=-(2*((m+1:ℕ):X)+(2*x - d+1/2)) by ring]
           exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu0.le _)
         · rw [indicator_of_notMem hmem,norm_zero];positivity
     · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
       have h1:=(tendsto_one_add_div_rpow_exp u (2*x - d+1/2)).const_mul (u^(d - 1))
       refine h1.congr' ?_
       filter_upwards [eventually_ge_atTop (Nat.ceil (u*v+1))] with n hn
       have hn_r:u*v+1≤(n:X):=le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
       have hmem:u∈Iio (4*(n:X)^2/v):=by
         change u < 4*(n:X)^2/v
         rw [lt_div_iff₀ hv]
         have hn1:(1:X) ≤ n:=by linarith [mul_pos (Set.mem_Ioi.mp hu) hv]
         nlinarith
       rw [indicator_of_mem hmem,show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
   have hGd:(∫ u in Ioi (0:X),u^(d - 1)*exp (-u))=Gamma d:=by
     rw [Gamma_eq_integral_pos hd0];refine setIntegral_congr_fun measurableSet_Ioi (fun _ _=>by ring)
   rw [hGd] at hlim_ind
   refine hlim_ind.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with n hn
   exact (hIu_eq_ind n hn v hv).symm
 have houter:Tendsto (fun n:ℕ=>∫ v in Ioi (0:X),
     Iu n v*(v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2))))
     atTop (nhds (∫ v in Ioi (0:X),Gamma d*(v^(-(1/2:X))*exp (-v)))):=by
   refine tendsto_integral_of_dominated_convergence (fun v=>Cu*(v^((1/2:X) - 1)*(1+v/2)^(-2:X)))
     ?_ (hdom_v.const_mul Cu) ?_ ?_
   · intro n
     have hIu_meas:AEStronglyMeasurable (Iu n) (volume.restrict (Ioi 0)):=by
       by_cases hn0:n=0
       · subst hn0
         have hzero:∀ v∈Ioi (0:X),Iu 0 v=0:=fun v _=>by
           dsimp [Iu];simp [Set.Ioo_eq_empty (by norm_num:¬ ((0:X) < 0))]
         exact (aestronglyMeasurable_const).congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;exact (hzero v hv).symm)
       · have hn1:1 ≤ n:=Nat.one_le_iff_ne_zero.mpr hn0
         have hanti:AntitoneOn (Iu n) (Ioi (0:X)):=by
           intro v1 hv1 v2 hv2 h12
           rw [hIu_eq_ind n hn1 v1 hv1,hIu_eq_ind n hn1 v2 hv2]
           have hbound_int:∀ v > 0,IntegrableOn (Set.indicator (Iio (4*(n:X)^2/v))
               (fun u=>u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2)))) (Ioi 0):=by
             intro v hv
             refine hdom_u.mono' ?_ ?_
             · have hc:ContinuousOn (fun u:X=>u^(d - 1) *
                   (1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioi 0) :=
                 (continuousOn_id.rpow_const (fun u hu=>Or.inl (ne_of_gt hu))).mul
                   ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
                     (fun u hu=>Or.inl (by dsimp;have hu0:0 < u:=hu;have hnn:0 ≤ u/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
               exact (hc.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Iio
             · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
               have hu0:0 < u:=hu
               by_cases hmem:u∈Iio (4*(n:X)^2/v)
               · rw [indicator_of_mem hmem,norm_of_nonneg (by positivity)]
                 have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu0.le (by linarith) hn1
                 rw [show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
                 exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu0.le _)
               · rw [indicator_of_notMem hmem,norm_zero];positivity
           refine setIntegral_mono_on (hbound_int v2 hv2) (hbound_int v1 hv1) measurableSet_Ioi (fun u hu=>?_)
           have hle_lim:4*(n:X)^2/v2≤4*(n:X)^2/v1 :=
             div_le_div_of_nonneg_left (by positivity) hv1 h12
           by_cases h2:u∈Iio (4*(n:X)^2/v2)
           · rw [indicator_of_mem h2,indicator_of_mem (show u∈Iio (4*(n:X)^2/v1) from lt_of_lt_of_le h2 hle_lim)]
           · rw [indicator_of_notMem h2]
             by_cases h1:u∈Iio (4*(n:X)^2/v1)
             · rw [indicator_of_mem h1];have hu0:0 < u:=hu;positivity
             · rw [indicator_of_notMem h1]
         exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hanti).aestronglyMeasurable
     have hrest:ContinuousOn (fun v:X=>v^(-(1/2:X)) *
         (1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2))) (Ioi 0) :=
       (continuousOn_id.rpow_const (fun v hv=>Or.inl (ne_of_gt hv))).mul
         ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
           (fun v hv=>Or.inl (by dsimp;have hv0:0 < v:=hv;have hnn:0 ≤ v/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
     exact hIu_meas.mul (hrest.aestronglyMeasurable measurableSet_Ioi)
   · intro n
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
     have hv0:0 < v:=hv
     cases n with
     | zero =>
       have hzero:Iu 0 v=0:=by dsimp [Iu];simp [Set.Ioo_eq_empty (by norm_num:¬ ((0:X) < 0))]
       rw [hzero,zero_mul,norm_zero];positivity
     | succ m =>
       have hIb:=hIu_bound (m+1) (succ_pos m) v hv0
       have hb:=bernoulli_rpow_le (u:=v) (c:=-2*x - 2*d+3/2) hv0.le (by linarith) (succ_pos m)
       rw [norm_of_nonneg (mul_nonneg hIb.1 (by positivity))]
       have hrew1:(1/2:X) - 1=-(1/2:X):=by norm_num
       have hrew2:-(2*((m+1:ℕ):X) - 2*x - 2*d+3/2) =
           -(2*((m+1:ℕ):X)+(-2*x - 2*d+3/2)):=by ring
       rw [hrew1,hrew2]
       exact mul_le_mul hIb.2 (mul_le_mul_of_nonneg_left hb (rpow_nonneg hv0.le _)) (by positivity) hCu_nn
   · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
     have h1:=hIu_lim v hv
     have h2:=(tendsto_one_add_div_rpow_exp v (-2*x - 2*d+3/2)).const_mul (v^(-(1/2:X)))
     have hprod:=h1.mul h2
     refine hprod.congr (fun n=>?_)
     rw [show -(2*(n:X) - 2*x - 2*d+3/2)=-(2*(n:X)+(-2*x - 2*d+3/2)) by ring]
 have hval:(∫ v in Ioi (0:X),Gamma d*(v^(-(1/2:X))*exp (-v))) =
     Gamma d*Gamma (1/2):=by
   rw [integral_const_mul,Gamma_eq_integral_pos (by norm_num:(0:X) < 1/2)]
   congr 1;refine setIntegral_congr_fun measurableSet_Ioi (fun v _=>?_)
   rw [show (1/2:X) - 1=-(1/2:X) by norm_num];ring
 rwa [hval] at houter
def S_tilde_eq_J_ex9 {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2)
   {n:ℕ} (hn:1 ≤ n) :
   (∑' k:ℕ,poch (1 - 2*x - d+2*(n:X)) k*poch (1/2+2*x - d+2*(n:X)) k /
     (poch (1+d) k*poch (2 - 3*d+4*(n:X)) k)) =
   (d*Gamma (2 - 3*d+4*(n:X)) /
     (Gamma (1 - 2*x - d+2*(n:X))*Gamma (1+2*x - 2*d+2*(n:X)))) *
   (2*(n:X))^(-d - 1/2) *
   (∫ v in Ioi (0:X),
     (∫ u in Ioo (0:X) (4*(n:X)^2/v),
       u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) *
     (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2)))):=by
 set α:X:=1 - 2*x - d+2*(n:X)
 set β:X:=1+2*x - 2*d+2*(n:X)
 set γ:X:=1/2+2*x - d+2*(n:X)
 have hn_pos:(0:X) < n:=by exact_mod_cast hn
 have hα:0 < α:=by dsimp [α];linarith
 have hβ:0 < β:=by dsimp [β];linarith
 have hγ:0 < γ:=by dsimp [γ];linarith
 have hαβ:α+β=2 - 3*d+4*(n:X):=by dsimp [α,β];ring
 have hterm_lin:∀ k:ℕ,
     ofReal (poch α k*poch γ k/(poch (1+d) k*poch (α+β) k)) =
     ofReal (d*Gamma (α+β)/(Gamma α*Gamma β)) *
       (∫⁻ w in Ioi (0:X),∫⁻ s in Ioo (0:X) 1,
         ofReal (s^(d - 1)*w^(β - 1)*(1+w)^(-(α+β)) *
           (poch γ k/(k.factorial:X)*((1 - s)/(1+w))^k))):=by
   intro k
   have hIoo:=beta_Ioo_nat hd0 k
   have hIoi:=beta_Ioi_eq (α:=α+(k:X)) (β:=β) (by positivity) hβ
   have hG_rat:poch α k/poch (α+β) k =
       (Gamma (α+β)/(Gamma α*Gamma β)) *
       (Gamma (α+(k:X))*Gamma β/Gamma (α+(k:X)+β)):=by
     have h1:=Gamma_add_nat_eq_poch_mul α k (fun j _=>by positivity)
     have h2:=Gamma_add_nat_eq_poch_mul (α+β) k (fun j _=>by positivity)
     have h3:α+(k:X)+β=(α+β)+(k:X):=by ring
     rw [h3,h1,h2]
     have ha_ne:Gamma α≠0:=(Gamma_pos_of_pos hα).ne'
     have hb_ne:Gamma β≠0:=(Gamma_pos_of_pos hβ).ne'
     have hab_ne:Gamma (α+β)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
     have hp_ne:poch (α+β) k≠0:=poch_ne_zero (by linarith) k
     field_simp [ha_ne,hb_ne,hab_ne,hp_ne]
   have hIoo_lin :
       (∫⁻ s in Ioo (0:X) 1,ofReal ((1 - s)^k*s^(d - 1))) =
       ofReal ((k.factorial:X)/(d*poch (1+d) k)):=by
     rw [← hIoo]
     refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
     · have hbase:IntegrableOn (fun s:X=>s^(d - 1)) (Ioo 0 1) :=
         (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
           (intervalIntegral.intervalIntegrable_rpow' (by linarith))
       refine hbase.mono' (by fun_prop) ?_
       filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
       rw [norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [hs.2]) k) (rpow_nonneg hs.1.le _))]
       have h1:(1 - s)^k≤1:=pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
       nlinarith [rpow_nonneg hs.1.le (d - 1)]
     · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
       exact mul_nonneg (pow_nonneg (by linarith [hs.2]) k) (rpow_nonneg hs.1.le _)
   have hIoi_lin :
       (∫⁻ w in Ioi (0:X),ofReal (w^(β - 1)*(1+w)^(-(α+(k:X)+β)))) =
       ofReal (Gamma (α+(k:X))*Gamma β/Gamma (α+(k:X)+β)):=by
     rw [← hIoi]
     refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
     ·
       have hc:ContinuousOn (fun w:X=>w^(β - 1)*(1+w)^(-(α+(k:X)+β))) (Ioi 0) :=
         (continuousOn_id.rpow_const (fun w hw=>Or.inl (ne_of_gt hw))).mul
           ((continuousOn_const.add continuousOn_id).rpow_const
             (fun w hw=>Or.inl (by dsimp;have hw0:0 < w:=hw;exact ne_of_gt (by linarith))))
       refine ⟨hc.aestronglyMeasurable measurableSet_Ioi,?_⟩
       rw [hasFiniteIntegral_iff_ofReal (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw;have hw0:0 < w:=hw;positivity)]
       have h1:(∫⁻ w in Ioi (0:X),ofReal (w^(β - 1)*(1+w)^(-(α+(k:X)+β)))) ≤
           (∫⁻ w in Ioo (0:X) 1,ofReal 1) +
           (∫⁻ w in Ioi (1:X),ofReal (w^(-2:X))):=by
         have hunion:Ioi (0:X)=Ioo 0 1 ∪ Set.Ici 1:=by
           ext w;simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo,Set.mem_Ici]
           exact ⟨fun h=>by by_cases h1:w < 1;exact Or.inl ⟨h,h1⟩;exact Or.inr (not_lt.mp h1),
                  fun h=>h.elim (fun h=>h.1) (fun h=>by linarith)⟩
         rw [hunion,lintegral_union measurableSet_Ici (Set.disjoint_left.mpr (fun w h1 h2=>not_le.mpr h1.2 h2)),
             ← setLIntegral_congr Ioi_ae_eq_Ici]
         refine add_le_add ?_ ?_
         · refine lintegral_mono_ae ?_
           exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw=>by
             apply ofReal_le_ofReal
             have hA:w^(β - 1)≤1:=Real.rpow_le_one hw.1.le hw.2.le (by dsimp [β];linarith)
             have hB:(1+w)^(-(α+(k:X)+β))≤1:=by
               rw [rpow_neg (by linarith [hw.1])]
               exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hw.1]) (by positivity))
             nlinarith [rpow_nonneg hw.1.le (β - 1)])
         · refine lintegral_mono_ae ?_
           exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw=>by
             have hw1:1 < w:=hw
             have hw0:0 < w:=by linarith
             apply ofReal_le_ofReal
             calc w^(β - 1)*(1+w)^(-(α+(k:X)+β))
                 ≤ w^(β - 1)*w^(-(α+(k:X)+β)):=by
                   refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hw0.le _)
                   rw [rpow_neg (by linarith),rpow_neg hw0.le]
                   exact inv_anti₀ (rpow_pos_of_pos hw0 _) (Real.rpow_le_rpow hw0.le (by linarith) (by positivity))
               _ = w^(-(α+(k:X)+1)):=by rw [← rpow_add hw0];congr 1;ring
               _ ≤ w^(-2:X):=Real.rpow_le_rpow_of_exponent_le hw1.le (by
                   have hn1:(1:X) ≤ n:=by exact_mod_cast hn
                   dsimp [α];linarith [cast_nonneg (α:=X) k]))
       refine lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨by simp,?_⟩)
       have hi:IntegrableOn (fun w:X=>w^(-2:X)) (Ioi 1) :=
         integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
       rw [← hasFiniteIntegral_iff_ofReal (by
         filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
         have hw0:0 < w:=lt_trans zero_lt_one hw;positivity)]
       exact hi.2
     · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw;have hw0:0 < w:=hw;positivity
   have hRHS_eq :
       (∫⁻ w in Ioi (0:X),∫⁻ s in Ioo (0:X) 1,
         ofReal (s^(d - 1)*w^(β - 1)*(1+w)^(-(α+β)) *
           (poch γ k/(k.factorial:X)*((1 - s)/(1+w))^k))) =
       ofReal (poch γ k/(k.factorial:X)) *
         (∫⁻ w in Ioi (0:X),ofReal (w^(β - 1)*(1+w)^(-(α+(k:X)+β)))) *
         (∫⁻ s in Ioo (0:X) 1,ofReal ((1 - s)^k*s^(d - 1))):=by
     rw [mul_assoc,← lintegral_mul_const _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
     refine setLIntegral_congr_fun measurableSet_Ioi (fun w hw=>?_)
     have hw0:0 < w:=hw
     have h1w:0 < 1+w:=by linarith
     rw [← lintegral_const_mul _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
     refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs=>?_)
     rw [← ofReal_mul (by have:=poch_pos hγ k;positivity),
         ← ofReal_mul (by have:=poch_pos hγ k;positivity)]
     congr 1
     rw [div_pow,← rpow_natCast (1+w) k]
     have hpow:(1+w)^(-(α+(k:X)+β))=(1+w)^(-(α+β))/(1+w)^(k:X):=by
       rw [← Real.rpow_sub h1w];congr 1;ring
     rw [hpow];ring
   rw [hRHS_eq,hIoi_lin,hIoo_lin]
   have hnn1:0 ≤ d*Gamma (α+β)/(Gamma α*Gamma β):=by
     have:=Gamma_pos_of_pos hα;have:=Gamma_pos_of_pos hβ
     have:=Gamma_pos_of_pos (by linarith:0 < α+β);positivity
   have hnn2:0 ≤ poch γ k/(k.factorial:X):=by have:=poch_pos hγ k;positivity
   have hnn3:0 ≤ Gamma (α+(k:X))*Gamma β/Gamma (α+(k:X)+β):=by
     have:=Gamma_pos_of_pos (by positivity:0 < α+(k:X))
     have:=Gamma_pos_of_pos hβ
     have:=Gamma_pos_of_pos (by positivity:0 < α+(k:X)+β);positivity
   rw [← ofReal_mul hnn2,← ofReal_mul (mul_nonneg hnn2 hnn3),
       ← ofReal_mul hnn1]
   congr 1
   have hfac:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
   have hp1d:poch (1+d) k≠0:=poch_ne_zero (by positivity) k
   calc poch α k*poch γ k/(poch (1+d) k*poch (α+β) k)
       = (poch α k/poch (α+β) k)*(poch γ k/poch (1+d) k):=by ring
     _ = ((Gamma (α+β)/(Gamma α*Gamma β)) *
           (Gamma (α+(k:X))*Gamma β/Gamma (α+(k:X)+β))) *
           (poch γ k/poch (1+d) k):=by rw [hG_rat]
     _ = d*Gamma (α+β)/(Gamma α*Gamma β) *
           (poch γ k/(k.factorial:X)*(Gamma (α+(k:X))*Gamma β/Gamma (α+(k:X)+β)) *
             ((k.factorial:X)/(d*poch (1+d) k))):=by
           field_simp [hd0.ne',hfac,hp1d]
 have htsum_lin :
     (∑' k:ℕ,ofReal (poch α k*poch γ k/(poch (1+d) k*poch (α+β) k))) =
     ofReal (d*Gamma (α+β)/(Gamma α*Gamma β)) *
       ofReal ((2*(n:X))^(-d - 1/2)) *
       (∫⁻ v in Ioi (0:X),
         (∫⁻ u in Ioo (0:X) (4*(n:X)^2/v),
           ofReal (u^(d - 1)*(1+u/(2*(n:X)))^(-γ))) *
         ofReal (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(α+β - γ)))):=by
   simp_rw [hterm_lin]
   rw [ENNReal.tsum_mul_left,← lintegral_tsum (fun k=>by fun_prop)]
   have hinner_swap:∀ w∈Ioi (0:X),
       (∑' k:ℕ,∫⁻ s in Ioo (0:X) 1,
         ofReal (s^(d - 1)*w^(β - 1)*(1+w)^(-(α+β)) *
           (poch γ k/(k.factorial:X)*((1 - s)/(1+w))^k))) =
       ∫⁻ s in Ioo (0:X) 1,
         ofReal (s^(d - 1)*w^(β - 1)*(1+w)^(-(α+β)) *
           (1 - (1 - s)/(1+w))^(-γ)):=by
     intro w hw
     rw [← lintegral_tsum (fun k=>by fun_prop)]
     refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs=>?_)
     have hw0:0 < w:=hw
     have hz0:0≤(1 - s)/(1+w):=div_nonneg (by linarith [hs.2]) (by linarith)
     have hz1:(1 - s)/(1+w) < 1:=by rw [div_lt_one (by linarith)];linarith [hs.1]
     have hbin:=hasSum_one_sub_rpow_neg hγ hz0 hz1
     have hmul:=hbin.mul_left (s^(d - 1)*w^(β - 1)*(1+w)^(-(α+β)))
     have hnn:∀ k:ℕ,0 ≤ s^(d - 1)*w^(β - 1)*(1+w)^(-(α+β)) *
         (poch γ k/(k.factorial:X)*((1 - s)/(1+w))^k):=fun k=>by
       have hs0:0 < s:=hs.1
       have hp:=poch_pos hγ k
       positivity
     rw [← ofReal_tsum_of_nonneg hnn hmul.summable,hmul.tsum_eq]
   rw [setLIntegral_congr_fun measurableSet_Ioi hinner_swap]
   rw [mul_assoc]
   congr 1
   have hscale_Ioi:∀ c:X,0 < c → ∀ f:X → ENNReal,Measurable f →
       (∫⁻ w in Ioi (0:X),f w)=ofReal c*∫⁻ v in Ioi (0:X),f (c*v):=by
     intro c hc f hf
     rw [← lintegral_indicator measurableSet_Ioi,
         lintegral_comp_mul_left_pos hc (hf.indicator measurableSet_Ioi),
         ← lintegral_indicator measurableSet_Ioi]
     congr 2;ext v
     by_cases hv:0 < v
     · simp [indicator_of_mem (show v∈Ioi (0:X) from hv),
             indicator_of_mem (show c*v∈Ioi (0:X) from mul_pos hc hv)]
     · simp [indicator_of_notMem (show v∉Ioi (0:X) from hv),
             indicator_of_notMem (show c*v∉Ioi (0:X) from fun h=>hv (pos_of_mul_pos_right h hc.le))]
   have hscale_Ioo:∀ c:X,0 < c → ∀ f:X → ENNReal,Measurable f →
       (∫⁻ s in Ioo (0:X) 1,f s)=ofReal c*∫⁻ u in Ioo (0:X) (1/c),f (c*u):=by
     intro c hc f hf
     rw [← lintegral_indicator measurableSet_Ioo,
         lintegral_comp_mul_left_pos hc (hf.indicator measurableSet_Ioo),
         ← lintegral_indicator measurableSet_Ioo]
     congr 2;ext u
     by_cases hu:u∈Ioo (0:X) (1/c)
     · have hcu:c*u∈Ioo (0:X) 1:=by
         refine ⟨mul_pos hc hu.1,?_⟩
         have h2:=hu.2;rw [lt_div_iff₀ hc] at h2;nlinarith
       rw [indicator_of_mem hu,indicator_of_mem hcu]
     · have hcu:c*u∉Ioo (0:X) 1:=fun h=>hu ⟨pos_of_mul_pos_right h.1 hc.le,by
         rw [lt_div_iff₀ hc];nlinarith [h.2]⟩
       rw [indicator_of_notMem hu,indicator_of_notMem hcu]
   rw [hscale_Ioi (1/(2*(n:X))) (by positivity) _ (by fun_prop)]
   rw [← lintegral_const_mul _ (by fun_prop)]
   have hmv:Measurable (fun v:X =>
       (∫⁻ u in Ioo (0:X) (4*(n:X)^2/v),
         ofReal (u^(d - 1)*(1+u/(2*(n:X)))^(-γ))) *
       ofReal (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(α+β - γ)))):=by
     refine Measurable.mul ?_ (by fun_prop)
     have hrew_m:(fun v:X=>∫⁻ u in Ioo (0:X) (4*(n:X)^2/v),
           ofReal (u^(d - 1)*(1+u/(2*(n:X)))^(-γ))) =
         (fun v:X=>∫⁻ u in Ioi (0:X),
           Set.indicator {p:X × X | p.2 < 4*(n:X)^2/p.1}
             (fun p:X × X=>ofReal (p.2^(d - 1)*(1+p.2/(2*(n:X)))^(-γ))) (v,u)):=by
       ext v
       have hset:Ioo (0:X) (4*(n:X)^2/v)=Iio (4*(n:X)^2/v) ∩ Ioi (0:X):=by
         ext u;simp [Set.mem_Ioo,Set.mem_Ioi,Set.mem_Iio,and_comm]
       rw [hset,← Measure.restrict_restrict measurableSet_Iio,← lintegral_indicator measurableSet_Iio]
       refine setLIntegral_congr_fun measurableSet_Ioi (fun u _=>?_)
       by_cases h:u < 4*(n:X)^2/v
       · simp [indicator_of_mem (show u∈Iio _ from h),
               indicator_of_mem (show (v,u)∈{p:X × X | p.2 < 4*(n:X)^2/p.1} from h)]
       · simp [indicator_of_notMem (show u∉Iio _ from h),
               indicator_of_notMem (show (v,u)∉{p:X × X | p.2 < 4*(n:X)^2/p.1} from h)]
     rw [hrew_m]
     refine Measurable.lintegral_prod_right' ?_
     refine (by fun_prop:Measurable _).indicator (measurableSet_lt measurable_snd (by fun_prop))
   rw [← lintegral_const_mul _ hmv]
   refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv=>?_)
   have hv0:0 < v:=hv
   set w:X:=1/(2*(n:X))*v
   have hw0:0 < w:=by dsimp [w];positivity
   have hc_pos:0 < w/(2*(n:X)):=by positivity
   rw [hscale_Ioo (w/(2*(n:X))) hc_pos _ (by fun_prop)]
   have hlim_eq:1/(w/(2*(n:X)))=4*(n:X)^2/v:=by
     dsimp [w];field_simp [hn_pos.ne',hv0.ne'];ring
   rw [hlim_eq,← mul_assoc,← lintegral_const_mul _ (by fun_prop),
       ← lintegral_mul_const _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
   refine setLIntegral_congr_fun measurableSet_Ioo (fun u hu=>?_)
   have hu0:0 < u:=hu.1
   have hcu_lt:w/(2*(n:X))*u < 1:=by
     have:u < 4*(n:X)^2/v:=hu.2
     dsimp [w];rw [lt_div_iff₀ hv0] at this
     have:v*u/(4*(n:X)^2) < 1:=(div_lt_one (by positivity)).mpr (by linarith)
     linarith [show 1/(2*(n:X))*v/(2*(n:X))*u=v*u/(4*(n:X)^2) by ring]
   rw [← ofReal_mul (by positivity),← ofReal_mul (by positivity),
       ← ofReal_mul (by positivity),← ofReal_mul (by positivity)]
   congr 1
   have hw_eq:w=v/(2*(n:X)):=by dsimp [w];ring
   have h1w:0 < 1+v/(2*(n:X)):=by positivity
   have h1u:0 < 1+u/(2*(n:X)):=by positivity
   have h1z:1 - (1 - w/(2*(n:X))*u)/(1+w) =
       (v/(2*(n:X)))*(1+u/(2*(n:X)))/(1+v/(2*(n:X))):=by
     rw [hw_eq];field_simp [hn_pos.ne',h1w.ne'];ring
   rw [h1z,hw_eq]
   have hs_eq:v/(2*(n:X))/(2*(n:X))*u=(v/(2*(n:X))^2)*u:=by ring
   rw [hs_eq,
       mul_rpow (by positivity) hu0.le,
       div_rpow hv0.le (by positivity),
       div_rpow hv0.le (by positivity),
       div_rpow (mul_nonneg (by positivity) h1u.le) h1w.le,
       mul_rpow (by positivity) h1u.le,
       div_rpow hv0.le (by positivity)]
   have h2n_pos:0 < 2*(n:X):=by positivity
   have h2n_sq:((2*(n:X))^2)^(d - 1)=(2*(n:X))^(2*(d - 1)):=by
     rw [← rpow_natCast (2*(n:X)) 2,← rpow_mul h2n_pos.le];push_cast;ring_nf
   rw [h2n_sq]
   have h2n_comb :
       (1/(2*(n:X)))*(v/(2*(n:X))/(2*(n:X))) *
         ((2*(n:X))^(2*(d - 1)))⁻¹*((2*(n:X))^(β - 1))⁻¹*((2*(n:X))^(-γ))⁻¹ =
       v*(2*(n:X))^(-d - 1/2)*((2*(n:X))^(-(β - 1+d - γ+1/2))):=by
     have hpow2:(1/(2*(n:X)))*(1/(2*(n:X))^2) *
         ((2*(n:X))^(2*(d - 1)))⁻¹*((2*(n:X))^(β - 1))⁻¹*((2*(n:X))^(-γ))⁻¹ =
         (2*(n:X))^(-d - 1/2):=by
       rw [one_div,one_div,← Real.rpow_neg_one,← rpow_natCast (2*(n:X)) 2,
           ← rpow_neg h2n_pos.le,← rpow_neg h2n_pos.le,← rpow_neg h2n_pos.le,
           ← rpow_neg h2n_pos.le,← rpow_add h2n_pos,← rpow_add h2n_pos,
           ← rpow_add h2n_pos,← rpow_add h2n_pos]
       congr 1;dsimp [β,γ];push_cast;ring
     have hzero_exp:-(β - 1+d - γ+1/2)=0:=by dsimp [β,γ];ring
     rw [hzero_exp,Real.rpow_zero,mul_one,← hpow2];ring
   have hv_comb:v*v^(d - 1)*v^(β - 1)*v^(-γ)=v^(-(1/2:X)):=by
     calc v*v^(d - 1)*v^(β - 1)*v^(-γ)
         = v^(1:X)*v^(d - 1)*v^(β - 1)*v^(-γ):=by rw [rpow_one]
       _ = v^((1:X)+(d - 1)+(β - 1)+-γ):=by
           rw [← rpow_add hv0,← rpow_add hv0,← rpow_add hv0]
       _ = v^(-(1/2:X)):=by congr 1;dsimp [β,γ];ring
   have h1w_comb:(1+v/(2*(n:X)))^(-(α+β))/(1+v/(2*(n:X)))^(-γ) =
       (1+v/(2*(n:X)))^(-(α+β - γ)):=by
     rw [← Real.rpow_sub h1w];congr 1;ring
   have hpow2:(1/(2*(n:X)))*(1/(2*(n:X))^2) *
       ((2*(n:X))^(2*(d - 1)))⁻¹*((2*(n:X))^(β - 1))⁻¹*((2*(n:X))^(-γ))⁻¹ =
       (2*(n:X))^(-d - 1/2):=by
     rw [one_div,one_div,← Real.rpow_neg_one,← rpow_natCast (2*(n:X)) 2,
         ← rpow_neg h2n_pos.le,← rpow_neg h2n_pos.le,← rpow_neg h2n_pos.le,
         ← rpow_neg h2n_pos.le,← rpow_add h2n_pos,← rpow_add h2n_pos,
         ← rpow_add h2n_pos,← rpow_add h2n_pos]
     congr 1;dsimp [β,γ];push_cast;ring
   calc 1/(2*(n:X))*(v/(2*(n:X))/(2*(n:X))) *
           (v^(d - 1)/(2*(n:X))^(2*(d - 1))*u^(d - 1) *
             (v^(β - 1)/(2*(n:X))^(β - 1))*(1+v/(2*(n:X)))^(-(α+β)) *
             (v^(-γ)/(2*(n:X))^(-γ)*(1+u/(2*(n:X)))^(-γ) /
               (1+v/(2*(n:X)))^(-γ)))
       = ((1/(2*(n:X)))*(1/(2*(n:X))^2) *
           ((2*(n:X))^(2*(d - 1)))⁻¹*((2*(n:X))^(β - 1))⁻¹*((2*(n:X))^(-γ))⁻¹) *
         (v*v^(d - 1)*v^(β - 1)*v^(-γ)) *
         ((1+v/(2*(n:X)))^(-(α+β))/(1+v/(2*(n:X)))^(-γ)) *
         (u^(d - 1)*(1+u/(2*(n:X)))^(-γ)):=by ring
     _ = (2*(n:X))^(-d - 1/2) *
         (u^(d - 1)*(1+u/(2*(n:X)))^(-γ) *
           (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(α+β - γ)))):=by
         rw [hpow2,hv_comb,h1w_comb];ring
 have hRHS_lin :
     (∫⁻ v in Ioi (0:X),
       (∫⁻ u in Ioo (0:X) (4*(n:X)^2/v),
         ofReal (u^(d - 1)*(1+u/(2*(n:X)))^(-γ))) *
       ofReal (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(α+β - γ)))) =
     ofReal (∫ v in Ioi (0:X),
       (∫ u in Ioo (0:X) (4*(n:X)^2/v),
         u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) *
       (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2)))):=by
   have hγ_eq:-γ=-(2*(n:X)+2*x - d+1/2):=by dsimp [γ];ring
   have hαβγ_eq:-(α+β - γ)=-(2*(n:X) - 2*x - 2*d+3/2):=by dsimp [α,β,γ];ring
   simp_rw [hγ_eq,hαβγ_eq]
   have hdom_u:IntegrableOn (fun u:X=>u^(d - 1)*(1+u/2)^(-2:X)) (Ioi 0) :=
     integrableOn_rpow_dom hd0 (by linarith)
   have hdom_v:IntegrableOn (fun v:X=>v^((1/2:X) - 1)*(1+v/2)^(-2:X)) (Ioi 0) :=
     integrableOn_rpow_dom (by norm_num) (by norm_num)
   have hinner_eq:∀ v∈Ioi (0:X),
       (∫⁻ u in Ioo (0:X) (4*(n:X)^2/v),
         ofReal (u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2)))) =
       ofReal (∫ u in Ioo (0:X) (4*(n:X)^2/v),
         u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))):=by
     intro v hv
     refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
     · refine (hdom_u.mono_set (fun u hu=>hu.1)).mono' ?_ ?_
       · have hc:ContinuousOn (fun u:X=>u^(d - 1) *
             (1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioo 0 (4*(n:X)^2/v)) :=
           (continuousOn_id.rpow_const (fun u hu=>Or.inl (ne_of_gt hu.1))).mul
             ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
               (fun u hu=>Or.inl (by dsimp;have hu0:0 < u:=hu.1;have hnn:0 ≤ u/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
         exact hc.aestronglyMeasurable measurableSet_Ioo
       · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
         rw [norm_of_nonneg (by have:=hu.1;positivity)]
         have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu.1.le (by linarith) hn
         rw [show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
         exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu.1.le _)
     · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu;have:=hu.1;positivity
   have hstep1 :
       (∫⁻ v in Ioi (0:X),
         (∫⁻ u in Ioo (0:X) (4*(n:X)^2/v),
           ofReal (u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2)))) *
         ofReal (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2)))) =
       ∫⁻ v in Ioi (0:X),
         ofReal ((∫ u in Ioo (0:X) (4*(n:X)^2/v),
           u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) *
           (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2)))):=by
     refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv=>?_)
     rw [hinner_eq v hv,← ofReal_mul (setIntegral_nonneg measurableSet_Ioo (fun u hu=>by have:=hu.1;positivity))]
   rw [hstep1]
   refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
   · set Cu:X:=∫ u in Ioi (0:X),u^(d - 1)*(1+u/2)^(-2:X)
     refine (hdom_v.const_mul Cu).mono' ?_ ?_
     · have hanti:AntitoneOn (fun v=>∫ u in Ioo (0:X) (4*(n:X)^2/v),
           u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioi 0) :=
         fun v1 hv1 v2 hv2 h12=>by
           refine setIntegral_mono_set ?_ ?_ ?_
           · refine (hdom_u.mono_set (fun u hu=>hu.1)).mono' ?_ ?_
             · have hc:ContinuousOn (fun u:X=>u^(d - 1) *
                   (1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioo 0 (4*(n:X)^2/v1)) :=
                 (continuousOn_id.rpow_const (fun u hu=>Or.inl (ne_of_gt hu.1))).mul
                   ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
                     (fun u hu=>Or.inl (by dsimp;have hu0:0 < u:=hu.1;have hnn:0 ≤ u/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
               exact hc.aestronglyMeasurable measurableSet_Ioo
             · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
               rw [norm_of_nonneg (by have:=hu.1;positivity)]
               have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu.1.le (by linarith) hn
               rw [show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
               exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu.1.le _)
           · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu;have:=hu.1;positivity
           · exact Eventually.of_forall (fun u hu=>⟨hu.1,lt_of_lt_of_le hu.2 (div_le_div_of_nonneg_left (by positivity) hv1 h12)⟩)
       have hrest:ContinuousOn (fun v:X=>v^(-(1/2:X)) *
           (1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2))) (Ioi 0) :=
         (continuousOn_id.rpow_const (fun v hv=>Or.inl (ne_of_gt hv))).mul
           ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
             (fun v hv=>Or.inl (by dsimp;have hv0:0 < v:=hv;have hnn:0 ≤ v/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
       exact ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hanti).aestronglyMeasurable).mul (hrest.aestronglyMeasurable measurableSet_Ioi)
     · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
       have hv0:0 < v:=hv
       have hIu_nn:0≤∫ u in Ioo (0:X) (4*(n:X)^2/v),
           u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2)) :=
         setIntegral_nonneg measurableSet_Ioo (fun u hu=>by have:=hu.1;positivity)
       have hIu_le:(∫ u in Ioo (0:X) (4*(n:X)^2/v),
           u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) ≤ Cu:=by
         have hint1:IntegrableOn (fun u:X=>u^(d - 1) *
             (1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioo 0 (4*(n:X)^2/v)):=by
           refine (hdom_u.mono_set (fun u hu=>hu.1)).mono' ?_ ?_
           · have hc:ContinuousOn (fun u:X=>u^(d - 1) *
                 (1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) (Ioo 0 (4*(n:X)^2/v)) :=
               (continuousOn_id.rpow_const (fun u hu=>Or.inl (ne_of_gt hu.1))).mul
                 ((continuousOn_const.add (continuousOn_id.div_const _)).rpow_const
                   (fun u hu=>Or.inl (by dsimp;have hu0:0 < u:=hu.1;have hnn:0 ≤ u/(2*(n:X)):=(by positivity);exact ne_of_gt (by linarith))))
             exact hc.aestronglyMeasurable measurableSet_Ioo
           · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
             rw [norm_of_nonneg (by have:=hu.1;positivity)]
             have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu.1.le (by linarith) hn
             rw [show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
             exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu.1.le _)
         calc (∫ u in Ioo (0:X) (4*(n:X)^2/v),
                 u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2)))
             ≤ ∫ u in Ioo (0:X) (4*(n:X)^2/v),u^(d - 1)*(1+u/2)^(-2:X) :=
               setIntegral_mono_on hint1 (hdom_u.mono_set (fun u hu=>hu.1)) measurableSet_Ioo (fun u hu=>by
                 have hb:=bernoulli_rpow_le (u:=u) (c:=2*x - d+1/2) hu.1.le (by linarith) hn
                 rw [show -(2*(n:X)+2*x - d+1/2)=-(2*(n:X)+(2*x - d+1/2)) by ring]
                 exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hu.1.le _))
           _ ≤ Cu:=setIntegral_mono_set hdom_u
               (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu;have hu0:0 < u:=hu;positivity)
               (Eventually.of_forall (fun u hu=>hu.1))
       rw [norm_of_nonneg (mul_nonneg hIu_nn (by positivity))]
       have hb:=bernoulli_rpow_le (u:=v) (c:=-2*x - 2*d+3/2) hv0.le (by linarith) hn
       rw [show (1/2:X) - 1=-(1/2:X) by norm_num,
           show -(2*(n:X) - 2*x - 2*d+3/2)=-(2*(n:X)+(-2*x - 2*d+3/2)) by ring]
       exact mul_le_mul hIu_le (mul_le_mul_of_nonneg_left hb (rpow_nonneg hv0.le _))
         (by positivity) (setIntegral_nonneg measurableSet_Ioi (fun u hu=>by have hu0:0 < u:=hu;positivity))
   · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
     have hv0:0 < v:=hv
     exact mul_nonneg (setIntegral_nonneg measurableSet_Ioo (fun u hu=>by have hu0:0 < u:=hu.1;positivity)) (by positivity)
 rw [hRHS_lin] at htsum_lin
 have hnn_term:∀ k:ℕ,0 ≤ poch α k*poch γ k/(poch (1+d) k*poch (α+β) k):=fun k=>by
   have:=poch_pos hα k;have:=poch_pos hγ k
   have:=poch_pos (by positivity:0 < 1+d) k;have:=poch_pos (by linarith:0 < α+β) k
   positivity
 have hnn_pref:0 ≤ d*Gamma (α+β)/(Gamma α*Gamma β):=by
   have:=Gamma_pos_of_pos hα;have:=Gamma_pos_of_pos hβ
   have:=Gamma_pos_of_pos (by linarith:0 < α+β);positivity
 have hnn_J:0≤∫ v in Ioi (0:X),
     (∫ u in Ioo (0:X) (4*(n:X)^2/v),
       u^(d - 1)*(1+u/(2*(n:X)))^(-(2*(n:X)+2*x - d+1/2))) *
     (v^(-(1/2:X))*(1+v/(2*(n:X)))^(-(2*(n:X) - 2*x - 2*d+3/2))) :=
   setIntegral_nonneg measurableSet_Ioi (fun v hv =>
     mul_nonneg (setIntegral_nonneg measurableSet_Ioo (fun u hu=>by have hu0:0 < u:=hu.1;positivity))
       (by have hv0:0 < v:=hv;positivity))
 rw [← ofReal_mul hnn_pref,← ofReal_mul (mul_nonneg hnn_pref (by positivity))] at htsum_lin
 have hsum_fin:(∑' k:ℕ,ofReal (poch α k*poch γ k/(poch (1+d) k*poch (α+β) k)))≠⊤:=by
   rw [htsum_lin];exact ENNReal.ofReal_ne_top
 have hsumm:Summable (fun k:ℕ=>poch α k*poch γ k/(poch (1+d) k*poch (α+β) k)) :=
   (ENNReal.summable_toReal hsum_fin).congr (fun k=>ENNReal.toReal_ofReal (hnn_term k))
 rw [← ofReal_tsum_of_nonneg hnn_term hsumm] at htsum_lin
 have htsum_nn:0≤∑' k:ℕ,poch α k*poch γ k/(poch (1+d) k*poch (α+β) k) :=
   tsum_nonneg hnn_term
 have heq:=(ENNReal.ofReal_eq_ofReal_iff htsum_nn (mul_nonneg (mul_nonneg hnn_pref (by positivity)) hnn_J)).mp htsum_lin
 rw [hαβ] at heq
 exact heq
set_option maxHeartbeats 600000 in
def lim_ex9 {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) :
   Tendsto (fun n:ℕ=>(∑' k:ℕ,f_ex9 x d n k)/pref_ex9 x d) atTop (nhds (C_closed x d)):=by
 have hsplit:∀ n:ℕ,
     (∑' k:ℕ,f_ex9 x d n k)/pref_ex9 x d =
     (∑ k∈range n,f_ex9 x d n k/pref_ex9 x d) +
     (∑' j:ℕ,f_ex9 x d n (n+j)/pref_ex9 x d):=by
   intro n
   rw [← tsum_div_const]
   have hs:Summable (fun k:ℕ=>f_ex9 x d n k/pref_ex9 x d) :=
     ((summable_norm_f_ex9 hx0 hx1 hd0 hd1 n).of_norm).div_const _
   rw [← hs.sum_add_tsum_nat_add n]
   congr 1;refine tsum_congr (fun j=>by rw [add_comm])
 set ext_n:ℕ → X:=fun n =>
   (poch (1 - x - d) n*poch (1+x - d) n/(poch (1/2+x - d) n*poch (1/2 - x - d) n)) *
   (poch (1+2*x - d) (2*n)*poch (1 - 2*x - d) (2*n)*poch (1 - d) (2*n) /
     (poch (1 - 3*d) (4*n+1)*poch (1/2 - d) (2*n+1)))
 have htail_term:∀ n j:ℕ,
     f_ex9 x d n (n+j)/pref_ex9 x d =
     ext_n n *
       (poch (1 - d+2*(n:X)) j*poch (1+2*x - d+2*(n:X)) j /
         (poch (3/2 - d+2*(n:X)) j*poch (1/2+2*x - d+2*(n:X)) j)) *
       (poch (1 - 2*x - d+2*(n:X)) j*poch (1/2+2*x - d+2*(n:X)) j /
         (poch (1+d) j*poch (2 - 3*d+4*(n:X)) j)):=by
   intro n j
   have hs1:=Gamma_sub_nat_mul_poch (-x+d+1/2) n (fun i _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < -x+d+1/2) (by linarith:-x+d+1/2 < 1) (i+1)
     push_cast at this;linarith)
   have hs2:=Gamma_sub_nat_mul_poch (x+d+1/2) n (fun i _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d+1/2) (by linarith:x+d+1/2 < 1) (i+1)
     push_cast at this;linarith)
   have hs3:=Gamma_sub_nat_mul_poch (x+d) n (fun i _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < x+d) (by linarith:x+d < 1) (i+1)
     push_cast at this;linarith)
   have hs4:=Gamma_sub_nat_mul_poch (-x+d) n (fun i _=>by
     have:=sub_nat_ne_zero_of_Ioo (by linarith:0 < 1 - x+d) (by linarith:1 - x+d < 1) (i+2)
     push_cast at this;linarith)
   rw [show 1 - (-x+d+1/2)=1/2+x - d by ring] at hs1
   rw [show 1 - (x+d+1/2)=1/2 - x - d by ring] at hs2
   rw [show 1 - (x+d)=1 - x - d by ring] at hs3
   rw [show 1 - (-x+d)=1+x - d by ring] at hs4
   have hp1:Gamma (-x+d - (n:X)+1/2) =
       Gamma (-x+d+1/2)/((-1:X)^n*poch (1/2+x - d) n):=by
     rw [show -x+d - (n:X)+1/2=-x+d+1/2 - (n:X) by ring,hs1,
         mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
   have hp2:Gamma (x+d - (n:X)+1/2) =
       Gamma (x+d+1/2)/((-1:X)^n*poch (1/2 - x - d) n):=by
     rw [show x+d - (n:X)+1/2=x+d+1/2 - (n:X) by ring,hs2,
         mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
   have hp3:Gamma (x+d - (n:X)) =
       Gamma (x+d)/((-1:X)^n*poch (1 - x - d) n):=by
     rw [hs3,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
   have hp4:Gamma (-x+d - (n:X)) =
       Gamma (-x+d)/((-1:X)^n*poch (1+x - d) n):=by
     rw [hs4,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n (by norm_num)) (poch_ne_zero (by linarith) n))]
   have hGa:Gamma (-d+((n+j:ℕ):X)+(n:X)+1) =
       poch (1 - d) (2*n)*poch (1 - d+2*(n:X)) j*Gamma (1 - d):=by
     have:-d+((n+j:ℕ):X)+(n:X)+1=(1 - d)+((2*n+j:ℕ):X):=by push_cast;ring
     rw [this,Gamma_add_nat_eq_poch_mul (1 - d) (2*n+j) (fun i _=>by linarith [cast_nonneg (α:=X) i]),
         poch_add]
     push_cast;ring
   have hGb:Gamma (2*x - d+((n+j:ℕ):X)+(n:X)+1) =
       poch (1+2*x - d) (2*n)*poch (1+2*x - d+2*(n:X)) j*Gamma (1+2*x - d):=by
     have:2*x - d+((n+j:ℕ):X)+(n:X)+1=(1+2*x - d)+((2*n+j:ℕ):X):=by push_cast;ring
     rw [this,Gamma_add_nat_eq_poch_mul (1+2*x - d) (2*n+j) (fun i _=>by linarith [cast_nonneg (α:=X) i]),
         poch_add]
     push_cast;ring
   have hGc:Gamma (-2*x - d+((n+j:ℕ):X)+(n:X)+1) =
       poch (1 - 2*x - d) (2*n)*poch (1 - 2*x - d+2*(n:X)) j*Gamma (1 - 2*x - d):=by
     have:-2*x - d+((n+j:ℕ):X)+(n:X)+1=(1 - 2*x - d)+((2*n+j:ℕ):X):=by push_cast;ring
     rw [this,Gamma_add_nat_eq_poch_mul (1 - 2*x - d) (2*n+j) (fun i _=>by linarith [cast_nonneg (α:=X) i]),
         poch_add]
     push_cast;ring
   have hGd1:Gamma (d+((n+j:ℕ):X) - (n:X)+1)=poch (1+d) j*Gamma (1+d):=by
     have:d+((n+j:ℕ):X) - (n:X)+1=(1+d)+(j:X):=by push_cast;ring
     rw [this];exact Gamma_add_nat_eq_poch_mul (1+d) j (fun i _=>by linarith [cast_nonneg (α:=X) i])
   have hGd2:Gamma (-3*d+((n+j:ℕ):X)+3*(n:X)+2) =
       poch (1 - 3*d) (4*n+1)*poch (2 - 3*d+4*(n:X)) j*Gamma (1 - 3*d):=by
     have:-3*d+((n+j:ℕ):X)+3*(n:X)+2=(1 - 3*d)+(((4*n+1)+j:ℕ):X):=by push_cast;ring
     rw [this,Gamma_add_nat_eq_poch_mul (1 - 3*d) ((4*n+1)+j) (fun i _=>by linarith [cast_nonneg (α:=X) i]),
         poch_add]
     have:1 - 3*d+((4*n+1:ℕ):X)=2 - 3*d+4*(n:X):=by push_cast;ring
     rw [this]
   have hGd3:Gamma (-d+((n+j:ℕ):X)+(n:X)+3/2) =
       poch (1/2 - d) (2*n+1)*poch (3/2 - d+2*(n:X)) j*Gamma (1/2 - d):=by
     have:-d+((n+j:ℕ):X)+(n:X)+3/2=(1/2 - d)+(((2*n+1)+j:ℕ):X):=by push_cast;ring
     rw [this,Gamma_add_nat_eq_poch_mul (1/2 - d) ((2*n+1)+j) (fun i _=>by linarith [cast_nonneg (α:=X) i]),
         poch_add]
     have:1/2 - d+((2*n+1:ℕ):X)=3/2 - d+2*(n:X):=by push_cast;ring
     rw [this]
   unfold f_ex9 pref_ex9
   dsimp only [ext_n]
   rw [hp1,hp2,hp3,hp4,hGa,hGb,hGc,hGd1,hGd2,hGd3]
   have hG1:Gamma (-x+d+1/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG2:Gamma (x+d+1/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG3:Gamma (1 - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG4:Gamma (1+2*x - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG5:Gamma (1 - 2*x - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG6:Gamma (x+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG7:Gamma (-x+d)≠0:=by
     refine Gamma_ne_zero_of_not_int (fun i=>?_)
     cases i with
     | zero=>simp;linarith
     | succ i =>
       have:(1:X)≤((i+1:ℕ):X):=by exact_mod_cast succ_pos i
       linarith
   have hG8:Gamma (1+d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG9:Gamma (1 - 3*d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hG10:Gamma (1/2 - d)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
   have hpow_ne:(-1:X)^n≠0:=pow_ne_zero n (by norm_num)
   have hne_g:poch (1/2+2*x - d+2*(n:X)) j≠0 :=
     poch_ne_zero (by linarith [cast_nonneg (α:=X) n]) j
   have hp1':poch (1/2+x - d) n≠0:=poch_ne_zero (by linarith) n
   have hp2':poch (1/2 - x - d) n≠0:=poch_ne_zero (by linarith) n
   have hp3':poch (1 - x - d) n≠0:=poch_ne_zero (by linarith) n
   have hp4':poch (1+x - d) n≠0:=poch_ne_zero (by linarith) n
   have hp5':poch (1 - 3*d) (4*n+1)≠0:=poch_ne_zero (by linarith) (4*n+1)
   have hp6':poch (1/2 - d) (2*n+1)≠0:=poch_ne_zero (by linarith) (2*n+1)
   have hp7':poch (1+d) j≠0:=poch_ne_zero (by linarith) j
   have hp8':poch (2 - 3*d+4*(n:X)) j≠0:=poch_ne_zero (by linarith [cast_nonneg (α:=X) n]) j
   have hp9':poch (3/2 - d+2*(n:X)) j≠0:=poch_ne_zero (by linarith [cast_nonneg (α:=X) n]) j
   have haux:∀ (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 sn q1 q2 q3 q4 q5 q6 q7 q8 q9 a1 a2 a3 a4 a5 a6 a7:X),
       g1≠0 → g2≠0 → g3≠0 → g4≠0 → g5≠0 → g6≠0 → g7≠0 → g8≠0 → g9≠0 → g10≠0 →
       sn≠0 → q1≠0 → q2≠0 → q3≠0 → q4≠0 → q5≠0 → q6≠0 → q7≠0 → q8≠0 → q9≠0 → a7≠0 →
       (g1/(sn*q1)*(g2/(sn*q2))*(a1*a2*g3)*(a3*a4*g4)*(a5*a6*g5) /
         (g6/(sn*q3)*(g7/(sn*q4))*(q7*g8)*(q5*q8*g9)*(q6*q9*g10))) /
       (g1*g2*g3*g4*g5/(g6*g7*g8*g9*g10)) =
       q3*q4/(q1*q2)*(a3*a5*a1/(q5*q6)) *
         (a2*a4/(q9*a7))*(a6*a7/(q7*q8)):=by
     intro g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 sn q1 q2 q3 q4 q5 q6 q7 q8 q9 a1 a2 a3 a4 a5 a6 a7
       h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsn hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 ha7
     field_simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,hsn,hq1,hq2,hq3,hq4,hq5,hq6,hq7,hq8,hq9,ha7]
   exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     hG1 hG2 hG3 hG4 hG5 hG6 hG7 hG8 hG9 hG10 hpow_ne hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hne_g
 set S_tilde:ℕ → X:=fun n =>
   ∑' j:ℕ,poch (1 - 2*x - d+2*(n:X)) j*poch (1/2+2*x - d+2*(n:X)) j /
     (poch (1+d) j*poch (2 - 3*d+4*(n:X)) j)
 have hS_tilde_lim:Tendsto (fun n:ℕ=>ext_n n*S_tilde n) atTop (nhds (C_closed x d)):=by
   have hw1:=tendsto_Gamma_add_div_Gamma_add (1 - x - d) (1/2 - x - d)
   have hw2:=tendsto_Gamma_add_div_Gamma_add (1+x - d) (1/2+x - d)
   have h2n_top:Tendsto (fun n:ℕ=>2*n) atTop atTop :=
     Filter.tendsto_atTop_atTop.mpr (fun b=>⟨b,fun n hn=>by omega⟩)
   have hw3':=(tendsto_Gamma_add_div_Gamma_add (1+2*x - d) (1+2*x - 2*d)).comp h2n_top
   have hw4':=(tendsto_Gamma_add_div_Gamma_add (1 - d) (3/2 - d)).comp h2n_top
   have hmid:Tendsto (fun n:ℕ =>
       (Gamma ((n:X)+(1 - x - d))/Gamma ((n:X)+(1/2 - x - d))) *
       (Gamma ((n:X)+(1+x - d))/Gamma ((n:X)+(1/2+x - d))) *
       (Gamma (2*(n:X)+(1+2*x - d))/Gamma (2*(n:X)+(1+2*x - 2*d))) *
       (Gamma (2*(n:X)+(1 - d))/Gamma (2*(n:X)+(3/2 - d))) *
       (2*(n:X))^(-d - 1/2)) atTop (nhds (1/2)):=by
     have hprod:=(((hw1.mul hw2).mul hw3').mul hw4').const_mul (1/2:X)
     simp only [mul_one] at hprod
     refine hprod.congr' ?_
     filter_upwards [eventually_ge_atTop 1] with n hn
     have hn_pos:(0:X) < n:=by exact_mod_cast hn
     have h2n_pos:0 < 2*(n:X):=by positivity
     simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
     have he1:(1 - x - d) - (1/2 - x - d)=1/2:=by ring
     have he2:(1+x - d) - (1/2+x - d)=1/2:=by ring
     have he3:(1+2*x - d) - (1+2*x - 2*d)=d:=by ring
     have he4:(1 - d) - (3/2 - d)=-(1/2:X):=by ring
     rw [he1,he2,he3,he4]
     have hpow_canc:(1/2:X)*(((n:X)^(1/2:X))⁻¹*((n:X)^(1/2:X))⁻¹ *
         ((2*(n:X))^d)⁻¹*((2*(n:X))^(-(1/2:X)))⁻¹)=(2*(n:X))^(-d - 1/2):=by
       have hnn:((n:X)^(1/2:X))*((n:X)^(1/2:X))=(n:X):=by
         rw [← rpow_add hn_pos];norm_num
       have hinv1:((n:X)^(1/2:X))⁻¹*((n:X)^(1/2:X))⁻¹=(n:X)⁻¹:=by
         rw [← mul_inv,hnn]
       have hinv2:(1/2:X)*(n:X)⁻¹=(2*(n:X))^(-1:X):=by
         rw [Real.rpow_neg_one,one_div,← mul_inv,mul_comm]
       rw [hinv1,← mul_assoc,← mul_assoc,hinv2,← rpow_neg h2n_pos.le,← rpow_neg h2n_pos.le,
           ← rpow_add h2n_pos,← rpow_add h2n_pos]
       congr 1;ring
     have hg1:Gamma ((n:X)+(1/2 - x - d))≠0:=(Gamma_pos_of_pos (by linarith)).ne'
     have hg2:Gamma ((n:X)+(1/2+x - d))≠0:=(Gamma_pos_of_pos (by linarith)).ne'
     have hg3:Gamma (2*(n:X)+(1+2*x - 2*d))≠0:=(Gamma_pos_of_pos (by linarith)).ne'
     have hg4:Gamma (2*(n:X)+(3/2 - d))≠0:=(Gamma_pos_of_pos (by linarith)).ne'
     calc (1/2:X) *
             (Gamma ((n:X)+(1 - x - d))/(Gamma ((n:X)+(1/2 - x - d))*(n:X)^(1/2:X)) *
               (Gamma ((n:X)+(1+x - d))/(Gamma ((n:X)+(1/2+x - d))*(n:X)^(1/2:X))) *
               (Gamma (2*(n:X)+(1+2*x - d))/(Gamma (2*(n:X)+(1+2*x - 2*d))*(2*(n:X))^d)) *
               (Gamma (2*(n:X)+(1 - d))/(Gamma (2*(n:X)+(3/2 - d))*(2*(n:X))^(-(1/2:X)))))
         = ((1/2:X)*(((n:X)^(1/2:X))⁻¹*((n:X)^(1/2:X))⁻¹ *
             ((2*(n:X))^d)⁻¹*((2*(n:X))^(-(1/2:X)))⁻¹)) *
           ((Gamma ((n:X)+(1 - x - d))/Gamma ((n:X)+(1/2 - x - d))) *
             (Gamma ((n:X)+(1+x - d))/Gamma ((n:X)+(1/2+x - d))) *
             (Gamma (2*(n:X)+(1+2*x - d))/Gamma (2*(n:X)+(1+2*x - 2*d))) *
             (Gamma (2*(n:X)+(1 - d))/Gamma (2*(n:X)+(3/2 - d)))):=by
           simp only [div_eq_mul_inv,mul_inv,inv_inv];ring
       _ = (Gamma ((n:X)+(1 - x - d))/Gamma ((n:X)+(1/2 - x - d))) *
             (Gamma ((n:X)+(1+x - d))/Gamma ((n:X)+(1/2+x - d))) *
             (Gamma (2*(n:X)+(1+2*x - d))/Gamma (2*(n:X)+(1+2*x - 2*d))) *
             (Gamma (2*(n:X)+(1 - d))/Gamma (2*(n:X)+(3/2 - d))) *
             (2*(n:X))^(-d - 1/2):=by rw [hpow_canc];ring
   set C_pref:X:=d*Gamma (1 - 3*d)*Gamma (1/2 - d) *
       Gamma (1/2+x - d)*Gamma (1/2 - x - d) /
       (Gamma (1 - x - d)*Gamma (1+x - d)*Gamma (1 - d) *
         Gamma (1+2*x - d)*Gamma (1 - 2*x - d))
   have htot:=(hmid.mul (tendsto_J_ex9 hx0 hx1 hd0 hd1)).const_mul C_pref
   have htarget:C_pref*(1/2*(Gamma d*Gamma (1/2)))=C_closed x d:=by
     unfold C_closed;dsimp only [C_pref]
     rw [Gamma_add_one hd0.ne'];ring
   rw [htarget] at htot
   refine htot.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with n hn
   dsimp only [S_tilde,ext_n,C_pref]
   rw [S_tilde_eq_J_ex9 hx0 hx1 hd0 hd1 hn]
   have hp_rew:∀ (a:X) (m:ℕ),0 < a → poch a m=Gamma ((m:X)+a)/Gamma a:=fun a m ha=>by
     rw [add_comm (m:X) a,Gamma_add_nat_eq_poch_mul a m (fun j _=>by positivity),
         mul_div_cancel_right₀ _ (Gamma_pos_of_pos ha).ne']
   rw [hp_rew (1 - x - d) n (by linarith),hp_rew (1+x - d) n (by linarith),
       hp_rew (1/2+x - d) n (by linarith),hp_rew (1/2 - x - d) n (by linarith),
       hp_rew (1+2*x - d) (2*n) (by linarith),hp_rew (1 - 2*x - d) (2*n) (by linarith),
       hp_rew (1 - d) (2*n) (by linarith),hp_rew (1 - 3*d) (4*n+1) (by linarith),
       hp_rew (1/2 - d) (2*n+1) (by linarith)]
   push_cast
   have ha1:4*(n:X)+1+(1 - 3*d)=2 - 3*d+4*(n:X):=by ring
   have ha2:2*(n:X)+1+(1/2 - d)=2*(n:X)+(3/2 - d):=by ring
   have ha3:1 - 2*x - d+2*(n:X)=2*(n:X)+(1 - 2*x - d):=by ring
   have ha4:1+2*x - 2*d+2*(n:X)=2*(n:X)+(1+2*x - 2*d):=by ring
   rw [ha1,ha2,ha3,ha4]
   have hne:∀ z:X,0 < z → Gamma z≠0:=fun z hz=>(Gamma_pos_of_pos hz).ne'
   have haux:∀ (d_val p2n J_val g1 g2 g3 g4 g5 g6 g7 g8 g9 gn1 gn2 gn3 gn4 gn5 gn6 gn7 gn8 gn9 gn10:X),
       g1≠0 → g2≠0 → g3≠0 → g4≠0 → g5≠0 → g6≠0 → g7≠0 → g8≠0 → g9≠0 →
       gn3≠0 → gn4≠0 → gn6≠0 → gn8≠0 → gn9≠0 → gn10≠0 →
       d_val*g8*g9*g3*g4/(g1*g2*g7*g5*g6) *
         (gn1/gn4*(gn2/gn3)*(gn5/gn10)*(gn7/gn9)*p2n*J_val) =
       gn1/g1*(gn2/g2)/(gn3/g3*(gn4/g4)) *
         (gn5/g5*(gn6/g6)*(gn7/g7)/(gn8/g8*(gn9/g9))) *
         (d_val*gn8/(gn6*gn10)*p2n*J_val):=by
     intro d_val p2n J_val g1 g2 g3 g4 g5 g6 g7 g8 g9 gn1 gn2 gn3 gn4 gn5 gn6 gn7 gn8 gn9 gn10
       h1 h2 h3 h4 h5 h6 h7 h8 h9 hn3 hn4 hn6 hn8 hn9 hn10
     field_simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,hn3,hn4,hn6,hn8,hn9,hn10]
   exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     (hne _ (by linarith:0 < 1 - x - d)) (hne _ (by linarith:0 < 1+x - d))
     (hne _ (by linarith:0 < 1/2+x - d)) (hne _ (by linarith:0 < 1/2 - x - d))
     (hne _ (by linarith:0 < 1+2*x - d)) (hne _ (by linarith:0 < 1 - 2*x - d))
     (hne _ (by linarith:0 < 1 - d)) (hne _ (by linarith:0 < 1 - 3*d))
     (hne _ (by linarith:0 < 1/2 - d))
     (hne _ (by linarith [cast_nonneg (α:=X) n]:0 < (n:X)+(1/2+x - d)))
     (hne _ (by linarith [cast_nonneg (α:=X) n]:0 < (n:X)+(1/2 - x - d)))
     (hne _ (by linarith [cast_nonneg (α:=X) n]:0 < 2*(n:X)+(1 - 2*x - d)))
     (hne _ (by linarith [cast_nonneg (α:=X) n]:0 < 2 - 3*d+4*(n:X)))
     (hne _ (by linarith [cast_nonneg (α:=X) n]:0 < 2*(n:X)+(3/2 - d)))
     (hne _ (by linarith [cast_nonneg (α:=X) n]:0 < 2*(n:X)+(1+2*x - 2*d)))
 have htail_lim:Tendsto (fun n:ℕ=>∑' j:ℕ,f_ex9 x d n (n+j)/pref_ex9 x d)
     atTop (nhds (C_closed x d)):=by
   obtain ⟨N0,K,hK0,hratio⟩:=unif_poch_ratio (A:=1 - d) (B:=1+2*x - d)
     (C:=3/2 - d) (D:=1/2+2*x - d) (by ring)
   have hdiff_zero:Tendsto (fun n:ℕ =>
       (∑' j:ℕ,f_ex9 x d n (n+j)/pref_ex9 x d) - ext_n n*S_tilde n) atTop (nhds 0):=by
     rw [tendsto_zero_iff_norm_tendsto_zero]
     have hdom_lim:Tendsto (fun n:ℕ=>(K/(n:X))*(ext_n n*S_tilde n)) atTop (nhds 0):=by
       have h1:Tendsto (fun n:ℕ=>K/(n:X)) atTop (nhds 0) :=
         tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
       simpa using h1.mul hS_tilde_lim
     refine squeeze_zero' (g:=fun n:ℕ=>(K/(n:X))*(ext_n n*S_tilde n))
       (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hdom_lim
     filter_upwards [eventually_ge_atTop (max N0 (Nat.ceil (2*K)+1))] with n hn
     have hnN:N0 ≤ n:=le_trans (le_max_left _ _) hn
     have hnK:Nat.ceil (2*K)+1 ≤ n:=le_trans (le_max_right _ _) hn
     have hn1:1 ≤ n:=by omega
     have hKn_le:K/(n:X)≤1/2:=by
       have hn_pos:(0:X) < n:=by exact_mod_cast hn1
       have h1:2*K+1≤(n:X):=by
         have:=Nat.le_ceil (2*K)
         have h2:((Nat.ceil (2*K)+1:ℕ):X)≤(n:X):=by exact_mod_cast hnK
         push_cast at h2;linarith
       rw [div_le_iff₀ hn_pos];linarith
     rw [Real.norm_eq_abs]
     have hext_nn:0 ≤ ext_n n:=by
       dsimp only [ext_n]
       have:=poch_pos (by linarith:0 < 1 - x - d) n
       have:=poch_pos (by linarith:0 < 1+x - d) n
       have:=poch_pos (by linarith:0 < 1/2+x - d) n
       have:=poch_pos (by linarith:0 < 1/2 - x - d) n
       have:=poch_pos (by linarith:0 < 1+2*x - d) (2*n)
       have:=poch_pos (by linarith:0 < 1 - 2*x - d) (2*n)
       have:=poch_pos (by linarith:0 < 1 - d) (2*n)
       have:=poch_pos (by linarith:0 < 1 - 3*d) (4*n+1)
       have:=poch_pos (by linarith:0 < 1/2 - d) (2*n+1)
       positivity
     have hs_f:Summable (fun j:ℕ=>f_ex9 x d n (n+j)/pref_ex9 x d):=by
       have hs:=((summable_norm_f_ex9 hx0 hx1 hd0 hd1 n).of_norm).div_const (pref_ex9 x d)
       exact ((summable_nat_add_iff n).mpr hs).congr (fun j=>by rw [add_comm])
     set u_j:ℕ → X:=fun j =>
       poch (1 - 2*x - d+2*(n:X)) j*poch (1/2+2*x - d+2*(n:X)) j /
         (poch (1+d) j*poch (2 - 3*d+4*(n:X)) j)
     have hu_nn:∀ j:ℕ,0 ≤ u_j j:=fun j=>by
       dsimp only [u_j]
       have:=poch_pos (by linarith [cast_nonneg (α:=X) n]:0 < 1 - 2*x - d+2*(n:X)) j
       have:=poch_pos (by linarith [cast_nonneg (α:=X) n]:0 < 1/2+2*x - d+2*(n:X)) j
       have:=poch_pos (by linarith:0 < 1+d) j
       have:=poch_pos (by linarith [cast_nonneg (α:=X) n]:0 < 2 - 3*d+4*(n:X)) j
       positivity
     have hs_u:Summable u_j:=by
       have hpos_ext:0 < ext_n n:=by
         dsimp only [ext_n]
         have:=poch_pos (by linarith:0 < 1 - x - d) n
         have:=poch_pos (by linarith:0 < 1+x - d) n
         have:=poch_pos (by linarith:0 < 1/2+x - d) n
         have:=poch_pos (by linarith:0 < 1/2 - x - d) n
         have:=poch_pos (by linarith:0 < 1+2*x - d) (2*n)
         have:=poch_pos (by linarith:0 < 1 - 2*x - d) (2*n)
         have:=poch_pos (by linarith:0 < 1 - d) (2*n)
         have:=poch_pos (by linarith:0 < 1 - 3*d) (4*n+1)
         have:=poch_pos (by linarith:0 < 1/2 - d) (2*n+1)
         positivity
       have hrat_pos:∀ j:ℕ,1/2 ≤ poch (1 - d+2*(n:X)) j*poch (1+2*x - d+2*(n:X)) j /
           (poch (3/2 - d+2*(n:X)) j*poch (1/2+2*x - d+2*(n:X)) j):=fun j=>by
         have hlo:=(abs_le.mp (hratio n hnN j)).1
         linarith [hKn_le]
       exact Summable.of_nonneg_of_le hu_nn (fun j=>by
         have h1:=htail_term n j
         have h2:ext_n n*(1/2)*u_j j ≤ f_ex9 x d n (n+j)/pref_ex9 x d:=by
           rw [h1]
           exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrat_pos j) hpos_ext.le) (hu_nn j)
         rw [show (2/ext_n n)*(f_ex9 x d n (n+j)/pref_ex9 x d) =
             (2/ext_n n)*(f_ex9 x d n (n+j)/pref_ex9 x d) from rfl]
         have:=mul_le_mul_of_nonneg_left h2 (show 0≤2/ext_n n by positivity)
         have hsimp:2/ext_n n*(ext_n n*(1/2)*u_j j)=u_j j:=by
           field_simp [hpos_ext.ne']
         linarith) (hs_f.mul_left (2/ext_n n))
     rw [← tsum_mul_left,← hs_f.tsum_sub (hs_u.mul_left (ext_n n))]
     have hterm_diff:∀ j:ℕ,‖f_ex9 x d n (n+j)/pref_ex9 x d - ext_n n*u_j j‖ ≤
         (K/(n:X))*(ext_n n*u_j j):=by
       intro j
       rw [htail_term n j,Real.norm_eq_abs]
       have hfac:ext_n n *
           (poch (1 - d+2*(n:X)) j*poch (1+2*x - d+2*(n:X)) j /
             (poch (3/2 - d+2*(n:X)) j*poch (1/2+2*x - d+2*(n:X)) j))*u_j j -
           ext_n n*u_j j =
           (poch (1 - d+2*(n:X)) j*poch (1+2*x - d+2*(n:X)) j /
             (poch (3/2 - d+2*(n:X)) j*poch (1/2+2*x - d+2*(n:X)) j) - 1) *
           (ext_n n*u_j j):=by ring
       rw [hfac,abs_mul,abs_of_nonneg (mul_nonneg hext_nn (hu_nn j))]
       exact mul_le_mul_of_nonneg_right (hratio n hnN j) (mul_nonneg hext_nn (hu_nn j))
     have hsum_dom:Summable (fun j:ℕ=>(K/(n:X))*(ext_n n*u_j j)) :=
       (hs_u.mul_left (ext_n n)).mul_left (K/(n:X))
     have hsum_norm:Summable (fun j:ℕ=>‖f_ex9 x d n (n+j)/pref_ex9 x d - ext_n n*u_j j‖) :=
       Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm_diff hsum_dom
     calc |∑' j:ℕ,(f_ex9 x d n (n+j)/pref_ex9 x d - ext_n n*u_j j)|
         = ‖∑' j:ℕ,(f_ex9 x d n (n+j)/pref_ex9 x d - ext_n n*u_j j)‖:=(Real.norm_eq_abs _).symm
       _≤∑' j:ℕ,‖f_ex9 x d n (n+j)/pref_ex9 x d - ext_n n*u_j j‖ :=
           norm_tsum_le_tsum_norm hsum_norm
       _≤∑' j:ℕ,(K/(n:X))*(ext_n n*u_j j):=hsum_norm.tsum_le_tsum hterm_diff hsum_dom
       _ = (K/(n:X))*∑' j:ℕ,ext_n n*u_j j:=by rw [tsum_mul_left]
   have hadd:=hdiff_zero.add hS_tilde_lim
   rw [zero_add] at hadd
   exact hadd.congr (fun n=>by ring)
 have hsum_lim:=(tendsto_S_ex9_head_zero hx0 hx1 hd0 hd1).add htail_lim
 rw [zero_add] at hsum_lim
 exact hsum_lim.congr (fun n=>(hsplit n).symm)
set_option maxHeartbeats 400000 in
def B_term_abs_le {x d:X} (hx : |x| ≤ 1/8) (hd0:0 ≤ d) (hd1:d≤1/16) (n:ℕ) :
   |B_term x d (n+1)| ≤ 3200*((n:X)+1)^4*(1/3:X)^n:=by
 have hx1:-(1/8) ≤ x:=(abs_le.mp hx).1
 have hx2:x≤1/8:=(abs_le.mp hx).2
 unfold B_term
 simp only [Nat.add_sub_cancel]
 have hden_pos:0 < 4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
     poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1):=by
   have:=poch_pos (by linarith:0 < 1 - 3*d) (3*(n+1))
   have:=poch_pos (by linarith:0 < 1/2+x - d) (n+1)
   have:=poch_pos (by linarith:0 < 1/2 - x - d) (n+1)
   have:=poch_pos (by linarith:0 < 1/2 - d) (n+1)
   positivity
 have hnum_poch_pos:0 < poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
     poch (1+2*x - d) n*poch (1 - 2*x - d) n:=by
   have:=poch_pos (by linarith:0 < 1 - d) n
   have:=poch_pos (by linarith:0 < 1 - x - d) n
   have:=poch_pos (by linarith:0 < 1+x - d) n
   have:=poch_pos (by linarith:0 < 1+2*x - d) n
   have:=poch_pos (by linarith:0 < 1 - 2*x - d) n
   positivity
 have hrew :
     |P_ex9 x d (n+1)*(-1:X)^(n+1) *
         poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
         poch (1+2*x - d) n*poch (1 - 2*x - d) n /
       (4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
         poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1))| =
     |P_ex9 x d (n+1)| *
       (poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
         poch (1+2*x - d) n*poch (1 - 2*x - d) n /
       (4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
         poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1))):=by
   have hsplit:P_ex9 x d (n+1)*(-1:X)^(n+1) *
         poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
         poch (1+2*x - d) n*poch (1 - 2*x - d) n /
       (4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
         poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1)) =
       P_ex9 x d (n+1)*(-1:X)^(n+1) *
       (poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
         poch (1+2*x - d) n*poch (1 - 2*x - d) n /
       (4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
         poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1))):=by ring
   rw [hsplit,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
       abs_of_pos (div_pos hnum_poch_pos hden_pos)]
 rw [hrew]
 have hP_le : |P_ex9 x d (n+1)| ≤ 200*((n:X)+1)^3:=by
   unfold P_ex9;push_cast
   set u:X:=(n:X) - d
   have hn_nn:(0:X) ≤ n:=cast_nonneg n
   have hu_le : |u| ≤ (n:X)+1:=by dsimp [u];rw [abs_le];constructor <;> linarith
   have hu2 : |u| ^ 2≤((n:X)+1)^2:=pow_le_pow_left₀ (abs_nonneg u) hu_le 2
   have hu3 : |u| ^ 3≤((n:X)+1)^3:=pow_le_pow_left₀ (abs_nonneg u) hu_le 3
   have h1:(n:X)+1 - 1 - d=u:=by dsimp [u];ring
   rw [h1,abs_neg]
   have htri : |4*x^2*((n:X)+1 - d) - 13 - 51*u - 66*u^2 - 28*u^3| ≤
       |4*x^2*((n:X)+1 - d)| + 13+51 * |u| + 66 * |u| ^ 2+28 * |u| ^ 3:=by
     have:=abs_sub (4*x^2*((n:X)+1 - d) - 13 - 51*u - 66*u^2) (28*u^3)
     have:=abs_sub (4*x^2*((n:X)+1 - d) - 13 - 51*u) (66*u^2)
     have:=abs_sub (4*x^2*((n:X)+1 - d) - 13) (51*u)
     have:=abs_sub (4*x^2*((n:X)+1 - d)) 13
     have h13 : |(13:X)| = 13:=by norm_num
     have h51 : |51*u| = 51 * |u|:=by rw [abs_mul,abs_of_pos (by norm_num:(0:X) < 51)]
     have h66 : |66*u^2| = 66 * |u| ^ 2:=by rw [abs_mul,abs_pow,abs_of_pos (by norm_num:(0:X) < 66)]
     have h28 : |28*u^3| = 28 * |u| ^ 3:=by rw [abs_mul,abs_pow,abs_of_pos (by norm_num:(0:X) < 28)]
     linarith
   have hA1 : |4*x^2*((n:X)+1 - d)| ≤ ((n:X)+1):=by
     rw [abs_mul,abs_of_nonneg (by positivity:0≤4*x^2),abs_of_pos (by linarith)]
     have hx4:4*x^2≤1:=by nlinarith
     nlinarith
   have hn1:(1:X)≤(n:X)+1:=by linarith
   have hp1:(1:X)≤((n:X)+1)^3:=one_le_pow₀ hn1
   have hp2:(n:X)+1≤((n:X)+1)^3:=by
     have:(1:X)≤((n:X)+1)^2:=one_le_pow₀ hn1;nlinarith
   have hp3:((n:X)+1)^2≤((n:X)+1)^3:=by
     nlinarith [sq_nonneg ((n:X)+1)]
   linarith
 have hnum_le:poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
     poch (1+2*x - d) n*poch (1 - 2*x - d) n ≤ poch (1 - d) n^6:=by
   have h1:poch (1 - x - d) n*poch (1+x - d) n ≤ poch (1 - d) n^2:=by
     unfold poch;rw [← prod_mul_distrib,sq,← prod_mul_distrib]
     refine prod_le_prod (fun j _=>mul_nonneg (by linarith [cast_nonneg (α:=X) j])
       (by linarith [cast_nonneg (α:=X) j])) (fun j _=>by nlinarith [sq_nonneg x])
   have h2:poch (1+2*x - d) n*poch (1 - 2*x - d) n ≤ poch (1 - d) n^2:=by
     unfold poch;rw [← prod_mul_distrib,sq,← prod_mul_distrib]
     refine prod_le_prod (fun j _=>mul_nonneg (by linarith [cast_nonneg (α:=X) j])
       (by linarith [cast_nonneg (α:=X) j])) (fun j _=>by nlinarith [sq_nonneg x])
   have hnn1:0 ≤ poch (1 - x - d) n*poch (1+x - d) n :=
     mul_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) n).le
   have hnn2:0 ≤ poch (1+2*x - d) n*poch (1 - 2*x - d) n :=
     mul_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) n).le
   calc poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
           poch (1+2*x - d) n*poch (1 - 2*x - d) n
       = poch (1 - d) n^2*(poch (1 - x - d) n*poch (1+x - d) n) *
           (poch (1+2*x - d) n*poch (1 - 2*x - d) n):=by ring
     _ ≤ poch (1 - d) n^2*poch (1 - d) n^2*poch (1 - d) n^2 :=
         mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2 hnn2 (by positivity)
     _ = poch (1 - d) n^6:=by ring
 have hhalf:(1/64:X)*poch (1 - d) n^3 ≤
     poch (1/2+x - d) (n+1)*poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1):=by
   have hge:∀ u:X,1/4 ≤ u → 1 - d ≤ u+1 → (1/4:X)*poch (1 - d) n ≤ poch u (n+1):=by
     intro u hu1 hu2
     rw [poch_succ']
     have hle:poch (1 - d) n ≤ poch (u+1) n:=by
       unfold poch
       exact prod_le_prod (fun j _=>by linarith [cast_nonneg (α:=X) j]) (fun j _=>by linarith)
     exact mul_le_mul hu1 hle (poch_pos (by linarith) n).le (by linarith)
   have hA:=hge (1/2+x - d) (by linarith) (by linarith)
   have hB:=hge (1/2 - x - d) (by linarith) (by linarith)
   have hC:=hge (1/2 - d) (by linarith) (by linarith)
   calc (1/64:X)*poch (1 - d) n^3
       = ((1/4:X)*poch (1 - d) n)*((1/4:X)*poch (1 - d) n)*((1/4:X)*poch (1 - d) n):=by ring
     _ ≤ poch (1/2+x - d) (n+1)*poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1) :=
         mul_le_mul (mul_le_mul hA hB (by have:=poch_pos (by linarith:0 < 1 - d) n;positivity)
           (poch_pos (by linarith) _).le) hC (by have:=poch_pos (by linarith:0 < 1 - d) n;positivity)
           (mul_nonneg (poch_pos (by linarith) _).le (poch_pos (by linarith) _).le)
 have h3p:poch (1 - d) n^3/poch (1 - 3*d) (3*(n+1))≤((n:X)+1)*(1/3:X)^n:=by
   rw [show 3*(n+1)=(n+n)+n+3 by omega,poch_add,poch_add,poch_add]
   have hB1:∀ m:ℕ,poch (1 - d) m/poch (1 - 3*d) m≤(m:X)+1:=by
     intro m
     induction m with
     | zero=>simp [poch_zero]
     | succ t ih =>
       rw [poch_succ,poch_succ]
       have hstep:(1 - d+(t:X))/(1 - 3*d+(t:X))≤((t:X)+2)/((t:X)+1):=by
         rw [div_le_div_iff₀ (by linarith [cast_nonneg (α:=X) t]) (by positivity)]
         nlinarith [cast_nonneg (α:=X) t]
       calc poch (1 - d) t*(1 - d+(t:X))/(poch (1 - 3*d) t*(1 - 3*d+(t:X)))
           = (poch (1 - d) t/poch (1 - 3*d) t)*((1 - d+(t:X))/(1 - 3*d+(t:X))):=by
             simp only [div_eq_mul_inv,mul_inv];ring
         _≤((t:X)+1)*(((t:X)+2)/((t:X)+1)) :=
             mul_le_mul ih hstep (div_nonneg (by linarith [cast_nonneg (α:=X) t])
               (by linarith [cast_nonneg (α:=X) t])) (by positivity)
         _ = ((t+1:ℕ):X)+1:=by push_cast;field_simp [show (t:X)+1≠0 by positivity];ring
   have hB1n:=hB1 n
   have hB2:poch (1 - d) n/poch (1 - 3*d+(n:X)) n≤(2/3:X)^n:=by
     unfold poch
     rw [← prod_div_distrib,show (2/3:X)^n=∏ _j∈range n,(2/3:X) by rw [Finset.prod_const,Finset.card_range]]
     refine prod_le_prod (fun j _=>div_nonneg (by linarith [cast_nonneg (α:=X) j])
       (by linarith [cast_nonneg (α:=X) j,cast_nonneg (α:=X) n])) (fun j hj=>?_)
     have hjn:(j:X)+1≤(n:X):=by exact_mod_cast (Finset.mem_range.mp hj)
     rw [div_le_iff₀ (by linarith [cast_nonneg (α:=X) j,cast_nonneg (α:=X) n])]
     linarith
   have hB3:poch (1 - d) n/poch (1 - 3*d+((n+n:ℕ):X)) n≤(1/2:X)^n:=by
     unfold poch
     rw [← prod_div_distrib,show (1/2:X)^n=∏ _j∈range n,(1/2:X) by rw [Finset.prod_const,Finset.card_range]]
     refine prod_le_prod (fun j _=>div_nonneg (by linarith [cast_nonneg (α:=X) j])
       (by linarith [cast_nonneg (α:=X) j,cast_nonneg (α:=X) (n+n)])) (fun j hj=>?_)
     have hjn:(j:X)+1≤(n:X):=by exact_mod_cast (Finset.mem_range.mp hj)
     push_cast
     rw [div_le_iff₀ (by linarith [cast_nonneg (α:=X) j,cast_nonneg (α:=X) n])]
     linarith
   have hB4:1 ≤ poch (1 - 3*d+(((n+n)+n:ℕ):X)) 3:=by
     rw [poch_succ,poch_succ,poch_succ,poch_zero,one_mul]
     simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero]
     have h1:(1:X)≤1 - 3*d+((((n+n)+n:ℕ):X))+1:=by
       linarith [cast_nonneg (α:=X) ((n+n)+n)]
     have h0:(1/2:X)≤1 - 3*d+((((n+n)+n:ℕ):X)):=by
       linarith [cast_nonneg (α:=X) ((n+n)+n)]
     have h2:(2:X)≤1 - 3*d+((((n+n)+n:ℕ):X))+2:=by
       linarith [cast_nonneg (α:=X) ((n+n)+n)]
     have h01:(1/2:X)≤(1 - 3*d+((((n+n)+n:ℕ):X)))*(1 - 3*d+((((n+n)+n:ℕ):X))+1):=by
       nlinarith
     nlinarith
   have hB2_nn:0 ≤ poch (1 - d) n/poch (1 - 3*d+(n:X)) n :=
     div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith [cast_nonneg (α:=X) n]) n).le
   have hB3_nn:0 ≤ poch (1 - d) n/poch (1 - 3*d+((n+n:ℕ):X)) n :=
     div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith [cast_nonneg (α:=X) (n+n)]) n).le
   have hB1_nn:0 ≤ poch (1 - d) n/poch (1 - 3*d) n :=
     div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) n).le
   calc poch (1 - d) n^3 /
           (poch (1 - 3*d) n*poch (1 - 3*d+(n:X)) n *
             poch (1 - 3*d+((n+n:ℕ):X)) n*poch (1 - 3*d+(((n+n)+n:ℕ):X)) 3)
       = (poch (1 - d) n/poch (1 - 3*d) n) *
         (poch (1 - d) n/poch (1 - 3*d+(n:X)) n) *
         (poch (1 - d) n/poch (1 - 3*d+((n+n:ℕ):X)) n) /
         poch (1 - 3*d+(((n+n)+n:ℕ):X)) 3:=by ring
     _≤(poch (1 - d) n/poch (1 - 3*d) n) *
         (poch (1 - d) n/poch (1 - 3*d+(n:X)) n) *
         (poch (1 - d) n/poch (1 - 3*d+((n+n:ℕ):X)) n) :=
         div_le_self (by positivity) hB4
     _≤((n:X)+1)*(2/3:X)^n*(1/2:X)^n :=
         mul_le_mul (mul_le_mul hB1n hB2 hB2_nn (by positivity)) hB3 hB3_nn (by positivity)
     _ = ((n:X)+1)*(1/3:X)^n:=by
         rw [mul_assoc,← mul_pow];norm_num
 have hfrac_le :
     poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
       poch (1+2*x - d) n*poch (1 - 2*x - d) n /
     (4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
       poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1)) ≤
     16*(((n:X)+1)*(1/3:X)^n):=by
   have hden_lo:4*poch (1 - 3*d) (3*(n+1))*((1/64:X)*poch (1 - d) n^3) ≤
       4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
         poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1):=by
     have heq:4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
           poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1) =
         (4*poch (1 - 3*d) (3*(n+1))) *
           (poch (1/2+x - d) (n+1)*poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1)):=by ring
     rw [heq]
     exact mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num) (poch_pos (by linarith) _).le)
   have hlo_pos:0 < 4*poch (1 - 3*d) (3*(n+1))*((1/64:X)*poch (1 - d) n^3):=by
     have:=poch_pos (by linarith:0 < 1 - 3*d) (3*(n+1))
     have:=poch_pos (by linarith:0 < 1 - d) n
     positivity
   calc poch (1 - d) n^2*poch (1 - x - d) n*poch (1+x - d) n *
           poch (1+2*x - d) n*poch (1 - 2*x - d) n /
         (4*poch (1 - 3*d) (3*(n+1))*poch (1/2+x - d) (n+1) *
           poch (1/2 - x - d) (n+1)*poch (1/2 - d) (n+1))
       ≤ poch (1 - d) n^6 /
         (4*poch (1 - 3*d) (3*(n+1))*((1/64:X)*poch (1 - d) n^3)) :=
         div_le_div₀ (by positivity) hnum_le hlo_pos hden_lo
     _ = 16*(poch (1 - d) n^3/poch (1 - 3*d) (3*(n+1))):=by
         have hp:poch (1 - d) n≠0:=(poch_pos (by linarith) n).ne'
         have hp3:poch (1 - 3*d) (3*(n+1))≠0:=(poch_pos (by linarith) _).ne'
         field_simp [hp,hp3];ring
     _≤16*(((n:X)+1)*(1/3:X)^n):=mul_le_mul_of_nonneg_left h3p (by norm_num)
 calc |P_ex9 x d (n+1)| * _
     ≤ (200*((n:X)+1)^3)*(16*(((n:X)+1)*(1/3:X)^n)) :=
       mul_le_mul hP_le hfrac_le (div_nonneg hnum_poch_pos.le hden_pos.le) (by positivity)
   _ = 3200*((n:X)+1)^4*(1/3:X)^n:=by ring
def summable_B_term_bound :
   Summable (fun n:ℕ=>3200*((n:X)+1)^4*(1/3:X)^n):=by
 have hgeom:=summable_geometric_of_lt_one (by norm_num:(0:X)≤2/3) (by norm_num:(2/3:X) < 1)
 refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_) (hgeom.mul_left (3200*10000))
 have h2n:((n:X)+1)^4≤10000*(2:X)^n:=by
   induction n with
   | zero=>norm_num
   | succ k ih =>
     by_cases hk:k≤8
     · interval_cases k <;> norm_num
     · push_cast
       have hk9:(9:X) ≤ k:=by exact_mod_cast (show 9 ≤ k by omega)
       have hstep:((k:X)+1+1)^4≤2*((k:X)+1)^4:=by
         have h1:((k:X)+2)^4=((k:X)+1)^4+4*((k:X)+1)^3 +
             6*((k:X)+1)^2+4*((k:X)+1)+1:=by ring
         have h2:(10:X)≤(k:X)+1:=by linarith
         have h3:4*((k:X)+1)^3+6*((k:X)+1)^2+4*((k:X)+1)+1≤((k:X)+1)^4:=by
           set t:X:=(k:X)+1
           have ht2:10*t ≤ t^2:=by nlinarith
           have ht3:10*t^2 ≤ t^3:=by nlinarith
           have ht4:10*t^3 ≤ t^4:=by nlinarith
           linarith
         linarith [show ((k:X)+1+1)^4=((k:X)+2)^4 by ring]
       rw [pow_succ (2:X) k];linarith
 have hdiv:(1/3:X)^n=(2/3:X)^n/(2:X)^n:=by rw [← div_pow];norm_num
 rw [hdiv,mul_div_assoc',div_le_iff₀ (by positivity)]
 have h23:0≤(2/3:X)^n:=by positivity
 calc 3200*((n:X)+1)^4*(2/3:X)^n
     ≤ 3200*(10000*(2:X)^n)*(2/3:X)^n:=by
       exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2n (by norm_num)) h23
   _ = 3200*10000*(2/3:X)^n*(2:X)^n:=by ring
def au_ex9 {x d:X} (hx0:0 < x) (hx1:x < 1/8) (hd0:0 < d) (hd1:d < x/2) :
   HasSum (fun m:ℕ=>A_term x d m) (d*(∑' n:ℕ,B_term x d (n+1))+C_closed x d) ∧
   Summable (fun n:ℕ=>B_term x d (n+1)):=by
 have hpref_ne:pref_ex9 x d≠0:=pref_ex9_ne_zero hx0 hx1 hd0 hd1
 have hA_sum:Summable (fun m:ℕ=>A_term x d m):=by
   have h0:=((summable_norm_f_ex9 hx0 hx1 hd0 hd1 0).of_norm).div_const (pref_ex9 x d)
   refine h0.congr (fun m=>?_)
   rw [f_ex9_zero_eq hx0 hx1 hd0 hd1 m,mul_div_cancel_left₀ _ hpref_ne]
 have hB_sum_norm:Summable (fun n:ℕ=>‖B_term x d (n+1)‖) :=
   Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
     (fun n=>by rw [Real.norm_eq_abs];exact B_term_abs_le (by rw [abs_of_pos hx0];linarith) hd0.le (by linarith) n)
     summable_B_term_bound
 have hB_has:HasSum (fun n:ℕ=>d*B_term x d (n+1))
     ((∑' m:ℕ,A_term x d m) - C_closed x d):=by
   rw [hasSum_iff_tendsto_nat_of_summable_norm (by
     refine (hB_sum_norm.mul_left |d|).congr (fun n=>by rw [norm_mul,Real.norm_eq_abs d]))]
   have hpart:∀ N:ℕ,(∑ n∈range N,d*B_term x d (n+1)) =
       (∑' m:ℕ,A_term x d m) - (∑' k:ℕ,f_ex9 x d N k)/pref_ex9 x d:=by
     intro N
     have htel:=S_ex9_telescope hx0 hx1 hd0 hd1 N
     have hdiv:=congrArg (fun z=>z/pref_ex9 x d) htel
     simp only [add_div,Finset.sum_div] at hdiv
     have hL:(∑' k:ℕ,f_ex9 x d 0 k)/pref_ex9 x d=∑' m:ℕ,A_term x d m:=by
       rw [← tsum_div_const]
       refine tsum_congr (fun m=>?_)
       rw [f_ex9_zero_eq hx0 hx1 hd0 hd1 m,mul_div_cancel_left₀ _ hpref_ne]
     have hS:(∑ n∈range N,g_ex9 x d n 0/pref_ex9 x d) =
         ∑ n∈range N,d*B_term x d (n+1):=by
       refine sum_congr rfl (fun n _=>?_)
       rw [g_ex9_zero_eq hx0 hx1 hd0 hd1 n,mul_assoc,mul_div_cancel_left₀ _ hpref_ne]
     rw [hL,hS] at hdiv
     linarith
   simp_rw [hpart]
   exact tendsto_const_nhds.sub (lim_ex9 hx0 hx1 hd0 hd1)
 have heq:=hB_has.tsum_eq
 rw [tsum_mul_left] at heq
 have hval:(∑' m:ℕ,A_term x d m)=d*(∑' n:ℕ,B_term x d (n+1))+C_closed x d:=by linarith
 exact ⟨hval ▸ hA_sum.hasSum,hB_sum_norm.of_norm⟩
def W_term_pos {x d:X} (hx0:0 ≤ x) (hx1:x≤1/8) (hd0:0 ≤ d) (hd1:d≤1/16) (m:ℕ) :
   0 < W_term x d m:=by
 unfold W_term
 have h1:=poch_pos (by linarith:0 < 1+2*x - d) m
 have h2:=poch_pos (by linarith:0 < 1 - 2*x - d) m
 have h3:=poch_pos (by linarith:0 < 1 - d) m
 have h4:(0:X) < ((m+1).factorial:X):=by positivity
 have h5:=poch_pos (by linarith:0 < 1 - 2*d) m
 have h6:=poch_pos (by linarith:0 < 1/2 - d) (m+1)
 positivity
def W_term_le_zero_x {x d:X} (hx0:0 ≤ x) (hx1:x≤1/8) (hd0:0 ≤ d) (hd1:d≤1/16) (m:ℕ) :
   W_term x d m ≤ W_term 0 d m:=by
 unfold W_term
 have hden:0 < ((m+1).factorial:X)*poch (1 - 2*d) m*poch (1/2 - d) (m+1):=by
   have:=poch_pos (by linarith:0 < 1 - 2*d) m
   have:=poch_pos (by linarith:0 < 1/2 - d) (m+1)
   positivity
 apply div_le_div_of_nonneg_right _ hden.le
 have h3:0 < poch (1 - d) m:=poch_pos (by linarith) m
 have hmul:poch (1+2*x - d) m*poch (1 - 2*x - d) m ≤ poch (1+2*0 - d) m*poch (1 - 2*0 - d) m:=by
   have hL:poch (1+2*x - d) m*poch (1 - 2*x - d) m=evenPoch (1 - d) m ((2*x)^2):=by
     have:=evenPoch_eq_mul (1 - d) (2*x) m
     rw [this];congr 1 <;> congr 1 <;> ring
   have hR:poch (1+2*0 - d) m*poch (1 - 2*0 - d) m=evenPoch (1 - d) m 0:=by
     rw [evenPoch_zero];ring_nf
   rw [hL,hR];unfold evenPoch
   refine prod_le_prod (fun j _=>?_) (fun j _=>by nlinarith)
   have hj:(0:X) ≤ j:=cast_nonneg j
   nlinarith
 exact mul_le_mul_of_nonneg_right hmul h3.le
def W_term_zero_pow4_le {d:X} (hd0:0 ≤ d) (hd1:d≤1/16) (m:ℕ) :
   W_term 0 d m^4≤81/((m:X)+1)^5:=by
 induction m with
 | zero =>
   unfold W_term
   simp only [poch_zero,poch_succ,Nat.cast_zero,zero_add,add_zero,Nat.factorial_one,Nat.cast_one,
     mul_one,one_mul,one_pow,div_one]
   have h1:(7/16:X)≤1/2 - d:=by linarith
   have h2:1/(1/2 - d)≤16/7:=by
     rw [div_le_iff₀ (by linarith)];linarith
   have h3:0≤1/(1/2 - d):=div_nonneg zero_le_one (by linarith)
   calc (1/(1/2 - d))^4≤(16/7:X)^4:=pow_le_pow_left₀ h3 h2 4
     _≤81:=by norm_num
 | succ m ih =>
   have hW0:0 < W_term 0 d m:=W_term_pos le_rfl (by norm_num) hd0 hd1 m
   have hstep:W_term 0 d (m+1)=W_term 0 d m *
       (((m:X)+1 - d)^3/(((m:X)+2)*((m:X)+1 - 2*d)*((m:X)+3/2 - d))):=by
     unfold W_term
     simp only [mul_zero,add_zero,sub_zero]
     rw [poch_succ (1 - d) m,poch_succ (1 - 2*d) m,poch_succ (1/2 - d) (m+1),factorial_succ]
     push_cast
     have hf:((m+1).factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero _)
     have hp1:poch (1 - 2*d) m≠0:=poch_ne_zero (by linarith) m
     have hp2:poch (1/2 - d) (m+1)≠0:=poch_ne_zero (by linarith) (m+1)
     have hm2:(m:X)+2≠0:=by positivity
     have hd_1:(m:X)+1 - 2*d≠0:=by
       have:=cast_nonneg (α:=X) m;linarith
     have hd_2:(m:X)+3/2 - d≠0:=by
       have:=cast_nonneg (α:=X) m;linarith
     have hd_1':1 - 2*d+(m:X)≠0:=by linarith
     have hd_2':1/2 - d+((m:X)+1)≠0:=by linarith
     field_simp [hf,hp1,hp2,hm2,hd_1,hd_2,hd_1',hd_2'];ring
   have hm:(0:X) ≤ m:=cast_nonneg m
   have hrat_le:((m:X)+1 - d)^3/(((m:X)+2)*((m:X)+1 - 2*d)*((m:X)+3/2 - d)) ≤
       ((m:X)+1)^3/(((m:X)+2)*((m:X)+7/8)*((m:X)+23/16)):=by
     have hnum:((m:X)+1 - d)^3≤((m:X)+1)^3 :=
       pow_le_pow_left₀ (by linarith) (by linarith) 3
     have hden1:0 < ((m:X)+2)*((m:X)+7/8)*((m:X)+23/16):=by positivity
     have hden2:((m:X)+2)*((m:X)+7/8)*((m:X)+23/16) ≤
         ((m:X)+2)*((m:X)+1 - 2*d)*((m:X)+3/2 - d):=by
       have ha:(m:X)+7/8≤(m:X)+1 - 2*d:=by linarith
       have hb:(m:X)+23/16≤(m:X)+3/2 - d:=by linarith
       have h1:((m:X)+2)*((m:X)+7/8)≤((m:X)+2)*((m:X)+1 - 2*d) :=
         mul_le_mul_of_nonneg_left ha (by positivity)
       exact mul_le_mul h1 hb (by positivity) (mul_nonneg (by positivity) (by linarith))
     exact div_le_div₀ (by positivity) hnum hden1 hden2
   have hpoly:((m:X)+1)^7*((m:X)+2)≤((m:X)+7/8)^4*((m:X)+23/16)^4:=by
     have hdiff:((m:X)+7/8)^4*((m:X)+23/16)^4 - ((m:X)+1)^7*((m:X)+2) =
         135027329/268435456+28582277/8388608*(m:X)+20390223/2097152*(m:X)^2 +
         1982043/131072*(m:X)^3+904801/65536*(m:X)^4+7547/1024*(m:X)^5 +
         271/128*(m:X)^6+1/4*(m:X)^7:=by ring
     linarith [show 0≤135027329/268435456+28582277/8388608*(m:X) +
       20390223/2097152*(m:X)^2+1982043/131072*(m:X)^3 +
       904801/65536*(m:X)^4+7547/1024*(m:X)^5 +
       271/128*(m:X)^6+1/4*(m:X)^7 by positivity]
   have hrat4:(((m:X)+1)^3/(((m:X)+2)*((m:X)+7/8)*((m:X)+23/16)))^4 ≤
       (((m:X)+1)/((m:X)+2))^5:=by
     rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
     have h1:(((m:X)+1)^3)^4*((m:X)+2)^5 =
         ((m:X)+1)^5*((m:X)+2)^4*(((m:X)+1)^7*((m:X)+2)):=by ring
     have h2:((m:X)+1)^5*(((m:X)+2)*((m:X)+7/8)*((m:X)+23/16))^4 =
         ((m:X)+1)^5*((m:X)+2)^4*(((m:X)+7/8)^4*((m:X)+23/16)^4):=by ring
     rw [h1,h2]
     exact mul_le_mul_of_nonneg_left hpoly (by positivity)
   rw [hstep,mul_pow]
   have hrat_nn:0≤((m:X)+1 - d)^3/(((m:X)+2)*((m:X)+1 - 2*d)*((m:X)+3/2 - d)):=by
     have:0 < (m:X)+1 - 2*d:=by linarith
     have:0 < (m:X)+3/2 - d:=by linarith
     have:0 < (m:X)+1 - d:=by linarith
     positivity
   calc W_term 0 d m^4 *
           (((m:X)+1 - d)^3/(((m:X)+2)*((m:X)+1 - 2*d)*((m:X)+3/2 - d)))^4
       ≤ (81/((m:X)+1)^5) *
           (((m:X)+1)^3/(((m:X)+2)*((m:X)+7/8)*((m:X)+23/16)))^4:=by
         exact mul_le_mul ih (pow_le_pow_left₀ hrat_nn hrat_le 4) (by positivity) (by positivity)
     _≤(81/((m:X)+1)^5)*(((m:X)+1)/((m:X)+2))^5:=by
         exact mul_le_mul_of_nonneg_left hrat4 (by positivity)
     _ = 81/(((m+1:ℕ):X)+1)^5:=by
         push_cast
         have hm1:(m:X)+1≠0:=by positivity
         have hm2:(m:X)+2≠0:=by positivity
         field_simp [hm1,hm2];ring
def W_term_le_bound {x d:X} (hx0:0 ≤ x) (hx1:x≤1/8) (hd0:0 ≤ d) (hd1:d≤1/16) (m:ℕ) :
   W_term x d m≤3*((m:X)+1)^(-(5/4:X)):=by
 have hW:0 ≤ W_term x d m:=(W_term_pos hx0 hx1 hd0 hd1 m).le
 have hle:W_term x d m^4≤(3*((m:X)+1)^(-(5/4:X)))^4:=by
   have h1:W_term x d m^4 ≤ W_term 0 d m^4 :=
     pow_le_pow_left₀ hW (W_term_le_zero_x hx0 hx1 hd0 hd1 m) 4
   have h2:=W_term_zero_pow4_le hd0 hd1 m
   have h3:(3*((m:X)+1)^(-(5/4:X)))^4=81/((m:X)+1)^5:=by
     rw [mul_pow,← rpow_natCast (((m:X)+1)^(-(5/4:X))) 4,
       ← rpow_mul (by positivity:(0:X)≤(m:X)+1)]
     norm_num
     rw [← div_eq_mul_inv]
   linarith
 have hR_nn:0≤3*((m:X)+1)^(-(5/4:X)):=by positivity
 by_contra hgt
 push_neg at hgt
 have:(3*((m:X)+1)^(-(5/4:X)))^4 < W_term x d m^4 :=
   pow_lt_pow_left₀ hgt hR_nn (by norm_num)
 linarith
def summable_rpow_neg_five_fourths :
   Summable (fun m:ℕ=>((m:X)+1)^(-(5/4:X))):=by
 have h1:Summable (fun m:ℕ=>((m:X)^(5/4:X))⁻¹) :=
   Real.summable_nat_rpow_inv.mpr (by norm_num:(1:X) < 5/4)
 have h2:=(summable_nat_add_iff 1).mpr h1
 refine h2.congr (fun m=>?_)
 push_cast
 rw [rpow_neg (by positivity)]
def exp_le_one_add_two_mul {u:X} (hu0:0 ≤ u) (hu1:u≤1/2) :
   exp u≤1+2*u:=by
 have h1:1 - u ≤ exp (-u):=by linarith [Real.add_one_le_exp (-u)]
 rw [Real.exp_neg] at h1
 have hpos:0 < 1 - u:=by linarith
 have hexp:exp u≤(1 - u)⁻¹:=by
   rw [le_inv_comm₀ (Real.exp_pos u) hpos];exact h1
 have h2:(1 - u)⁻¹≤1+2*u:=by
   rw [inv_le_iff_one_le_mul₀ hpos];nlinarith
 exact hexp.trans h2
def A_term_eq_W_term_mul {x d:X} (hx0:0 ≤ x) (hx1:x≤1/8) (hd0:0 ≤ d) (hd1:d≤1/16) (m:ℕ) :
   A_term x d m=W_term x d m*(((m:X)+1)/((m:X)+1 - 3*d) *
     ∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d)))):=by
 have hprod:∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))) =
     poch 1 m*poch (1 - 2*d) m/(poch (1+d) m*poch (1 - 3*d) m):=by
   unfold poch
   rw [← prod_mul_distrib,← prod_mul_distrib,← prod_div_distrib]
   refine Finset.prod_congr rfl (fun j _=>?_)
   have hj:(0:X) ≤ j:=cast_nonneg j
   have ha:(j:X)+1+d≠0:=by linarith
   have hb:(j:X)+1 - 3*d≠0:=by linarith
   have ha':1+d+(j:X)≠0:=by linarith
   have hb':1 - 3*d+(j:X)≠0:=by linarith
   field_simp [ha,hb,ha',hb'];ring
 rw [hprod]
 unfold A_term W_term
 rw [poch_succ (1 - 3*d) m,poch_one,factorial_succ]
 push_cast
 have hf:(m.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero m)
 have hm1:(m:X)+1≠0:=by positivity
 have hp1:poch (1 - 2*d) m≠0:=poch_ne_zero (by linarith) m
 have hp2:poch (1+d) m≠0:=poch_ne_zero (by linarith) m
 have hp3:poch (1 - 3*d) m≠0:=poch_ne_zero (by linarith) m
 have hp4:poch (1/2 - d) (m+1)≠0:=poch_ne_zero (by linarith) (m+1)
 have hm3:(m:X)+1 - 3*d≠0:=by
   have:=cast_nonneg (α:=X) m;linarith
 have hm3':1 - 3*d+(m:X)≠0:=by linarith
 field_simp [hf,hm1,hp1,hp2,hp3,hp4,hm3,hm3'];ring
def prod_ex9_bounds {d:X} (hd0:0 ≤ d) (hd1:d≤1/16) (m:ℕ) :
   1≤(∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d)))) ∧
   (∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))))≤1+24*d^2:=by
 have hterm_ge:∀ j∈range m,
     1≤1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d)):=fun j _=>by
   have hj:(0:X) ≤ j:=cast_nonneg j
   have ha:0 < (j:X)+1+d:=by linarith
   have hb:0 < (j:X)+1 - 3*d:=by linarith
   have:0≤3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d)):=by positivity
   linarith
 refine ⟨Finset.one_le_prod hterm_ge,?_⟩
 have hprod_le:(∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d)))) ≤
     exp (∑ j∈range m,6*d^2/((j:X)+1)^2):=by
   rw [Real.exp_sum]
   refine prod_le_prod (fun j hj=>by linarith [hterm_ge j hj]) (fun j _=>?_)
   have hj:(0:X) ≤ j:=cast_nonneg j
   have ha:(j:X)+1≤(j:X)+1+d:=by linarith
   have hb:(1/2:X)*((j:X)+1)≤(j:X)+1 - 3*d:=by linarith
   have hden:(1/2:X)*((j:X)+1)^2≤((j:X)+1+d)*((j:X)+1 - 3*d):=by
     nlinarith
   have hfrac:3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))≤6*d^2/((j:X)+1)^2:=by
     have hpos:0 < (1/2:X)*((j:X)+1)^2:=by positivity
     calc 3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))
         ≤ 3*d^2/((1/2:X)*((j:X)+1)^2):=div_le_div_of_nonneg_left (by positivity) hpos hden
       _ = 6*d^2/((j:X)+1)^2:=by rw [div_mul_eq_div_div];ring
   calc 1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))
       ≤ 1+6*d^2/((j:X)+1)^2:=by linarith
     _ ≤ exp (6*d^2/((j:X)+1)^2):=by linarith [Real.add_one_le_exp (6*d^2/((j:X)+1)^2)]
 have hsum_le:(∑ j∈range m,6*d^2/((j:X)+1)^2)≤12*d^2:=by
   have h1:(∑ j∈range m,6*d^2/((j:X)+1)^2) =
       6*d^2*∑ j∈range m,1/((j:X)+1)^2:=by
     rw [mul_sum];refine sum_congr rfl (fun j _=>by ring)
   rw [h1]
   have h2:(∑ j∈range m,1/((j:X)+1)^2)≤∑' j:ℕ,1/((j:X)+1)^2 :=
     (summable_inv_nat_add_one_pow (by norm_num:1 < 2)).sum_le_tsum _ (fun _ _=>by positivity)
   nlinarith [tsum_inv_nat_add_one_sq_le_two]
 have hexp_le:exp (12*d^2)≤1+24*d^2:=by
   have h:=exp_le_one_add_two_mul (by positivity:0≤12*d^2) (by nlinarith:12*d^2≤1/2)
   linarith
 exact hprod_le.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp_le)
def tendsto_A_sub_W_div_d {x:X} (hx0:0 < x) (hx1:x < 1/8) :
   Tendsto (fun d:X=>((∑' m:ℕ,A_term x d m) - (∑' m:ℕ,W_term x d m))/d)
     (nhdsWithin 0 (Ioi 0))
     (𝓝 (3*∑' m:ℕ,W_term x 0 m/((m:X)+1))):=by
 have hbound_sum:Summable (fun m:ℕ=>(30:X)*((m:X)+1)^(-(5/4:X))) :=
   summable_rpow_neg_five_fourths.mul_left 30
 have hev_eq:(fun d:X=>((∑' m:ℕ,A_term x d m) - (∑' m:ℕ,W_term x d m))/d) =ᶠ[nhdsWithin 0 (Ioi 0)]
     (fun d:X=>∑' m:ℕ,(A_term x d m - W_term x d m)/d):=by
   have hmem:Ioo (0:X) (x/2)∈nhdsWithin (0:X) (Ioi 0) :=
     Ioo_mem_nhdsGT (by linarith)
   filter_upwards [hmem] with d hd
   have hA:=(au_ex9 hx0 hx1 hd.1 hd.2).1.summable
   have hW:=(watson_id hx0 hx1 hd.1 hd.2).summable
   rw [← hA.tsum_sub hW,← tsum_div_const]
 rw [tendsto_congr' hev_eq]
 have hlim:Tendsto (fun d:X=>∑' m:ℕ,(A_term x d m - W_term x d m)/d)
     (nhdsWithin 0 (Ioi 0))
     (𝓝 (∑' m:ℕ,3*W_term x 0 m/((m:X)+1))):=by
   refine tendsto_tsum_of_dominated_convergence hbound_sum (fun m=>?_) ?_
   · have hW_cont:ContinuousAt (fun d:X=>W_term x d m) 0:=by
       unfold W_term poch
       have hf:((m+1).factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero _)
       have hp1:∏ j∈range m,(1 - 2*(0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1 - 2*0) m
       have hp2:∏ j∈range (m+1),(1/2 - (0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1/2 - 0) (m+1)
       exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (mul_ne_zero hf hp1) hp2)
     have hP_lim:Tendsto (fun d:X =>
         (∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))) - 1)/d)
         (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
       refine squeeze_zero_norm' ?_ (by simpa using ((tendsto_id (x:=𝓝 (0:X))).const_mul (24:X)).mono_left nhdsWithin_le_nhds)
       filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/16)] with d hd
       have hPb:=prod_ex9_bounds hd.1.le hd.2.le m
       rw [Real.norm_eq_abs,abs_div,abs_of_pos hd.1,abs_of_nonneg (by linarith [hPb.1]),div_le_iff₀ hd.1]
       nlinarith [hPb.2]
     have hP1:Tendsto (fun d:X =>
         ∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))))
         (nhdsWithin 0 (Ioi 0)) (𝓝 1):=by
       have h1:Tendsto (fun d:X=>1+d *
           ((∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))) - 1)/d))
           (nhdsWithin 0 (Ioi 0)) (𝓝 (1+0*0)) :=
         tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hP_lim)
       rw [mul_zero,add_zero] at h1
       refine h1.congr' ?_
       filter_upwards [self_mem_nhdsWithin] with d hd
       rw [mul_div_cancel₀ _ (ne_of_gt hd)];ring
     have hfrac:Tendsto (fun d:X=>3/((m:X)+1 - 3*d)) (nhdsWithin 0 (Ioi 0))
         (𝓝 (3/((m:X)+1))):=by
       have hc:ContinuousAt (fun d:X=>3/((m:X)+1 - 3*d)) 0 :=
         ContinuousAt.div continuousAt_const (by fun_prop) (by linarith [cast_nonneg (α:=X) m])
       simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
     have hcomb:Tendsto (fun d:X=>W_term x d m *
         (3/((m:X)+1 - 3*d) *
           (∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d)))) +
         (∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d))) - 1)/d))
         (nhdsWithin 0 (Ioi 0)) (𝓝 (W_term x 0 m*(3/((m:X)+1)*1+0))) :=
       (hW_cont.tendsto.mono_left nhdsWithin_le_nhds).mul ((hfrac.mul hP1).add hP_lim)
     have htarget:W_term x 0 m*(3/((m:X)+1)*1+0)=3*W_term x 0 m/((m:X)+1):=by ring
     rw [htarget] at hcomb
     refine hcomb.congr' ?_
     filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/16)] with d hd
     rw [A_term_eq_W_term_mul hx0.le hx1.le hd.1.le hd.2.le m]
     have hm3:(m:X)+1 - 3*d≠0:=by have:=cast_nonneg (α:=X) m;linarith [hd.1,hd.2]
     field_simp [hd.1.ne',hm3];ring
   · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/16)] with d hd m
     have hPb:=prod_ex9_bounds hd.1.le hd.2.le m
     have hW_pos:=W_term_pos hx0.le hx1.le hd.1.le hd.2.le m
     have hW_le:=W_term_le_bound hx0.le hx1.le hd.1.le hd.2.le m
     set P:=∏ j∈range m,(1+3*d^2/(((j:X)+1+d)*((j:X)+1 - 3*d)))
     rw [A_term_eq_W_term_mul hx0.le hx1.le hd.1.le hd.2.le m]
     have hm3:(13/16:X)≤(m:X)+1 - 3*d:=by have:=cast_nonneg (α:=X) m;linarith [hd.1,hd.2]
     have hratio_ge:1≤((m:X)+1)/((m:X)+1 - 3*d):=by
       rw [one_le_div (by linarith)];linarith [hd.1]
     have hdiff_nn:0≤((m:X)+1)/((m:X)+1 - 3*d)*P - 1:=by nlinarith [hPb.1]
     have hdiff_le:((m:X)+1)/((m:X)+1 - 3*d)*P - 1≤10*d:=by
       have h1:((m:X)+1)/((m:X)+1 - 3*d) - 1=3*d/((m:X)+1 - 3*d):=by
         field_simp [show (m:X)+1 - 3*d≠0 by linarith];ring
       have h2:3*d/((m:X)+1 - 3*d)≤4*d:=by
         rw [div_le_iff₀ (by linarith)];nlinarith [hd.1]
       have h3:((m:X)+1)/((m:X)+1 - 3*d)≤1+4*d:=by linarith
       nlinarith [hPb.2,hd.1,hd.2]
     have heq:(W_term x d m*(((m:X)+1)/((m:X)+1 - 3*d)*P) - W_term x d m)/d =
         W_term x d m*((((m:X)+1)/((m:X)+1 - 3*d)*P - 1)/d):=by ring
     rw [heq,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hW_pos.le (div_nonneg hdiff_nn hd.1.le))]
     have hq:(((m:X)+1)/((m:X)+1 - 3*d)*P - 1)/d≤10:=by
       rw [div_le_iff₀ hd.1];linarith
     calc W_term x d m*((((m:X)+1)/((m:X)+1 - 3*d)*P - 1)/d)
         ≤ (3*((m:X)+1)^(-(5/4:X)))*10:=mul_le_mul hW_le hq (div_nonneg hdiff_nn hd.1.le) (by positivity)
       _ = 30*((m:X)+1)^(-(5/4:X)):=by ring
 simpa only [mul_div_assoc,tsum_mul_left] using hlim
def W_term_zero_succ (x:X) (m:ℕ) :
   W_term x 0 (m+1)*(2*(m:X)+4)*(2*(m:X)+3) =
   W_term x 0 m*((2*(m:X)+2)^2 - 16*x^2):=by
 unfold W_term
 simp only [sub_zero]
 rw [poch_succ,poch_succ,poch_succ,poch_succ,poch_succ,factorial_succ]
 push_cast
 have hf:((m+1).factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero _)
 have hp1:poch 1 m≠0:=poch_ne_zero (by norm_num) m
 have hp2:poch (1/2) (m+1)≠0:=poch_ne_zero (by norm_num) (m+1)
 have hm2:(m:X)+2≠0:=by positivity
 have hm1:(m:X)+1≠0:=by positivity
 have hm32:(m:X)+3/2≠0:=by positivity
 field_simp [hf,hp1,hp2,hm2,hm1,hm32];ring
def sin_sq_genfn {x:X} (hx0:0 < x) (hx1:x < 1/8) {θ:X} (hθ0:0≤θ) (hθ1:θ < Real.pi/2) :
   ∑' m:ℕ,W_term x 0 m*sin θ^(2*m+2)=sin (2*x*θ)^2/(2*x^2):=by
 set R:X:=(θ+Real.pi/2)/2
 have hθR:θ < R:=by dsimp [R];linarith
 have hR_pos:0 < R:=by linarith
 have hR_lt:R < Real.pi/2:=by dsimp [R];linarith
 set s:X:=sin R
 have hs0:0 < s:=sin_pos_of_pos_of_lt_pi hR_pos (by linarith)
 have hs1:s < 1:=by
   have hlt:=Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl hR_lt
   rwa [Real.sin_pi_div_two] at hlt
 have hsin_le:∀ t∈Ioo (-R) R,|sin t| ≤ s:=fun t ht=>by
   by_cases ht0:0 ≤ t
   · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [ht.2,pi_pos]))]
     exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hR_lt.le ht.2.le
   · push_neg at ht0
     have hmt:0≤-t:=by linarith
     rw [show |sin t| = sin (-t) by
       rw [← abs_neg,← Real.sin_neg,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hmt (by linarith [ht.1,pi_pos]))]]
     exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hR_lt.le (by linarith [ht.1])
 have hW_le3:∀ m:ℕ,W_term x 0 m≤3:=fun m=>by
   have h:=W_term_le_bound hx0.le hx1.le le_rfl (by norm_num) m
   have hr:((m:X)+1)^(-(5/4:X))≤1 :=
     Real.rpow_le_one_of_one_le_of_nonpos (by linarith [cast_nonneg (α:=X) m]) (by norm_num)
   linarith
 have hgeom:∀ k:ℕ,Summable (fun m:ℕ=>((2*(m:X)+2)^k)*s^(2*m)):=fun k=>by
   have hs2:s^2 < 1:=by nlinarith
   have h0:=summable_pow_mul_geometric_of_norm_lt_one k (show ‖s^2‖ < 1 by
     rw [Real.norm_eq_abs,abs_of_pos (pow_pos hs0 2)];exact hs2)
   refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun m=>?_)
     ((h0.add (summable_geometric_of_lt_one (pow_nonneg hs0.le 2) hs2)).mul_left ((4:X)^k))
   have hbase:(2*(m:X)+2)^k≤(4:X)^k*((m:X)^k+1):=by
     by_cases hm:m=0
     · subst hm;simp only [Nat.cast_zero,mul_zero,zero_add]
       by_cases hk0:k=0
       · subst hk0;norm_num
       · rw [zero_pow hk0,zero_add,mul_one];exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
     · have hm1:(1:X) ≤ m:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
       calc (2*(m:X)+2)^k≤(4*(m:X))^k:=pow_le_pow_left₀ (by positivity) (by linarith) k
         _ = (4:X)^k*(m:X)^k:=mul_pow 4 (m:X) k
         _≤(4:X)^k*((m:X)^k+1):=by nlinarith [pow_nonneg (by norm_num:(0:X)≤4) k]
   have hpow:s^(2*m)=(s^2)^m:=by rw [pow_mul]
   rw [hpow];nlinarith [pow_nonneg (pow_nonneg hs0.le 2) m]
 let F:X → X:=fun t=>∑' m:ℕ,W_term x 0 m*sin t^(2*m+2)
 let F':X → X:=fun t=>∑' m:ℕ,W_term x 0 m*((2*(m:X)+2)*sin t^(2*m+1)*cos t)
 let F'':X → X:=fun t=>∑' m:ℕ,W_term x 0 m *
   ((2*(m:X)+2)*(2*(m:X)+1)*sin t^(2*m) -
    (2*(m:X)+2)^2*sin t^(2*m+2))
 have hF_deriv:∀ t∈Ioo (-R) R,HasDerivAt F (F' t) t:=fun t ht=>by
   refine hasDerivAt_tsum_of_isPreconnected
     (g:=fun (m:ℕ) y=>W_term x 0 m*sin y^(2*m+2))
     (g':=fun (m:ℕ) y=>W_term x 0 m*((2*(m:X)+2)*sin y^(2*m+1)*cos y))
     (u:=fun (m:ℕ)=>3*((2*(m:X)+2)^1*s^(2*m)))
     (t:=Ioo (-R) R) (y:=t)
     ((hgeom 1).mul_left 3) isOpen_Ioo isPreconnected_Ioo
     (fun m y _=>by
       have h1:=((hasDerivAt_sin y).pow (2*m+2)).const_mul (W_term x 0 m)
       exact h1.congr_deriv (by push_cast;ring))
     (fun m y hy=>by
       have hWnn:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
       rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hWnn,abs_mul,abs_mul,abs_of_pos (by positivity:0 < 2*(m:X)+2),abs_pow]
       have hsin_m : |sin y| ^ (2*m+1) ≤ s^(2*m):=by
         calc |sin y| ^ (2*m+1) ≤ s^(2*m+1):=pow_le_pow_left₀ (abs_nonneg _) (hsin_le y hy) _
           _ = s^(2*m)*s:=pow_succ s (2*m)
           _ ≤ s^(2*m)*1:=mul_le_mul_of_nonneg_left hs1.le (pow_nonneg hs0.le _)
           _ = s^(2*m):=mul_one _
       have hcos : |cos y| ≤ 1:=Real.abs_cos_le_one y
       have h1:(2*(m:X)+2) * |sin y| ^ (2*m+1) * |cos y| ≤
           (2*(m:X)+2)*s^(2*m):=by
         calc (2*(m:X)+2) * |sin y| ^ (2*m+1) * |cos y|
             ≤ (2*(m:X)+2)*s^(2*m)*1 :=
               mul_le_mul (mul_le_mul_of_nonneg_left hsin_m (by positivity)) hcos (abs_nonneg _) (by positivity)
           _ = (2*(m:X)+2)*s^(2*m):=mul_one _
       simpa [pow_one] using mul_le_mul (hW_le3 m) h1 (by positivity) (by norm_num))
     (y₀:=0) ⟨neg_lt_zero.mpr hR_pos,hR_pos⟩ (by simp) ht
 have hF'_deriv:∀ t∈Ioo (-R) R,HasDerivAt F' (F'' t) t:=fun t ht=>by
   refine hasDerivAt_tsum_of_isPreconnected
     (g:=fun (m:ℕ) y=>W_term x 0 m*((2*(m:X)+2)*sin y^(2*m+1)*cos y))
     (g':=fun (m:ℕ) y=>W_term x 0 m *
       ((2*(m:X)+2)*(2*(m:X)+1)*sin y^(2*m) -
        (2*(m:X)+2)^2*sin y^(2*m+2)))
     (u:=fun (m:ℕ)=>6*((2*(m:X)+2)^2*s^(2*m)))
     (t:=Ioo (-R) R) (y:=t)
     ((hgeom 2).mul_left 6) isOpen_Ioo isPreconnected_Ioo
     (fun m y _=>by
       have hd1:=((hasDerivAt_sin y).pow (2*m+1)).const_mul (2*(m:X)+2)
       have hd2:=(hd1.mul (Real.hasDerivAt_cos y)).const_mul (W_term x 0 m)
       refine hd2.congr_deriv ?_
       have hcs:cos y^2=1 - sin y^2:=by linarith [sin_sq_add_cos_sq y]
       push_cast
       have hpow:sin y^(2*m+2)=sin y^(2*m)*sin y^2:=by rw [pow_add]
       have hpow1:sin y^(2*m+1)*sin y=sin y^(2*m+2):=by rw [← pow_succ]
       calc W_term x 0 m *
             ((2*(m:X)+2)*((2*(m:X)+1)*sin y^(2*m)*cos y)*cos y +
               (2*(m:X)+2)*sin y^(2*m+1)*-sin y)
           = W_term x 0 m*((2*(m:X)+2)*(2*(m:X)+1)*sin y^(2*m)*cos y^2 -
               (2*(m:X)+2)*(sin y^(2*m+1)*sin y)):=by ring
         _ = W_term x 0 m*((2*(m:X)+2)*(2*(m:X)+1)*sin y^(2*m)*(1 - sin y^2) -
               (2*(m:X)+2)*(sin y^(2*m)*sin y^2)):=by rw [hcs,hpow1,hpow]
         _ = W_term x 0 m*((2*(m:X)+2)*(2*(m:X)+1)*sin y^(2*m) -
               (2*(m:X)+2)^2*(sin y^(2*m)*sin y^2)):=by ring
         _ = W_term x 0 m*((2*(m:X)+2)*(2*(m:X)+1)*sin y^(2*m) -
               (2*(m:X)+2)^2*sin y^(2*m+2)):=by rw [← hpow])
     (fun m y hy=>by
       have hWnn:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
       rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hWnn]
       have habs : |(2*(m:X)+2)*(2*(m:X)+1)*sin y^(2*m) -
           (2*(m:X)+2)^2*sin y^(2*m+2)| ≤
           2*(2*(m:X)+2)^2*s^(2*m):=by
         have hs_m : |sin y| ^ (2*m) ≤ s^(2*m):=pow_le_pow_left₀ (abs_nonneg _) (hsin_le y hy) _
         have hs_m2 : |sin y| ^ (2*m+2) ≤ s^(2*m):=by
           calc |sin y| ^ (2*m+2) ≤ s^(2*m+2):=pow_le_pow_left₀ (abs_nonneg _) (hsin_le y hy) _
             _ = s^(2*m)*s^2:=by rw [pow_add]
             _ ≤ s^(2*m)*1:=mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hs0.le _)
             _ = s^(2*m):=mul_one _
         have htri:=abs_sub ((2*(m:X)+2)*(2*(m:X)+1)*sin y^(2*m))
           ((2*(m:X)+2)^2*sin y^(2*m+2))
         rw [abs_mul,abs_mul,abs_of_pos (by positivity:0 < 2*(m:X)+2),
             abs_of_pos (by positivity:0 < 2*(m:X)+1),abs_pow,
             abs_mul,abs_of_pos (by positivity:0 < (2*(m:X)+2)^2),abs_pow] at htri
         have h21:(2*(m:X)+2)*(2*(m:X)+1)≤(2*(m:X)+2)^2:=by nlinarith [cast_nonneg (α:=X) m]
         have hA:=mul_le_mul h21 hs_m (by positivity) (by positivity)
         have hB:=mul_le_mul_of_nonneg_left hs_m2 (by positivity:(0:X)≤(2*(m:X)+2)^2)
         linarith
       have hmul:=mul_le_mul (hW_le3 m) habs (abs_nonneg _) (by norm_num)
       linarith)
     (y₀:=0) ⟨neg_lt_zero.mpr hR_pos,hR_pos⟩ (by simp) ht
 have hF_ode:∀ t∈Ioo (-R) R,F'' t+16*x^2*F t=4:=fun t ht=>by
   have hsum1:Summable (fun m:ℕ=>W_term x 0 m*((2*(m:X)+2)*(2*(m:X)+1)*sin t^(2*m))):=by
     refine Summable.of_norm_bounded ((hgeom 2).mul_left 3) (fun m=>?_)
     have hWnn:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hWnn,abs_mul,abs_mul,
         abs_of_pos (by positivity:0 < 2*(m:X)+2),abs_of_pos (by positivity:0 < 2*(m:X)+1),abs_pow]
     have hs_m : |sin t| ^ (2*m) ≤ s^(2*m):=pow_le_pow_left₀ (abs_nonneg _) (hsin_le t ht) _
     have h1:(2*(m:X)+2)*(2*(m:X)+1) * |sin t| ^ (2*m)≤(2*(m:X)+2)^2*s^(2*m) :=
       mul_le_mul (by nlinarith [cast_nonneg (α:=X) m]) hs_m (by positivity) (by positivity)
     exact mul_le_mul (hW_le3 m) h1 (by positivity) (by norm_num)
   have hsum2:Summable (fun m:ℕ=>W_term x 0 m*((2*(m:X)+2)^2*sin t^(2*m+2))):=by
     refine Summable.of_norm_bounded ((hgeom 2).mul_left 3) (fun m=>?_)
     have hWnn:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hWnn,abs_mul,
         abs_of_pos (by positivity:0 < (2*(m:X)+2)^2),abs_pow]
     have hs_m2 : |sin t| ^ (2*m+2) ≤ s^(2*m):=by
       calc |sin t| ^ (2*m+2) ≤ s^(2*m+2):=pow_le_pow_left₀ (abs_nonneg _) (hsin_le t ht) _
         _ = s^(2*m)*s^2:=by rw [pow_add]
         _ ≤ s^(2*m)*1:=mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hs0.le _)
         _ = s^(2*m):=mul_one _
     have h1:(2*(m:X)+2)^2 * |sin t| ^ (2*m+2)≤(2*(m:X)+2)^2*s^(2*m) :=
       mul_le_mul_of_nonneg_left hs_m2 (by positivity)
     exact mul_le_mul (hW_le3 m) h1 (by positivity) (by norm_num)
   have hsumF:Summable (fun m:ℕ=>W_term x 0 m*sin t^(2*m+2)):=by
     refine Summable.of_norm_bounded ((hgeom 0).mul_left 3) (fun m=>?_)
     have hWnn:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hWnn,abs_pow]
     have hs_m2 : |sin t| ^ (2*m+2) ≤ s^(2*m):=by
       calc |sin t| ^ (2*m+2) ≤ s^(2*m+2):=pow_le_pow_left₀ (abs_nonneg _) (hsin_le t ht) _
         _ = s^(2*m)*s^2:=by rw [pow_add]
         _ ≤ s^(2*m)*1:=mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hs0.le _)
         _ = s^(2*m):=mul_one _
     simpa using mul_le_mul (hW_le3 m) hs_m2 (by positivity) (by norm_num)
   have hF''_eq:F'' t=(∑' m:ℕ,W_term x 0 m*((2*(m:X)+2)*(2*(m:X)+1)*sin t^(2*m))) -
       (∑' m:ℕ,W_term x 0 m*((2*(m:X)+2)^2*sin t^(2*m+2))):=by
     dsimp only [F''];rw [← hsum1.tsum_sub hsum2]
     refine tsum_congr (fun m=>by ring)
   rw [hF''_eq,hsum1.tsum_eq_zero_add]
   have h0:W_term x 0 0*((2*((0:ℕ):X)+2)*(2*((0:ℕ):X)+1)*sin t^(2*0))=4:=by
     unfold W_term;simp [poch];norm_num
   rw [h0]
   have hshift:(∑' m:ℕ,W_term x 0 (m+1)*((2*((m+1:ℕ):X)+2)*(2*((m+1:ℕ):X)+1)*sin t^(2*(m+1)))) =
       (∑' m:ℕ,W_term x 0 m*(((2*(m:X)+2)^2 - 16*x^2)*sin t^(2*m+2))):=by
     refine tsum_congr (fun m=>?_)
     have hrec:=W_term_zero_succ x m
     have hpow:2*(m+1)=2*m+2:=by ring
     rw [hpow];push_cast
     have h1:W_term x 0 (m+1)*((2*((m:X)+1)+2)*(2*((m:X)+1)+1)*sin t^(2*m+2)) =
         (W_term x 0 (m+1)*(2*(m:X)+4)*(2*(m:X)+3))*sin t^(2*m+2):=by ring
     rw [h1,hrec];ring
   rw [hshift]
   have hsub:(∑' m:ℕ,W_term x 0 m*(((2*(m:X)+2)^2 - 16*x^2)*sin t^(2*m+2))) =
       (∑' m:ℕ,W_term x 0 m*((2*(m:X)+2)^2*sin t^(2*m+2))) -
       16*x^2*F t:=by
     dsimp only [F];rw [← tsum_mul_left,← hsum2.tsum_sub (hsumF.mul_left (16*x^2))]
     refine tsum_congr (fun m=>by ring)
   rw [hsub];ring
 let G:X → X:=fun t=>F t - sin (2*x*t)^2/(2*x^2)
 let G':X → X:=fun t=>F' t - sin (4*x*t)/x
 let E:X → X:=fun t=>G' t^2+16*x^2*G t^2
 have hE_deriv:∀ t∈Ioo (-R) R,HasDerivAt E 0 t:=fun t ht=>by
   have hG:HasDerivAt G (G' t) t:=by
     have h1:HasDerivAt (fun y:X=>sin (2*x*y)^2/(2*x^2)) (sin (4*x*t)/x) t:=by
       have ha:HasDerivAt (fun y:X=>2*x*y) (2*x) t:=by
         simpa using (hasDerivAt_id t).const_mul (2*x)
       have hb:=((hasDerivAt_sin (2*x*t)).comp t ha).pow 2
       have hc:=hb.div_const (2*x^2)
       refine hc.congr_deriv ?_
       have hsin2:sin (4*x*t)=2*sin (2*x*t)*cos (2*x*t):=by
         have:=Real.sin_two_mul (2*x*t);convert this using 2;ring
       simp only [Function.comp_apply];rw [hsin2];field_simp [hx0.ne'];ring
     exact (hF_deriv t ht).sub h1
   have hG':HasDerivAt G' (-16*x^2*G t) t:=by
     have h1:HasDerivAt (fun y:X=>sin (4*x*y)/x) (4*cos (4*x*t)) t:=by
       have ha:HasDerivAt (fun y:X=>4*x*y) (4*x) t:=by
         simpa using (hasDerivAt_id t).const_mul (4*x)
       have hb:=((hasDerivAt_sin (4*x*t)).comp t ha).div_const x
       exact hb.congr_deriv (by field_simp [hx0.ne'])
     have h2:=(hF'_deriv t ht).sub h1
     refine h2.congr_deriv ?_
     have hcos:4*cos (4*x*t)=4 - 8*sin (2*x*t)^2:=by
       have:=Real.cos_two_mul' (2*x*t)
       have hsc:=sin_sq_add_cos_sq (2*x*t)
       have h4:4*x*t=2*(2*x*t):=by ring
       rw [h4,this];linarith
     have hode:=hF_ode t ht
     have h16:16*x^2*(sin (2*x*t)^2/(2*x^2))=8*sin (2*x*t)^2:=by
       field_simp [hx0.ne'];ring
     dsimp only [G]
     linarith
   have hE:=(hG'.pow 2).add ((hG.pow 2).const_mul (16*x^2))
   exact hE.congr_deriv (by ring)
 have hE_const:E θ=E 0:=by
   by_cases hθz:θ=0
   · rw [hθz]
   · have hθpos:0 < θ:=lt_of_le_of_ne hθ0 (Ne.symm hθz)
     obtain ⟨c,hc,hslope⟩:=exists_deriv_eq_slope E hθpos
       (fun t ht=>(hE_deriv t ⟨by linarith [ht.1],by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
       (fun t ht=>(hE_deriv t ⟨by linarith [ht.1],by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt)
     rw [(hE_deriv c ⟨by linarith [hc.1],by linarith [hc.2]⟩).deriv] at hslope
     have h0:(E θ - E 0)/(θ - 0)=0:=hslope.symm
     rw [div_eq_zero_iff] at h0
     linarith [h0.resolve_right (by linarith)]
 have hE0:E 0=0:=by
   dsimp only [E,G,G',F,F']
   simp
 rw [hE0] at hE_const
 have hGθ:G θ=0:=by
   dsimp only [E] at hE_const
   have hsq1:0 ≤ G' θ^2:=sq_nonneg _
   have hsq2:0≤16*x^2*G θ^2:=by positivity
   have hzero:16*x^2*G θ^2=0:=by linarith
   have hG2:G θ^2=0:=(mul_eq_zero.mp hzero).resolve_left (by positivity)
   exact eq_zero_of_pow_eq_zero hG2
 exact sub_eq_zero.mp hGθ
def tsum_W_zero_div_eq_integral {x:X} (hx0:0 < x) (hx1:x < 1/8) :
   3*(∑' m:ℕ,W_term x 0 m/((m:X)+1)) =
   (3/x^2)*∫ θ in Ioo (0:X) (Real.pi/2),
     sin (2*x*θ)^2*(cos θ/sin θ):=by
 have hsin_pos:∀ θ∈Ioo (0:X) (Real.pi/2),0 < sin θ:=fun θ hθ =>
   sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos])
 have hcos_pos:∀ θ∈Ioo (0:X) (Real.pi/2),0 < cos θ:=fun θ hθ =>
   cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
 have hterm_int:∀ m:ℕ,
     ∫⁻ θ in Ioo (0:X) (Real.pi/2),
       ofReal (W_term x 0 m*sin θ^(2*m+1)*cos θ) =
     ofReal (W_term x 0 m/(2*(m:X)+2)):=fun m=>by
   have hint_eq:∫ θ in Ioo (0:X) (Real.pi/2),
       W_term x 0 m*sin θ^(2*m+1)*cos θ=W_term x 0 m/(2*(m:X)+2):=by
     rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
         ← intervalIntegral.integral_of_le (by positivity:(0:X) ≤ Real.pi/2)]
     have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt
       (a:=0) (b:=Real.pi/2)
       (f:=fun θ=>W_term x 0 m*sin θ^(2*m+2)/(2*(m:X)+2))
       (f':=fun θ=>W_term x 0 m*sin θ^(2*m+1)*cos θ)
       (fun θ _=>by
         have h1:=(((hasDerivAt_sin θ).pow (2*m+2)).const_mul (W_term x 0 m)).div_const (2*(m:X)+2)
         exact h1.congr_deriv (by push_cast;field_simp [show (2*(m:X)+2)≠0 by positivity]))
       ((by fun_prop:Continuous (fun θ=>W_term x 0 m*sin θ^(2*m+1)*cos θ)).intervalIntegrable 0 (Real.pi/2))
     rw [hftc];simp [Real.sin_pi_div_two]
   have hnn:∀ θ∈Ioo (0:X) (Real.pi/2),0 ≤ W_term x 0 m*sin θ^(2*m+1)*cos θ :=
     fun θ hθ=>by
       have hW:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
       have hs:=(hsin_pos θ hθ).le
       have hc:=(hcos_pos θ hθ).le
       positivity
   rw [← hint_eq,← ofReal_integral_eq_lintegral_ofReal]
   · exact ((by fun_prop:Continuous (fun θ=>W_term x 0 m*sin θ^(2*m+1)*cos θ)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
   · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn)
 have htsum_eq:∫⁻ θ in Ioo (0:X) (Real.pi/2),
     ofReal (sin (2*x*θ)^2/(2*x^2)*(cos θ/sin θ)) =
     ∑' m:ℕ,ofReal (W_term x 0 m/(2*(m:X)+2)):=by
   simp_rw [← hterm_int]
   rw [← lintegral_tsum (fun m=>by fun_prop)]
   refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ=>?_)
   have hW_nn:∀ m:ℕ,0 ≤ W_term x 0 m*sin θ^(2*m+1)*cos θ:=fun m=>by
     have hW:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
     have hs:=(hsin_pos θ hθ).le
     have hc:=(hcos_pos θ hθ).le
     positivity
   have hsum_m:Summable (fun m:ℕ=>W_term x 0 m*sin θ^(2*m+1)*cos θ):=by
     have hW_sum:Summable (fun m:ℕ=>W_term x 0 m) :=
       Summable.of_nonneg_of_le (fun m=>(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le)
         (fun m=>W_term_le_bound hx0.le hx1.le le_rfl (by norm_num) m)
         (summable_rpow_neg_five_fourths.mul_left 3)
     refine Summable.of_nonneg_of_le hW_nn (fun m=>?_) hW_sum
     have hs1:sin θ^(2*m+1)≤1:=pow_le_one₀ (hsin_pos θ hθ).le (Real.sin_le_one θ)
     have hc1:cos θ≤1:=cos_le_one θ
     have hW:=(W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le
     have hsc:sin θ^(2*m+1)*cos θ≤1:=by
       nlinarith [pow_nonneg (hsin_pos θ hθ).le (2*m+1),(hcos_pos θ hθ).le]
     calc W_term x 0 m*sin θ^(2*m+1)*cos θ
         = W_term x 0 m*(sin θ^(2*m+1)*cos θ):=by ring
       _ ≤ W_term x 0 m*1:=mul_le_mul_of_nonneg_left hsc hW
       _ = W_term x 0 m:=mul_one _
   rw [← ofReal_tsum_of_nonneg hW_nn hsum_m]
   congr 1
   have hgen:=sin_sq_genfn hx0 hx1 hθ.1.le hθ.2
   have hrew:(∑' m:ℕ,W_term x 0 m*sin θ^(2*m+1)*cos θ) =
       (∑' m:ℕ,W_term x 0 m*sin θ^(2*m+2))*(cos θ/sin θ):=by
     rw [← tsum_mul_right]
     refine tsum_congr (fun m=>?_)
     have hsne:sin θ≠0:=(hsin_pos θ hθ).ne'
     have hp:sin θ^(2*m+2)=sin θ^(2*m+1)*sin θ:=pow_succ _ _
     rw [hp];field_simp [hsne]
   rw [hrew,hgen]
 have hsum_rhs:Summable (fun m:ℕ=>W_term x 0 m/(2*(m:X)+2)) :=
   Summable.of_nonneg_of_le
     (fun m=>div_nonneg (W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le (by positivity))
     (fun m=>by
       have h1:=W_term_le_bound hx0.le hx1.le le_rfl (by norm_num) m
       calc W_term x 0 m/(2*(m:X)+2) ≤ W_term x 0 m/1 :=
             div_le_div_of_nonneg_left (W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le (by norm_num) (by linarith [cast_nonneg (α:=X) m])
         _ = W_term x 0 m:=div_one _
         _≤3*((m:X)+1)^(-(5/4:X)):=h1)
     (summable_rpow_neg_five_fourths.mul_left 3)
 rw [← ofReal_tsum_of_nonneg
     (fun m=>div_nonneg (W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le (by positivity)) hsum_rhs] at htsum_eq
 have hint_lhs:IntegrableOn (fun θ:X=>sin (2*x*θ)^2/(2*x^2)*(cos θ/sin θ))
     (Ioo 0 (Real.pi/2)) volume:=by
   refine Integrable.mono' (integrableOn_const (C:=(4*Real.pi:X)) (hs:=measure_Ioo_lt_top.ne))
     (by fun_prop) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>?_))
   have hsin_lb:θ/2 ≤ sin θ:=by
     have h1:=mul_le_sin hθ.1.le hθ.2.le
     have h2:(1/2:X)≤2/Real.pi:=by
       rw [div_le_div_iff₀ (by norm_num) pi_pos];linarith [pi_lt_four]
     nlinarith [hθ.1]
   have hsin2 : |sin (2*x*θ)| ≤ 2*x*θ:=by
     calc |sin (2*x*θ)| ≤ |2*x*θ|:=Real.abs_sin_le_abs
       _ = 2*x*θ:=abs_of_pos (mul_pos (mul_pos (by norm_num) hx0) hθ.1)
   have hnn:0 ≤ sin (2*x*θ)^2/(2*x^2)*(cos θ/sin θ):=by
     have hs:=(hsin_pos θ hθ).le;have hc:=(hcos_pos θ hθ).le;positivity
   rw [Real.norm_eq_abs,abs_of_nonneg hnn]
   have h1:sin (2*x*θ)^2≤(2*x*θ)^2:=by
     rw [← sq_abs (sin (2*x*θ))];exact pow_le_pow_left₀ (abs_nonneg _) hsin2 2
   have h2:sin (2*x*θ)^2/(2*x^2)≤2*θ^2:=by
     rw [div_le_iff₀ (by positivity)];linarith
   have h3:cos θ/sin θ≤2/θ:=by
     rw [div_le_div_iff₀ (hsin_pos θ hθ) hθ.1]
     nlinarith [cos_le_one θ,hθ.1]
   calc sin (2*x*θ)^2/(2*x^2)*(cos θ/sin θ)
       ≤ (2*θ^2)*(2/θ) :=
         mul_le_mul h2 h3 (div_nonneg (hcos_pos θ hθ).le (hsin_pos θ hθ).le) (by positivity)
     _ = 4*θ:=by field_simp [hθ.1.ne'];ring
     _≤4*Real.pi:=by linarith [hθ.2,pi_pos]
 rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
     ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
       have hs:=(hsin_pos θ hθ).le;have hc:=(hcos_pos θ hθ).le;positivity))] at htsum_eq
 have heq:=(ENNReal.ofReal_eq_ofReal_iff
   (setIntegral_nonneg measurableSet_Ioo fun θ hθ=>by
     have hs:=(hsin_pos θ hθ).le;have hc:=(hcos_pos θ hθ).le;positivity)
   (tsum_nonneg fun m=>div_nonneg (W_term_pos hx0.le hx1.le le_rfl (by norm_num) m).le (by positivity))).mp htsum_eq
 have hlhs_mul:(3:X)*(∑' m:ℕ,W_term x 0 m/((m:X)+1)) =
     6*(∑' m:ℕ,W_term x 0 m/(2*(m:X)+2)):=by
   rw [← tsum_mul_left,← tsum_mul_left]
   refine tsum_congr (fun m=>?_)
   field_simp [show (m:X)+1≠0 by positivity,show 2*(m:X)+2≠0 by positivity];ring
 have hrhs_mul:(3/x^2)*(∫ θ in Ioo (0:X) (Real.pi/2),
     sin (2*x*θ)^2*(cos θ/sin θ)) =
     6*(∫ θ in Ioo (0:X) (Real.pi/2),
       sin (2*x*θ)^2/(2*x^2)*(cos θ/sin θ)):=by
   rw [← integral_const_mul,← integral_const_mul]
   refine setIntegral_congr_fun measurableSet_Ioo (fun θ _=>by field_simp [hx0.ne'];ring)
 rw [hlhs_mul,hrhs_mul,heq]
def radial_log_cos_series {r θ:X} (hr0:0 ≤ r) (hr1:r < 1) :
   -(1/2:X)*log (1 - 2*r*cos (2*θ)+r^2) =
   ∑' m:ℕ,r^(m+1)/((m:X)+1)*cos (2*((m:X)+1)*θ):=by
 set R:X:=(r+1)/2
 have hrR:r < R:=by dsimp [R];linarith
 have hR_pos:0 < R:=by linarith
 have hR1:R < 1:=by dsimp [R];linarith
 have hquad_pos:∀ y∈Ioo (-R) R,0 < 1 - 2*y*cos (2*θ)+y^2:=fun y hy=>by
   have h1:1 - 2*y*cos (2*θ)+y^2=(y - cos (2*θ))^2+sin (2*θ)^2:=by
     nlinarith [sin_sq_add_cos_sq (2*θ)]
   have hy1 : |y| < 1:=abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
   have hc : |cos (2*θ)| ≤ 1:=Real.abs_cos_le_one _
   have h2:(1 - |y|)^2≤1 - 2*y*cos (2*θ)+y^2:=by
     have:y*cos (2*θ) ≤ |y| * 1:=by
       calc y*cos (2*θ) ≤ |y*cos (2*θ)|:=le_abs_self _
         _ = |y| * |cos (2*θ)|:=abs_mul _ _
         _ ≤ |y| * 1:=mul_le_mul_of_nonneg_left hc (abs_nonneg _)
     nlinarith [sq_abs y]
   nlinarith [h2,sq_pos_of_pos (show 0 < 1 - |y| by linarith)]
 have hgeom_cos:∀ y∈Ioo (-R) R,
     ∑' m:ℕ,y^m*cos (2*((m:X)+1)*θ) =
     (cos (2*θ) - y)/(1 - 2*y*cos (2*θ)+y^2):=fun y hy=>by
   set w:ℂ:=Complex.exp (↑(2*θ)*Complex.I)
   set z:ℂ:=(y:ℂ)*w
   have hw_norm:‖w‖=1:=Complex.norm_exp_ofReal_mul_I (2*θ)
   have hz_norm:‖z‖ < 1:=by
     rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hw_norm,mul_one]
     exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
   have hgs:=hasSum_geometric_of_norm_lt_one hz_norm
   have hre:=Complex.reCLM.hasSum (hgs.mul_left w)
   have hterm:∀ m:ℕ,(w*z^m).re=y^m*cos (2*((m:X)+1)*θ):=fun m=>by
     have h1:w*z^m=(y:ℂ)^m*Complex.exp (↑(2*((m:X)+1)*θ)*Complex.I):=by
       dsimp only [z,w]
       rw [mul_pow,← mul_assoc,mul_comm w ((y:ℂ)^m),mul_assoc,← Complex.exp_nat_mul,← Complex.exp_add]
       congr 1;push_cast;ring
     rw [h1,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
   have htsum_eq:(∑' m:ℕ,y^m*cos (2*((m:X)+1)*θ))=(w*(1 - z)⁻¹).re:=by
     have:=hre.tsum_eq
     simpa [Complex.reCLM_apply,hterm] using this
   rw [htsum_eq]
   have hden_pos:=hquad_pos y hy
   have h1z_re:(1 - z).re=1 - y*cos (2*θ):=by
     dsimp only [z,w]
     rw [Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
   have h1z_im:(1 - z).im=-(y*sin (2*θ)):=by
     dsimp only [z,w]
     rw [Complex.sub_im,Complex.one_im,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im,zero_sub]
   have hnormSq:Complex.normSq (1 - z)=1 - 2*y*cos (2*θ)+y^2:=by
     rw [Complex.normSq_apply,h1z_re,h1z_im]
     nlinarith [sin_sq_add_cos_sq (2*θ)]
   have hw_re:w.re=cos (2*θ):=Complex.exp_ofReal_mul_I_re (2*θ)
   have hw_im:w.im=sin (2*θ):=Complex.exp_ofReal_mul_I_im (2*θ)
   rw [Complex.mul_re,Complex.inv_re,Complex.inv_im,hnormSq,h1z_re,h1z_im,hw_re,hw_im]
   have hnum:cos (2*θ)*(1 - y*cos (2*θ)) - sin (2*θ)*-(-(y*sin (2*θ))) =
       cos (2*θ) - y:=by
     calc cos (2*θ)*(1 - y*cos (2*θ)) - sin (2*θ)*-(-(y*sin (2*θ)))
         = cos (2*θ) - y*(sin (2*θ)^2+cos (2*θ)^2):=by ring
       _ = cos (2*θ) - y:=by rw [sin_sq_add_cos_sq (2*θ),mul_one]
   calc cos (2*θ)*((1 - y*cos (2*θ))/(1 - 2*y*cos (2*θ)+y^2)) -
           sin (2*θ)*(-(-(y*sin (2*θ)))/(1 - 2*y*cos (2*θ)+y^2))
       = (cos (2*θ)*(1 - y*cos (2*θ)) - sin (2*θ)*-(-(y*sin (2*θ)))) /
           (1 - 2*y*cos (2*θ)+y^2):=by ring
     _ = (cos (2*θ) - y)/(1 - 2*y*cos (2*θ)+y^2):=by rw [hnum]
 let g:X → X:=fun y=>-(1/2:X)*log (1 - 2*y*cos (2*θ)+y^2) -
   ∑' m:ℕ,y^(m+1)/((m:X)+1)*cos (2*((m:X)+1)*θ)
 have hg_deriv:∀ y∈Ioo (-R) R,HasDerivAt g 0 y:=fun y hy=>by
   have h1:HasDerivAt (fun t:X=>-(1/2:X)*log (1 - 2*t*cos (2*θ)+t^2))
       ((cos (2*θ) - y)/(1 - 2*y*cos (2*θ)+y^2)) y:=by
     have hq:HasDerivAt (fun t:X=>1 - 2*t*cos (2*θ)+t^2)
         (-2*cos (2*θ)+2*y) y:=by
       have ha:HasDerivAt (fun t:X=>1 - 2*t*cos (2*θ)) (-2*cos (2*θ)) y:=by
         have:=(((hasDerivAt_id y).const_mul (2:X)).mul_const (cos (2*θ))).const_sub 1
         exact this.congr_deriv (by ring)
       exact (ha.add (hasDerivAt_pow 2 y)).congr_deriv (by ring)
     have hl:=(hq.log (hquad_pos y hy).ne').const_mul (-(1/2:X))
     exact hl.congr_deriv (by field_simp [(hquad_pos y hy).ne'];ring)
   have h2:HasDerivAt (fun t:X=>∑' m:ℕ,t^(m+1)/((m:X)+1)*cos (2*((m:X)+1)*θ))
       (∑' m:ℕ,y^m*cos (2*((m:X)+1)*θ)) y:=by
     refine hasDerivAt_tsum_of_isPreconnected
       (g:=fun (m:ℕ) t=>t^(m+1)/((m:X)+1)*cos (2*((m:X)+1)*θ))
       (g':=fun (m:ℕ) t=>t^m*cos (2*((m:X)+1)*θ))
       (u:=fun (m:ℕ)=>R^m) (t:=Ioo (-R) R) (y:=y)
       (summable_geometric_of_lt_one hR_pos.le hR1) isOpen_Ioo isPreconnected_Ioo
       (fun m t _=>by
         have hd:=(((hasDerivAt_pow (m+1) t).div_const ((m:X)+1)).mul_const (cos (2*((m:X)+1)*θ)))
         exact hd.congr_deriv (by push_cast;field_simp [show (m:X)+1≠0 by positivity]))
       (fun m t ht=>by
         rw [Real.norm_eq_abs,abs_mul,abs_pow]
         have htR : |t| ≤ R:=abs_le.mpr ⟨ht.1.le,ht.2.le⟩
         calc |t| ^ m * |cos (2*((m:X)+1)*θ)|
             ≤ R^m*1:=mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) htR m) (Real.abs_cos_le_one _) (abs_nonneg _) (pow_nonneg hR_pos.le m)
           _ = R^m:=mul_one _)
       (y₀:=0) ⟨neg_lt_zero.mpr hR_pos,hR_pos⟩ (by simp) hy
   rw [hgeom_cos y hy] at h2
   exact (h1.sub h2).congr_deriv (by ring)
 have hg_const:g r=g 0:=by
   by_cases hrz:r=0
   · rw [hrz]
   · have hrpos:0 < r:=lt_of_le_of_ne hr0 (Ne.symm hrz)
     obtain ⟨c,hc,hslope⟩:=exists_deriv_eq_slope g hrpos
       (fun y hy=>(hg_deriv y ⟨by linarith [hy.1],by linarith [hy.2]⟩).continuousAt.continuousWithinAt)
       (fun y hy=>(hg_deriv y ⟨by linarith [hy.1],by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt)
     rw [(hg_deriv c ⟨by linarith [hc.1],by linarith [hc.2]⟩).deriv] at hslope
     have h0:(g r - g 0)/(r - 0)=0:=hslope.symm
     rw [div_eq_zero_iff] at h0
     linarith [h0.resolve_right (by linarith)]
 have hg0:g 0=0:=by dsimp only [g];simp
 rw [hg0] at hg_const
 exact sub_eq_zero.mp hg_const
def integral_theta_cos (m:ℕ) :
   ∫ θ in Ioo (0:X) (Real.pi/2),θ*cos (2*((m:X)+1)*θ) =
   ((-1:X)^(m+1) - 1)/(4*((m:X)+1)^2):=by
 set M:X:=(m:X)+1
 have hM:M≠0:=by positivity
 rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
     ← intervalIntegral.integral_of_le (by positivity:(0:X) ≤ Real.pi/2)]
 have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt
   (a:=0) (b:=Real.pi/2)
   (f:=fun θ=>θ*sin (2*M*θ)/(2*M)+cos (2*M*θ)/(4*M^2))
   (f':=fun θ=>θ*cos (2*M*θ))
   (fun θ _=>by
     have ha:HasDerivAt (fun t=>2*M*t) (2*M) θ:=by simpa using (hasDerivAt_id θ).const_mul (2*M)
     have h1:=(((hasDerivAt_id θ).mul ((hasDerivAt_sin (2*M*θ)).comp θ ha)).div_const (2*M))
     have h2:=(((Real.hasDerivAt_cos (2*M*θ)).comp θ ha).div_const (4*M^2))
     exact (h1.add h2).congr_deriv (by simp only [Function.comp_apply,id_eq];field_simp [hM];ring))
   ((by fun_prop:Continuous (fun θ=>θ*cos (2*M*θ))).intervalIntegrable 0 (Real.pi/2))
 rw [hftc]
 have h2M:2*M*(Real.pi/2)=((m+1:ℕ):X)*Real.pi:=by dsimp [M];push_cast;ring
 rw [h2M,Real.sin_nat_mul_pi,Real.cos_nat_mul_pi]
 simp;ring
def integral_theta_cube_cos (m:ℕ) :
   ∫ θ in Ioo (0:X) (Real.pi/2),θ^3*cos (2*((m:X)+1)*θ) =
   3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^2) -
   3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^4):=by
 set M:X:=(m:X)+1
 have hM:M≠0:=by positivity
 rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
     ← intervalIntegral.integral_of_le (by positivity:(0:X) ≤ Real.pi/2)]
 have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt
   (a:=0) (b:=Real.pi/2)
   (f:=fun θ=>θ^3*sin (2*M*θ)/(2*M) +
     3*θ^2*cos (2*M*θ)/(4*M^2) -
     6*θ*sin (2*M*θ)/(8*M^3) -
     6*cos (2*M*θ)/(16*M^4))
   (f':=fun θ=>θ^3*cos (2*M*θ))
   (fun θ _=>by
     have ha:HasDerivAt (fun t=>2*M*t) (2*M) θ:=by simpa using (hasDerivAt_id θ).const_mul (2*M)
     have hs:=(hasDerivAt_sin (2*M*θ)).comp θ ha
     have hc:=(Real.hasDerivAt_cos (2*M*θ)).comp θ ha
     have h1:=((hasDerivAt_pow 3 θ).mul hs).div_const (2*M)
     have h2:=((((hasDerivAt_pow 2 θ).const_mul 3).mul hc).div_const (4*M^2))
     have h3:=((((hasDerivAt_id θ).const_mul 6).mul hs).div_const (8*M^3))
     have h4:=((hc.const_mul 6).div_const (16*M^4))
     exact (((h1.add h2).sub h3).sub h4).congr_deriv (by simp only [Function.comp_apply,id_eq];field_simp [hM];ring))
   ((by fun_prop:Continuous (fun θ=>θ^3*cos (2*M*θ))).intervalIntegrable 0 (Real.pi/2))
 rw [hftc]
 have h2M:2*M*(Real.pi/2)=((m+1:ℕ):X)*Real.pi:=by dsimp [M];push_cast;ring
 rw [h2M,Real.sin_nat_mul_pi,Real.cos_nat_mul_pi]
 simp;field_simp [hM];ring
def radial_log_bound {r θ:X} (hr0:1/2 ≤ r) (hr1:r≤1) (hθ0:0 < θ) (hθ1:θ < Real.pi/2) :
   θ * |log (1 - 2*r*cos (2*θ)+r^2)| ≤ 8:=by
 have hsin_lb:θ/2 ≤ sin θ:=by
   have h1:=mul_le_sin hθ0.le hθ1.le
   have h2:(1/2:X)≤2/Real.pi:=by
     rw [div_le_div_iff₀ (by norm_num) pi_pos];linarith [pi_lt_four]
   nlinarith
 have hq_lb:θ^2/2≤1 - 2*r*cos (2*θ)+r^2:=by
   have hid:1 - 2*r*cos (2*θ)+r^2=(1 - r)^2+4*r*sin θ^2:=by
     have:=Real.cos_two_mul' θ
     nlinarith [sin_sq_add_cos_sq θ]
   rw [hid]
   have hsin2:θ^2/4 ≤ sin θ^2:=by nlinarith
   nlinarith [sq_nonneg (1 - r)]
 have hq_ub:1 - 2*r*cos (2*θ)+r^2≤4:=by
   have:=Real.neg_one_le_cos (2*θ);nlinarith
 have hlog_ub:log (1 - 2*r*cos (2*θ)+r^2)≤3:=by
   have hq_pos:0 < 1 - 2*r*cos (2*θ)+r^2:=by linarith [hq_lb,show (0:X) < θ^2/2 by positivity]
   calc log (1 - 2*r*cos (2*θ)+r^2) ≤ log 4:=Real.log_le_log hq_pos hq_ub
     _≤4 - 1:=Real.log_le_sub_one_of_pos (by norm_num)
     _ = 3:=by norm_num
 have hlog_lb:-(1+2/θ) ≤ log (1 - 2*r*cos (2*θ)+r^2):=by
   have h1:log (θ^2/2) ≤ log (1 - 2*r*cos (2*θ)+r^2) :=
     Real.log_le_log (by positivity) hq_lb
   have h2:-log (θ^2/2)=log 2+2*log (1/θ):=by
     rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,Real.log_div (by norm_num) hθ0.ne',Real.log_one]
     ring
   have h3:log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:X) < 2)]
   have h4:log (1/θ)≤1/θ:=by linarith [Real.log_le_sub_one_of_pos (show 0 < 1/θ by positivity)]
   have h5:2*(1/θ)=2/θ:=by ring
   linarith
 have habs : |log (1 - 2*r*cos (2*θ)+r^2)| ≤ 3+2/θ :=
   abs_le.mpr ⟨by linarith,by linarith [show (0:X) < 2/θ by positivity]⟩
 have hmul:θ * |log (1 - 2*r*cos (2*θ)+r^2)| ≤ 3*θ+2:=by
   calc θ * |log (1 - 2*r*cos (2*θ)+r^2)|
       ≤ θ*(3+2/θ):=mul_le_mul_of_nonneg_left habs hθ0.le
     _ = 3*θ+2:=by field_simp [hθ0.ne']
 linarith [pi_lt_four]
def tsum_alt_sub_one_pow {p:ℕ} (hp:1 < p) :
   ∑' m:ℕ,((-1:X)^(m+1) - 1)/((m:X)+1)^p =
   -2*∑' n:ℕ,1/(2*(n:X)+1)^p:=by
 let f:ℕ → X:=fun m=>((-1:X)^(m+1) - 1)/((m:X)+1)^p
 have hs:Summable f:=by
   refine Summable.of_norm_bounded ((summable_inv_nat_add_one_pow hp).mul_left 2) (fun m=>?_)
   dsimp only [f]
   rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity:0 < ((m:X)+1)^p)]
   have h1 : |(-1:X)^(m+1) - 1| ≤ 2:=by
     calc |(-1:X)^(m+1) - 1| ≤ |(-1:X)^(m+1)| + |1|:=abs_sub _ _
       _ = 2:=by simp;norm_num
   rw [mul_one_div];exact div_le_div_of_nonneg_right h1 (by positivity)
 have hse:Summable (fun n:ℕ=>f (2*n)):=hs.comp_injective (fun a b h=>by omega)
 have hso:Summable (fun n:ℕ=>f (2*n+1)):=hs.comp_injective (fun a b h=>by omega)
 have hsplit:(∑' n:ℕ,f (2*n))+(∑' n:ℕ,f (2*n+1))=∑' m:ℕ,f m :=
   tsum_even_add_odd hse hso
 have hodd:(∑' n:ℕ,f (2*n+1))=0:=by
   have:∀ n:ℕ,f (2*n+1)=0:=fun n=>by
     dsimp only [f]
     have:(-1:X)^(2*n+1+1)=1:=by
       rw [show 2*n+1+1=2*(n+1) by omega,pow_mul];norm_num
     rw [this,sub_self,zero_div]
   simp [this]
 have heven:(∑' n:ℕ,f (2*n))=-2*∑' n:ℕ,1/(2*(n:X)+1)^p:=by
   rw [← tsum_mul_left]
   refine tsum_congr (fun n=>?_)
   dsimp only [f]
   have:(-1:X)^(2*n+1)=-1:=by rw [pow_succ,pow_mul];norm_num
   rw [this];push_cast;ring
 change (∑' m:ℕ,f m)=_
 rw [← hsplit,hodd,add_zero,heven]
def integral_theta_pow_log_two_sin_lim {k:ℕ} (hk:1 ≤ k) {L:X}
   (hlim:Tendsto (fun r:X =>
     ∑' m:ℕ,r^(m+1)/((m:X)+1) *
       ∫ θ in Ioo (0:X) (Real.pi/2),θ^k*cos (2*((m:X)+1)*θ))
     (nhdsWithin 1 (Iio 1)) (𝓝 L)) :
   ∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (2*sin θ)=-L:=by
 have heq_r:∀ r∈Ioo (1/2:X) 1,
     -(1/2:X)*∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (1 - 2*r*cos (2*θ)+r^2) =
     ∑' m:ℕ,r^(m+1)/((m:X)+1) *
       ∫ θ in Ioo (0:X) (Real.pi/2),θ^k*cos (2*((m:X)+1)*θ):=fun r hr=>by
   have h1:-(1/2:X)*∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (1 - 2*r*cos (2*θ)+r^2) =
       ∫ θ in Ioo (0:X) (Real.pi/2),∑' m:ℕ,
         (r^(m+1)/((m:X)+1)*(θ^k*cos (2*((m:X)+1)*θ))):=by
     rw [← integral_const_mul]
     refine setIntegral_congr_fun measurableSet_Ioo (fun θ _=>?_)
     have hser:=radial_log_cos_series (by linarith [hr.1]) hr.2 (θ:=θ)
     have hrew:-(1/2:X)*(θ^k*log (1 - 2*r*cos (2*θ)+r^2)) =
         θ^k*(-(1/2:X)*log (1 - 2*r*cos (2*θ)+r^2)):=by ring
     rw [hrew,hser,← tsum_mul_left]
     refine tsum_congr (fun m=>by ring)
   rw [h1]
   have hswap:=integral_tsum (μ:=volume.restrict (Ioo (0:X) (Real.pi/2)))
     (f:=fun (m:ℕ) θ=>r^(m+1)/((m:X)+1)*(θ^k*cos (2*((m:X)+1)*θ)))
     (fun m=>(by fun_prop:Continuous _).aestronglyMeasurable)
     (by
       have hr0:0 < r:=by linarith [hr.1]
       have hterm_le:∀ m:ℕ,∫⁻ θ in Ioo (0:X) (Real.pi/2),
           ‖r^(m+1)/((m:X)+1)*(θ^k*cos (2*((m:X)+1)*θ))‖ₑ ≤
           ofReal (r^m*(Real.pi/2)^(k+1)):=fun m=>by
         have hpt:∀ θ∈Ioo (0:X) (Real.pi/2),
             ‖r^(m+1)/((m:X)+1)*(θ^k*cos (2*((m:X)+1)*θ))‖ₑ ≤
             ofReal (r^m*(Real.pi/2)^k):=fun θ hθ=>by
           have hθ0:0 < θ:=hθ.1
           rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs]
           refine ofReal_le_ofReal ?_
           rw [abs_mul,abs_div,abs_pow,abs_of_pos hr0,abs_of_pos (by positivity:0 < (m:X)+1),
               abs_mul,abs_pow,abs_of_pos hθ0]
           have hr_m:r^(m+1)/((m:X)+1) ≤ r^m:=by
             rw [pow_succ,div_le_iff₀ (by positivity)]
             nlinarith [pow_nonneg hr0.le m,hr.2,cast_nonneg (α:=X) m]
           have hθk:θ^k * |cos (2*((m:X)+1)*θ)| ≤ (Real.pi/2)^k:=by
             calc θ^k * |cos (2*((m:X)+1)*θ)| ≤ (Real.pi/2)^k*1 :=
                   mul_le_mul (pow_le_pow_left₀ hθ0.le hθ.2.le k) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
               _ = (Real.pi/2)^k:=mul_one _
           exact mul_le_mul hr_m hθk (by positivity) (by positivity)
         calc ∫⁻ θ in Ioo (0:X) (Real.pi/2),
               ‖r^(m+1)/((m:X)+1)*(θ^k*cos (2*((m:X)+1)*θ))‖ₑ
             ≤ ∫⁻ _ in Ioo (0:X) (Real.pi/2),ofReal (r^m*(Real.pi/2)^k) :=
               lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
           _ = ofReal (r^m*(Real.pi/2)^k)*volume (Ioo (0:X) (Real.pi/2)):=by
               rw [setLIntegral_const]
           _ = ofReal (r^m*(Real.pi/2)^(k+1)):=by
               rw [Real.volume_Ioo,sub_zero,← ofReal_mul (by positivity)]
               congr 1;rw [pow_succ];ring
       refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) ?_)
       have hsum_r:Summable (fun m:ℕ=>r^m*(Real.pi/2)^(k+1)) :=
         (summable_geometric_of_lt_one hr0.le hr.2).mul_right _
       rw [← ofReal_tsum_of_nonneg (fun _=>by positivity) hsum_r]
       exact ENNReal.ofReal_lt_top)
   rw [hswap]
   refine tsum_congr (fun m=>?_)
   rw [integral_const_mul]
 have hlim_lhs:Tendsto (fun r:X =>
     -(1/2:X)*∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (1 - 2*r*cos (2*θ)+r^2))
     (nhdsWithin 1 (Iio 1))
     (𝓝 (-(1/2:X)*∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (4*sin θ^2))):=by
   refine Tendsto.const_mul (-(1/2:X)) ?_
   refine tendsto_integral_filter_of_dominated_convergence (fun _=>8*(Real.pi/2)^(k - 1))
     ?_ ?_ (integrableOn_const (hs:=measure_Ioo_lt_top.ne)) ?_
   · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(1/2:X) < 1)] with r hr
     have hne:∀ θ∈Ioo (0:X) (Real.pi/2),1 - 2*r*cos (2*θ)+r^2≠0:=fun θ _=>by
       have hc:=cos_le_one (2*θ)
       have hpos:0 < (1 - r)^2:=sq_pos_of_pos (by linarith [hr.2])
       nlinarith [hr.1]
     exact ((continuousOn_pow k).mul (ContinuousOn.log (by fun_prop) hne)).aestronglyMeasurable measurableSet_Ioo
   · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(1/2:X) < 1)] with r hr
     exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
       rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hθ.1]
       have hpow:θ^k=θ^(k - 1)*θ:=by
         conv_lhs=>rw [← Nat.sub_add_cancel hk,pow_succ]
       rw [hpow,mul_assoc]
       calc θ^(k - 1)*(θ * |log (1 - 2*r*cos (2*θ)+r^2)|)
           ≤ (Real.pi/2)^(k - 1)*8 :=
             mul_le_mul (pow_le_pow_left₀ hθ.1.le hθ.2.le (k - 1))
               (radial_log_bound hr.1.le hr.2.le hθ.1 hθ.2) (mul_nonneg hθ.1.le (abs_nonneg _)) (by positivity)
         _ = 8*(Real.pi/2)^(k - 1):=by ring)
   · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
       have h4s:0 < 4*sin θ^2:=by
         have:=sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos]);positivity
       have hid:1 - 2*(1:X)*cos (2*θ)+(1:X)^2=4*sin θ^2:=by
         have:=Real.cos_two_mul' θ;nlinarith [sin_sq_add_cos_sq θ]
       have hid':1 - 2*cos (2*θ)+1=4*sin θ^2:=by linarith
       have hc:ContinuousAt (fun r:X=>θ^k*log (1 - 2*r*cos (2*θ)+r^2)) 1 :=
         ContinuousAt.mul continuousAt_const (ContinuousAt.log (by fun_prop) (by rw [hid];exact h4s.ne'))
       simpa [hid'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)))
 have heq_lim:-(1/2:X)*∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (4*sin θ^2)=L:=by
   have hcongr:Tendsto (fun r:X =>
       -(1/2:X)*∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (1 - 2*r*cos (2*θ)+r^2))
       (nhdsWithin 1 (Iio 1)) (𝓝 L) :=
     hlim.congr' (by filter_upwards [Ioo_mem_nhdsLT (by norm_num:(1/2:X) < 1)] with r hr;exact (heq_r r hr).symm)
   exact tendsto_nhds_unique hlim_lhs hcongr
 have hsimp:-(1/2:X)*∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (4*sin θ^2) =
     -(∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (2*sin θ)):=by
   rw [← integral_const_mul,← integral_neg]
   refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ=>?_)
   have hs:0 < sin θ:=sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos])
   have h4:4*sin θ^2=(2*sin θ)^2:=by ring
   rw [h4,Real.log_pow];push_cast;ring
 linarith
def integral_theta_pow_cot_eq {k:ℕ} (hk:1 ≤ k) :
   ∫ θ in Ioo (0:X) (Real.pi/2),θ^(k+1)*(cos θ/sin θ) =
   (Real.pi/2)^(k+1)*log 2 - ((k:X)+1) *
     ∫ θ in Ioo (0:X) (Real.pi/2),θ^k*log (2*sin θ):=by
 have hint_cot:IntegrableOn (fun θ:X=>θ^(k+1)*(cos θ/sin θ))
     (Ioo 0 (Real.pi/2)) volume:=by
   refine Integrable.mono' (integrableOn_const (C:=2*(Real.pi/2)^k) (hs:=measure_Ioo_lt_top.ne))
     (by fun_prop) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>?_))
   have hθ0:0 < θ:=hθ.1
   have hs:=sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2,pi_pos])
   have hc:=cos_pos_of_mem_Ioo ⟨by linarith [hθ0,pi_pos],hθ.2⟩
   have hsin_lb:θ/2 ≤ sin θ:=by
     have h1:=mul_le_sin hθ0.le hθ.2.le
     have h2:(1/2:X)≤2/Real.pi:=by
       rw [div_le_div_iff₀ (by norm_num) pi_pos];linarith [pi_lt_four]
     nlinarith [hθ0]
   rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
   have h1:cos θ/sin θ≤2/θ:=by
     rw [div_le_div_iff₀ hs hθ0];nlinarith [cos_le_one θ,hθ0]
   calc θ^(k+1)*(cos θ/sin θ)≤θ^(k+1)*(2/θ) :=
         mul_le_mul_of_nonneg_left h1 (by positivity)
     _ = 2*θ^k:=by rw [pow_succ];field_simp [hθ0.ne']
     _≤2*(Real.pi/2)^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0.le hθ.2.le k) (by norm_num)
 have hint_log:IntegrableOn (fun θ:X=>θ^k*log (2*sin θ))
     (Ioo 0 (Real.pi/2)) volume:=by
   refine Integrable.mono' (integrableOn_const (C:=4*(Real.pi/2)^(k - 1)) (hs:=measure_Ioo_lt_top.ne))
     (by fun_prop) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>?_))
   have hs:=sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos])
   have hb:=radial_log_bound (r:=1) (by norm_num) le_rfl hθ.1 hθ.2
   have hid:1 - 2*(1:X)*cos (2*θ)+(1:X)^2=(2*sin θ)^2:=by
     have:=Real.cos_two_mul' θ;nlinarith [sin_sq_add_cos_sq θ]
   rw [hid,Real.log_pow] at hb;push_cast at hb
   rw [abs_mul,abs_of_pos (by norm_num:(0:X) < 2)] at hb
   rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hθ.1]
   have hpow:θ^k=θ^(k - 1)*θ:=by conv_lhs=>rw [← Nat.sub_add_cancel hk,pow_succ]
   rw [hpow,mul_assoc]
   calc θ^(k - 1)*(θ * |log (2*sin θ)|)
       ≤ (Real.pi/2)^(k - 1)*4 :=
         mul_le_mul (pow_le_pow_left₀ hθ.1.le hθ.2.le (k - 1)) (by linarith) (mul_nonneg hθ.1.le (abs_nonneg _)) (by positivity)
     _ = 4*(Real.pi/2)^(k - 1):=by ring
 have hibp:∀ ε∈Ioo (0:X) (Real.pi/2),
     ∫ θ in Ioo ε (Real.pi/2),θ^(k+1)*(cos θ/sin θ) =
     (Real.pi/2)^(k+1)*log 2 - ε^(k+1)*log (2*sin ε) -
     ((k:X)+1)*∫ θ in Ioo ε (Real.pi/2),θ^k*log (2*sin θ):=fun ε hε=>by
   have hcont:∀ (f:X → X),ContinuousOn f (Set.uIcc ε (Real.pi/2)) → IntervalIntegrable f volume ε (Real.pi/2) :=
     fun _ hc=>hc.intervalIntegrable
   have hsin_ne:∀ θ∈Set.uIcc ε (Real.pi/2),2*sin θ≠0:=fun θ hθ=>by
     rw [Set.uIcc_of_le hε.2.le] at hθ
     have:=sin_pos_of_pos_of_lt_pi (x:=θ) (by linarith [hε.1,hθ.1]) (by linarith [hθ.2,pi_pos])
     positivity
   have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt
     (f:=fun θ=>θ^(k+1)*log (2*sin θ))
     (f':=fun θ=>((k:X)+1)*(θ^k*log (2*sin θ))+θ^(k+1)*(cos θ/sin θ))
     (fun θ hθ=>by
       have h1:=hasDerivAt_pow (k+1) θ
       have h2:=((hasDerivAt_sin θ).const_mul 2).log (hsin_ne θ hθ)
       refine (h1.mul h2).congr_deriv ?_
       push_cast
       have hsne:sin θ≠0:=fun h0=>hsin_ne θ hθ (by rw [h0,mul_zero])
       field_simp [hsne])
     (hcont _ (ContinuousOn.add
       (ContinuousOn.mul continuousOn_const (ContinuousOn.mul (continuousOn_pow k)
         (ContinuousOn.log (ContinuousOn.mul continuousOn_const Real.continuous_sin.continuousOn) hsin_ne)))
       (ContinuousOn.mul (continuousOn_pow (k+1))
         (ContinuousOn.div Real.continuous_cos.continuousOn Real.continuous_sin.continuousOn
           (fun θ hθ h0=>hsin_ne θ hθ (by rw [h0,mul_zero]))))))
   have hi1:IntervalIntegrable (fun θ=>((k:X)+1)*(θ^k*log (2*sin θ))) volume ε (Real.pi/2) :=
     hcont _ (ContinuousOn.mul continuousOn_const (ContinuousOn.mul (continuousOn_pow k)
       (ContinuousOn.log (ContinuousOn.mul continuousOn_const Real.continuous_sin.continuousOn) hsin_ne)))
   have hi2:IntervalIntegrable (fun θ=>θ^(k+1)*(cos θ/sin θ)) volume ε (Real.pi/2) :=
     hcont _ (ContinuousOn.mul (continuousOn_pow (k+1))
       (ContinuousOn.div Real.continuous_cos.continuousOn Real.continuous_sin.continuousOn
         (fun θ hθ h0=>hsin_ne θ hθ (by rw [h0,mul_zero]))))
   rw [intervalIntegral.integral_add hi1 hi2,intervalIntegral.integral_const_mul,
       intervalIntegral.integral_of_le hε.2.le,intervalIntegral.integral_of_le hε.2.le,
       MeasureTheory.integral_Ioc_eq_integral_Ioo,MeasureTheory.integral_Ioc_eq_integral_Ioo,
       Real.sin_pi_div_two,mul_one] at hftc
   linarith
 have htend:∀ (f:X → X),IntegrableOn f (Ioo (0:X) (Real.pi/2)) volume →
     Tendsto (fun ε:X=>∫ θ in Ioo ε (Real.pi/2),f θ)
       (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ θ in Ioo (0:X) (Real.pi/2),f θ)):=fun f hf=>by
   have hrew:∀ ε∈Ioo (0:X) (Real.pi/2),
       ∫ θ in Ioo ε (Real.pi/2),f θ =
       ∫ θ in Ioo (0:X) (Real.pi/2),Set.indicator (Ioi ε) f θ:=fun ε hε=>by
     have hset:Ioo ε (Real.pi/2)=Ioi ε ∩ Ioo (0:X) (Real.pi/2):=by
       ext θ;simp only [Set.mem_inter_iff,Set.mem_Ioo,Set.mem_Ioi];constructor
       · rintro ⟨h1,h2⟩;exact ⟨h1,by linarith [hε.1],h2⟩
       · rintro ⟨h1,_,h2⟩;exact ⟨h1,h2⟩
     rw [hset,← Measure.restrict_restrict measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
   refine Tendsto.congr' (by filter_upwards [Ioo_mem_nhdsGT (by positivity:(0:X) < Real.pi/2)] with ε hε;exact (hrew ε hε).symm) ?_
   refine tendsto_integral_filter_of_dominated_convergence (fun θ=>‖f θ‖)
     (Eventually.of_forall fun ε=>hf.aestronglyMeasurable.indicator measurableSet_Ioi)
     (Eventually.of_forall fun ε=>Eventually.of_forall fun θ=>norm_indicator_le_norm_self f θ)
     hf.norm ?_
   exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
     refine tendsto_const_nhds.congr' ?_
     filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
     exact (indicator_of_mem (show θ∈Ioi ε from hε.2) f).symm)
 have hlim_eps:Tendsto (fun ε:X=>ε^(k+1)*log (2*sin ε))
     (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
   have h4lim:Tendsto (fun ε:X=>4*ε^k) (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
     simpa [zero_pow (show k≠0 by omega)] using
       (((tendsto_id (x:=𝓝 (0:X))).pow k).const_mul (4:X)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
   refine squeeze_zero_norm' ?_ h4lim
   filter_upwards [Ioo_mem_nhdsGT (by positivity:(0:X) < Real.pi/2)] with ε hε
   have hb:=radial_log_bound (r:=1) (by norm_num) le_rfl hε.1 hε.2
   have hid:1 - 2*(1:X)*cos (2*ε)+(1:X)^2=(2*sin ε)^2:=by
     have:=Real.cos_two_mul' ε;nlinarith [sin_sq_add_cos_sq ε]
   rw [hid,Real.log_pow] at hb;push_cast at hb
   rw [abs_mul,abs_of_pos (by norm_num:(0:X) < 2)] at hb
   rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hε.1,pow_succ,mul_assoc]
   have h4:ε * |log (2*sin ε)| ≤ 4:=by linarith
   calc ε^k*(ε * |log (2*sin ε)|)≤ε^k*4:=mul_le_mul_of_nonneg_left h4 (pow_nonneg hε.1.le k)
     _ = 4*ε^k:=by ring
 have h1:=htend _ hint_cot
 have h2:=(((tendsto_const_nhds (x:=(Real.pi/2)^(k+1)*log 2)).sub hlim_eps).sub
   ((htend _ hint_log).const_mul ((k:X)+1)))
 rw [sub_zero] at h2
 exact tendsto_nhds_unique h1 (h2.congr' (by
   filter_upwards [Ioo_mem_nhdsGT (by positivity:(0:X) < Real.pi/2)] with ε hε;exact (hibp ε hε).symm))
def integral_theta_sq_cot :
   ∫ θ in Ioo (0:X) (Real.pi/2),θ^2*(cos θ/sin θ) =
   Real.pi^2/4*log 2 - 7/8*zeta3:=by
 have hlog:∫ θ in Ioo (0:X) (Real.pi/2),θ^1*log (2*sin θ)=7/16*zeta3:=by
   have hL:=integral_theta_pow_log_two_sin_lim (k:=1) le_rfl (L:=-(7/16*zeta3)) ?_
   · linarith
   · have hdom:Summable (fun m:ℕ=>(1:X)/((m:X)+1)^3):=summable_inv_nat_add_one_pow (by norm_num)
     have htsum_val:∑' m:ℕ,(1:X)/((m:X)+1)*(((-1:X)^(m+1) - 1)/(4*((m:X)+1)^2)) =
         -(7/16*zeta3):=by
       have h1:(∑' m:ℕ,(1:X)/((m:X)+1)*(((-1:X)^(m+1) - 1)/(4*((m:X)+1)^2))) =
           (1/4:X)*∑' m:ℕ,((-1:X)^(m+1) - 1)/((m:X)+1)^3:=by
         rw [← tsum_mul_left];refine tsum_congr (fun m=>by
           field_simp [show (m:X)+1≠0 by positivity])
       rw [h1,tsum_alt_sub_one_pow (by norm_num:1 < 3),tsum_odd_pow_three];ring
     rw [← htsum_val]
     simp_rw [pow_one,integral_theta_cos]
     refine tendsto_tsum_of_dominated_convergence hdom (fun m=>?_) ?_
     · have hc:ContinuousAt (fun r:X=>r^(m+1)/((m:X)+1) *
           (((-1:X)^(m+1) - 1)/(4*((m:X)+1)^2))) 1:=by fun_prop
       simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
     · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:X) < 1)] with r hr m
       rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_pos hr.1,abs_of_pos (by positivity:0 < (m:X)+1),
           abs_div,abs_of_pos (by positivity:0 < 4*((m:X)+1)^2)]
       have h1:r^(m+1)≤1:=pow_le_one₀ hr.1.le hr.2.le
       have h2 : |(-1:X)^(m+1) - 1| ≤ 2:=by
         calc |(-1:X)^(m+1) - 1| ≤ |(-1:X)^(m+1)| + |1|:=abs_sub _ _
           _ = 2:=by simp;norm_num
       have h3:r^(m+1)/((m:X)+1)*(|(-1:X)^(m+1) - 1| / (4*((m:X)+1)^2)) ≤
           1/((m:X)+1)*(2/(4*((m:X)+1)^2)) :=
         mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity))
           (div_le_div_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity)
       have h4:1/((m:X)+1)*(2/(4*((m:X)+1)^2))≤1/((m:X)+1)^3:=by
         have:0 < ((m:X)+1)^3:=by positivity
         calc 1/((m:X)+1)*(2/(4*((m:X)+1)^2))=(1/2)*(1/((m:X)+1)^3):=by
               field_simp [show (m:X)+1≠0 by positivity];ring
           _≤1/((m:X)+1)^3:=by nlinarith [div_pos zero_lt_one this]
       exact h3.trans h4
 have h:=integral_theta_pow_cot_eq (k:=1) le_rfl
 rw [hlog] at h;norm_num at h ⊢;linarith
def integral_theta_pow4_cot :
   ∫ θ in Ioo (0:X) (Real.pi/2),θ^4*(cos θ/sin θ) =
   Real.pi^4/16*log 2 - 9/16*Real.pi^2*zeta3+93/32*zeta5:=by
 have hlog:∫ θ in Ioo (0:X) (Real.pi/2),θ^3*log (2*sin θ) =
     9/64*Real.pi^2*zeta3 - 93/128*zeta5:=by
   have hL:=integral_theta_pow_log_two_sin_lim (k:=3) (by norm_num)
     (L:=-(9/64*Real.pi^2*zeta3)+93/128*zeta5) ?_
   · linarith
   · have hdom:Summable (fun m:ℕ =>
         (3*Real.pi^2/16)*(1/((m:X)+1)^3)+1/((m:X)+1)^5) :=
       ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left _).add
         (summable_inv_nat_add_one_pow (by norm_num:1 < 5))
     have halt3:∑' m:ℕ,(-1:X)^(m+1)/((m:X)+1)^3=-(3/4)*zeta3:=by
       have h1:=tsum_alt_sub_one_pow (p:=3) (by norm_num)
       rw [tsum_odd_pow_three] at h1
       have hs1:Summable (fun m:ℕ=>(-1:X)^(m+1)/((m:X)+1)^3):=by
         refine Summable.of_norm_bounded (summable_inv_nat_add_one_pow (by norm_num:1 < 3)) (fun m=>?_)
         rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
       have hs2:Summable (fun m:ℕ=>1/((m:X)+1)^3):=summable_inv_nat_add_one_pow (by norm_num)
       have hsub:(∑' m:ℕ,((-1:X)^(m+1) - 1)/((m:X)+1)^3) =
           (∑' m:ℕ,(-1:X)^(m+1)/((m:X)+1)^3) - zeta3:=by
         unfold zeta3;rw [← hs1.tsum_sub hs2];refine tsum_congr (fun m=>by ring)
       linarith
     have htsum_val:∑' m:ℕ,(1:X)/((m:X)+1) *
         (3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^2) -
          3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^4)) =
         -(9/64*Real.pi^2*zeta3)+93/128*zeta5:=by
       have hsA:Summable (fun m:ℕ=>3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^3)):=by
         refine Summable.of_norm_bounded ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left (3*Real.pi^2/16)) (fun m=>?_)
         rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity),abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
       have hsB:Summable (fun m:ℕ=>3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^5)):=by
         refine Summable.of_norm_bounded ((summable_inv_nat_add_one_pow (by norm_num:1 < 5)).mul_left 1) (fun m=>?_)
         rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:(0:X) < 3/8),abs_div,abs_of_pos (by positivity:(0:X) < ((m:X)+1)^5)]
         have h2 : |(-1:X)^(m+1) - 1| ≤ 2:=by
           calc |(-1:X)^(m+1) - 1| ≤ |(-1:X)^(m+1)| + |1|:=abs_sub _ _
             _ = 2:=by simp;norm_num
         calc (3/8:X)*(|(-1:X)^(m+1) - 1| / ((m:X)+1)^5)
             ≤ (3/8:X)*(2/((m:X)+1)^5):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) (by norm_num)
           _ = (3/4:X)*(1/((m:X)+1)^5):=by ring
           _≤1*(1/((m:X)+1)^5):=by nlinarith [show (0:X) < 1/((m:X)+1)^5 by positivity]
       have hsplit:(∑' m:ℕ,(1:X)/((m:X)+1) *
           (3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^2) -
            3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^4))) =
           (∑' m:ℕ,3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^3)) -
           (∑' m:ℕ,3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^5)):=by
         rw [← hsA.tsum_sub hsB];refine tsum_congr (fun m=>by
           field_simp [show (m:X)+1≠0 by positivity])
       rw [hsplit,tsum_mul_left,tsum_mul_left,halt3,tsum_alt_sub_one_pow (by norm_num:1 < 5),tsum_odd_pow_five]
       ring
     rw [← htsum_val]
     simp_rw [integral_theta_cube_cos]
     refine tendsto_tsum_of_dominated_convergence hdom (fun m=>?_) ?_
     · have hc:ContinuousAt (fun r:X=>r^(m+1)/((m:X)+1) *
           (3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^2) -
            3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^4))) 1:=by fun_prop
       simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
     · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:X) < 1)] with r hr m
       rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_pos hr.1,abs_of_pos (by positivity:0 < (m:X)+1)]
       have h1:r^(m+1)≤1:=pow_le_one₀ hr.1.le hr.2.le
       have h2 : |(-1:X)^(m+1) - 1| ≤ 2:=by
         calc |(-1:X)^(m+1) - 1| ≤ |(-1:X)^(m+1)| + |1|:=abs_sub _ _
           _ = 2:=by simp;norm_num
       have htri : |3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^2) -
           3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^4)| ≤
           3*Real.pi^2/16*(1/((m:X)+1)^2)+1/((m:X)+1)^4:=by
         have ht:=abs_sub (3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^2))
           (3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^4))
         rw [abs_mul,abs_of_pos (by positivity:0 < 3*Real.pi^2/16),abs_div,abs_pow,abs_neg,abs_one,
             one_pow,abs_of_pos (by positivity:0 < ((m:X)+1)^2),
             abs_mul,abs_of_pos (by norm_num:(0:X) < 3/8),abs_div,abs_of_pos (by positivity:0 < ((m:X)+1)^4)] at ht
         have hb2:(3/8:X)*(|(-1:X)^(m+1) - 1| / ((m:X)+1)^4)≤1/((m:X)+1)^4:=by
           calc (3/8:X)*(|(-1:X)^(m+1) - 1| / ((m:X)+1)^4)
               ≤ (3/8:X)*(2/((m:X)+1)^4):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) (by norm_num)
             _ = (3/4:X)*(1/((m:X)+1)^4):=by ring
             _≤1/((m:X)+1)^4:=by nlinarith [show (0:X) < 1/((m:X)+1)^4 by positivity]
         linarith
       calc r^(m+1)/((m:X)+1) * |3*Real.pi^2/16*((-1:X)^(m+1)/((m:X)+1)^2) -
               3/8*(((-1:X)^(m+1) - 1)/((m:X)+1)^4)|
           ≤ (1/((m:X)+1))*(3*Real.pi^2/16*(1/((m:X)+1)^2)+1/((m:X)+1)^4) :=
             mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) htri (abs_nonneg _) (by positivity)
         _ = 3*Real.pi^2/16*(1/((m:X)+1)^3)+1/((m:X)+1)^5:=by
           field_simp [show (m:X)+1≠0 by positivity]
 have h:=integral_theta_pow_cot_eq (k:=3) (by norm_num)
 rw [hlog] at h;norm_num at h ⊢;linarith
noncomputable def psi (z:X):X:=deriv Gamma z/Gamma z
def hasDerivAt_log_Gamma {z:X} (hz:0 < z) :
   HasDerivAt (fun t:X=>log (Gamma t)) (psi z) z:=by
 have hd:DifferentiableAt X Gamma z :=
   Real.differentiableAt_Gamma (fun m=>by linarith [cast_nonneg (α:=X) m])
 exact hd.hasDerivAt.log (Gamma_pos_of_pos hz).ne'
def psi_add_one {z:X} (hz:0 < z):psi (z+1)=psi z+1/z:=by
 have hev:(fun t:X=>log (Gamma (t+1))) =ᶠ[𝓝 z]
     (fun t:X=>log t+log (Gamma t)):=by
   filter_upwards [Ioi_mem_nhds hz] with t ht
   rw [Gamma_add_one ht.ne',log_mul ht.ne' (Gamma_pos_of_pos ht).ne']
 have h1:HasDerivAt (fun t:X=>log (Gamma (t+1))) (psi (z+1)) z:=by
   have ha:HasDerivAt (fun t:X=>t+1) 1 z:=by simpa using (hasDerivAt_id z).add_const (1:X)
   exact ((hasDerivAt_log_Gamma (by linarith:0 < z+1)).comp z ha).congr_deriv (mul_one _)
 have h2:HasDerivAt (fun t:X=>log t+log (Gamma t)) (z⁻¹+psi z) z :=
   (Real.hasDerivAt_log hz.ne').add (hasDerivAt_log_Gamma hz)
 have heq:=(h1.congr_of_eventuallyEq hev.symm).unique h2
 rw [heq,one_div];ring
def convexOn_log_Gamma:ConvexOn X (Ioi (0:X)) (fun t:X=>log (Gamma t)):=by
 refine ⟨convex_Ioi 0,fun x hx y hy a b ha hb hab=>?_⟩
 have ha_eq:a=1 - b:=by linarith
 subst ha_eq
 have hlc:=Gamma_log_convex hx hy hb (by linarith)
 have hpos1:0 < Gamma ((1 - b)*x+b*y):=by
   refine Gamma_pos_of_pos ?_
   by_cases h0:b=0
   · subst h0;simp;exact hx
   · have hbp:0 < b:=lt_of_le_of_ne hb (Ne.symm h0)
     nlinarith [Set.mem_Ioi.mp hx,Set.mem_Ioi.mp hy]
 have hGx:0 < Gamma x:=Gamma_pos_of_pos hx
 have hGy:0 < Gamma y:=Gamma_pos_of_pos hy
 have hlog:=Real.log_le_log hpos1 hlc
 rw [log_mul (rpow_pos_of_pos hGx _).ne' (rpow_pos_of_pos hGy _).ne',
     Real.log_rpow hGx,Real.log_rpow hGy] at hlog
 simpa [smul_eq_mul] using hlog
def psi_mono {u v:X} (hu:0 < u) (hv:0 < v) (huv:u ≤ v):psi u ≤ psi v:=by
 rcases huv.eq_or_lt with rfl | hlt
 · exact le_rfl
 · set f:X → X:=fun t=>log (Gamma t)
   have hL:psi u≤(f v - f u)/(v - u):=by
     have hslope:=(hasDerivAt_log_Gamma hu).tendsto_slope_zero_right
     refine le_of_tendsto hslope ?_
     filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with t ht
     have hsec:=convexOn_log_Gamma.secant_mono hu (show (0:X) < u+t by linarith [ht.1]) hv
       (show u+t≠u by linarith [ht.1]) hlt.ne' (by linarith [ht.2])
     rw [add_sub_cancel_left] at hsec
     simpa [f,smul_eq_mul,div_eq_inv_mul] using hsec
   have hR:(f v - f u)/(v - u) ≤ psi v:=by
     have hslope:=(hasDerivAt_log_Gamma hv).tendsto_slope_zero_left
     refine ge_of_tendsto hslope ?_
     filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (sub_pos.mpr hlt))] with t ht
     have hsec:=convexOn_log_Gamma.secant_mono hv hu (show (0:X) < v+t by linarith [ht.1])
       hlt.ne (show v+t≠v by linarith [ht.2]) (by linarith [ht.1])
     have hrew:(f (v+t) - f v)/t=(f (v+t) - f v)/(v+t - v):=by ring
     have hrew2:(f u - f v)/(u - v)=(f v - f u)/(v - u):=by
       have hne:v - u≠0:=(sub_pos.mpr hlt).ne'
       have hne':u - v≠0:=(sub_neg.mpr hlt).ne
       rw [div_eq_div_iff hne' hne];ring
     rw [smul_eq_mul,← div_eq_inv_mul,hrew,← hrew2]
     exact hsec
   exact hL.trans hR
def psi_add_nat {z:X} (hz:0 < z) (N:ℕ) :
   psi (z+(N:X))=psi z+∑ k∈range N,1/(z+(k:X)):=by
 induction N with
 | zero=>simp
 | succ N ih =>
   rw [sum_range_succ,Nat.cast_add,Nat.cast_one,← add_assoc,
       psi_add_one (by linarith [cast_nonneg (α:=X) N]),ih];ring
def psi_sub_eq_tsum {u v:X} (hu:0 < u) (hv:0 < v) :
   psi u - psi v=∑' k:ℕ,(1/(v+(k:X)) - 1/(u+(k:X))):=by
 have hpart:∀ N:ℕ,∑ k∈range N,(1/(v+(k:X)) - 1/(u+(k:X))) =
     (psi u - psi v) - (psi (u+(N:X)) - psi (v+(N:X))):=fun N=>by
   rw [Finset.sum_sub_distrib,psi_add_nat hu N,psi_add_nat hv N];ring
 have htail_zero:Tendsto (fun N:ℕ=>psi (u+(N:X)) - psi (v+(N:X))) atTop (𝓝 0):=by
   set M:ℕ:=Nat.ceil (|u - v| + 1)
   have hM_ge : |u - v| + 1≤(M:X):=Nat.le_ceil _
   have hlim:Tendsto (fun N:ℕ=>(M:X)/(N:X)) atTop (𝓝 0) :=
     tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
   refine squeeze_zero_norm' ?_ hlim
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hN_pos:(0:X) < N:=by exact_mod_cast hN
   have hup:psi (u+(N:X)) - psi (v+(N:X))≤(M:X)/(N:X):=by
     have h1:psi (u+(N:X)) ≤ psi (v+(N:X)+(M:X)) :=
       psi_mono (by positivity) (by positivity) (by linarith [(abs_le.mp (le_of_lt (by linarith : |u - v| < M))).2])
     rw [psi_add_nat (by positivity:0 < v+(N:X)) M] at h1
     have hsum:∑ k∈range M,1/(v+(N:X)+(k:X))≤(M:X)/(N:X):=by
       calc ∑ k∈range M,1/(v+(N:X)+(k:X))
           ≤ ∑ _k∈range M,(1/(N:X):X):=sum_le_sum (fun k _ =>
             div_le_div_of_nonneg_left zero_le_one hN_pos (by linarith [cast_nonneg (α:=X) k]))
         _ = (M:X)/(N:X):=by simp [div_eq_mul_inv]
     linarith
   have hlo:psi (v+(N:X)) - psi (u+(N:X))≤(M:X)/(N:X):=by
     have h1:psi (v+(N:X)) ≤ psi (u+(N:X)+(M:X)) :=
       psi_mono (by positivity) (by positivity) (by linarith [(abs_le.mp (le_of_lt (by linarith : |u - v| < M))).1])
     rw [psi_add_nat (by positivity:0 < u+(N:X)) M] at h1
     have hsum:∑ k∈range M,1/(u+(N:X)+(k:X))≤(M:X)/(N:X):=by
       calc ∑ k∈range M,1/(u+(N:X)+(k:X))
           ≤ ∑ _k∈range M,(1/(N:X):X):=sum_le_sum (fun k _ =>
             div_le_div_of_nonneg_left zero_le_one hN_pos (by linarith [cast_nonneg (α:=X) k]))
         _ = (M:X)/(N:X):=by simp [div_eq_mul_inv]
     linarith
   rw [Real.norm_eq_abs,abs_le];exact ⟨by linarith,by linarith⟩
 have hsum_norm:Summable (fun k:ℕ=>‖1/(v+(k:X)) - 1/(u+(k:X))‖):=by
   have hm:0 < min u v:=lt_min hu hv
   have hdom:Summable (fun k:ℕ=>(|u - v| / min u v^2+4 * |u - v|)*(1/((k:X)+1)^2)) :=
     (summable_inv_nat_add_one_pow (by norm_num:1 < 2)).mul_left _
   refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_) hdom
   have hvk:0 < v+(k:X):=by positivity
   have huk:0 < u+(k:X):=by positivity
   have heq:1/(v+(k:X)) - 1/(u+(k:X))=(u - v)/((v+(k:X))*(u+(k:X))):=by
     field_simp [hvk.ne',huk.ne'];ring
   rw [heq,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hvk huk)]
   cases k with
   | zero =>
     simp only [Nat.cast_zero,add_zero,zero_add,one_pow,div_one,mul_one]
     have h1:min u v^2 ≤ v*u:=by
       have:=min_le_left u v;have:=min_le_right u v;nlinarith
     calc |u - v| / (v*u) ≤ |u - v| / min u v^2:=div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) h1
       _ ≤ |u - v| / min u v^2+4 * |u - v|:=by linarith [abs_nonneg (u - v)]
   | succ k =>
     have hk1:((k:X)+1)^2≤(v+((k+1:ℕ):X))*(u+((k+1:ℕ):X)):=by
       push_cast;nlinarith [cast_nonneg (α:=X) k]
     have h1 : |u - v| / ((v+((k+1:ℕ):X))*(u+((k+1:ℕ):X))) ≤ |u - v| / ((k:X)+1)^2 :=
       div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hk1
     have h2 : |u - v| / ((k:X)+1)^2≤4 * |u - v| * (1/(((k+1:ℕ):X)+1)^2):=by
       push_cast
       rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
       have hk2:((k:X)+1+1)^2≤4*((k:X)+1)^2:=by nlinarith [cast_nonneg (α:=X) k]
       nlinarith [abs_nonneg (u - v)]
     have h3:4 * |u - v| * (1/(((k+1:ℕ):X)+1)^2) ≤
         (|u - v| / min u v^2+4 * |u - v|)*(1/(((k+1:ℕ):X)+1)^2) :=
       mul_le_mul_of_nonneg_right (by linarith [div_nonneg (abs_nonneg (u - v)) (sq_nonneg (min u v))]) (by positivity)
     exact h1.trans (h2.trans h3)
 have hhas:HasSum (fun k:ℕ=>1/(v+(k:X)) - 1/(u+(k:X))) (psi u - psi v):=by
   rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
   simp_rw [hpart]
   simpa using tendsto_const_nhds.sub htail_zero
 exact hhas.tsum_eq.symm
def psi_one_sub_half:psi 1 - psi (1/2)=2*log 2:=by
 rw [psi_sub_eq_tsum zero_lt_one (by norm_num)]
 have hterm:∀ k:ℕ,1/((1/2:X)+(k:X)) - 1/(1+(k:X)) =
     2*∫ t in Ioo (0:X) 1,(1 - t)*t^(2*k):=fun k=>by
   rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
   have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt
     (a:=0) (b:=1)
     (f:=fun t=>t^(2*k+1)/(2*(k:X)+1) - t^(2*k+2)/(2*(k:X)+2))
     (f':=fun t=>(1 - t)*t^(2*k))
     (fun t _=>by
       have h1:=(hasDerivAt_pow (2*k+1) t).div_const (2*(k:X)+1)
       have h2:=(hasDerivAt_pow (2*k+2) t).div_const (2*(k:X)+2)
       refine (h1.sub h2).congr_deriv ?_
       push_cast
       rw [pow_succ t (2*k)]
       field_simp [show (2*(k:X)+1)≠0 by positivity,show (2*(k:X)+2)≠0 by positivity])
     ((by fun_prop:Continuous (fun t:X=>(1 - t)*t^(2*k))).intervalIntegrable 0 1)
   rw [hftc];simp
   field_simp [show (1/2:X)+(k:X)≠0 by positivity,show (1:X)+(k:X)≠0 by positivity,
     show 2*(k:X)+1≠0 by positivity,show 2*(k:X)+2≠0 by positivity];ring
 simp_rw [hterm,tsum_mul_left]
 congr 1
 have hlin:(∑' k:ℕ,ofReal (∫ t in Ioo (0:X) 1,(1 - t)*t^(2*k))) =
     ofReal (log 2):=by
   have hterm_lin:∀ k:ℕ,
       ofReal (∫ t in Ioo (0:X) 1,(1 - t)*t^(2*k)) =
       ∫⁻ t in Ioo (0:X) 1,ofReal ((1 - t)*t^(2*k)):=fun k=>by
     rw [ofReal_integral_eq_lintegral_ofReal
       ((by fun_prop:Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
       ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht =>
         mul_nonneg (by linarith [ht.2]) (pow_nonneg ht.1.le _)))]
   simp_rw [hterm_lin]
   rw [← lintegral_tsum (fun k=>by fun_prop)]
   have hpt:∀ t∈Ioo (0:X) 1,
       (∑' k:ℕ,ofReal ((1 - t)*t^(2*k)))=ofReal (1/(1+t)):=fun t ht=>by
     have ht2:t^2 < 1:=by nlinarith [ht.1,ht.2]
     have hgs:=(hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left (1 - t)
     have hsum:Summable (fun k:ℕ=>(1 - t)*t^(2*k)):=by
       refine hgs.summable.congr (fun k=>by rw [pow_mul])
     rw [← ofReal_tsum_of_nonneg (fun k=>mul_nonneg (by linarith [ht.2]) (pow_nonneg ht.1.le _)) hsum]
     congr 1
     have heq:(∑' k:ℕ,(1 - t)*t^(2*k))=(1 - t)*(1 - t^2)⁻¹:=by
       simpa only [pow_mul] using hgs.tsum_eq
     rw [heq];field_simp [show 1 - t^2≠0 by nlinarith [ht.1,ht.2],show 1+t≠0 by linarith [ht.1]];ring
   rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
   have hint_log:∫ t in Ioo (0:X) 1,1/(1+t)=log 2:=by
     rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
     have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt
       (f:=fun t=>log (1+t)) (f':=fun t=>1/(1+t))
       (fun t ht=>by
         rw [Set.uIcc_of_le zero_le_one] at ht
         have h1:HasDerivAt (fun r:X=>1+r) 1 t:=by simpa using (hasDerivAt_id t).const_add 1
         simpa [one_div] using h1.log (by linarith [ht.1]))
       (ContinuousOn.intervalIntegrable (by
         rw [Set.uIcc_of_le zero_le_one]
         exact continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht=>by linarith [ht.1])))
     rw [hftc];norm_num
   rw [← hint_log,← ofReal_integral_eq_lintegral_ofReal]
   · exact (ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuousOn_const.add continuousOn_id)
       (fun t ht=>ne_of_gt (by dsimp;linarith [ht.1])))).mono_set Set.Ioo_subset_Icc_self
   · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht=>by
       have:0 < 1+t:=(by linarith [ht.1])
       positivity)
 have hsum_int:Summable (fun k:ℕ=>∫ t in Ioo (0:X) 1,(1 - t)*t^(2*k)):=by
   have hdom:=summable_inv_nat_add_one_pow (by norm_num:1 < 2)
   refine Summable.of_nonneg_of_le
     (fun k=>setIntegral_nonneg measurableSet_Ioo fun t ht=>mul_nonneg (by linarith [ht.2]) (pow_nonneg ht.1.le _))
     (fun k=>?_) hdom
   have h1:=hterm k
   have h2:∫ t in Ioo (0:X) 1,(1 - t)*t^(2*k) =
       1/((2*(k:X)+1)*(2*(k:X)+2)):=by
     have ha:(1/2:X)+(k:X)≠0:=by positivity
     have hb:(1:X)+(k:X)≠0:=by positivity
     have hc:2*(k:X)+1≠0:=by positivity
     have hd:2*(k:X)+2≠0:=by positivity
     have hdiff:1/((1/2:X)+(k:X)) - 1/(1+(k:X))=2*(1/((2*(k:X)+1)*(2*(k:X)+2))):=by
       field_simp [ha,hb,hc,hd];ring
     linarith
   rw [h2]
   exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [cast_nonneg (α:=X) k])
 rw [← ofReal_tsum_of_nonneg
   (fun k=>setIntegral_nonneg measurableSet_Ioo fun t ht=>mul_nonneg (by linarith [ht.2]) (pow_nonneg ht.1.le _))
   hsum_int] at hlin
 exact (ENNReal.ofReal_eq_ofReal_iff
   (tsum_nonneg fun k=>setIntegral_nonneg measurableSet_Ioo fun t ht=>mul_nonneg (by linarith [ht.2]) (pow_nonneg ht.1.le _))
   (Real.log_nonneg (by norm_num))).mp hlin
noncomputable def g_half (x:X):X :=
 ∑' k:ℕ,1/(((k:X)+1/2)*(((k:X)+1/2)^2 - x^2))
noncomputable def g_one (x:X):X :=
 ∑' k:ℕ,1/(((k:X)+1)*(((k:X)+1)^2 - x^2))
def psi_sym_diff {a x:X} (ha:0 < a) (hx : |x| < a) :
   psi (a+x)+psi (a - x) - 2*psi a =
   -2*x^2*∑' k:ℕ,1/((a+(k:X))*((a+(k:X))^2 - x^2)):=by
 have hax:0 < a+x:=by linarith [(abs_lt.mp hx).1]
 have hamx:0 < a - x:=by linarith [(abs_lt.mp hx).2]
 have h1:=psi_sub_eq_tsum hax ha
 have h2:=psi_sub_eq_tsum hamx ha
 have hs:∀ b:X,0 < b → Summable (fun k:ℕ=>1/(a+(k:X)) - 1/(b+(k:X))):=fun b hb=>by
   have hm:0 < min b a:=lt_min hb ha
   refine Summable.of_norm_bounded ((summable_inv_nat_add_one_pow (by norm_num:1 < 2)).mul_left (|b - a| / min b a^2+4 * |b - a|)) (fun k=>?_)
   have hak:0 < a+(k:X):=by positivity
   have hbk:0 < b+(k:X):=by positivity
   have heq:1/(a+(k:X)) - 1/(b+(k:X))=(b - a)/((a+(k:X))*(b+(k:X))):=by
     field_simp [hak.ne',hbk.ne'];ring
   rw [heq,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hak hbk)]
   cases k with
   | zero =>
     simp only [Nat.cast_zero,add_zero,zero_add,one_pow,div_one,mul_one]
     have hle:min b a^2 ≤ a*b:=by have:=min_le_left b a;have:=min_le_right b a;nlinarith
     calc |b - a| / (a*b) ≤ |b - a| / min b a^2:=div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) hle
       _ ≤ |b - a| / min b a^2+4 * |b - a|:=by linarith [abs_nonneg (b - a)]
   | succ k =>
     have hk1:((k:X)+1)^2≤(a+((k+1:ℕ):X))*(b+((k+1:ℕ):X)):=by
       push_cast;nlinarith [cast_nonneg (α:=X) k]
     have ha1 : |b - a| / ((a+((k+1:ℕ):X))*(b+((k+1:ℕ):X))) ≤ |b - a| / ((k:X)+1)^2 :=
       div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hk1
     have ha2 : |b - a| / ((k:X)+1)^2≤4 * |b - a| * (1/(((k+1:ℕ):X)+1)^2):=by
       push_cast;rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
       have hk2:((k:X)+1+1)^2≤4*((k:X)+1)^2:=by nlinarith [cast_nonneg (α:=X) k]
       nlinarith [abs_nonneg (b - a)]
     exact ha1.trans (ha2.trans (mul_le_mul_of_nonneg_right
       (by linarith [div_nonneg (abs_nonneg (b - a)) (sq_nonneg (min b a))]) (by positivity)))
 have hadd:psi (a+x)+psi (a - x) - 2*psi a =
     ∑' k:ℕ,((1/(a+(k:X)) - 1/(a+x+(k:X)))+(1/(a+(k:X)) - 1/(a - x+(k:X)))):=by
   rw [(hs (a+x) hax).tsum_add (hs (a - x) hamx),← h1,← h2];ring
 rw [hadd,← tsum_mul_left]
 refine tsum_congr (fun k=>?_)
 have hk:(0:X) ≤ k:=cast_nonneg k
 have h0:a+(k:X)≠0:=by linarith
 have hp:a+x+(k:X)≠0:=by linarith
 have hm:a - x+(k:X)≠0:=by linarith
 have hsq:(a+(k:X))^2 - x^2≠0:=by
   have:(a+(k:X))^2 - x^2=(a+x+(k:X))*(a - x+(k:X)):=by ring
   rw [this];exact mul_ne_zero hp hm
 field_simp [h0,hp,hm,hsq];ring
def real_Gamma_reflection {s:X} (hs0:0 < s) (hs1:s < 1) :
   Gamma s*Gamma (1 - s)=Real.pi/sin (Real.pi*s):=by
 have hc:=Complex.Gamma_mul_Gamma_one_sub (s:ℂ)
 have hre:=congrArg Complex.re hc
 have hL:(Complex.Gamma (s:ℂ)*Complex.Gamma (1 - (s:ℂ))).re=Gamma s*Gamma (1 - s):=by
   rw [show (1:ℂ) - (s:ℂ)=((1 - s:X):ℂ) by push_cast;ring,
       Complex.Gamma_ofReal,Complex.Gamma_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
 have hR:((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(s:ℂ))).re=Real.pi/sin (Real.pi*s):=by
   rw [← Complex.ofReal_mul,← Complex.ofReal_sin,← Complex.ofReal_div,Complex.ofReal_re]
 rw [hL,hR] at hre;exact hre
def W_closed_zero_eq {x:X} (hx0:0 < x) (hx1:x < 1/8) :
   W_closed x 0=sin (Real.pi*x)^2/(2*x^2):=by
 unfold W_closed
 simp only [sub_zero,zero_div,zero_pow (by norm_num:2≠0),zero_sub]
 have href:=real_Gamma_reflection (s:=1/2+x) (by linarith) (by linarith)
 have h1m:1 - (1/2+x)=1/2 - x:=by ring
 have hsin:sin (Real.pi*(1/2+x))=cos (Real.pi*x):=by
   rw [show Real.pi*(1/2+x)=Real.pi*x+Real.pi/2 by ring,Real.sin_add_pi_div_two]
 rw [h1m,hsin] at href
 have hcos_pos:0 < cos (Real.pi*x) :=
   cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩
 have hGhalf:Gamma (1/2)*Gamma (1/2)=Real.pi:=by
   rw [Real.Gamma_one_half_eq,Real.mul_self_sqrt Real.pi_pos.le]
 rw [hGhalf,href]
 have hrat:Real.pi/(Real.pi/cos (Real.pi*x))=cos (Real.pi*x):=by
   field_simp [Real.pi_pos.ne',hcos_pos.ne']
 rw [hrat]
 have hcs:cos (Real.pi*x)^2 - 1=-sin (Real.pi*x)^2:=by
   linarith [sin_sq_add_cos_sq (Real.pi*x)]
 rw [hcs];field_simp [hx0.ne'];ring
def C_closed_zero_eq {x:X} (hx0:0 < x) (hx1:x < 1/8) :
   C_closed x 0=sin (Real.pi*x)^2/(2*x^2):=by
 unfold C_closed
 simp only [zero_add,mul_zero,sub_zero,Real.Gamma_one,one_mul,mul_one]
 have h1:=real_Gamma_reflection (s:=1/2+x) (by linarith) (by linarith)
 have h2:=real_Gamma_reflection (s:=x) hx0 (by linarith)
 have h3:=real_Gamma_reflection (s:=2*x) (by linarith) (by linarith)
 have h1m:1 - (1/2+x)=1/2 - x:=by ring
 have hsin1:sin (Real.pi*(1/2+x))=cos (Real.pi*x):=by
   rw [show Real.pi*(1/2+x)=Real.pi*x+Real.pi/2 by ring,Real.sin_add_pi_div_two]
 rw [h1m,hsin1] at h1
 have hG1x:Gamma (1+x)*Gamma (1 - x)=Real.pi*x/sin (Real.pi*x):=by
   rw [show 1+x=x+1 by ring,Gamma_add_one hx0.ne',mul_assoc,h2];ring
 have hG2x:Gamma (1+2*x)*Gamma (1 - 2*x)=2*Real.pi*x/sin (2*Real.pi*x):=by
   rw [show 1+2*x=2*x+1 by ring,Gamma_add_one (by linarith),mul_assoc,h3]
   rw [show Real.pi*(2*x)=2*Real.pi*x by ring];ring
 have hGhalf:Gamma (1/2)*Gamma (1/2)=Real.pi:=by
   rw [Real.Gamma_one_half_eq,Real.mul_self_sqrt Real.pi_pos.le]
 have hnum:Gamma (1/2)*Gamma (1/2+x)*Gamma (1/2 - x)*Gamma (1/2) =
     Real.pi^2/cos (Real.pi*x):=by
   calc Gamma (1/2)*Gamma (1/2+x)*Gamma (1/2 - x)*Gamma (1/2)
       = (Gamma (1/2)*Gamma (1/2))*(Gamma (1/2+x)*Gamma (1/2 - x)):=by ring
     _ = Real.pi*(Real.pi/cos (Real.pi*x)):=by rw [hGhalf,h1]
     _ = Real.pi^2/cos (Real.pi*x):=by ring
 have hden:2*Gamma (1 - x)*Gamma (1+x)*Gamma (1+2*x)*Gamma (1 - 2*x) =
     4*Real.pi^2*x^2/(sin (Real.pi*x)*sin (2*Real.pi*x)):=by
   calc 2*Gamma (1 - x)*Gamma (1+x)*Gamma (1+2*x)*Gamma (1 - 2*x)
       = 2*(Gamma (1+x)*Gamma (1 - x))*(Gamma (1+2*x)*Gamma (1 - 2*x)):=by ring
     _ = 2*(Real.pi*x/sin (Real.pi*x))*(2*Real.pi*x/sin (2*Real.pi*x)):=by rw [hG1x,hG2x]
     _ = 4*Real.pi^2*x^2/(sin (Real.pi*x)*sin (2*Real.pi*x)):=by ring
 rw [hnum,hden]
 have hsin2:sin (2*Real.pi*x)=2*sin (Real.pi*x)*cos (Real.pi*x):=by
   rw [show 2*Real.pi*x=2*(Real.pi*x) by ring,Real.sin_two_mul]
 have hcos_pos:0 < cos (Real.pi*x) :=
   cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩
 have hsin_pos:0 < sin (Real.pi*x) :=
   sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
 rw [hsin2];field_simp [Real.pi_pos.ne',hx0.ne',hcos_pos.ne',hsin_pos.ne'];ring
def hasDerivAt_W_closed_zero {x:X} (hx0:0 < x) (hx1:x < 1/8) :
   HasDerivAt (W_closed x) (cos (Real.pi*x)^2*g_half x) 0:=by
 set R:X → X:=fun d=>Gamma (1/2)*Gamma (1/2 - d) /
   (Gamma (1/2+x - d/2)*Gamma (1/2 - x - d/2))
 have hR0:R 0=cos (Real.pi*x):=by
   dsimp only [R];simp only [sub_zero,zero_div]
   have href:=real_Gamma_reflection (s:=1/2+x) (by linarith) (by linarith)
   rw [show 1 - (1/2+x)=1/2 - x by ring,
       show Real.pi*(1/2+x)=Real.pi*x+Real.pi/2 by ring,Real.sin_add_pi_div_two] at href
   have hGhalf:Gamma (1/2)*Gamma (1/2)=Real.pi:=by
     rw [Real.Gamma_one_half_eq,Real.mul_self_sqrt Real.pi_pos.le]
   have hcos_pos:0 < cos (Real.pi*x) :=
     cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩
   rw [hGhalf,href];field_simp [Real.pi_pos.ne',hcos_pos.ne']
 have hlogR:HasDerivAt (fun d:X=>log (R d)) (-x^2*g_half x) 0:=by
   have hev:(fun d:X=>log (R d)) =ᶠ[𝓝 (0:X)]
       (fun d=>log (Gamma (1/2))+log (Gamma (1/2+(-1)*d)) -
         log (Gamma (1/2+x+(-1/2)*d)) - log (Gamma (1/2 - x+(-1/2)*d))):=by
     filter_upwards [Ioo_mem_nhds (by norm_num:-(1/8:X) < 0) (by norm_num:(0:X) < 1/8)] with d hd
     have h1:0 < Gamma (1/2):=Gamma_pos_of_pos (by norm_num)
     have h2:0 < Gamma (1/2 - d):=Gamma_pos_of_pos (by linarith [hd.1,hd.2])
     have h3:0 < Gamma (1/2+x - d/2):=Gamma_pos_of_pos (by linarith [hd.1,hd.2])
     have h4:0 < Gamma (1/2 - x - d/2):=Gamma_pos_of_pos (by linarith [hd.1,hd.2])
     dsimp only [R]
     rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne',log_mul h1.ne' h2.ne',log_mul h3.ne' h4.ne']
     have e1:1/2+-1*d=1/2 - d:=by ring
     have e2:1/2+x+-1/2*d=1/2+x - d/2:=by ring
     have e3:1/2 - x+-1/2*d=1/2 - x - d/2:=by ring
     rw [e1,e2,e3];ring
   have hd_comp:∀ a b:X,0 < a → HasDerivAt (fun d:X=>log (Gamma (a+b*d))) (b*psi a) 0 :=
     fun a b ha=>by
       have hlin:HasDerivAt (fun d:X=>a+b*d) b 0:=by
         simpa using ((hasDerivAt_id (0:X)).const_mul b).const_add a
       have hga:HasDerivAt (fun t:X=>log (Gamma t)) (psi a) (a+b*0):=by
         simpa using hasDerivAt_log_Gamma ha
       exact (hga.comp (0:X) hlin).congr_deriv (mul_comm _ _)
   have hsum:=(((hasDerivAt_const (0:X) (log (Gamma (1/2)))).add
     (hd_comp (1/2) (-1) (by norm_num))).sub
     (hd_comp (1/2+x) (-1/2) (by linarith))).sub
     (hd_comp (1/2 - x) (-1/2) (by linarith))
   refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
   have hpsi:=psi_sym_diff (a:=1/2) (x:=x) (by norm_num) (by rw [abs_of_pos hx0];linarith)
   have hgh:(∑' k:ℕ,1/((1/2+(k:X))*((1/2+(k:X))^2 - x^2)))=g_half x:=by
     unfold g_half;refine tsum_congr (fun k=>by ring)
   rw [hgh] at hpsi;linarith
 have hR0_pos:0 < R 0:=by
   rw [hR0];exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩
 have hR_deriv:HasDerivAt R (R 0*(-x^2*g_half x)) 0:=by
   have hev:R =ᶠ[𝓝 (0:X)] (fun d=>exp (log (R d))):=by
     filter_upwards [Ioo_mem_nhds (by norm_num:-(1/8:X) < 0) (by norm_num:(0:X) < 1/8)] with d hd
     have hpos:0 < R d:=by
       dsimp only [R]
       have:=Gamma_pos_of_pos (by norm_num:(0:X) < 1/2)
       have:=Gamma_pos_of_pos (by linarith [hd.1,hd.2]:0 < 1/2 - d)
       have:=Gamma_pos_of_pos (by linarith [hd.1,hd.2]:0 < 1/2+x - d/2)
       have:=Gamma_pos_of_pos (by linarith [hd.1,hd.2]:0 < 1/2 - x - d/2)
       positivity
     exact (Real.exp_log hpos).symm
   have hexp:=hlogR.exp
   rw [Real.exp_log hR0_pos] at hexp
   exact hexp.congr_of_eventuallyEq hev
 have hpref:HasDerivAt (fun d:X=>2/(d^2 - 4*x^2)) 0 0:=by
   have h1:=((hasDerivAt_pow 2 (0:X)).sub_const (4*x^2))
   have h2:=(hasDerivAt_const (0:X) (2:X)).div h1 (by nlinarith)
   exact h2.congr_deriv (by norm_num)
 have hW_eq:W_closed x=fun d=>(2/(d^2 - 4*x^2))*(R d^2 - 1):=by ext d;rfl
 rw [hW_eq]
 have hprod:=hpref.mul ((hR_deriv.pow 2).sub_const 1)
 refine hprod.congr_deriv ?_
 rw [hR0];field_simp [hx0.ne'];ring
def hasDerivAt_C_closed_zero {x:X} (hx0:0 < x) (hx1:x < 1/8) :
   HasDerivAt (C_closed x)
     ((sin (Real.pi*x)^2/(2*x^2)) *
       (6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x)))) 0:=by
 have hC0_pos:0 < C_closed x 0:=by
   rw [C_closed_zero_eq hx0 hx1]
   have hsin:=sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx0) (by nlinarith [pi_pos])
   positivity
 have hd_comp:∀ a b:X,0 < a → HasDerivAt (fun d:X=>log (Gamma (a+b*d))) (b*psi a) 0 :=
   fun a b ha=>by
     have hlin:HasDerivAt (fun d:X=>a+b*d) b 0:=by
       simpa using ((hasDerivAt_id (0:X)).const_mul b).const_add a
     have hga:HasDerivAt (fun t:X=>log (Gamma t)) (psi a) (a+b*0):=by
       simpa using hasDerivAt_log_Gamma ha
     exact (hga.comp (0:X) hlin).congr_deriv (mul_comm _ _)
 have hlogC:HasDerivAt (fun d:X=>log (C_closed x d))
     (6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x))) 0:=by
   have hev:(fun d:X=>log (C_closed x d)) =ᶠ[𝓝 (0:X)]
       (fun d=>log (Gamma (1+1*d))+log (Gamma (1+(-3)*d)) +
         log (Gamma (1/2))+log (Gamma (1/2+x+(-1)*d)) +
         log (Gamma (1/2 - x+(-1)*d))+log (Gamma (1/2+(-1)*d)) -
         log 2 - log (Gamma (1 - x+(-1)*d)) - log (Gamma (1+x+(-1)*d)) -
         log (Gamma (1+(-1)*d)) - log (Gamma (1+2*x+(-1)*d)) -
         log (Gamma (1 - 2*x+(-1)*d))):=by
     filter_upwards [Ioo_mem_nhds (by norm_num:-(1/16:X) < 0) (by norm_num:(0:X) < 1/16)] with d hd
     have hg1:0 < Gamma (d+1):=Gamma_pos_of_pos (by linarith [hd.1])
     have hg2:0 < Gamma (1 - 3*d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg3:0 < Gamma (1/2):=Gamma_pos_of_pos (by norm_num)
     have hg4:0 < Gamma (1/2+x - d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg5:0 < Gamma (1/2 - x - d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg6:0 < Gamma (1/2 - d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg7:0 < Gamma (1 - x - d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg8:0 < Gamma (1+x - d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg9:0 < Gamma (1 - d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg10:0 < Gamma (1+2*x - d):=Gamma_pos_of_pos (by linarith [hd.2])
     have hg11:0 < Gamma (1 - 2*x - d):=Gamma_pos_of_pos (by linarith [hd.2])
     unfold C_closed
     rw [Real.log_div (by positivity) (by positivity)]
     rw [log_mul (by positivity) hg6.ne',log_mul (by positivity) hg5.ne',
         log_mul (by positivity) hg4.ne',log_mul (by positivity) hg3.ne',
         log_mul hg1.ne' hg2.ne']
     rw [log_mul (by positivity) hg11.ne',log_mul (by positivity) hg10.ne',
         log_mul (by positivity) hg9.ne',log_mul (by positivity) hg8.ne',
         log_mul (by norm_num:(2:X)≠0) hg7.ne']
     have e1:1+1*d=d+1:=by ring
     have e2:1+-3*d=1 - 3*d:=by ring
     have e3:1/2+x+-1*d=1/2+x - d:=by ring
     have e4:1/2 - x+-1*d=1/2 - x - d:=by ring
     have e5:1/2+-1*d=1/2 - d:=by ring
     have e6:1 - x+-1*d=1 - x - d:=by ring
     have e7:1+x+-1*d=1+x - d:=by ring
     have e8:1+-1*d=1 - d:=by ring
     have e9:1+2*x+-1*d=1+2*x - d:=by ring
     have e10:1 - 2*x+-1*d=1 - 2*x - d:=by ring
     rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10];ring
   have hsum:=(((((((((((hd_comp 1 1 zero_lt_one).add (hd_comp 1 (-3) zero_lt_one)).add
     (hasDerivAt_const 0 (log (Gamma (1/2))))).add
     (hd_comp (1/2+x) (-1) (by linarith))).add
     (hd_comp (1/2 - x) (-1) (by linarith))).add
     (hd_comp (1/2) (-1) (by norm_num))).sub
     (hasDerivAt_const 0 (log 2))).sub
     (hd_comp (1 - x) (-1) (by linarith))).sub
     (hd_comp (1+x) (-1) (by linarith))).sub
     (hd_comp 1 (-1) zero_lt_one)).sub
     (hd_comp (1+2*x) (-1) (by linarith))).sub
     (hd_comp (1 - 2*x) (-1) (by linarith))
   refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
   have hp1:=psi_sym_diff (a:=1/2) (x:=x) (by norm_num) (by rw [abs_of_pos hx0];linarith)
   have hp2:=psi_sym_diff (a:=1) (x:=x) zero_lt_one (by rw [abs_of_pos hx0];linarith)
   have hp3:=psi_sym_diff (a:=1) (x:=2*x) zero_lt_one (by rw [abs_of_pos (by linarith)];linarith)
   have hgh:(∑' k:ℕ,1/((1/2+(k:X))*((1/2+(k:X))^2 - x^2)))=g_half x:=by
     unfold g_half;refine tsum_congr (fun k=>by ring)
   have hg1:(∑' k:ℕ,1/((1+(k:X))*((1+(k:X))^2 - x^2)))=g_one x:=by
     unfold g_one;refine tsum_congr (fun k=>by ring)
   have hg2:(∑' k:ℕ,1/((1+(k:X))*((1+(k:X))^2 - (2*x)^2)))=g_one (2*x):=by
     unfold g_one;refine tsum_congr (fun k=>by ring)
   rw [hgh] at hp1;rw [hg1] at hp2;rw [hg2] at hp3
   have hlog2:=psi_one_sub_half
   linarith
 have hev_C:C_closed x =ᶠ[𝓝 (0:X)] (fun d=>exp (log (C_closed x d))):=by
   filter_upwards [Ioo_mem_nhds (by norm_num:-(1/16:X) < 0) (by norm_num:(0:X) < 1/16)] with d hd
   have hpos:0 < C_closed x d:=by
     unfold C_closed
     have:=Gamma_pos_of_pos (by linarith [hd.1]:0 < d+1)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1 - 3*d)
     have:=Gamma_pos_of_pos (by norm_num:(0:X) < 1/2)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1/2+x - d)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1/2 - x - d)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1/2 - d)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1 - x - d)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1+x - d)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1 - d)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1+2*x - d)
     have:=Gamma_pos_of_pos (by linarith [hd.2]:0 < 1 - 2*x - d)
     positivity
   exact (Real.exp_log hpos).symm
 have hexp:=hlogC.exp
 rw [Real.exp_log hC0_pos,C_closed_zero_eq hx0 hx1] at hexp
 exact hexp.congr_of_eventuallyEq hev_C
def B_sum_zero_eq {x:X} (hx0:0 < x) (hx1:x < 1/8) :
   ∑' n:ℕ,B_term x 0 (n+1) =
   (3/x^2)*(∫ θ in Ioo (0:X) (Real.pi/2),sin (2*x*θ)^2*(cos θ/sin θ)) +
   cos (Real.pi*x)^2*g_half x -
   (sin (Real.pi*x)^2/(2*x^2)) *
     (6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x))):=by
 have hlim_lhs:Tendsto (fun d:X=>∑' n:ℕ,B_term x d (n+1))
     (nhdsWithin 0 (Ioi 0)) (𝓝 (∑' n:ℕ,B_term x 0 (n+1))):=by
   refine tendsto_tsum_of_dominated_convergence summable_B_term_bound (fun n=>?_) ?_
   · have hc:ContinuousAt (fun d:X=>B_term x d (n+1)) 0:=by
       unfold B_term P_ex9 poch
       have hp1:∏ j∈range (3*(n+1)),(1 - 3*(0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1 - 3*0) (3*(n+1))
       have hp2:∏ j∈range (n+1),(1/2+x - (0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by linarith:0 < 1/2+x - 0) (n+1)
       have hp3:∏ j∈range (n+1),(1/2 - x - (0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by linarith:0 < 1/2 - x - 0) (n+1)
       have hp4:∏ j∈range (n+1),(1/2 - (0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1/2 - 0) (n+1)
       exact ContinuousAt.div (by fun_prop) (by fun_prop)
         (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp1) hp2) hp3) hp4)
     exact hc.tendsto.mono_left nhdsWithin_le_nhds
   · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/16)] with d hd n
     rw [Real.norm_eq_abs]
     exact B_term_abs_le (by rw [abs_of_pos hx0];linarith) hd.1.le hd.2.le n
 have hW_slope:Tendsto (fun d:X=>(W_closed x d - W_closed x 0)/d)
     (nhdsWithin 0 (Ioi 0)) (𝓝 (cos (Real.pi*x)^2*g_half x)):=by
   simpa [smul_eq_mul,div_eq_inv_mul] using (hasDerivAt_W_closed_zero hx0 hx1).tendsto_slope_zero_right
 have hC_slope:Tendsto (fun d:X=>(C_closed x d - C_closed x 0)/d)
     (nhdsWithin 0 (Ioi 0))
     (𝓝 ((sin (Real.pi*x)^2/(2*x^2)) *
       (6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x))))):=by
   simpa [smul_eq_mul,div_eq_inv_mul] using (hasDerivAt_C_closed_zero hx0 hx1).tendsto_slope_zero_right
 have hAW:=tendsto_A_sub_W_div_d hx0 hx1
 rw [tsum_W_zero_div_eq_integral hx0 hx1] at hAW
 have hlim_rhs:=(hAW.add hW_slope).sub hC_slope
 have hev:(fun d:X=>∑' n:ℕ,B_term x d (n+1)) =ᶠ[nhdsWithin 0 (Ioi 0)]
     (fun d:X=>((∑' m:ℕ,A_term x d m) - (∑' m:ℕ,W_term x d m))/d +
       (W_closed x d - W_closed x 0)/d - (C_closed x d - C_closed x 0)/d):=by
   filter_upwards [Ioo_mem_nhdsGT (by linarith:(0:X) < x/2)] with d hd
   have hA:=(au_ex9 hx0 hx1 hd.1 hd.2).1.tsum_eq
   have hW:=(watson_id hx0 hx1 hd.1 hd.2).tsum_eq
   have hWC0:W_closed x 0=C_closed x 0:=by rw [W_closed_zero_eq hx0 hx1,C_closed_zero_eq hx0 hx1]
   rw [hA,hW,hWC0];field_simp [hd.1.ne'];ring
 exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev.symm)
def sin_ge_sub_cube_div_six {u:X} (hu0:0 ≤ u):u - u^3/6 ≤ sin u:=by
 have hf2:∀ t∈Icc (0:X) u,0 ≤ t - sin t:=fun t ht=>by linarith [Real.sin_le ht.1]
 have hf1:∀ t∈Icc (0:X) u,0 ≤ cos t - 1+t^2/2:=fun t ht=>by
   have hmono:MonotoneOn (fun r:X=>cos r - 1+r^2/2) (Icc 0 u) :=
     monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun r hr=>by
       rw [interior_Icc] at hr
       have hd:HasDerivAt (fun s:X=>cos s - 1+s^2/2) (r - sin r) r :=
         (((Real.hasDerivAt_cos r).sub_const 1).add ((hasDerivAt_pow 2 r).div_const 2)).congr_deriv (by ring)
       rw [hd.deriv];exact hf2 r ⟨hr.1.le,hr.2.le⟩)
   have:=hmono ⟨le_rfl,hu0⟩ ht ht.1;simp at this;linarith
 have hmono:MonotoneOn (fun r:X=>sin r - r+r^3/6) (Icc 0 u) :=
   monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun r hr=>by
     rw [interior_Icc] at hr
     have hd:HasDerivAt (fun s:X=>sin s - s+s^3/6) (cos r - 1+r^2/2) r :=
       (((hasDerivAt_sin r).sub (hasDerivAt_id r)).add ((hasDerivAt_pow 3 r).div_const 6)).congr_deriv (by ring)
     rw [hd.deriv];exact hf1 r ⟨hr.1.le,hr.2.le⟩)
 have:=hmono ⟨le_rfl,hu0⟩ ⟨hu0,le_rfl⟩ hu0;simp at this;linarith
def sin_sq_sub_sq_bounds {u:X} (hu0:0 ≤ u) (hu1:u≤1) :
   u^2 - u^4/3 ≤ sin u^2∧sin u^2 ≤ u^2:=by
 have hup:sin u ≤ u:=Real.sin_le hu0
 have hlo:u - u^3/6 ≤ sin u:=sin_ge_sub_cube_div_six hu0
 have hsnn:0 ≤ sin u:=Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_gt_three])
 refine ⟨?_,by nlinarith⟩
 have hu2:u^2≤1:=by nlinarith
 have hnn:0 ≤ u - u^3/6:=by nlinarith
 have hsq:(u - u^3/6)^2 ≤ sin u^2:=pow_le_pow_left₀ hnn hlo 2
 nlinarith [pow_nonneg hu0 6]
def tendsto_sin_sq_sub_sq_div_pow4 :
   Tendsto (fun u:X=>(sin u^2 - u^2)/u^4) (nhdsWithin 0 (Ioi 0)) (𝓝 (-(1/3:X))):=by
 have hup5:∀ u:X,0 ≤ u → u≤1 → sin u ≤ u - u^3/6+u^5/120:=fun u hu0 hu1=>by
   have hcos_lb:∀ t∈Icc (0:X) u,0≤1 - t^2/2+t^4/24 - cos t:=fun t ht=>by
     have h1:MonotoneOn (fun r:X=>1 - r^2/2+r^4/24 - cos r) (Icc 0 u) :=
       monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun r hr=>by
         rw [interior_Icc] at hr
         have hd:HasDerivAt (fun s:X=>1 - s^2/2+s^4/24 - cos s)
             (sin r - r+r^3/6) r :=
           ((((hasDerivAt_const r 1).sub ((hasDerivAt_pow 2 r).div_const 2)).add
             ((hasDerivAt_pow 4 r).div_const 24)).sub (Real.hasDerivAt_cos r)).congr_deriv (by ring)
         rw [hd.deriv];linarith [sin_ge_sub_cube_div_six hr.1.le])
     have:=h1 ⟨le_rfl,hu0⟩ ht ht.1;simp at this;linarith
   have h2:MonotoneOn (fun r:X=>r - r^3/6+r^5/120 - sin r) (Icc 0 u) :=
     monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun r hr=>by
       rw [interior_Icc] at hr
       have hd:HasDerivAt (fun s:X=>s - s^3/6+s^5/120 - sin s)
           (1 - r^2/2+r^4/24 - cos r) r :=
         ((((hasDerivAt_id r).sub ((hasDerivAt_pow 3 r).div_const 6)).add
           ((hasDerivAt_pow 5 r).div_const 120)).sub (hasDerivAt_sin r)).congr_deriv (by ring)
       rw [hd.deriv];exact hcos_lb r ⟨hr.1.le,hr.2.le⟩)
   have:=h2 ⟨le_rfl,hu0⟩ ⟨hu0,le_rfl⟩ hu0;simp at this;linarith
 have hup_lim:Tendsto (fun u:X=>-(1/3:X)+u^2) (nhdsWithin 0 (Ioi 0)) (𝓝 (-(1/3:X))):=by
   simpa using (tendsto_const_nhds (x:=-(1/3:X))).add
     (((tendsto_id (x:=𝓝 (0:X))).pow 2).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
 · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1)] with u hu
   have hb:=(sin_sq_sub_sq_bounds hu.1.le hu.2.le).1
   rw [le_div_iff₀ (pow_pos hu.1 4)];linarith
 · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1)] with u hu
   have h5:=hup5 u hu.1.le hu.2.le
   have hsnn:=Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2,Real.pi_gt_three])
   have hsq:sin u^2≤(u - u^3/6+u^5/120)^2:=pow_le_pow_left₀ hsnn h5 2
   rw [div_le_iff₀ (pow_pos hu.1 4)]
   have hexp:(u - u^3/6+u^5/120)^2 - u^2 =
       -(1/3:X)*u^4+(2/45:X)*u^6 - (1/360:X)*u^8+(1/14400:X)*u^10:=by ring
   have hu2:u^2≤1:=by nlinarith [hu.1,hu.2]
   have hu6:0 ≤ u^6:=by positivity
   have hu8:u^8 ≤ u^6:=by have:u^8=u^6*u^2:=(by ring);nlinarith
   have hu10:u^10 ≤ u^6:=by have:u^10=u^8*u^2:=(by ring);nlinarith
   nlinarith
def g_half_zero:g_half 0=7*zeta3:=by
 unfold g_half
 have h1:(∑' k:ℕ,1/(((k:X)+1/2)*(((k:X)+1/2)^2 - (0:X)^2))) =
     8*∑' k:ℕ,1/(2*(k:X)+1)^3:=by
   rw [← tsum_mul_left];refine tsum_congr (fun k=>by
     field_simp [show (k:X)+1/2≠0 by positivity,show 2*(k:X)+1≠0 by positivity];ring)
 rw [h1,tsum_odd_pow_three];ring
def g_one_zero:g_one 0=zeta3:=by
 unfold g_one zeta3
 refine tsum_congr (fun k=>by ring)
def tendsto_g_half_zero:Tendsto g_half (nhdsWithin 0 (Ioi 0)) (𝓝 (7*zeta3)):=by
 rw [← g_half_zero]
 refine tendsto_tsum_of_dominated_convergence ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left 16)
   (fun k=>?_) ?_
 · have hc:ContinuousAt (fun x:X=>1/(((k:X)+1/2)*(((k:X)+1/2)^2 - x^2))) 0 :=
     ContinuousAt.div continuousAt_const (by fun_prop) (by ring_nf;positivity)
   exact hc.tendsto.mono_left nhdsWithin_le_nhds
 · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/4)] with x hx k
   have hk:(0:X) ≤ k:=cast_nonneg k
   have hden1:(1/2:X)*((k:X)+1/2)^2≤((k:X)+1/2)^2 - x^2:=by nlinarith [hx.1,hx.2]
   have hden2:(1/16:X)*((k:X)+1)^3≤((k:X)+1/2)*(((k:X)+1/2)^2 - x^2):=by
     have h1:(1/2:X)*((k:X)+1)≤(k:X)+1/2:=by linarith
     have h2:(1/8:X)*((k:X)+1)^3≤((k:X)+1/2)^3:=by nlinarith
     nlinarith
   rw [Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one (lt_of_lt_of_le (by positivity) hden2))]
   calc 1/(((k:X)+1/2)*(((k:X)+1/2)^2 - x^2))
       ≤ 1/((1/16:X)*((k:X)+1)^3):=div_le_div_of_nonneg_left zero_le_one (by positivity) hden2
     _ = 16*(1/((k:X)+1)^3):=by rw [div_mul_eq_div_div];ring
def tendsto_g_one_zero:Tendsto g_one (nhdsWithin 0 (Ioi 0)) (𝓝 zeta3):=by
 rw [← g_one_zero]
 refine tendsto_tsum_of_dominated_convergence ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left 2)
   (fun k=>?_) ?_
 · have hc:ContinuousAt (fun x:X=>1/(((k:X)+1)*(((k:X)+1)^2 - x^2))) 0 :=
     ContinuousAt.div continuousAt_const (by fun_prop) (by ring_nf;positivity)
   exact hc.tendsto.mono_left nhdsWithin_le_nhds
 · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/2)] with x hx k
   have hk:(0:X) ≤ k:=cast_nonneg k
   have hden1:(1/2:X)*((k:X)+1)^2≤((k:X)+1)^2 - x^2:=by nlinarith [hx.1,hx.2]
   have hden:(1/2:X)*((k:X)+1)^3≤((k:X)+1)*(((k:X)+1)^2 - x^2):=by nlinarith
   rw [Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one (lt_of_lt_of_le (by positivity) hden))]
   calc 1/(((k:X)+1)*(((k:X)+1)^2 - x^2))
       ≤ 1/((1/2:X)*((k:X)+1)^3):=div_le_div_of_nonneg_left zero_le_one (by positivity) hden
     _ = 2*(1/((k:X)+1)^3):=by rw [div_mul_eq_div_div];ring
def tendsto_g_half_sub_div_sq :
   Tendsto (fun x:X=>(g_half x - 7*zeta3)/x^2) (nhdsWithin 0 (Ioi 0)) (𝓝 (31*zeta5)):=by
 have hval:∑' k:ℕ,1/((k:X)+1/2)^5=31*zeta5:=by
   have h1:(∑' k:ℕ,1/((k:X)+1/2)^5)=32*∑' k:ℕ,1/(2*(k:X)+1)^5:=by
     rw [← tsum_mul_left];refine tsum_congr (fun k=>by
       field_simp [show (k:X)+1/2≠0 by positivity,show 2*(k:X)+1≠0 by positivity];ring)
   rw [h1,tsum_odd_pow_five];ring
 rw [← hval]
 have hev:(fun x:X=>(g_half x - 7*zeta3)/x^2) =ᶠ[nhdsWithin 0 (Ioi 0)]
     (fun x:X=>∑' k:ℕ,1/(((k:X)+1/2)^3*(((k:X)+1/2)^2 - x^2))):=by
   filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/4)] with x hx
   rw [← g_half_zero]
   unfold g_half
   have hs1:Summable (fun k:ℕ=>1/(((k:X)+1/2)*(((k:X)+1/2)^2 - x^2))) :=
     Summable.of_nonneg_of_le (fun k=>by
         have:(0:X) ≤ k:=cast_nonneg k
         have:0 < ((k:X)+1/2)^2 - x^2:=(by nlinarith [hx.1,hx.2])
         positivity)
       (fun k=>by
         have hk:(0:X) ≤ k:=cast_nonneg k
         have hden:(1/16:X)*((k:X)+1)^3≤((k:X)+1/2)*(((k:X)+1/2)^2 - x^2):=by
           have:(1/2:X)*((k:X)+1/2)^2≤((k:X)+1/2)^2 - x^2:=by nlinarith [hx.1,hx.2]
           have:(1/8:X)*((k:X)+1)^3≤((k:X)+1/2)^3:=by nlinarith
           nlinarith
         calc 1/(((k:X)+1/2)*(((k:X)+1/2)^2 - x^2))
             ≤ 1/((1/16:X)*((k:X)+1)^3):=div_le_div_of_nonneg_left zero_le_one (by positivity) hden
           _ = 16*(1/((k:X)+1)^3):=by rw [div_mul_eq_div_div];ring)
       ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left 16)
   have hs0:Summable (fun k:ℕ=>1/(((k:X)+1/2)*(((k:X)+1/2)^2 - (0:X)^2))) :=
     Summable.of_nonneg_of_le (fun k=>by simp only [sq,zero_mul,sub_zero];positivity)
       (fun k=>by
         have hk:(0:X) ≤ k:=cast_nonneg k
         have hden:(1/8:X)*((k:X)+1)^3≤((k:X)+1/2)*(((k:X)+1/2)^2 - (0:X)^2):=by nlinarith
         calc 1/(((k:X)+1/2)*(((k:X)+1/2)^2 - (0:X)^2))
             ≤ 1/((1/8:X)*((k:X)+1)^3):=div_le_div_of_nonneg_left zero_le_one (by positivity) hden
           _ = 8*(1/((k:X)+1)^3):=by rw [div_mul_eq_div_div];ring)
       ((summable_inv_nat_add_one_pow (by norm_num:1 < 3)).mul_left 8)
   rw [← hs1.tsum_sub hs0,← tsum_div_const]
   refine tsum_congr (fun k=>?_)
   have hk:(0:X) ≤ k:=cast_nonneg k
   set A:X:=(k:X)+1/2
   have hA:A≠0:=by dsimp [A];positivity
   have hB:A^2 - x^2≠0:=by dsimp [A];nlinarith [hx.1,hx.2]
   have h0:A^2 - (0:X)^2=A^2:=by ring
   rw [h0];field_simp [hA,hB,hx.1.ne'];ring
 rw [tendsto_congr' hev]
 refine tendsto_tsum_of_dominated_convergence ((summable_inv_nat_add_one_pow (by norm_num:1 < 5)).mul_left 64)
   (fun k=>?_) ?_
 · have hc:ContinuousAt (fun x:X=>1/(((k:X)+1/2)^3*(((k:X)+1/2)^2 - x^2))) 0 :=
     ContinuousAt.div continuousAt_const (by fun_prop) (by ring_nf;positivity)
   have h0:1/(((k:X)+1/2)^3*(((k:X)+1/2)^2 - (0:X)^2))=1/((k:X)+1/2)^5:=by
     field_simp [show (k:X)+1/2≠0 by positivity];ring
   rw [← h0];exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/4)] with x hx k
   have hk:(0:X) ≤ k:=cast_nonneg k
   have hden1:(1/2:X)*((k:X)+1/2)^2≤((k:X)+1/2)^2 - x^2:=by nlinarith [hx.1,hx.2]
   have hden2:(1/64:X)*((k:X)+1)^5≤((k:X)+1/2)^3*(((k:X)+1/2)^2 - x^2):=by
     have h1:(1/32:X)*((k:X)+1)^5≤((k:X)+1/2)^5:=by
       have:(1/2:X)*((k:X)+1)≤(k:X)+1/2:=by linarith
       have:=pow_le_pow_left₀ (by positivity) this 5
       linarith [show ((1/2:X)*((k:X)+1))^5=(1/32:X)*((k:X)+1)^5 by ring]
     nlinarith [pow_nonneg (show 0≤(k:X)+1/2 by positivity) 3]
   rw [Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one (lt_of_lt_of_le (by positivity) hden2))]
   calc 1/(((k:X)+1/2)^3*(((k:X)+1/2)^2 - x^2))
       ≤ 1/((1/64:X)*((k:X)+1)^5):=div_le_div_of_nonneg_left zero_le_one (by positivity) hden2
     _ = 64*(1/((k:X)+1)^5):=by rw [div_mul_eq_div_div];ring
def tendsto_B_sum_zero_rhs_val :
   Tendsto (fun x:X=>∑' n:ℕ,B_term x 0 (n+1)) (nhdsWithin 0 (Ioi 0)) (𝓝 (-(7/2)*zeta3)):=by
 have hT1:Tendsto (fun x:X=>(3/x^2)*∫ θ in Ioo (0:X) (Real.pi/2),
     sin (2*x*θ)^2*(cos θ/sin θ))
     (nhdsWithin 0 (Ioi 0)) (𝓝 (3*Real.pi^2*log 2 - 21/2*zeta3)):=by
   have hval:12*∫ θ in Ioo (0:X) (Real.pi/2),θ^2*(cos θ/sin θ) =
       3*Real.pi^2*log 2 - 21/2*zeta3:=by rw [integral_theta_sq_cot];ring
   rw [← hval]
   have hev:(fun x:X=>(3/x^2)*∫ θ in Ioo (0:X) (Real.pi/2),
       sin (2*x*θ)^2*(cos θ/sin θ)) =ᶠ[nhdsWithin 0 (Ioi 0)]
       (fun x:X=>12*∫ θ in Ioo (0:X) (Real.pi/2),
         (sin (2*x*θ)/(2*x*θ))^2*(θ^2*(cos θ/sin θ))):=by
     filter_upwards [self_mem_nhdsWithin] with x hx
     have hx0:0 < x:=hx
     rw [← integral_const_mul,← integral_const_mul]
     refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ=>?_)
     field_simp [hx0.ne',hθ.1.ne'];ring
   rw [tendsto_congr' hev]
   refine Tendsto.const_mul 12 ?_
   refine tendsto_integral_filter_of_dominated_convergence (fun _=>(Real.pi:X))
     (Eventually.of_forall fun _=>by fun_prop) ?_ (integrableOn_const (hs:=measure_Ioo_lt_top.ne)) ?_
   · filter_upwards [self_mem_nhdsWithin] with x hx
     have hx0:0 < x:=hx
     exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
       have hθ0:0 < θ:=hθ.1
       have hs:=sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2,pi_pos])
       have hc:=cos_pos_of_mem_Ioo ⟨by linarith [hθ0,pi_pos],hθ.2⟩
       have hsin_lb:θ/2 ≤ sin θ:=by
         have h1:=mul_le_sin hθ0.le hθ.2.le
         have h2:(1/2:X)≤2/Real.pi:=by rw [div_le_div_iff₀ (by norm_num) pi_pos];linarith [pi_lt_four]
         nlinarith [hθ0]
       have h2xθ:0 < 2*x*θ:=by positivity
       have hrat : |sin (2*x*θ)/(2*x*θ)| ≤ 1:=by
         rw [abs_div,abs_of_pos h2xθ,div_le_one h2xθ]
         calc |sin (2*x*θ)| ≤ |2*x*θ|:=Real.abs_sin_le_abs
           _ = 2*x*θ:=abs_of_pos h2xθ
       rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
       have h1:(sin (2*x*θ)/(2*x*θ))^2≤1:=by
         rw [← sq_abs];nlinarith [abs_nonneg (sin (2*x*θ)/(2*x*θ))]
       have h2:θ^2*(cos θ/sin θ)≤2*θ:=by
         have:cos θ/sin θ≤2/θ:=by rw [div_le_div_iff₀ hs hθ0];nlinarith [cos_le_one θ,hθ0]
         calc θ^2*(cos θ/sin θ)≤θ^2*(2/θ):=mul_le_mul_of_nonneg_left this (sq_nonneg _)
           _ = 2*θ:=by field_simp [hθ0.ne']
       have h3:(sin (2*x*θ)/(2*x*θ))^2*(θ^2*(cos θ/sin θ))≤1*(2*θ) :=
         mul_le_mul h1 h2 (by positivity) zero_le_one
       linarith [hθ.2])
   · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
       have hθ0:0 < θ:=hθ.1
       have hsin_lim:Tendsto (fun x:X=>sin (2*x*θ)/(2*x*θ)) (nhdsWithin 0 (Ioi 0)) (𝓝 1):=by
         have h1:HasDerivAt (fun x:X=>sin (2*x*θ)) (2*θ) 0:=by
           have ha:HasDerivAt (fun x:X=>2*x*θ) (2*θ) 0 :=
             (((hasDerivAt_id (0:X)).const_mul 2).mul_const θ).congr_deriv (by ring)
           have hsin0:HasDerivAt sin (cos 0) (2*0*θ):=by simpa using hasDerivAt_sin 0
           exact (hsin0.comp (0:X) ha).congr_deriv (by rw [Real.cos_zero,one_mul])
         have hs:=h1.tendsto_slope_zero_right.div_const (2*θ)
         rw [div_self (by positivity:2*θ≠0)] at hs
         refine hs.congr' (by
           filter_upwards [self_mem_nhdsWithin] with x hx
           have hx0:0 < x:=hx
           simp [smul_eq_mul];field_simp [hx0.ne',hθ0.ne'])
       simpa using (hsin_lim.pow 2).mul_const (θ^2*(cos θ/sin θ)))
 have hT2:Tendsto (fun x:X=>cos (Real.pi*x)^2*g_half x)
     (nhdsWithin 0 (Ioi 0)) (𝓝 (7*zeta3)):=by
   have hcos:Tendsto (fun x:X=>cos (Real.pi*x)^2) (nhdsWithin 0 (Ioi 0)) (𝓝 1):=by
     have hc:ContinuousAt (fun x:X=>cos (Real.pi*x)^2) 0:=by fun_prop
     simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
   simpa using hcos.mul tendsto_g_half_zero
 have hsin_pi:Tendsto (fun x:X=>sin (Real.pi*x)/x) (nhdsWithin 0 (Ioi 0)) (𝓝 Real.pi):=by
   have h1:HasDerivAt (fun x:X=>sin (Real.pi*x)) Real.pi 0:=by
     have ha:HasDerivAt (fun x:X=>Real.pi*x) Real.pi 0:=by simpa using (hasDerivAt_id (0:X)).const_mul Real.pi
     have hsin0:HasDerivAt sin (cos 0) (Real.pi*0):=by simpa using hasDerivAt_sin 0
     exact (hsin0.comp (0:X) ha).congr_deriv (by simp)
   simpa [smul_eq_mul,div_eq_inv_mul] using h1.tendsto_slope_zero_right
 have hT3:Tendsto (fun x:X=>(sin (Real.pi*x)^2/(2*x^2)) *
     (6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x))))
     (nhdsWithin 0 (Ioi 0)) (𝓝 (3*Real.pi^2*log 2)):=by
   have hpref:Tendsto (fun x:X=>sin (Real.pi*x)^2/(2*x^2))
       (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi^2/2)):=by
     refine ((hsin_pi.pow 2).div_const 2).congr' ?_
     filter_upwards [self_mem_nhdsWithin] with x hx
     have hx0:0 < x:=hx
     field_simp [hx0.ne']
   have hg2:Tendsto (fun x:X=>g_one (2*x)) (nhdsWithin 0 (Ioi 0)) (𝓝 zeta3) :=
     tendsto_g_one_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
       (by simpa using ((tendsto_id (x:=𝓝 (0:X))).const_mul 2).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
       (by filter_upwards [self_mem_nhdsWithin] with x hx;have hx0:0 < x:=hx;exact mul_pos two_pos hx0))
   have hpar:Tendsto (fun x:X=>6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x)))
       (nhdsWithin 0 (Ioi 0)) (𝓝 (6*log 2)):=by
     have h0:=(((tendsto_id.pow 2).const_mul 2).mono_left nhdsWithin_le_nhds).mul
       ((tendsto_g_half_zero.sub tendsto_g_one_zero).sub (hg2.const_mul 4))
     simpa using tendsto_const_nhds.add h0
   have hprod:=hpref.mul hpar
   have heq:Real.pi^2/2*(6*log 2)=3*Real.pi^2*log 2:=by ring
   rwa [heq] at hprod
 have hcomb:=(hT1.add hT2).sub hT3
 have heq:(3*Real.pi^2*log 2 - 21/2*zeta3)+7*zeta3 - 3*Real.pi^2*log 2 =
     -(7/2)*zeta3:=by ring
 rw [heq] at hcomb
 refine hcomb.congr' ?_
 filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/8)] with x hx
 exact (B_sum_zero_eq hx.1 hx.2).symm
def B_sum_zero_at_zero:∑' n:ℕ,B_term 0 0 (n+1)=-(7/2)*zeta3:=by
 have hlim:Tendsto (fun x:X=>∑' n:ℕ,B_term x 0 (n+1))
     (nhdsWithin 0 (Ioi 0)) (𝓝 (∑' n:ℕ,B_term 0 0 (n+1))):=by
   refine tendsto_tsum_of_dominated_convergence summable_B_term_bound (fun n=>?_) ?_
   · have hc:ContinuousAt (fun x:X=>B_term x 0 (n+1)) 0:=by
       unfold B_term P_ex9 poch
       have hp1:∏ j∈range (3*(n+1)),(1 - 3*(0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1 - 3*0) (3*(n+1))
       have hp2:∏ j∈range (n+1),(1/2+(0:X) - 0+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1/2+0 - 0) (n+1)
       have hp3:∏ j∈range (n+1),(1/2 - (0:X) - 0+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1/2 - 0 - 0) (n+1)
       have hp4:∏ j∈range (n+1),(1/2 - (0:X)+(j:X))≠0:=by
         simpa [poch] using poch_ne_zero (by norm_num:(0:X) < 1/2 - 0) (n+1)
       exact ContinuousAt.div (by fun_prop) (by fun_prop)
         (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp1) hp2) hp3) hp4)
     exact hc.tendsto.mono_left nhdsWithin_le_nhds
   · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/8)] with x hx n
     rw [Real.norm_eq_abs];exact B_term_abs_le (by rw [abs_of_pos hx.1];linarith [hx.2]) le_rfl (by norm_num) n
 exact tendsto_nhds_unique hlim tendsto_B_sum_zero_rhs_val
def tendsto_B_sum_zero_coeff2 :
   Tendsto (fun x:X=>((∑' n:ℕ,B_term x 0 (n+1)) - (∑' n:ℕ,B_term 0 0 (n+1)))/x^2)
     (nhdsWithin 0 (Ioi 0)) (𝓝 (-(31/2)*zeta5)):=by
 have hsin_pi:Tendsto (fun x:X=>sin (Real.pi*x)/x) (nhdsWithin 0 (Ioi 0)) (𝓝 Real.pi):=by
   have h1:HasDerivAt (fun x:X=>sin (Real.pi*x)) Real.pi 0:=by
     have ha:HasDerivAt (fun x:X=>Real.pi*x) Real.pi 0:=by simpa using (hasDerivAt_id (0:X)).const_mul Real.pi
     have hsin0:HasDerivAt sin (cos 0) (Real.pi*0):=by simpa using hasDerivAt_sin 0
     exact (hsin0.comp (0:X) ha).congr_deriv (by simp)
   simpa [smul_eq_mul,div_eq_inv_mul] using h1.tendsto_slope_zero_right
 have hT1:Tendsto (fun x:X =>
     ((3/x^2)*(∫ θ in Ioo (0:X) (Real.pi/2),sin (2*x*θ)^2*(cos θ/sin θ)) -
       (3*Real.pi^2*log 2 - 21/2*zeta3))/x^2)
     (nhdsWithin 0 (Ioi 0)) (𝓝 (-Real.pi^4*log 2+9*Real.pi^2*zeta3 - 93/2*zeta5)):=by
   have hval:-16*∫ θ in Ioo (0:X) (Real.pi/2),θ^4*(cos θ/sin θ) =
       -Real.pi^4*log 2+9*Real.pi^2*zeta3 - 93/2*zeta5:=by
     rw [integral_theta_pow4_cot];ring
   rw [← hval]
   have h3pi:3*Real.pi^2*log 2 - 21/2*zeta3 =
       12*∫ θ in Ioo (0:X) (Real.pi/2),θ^2*(cos θ/sin θ):=by
     rw [integral_theta_sq_cot];ring
   have hev:(fun x:X =>
       ((3/x^2)*(∫ θ in Ioo (0:X) (Real.pi/2),sin (2*x*θ)^2*(cos θ/sin θ)) -
         (3*Real.pi^2*log 2 - 21/2*zeta3))/x^2) =ᶠ[nhdsWithin 0 (Ioi 0)]
       (fun x:X=>48*∫ θ in Ioo (0:X) (Real.pi/2),
         ((sin (2*x*θ)^2 - (2*x*θ)^2)/(2*x*θ)^4)*(θ^4*(cos θ/sin θ))):=by
     filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/8)] with x hx
     rw [h3pi]
     have hint1:IntegrableOn (fun θ:X=>sin (2*x*θ)^2*(cos θ/sin θ))
         (Ioo 0 (Real.pi/2)) volume:=by
       refine Integrable.mono' (integrableOn_const (C:=2*Real.pi) (hs:=measure_Ioo_lt_top.ne))
         (by fun_prop) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
           have hθ0:0 < θ:=hθ.1
           have hs:=sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2,pi_pos])
           have hc:=cos_pos_of_mem_Ioo ⟨by linarith [hθ0,pi_pos],hθ.2⟩
           have hsin_lb:θ/2 ≤ sin θ:=by
             have:=mul_le_sin hθ0.le hθ.2.le
             have:(1/2:X)≤2/Real.pi:=by rw [div_le_div_iff₀ (by norm_num) pi_pos];linarith [pi_lt_four]
             nlinarith [hθ0]
           have h2xθ:0 < 2*x*θ:=mul_pos (mul_pos two_pos hx.1) hθ0
           have h1:sin (2*x*θ)^2≤(2*x*θ)^2:=by
             rw [← sq_abs (sin _)];exact pow_le_pow_left₀ (abs_nonneg _)
               (calc |sin (2*x*θ)| ≤ |2*x*θ|:=Real.abs_sin_le_abs
                 _ = 2*x*θ:=abs_of_pos h2xθ) 2
           have h2:cos θ/sin θ≤2/θ:=by rw [div_le_div_iff₀ hs hθ0];nlinarith [cos_le_one θ,hθ0]
           rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
           have hx2:x^2≤1/64:=by nlinarith [hx.1,hx.2]
           calc sin (2*x*θ)^2*(cos θ/sin θ)≤(2*x*θ)^2*(2/θ) :=
                 mul_le_mul h1 h2 (by positivity) (by positivity)
             _ = 8*x^2*θ:=by field_simp [hθ0.ne'];ring
             _≤2*Real.pi:=by nlinarith [hx2,hθ0,hθ.2,pi_pos]))
     have hint2:IntegrableOn (fun θ:X=>θ^2*(cos θ/sin θ)) (Ioo 0 (Real.pi/2)) volume:=by
       refine Integrable.mono' (integrableOn_const (C:=Real.pi) (hs:=measure_Ioo_lt_top.ne))
         (by fun_prop) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
           have hθ0:0 < θ:=hθ.1
           have hs:=sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2,pi_pos])
           have hc:=cos_pos_of_mem_Ioo ⟨by linarith [hθ0,pi_pos],hθ.2⟩
           have hsin_lb:θ/2 ≤ sin θ:=by
             have:=mul_le_sin hθ0.le hθ.2.le
             have:(1/2:X)≤2/Real.pi:=by rw [div_le_div_iff₀ (by norm_num) pi_pos];linarith [pi_lt_four]
             nlinarith [hθ0]
           have h2:cos θ/sin θ≤2/θ:=by rw [div_le_div_iff₀ hs hθ0];nlinarith [cos_le_one θ,hθ0]
           rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
           calc θ^2*(cos θ/sin θ)≤θ^2*(2/θ):=mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
             _ = 2*θ:=by field_simp [hθ0.ne']
             _ ≤ Real.pi:=by linarith [hθ.2]))
     rw [← integral_const_mul,← integral_const_mul,← integral_sub (hint1.const_mul _) (hint2.const_mul _),
         ← integral_div,← integral_const_mul]
     refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ=>?_)
     field_simp [hx.1.ne',hθ.1.ne'];ring
   rw [tendsto_congr' hev]
   have h48:-16*∫ θ in Ioo (0:X) (Real.pi/2),θ^4*(cos θ/sin θ) =
       48*∫ θ in Ioo (0:X) (Real.pi/2),-(1/3:X)*(θ^4*(cos θ/sin θ)):=by
     rw [integral_const_mul];ring
   rw [h48]
   refine Tendsto.const_mul 48 ?_
   refine tendsto_integral_filter_of_dominated_convergence (fun _=>(16:X))
     (Eventually.of_forall fun _=>by fun_prop) ?_ (integrableOn_const (hs:=measure_Ioo_lt_top.ne)) ?_
   · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/8)] with x hx
     exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
       have hθ0:0 < θ:=hθ.1
       have hu0:0 < 2*x*θ:=mul_pos (mul_pos two_pos hx.1) hθ0
       have hu1:2*x*θ≤1:=by nlinarith [hx.1,hx.2,hθ0,hθ.2,pi_lt_four]
       have hb:=sin_sq_sub_sq_bounds hu0.le hu1
       have hrat : |(sin (2*x*θ)^2 - (2*x*θ)^2)/(2*x*θ)^4| ≤ 1/3:=by
         rw [abs_div,abs_of_pos (pow_pos hu0 4),div_le_iff₀ (pow_pos hu0 4),abs_le]
         exact ⟨by linarith [hb.1],by linarith [hb.2,pow_nonneg hu0.le 4]⟩
       have hs:=sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2,pi_pos])
       have hc:=cos_pos_of_mem_Ioo ⟨by linarith [hθ0,pi_pos],hθ.2⟩
       have hsin_lb:θ/2 ≤ sin θ:=by
         have:=mul_le_sin hθ0.le hθ.2.le
         have:(1/2:X)≤2/Real.pi:=by rw [div_le_div_iff₀ (by norm_num) pi_pos];linarith [pi_lt_four]
         nlinarith [hθ0]
       have hcot:θ^4*(cos θ/sin θ)≤2*θ^3:=by
         have h2:cos θ/sin θ≤2/θ:=by rw [div_le_div_iff₀ hs hθ0];nlinarith [cos_le_one θ,hθ0]
         calc θ^4*(cos θ/sin θ)≤θ^4*(2/θ):=mul_le_mul_of_nonneg_left h2 (by positivity)
           _ = 2*θ^3:=by field_simp [hθ0.ne']
       have hθ3:θ^3≤8:=by
         have:θ≤2:=by linarith [hθ.2,pi_lt_four]
         exact le_trans (pow_le_pow_left₀ hθ0.le this 3) (by norm_num)
       rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤θ^4*(cos θ/sin θ))]
       calc |(sin (2*x*θ)^2 - (2*x*θ)^2)/(2*x*θ)^4| * (θ^4*(cos θ/sin θ))
           ≤ (1/3)*(2*θ^3):=mul_le_mul hrat hcot (by positivity) (by norm_num)
         _≤16:=by linarith)
   · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun θ hθ=>by
       have hθ0:0 < θ:=hθ.1
       have hcomp:Tendsto (fun x:X=>(sin (2*x*θ)^2 - (2*x*θ)^2)/(2*x*θ)^4)
           (nhdsWithin 0 (Ioi 0)) (𝓝 (-(1/3:X))) :=
         tendsto_sin_sq_sub_sq_div_pow4.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
           (by simpa using (((tendsto_id (x:=𝓝 (0:X))).const_mul 2).mul_const θ).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
           (by filter_upwards [self_mem_nhdsWithin] with x hx;have hx0:0 < x:=hx;exact mul_pos (mul_pos two_pos hx0) hθ0))
       exact hcomp.mul_const _)
 have hT2:Tendsto (fun x:X=>(cos (Real.pi*x)^2*g_half x - 7*zeta3)/x^2)
     (nhdsWithin 0 (Ioi 0)) (𝓝 (-7*Real.pi^2*zeta3+31*zeta5)):=by
   have hsplit:(fun x:X=>(cos (Real.pi*x)^2*g_half x - 7*zeta3)/x^2) =ᶠ[nhdsWithin 0 (Ioi 0)]
       (fun x:X=>-(sin (Real.pi*x)/x)^2*g_half x+(g_half x - 7*zeta3)/x^2):=by
     filter_upwards [self_mem_nhdsWithin] with x hx
     have hx0:0 < x:=hx
     have hcs:cos (Real.pi*x)^2=1 - sin (Real.pi*x)^2:=by linarith [sin_sq_add_cos_sq (Real.pi*x)]
     rw [hcs];field_simp [hx0.ne'];ring
   rw [tendsto_congr' hsplit]
   have h1:=((hsin_pi.pow 2).neg.mul tendsto_g_half_zero).add tendsto_g_half_sub_div_sq
   convert h1 using 2;ring
 have hT3:Tendsto (fun x:X =>
     ((sin (Real.pi*x)^2/(2*x^2)) *
       (6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x))) -
       3*Real.pi^2*log 2)/x^2)
     (nhdsWithin 0 (Ioi 0)) (𝓝 (-Real.pi^4*log 2+2*Real.pi^2*zeta3)):=by
   have hsplit:(fun x:X =>
       ((sin (Real.pi*x)^2/(2*x^2)) *
         (6*log 2+2*x^2*(g_half x - g_one x - 4*g_one (2*x))) -
         3*Real.pi^2*log 2)/x^2) =ᶠ[nhdsWithin 0 (Ioi 0)]
       (fun x:X=>3*Real.pi^4*log 2*((sin (Real.pi*x)^2 - (Real.pi*x)^2)/(Real.pi*x)^4) +
         (sin (Real.pi*x)/x)^2*(g_half x - g_one x - 4*g_one (2*x))):=by
     filter_upwards [self_mem_nhdsWithin] with x hx
     have hx0:0 < x:=hx
     field_simp [hx0.ne',Real.pi_pos.ne'];ring
   rw [tendsto_congr' hsplit]
   have hcomp:Tendsto (fun x:X=>(sin (Real.pi*x)^2 - (Real.pi*x)^2)/(Real.pi*x)^4)
       (nhdsWithin 0 (Ioi 0)) (𝓝 (-(1/3:X))) :=
     tendsto_sin_sq_sub_sq_div_pow4.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
       (by simpa using ((tendsto_id (x:=𝓝 (0:X))).const_mul Real.pi).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
       (by filter_upwards [self_mem_nhdsWithin] with x hx;exact mul_pos pi_pos hx))
   have hg2:Tendsto (fun x:X=>g_one (2*x)) (nhdsWithin 0 (Ioi 0)) (𝓝 zeta3) :=
     tendsto_g_one_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
       (by simpa using ((tendsto_id (x:=𝓝 (0:X))).const_mul 2).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
       (by filter_upwards [self_mem_nhdsWithin] with x hx;have hx0:0 < x:=hx;exact mul_pos two_pos hx0))
   have h1:=(hcomp.const_mul (3*Real.pi^4*log 2)).add
     ((hsin_pi.pow 2).mul ((tendsto_g_half_zero.sub tendsto_g_one_zero).sub (hg2.const_mul 4)))
   convert h1 using 2;ring
 have hcomb:=(hT1.add hT2).sub hT3
 have hsum:(-Real.pi^4*log 2+9*Real.pi^2*zeta3 - 93/2*zeta5) +
     (-7*Real.pi^2*zeta3+31*zeta5) - (-Real.pi^4*log 2+2*Real.pi^2*zeta3) =
     -(31/2)*zeta5:=by ring
 rw [hsum] at hcomb
 refine hcomb.congr' ?_
 filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/8)] with x hx
 rw [B_sum_zero_eq hx.1 hx.2,B_sum_zero_at_zero];ring
noncomputable def B6_sym (t:X) (n:ℕ):X :=
 (((n:X)+1)*(28*((n:X)+1)^2 - 18*((n:X)+1)+3 - 4*t)) *
   (-1:X)^(n+1)*poch 1 n^2*evenPoch 1 n t*evenPoch 1 n (4*t) /
   (4*poch 1 (3*(n+1))*evenPoch (1/2) (n+1) t*poch (1/2) (n+1))
def B6_sym_eq_B_term (x:X) (n:ℕ):B6_sym (x^2) n=B_term x 0 (n+1):=by
 unfold B6_sym B_term P_ex9
 simp only [sub_zero,Nat.add_sub_cancel]
 have hP:-(4*x^2*((n+1:ℕ):X) - 13 - 51*(((n+1:ℕ):X) - 1) -
     66*(((n+1:ℕ):X) - 1)^2 - 28*(((n+1:ℕ):X) - 1)^3) =
     ((n:X)+1)*(28*((n:X)+1)^2 - 18*((n:X)+1)+3 - 4*x^2):=by push_cast;ring
 rw [hP]
 have h1:=evenPoch_eq_mul 1 x n
 have h2:=evenPoch_eq_mul 1 (2*x) n
 have h3:=evenPoch_eq_mul (1/2) x (n+1)
 have h4:(2*x)^2=4*x^2:=by ring
 rw [← h4,h1,h2,h3];ring
def H2_odd_identity (k:ℕ) (hk:1 ≤ k) :
   ∑ j∈range k,1/((1/2:X)+(j:X))^2=4*H2 (2*k - 1) - H2 (k - 1):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' hk
 clear hk
 simp only [Nat.add_sub_cancel]
 induction n with
 | zero=>unfold H2;simp;norm_num
 | succ n ih =>
   have h2:2*(n+1+1) - 1=(2*(n+1) - 1)+1+1:=by omega
   rw [sum_range_succ,ih,h2]
   have hH2_step:∀ m:ℕ,H2 (m+1)=H2 m+1/((m:X)+1)^2:=fun m=>by
     unfold H2;rw [sum_range_succ]
   rw [hH2_step,hH2_step,hH2_step]
   have hcast1:((2*(n+1) - 1:ℕ):X)=2*(n:X)+1:=by
     have:2*(n+1) - 1=2*n+1:=by omega
     rw [this];push_cast;ring
   push_cast
   rw [hcast1]
   field_simp [show (1/2:X)+((n:X)+1)≠0 by positivity,
     show (2*(n:X)+1)+1+1≠0 by positivity,
     show (n:X)+1≠0 by positivity,
     show (2*(n:X)+1)+1≠0 by positivity];ring
def poch_ratio_eq_choose6 (n:ℕ) :
   (-1:X)^(n+1)*((n:X)+1)*poch 1 n^6 /
     (4*poch 1 (3*(n+1))*poch (1/2) (n+1)^3) =
   (1/4:X)*(-64:X)^(n+1) /
     (((n:X)+1)^5*(choose (2*(n+1)) (n+1):X)^4 *
       (choose (3*(n+1)) (n+1):X)):=by
 set k:=n+1
 have hk_pos:(0:X) < k:=by positivity
 have h1:poch 1 n=(k.factorial:X)/(k:X):=by
   rw [poch_one,show k=n+1 from rfl,factorial_succ];push_cast;field_simp [hk_pos.ne']
 have h2:poch 1 (3*k)=(choose (3*k) k:X)*(k.factorial:X)*((2*k).factorial:X):=by
   rw [poch_one]
   have hch:=Nat.choose_mul_factorial_mul_factorial (show k≤3*k by omega)
   have hsub:3*k - k=2*k:=by omega
   rw [hsub] at hch
   exact_mod_cast hch.symm
 have h3:poch (1/2) k=(choose (2*k) k:X)*(k.factorial:X)/(4:X)^k:=poch_half k
 have h4:((2*k).factorial:X)=(choose (2*k) k:X)*(k.factorial:X)^2:=by
   have hch:=Nat.choose_mul_factorial_mul_factorial (show k≤2*k by omega)
   have hsub:2*k - k=k:=by omega
   rw [hsub,mul_assoc,← sq] at hch
   exact_mod_cast hch.symm
 have hk_eq:(n:X)+1=(k:X):=by dsimp [k];push_cast;ring
 rw [hk_eq,h1,h2,h3,h4]
 have hkf:(k.factorial:X)≠0:=Nat.cast_ne_zero.mpr (factorial_ne_zero k)
 have hc2:(choose (2*k) k:X)≠0:=Nat.cast_ne_zero.mpr (choose_pos (by omega)).ne'
 have hc3:(choose (3*k) k:X)≠0:=Nat.cast_ne_zero.mpr (choose_pos (by omega)).ne'
 have h4k:(4:X)^k≠0:=pow_ne_zero k (by norm_num)
 have h64:(-64:X)^k=(-1:X)^k*((4:X)^k)^3:=by
   rw [← pow_mul,mul_comm k 3,pow_mul,← mul_pow];norm_num
 rw [h64]
 field_simp [hk_pos.ne',hkf,hc2,hc3,h4k]
def hasDerivAt_B6_sym_zero (n:ℕ) :
   HasDerivAt (fun t=>B6_sym t n) ((1/2:X)*t6 (n+1)) 0:=by
 set k:=n+1
 set C:=(-1:X)^k*(k:X)*poch 1 n^2/(4*poch 1 (3*k)*poch (1/2) k)
 have hfn:(fun t=>B6_sym t n)=fun t =>
     C*((28*(k:X)^2 - 18*(k:X)+3 - 4*t) *
       (evenPoch 1 n t*evenPoch 1 n (4*t)/evenPoch (1/2) k t)):=by
   ext t;unfold B6_sym;dsimp only [C,k];push_cast;ring
 rw [hfn]
 have hp1:=hasDerivAt_evenPoch_zero zero_lt_one n
 have hp4:HasDerivAt (fun t=>evenPoch 1 n (4*t))
     (4*(-(poch 1 n^2)*∑ j∈range n,1/(1+(j:X))^2)) 0:=by
   have hlin:HasDerivAt (fun t:X=>4*t) 4 0:=by simpa using (hasDerivAt_id (0:X)).const_mul 4
   have hp1':HasDerivAt (evenPoch 1 n) (-(poch 1 n^2)*∑ j∈range n,1/(1+(j:X))^2) (4*0):=by
     simpa using hp1
   exact (hp1'.comp (0:X) hlin).congr_deriv (mul_comm _ _)
 have hph:=hasDerivAt_evenPoch_zero (by norm_num:(0:X) < 1/2) k
 have hph0:evenPoch (1/2) k 0≠0:=by rw [evenPoch_zero];exact pow_ne_zero 2 (poch_ne_zero (by norm_num) k)
 have hq:=(hp1.mul hp4).div hph hph0
 have hlinP:HasDerivAt (fun t:X=>28*(k:X)^2 - 18*(k:X)+3 - 4*t) (-4) 0 :=
   (((hasDerivAt_id (0:X)).const_mul 4).const_sub (28*(k:X)^2 - 18*(k:X)+3)).congr_deriv (by ring)
 have hd:=(hlinP.mul hq).const_mul C
 refine hd.congr_deriv ?_
 have hsum1:∑ j∈range n,1/(1+(j:X))^2=H2 n:=by
   unfold H2;refine sum_congr rfl (fun j _=>by ring)
 have hsumh:=H2_odd_identity k (succ_pos n)
 simp only [k,Nat.add_sub_cancel] at hsumh
 simp only [Pi.div_apply,Pi.mul_apply,mul_zero,evenPoch_zero]
 rw [hsum1,hsumh]
 have hC_val:C*(poch 1 n^4/poch (1/2) k^2) =
     (1/4:X)*(-64:X)^k /
       ((k:X)^5*(choose (2*k) k:X)^4*(choose (3*k) k:X)):=by
   dsimp only [C]
   have hr:(-1:X)^k*(k:X)*poch 1 n^6 /
       (4*poch 1 (3*k)*poch (1/2) k^3) =
     (1/4:X)*(-64:X)^k /
       ((k:X)^5*(choose (2*k) k:X)^4*(choose (3*k) k:X)):=by
     simpa [k,Nat.cast_add,Nat.cast_one] using poch_ratio_eq_choose6 n
   rw [← hr]
   have hp1_ne:poch 1 (3*k)≠0:=poch_ne_zero zero_lt_one _
   have hph_ne:poch (1/2) k≠0:=poch_ne_zero (by norm_num) _
   field_simp [hp1_ne,hph_ne]
 unfold t6
 simp only [show k - 1=n from Nat.add_sub_cancel n 1]
 have hph_ne:poch (1/2) k≠0:=poch_ne_zero (by norm_num) k
 simp only [mul_zero,sub_zero]
 have h2k:H2 (2*(n+1) - 1)=H2 (2*k - 1):=rfl
 rw [h2k]
 trans (C*(poch 1 n^4/poch (1/2) k^2)) *
     (2*((28*(k:X)^2 - 18*(k:X)+3)*(2*H2 (2*k - 1) - 3*H2 n) - 2))
 · field_simp [hph_ne];ring
 · rw [hC_val];ring
def B6_sym_slope_bound (n:ℕ) {t:X} (ht0:0 < t) (ht1:t≤1/64) :
   ‖(B6_sym t n - B6_sym 0 n)/t‖≤64000*((n:X)+1)^5*(1/3:X)^n:=by
 have hderiv:∀ s∈Icc (0:X) t,∃ d:X,HasDerivAt (fun r=>B6_sym r n) d s ∧
     |d| ≤ 64000*((n:X)+1)^5*(1/3:X)^n:=fun s hs=>by
   have hs0:0 ≤ s:=hs.1
   have hs1:s≤1/64:=hs.2.trans ht1
   set k:=n+1
   set C:=(-1:X)^k*(k:X)*poch 1 n^2/(4*poch 1 (3*k)*poch (1/2) k)
   have hfn:(fun r=>B6_sym r n)=fun r =>
       C*((28*(k:X)^2 - 18*(k:X)+3 - 4*r) *
         (evenPoch 1 n r*evenPoch 1 n (4*r)/evenPoch (1/2) k r)):=by
     ext r;unfold B6_sym;dsimp only [C,k];push_cast;ring
   have hep1_pos:0 < evenPoch 1 n s:=evenPoch_pos zero_lt_one (by linarith) n
   have hep4_pos:0 < evenPoch 1 n (4*s):=evenPoch_pos zero_lt_one (by linarith) n
   have heph_pos:0 < evenPoch (1/2) k s:=evenPoch_pos (by norm_num) (by linarith) k
   have hp1:=hasDerivAt_evenPoch 1 n s (fun j _=>by have hj:(0:X) ≤ j:=cast_nonneg j;nlinarith)
   have hp4:HasDerivAt (fun r=>evenPoch 1 n (4*r))
       (4*(-evenPoch 1 n (4*s)*∑ j∈range n,1/((1+(j:X))^2 - 4*s))) s:=by
     have hlin:HasDerivAt (fun r:X=>4*r) 4 s:=by simpa using (hasDerivAt_id s).const_mul 4
     have hc:=(hasDerivAt_evenPoch 1 n (4*s) (fun j _=>by have hj:(0:X) ≤ j:=cast_nonneg j;nlinarith)).comp s hlin
     exact hc.congr_deriv (mul_comm _ _)
   have hph:=hasDerivAt_evenPoch (1/2) k s (fun j _=>by have hj:(0:X) ≤ j:=cast_nonneg j;nlinarith)
   have hlinP:HasDerivAt (fun r:X=>28*(k:X)^2 - 18*(k:X)+3 - 4*r) (-4) s :=
     (((hasDerivAt_id s).const_mul 4).const_sub (28*(k:X)^2 - 18*(k:X)+3)).congr_deriv (by ring)
   have hd0:=(hlinP.mul ((hp1.mul hp4).div hph heph_pos.ne')).const_mul C
   have hd:HasDerivAt (fun r=>B6_sym r n) _ s :=
     hd0.congr_of_eventuallyEq (Eventually.of_forall fun r=>by
       simp only [Pi.mul_apply,Pi.div_apply];exact (congrFun hfn r))
   refine ⟨_,hd,?_⟩
   set Pval:=28*(k:X)^2 - 18*(k:X)+3 - 4*s
   have hk1:(1:X) ≤ k:=by exact_mod_cast succ_pos n
   have hP_ge:12 ≤ Pval:=by dsimp [Pval];nlinarith
   have hP_pos:0 < Pval:=by linarith
   have hB_le : |B6_sym s n| ≤ 3200*((n:X)+1)^4*(1/3:X)^n:=by
     have hsq:Real.sqrt s^2=s:=sq_sqrt hs0
     rw [← hsq,B6_sym_eq_B_term]
     have hsqrt_le : |Real.sqrt s| ≤ 1/8:=by
       rw [abs_of_nonneg (Real.sqrt_nonneg s)]
       calc Real.sqrt s ≤ Real.sqrt (1/64):=Real.sqrt_le_sqrt hs1
         _ = 1/8:=by rw [show (1/64:X)=(1/8)^2 by norm_num,sqrt_sq (by norm_num)]
     exact B_term_abs_le hsqrt_le le_rfl (by norm_num) n
   set S1:=∑ j∈range n,1/((1+(j:X))^2 - s)
   set S4:=∑ j∈range n,1/((1+(j:X))^2 - 4*s)
   set Sh:=∑ j∈range k,1/((1/2+(j:X))^2 - s)
   have hS1 : |S1| ≤ 2*((n:X)+1):=by
     dsimp only [S1]
     rw [abs_of_nonneg (sum_nonneg fun j _=>by have hj:(0:X) ≤ j:=cast_nonneg j;have:0 < (1+(j:X))^2 - s:=(by nlinarith);positivity)]
     calc ∑ j∈range n,1/((1+(j:X))^2 - s)
         ≤ ∑ _j∈range n,(2:X):=sum_le_sum fun j _=>by
           have hj:(0:X) ≤ j:=cast_nonneg j;rw [div_le_iff₀ (by nlinarith)];nlinarith
       _ = 2*(n:X):=by simp [mul_comm]
       _≤2*((n:X)+1):=by linarith
   have hS4 : |S4| ≤ 2*((n:X)+1):=by
     dsimp only [S4]
     rw [abs_of_nonneg (sum_nonneg fun j _=>by have hj:(0:X) ≤ j:=cast_nonneg j;have:0 < (1+(j:X))^2 - 4*s:=(by nlinarith);positivity)]
     calc ∑ j∈range n,1/((1+(j:X))^2 - 4*s)
         ≤ ∑ _j∈range n,(2:X):=sum_le_sum fun j _=>by
           have hj:(0:X) ≤ j:=cast_nonneg j;rw [div_le_iff₀ (by nlinarith)];nlinarith
       _ = 2*(n:X):=by simp [mul_comm]
       _≤2*((n:X)+1):=by linarith
   have hSh : |Sh| ≤ 8*((n:X)+1):=by
     dsimp only [Sh]
     rw [abs_of_nonneg (sum_nonneg fun j _=>by have hj:(0:X) ≤ j:=cast_nonneg j;have:0 < (1/2+(j:X))^2 - s:=(by nlinarith);positivity)]
     calc ∑ j∈range k,1/((1/2+(j:X))^2 - s)
         ≤ ∑ _j∈range k,(8:X):=sum_le_sum fun j _=>by
           have hj:(0:X) ≤ j:=cast_nonneg j;rw [div_le_iff₀ (by nlinarith)];nlinarith
       _ = 8*((n:X)+1):=by simp [k,mul_comm]
   have hfactor :
       C*(-4*(evenPoch 1 n s*evenPoch 1 n (4*s)/evenPoch (1/2) k s) +
         Pval*(((-evenPoch 1 n s*S1*evenPoch 1 n (4*s) +
           evenPoch 1 n s*(4*(-evenPoch 1 n (4*s)*S4)))*evenPoch (1/2) k s -
           evenPoch 1 n s*evenPoch 1 n (4*s)*(-evenPoch (1/2) k s*Sh)) /
         evenPoch (1/2) k s^2)) =
       B6_sym s n*(-4/Pval - S1 - 4*S4+Sh):=by
     rw [congrFun hfn s]
     field_simp [hP_pos.ne',heph_pos.ne'];ring
   have hlog_le : |-4/Pval - S1 - 4*S4+Sh| ≤ 20*((n:X)+1):=by
     have h1 : |-4/Pval| ≤ 1:=by
       rw [abs_div,abs_neg,abs_of_pos (by norm_num:(0:X) < 4),abs_of_pos hP_pos,div_le_one hP_pos];linarith
     have htri : |-4/Pval - S1 - 4*S4+Sh| ≤ |-4/Pval| + |S1| + 4 * |S4| + |Sh|:=by
       have hA:=abs_add_le (-4/Pval - S1 - 4*S4) Sh
       have hB:=abs_sub (-4/Pval - S1) (4*S4)
       have hC:=abs_sub (-4/Pval) S1
       rw [abs_mul,abs_of_pos (by norm_num:(0:X) < 4)] at hB
       linarith
     linarith [cast_nonneg (α:=X) n]
   simp only [Pi.div_apply,Pi.mul_apply]
   rw [hfactor,abs_mul]
   calc |B6_sym s n| * |-4/Pval - S1 - 4*S4+Sh|
       ≤ (3200*((n:X)+1)^4*(1/3:X)^n)*(20*((n:X)+1)) :=
         mul_le_mul hB_le hlog_le (abs_nonneg _) (by positivity)
     _ = 64000*((n:X)+1)^5*(1/3:X)^n:=by ring
 have hcont:ContinuousOn (fun r=>B6_sym r n) (Icc 0 t) :=
   fun s hs=>(hderiv s hs).choose_spec.1.continuousAt.continuousWithinAt
 have hdiff:DifferentiableOn X (fun r=>B6_sym r n) (Ioo 0 t) :=
   fun s hs=>(hderiv s ⟨hs.1.le,hs.2.le⟩).choose_spec.1.differentiableAt.differentiableWithinAt
 obtain ⟨c,hc,hcmvt⟩:=exists_deriv_eq_slope (fun r=>B6_sym r n) ht0 hcont hdiff
 obtain ⟨d,hd,hdb⟩:=hderiv c ⟨hc.1.le,hc.2.le⟩
 rw [hd.deriv,sub_zero] at hcmvt
 rw [Real.norm_eq_abs,← hcmvt]
 exact hdb
def summable_B6_slope_bound :
   Summable (fun n:ℕ=>64000*((n:X)+1)^5*(1/3:X)^n):=by
 have hgeom:=summable_geometric_of_lt_one (by norm_num:(0:X)≤2/3) (by norm_num:(2/3:X) < 1)
 refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_) (hgeom.mul_left (64000*100000))
 have h2n:((n:X)+1)^5≤100000*(2:X)^n:=by
   induction n with
   | zero=>norm_num
   | succ k ih =>
     by_cases hk:k≤10
     · interval_cases k <;> norm_num
     · push_cast
       have hk11:(11:X) ≤ k:=by exact_mod_cast (show 11 ≤ k by omega)
       have hstep:((k:X)+1+1)^5≤2*((k:X)+1)^5:=by
         have h1:2*((k:X)+1)^5 - ((k:X)+1+1)^5 =
             ((k:X)+1)^5 - 5*((k:X)+1)^4 - 10*((k:X)+1)^3 -
             10*((k:X)+1)^2 - 5*((k:X)+1) - 1:=by ring
         have ha:(12:X)≤(k:X)+1:=by linarith
         have hsq:12*((k:X)+1)≤((k:X)+1)^2:=by nlinarith
         have hcu:12*((k:X)+1)^2≤((k:X)+1)^3:=by nlinarith
         have h4:12*((k:X)+1)^3≤((k:X)+1)^4:=by nlinarith
         have h5:12*((k:X)+1)^4≤((k:X)+1)^5:=by nlinarith
         linarith
       calc ((k:X)+1+1)^5≤2*((k:X)+1)^5:=hstep
         _≤2*(100000*(2:X)^k):=by linarith
         _ = 100000*(2:X)^(k+1):=by rw [pow_succ];ring
 calc 64000*((n:X)+1)^5*(1/3:X)^n
     ≤ 64000*(100000*(2:X)^n)*(1/3:X)^n:=by
       exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2n (by norm_num)) (by positivity)
   _ = 64000*100000*(2/3:X)^n:=by rw [mul_assoc,mul_assoc,← mul_pow];norm_num;ring
def eq6:HasSum (fun n:ℕ=>t6 (n+1)) (-31*(riemannZeta 5).re):=by
 have ht6_bound:∀ n:ℕ,‖(1/2:X)*t6 (n+1)‖≤64000*((n:X)+1)^5*(1/3:X)^n:=fun n=>by
   have hslope:=(hasDerivAt_B6_sym_zero n).tendsto_slope_zero_right
   refine le_of_tendsto (hslope.norm) ?_
   filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/64)] with t ht
   simpa [smul_eq_mul,div_eq_inv_mul] using B6_sym_slope_bound n ht.1 ht.2.le
 have ht6_sum:Summable (fun n:ℕ=>t6 (n+1)):=by
   have hs:=(Summable.of_norm_bounded summable_B6_slope_bound ht6_bound).mul_left 2
   refine hs.congr (fun n=>by ring)
 have hlim_lhs:Tendsto (fun x:X=>((∑' n:ℕ,B_term x 0 (n+1)) - (∑' n:ℕ,B_term 0 0 (n+1)))/x^2)
     (nhdsWithin 0 (Ioi 0)) (𝓝 ((1/2:X)*∑' n:ℕ,t6 (n+1))):=by
   rw [← tsum_mul_left]
   have hev:(fun x:X=>((∑' n:ℕ,B_term x 0 (n+1)) - (∑' n:ℕ,B_term 0 0 (n+1)))/x^2) =ᶠ[nhdsWithin 0 (Ioi 0)]
       (fun x:X=>∑' n:ℕ,(B6_sym (x^2) n - B6_sym 0 n)/x^2):=by
     filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/8)] with x hx
     have hsx:Summable (fun n:ℕ=>B_term x 0 (n+1)) :=
       Summable.of_norm_bounded summable_B_term_bound (fun n=>by
         rw [Real.norm_eq_abs];exact B_term_abs_le (by rw [abs_of_pos hx.1];linarith [hx.2]) le_rfl (by norm_num) n)
     have hs0:Summable (fun n:ℕ=>B_term 0 0 (n+1)) :=
       Summable.of_norm_bounded summable_B_term_bound (fun n=>by
         rw [Real.norm_eq_abs];exact B_term_abs_le (by norm_num) le_rfl (by norm_num) n)
     rw [← hsx.tsum_sub hs0,← tsum_div_const]
     refine tsum_congr (fun n=>by rw [B6_sym_eq_B_term x n,← B6_sym_eq_B_term 0 n,zero_pow (by norm_num:2≠0)])
   rw [tendsto_congr' hev]
   refine tendsto_tsum_of_dominated_convergence summable_B6_slope_bound (fun n=>?_) ?_
   · have hslope:Tendsto (fun t:X=>(B6_sym t n - B6_sym 0 n)/t) (nhdsWithin 0 (Ioi 0)) (𝓝 ((1/2:X)*t6 (n+1))):=by
       simpa [smul_eq_mul,div_eq_inv_mul] using (hasDerivAt_B6_sym_zero n).tendsto_slope_zero_right
     exact hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
       (by simpa using ((tendsto_id (x:=𝓝 (0:X))).pow 2).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
       (by filter_upwards [self_mem_nhdsWithin] with x hx;have hx0:0 < x:=hx;exact pow_pos hx0 2))
   · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:X) < 1/8)] with x hx n
     exact B6_sym_slope_bound n (pow_pos hx.1 2) (by nlinarith [hx.1,hx.2])
 have heq:=tendsto_nhds_unique hlim_lhs tendsto_B_sum_zero_coeff2
 rw [riemannZeta_five_re]
 have hval:∑' n:ℕ,t6 (n+1)=-31*zeta5:=by linarith
 exact hval ▸ ht6_sum.hasSum
end MO436279
-- Step proof (proverW8 for @YevhenDiachenko0): the copied eq5 and eq6 give the two HasSum facts; take their tsums.
theorem OMA.solution : OMA.R_mo_436279_R1.H2 := ⟨MO436279.eq5.tsum_eq, MO436279.eq6.tsum_eq⟩
