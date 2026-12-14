import OMAStatements.S_oeis_a376084

/-!
OEIS A376084. Almost all primes are cryptarithmically unique.
Credit: @ilpoli

Use a hybrid additive large sieve indexed by reduced fractions on the input
and additive characters modulo a fixed M on the relabeled output. The outer
digit blocks pay for the Farey sum by Cauchy-Schwarz. The middle block
contracts uniformly when the output frequencies differ. First let the
number of digits grow, then let the totient ratio tend to zero.

Adapted Gram and spacing estimates from the merged increasing-gaps proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean (via LTS Wiki)
Original attributions follow.
-/

-- Problem: Erdos6.erdos_6.variants.increasing (known)
-- Proves that for every m, there are infinitely many n with strictly increasing
-- consecutive prime gaps d_n < d_{n+1} < ... < d_{n+m}, following
-- Banks, Freiberg, and Turnage-Butterbaugh, Consecutive primes in tuples,
-- Acta Arith. 167 (2015), 261-266, and Maynard, Small gaps between primes,
-- Ann. of Math. (2) 181 (2015), 383-413 / Compos. Math. 152 (2016), Theorem 3.1.
--
-- Attribution:
-- * Bombieri-Vinogradov and Maynard-Tao affine cluster sieve adapted from merged
--   proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean (shortened from
--   Kay0k1), using merged proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H1.lean
--   (adapted from OpenAI OAI.NumberTheory.PrimeGaps, commit
--   3344da59991ed94f9ba711217b29c1d760badfa6, Apache 2.0), merged
--   proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (by mucoucah), and merged
--   reductions/Erdos427.erdos_427.variants.shiu.R2.H1.R1.lean.
-- * Exponentially spaced k! * 2^i offsets and CRT covering deduction adapted from
--   merged reductions/Erdos6.erdos_6.variants.increasing.R1.lean (by Need17Bread).

noncomputable section

open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le

abbrev DirChar (q : ℕ) := DirichletCharacter ℂ q

variable {ι : Type*}
variable {E : Type*}
variable {β : Type*}
variable {α : Type*}
variable {Q X q n N L k r p W d ν : ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l : ℝ}
variable {T : Finset ℕ}
variable {s : ℂ}
variable [NeZero q]
variable [Fintype ι]
variable [DecidableEq ι]
variable [Fintype E]
variable [DecidableEq E]
variable [Fintype β]
variable [DecidableEq β]
variable [Fintype α]
variable [DecidableEq α]

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open scoped ComplexConjugate
lemma symmetric_kernel_quad_le {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):= by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:= by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:= mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   nlinarith
 have hswap:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _ ≤ _:= hh
   _ = _:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma norm_sum_smul_sq_le_gram {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re = _
     congr 1
     ring
   _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _ ≤ _:= symmetric_kernel_quad_le s (fun i => ‖c i‖)
     (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
     (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma gram_large_sieve {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i • v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _ => sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (norm_sum_smul_sq_le_gram s v c).trans
   calc
     _ ≤ ∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi => mulLeft_le (hrows i hi) (sq_nonneg _))
     _ = B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:= by nlinarith [norm_nonneg x,norm_nonneg y]
 have hprod:= mulLeft_le hy (sq_nonneg ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A = A^2:= by ring
     _ ≤ _:= hn2.trans hprod
     _ = _:= by ring
def bvExp (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:= by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:= by simp [bvExp,Complex.norm_exp]
lemma bvExp_add (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:= by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma conj_bvExp (x:ℝ):conj (bvExp x)=bvExp (-x):= by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
 push_cast
 ring
lemma bvExp_nat_mul (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:= by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma bvExp_sub_one_lower (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:= by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith [pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma exponential_sum_bound (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha := abs_pos.mpr hx0
 have hden:= bvExp_sub_one_lower hx
 have hn := lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (bvExp x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖bvExp x^N-1‖≤2:= by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _ = 2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,bvExp x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [bvExp_nat_mul]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma recip_sum_le_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i ∧ t i≤D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= fun i => ⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra hij
   have h:= hsep i hi j hj hij
   have hil:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:= lt_floor_add_one (t i)
   have hju:= lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _ ≤ ∑ i∈s,1/(r i:ℝ):= by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _ = ∑ k∈s.image r,1/(k:ℝ):= (sum_image (f:= fun k:ℕ => (1:ℝ)/k) hinj).symm
   _ ≤ ∑ k∈IccF 1 D,1/(k:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _ => by positivity)
   _ = _:= by simp [harmonic_eq_sum_Icc]
lemma recip_sum_le_scaled_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= recip_sum_le_harm s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:= mulLeft_le (ht i hi).1 hDr.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     nlinarith)
 have hm:= mulLeft_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm
@[simp] lemma bvExp_int (m:ℤ):bvExp m=1:= by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma bvExp_sub_int (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:= by
 rw [sub_eq_add_neg,bvExp_add]
 have h:bvExp (-(m:ℝ))=1:= by simpa using bvExp_int (-m)
 rw [h,mul_one]
def bvCentered (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma abs_bvCentered_le (x:ℝ):|bvCentered x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [bvCentered]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma bvExp_centered (x:ℝ):bvExp (bvCentered x)=bvExp x:= bvExp_sub_int _ _
lemma exponential_sum_centered (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,bvExp ((n:ℝ)*bvCentered x))=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*x):= by
 simp_rw [bvExp_nat_mul,bvExp_centered]
lemma centered_difference_separated {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bvCentered]
 convert h using 2
 push_cast
 ring
lemma exponential_kernel_row_bound {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j => bvCentered (θ j-θ i)
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj hj0
   have h:= hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk hjk
   exact centered_difference_separated s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply recip_sum_le_scaled_harm _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:= hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= hhalf true
   have hm:= hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (fun j => 0≤r j) (fun j => 1/|r j|)
   linarith
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _ ≤ ∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←exponential_sum_centered]
       exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
     _ = (∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _ ≤ _:= by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith
def bvExponentialVector (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
lemma inner_bvExponentialVector (N:ℕ) (θ η:ℝ) :
   inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [conj_bvExp,←bvExp_add]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ => bvExp ((n:ℝ)*(θ-η))) N
lemma inner_bvExponentialVector_coeffs (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
 apply sum_congr rfl
 intro n _
 rw [conj_bvExp]
 congr 2
 ring
lemma additive_large_sieve {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
     (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [inner_bvExponentialVector]
   have hh:= exponential_kernel_row_bound s (fun i => -θ i) hD
     (fun j hj k hk hjk m => by
       have h:= hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):= by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_congr rfl
   intro j _
   congr 1
   apply sum_congr rfl
   intro n _
   congr 1
   ring
 have h:= gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [inner_bvExponentialVector_coeffs,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma rat_abs_lower (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma rational_frequency_separation {r t:ℚ} {Q:ℕ} (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
   (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have hu0:r-t-(m:ℚ)≠0:= by
   intro he
   have hm0:m=0:= by
     have hlo:(-1:ℚ)<(m:ℚ):= by linarith [hr.1,ht.2]
     have hup:(m:ℚ)<1:= by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast hlo
     have h2:m<1:= by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul hrQ htQ
     _ = _:= by ring
 have hl:= rat_abs_lower (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma rational_additive_large_sieve (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= additive_large_sieve s (fun r => (r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m => rational_frequency_separation
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h

end LargePrimeGaps
end OAI
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L43-L131 (via LTS Wiki)
-- Credit: @JinhyeokYun
namespace SquarefreeHarmonic396
open Finset

noncomputable def harmonic (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, 1/(n:ℝ)
noncomputable def mass (N : ℕ) : ℝ := ∑ n ∈ (Ioc 0 N).filter Squarefree, 1/(n:ℝ)

theorem square_sum (N : ℕ) : (∑ n ∈ Ioc 0 (N+1), 1/(n:ℝ)^2)+(1:ℝ)/((N:ℝ)+1) ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show Ioc 0 ((N+1)+1) = insert (N+2) (Ioc 0 (N+1)) by ext i; simp; omega]
    rw [sum_insert (by simp)]
    push_cast at ih ⊢
    have a : 0 < (N:ℝ)+1 := by positivity
    have b : 0 < (N:ℝ)+2 := by positivity
    have inc : 1/((N:ℝ)+2)^2+1/(N+2:ℝ) ≤ 1/(N+1:ℝ) := by
      field_simp
      linarith
    rw [show (N:ℝ)+1+1=N+2 by ring]
    linarith

theorem harmonic_le_mass (N : ℕ) : harmonic N ≤ 2*mass N := by
  classical
  let S := Ioc 0 N
  let Q := S.filter Squarefree
  let V := S ×ˢ Q
  let v : ℕ × ℕ → ℕ := fun t => t.1^2*t.2
  have nonneg (n : ℕ) : 0 ≤ 1/(n:ℝ) := by positivity
  have sub : S ⊆ V.image v := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    obtain ⟨a,b,ap,bp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos lo
    have ab : a ≤ n := eq ▸ Nat.le_mul_of_pos_left a (pow_pos bp _)
    have bb : b ≤ n := calc
      b ≤ b^2 := by nlinarith
      _ ≤ n := eq ▸ Nat.le_mul_of_pos_right _ ap
    exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_Ioc.mpr ⟨bp,bb.trans hi⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨ap,ab.trans hi⟩,sf⟩⟩,eq⟩
  have harm : harmonic N ≤ ∑ t ∈ V, 1/(v t:ℝ) := calc
    _ ≤ ∑ n ∈ V.image v, 1/(n:ℝ) := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nonneg i)
    _ ≤ _ := sum_image_le_of_nonneg (fun i _ => nonneg i)
  have fac : (∑ t ∈ V, 1/(v t:ℝ)) = (∑ b ∈ S, 1/(b:ℝ)^2)*mass N := by
    simp only [V,sum_product,v,Nat.cast_mul,Nat.cast_pow,one_div,mul_inv_rev,Finset.mul_sum,
      Finset.sum_mul, mass,Q,S]
    rw [sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [fac] at harm
  have bound : (∑ b ∈ S, 1/(b:ℝ)^2) ≤ 2 := by
    have larger : S ⊆ Ioc 0 (N+1) := by intro x hx; obtain ⟨l,r⟩ := mem_Ioc.mp hx; exact mem_Ioc.mpr ⟨l,by omega⟩
    apply (sum_le_sum_of_subset_of_nonneg (f:=fun b : ℕ => 1/(b:ℝ)^2) larger (fun i _ _ => by positivity)).trans
    linarith [square_sum N,show (0:ℝ) ≤ 1/((N:ℝ)+1) by positivity]
  exact harm.trans (mul_le_mul_of_nonneg_right bound (by dsimp [mass]; positivity))

theorem dyadic_lower (h : ℕ) : (h:ℝ)/2 ≤ harmonic (2^h) := by
  induction h with
  | zero => norm_num [harmonic]
  | succ h ih =>
    let a := 2^h
    have ap : 0<a := pow_pos (by decide) _
    have split : Ioc 0 (2*a)= Ioc 0 a ∪ Ioc a (2*a) := by ext i; simp; omega
    have disj : Disjoint (Ioc 0 a) (Ioc a (2*a)) := by
      apply disjoint_left.mpr
      intro i hl hr
      have := (mem_Ioc.mp hl).2
      have := (mem_Ioc.mp hr).1
      omega
    have sq (n : ℕ) (hn : n∈Ioc a (2*a)) : 1/(2*(a:ℝ)) ≤ 1/(n:ℝ) := by
      obtain ⟨l,r⟩ := mem_Ioc.mp hn
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast r)
    have block := sum_le_sum sq
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*a-a=a by omega] at block
    have ar : (0:ℝ)<a := by exact_mod_cast ap
    have exactHalf : (a:ℝ)*(1/(2*(a:ℝ)))=1/2 := by field_simp
    rw [exactHalf] at block
    change (h:ℝ)/2 ≤ ∑ n ∈ Ioc 0 a, 1/(n:ℝ) at ih
    rw [harmonic,show 2^(h+1)=2*a by dsimp [a]; ring,split,sum_union disj]
    push_cast
    linarith

theorem mass_bound {N h : ℕ} (low : 2^h ≤ N) : (h:ℝ) ≤ 4*mass N := by
  have mono : harmonic (2^h) ≤ harmonic N :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl low) (fun i _ _ => by positivity)
  linarith [dyadic_lower h,harmonic_le_mass N]

end SquarefreeHarmonic396
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a288164.lean#L7-L76 (via LTS Wiki)
-- Credit: @xor2k
namespace PatternSieve
open Finset Filter Asymptotics
open scoped Topology

private lemma prod_bound (s : Finset ℕ) :
    1 + ∑ p ∈ s, (1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have h₁ : 0 ≤ (1 / (p : ℝ)) := by positivity
    have h₂ : 0 ≤ ∑ p ∈ s, (1 / (p : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + 1 / (p : ℝ) by positivity),
      mul_nonneg h₁ h₂]

-- The divergence of the prime reciprocal sum gives moduli with arbitrarily
-- small totient ratios, even when all prime factors must exceed a fixed bound.
lemma small_totient (b : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, b ≤ p) ∧
      (q.totient : ℝ) ≤ δ * q := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime then 1 / (p : ℝ) else 0
  let g : ℕ → ℝ := fun p => if b ≤ p then f p else 0
  have hg : ¬ Summable g := by
    intro h
    have he : ∀ᶠ p in atTop, g p = f p := by
      filter_upwards [eventually_ge_atTop b] with p hp using if_pos hp
    have hf := (summable_congr_atTop he).mp h
    apply not_summable_one_div_on_primes
    have heq : Set.indicator {p : ℕ | p.Prime} (fun n => (1 : ℝ) / n) = f := by
      funext p
      by_cases hp : p.Prime <;> simp [f, hp]
    rw [heq]
    exact hf
  obtain ⟨N, hN⟩ : ∃ N, δ⁻¹ < ∑ p ∈ range N, g p := by
    by_contra! h
    exact hg (summable_of_sum_range_le (fun p => by dsimp [g, f]; split_ifs <;> positivity) h)
  let s := (range N).filter fun p => b ≤ p ∧ p.Prime
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.2
  have hsum : δ⁻¹ < ∑ p ∈ s, (1 / (p : ℝ)) := by
    rw [sum_filter]
    convert hN using 2 with p
    by_cases hbp : b ≤ p <;> by_cases hpp : p.Prime <;> simp [g, f, hbp, hpp]
  let q := ∏ p ∈ s, p
  have hq : 0 < q := Finset.prod_pos fun p hp => (hs p hp).pos
  have hfac : q.primeFactors = s := Nat.primeFactors_prod hs
  have ht : (q.totient : ℝ) = q * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have hh := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors q)
    simpa [hfac, map_prod] using hh
  refine ⟨q, hq, fun p hp => (mem_filter.mp (hfac ▸ hp)).2.1, ?_⟩
  have hprod : (∏ p ∈ s, (1 + 1 / (p : ℝ))) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ 1 := by
    rw [← prod_mul_distrib]
    apply Finset.prod_le_one
    · intro p hp
      have h : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
      have := inv_le_one_of_one_le₀ h
      rw [one_div]
      positivity
    · intro p hp
      rw [one_div]
      nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
  rw [ht, mul_comm (q : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hnon : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).one_lt.le))
  suffices δ⁻¹ * (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) ≤ 1 by
    simpa using (inv_mul_le_iff₀ hδ).mp this
  calc
    _ ≤ (∏ p ∈ s, (1 + 1 / (p : ℝ))) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith [prod_bound s]) hnon
    _ ≤ 1 := hprod

end PatternSieve

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate

lemma phase_one (x : ℝ) : bvExp x = 1 ↔ ∃ z : ℤ, x = z := by
  rw [bvExp, Complex.exp_eq_one_iff]
  push_cast
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z, Complex.ofReal_injective ?_⟩
    push_cast
    apply mul_right_cancel₀ (show (2:ℂ)*Real.pi*Complex.I ≠ 0 by
      exact mul_ne_zero (by exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    rw [← hz]
    ring
  · rintro ⟨z,rfl⟩
    exact ⟨z, by push_cast; ring⟩

def grid (d : ℕ) := (range d).image (fun i : ℕ => (i:ℚ)/d)
def prim (d : ℕ) := (grid d).filter fun r => r.den = d

lemma grid_mem {d : ℕ} (hd : 0 < d) {r : ℚ} :
    r ∈ grid d ↔ 0 ≤ r ∧ r < 1 ∧ r.den ∣ d := by
  rw [grid, mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨by positivity, (div_lt_one (by positivity : 0 < (d:ℚ))).mpr
      (by exact_mod_cast mem_range.mp ha), ?_⟩
    rw [Rat.natCast_div_eq_divInt]
    exact_mod_cast Rat.den_dvd (a:ℤ) (d:ℤ)
  · rintro ⟨h0,h1,k,rfl⟩
    have H : ((r.num.toNat*k : ℕ):ℚ)/(↑(r.den*k:ℕ):ℚ) = r := by
      apply (div_eq_iff (by positivity : (↑(r.den*k:ℕ):ℚ) ≠ 0)).2
      push_cast
      rw [show (r.num.toNat:ℚ) = r.num by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0), ← Rat.den_mul_eq_num]
      ring
    refine ⟨_,mem_range.mpr ?_,H⟩
    rw [← H, div_lt_one (by positivity)] at h1
    exact_mod_cast h1

lemma prim_mem {d : ℕ} (hd : 0 < d) {r : ℚ} :
    r ∈ prim d ↔ 0 ≤ r ∧ r < 1 ∧ r.den = d := by
  rw [prim,mem_filter,grid_mem hd]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h => ⟨⟨h.1,h.2.1,by rw [h.2.2]⟩,h.2.2⟩⟩

lemma prim_disjoint (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint prim := by
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ h h' =>
    hij ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)

lemma grid_biUnion {d : ℕ} (hd : 0 < d) : d.divisors.biUnion prim = grid d := by
  ext r
  rw [mem_biUnion, grid_mem hd]
  constructor
  · rintro ⟨i,hi,hr⟩
    have h := (prim_mem (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 hd)).mp hr
    exact ⟨h.1,h.2.1, h.2.2.symm ▸ (Nat.mem_divisors.mp hi).1⟩
  · rintro ⟨a,b,c⟩
    exact ⟨_,Nat.mem_divisors.mpr ⟨c,hd.ne'⟩,(prim_mem r.den_pos).mpr ⟨a,b,rfl⟩⟩

lemma phase_rat {x d : ℕ} (hd : 0 < d) :
    bvExp ((x:ℝ)/d) = 1 ↔ d ∣ x := by
  rw [phase_one]
  constructor
  · rintro ⟨z,hz⟩
    have h := (div_eq_iff (show (d:ℝ) ≠ 0 by positivity)).mp hz
    have h' : (x:ℤ) = d*z := by rw [mul_comm] at h; exact_mod_cast h
    exact_mod_cast (show (d:ℤ) ∣ x from ⟨z,h'⟩)
  · rintro ⟨k,rfl⟩
    exact ⟨k,by push_cast; field_simp⟩

lemma grid_sum {x d : ℕ} (hd : 0 < d) (hc : d.Coprime x) :
    ∑ r ∈ grid d, bvExp (x*(r:ℝ)) = if d=1 then 1 else 0 := by
  unfold grid
  rw [sum_image (by
    intro i _ j _ h
    exact_mod_cast (div_left_inj' (show (d:ℚ) ≠ 0 by positivity)).mp h)]
  by_cases h : d=1
  · subst d
    simp [bvExp]
  rw [if_neg h]
  have h1 : bvExp ((x:ℝ)/d) ≠ 1 :=
    fun e => h (Nat.eq_one_of_dvd_coprimes hc dvd_rfl ((phase_rat hd).mp e))
  conv_lhs =>
    arg 2
    ext i
    rw [show (x:ℝ)*(((i:ℚ)/d:ℚ):ℝ) = i*((x:ℝ)/d) by push_cast; ring, bvExp_nat_mul]
  rw [geom_sum_eq h1, ← bvExp_nat_mul, mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  rw [(phase_one _).mpr ⟨x,by simp⟩,sub_self,zero_div]
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate

open ArithmeticFunction

lemma ram {x d : ℕ} (hd : 0 < d) (hc : d.Coprime x) :
    ∑ r ∈ prim d, bvExp (x*(r:ℝ)) = (moebius d:ℂ) := by
  let f := fun m => ∑ r ∈ prim m, bvExp (x*(r:ℝ))
  let g := fun m : ℕ => if m = 1 then (1:ℂ) else 0
  have H := (sum_eq_iff_sum_mul_moebius_eq_on (f:=f) (g:=g) {m | Nat.Coprime m x}
    (fun _ _ h hu => Nat.Coprime.of_dvd_left h hu)).mp
    (fun m hm hu => by
      unfold f
      rw [← sum_biUnion (prim_disjoint _), grid_biUnion hm]
      exact grid_sum hm hu) d hd hc
  change f d = _
  rw [← H, sum_eq_single (d,1)]
  · simp [g]
  · rintro ⟨a,b⟩ h hne
    have hh : b ≠ 1 := by
      rintro rfl
      have ha := (Nat.mem_divisorsAntidiagonal.mp h).1
      simp at ha
      exact hne (by simp [ha])
    simp [g,hh]
  · simp [Nat.mem_divisorsAntidiagonal,hd.ne']

def denoms (Q : ℕ) := ((Ioc 0 Q).filter Squarefree).filter fun d => d.Coprime 10
def farey (Q : ℕ) := (denoms Q).biUnion prim

lemma mass_lb {Q k : ℕ} (h : 2^k ≤ Q) :
    (k:ℝ) ≤ 40 * ∑ d ∈ denoms Q, 1/(d:ℝ) := by
  let S := (Ioc 0 Q).filter Squarefree
  let f := fun d : ℕ => (d/Nat.gcd d 10,Nat.gcd d 10)
  have he (d : ℕ) : (f d).1 * (f d).2 = d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hi : Set.InjOn f S := fun d _ e _ hde => by
    simpa only [he] using congrArg (fun p : ℕ × ℕ => p.1*p.2) hde
  have hs : S.image f ⊆ denoms Q ×ˢ Ioc 0 10 := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    obtain ⟨h0,hQ⟩ := mem_Ioc.mp hd
    have h1 : 0 < (f d).1 := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ (he d)) h0
    have h2 : (f d).1 ∣ d := dvd_of_mul_right_eq _ (he d)
    have h3 := Nat.gcd_dvd_right d 10
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨h1,(Nat.le_of_dvd h0 h2).trans hQ⟩,hf.squarefree_of_dvd h2⟩,
      Nat.coprime_div_gcd_of_squarefree hf (by decide : 10 ≠ 0)⟩,
      mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left 10 h0,Nat.le_of_dvd (by decide) h3⟩⟩
  apply (SquarefreeHarmonic396.mass_bound h).trans
  have hc : SquarefreeHarmonic396.mass Q ≤
      ∑ p ∈ denoms Q ×ˢ Ioc 0 10, 1/(p.1:ℝ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f:=fun p => 1/(p.1:ℝ))
      (fun _ _ _ => by positivity))
    rw [sum_image hi]
    apply sum_le_sum
    intro i hi'
    have h0 := (mem_Ioc.mp (mem_filter.mp hi').1).1
    have h1 : 0 < (f i).1 := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ (he i)) h0
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (Nat.div_le_self i (Nat.gcd i 10)))
  rw [sum_product] at hc
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,← mul_sum] at hc
  norm_num at hc
  simp only [one_div]
  linarith

def wave (A : Finset ℕ) (r : ℚ) := ∑ x ∈ A, bvExp (x*(r:ℝ))

lemma prime_lb {Q k : ℕ} (hk : 2^k ≤ Q) (A : Finset ℕ)
    (ha : ∀ x ∈ A, Nat.Prime x ∧ Q < x) :
    (k:ℝ)*A.card^2 ≤ 40 * ∑ r ∈ farey Q, ‖wave A r‖^2 := by
  unfold farey
  rw [sum_biUnion (prim_disjoint _)]
  apply (mul_le_mul_of_nonneg_right (mass_lb hk) (sq_nonneg _)).trans
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,_⟩ := mem_filter.mp hd
  obtain ⟨hd,hs⟩ := mem_filter.mp hd
  obtain ⟨h0,hQ⟩ := mem_Ioc.mp hd
  have hr : ∑ r ∈ prim d, wave A r = (A.card:ℂ)*moebius d := by
    unfold wave
    rw [sum_comm]
    have HH (x : ℕ) (hx : x ∈ A) := ram h0
      ((ha x hx).1.coprime_iff_not_dvd.mpr
        (fun h => (hQ.trans_lt (ha x hx).2).not_ge (Nat.le_of_dvd h0 h))).symm
    rw [sum_congr rfl HH, sum_const,nsmul_eq_mul]
  have hn : ‖(moebius d:ℂ)‖^2 = 1 := by
    rw [← norm_pow, ← Int.cast_pow, moebius_sq_eq_one_of_squarefree hs, Int.cast_one,norm_one]
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < (d:ℝ))]
  have hc : (prim d).card ≤ d := (card_filter_le _ _).trans
    (card_image_le.trans (card_range _).le)
  calc
    _ = ‖∑ r ∈ prim d, wave A r‖^2 := by rw [hr,norm_mul,mul_pow,hn,mul_one,Complex.norm_natCast]
    _ ≤ (∑ r ∈ prim d, ‖wave A r‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((prim d).card:ℝ) * ∑ r ∈ prim d, ‖wave A r‖^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (prim d) (fun _ => (1:ℝ)) (fun r => ‖wave A r‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate


def word (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => f (x%10) + 10 * word f n (x/10)

def K (f : ℕ → ℕ) (n : ℕ) (t u : ℝ) :=
  ∑ x ∈ range (10^n), bvExp ((x:ℝ)*t + (word f n x:ℝ)*u)

def row (f : ℕ → ℕ) (t u : ℝ) :=
  ∑ a ∈ range 10, bvExp ((a:ℝ)*t + (f a:ℝ)*u)

lemma split10 (N : ℕ) (g : ℕ → ℂ) :
    ∑ x ∈ range (N*10), g x = ∑ i ∈ range 10, ∑ y ∈ range N, g (i+10*y) := by
  rw [← sum_product (f:=fun p : ℕ × ℕ => g (p.1+10*p.2))]
  symm
  refine sum_bij' (fun p _ => p.1 + 10*p.2) (fun x _ => (x%10,x/10)) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_product,mem_range]
    intro p hp
    omega
  · simp only [mem_product,mem_range]
    intro x hx
    omega
  · rintro ⟨i,y⟩ h
    simp only [mem_product,mem_range] at h
    exact Prod.ext (by change (i+10*y)%10=i; omega) (by change (i+10*y)/10=y; omega)
  · intro x _
    exact Nat.mod_add_div x 10
  · intros; rfl

lemma K_succ (f : ℕ → ℕ) (n : ℕ) (t u : ℝ) :
    K f (n+1) t u = row f t u * K f n (10*t) (10*u) := by
  unfold K row
  rw [pow_succ,split10, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have hi' := mem_range.mp hi
  rw [word, show (i+10*y)%10=i by omega, show (i+10*y)/10=y by omega, ← bvExp_add]
  push_cast
  congr 1
  ring

lemma K_add (f : ℕ → ℕ) (m n : ℕ) (t u : ℝ) :
    K f (m+n) t u = K f m t u * K f n (10^m*t) (10^m*u) := by
  induction m generalizing t u with
  | zero => simp [K,word,bvExp]
  | succ m ih =>
    rw [Nat.succ_add, K_succ, ih, K_succ f m, mul_assoc]
    rw [pow_succ, mul_assoc, mul_assoc]

lemma row_strict (f : ℕ → ℕ) (t u : ℝ) (hne : ∃ a ∈ range 10,
    bvExp ((a:ℝ)*t + (f a:ℝ)*u) ≠ bvExp ((f 0:ℝ)*u)) : ‖row f t u‖ < 10 := by
  let g := fun a : ℕ => bvExp ((a:ℝ)*t + (f a:ℝ)*u)
  obtain ⟨a,ha,hne⟩ := hne
  have hh : g a ≠ g 0 := by simpa [g] using hne
  have h0 : 0 ∈ range 10 := by simp
  have he : a ∈ (range 10).erase 0 := mem_erase.mpr ⟨ne_of_apply_ne g hh,ha⟩
  have H : ‖g 0 + g a‖ < ‖g 0‖ + ‖g a‖ := by
    refine lt_of_le_of_ne (norm_add_le _ _) fun h => ?_
    have h' := norm_add_eq_iff_real.mp h
    exact hh (by simpa [g] using h'.symm)
  change ‖∑ i ∈ range 10, g i‖ < _
  have hh' : ∑ i ∈ range 10, ‖g i‖ = 10 := by simp [g]
  rw [← hh', ← add_sum_erase _ _ h0, ← add_sum_erase _ _ h0,
    ← add_sum_erase _ _ he, ← add_sum_erase _ _ he, ← add_assoc, ← add_assoc]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le H (norm_sum_le _ _))

end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate


def Freq (M : ℕ) (u : ℝ) : Prop := ∃ z : ℤ, u*M = z ∧ ¬ (M:ℤ) ∣ z

lemma Freq.scale {M : ℕ} {u : ℝ} (h : Freq M u) {d : ℤ}
    (hc : Nat.Coprime M d.natAbs) : Freq M (d*u) := by
  obtain ⟨z,hz,hd⟩ := h
  have H : IsCoprime (M:ℤ) d := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
  exact ⟨d*z, by rw [mul_assoc,hz,Int.cast_mul],fun he => hd (H.dvd_of_dvd_mul_left he)⟩

lemma Freq.shift {M : ℕ} {u : ℝ} (h : Freq M u) (hc : M.Coprime 10) (k : ℕ) :
    Freq M (10^k*u) := by
  simpa using h.scale (d:=(10:ℤ)^k) (by simpa using hc.pow_right k)

lemma Freq.nonint {M : ℕ} {u : ℝ} (h : Freq M u) (i : ℤ) : u ≠ i := by
  obtain ⟨z,hz,hd⟩ := h
  rintro rfl
  exact hd ⟨i, by rw [mul_comm] at hz; exact_mod_cast hz.symm⟩

def bend (f : ℕ → ℕ) (a : ℕ) : ℤ :=
  (f a:ℤ) - f 0 - a*((f 1:ℤ) - f 0)

def Bent (f : ℕ → ℕ) (M : ℕ) := ∃ a ∈ range 10, Nat.Coprime M (bend f a).natAbs

lemma no_align {f : ℕ → ℕ} {M : ℕ} (h : Bent f M) (t : ℝ) {u : ℝ} (hu : Freq M u) :
    ∃ a ∈ range 10, bvExp ((a:ℝ)*t + (f a:ℝ)*u) ≠ bvExp ((f 0:ℝ)*u) := by
  by_contra! hh
  have he (i : ℕ) (hi : i ∈ range 10) :
      ∃ z : ℤ, i*t + (f i:ℝ)*u - (f 0:ℝ)*u = z := by
    rw [← phase_one, sub_eq_add_neg, bvExp_add, hh i hi, ← bvExp_add,add_neg_cancel]
    simp [bvExp]
  obtain ⟨a,ha,hc⟩ := h
  obtain ⟨z,hz⟩ := he a ha
  obtain ⟨w,hw⟩ := he 1 (by simp)
  apply (hu.scale hc).nonint (z-a*w)
  unfold bend
  push_cast at *
  rw [← hz, ← hw]
  ring

lemma freq_diff {i j M : ℕ} (hi : i < M) (hj : j < M) (hne : i ≠ j) :
    Freq M ((i:ℝ)/M - (j:ℝ)/M) := by
  have hp : 0 < M := by omega
  refine ⟨(i:ℤ)-j,by push_cast; field_simp, ?_⟩
  intro hd
  rcases lt_or_gt_of_ne hne with h|h
  · have H := Int.le_of_dvd (show 0 < (j:ℤ)-i by omega) (by simpa using dvd_neg.mpr hd : (M:ℤ) ∣ (j:ℤ)-i)
    omega
  · have H := Int.le_of_dvd (show 0 < (i:ℤ)-j by omega) hd
    omega
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate


lemma row_max {f : ℕ → ℕ} {M : ℕ} (hm : 1 < M) (h : Bent f M) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ t u : ℝ, Freq M u → ‖row f t u‖ ≤ 10*c := by
  let s := Ioo (0:ℤ) (M:ℤ)
  let g : ℝ × ℤ → ℝ := fun p => ‖row f p.1 ((p.2:ℝ)/M)‖
  have H : IsCompact ((Set.Icc (0:ℝ) 1) ×ˢ (s:Set ℤ)) :=
    isCompact_Icc.prod (finite_toSet s).isCompact
  have hn : ((Set.Icc (0:ℝ) 1) ×ˢ (s:Set ℤ)).Nonempty :=
    ⟨(0,1),⟨le_rfl,zero_le_one⟩,show (1:ℤ) ∈ s from mem_Ioo.mpr (by omega)⟩
  have hc : Continuous g := by
    unfold g row bvExp
    fun_prop
  obtain ⟨⟨x,b⟩,hb,hmax⟩ := H.exists_isMaxOn hn hc.continuousOn
  have hb' : (0:ℤ) < b ∧ b < M := mem_Ioo.mp hb.2
  have hm' : 0 < M := by omega
  have hf : Freq M ((b:ℝ)/M) :=
    ⟨b,by field_simp,fun hd => hb'.2.not_ge (Int.le_of_dvd hb'.1 hd)⟩
  have hlt : g (x,b) < 10 := row_strict f _ _ (no_align h x hf)
  refine ⟨g (x,b)/10, div_nonneg (norm_nonneg _) (by norm_num),by linarith,?_⟩
  rintro t u ⟨z,hz,hnd⟩
  have hM : (0:ℤ) < M := by omega
  have hz' : z % (M:ℤ) ∈ s := mem_Ioo.mpr ⟨lt_of_le_of_ne (Int.emod_nonneg _ hM.ne')
    (Ne.symm (mt Int.dvd_of_emod_eq_zero hnd)),Int.emod_lt_of_pos _ hM⟩
  have hmz := hmax (a:=(Int.fract t,z%(M:ℤ)))
    ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,hz'⟩
  have he : row f (Int.fract t) (((z%(M:ℤ):ℤ):ℝ)/M) = row f t u := by
    have hu : (((z%(M:ℤ):ℤ):ℝ)/M) = u - ((z/(M:ℤ):ℤ):ℝ) := by
      rw [Int.emod_def,div_eq_iff (by positivity : (M:ℝ) ≠ 0)]
      push_cast
      rw [← hz]
      ring
    rw [hu,Int.fract]
    apply sum_congr rfl
    intro i _
    rw [show i*(t-⌊t⌋) + (f i:ℝ)*(u-((z/(M:ℤ):ℤ):ℝ)) =
      (i*t + (f i:ℝ)*u) - ((i*⌊t⌋ + f i*(z/(M:ℤ)):ℤ):ℝ) by push_cast; ring,bvExp_sub_int]
  rw [← he]
  exact hmz.trans (by linarith)

lemma middle {f : ℕ → ℕ} {M : ℕ} (hm : 1 < M) (hc : M.Coprime 10) (h : Bent f M) :
    ∀ᶠ n : ℕ in atTop, ∀ t u : ℝ, Freq M u → ‖K f n t u‖ * M ≤ 10^n := by
  obtain ⟨c,hc0,hc1,hrow⟩ := row_max hm h
  have hp : ∀ (n : ℕ) (t u : ℝ), Freq M u → ‖K f n t u‖ ≤ (10*c)^n := by
    intro n
    induction n with
    | zero => intros; simp [K,word,bvExp]
    | succ n ih =>
      intro t u hu
      rw [K_succ,norm_mul,pow_succ']
      exact mul_le_mul (hrow t u hu) (ih _ _ (by simpa using hu.shift hc 1))
        (norm_nonneg _) (by positivity)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/M by have : 0 < M := (by omega); positivity))
  filter_upwards [he] with n hn
  intro t u hu
  apply (mul_le_mul_of_nonneg_right (hp n t u hu) (Nat.cast_nonneg M)).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) ((lt_div_iff₀
    (show (0:ℝ)<M by exact_mod_cast (show 0 < M by omega))).mp hn).le
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate


lemma farey_mem {Q : ℕ} {r : ℚ} (h : r ∈ farey Q) :
    0 ≤ r ∧ r < 1 ∧ r.den ≤ Q ∧ r.den.Coprime 10 := by
  obtain ⟨d,hd,hr⟩ := mem_biUnion.mp h
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  obtain ⟨hp,hq⟩ := mem_Ioc.mp (mem_filter.mp hd).1
  obtain ⟨h0,h1,rfl⟩ := (prim_mem hp).mp hr
  exact ⟨h0,h1,hq,hc⟩

lemma spaced {Q : ℕ} (k : ℕ) {r s : ℚ}
    (hr : r ∈ farey Q) (hs : s ∈ farey Q) (hne : r ≠ s) (m : ℤ) :
    1/((Q^2:ℕ):ℝ) ≤ |10^k*(r:ℝ)-10^k*(s:ℝ)-m| := by
  obtain ⟨hr0,hr1,hrq,hrc⟩ := farey_mem hr
  obtain ⟨hs0,hs1,hsq,hsc⟩ := farey_mem hs
  let d := r.den*s.den
  let a : ℤ := r.num*s.den - s.num*r.den
  have hp : 0 < d := Nat.mul_pos r.den_pos s.den_pos
  have hd : d ≤ Q^2 := by rw [sq]; exact Nat.mul_le_mul hrq hsq
  have hD : 0 < (d:ℝ) := by exact_mod_cast hp
  have he : (d:ℝ)*((r:ℝ)-s) = a := by
    have H (q : ℚ) : (q.den:ℝ)*(q:ℝ) = q.num := by exact_mod_cast Rat.den_mul_eq_num q
    unfold d a
    push_cast
    rw [← H r, ← H s]
    ring
  have hn : (10:ℤ)^k*a - d*m ≠ 0 := by
    intro hz
    have hc : IsCoprime (d:ℤ) ((10:ℤ)^k) :=
      (Nat.isCoprime_iff_coprime.mpr (hrc.mul_left hsc)).pow_right
    obtain ⟨z,hz'⟩ := hc.dvd_of_dvd_mul_left ⟨m,sub_eq_zero.mp hz⟩
    have hx : (r:ℝ)-s = z := by
      apply mul_left_cancel₀ hD.ne'
      rw [he,hz']
      push_cast
      rfl
    have hl := rational_frequency_separation ⟨hr0,hr1⟩ ⟨hs0,hs1⟩ hne hrq hsq z
    rw [hx,sub_self,abs_zero] at hl
    have hQ : 0 < Q := r.den_pos.trans_le hrq
    exact (by positivity : 0 < 1/((Q^2:ℕ):ℝ)).not_ge hl
  have hh : (1:ℝ) ≤ |(((10:ℤ)^k*a - d*m:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hn
  push_cast at hh
  rw [← he,show (10:ℝ)^k*(d*((r:ℝ)-s))-d*m =
    d*(10^k*(r:ℝ)-10^k*(s:ℝ)-m) by ring,abs_mul, abs_of_pos hD] at hh
  exact (one_div_le_one_div_of_le hD (by exact_mod_cast hd)).trans
    ((div_le_iff₀' hD).mpr hh)

lemma harm_bound (D : ℕ) : (harmonic D:ℝ) ≤ D := by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ Icc 1 D, (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      push_cast
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (mem_Icc.mp hi).1)
    _ = _ := by simp

lemma size_bound {Q n : ℕ} (h : Q^4 ≤ 10^n) :
    (↑(10^n:ℕ):ℝ) + (↑(Q^2:ℕ):ℝ)*(harmonic (Q^2):ℝ) ≤ 2*10^n := by
  have he : (↑(Q^2:ℕ):ℝ)*(↑(Q^2:ℕ):ℝ) ≤ (↑(10^n:ℕ):ℝ) := by
    exact_mod_cast (show Q^2*Q^2 ≤ 10^n by rw [← pow_add]; exact h)
  have := mul_le_mul_of_nonneg_left (harm_bound (Q^2)) (Nat.cast_nonneg (Q^2) (α:=ℝ))
  push_cast at *
  linarith
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate


lemma K_energy (f : ℕ → ℕ) {Q l : ℕ} (hQ : 0 < Q) (hl : Q^4 ≤ 10^l)
    (k : ℕ) (t u : ℝ) :
    ∑ r ∈ farey Q, ‖K f l (10^k*(t-(r:ℝ))) u‖^2 ≤ 2 * (10^l:ℝ)^2 := by
  let a := fun x : ℕ => bvExp (x*(10^k*t) + (word f l x:ℝ)*u)
  have he (r : ℚ) : K f l (10^k*(t-(r:ℝ))) u =
      ∑ x : Fin (10^l), a x * bvExp ((x.val:ℝ)*(-(10^k*(r:ℝ)))) := by
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => a x * bvExp ((x:ℝ)*(-(10^k*(r:ℝ)))))]
    apply sum_congr rfl
    intro x _
    unfold a
    rw [← bvExp_add]
    congr 1
    ring
  simp_rw [he]
  have h := additive_large_sieve (farey Q) (fun r => -(10^k*(r:ℝ))) (pow_pos hQ 2)
    (fun _ hr _ hs hne m => by
      rw [neg_sub_neg]
      exact spaced k hs hr hne.symm m)
    (10^l) (fun x => a x)
  apply h.trans
  have ha : (∑ x : Fin (10^l), ‖a x‖^2) = (10:ℝ)^l := by simp [a]
  rw [ha]
  convert mul_le_mul_of_nonneg_right (size_bound hl) (show (0:ℝ) ≤ 10^l by positivity) using 1
  ring

lemma offdiag (f : ℕ → ℕ) {Q l n M : ℕ} (hQ : 0 < Q) (hl : Q^4 ≤ 10^l)
    (hc : M.Coprime 10)
    (hn : ∀ t u : ℝ, Freq M u → ‖K f n t u‖ * M ≤ 10^n)
    (t u : ℝ) (hu : Freq M u) :
    (∑ r ∈ farey Q, ‖K f (l+n+l) (t-(r:ℝ)) u‖) * M ≤ 2*10^(l+n+l) := by
  let A := fun r : ℚ => ‖K f l (t-(r:ℝ)) u‖
  let B := fun r : ℚ => ‖K f l (10^(l+n)*(t-(r:ℝ))) (10^(l+n)*u)‖
  have hA : ∑ r ∈ farey Q, (A r)^2 ≤ 2 * (10^l:ℝ)^2 := by
    simpa [A] using K_energy f hQ hl 0 t u
  have hB : ∑ r ∈ farey Q, (B r)^2 ≤ 2 * (10^l:ℝ)^2 :=
    K_energy f hQ hl (l+n) t _
  have hab : ∑ r ∈ farey Q, A r * B r ≤ 2 * (10^l:ℝ)^2 := by
    have H := sum_le_sum (s:=farey Q)
      (fun r _ => show 2*(A r*B r) ≤ A r^2 + B r^2 by nlinarith [sq_nonneg (A r-B r)])
    rw [← mul_sum,sum_add_distrib] at H
    linarith
  calc
    _ ≤ (∑ r ∈ farey Q, A r * B r) * 10^n := by
      rw [sum_mul,sum_mul]
      apply sum_le_sum
      intro r _
      rw [K_add f (l+n) l,K_add f l n,norm_mul,norm_mul]
      convert mul_le_mul_of_nonneg_left (hn (10^l*(t-(r:ℝ))) _ (hu.shift hc l))
        (show 0 ≤ A r * B r by unfold A B; positivity) using 1
      unfold A B
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hab (show (0:ℝ) ≤ 10^n by positivity)).trans_eq
      rw [pow_add,pow_add]
      ring

lemma diag (f : ℕ → ℕ) {Q n : ℕ} (hQ : 0 < Q) (hl : Q^4 ≤ 10^n)
    {t : ℚ} (ht : t ∈ farey Q) :
    ∑ r ∈ farey Q, ‖K f n ((t:ℝ)-(r:ℝ)) 0‖ ≤ 2*10^n := by
  have h := exponential_kernel_row_bound (farey Q) (fun r => -(r:ℝ)) (pow_pos hQ 2)
    (fun _ hr _ hs hne m => by rw [neg_sub_neg]; simpa using spaced 0 hs hr hne.symm m)
    (10^n) ht
  simpa only [K,mul_zero,add_zero,neg_sub_neg] using h.trans (size_bound hl)
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate


def V (f : ℕ → ℕ) (n M : ℕ) (p : ℕ × ℚ) : EuclideanSpace ℂ (Fin (10^n)) :=
  WithLp.toLp 2 fun x => bvExp (-((x.val:ℝ)*p.2 + word f n x.val*((p.1:ℝ)/M)))

def vec (n : ℕ) (A : Finset ℕ) : EuclideanSpace ℂ (Fin (10^n)) :=
  WithLp.toLp 2 fun x => if x.val ∈ A then 1 else 0

lemma v_inner (f : ℕ → ℕ) (n M i j : ℕ) (t r : ℚ) :
    inner ℂ (V f n M (i,t)) (V f n M (j,r)) =
    K f n ((t:ℝ)-r) ((i:ℝ)/M-(j:ℝ)/M) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,V]
  unfold K
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro x _
  rw [conj_bvExp,← bvExp_add]
  congr 1
  ring

lemma norm_vec {n : ℕ} {A : Finset ℕ} (h : A ⊆ range (10^n)) :
    ‖vec n A‖^2 = (A.card:ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have he : (range (10^n)).filter (· ∈ A) = A := by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hx => h hx
  simp only [vec, WithLp.ofLp_toLp, apply_ite norm, norm_one,norm_zero,ite_pow,
    one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ A then (1:ℝ) else 0),← sum_filter,he]
  simp

lemma wave_amp {n M b : ℕ} {f : ℕ → ℕ} {A : Finset ℕ} (h : A ⊆ range (10^n))
    (hm : 0 < M) (hb : ∀ x ∈ A, word f n x % M = b) (i : ℕ) (t : ℚ) :
    ‖inner ℂ (V f n M (i,t)) (vec n A)‖ = ‖wave A t‖ := by
  have he : (range (10^n)).filter (· ∈ A) = A := by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hx => h hx
  let g := fun x : ℕ => bvExp (x*(t:ℝ) + word f n x*((i:ℝ)/M))
  have hv : inner ℂ (V f n M (i,t)) (vec n A) = ∑ x ∈ A, g x := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,V,vec,conj_bvExp,neg_neg]
    simp only [ite_mul,one_mul,zero_mul]
    rw [Fin.sum_univ_eq_sum_range (fun x => if x ∈ A then g x else 0),← sum_filter,he]
  have hw : ∑ x ∈ A, g x = wave A t * bvExp (b*((i:ℝ)/M)) := by
    rw [wave,sum_mul]
    apply sum_congr rfl
    intro x hx
    have H : word f n x = b + M*(word f n x/M) := by
      conv_rhs => lhs; rw [← hb x hx]
      exact (Nat.mod_add_div _ _).symm
    rw [← bvExp_add]
    unfold g
    rw [show (x:ℝ)*t + word f n x*((i:ℝ)/M) =
      (x*t + b*((i:ℝ)/M)) + (((word f n x/M)*i:ℕ):ℝ) by
        have h' := congrArg (fun y : ℕ => (y:ℝ)) H
        push_cast at h' ⊢
        rw [h']; field_simp; ring,bvExp_add]
    have HN (y : ℕ) : bvExp (y:ℝ) = 1 := (phase_one _).mpr ⟨y,by simp⟩
    rw [HN,mul_one]
  rw [hv,hw,norm_mul,norm_bvExp,mul_one]

lemma gram_rows (f : ℕ → ℕ) {Q l n M : ℕ} (hQ : 0 < Q) (hl : Q^4 ≤ 10^l)
    (hm : 0 < M) (hc : M.Coprime 10)
    (hn : ∀ t u : ℝ, Freq M u → ‖K f n t u‖ * M ≤ 10^n)
    (p : ℕ × ℚ) (hp : p ∈ range M ×ˢ farey Q) :
    ∑ q ∈ range M ×ˢ farey Q, ‖inner ℂ (V f (l+n+l) M p) (V f (l+n+l) M q)‖ ≤
      4*10^(l+n+l) := by
  obtain ⟨i,t⟩ := p
  obtain ⟨hi,ht⟩ := mem_product.mp hp
  rw [sum_product]
  simp_rw [v_inner]
  let L : ℝ := 2*10^(l+n+l)
  have he : Q^4 ≤ 10^(l+n+l) := hl.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ ∑ j ∈ range M, ((if j=i then L else 0) + L/M) := by
      apply sum_le_sum
      intro j hj
      by_cases h : j=i
      · subst j
        rw [sub_self,if_pos rfl]
        exact (diag f hQ he ht).trans (le_add_of_nonneg_right (by unfold L; positivity))
      · rw [if_neg h,zero_add,le_div_iff₀ (by positivity : 0 < (M:ℝ))]
        exact offdiag f hQ hl hc hn _ _ (freq_diff (mem_range.mp hi) (mem_range.mp hj) (Ne.symm h))
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',if_pos hi,sum_const,card_range,nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)]
      unfold L
      ring
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate


lemma one_class {Q k l n M b : ℕ} {f : ℕ → ℕ} (hk : 2^k ≤ Q)
    (hl : Q^4 ≤ 10^l) (hm : 0 < M) (hc : M.Coprime 10)
    (hn : ∀ t u : ℝ, Freq M u → ‖K f n t u‖ * M ≤ 10^n)
    (A : Finset ℕ) (h : A ⊆ range (10^(l+n+l)))
    (ha : ∀ x ∈ A, Nat.Prime x ∧ Q < x)
    (hb : ∀ x ∈ A, word f (l+n+l) x % M = b) :
    (M:ℝ) * k * A.card ≤ 160 * 10^(l+n+l) := by
  have hQ : 0 < Q := (by positivity : 0 < 2^k).trans_le hk
  have H := gram_large_sieve (range M ×ˢ farey Q) (V f (l+n+l) M)
    (by positivity : (0:ℝ) ≤ 4*10^(l+n+l)) (gram_rows f hQ hl hm hc hn) (vec _ A)
  rw [sum_product, norm_vec h] at H
  simp_rw [wave_amp h hm hb] at H
  rw [sum_const,card_range,nsmul_eq_mul] at H
  by_cases he : A.card = 0
  · rw [he]; simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<A.card by positivity)
  have he' := mul_le_mul_of_nonneg_left (prime_lb hk A ha) (Nat.cast_nonneg M (α:=ℝ))
  linarith

lemma one_class_late {M : ℕ} {f : ℕ → ℕ} (hm : 1 < M) (hc : M.Coprime 10) (hf : Bent f M) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, ∀ A : Finset ℕ, A ⊆ range (10^n) →
      (∀ x ∈ A, Nat.Prime x ∧ 10^(n-1) ≤ x) →
      (∀ x ∈ A, word f n x % M = b) →
      (M:ℝ)*n*A.card ≤ 1600*10^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (middle hm hc hf)
  filter_upwards [eventually_ge_atTop (5*N+10)] with n hn
  intro b A h ha hb
  let k := n/5
  let l := 2*k
  let m := n-4*k
  have hsum : l+m+l = n := by unfold l m k; omega
  have hn' : N ≤ m := by unfold m k; omega
  have hk : n ≤ 10*k := by unfold k; omega
  have hq : (2^k:ℕ)^4 ≤ 10^l := by
    rw [← pow_mul,mul_comm k, pow_mul,show l = 2*k from rfl,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hx : 2^k < (10:ℕ)^(n-1) := by
    apply (Nat.pow_le_pow_left (by decide : 2 ≤ 10) k).trans_lt
    exact pow_lt_pow_right₀ (by decide) (by unfold k; omega)
  have hh := one_class (Q:=2^k) (k:=k) (b:=b) le_rfl hq (by omega : 0 < M) hc (hN m hn') A
  rw [hsum] at hh
  have hr := hh h (fun x ha' => ⟨(ha x ha').1,hx.trans_le (ha x ha').2⟩) hb
  calc
    _ ≤ (M:ℝ)*(10*k)*A.card := by gcongr; exact_mod_cast hk
    _ ≤ _ := by linarith

lemma output_primes {M : ℕ} {f : ℕ → ℕ} (hm : 1 < M) (hc : M.Coprime 10) (hf : Bent f M) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ range (10^n) →
      (∀ x ∈ A, Nat.Prime x ∧ 10^(n-1) ≤ x) →
      (∀ x ∈ A, Nat.Prime (word f n x) ∧ M < word f n x) →
      (M:ℝ)*n*A.card ≤ M.totient*(1600*10^n:ℝ) := by
  filter_upwards [one_class_late hm hc hf] with n hn
  intro A h ha hb
  let S := (range M).filter (Nat.Coprime M)
  let F := fun b => A.filter fun x => word f n x % M = b
  have hsub : A ⊆ S.biUnion F := by
    intro x hx
    refine mem_biUnion.mpr ⟨word f n x % M,mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
    have H := (hb x hx).1.coprime_iff_not_dvd.mpr
      (show ¬word f n x ∣ M from fun hd => (hb x hx).2.not_ge (Nat.le_of_dvd (by omega) hd))
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec M]
    exact H.symm.gcd_eq_one
  have hA : (A.card:ℝ) ≤ ∑ b ∈ S, ((F b).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ M*n)).trans
  rw [mul_sum]
  have he : S.card = M.totient := (Nat.totient_eq_card_coprime _).symm
  have hp (b : ℕ) : F b ⊆ A := filter_subset _ _
  apply (sum_le_sum (s:=S) (fun b _ => hn b (F b) ((hp b).trans h)
    (fun x hx => ha x (hp b hx)) (fun _ hx => (mem_filter.mp hx).2))).trans_eq
  rw [sum_const,he,nsmul_eq_mul]
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate

open OMA.S_oeis_a376084

abbrev Relabel := Equiv.Perm (Fin 10)
def digit (x i : ℕ) : Fin 10 := ⟨x / 10^i % 10, Nat.mod_lt _ (by decide)⟩
def mapD (σ : Relabel) (a : ℕ) : ℕ := (σ ⟨a%10, Nat.mod_lt _ (by decide)⟩).val

lemma extend_pair {n : ℕ} (f g : Fin n → Fin 10)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ σ : Relabel, ∀ i, σ (f i) = g i := by
  classical
  let S := Set.range f
  let j := fun y : S => Classical.choose y.property
  have hj (y : S) : f (j y) = y.val := Classical.choose_spec y.property
  have hg : Function.Injective (fun y : S => g (j y)) := by
    intro x y he
    exact Subtype.ext (by rw [← hj x, ← hj y]; exact (h _ _).mpr he)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun y : S => y.val) _ Subtype.val_injective hg
  refine ⟨σ,fun i => ?_⟩
  let y : S := ⟨f i, i, rfl⟩
  exact (hσ y).trans ((h _ _).mp (hj y))

lemma read_word (f : ℕ → ℕ) (n x y : ℕ) (hy : y < 10^n)
    (h : ∀ i < n, f (x/10^i%10) = y/10^i%10) : word f n x = y := by
  induction n generalizing x y with
  | zero => simp [word]; simp at hy; omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    simp at h0
    rw [word,h0,ih (x/10) (y/10),Nat.mod_add_div]
    · rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hy
    · intro i hi
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_succ']
      exact h (i+1) (by omega)

lemma match_prime {n x y : ℕ} (hn : 2 ≤ n) (hx : x.Prime)
    (hl : 10^(n-1) ≤ x) (hu : x < 10^n) (hy : y.Prime) (hs : SamePattern x y) (hne : y ≠ x) :
    ∃ σ : Relabel, word (mapD σ) n x = y ∧ 10^(n-1) ≤ y ∧
      ∃ a ∈ range 10, bend (mapD σ) a ≠ 0 := by
  have he : n-1+1 = n := by omega
  have hxlen : (Nat.digits 10 x).length = n := by
    rw [Nat.length_digits _ _ (by decide) hx.ne_zero,
      Nat.log_eq_of_pow_le_of_lt_pow hl (by rwa [he]), he]
  have hylen := hs.1.symm.trans hxlen
  rw [Nat.length_digits _ _ (by decide) hy.ne_zero] at hylen
  have hyu : y < 10^n := hylen ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 10) y
  have hyl : 10^(n-1) ≤ y := by
    rw [← hylen,Nat.add_sub_cancel]
    exact Nat.pow_log_le_self _ hy.ne_zero
  have hh (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      digit x i = digit x j ↔ digit y i = digit y j := by
    have H := hs.2 i j (by rwa [hxlen]) (by rwa [hxlen])
    simp only [Nat.getD_digits _ _ (by decide : 2 ≤ 10)] at H
    simpa only [Fin.ext_iff,digit] using H
  obtain ⟨σ,hσ⟩ := extend_pair (n:=n) (fun i => digit x i.val) (fun i => digit y i.val)
    (fun i j => hh i i.isLt j j.isLt)
  have heq (i : ℕ) (hi : i < n) : mapD σ (x/10^i%10) = y/10^i%10 := by
    simpa only [digit,mapD,Nat.mod_mod] using congrArg Fin.val (hσ ⟨i,hi⟩)
  refine ⟨σ,read_word _ _ _ _ hyu heq,hyl,?_⟩
  by_contra! h
  have h9 := h 9 (by simp)
  have hb (i : ℕ) : mapD σ i < 10 := Fin.isLt _
  have hn01 : mapD σ 0 ≠ mapD σ 1 := by
    intro e
    have h' : σ 0 = σ 1 := Fin.ext e
    exact (by decide : (0:Fin 10) ≠ 1) (σ.injective h')
  have hodd : x%2 = 1 ∧ y%2 = 1 := by
    have hp : 10^1 ≤ (10:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 := hx.eq_two_or_odd
    have h2 := hy.eq_two_or_odd
    norm_num at hp
    omega
  unfold bend at h9
  have hcases : (mapD σ 0 = 0 ∧ mapD σ 1 = 1) ∨ (mapD σ 0 = 9 ∧ mapD σ 1 = 8) := by
    have := hb 9
    have := hb 0
    norm_num at h9
    omega
  rcases hcases with ⟨a,b⟩|⟨a,b⟩
  · have hid (d : ℕ) (hd : d < 10) : mapD σ d = d := by
      have hd' := h d (mem_range.mpr hd)
      simp [bend,a,b] at hd'
      omega
    exact hne ((read_word _ _ _ _ hyu heq).symm.trans
      (read_word _ _ _ _ hu (fun i _ => hid _ (Nat.mod_lt _ (by decide)))))
  · have H := h (x%10) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hh' := heq 0 (by omega)
    simp at hh'
    norm_num [bend,a,b,hh'] at H
    omega
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate

open OMA.S_oeis_a376084
open scoped Classical

def band (n : ℕ) := (range (10^n)).filter fun x => x.Prime ∧ 10^(n-1) ≤ x
def uniqueBand (n : ℕ) :=
  (band n).filter fun x => ∀ y : ℕ, y.Prime → SamePattern x y → y = x
def rivals (n : ℕ) (σ : Relabel) := (band n).filter fun x =>
  (word (mapD σ) n x).Prime ∧ 10^(n-1) ≤ word (mapD σ) n x ∧
  ∃ a ∈ range 10, bend (mapD σ) a ≠ 0

lemma band_card (n : ℕ) : A006879 n = (band n).card := by
  rw [A006879,← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_ofPred,mem_coe,band,mem_filter,mem_range]
  tauto

lemma unique_card (n : ℕ) : a n = (uniqueBand n).card := by
  rw [a,← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_ofPred,mem_coe,uniqueBand,band,mem_filter,mem_range]
  tauto

lemma smaller (n : ℕ) : a n ≤ A006879 n := by
  rw [band_card,unique_card]
  exact card_filter_le _ _

lemma cover_card {ι : Type} [Fintype ι] (A : Finset ℕ) (F : ι → Finset ℕ)
    (h : ∀ x ∈ A, ∃ i, x ∈ F i) : A.card ≤ ∑ i, (F i).card := by
  have H : A ⊆ univ.biUnion F :=
    fun x hx => (h x hx).elim fun i hi => mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  exact (card_le_card H).trans card_biUnion_le

lemma cover {n : ℕ} (hn : 2 ≤ n) :
    A006879 n - a n ≤ ∑ σ : Relabel, (rivals n σ).card := by
  have hit : ∀ x ∈ band n \ uniqueBand n, ∃ σ, x ∈ rivals n σ := by
    intro x hx
    have hb : x ∈ band n := (mem_sdiff.mp hx).1
    have he : x ∉ uniqueBand n := (mem_sdiff.mp hx).2
    obtain ⟨ltx,hx',hl⟩ := mem_filter.mp hb
    have hh : ¬∀ y : ℕ, y.Prime → SamePattern x y → y = x :=
      fun h => he (mem_filter.mpr ⟨hb,h⟩)
    push Not at hh
    obtain ⟨y,hy,hs,hne⟩ := hh
    obtain ⟨σ,heq,hyl,hbend⟩ := match_prime hn hx' hl (mem_range.mp ltx) hy hs hne
    exact ⟨σ,mem_filter.mpr ⟨hb,by rw [heq]; exact ⟨hy,hyl,hbend⟩⟩⟩
  rw [band_card,unique_card,← card_sdiff_of_subset (show uniqueBand n ⊆ band n from filter_subset _ _)]
  exact cover_card _ _ hit

lemma few_rivals (σ : Relabel) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*(rivals n σ).card ≤ δ*(1600*10^n) := by
  by_cases hb : ∃ a ∈ range 10, bend (mapD σ) a ≠ 0
  swap
  · refine Eventually.of_forall fun n => ?_
    have he : rivals n σ = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ hx => hb (mem_filter.mp hx).2.2.2
    rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨a,ha,he⟩ := hb
  let d := (bend (mapD σ) a).natAbs
  obtain ⟨M,hM,hbig,hφ⟩ := small_totient (d+11) (min δ (1/2)) (by positivity)
  have hm : 1 < M := by
    by_contra! h
    have hh : M = 1 := by omega
    rw [hh,Nat.totient_one] at hφ
    norm_num at hφ
  have hc (z : ℕ) (hz : 0 < z) (hu : z < d+11) : M.Coprime z := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpz
    exact hu.not_ge ((hbig p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hM.ne'⟩)).trans
      (Nat.le_of_dvd hz hpz))
  have hB : Bent (mapD σ) M :=
    ⟨a,ha,hc d (Int.natAbs_pos.mpr he) (by omega)⟩
  filter_upwards [output_primes hm (hc 10 (by decide) (by omega)) hB,
    eventually_ge_atTop (M+1)] with n hn hn'
  have hl : M < 10^(n-1) := (show M ≤ n-1 by omega).trans_lt (Nat.lt_pow_self (by decide))
  have ht := hn (rivals n σ) ((filter_subset _ _).trans (filter_subset _ _))
    (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
    (fun _ hx => ⟨(mem_filter.mp hx).2.1,hl.trans_le (mem_filter.mp hx).2.2.1⟩)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by positivity)
  rw [← mul_assoc]
  apply ht.trans
  rw [← mul_assoc (M:ℝ) δ,mul_comm (M:ℝ) δ]
  exact mul_le_mul_of_nonneg_right (hφ.trans (mul_le_mul_of_nonneg_right (min_le_left δ (1/2)) (Nat.cast_nonneg M))) (by positivity)

lemma few_total {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*((A006879 n:ℝ)-a n) ≤ ε*10^n := by
  let C : ℝ := Fintype.card Relabel
  have hc : 0 < C := by unfold C; exact_mod_cast Fintype.card_pos
  let δ := ε/(C*1600)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ n : ℕ in atTop, ∀ σ : Relabel,
      (n:ℝ)*(rivals n σ).card ≤ δ*(1600*10^n) :=
    eventually_all.mpr fun σ => few_rivals σ hδ
  filter_upwards [he,eventually_ge_atTop 2] with n hn hn'
  have hs : (A006879 n:ℝ)-a n ≤ ∑ σ : Relabel, ((rivals n σ).card:ℝ) := by
    rw [← Nat.cast_sub (smaller n)]
    exact_mod_cast cover hn'
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans
  rw [mul_sum]
  apply (sum_le_sum (s:=univ) (fun σ _ => hn σ)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  change C * (δ * (1600*10^n)) = _
  unfold δ
  field_simp
end PatternSieve
end

noncomputable section
namespace PatternSieve
open Finset Filter OAI.LargePrimeGaps
open scoped Topology ComplexConjugate

open OMA.S_oeis_a376084 Real

lemma ten_growth {n : ℕ} (h : 5 ≤ n) : 1000*((n:ℝ)+1) ≤ 10^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg n (α:=ℝ)]

lemma total_lower {n : ℕ} (hn : 5 ≤ n) :
    0.6*(10:ℝ)^n ≤ (Nat.primeCounting (10^n):ℝ) * (n * log 10) := by
  have H := (Chebyshev.psi_ge (10^n)).trans (Chebyshev.psi_le_primeCounting_mul_log _)
  rw [Nat.cast_pow,Nat.cast_ofNat, Real.log_pow] at H
  have h1 : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
  have he : log (10^n+1) ≤ ((n:ℝ)+1)*9 := by
    calc
      _ ≤ log (10^(n+1)) := Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
      _ = ((n:ℝ)+1)*log 10 := by rw [Real.log_pow,Nat.cast_succ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]) (by positivity)
  linarith [ten_growth hn,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0:ℝ) ≤ 10^n by positivity)]

lemma prev_upper :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting (10^(n-1)):ℝ) * (n * log 10) ≤ 0.3*10^n := by
  have he := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<0.1))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  let k := n-1
  have hk : 1 ≤ k := by unfold k; omega
  have ht : n = k+1 := by unfold k; omega
  have H : (Nat.primeCounting ⌊(10:ℝ)^k⌋₊:ℝ) ≤ (log 4 + 0.1)*10^k/log (10^k) :=
    hN k (by unfold k; omega)
  rw [show ⌊(10:ℝ)^k⌋₊ = 10^k by exact_mod_cast Nat.floor_natCast (R:=ℝ) (10^k), Real.log_pow,
      div_eq_mul_inv] at H
  have hp : (0:ℝ) < k*log 10 := mul_pos (by exact_mod_cast hk) (Real.log_pos (by norm_num))
  rw [← div_eq_mul_inv,le_div_iff₀ hp] at H
  have h4 : log 4 + 0.1 ≤ 1.5 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ 2*((Nat.primeCounting (10^k):ℝ)*(k*log 10)) := by
      rw [mul_left_comm (2:ℝ) (Nat.primeCounting (10^k):ℝ), ← mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show n ≤ 2*k by omega)) (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg _)
    _ ≤ 2*(1.5*10^k) := by
      exact mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_right h4 (by positivity))) (by norm_num)
    _ = _ := by rw [ht,pow_succ]; ring

lemma band_lower :
    ∀ᶠ n : ℕ in atTop, (10:ℝ)^n ≤ 100 * n * (A006879 n:ℝ) := by
  filter_upwards [prev_upper,eventually_ge_atTop 5] with n hu hn
  have hs : Nat.primesLE (10^n) ⊆ band n ∪ Nat.primesLE (10^(n-1)) := by
    intro x hx
    obtain ⟨hx,hp⟩ := Nat.mem_primesLE.mp hx
    by_cases h : x ≤ 10^(n-1)
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨h,hp⟩)
    have hne : x ≠ 10^n := by
      rintro rfl
      have hh := hp.eq_two_or_odd
      obtain _|n := n
      · omega
      rw [pow_succ] at hh
      have : 0 < (10:ℕ)^n := by positivity
      omega
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne hx hne),hp,by omega⟩)
  have hc : (Nat.primeCounting (10^n):ℝ) ≤ A006879 n + (Nat.primeCounting (10^(n-1)):ℝ) := by
    rw [band_card, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have ht := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ n*log 10 by positivity)
  have h9 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10))
    (show (0:ℝ) ≤ n * (A006879 n:ℝ) by positivity)
  linarith [total_lower hn,show (0:ℝ) ≤ 10^n by positivity]

theorem solve : Tendsto (fun n : ℕ => (a n:ℝ)/A006879 n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [few_total (show 0 < ε/200 by positivity),band_lower,eventually_ge_atTop 1]
    with n he hb hn
  have hp : 0 < (A006879 n:ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 100*(n:ℝ)) h
    exact (by positivity : 0 < (10:ℝ)^n).not_ge (hb.trans this)
  have H := he.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hs : (a n:ℝ) ≤ A006879 n := by exact_mod_cast smaller n
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hp).mpr hs)),neg_sub,
    ← div_self hp.ne',← sub_div,div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg n (α:=ℝ))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith [show 0 < (n:ℝ)*ε*A006879 n by positivity]
end PatternSieve
end

theorem OMA.solution : type_of% @OMA.S_oeis_a376084.main := PatternSieve.solve
