import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import Mathlib

-- Credit: @tharunekam
/-!
# The sum over truncated zeta zeros in a five-eighths interval

The zero-free region and the contour, zero-count, and mean-square arguments
are adapted from @carterleffen's canonical proof at blob
1ed0f3d4a093f1457941130b286ca4496f2b0c12. The critical-line estimate
33/200 yields density exponent 133/50. With truncation height 799/2128,
the horizontal strips sum to at most one quarter of the interval length.
-/

namespace Fleet687.ZeroFreeRegion
open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → Ἤ,abs_moebius_le_one → 𝔧,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka,LSeriesSummable_moebius_iff → mf,vonMangoldt → ph,map_zero → ql
open Chebyshev renaming theta → 𝔳
open Complex renaming abs_im_le_norm → ň,norm_real → Ĺ,norm_le_abs_re_add_abs_im → Ἣ,abs_re_le_norm → ϡ,norm_conj → Ἂ,exp → ϙ,norm_cpow_eq_rpow_re_of_pos → ῠ,continuous_re → ό,norm_natCast → ὴ,cpow_def_of_ne_zero → ΐ,norm_deriv_le_of_forall_mem_sphere_norm_le → gu,exp_add → ῐ
open Complex renaming normSq_apply → Ή,normSq_eq_norm_sq → 𝔶,cpow_add → ᾯ,summable_one_div_nat_cpow → j7,ofReal_log → ῗ,exp_eq_one_iff → ke,re → Ἲ,mul_conj' → ῦ,ext → Ὥ,norm_I → ᾱ,norm_exp_ofReal_mul_I → k9,norm_intCast → 𝕼
open Complex renaming ofReal_cpow → 𝕻,conj_ofReal → lr,I → Ὠ,norm_le_of_forall_mem_frontier_norm_le → me,cpow_ne_zero_iff_of_exponent_ne_zero → mm,exp_zero → m1,exp_conj → m2,ofReal_natCast → m7,conj_I → n1,exp_nat_mul → n9,re_le_norm → ot,ofReal_exp → ou
open Complex renaming zero_cpow → o7,ofReal_re → o8,borelCaratheodory_zero → pg,norm_exp → p5,cpow_one → p6,re_tsum → qk,reCLM → rl,mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → 𝕰,mul → p4
open ContinuousOn renaming intervalIntegrable → ᾦ,log → p3
open DifferentiableAt renaming differentiableWithinAt → ὼ,div → 𝖉,fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2,analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → 𝖀
open Equiv renaming Perm → Ἒ
open Filter renaming univ_mem → 𝔨
open Filter.Eventually renaming of_forall → Ż
open Fin renaming castAdd → Ἓ,natAdd → Ἐ,sum_univ_eq_sum_range → md,addCases → Ὲ
open Finset renaming mem_filter → ú,sum_congr → û,sum_le_sum → đ,sum_le_sum_of_subset_of_nonneg → Ŷ,mem_Icc → ē,sum_const → ķ,mul_sum → Ħ,range → Ĵ,mem_product → Ň,mem_range → ŏ,mem_coe → ŉ,card_le_card → Ž
open Finset renaming sum_nonneg → ŧ,card_le_card_of_injOn → Ἕ,mem_image → Ŧ,sum_add_distrib → ἁ,sum_fiberwise_of_maps_to → ὢ,Ico_add_one_right_eq_Icc → Ὡ,sum_range_succ → ἱ,sum_sub_distrib → Ἡ,sum_Ico_eq_sum_range → ᾅ,mem_image_of_mem → ὃ,sum_comm → ϱ,sum_product → ἦ
open Finset renaming sum_div → ϸ,card_le_mul_card_image → ᾭ,card_range → Ἥ,prod_pow_eq_pow_sum → 𝖂,sum_range_succ' → fq,mem_insert → Ἰ,sum_mul_sum → ὕ,sum_filter_add_sum_filter_not → gm,sum_mul → Ἱ,mem_Ico → Ἳ,sum_insert → έ,prod_ne_zero_iff → 𝕬
open Finset renaming prod_le_prod → 𝕳,card_product → ᾫ,card_univ → ύ,sum_filter → ᾛ,prod_univ_sum → Ῠ,range_subset_range → jn,card_filter → ῌ,sum_neg_distrib → 𝖈,card_biUnion_le → 𝔥,coe_filter → ῂ,mem_Ioo → ᾳ,mem_Ioc → ᾬ
open Finset renaming sum_empty → ῆ,single_le_sum → 𝖆,prod_nonneg → 𝕯,mem_biUnion → 𝕽,prod_const → 𝕴,prod_mul_distrib → my,mem_univ → 𝔭,card_filter_le → nh,sum_singleton → nw,mem_singleton → nx,filter_filter → ny,induction_on → n7
open Finset renaming card_eq_zero → n8,prod_insert → os,prod_congr → o6,sum_eq_sum_Ico_succ_bot → pd,sum_image → py,sum_apply → pz,mem_union → p0,filter_eq_empty_iff → qn,card_image_of_injOn → qo,sum_range_reflect → q4,subset_union_left → q5,Icc → 𝔫
open Finset renaming mem_powersetCard → rk,sum_range_sub' → r0,sum_range_sub → r6,filter_subset → r7,card_union_le → r8,range_eq_Ico → sw,Ioc_eq_empty → s0
open Fintype renaming piFinset → ϻ,mem_piFinset → ὲ,card_fin → ᾩ,card_piFinset → 𝔪,prod_ite_eq' → r5
open Function renaming Injective → 𝔤,comp → Ᾰ,support → 𝔯,mem_support → nv,uncurry → px
open Int renaming card_Icc → ᾴ,toNat_of_nonneg → ll,fract → Ὀ,toNat_natCast → 𝖃,emod_nonneg → 𝖁,emod_add_mul_ediv → nf,mul_ediv_cancel' → nr,lt_floor_add_one → nt,emod_lt_of_pos → oq,floor_le → pc,eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → ũ,term_of_ne_zero → rj,norm_term_eq → r4
open List renaming ofFn → Έ
open MeasureTheory renaming integral_const_mul → ov,setIntegral_const → o5
open MeromorphicOn renaming divisor → ş,divisor_apply → qh
open Metric renaming mem_closedBall → Ἑ
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → Ĝ,eq_zero_or_pos → ό,pow_le_pow_left → ἧ,log → Ī,ceil_lt_add_one → ἳ,gcd → į,mul_le_mul_left → Ὕ,le_ceil → Ϡ,pow_le_pow_right → ᾇ,mul_le_mul_right → ὺ,mul_le_mul → ἴ,mul_div_cancel' → ή
open Nat renaming le_of_dvd → ἵ,lt_floor_add_one → ᾨ,cast_sub → ὁ,find → ž,one_le_iff_ne_zero → Ὺ,log_mono_right → ᾣ,floor_le → ὦ,card_Icc → Ὤ,pos_of_dvd_of_pos → 𝔰,div_le_self → Ὴ,cast_analyticOrderNatAt → lk,one_le_div_iff → 𝖊
open Nat renaming lcm → Ἃ,cast_zero → mw,mem_divisors → 𝔷,lt_succ_iff → 𝔴,factorial_le_pow → nq,zero_le → ῑ,pow_log_le_self → n6,exists_prime_lt_and_le_two_mul → od,add_sub_cancel → oo,lt_succ_of_le → o3,gcd_dvd_right → o4,cast_mul → 𝖄
open Nat renaming gcd_dvd_left → pv,one_le_pow → qv,add_le_add → qw,le_floor → rv,cast_pow → rx,cast_one → ry,card_Ioc → rz,ceil → 𝔵
open Ne renaming symm → ᾆ
open Pi renaming zero_apply → om,add_apply → 𝕭,sub_apply → rt,neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk,X → rr
open Prod renaming ext → 𝕺
open Prod.mk renaming injEq → ὰ
open Real renaming log → Ñ,exp → Ù,sqrt → å,rpow_le_rpow_of_exponent_le → ĺ,norm_eq_abs → Ě,log_le_log → ĥ,log_nonneg → ĵ,exp_add → Į,exp_pos → ĳ,log_le_sub_one_of_pos → Ϲ,exp_le_exp → Ŏ,one_sub_inv_le_log_of_pos → ἠ
open Real renaming log_mul → Ļ,log_pow → ń,add_one_le_exp → ϓ,rpow_le_rpow_of_nonpos → Ὗ,pi → Ē,rpow_add → œ,rpow_def_of_pos → ἂ,rpow_natCast → ϊ,exp_nat_mul → Ο,rpow_pos_of_pos → Ἆ,sqrt_nonneg → ϒ,sqrt_le_sqrt → ϝ
open Real renaming rpow_le_rpow → ϲ,pi_pos → Ŗ,le_log_iff_exp_le → Ὣ,rpow_mul → Ε,rpow_nonneg → Ἀ,sin → ľ,log_pos → ϑ,rpow_le_one_of_one_le_of_nonpos → Ῡ,one_le_rpow → Ἠ,mul_rpow → Ϝ,rpow_one → Ϸ,sqrt_sq → ϰ
open Real renaming exp_log → ϛ,cos → Ő,sqrt_eq_rpow → Ἵ,mul_self_sqrt → ὧ,log_two_gt_d9 → ὠ,exp_one_lt_d9 → ὣ,sin_pos_of_pos_of_lt_pi → Ὰ,summable_nat_rpow → ᾤ,rpow_inv_natCast_pow → ΰ,log_div → ἥ,sqrt_pos → ὀ,rpow_neg → Ἶ
open Real renaming exp_one_gt_d9 → ᾢ,pi_gt_three → ᾝ,exp_le_one_iff → ῤ,pi_lt_four → ᾜ,circleAverage → ῖ,log_exp → ᾀ,le_sqrt_of_sq_le → 𝕵,exp_neg → ὸ,tsum_le_of_sum_range_le → lh,sq_sqrt → ᾲ,sqrt_mul → Ὶ,log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np,one_rpow → oi,log_rpow → oj,rpow_neg_one → o2,pi_ne_zero → qd,one_le_exp → qe,zero_rpow → qu,rpow_sub → rg,log_natCast_nonneg → rh,div_rpow → ri,tendsto_log_atTop → rm,neg_one_le_sin → sv
open Set renaming mem_ofPred_eq → Ἄ,uIcc_of_le → Ἷ,Icc → ż,indicator_of_notMem → 𝔲,uIcc → ἇ,Ioc → Ἁ,indicator → Ύ,Ioc_subset_Icc_self → 𝖟,indicator_of_mem → nn,InjOn → ᾪ,mem_ofPred_eq → o1
open Set renaming MapsTo → 𝔦,mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → Ğ,coe_toFinset → rf
open Summable renaming of_nonneg_of_le → ὖ,tsum_le_tsum → 𝕱,of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → ῒ,natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → ὥ,integral_of_le → ᾟ,norm_integral_le_of_norm_le → 𝕿,integral_mono_on → ᾼ,norm_integral_le_of_norm_le_const → gs,integral_add_adjacent_intervals → gz,integral_congr → 𝕷,integral_comp_neg → oc,integral_div → pk,integral_add → pl
alias î:=mul_le_mul_of_nonneg_left
alias ą:=mul_le_mul_of_nonneg_right
alias Ĉ:=pow_le_pow_left₀
alias ċ:=norm_nonneg
alias ħ:=div_le_div_iff₀
alias ĕ:=div_le_iff₀
alias ř:=div_le_div_of_nonneg_right
alias Ċ:=abs_of_pos
alias Ď:=mul_le_mul
alias Ş:=div_le_div_of_nonneg_left
alias Ϛ:=finsum_mem_eq_finite_toFinset_sum
alias Ξ:=differentiable_riemannZeta₁
alias ġ:=abs_of_nonneg
alias Ĥ:=le_div_iff₀
alias ĉ:=norm_mul
alias ğ:=le_max_left
alias ī:=le_trans
alias ū:=differentiableAt_id
alias Ģ:=mul_nonneg
alias Ņ:=dist_eq_norm
alias İ:=sub_ne_zero
alias ļ:=le_max_right
alias Ł:=nsmul_eq_mul
alias ὅ:=riemannZeta_ne_zero_of_one_le_re
alias ĩ:=sq_nonneg
alias ŀ:=norm_sum_le
alias ἕ:=abs_sub_abs_le_abs_sub
alias ĝ:=mul_one
alias Χ:=continuous_const
alias Ἴ:=one_div_le_one_div_of_le
alias Ś:=norm_add_le
alias ō:=div_le_one
alias Β:=one_le_pow₀
alias ĸ:=congrArg
alias ὄ:=pow_le_pow_iff_left₀
alias Ŕ:=abs_nonneg
alias Ũ:=norm_sub_le
alias Ἢ:=continuousOn_const
alias Ŝ:=add_le_add
alias Ķ:=pow_pos
alias Ū:=div_nonneg
alias ἰ:=lt_of_lt_of_le
alias ώ:=analyticOrderAt_eq_zero
alias ᾁ:=isOpen_compl_singleton
alias ύ:=smul_eq_mul
alias ὗ:=pow_le_pow_right₀
alias ά:=summable_nat_add_iff
alias ϋ:=mul_assoc
alias ᾡ:=norm_tsum_le_tsum_norm
alias Ŵ:=mul_comm
alias ś:=congrFun
alias Ϟ:=abs_of_neg
alias ί:=tendsto_const_nhds
alias Ἧ:=norm_pos_iff
alias Ὑ:=logDeriv_apply
alias Ῑ:=integrable_exp_neg_mul_sq
alias ų:=le_or_gt
alias ŵ:=add_zero
alias Œ:=one_mul
alias Α:=sub_self
alias ź:=norm_div
alias ŝ:=mul_pow
alias ϐ:=le_of_eq
alias ῢ:=mul_div_cancel_left₀
alias ᾮ:=div_eq_mul_one_div
alias 𝔩:=differentiableAt_riemannZeta
alias Ŭ:=mul_pos
alias ὂ:=abs_sub_comm
alias Ὢ:=mul_div_assoc
alias Ἇ:=norm_zero
alias ᾃ:=div_eq_mul_inv
alias ϟ:=zero_add
alias ώ:=one_div
alias 𝕾:=add_sub_cancel_left
alias ſ:=abs_neg
alias 𝖅:=intervalIntegrable_const
alias Ϻ:=sub_zero
alias ῄ:=mul_one_div_cancel
alias ῇ:=div_mul_eq_mul_div
alias ἶ:=pow_nonneg
alias ὤ:=mul_ne_zero
alias ῡ:=measurableSet_Ioi
alias ὡ:=le_abs_self
alias k7:=finsum_eq_sum_of_support_subset
alias ἲ:=norm_pow
alias lg:=le_of_mul_le_mul_left
alias ᾰ:=finsum_nonneg
alias l6:=tendsto_natCast_atTop_atTop
alias ᾄ:=pow_ne_zero
alias ἀ:=div_pow
alias Ί:=dist_zero_right
alias ma:=continuous_iff_continuousAt
alias mg:=riemannZeta_eq_inv_sub_mul
alias 𝔱:=div_div_eq_mul_div
alias ῧ:=eq_or_lt_of_le
alias Ἅ:=div_pos
alias m3:=mem_ball_zero_iff
alias m4:=isLittleO_log_rpow_atTop
alias m5:=intervalIntegrable_iff_integrableOn_Ioc_of_le
alias ᾥ:=mul_one_div
alias Ἔ:=map_sum
alias Ά:=lt_div_iff₀
alias nb:=harmonic_le_one_add_log
alias nm:=differentiableAt_const
alias ᾂ:=isOpen_lt
alias n3:=closure_ball
alias Ἦ:=abs_mul
alias ᾠ:=sub_nonneg
alias Ὓ:=pow_succ
alias og:=zeta_eq_tsum_one_div_nat_add_one_cpow
alias ῃ:=sub_eq_zero
alias ἷ:=pow_mul
alias Ὁ:=pow_add
alias oz:=logDeriv_congr_nhds
alias o0:=analyticOrderAt_mul
alias o9:=tendsto_zero_iff_norm_tendsto_zero
alias 𝕮:=tsum_mul_left
alias pn:=integral_rpow
alias 𝔮:=hasDerivAt_id
alias pq:=dist_triangle
alias 𝕸:=continuous_id
alias p7:=riemannZeta_ne_zero_of_one_lt_re
alias ᾧ:=neg_div
alias qa:=mul_div_cancel₀
alias ὶ:=map_mul
alias qc:=div_mul_cancel₀
alias qj:=LSeries_one_mul_Lseries_moebius
alias qm:=one_le_mul_of_one_le_of_one_le
alias qs:=norm_sub_norm_le
alias qt:=measurable_const
alias qy:=hasDerivAt_ofReal_cpow_const
alias 𝕹:=zero_lt_one
alias q8:=slope_def_field
alias q9:=pow_sum_div_card_le_sum_pow
alias ra:=norm_prod
alias 𝔬:=mul_eq_zero
alias rd:=integrableOn_Ioi_rpow_of_lt
alias rn:=LSeries_one_eq_riemannZeta
alias ro:=sub_eq_add_neg
alias rp:=mul_div_assoc'
alias 𝕲:=neg_abs_le
alias 𝔣:=div_eq_iff
alias se:=riemannZeta_one_ne_zero
alias ᾞ:=one_pow
alias 𝕶:=neg_zero
alias sh:=mul_lt_mul_of_pos_right
alias Ῐ:=lt_or_ge
alias sj:=logDeriv_prod
alias sm:=le_of_forall_pos_le_add
alias sn:=integral_complex_ofReal
alias 𝖇:=div_neg
alias su:=div_le_div₀
alias s3:=tendsto_rpow_neg_atTop
alias s4:=convex_halfSpace_re_gt
alias s5:=analyticOn_riemannZeta
alias tf:=logDeriv_mul
alias tg:=logDeriv_div
alias th:=finsum_mem_coe_finset
alias ti:=dslope_of_ne
alias ub:=tendsto_nhds_unique
alias uc:=one_div_pos
alias Ᾱ:=mul_add
alias ῥ:=abs_pos
open ArithmeticFunction renaming vonMangoldt_nonneg → ò
open Chebyshev renaming psi → Ö
open Complex renaming ofReal_re → ð,norm_natCast_cpow_of_pos → ó,ofReal_im → ā,continuousAt_ofReal_cpow_const → Ĕ,mem_reProdIm → ė,norm_cpow_eq_rpow_re_of_pos → ě,norm_ofNat → ţ,ofReal_cos → Ť,ofReal_sin → ť
open Complex.HadamardThreeLines renaming verticalClosedStrip → ß
open Filter renaming Eventually.of_forall → Û,atTop → Ć,Tendsto → ď,eventually_ge_atTop → Ę
open Finset renaming range → Ó,mem_sdiff → Ν
open MeasureTheory renaming Integrable → Þ,integral_const_mul → ù,integral_nonneg → ă,volume → Ė
open Metric renaming closedBall → Ò,mem_closedBall → á,closedBall_subset_closedBall → í,ball_subset_closedBall → Đ,mem_closedBall_self → ę
open Nat renaming le_floor_iff → ϶
open Real renaming log_two_lt_d9 → Μ,log_lt_log → ϵ,pi_lt_d2 → ἔ
open Set renaming uIcc_of_le → Ā
open _root_ renaming riemannZeta → Î,analyticOrderNatAt → Ï,riemannZeta₁ → Ð,logDeriv → Ô,analyticOrderAt → Õ,starRingEnd → Ø,isCompact_closedBall → Ü,DifferentiableOn → à,Continuous → â,if_neg → ã,Summable → ä,Differentiable → ç,ContinuousOn → è,sq_abs → é,mul_zero → ê,DifferentiableAt → ë,le_rfl → ì,if_pos → ô,AnalyticOnNhd → õ,abs_le → ö,IntervalIntegrable → ø,circleMap → ü,LSeries → ý,zero_mul → þ,HasDerivAt → ÿ,norm_one → Č,harmonic → č,norm_neg → Τ,ne_of_gt → Υ,abs_lt → Ϙ,abs_two → ἆ
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → Ą
section
namespace Ä
open Finset
def Ú (k s:ℕ) (x:Fin s → ℤ):Fin k → ℤ:=λ j ↦ ∑ i,x i^(j.val+1)
abbrev ï (s:ℕ) (A:Finset ℤ):Finset (Fin s → ℤ):=ϻ λ _:Fin s ↦ A
def J (k s:ℕ) (A:Finset ℤ):ℕ:=
 ((ï s A ×ˢ ï s A).filter λ b ↦ Ú k s b.1=Ú k s b.2).card
def ŗ (k s:ℕ) (A:Finset ℤ) (h:Fin k → ℤ):ℕ:=((ï s A).filter λ x ↦ Ú k s x=h).card
lemma 𝓒 (k s:ℕ) (A:Finset ℤ) (g:(Fin k → ℤ) → ℕ):
  ∑ h∈(ï s A).image (Ú k s),ŗ k s A h*g h=∑ x∈ï s A,g (Ú k s x):=by
 classical
 rw[ ←  ὢ (s:=ï s A) (t:=(ï s A).image (Ú k s))
  (g:=Ú k s) (λ x d ↦ ὃ _ d)]
 apply û rfl
 intro h _
 rw[û rfl (g:=λ _ ↦ g h) (λ x d ↦ by rw[(ú.mp d).2]),
  ķ,ύ,ŗ]
lemma 𝓙 (k s:ℕ) (A:Finset ℤ) (m:Fin k → ℤ):
  ((ï s A ×ˢ ï s A).filter λ j ↦ Ú k s j.1-Ú k s j.2=m).card=
   ∑ x∈ï s A,ŗ k s A (Ú k s x-m):=by
 classical
 rw[ῌ,ἦ]
 apply û rfl
 intro x _
 rw[ŗ,ῌ]
 apply û rfl
 intro y _
 congr 1
 apply propext
 constructor
 ·intro h; rw[ ←  h]; abel
 ·intro h; rw[h]; abel
lemma aq7 (k s:ℕ) (A:Finset ℤ):
  J k s A=∑ h∈(ï s A).image (Ú k s),ŗ k s A h^2:=by
 have c:=𝓙 k s A 0
 simp only[Ϻ,ῃ] at c
 rw[J,c, ←  𝓒 k s A (λ h ↦ ŗ k s A h)]
 apply û rfl; intro h _; ring
lemma am3 {k s:ℕ} {A:Finset ℤ} {h:Fin k → ℤ} (f:h∉(ï s A).image (Ú k s)):
  ŗ k s A h=0:=by
 rw[ŗ,n8,qn]
 intro x j d
 exact f (d ▸ ὃ _ j)
lemma x5 (k s:ℕ) (A:Finset ℤ) (m:Fin k → ℤ):
  ((ï s A ×ˢ ï s A).filter λ E ↦ Ú k s E.1-Ú k s E.2=m).card ≤ J k s A:=by
 classical
 set H:=(ï s A).image (Ú k s) with K
 rw[𝓙, ←  𝓒 k s A (λ h ↦ ŗ k s A (h-m)),aq7]
 have G:∑ h∈H,ŗ k s A (h-m)^2 ≤ ∑ h∈H,ŗ k s A h^2:=by
  have B:ᾪ (λ h:Fin k → ℤ ↦ h-m) H:=λ a _ b _ D ↦ by
   simpa using D
  rw[ ←  py (f:=λ h ↦ ŗ k s A h^2) (g:=λ h ↦ h-m) B]
  calc ∑ h∈H.image (λ h ↦ h-m),ŗ k s A h^2
     ≤  ∑ h∈H.image (λ h ↦ h-m) ∪ H,ŗ k s A h^2:=
        Finset.sum_le_sum_of_subset q5
   _ = ∑ h∈H,ŗ k s A h^2:=by
       symm
       apply Finset.sum_subset Finset.subset_union_right
       intro h _ L
       rw[am3 L]; simp
 have C:∀ h∈H,2*(ŗ k s A h*ŗ k s A (h-m)) ≤ 
   ŗ k s A h^2+ŗ k s A (h-m)^2:=by
  intro h _
  nlinarith[ĩ ((ŗ k s A h:ℤ)-ŗ k s A (h-m))]
 have M:=đ C
 rw[ ←  Ħ,ἁ] at M
 rw[ ←  K]
 omega
section Newton
variable {F:Type*} [Field F]
lemma ac9 {k:ℕ} (G:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  {u v:Fin k → F} (h:∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=∑ i,v i^j):
  ∀ j ≤ k,(univ.val.map u).esymm j=(univ.val.map v).esymm j:=by
 intro j
 induction j using Nat.strong_induction_on with
 | _ j ih=>
  intro E
  rcases ό j with rfl | B
  ·simp[Multiset.esymm]
  have z:∀ w:Fin k → F,(j:F)*(univ.val.map w).esymm j=(-1)^(j+1)*
    ∑ a∈antidiagonal j with a.1<j,
     (-1)^a.1*(univ.val.map w).esymm a.1*∑ i,w i^a.2:=by
   intro w
   have:=ĸ (MvPolynomial.aeval w) (MvPolynomial.mul_esymm_eq_sum (Fin k) F j)
   simp only[ὶ,Ἔ,map_pow,map_neg,map_one,map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,MvPolynomial.psum,MvPolynomial.aeval_X] at this
   exact this
  have e:(j:F)*(univ.val.map u).esymm j=(j:F)*(univ.val.map v).esymm j:=by
   rw[z u,z v]
   congr 1
   apply û rfl
   intro a D
   rw[ú,Finset.HasAntidiagonal.mem_antidiagonal] at D
   rw[ih a.1 D.2 (by omega),h a.2 (by omega) (by omega)]
  exact mul_left_cancel₀ (G j B E) e
lemma abb {k:ℕ} (A:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  {u v:Fin k → F} (h:∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=∑ i,v i^j):
  univ.val.map u=univ.val.map v:=by
 have q:((univ.val.map u).map λ t ↦ rr-Polynomial.C t).prod=
   ((univ.val.map v).map λ t ↦ rr-Polynomial.C t).prod:=by
  rw[oe,oe]
  simp only[Multiset.card_map,Finset.card_val,ύ,ᾩ]
  apply û rfl
  intro j x
  rw[ac9 A h j (by simpa [𝔴] using x)]
 have:=ĸ Polynomial.roots q
 rwa[nk,nk] at this
lemma v3 {k:ℕ} (H:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  (U:Finset (Fin k → F)) (c:ℕ → F)
  (G:∀ u∈U,∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=c j):U.card ≤ k.factorial:=by
 classical
 rcases U.eq_empty_or_nonempty with rfl | ⟨A,C⟩
 ·simp
 have K:U.image Έ ⊆ (Έ A).permutations.toFinset:=by
  intro l E
  rw[Ŧ] at E
  obtain ⟨u,J,rfl⟩:=E
  rw[List.mem_toFinset,List.mem_permutations, ←  Multiset.coe_eq_coe, ←  Fin.univ_val_map,
    ←  Fin.univ_val_map]
  exact abb H
   (λ j B D ↦ (G u J j B D).trans (G A C j B D).symm)
 calc U.card=(U.image Έ).card:=
       (Finset.card_image_of_injective _ List.ofFn_injective).symm
  _ ≤ (Έ A).permutations.toFinset.card:=Ž K
  _ ≤ (Έ A).permutations.length:=List.toFinset_card_le _
  _=k.factorial:=by rw[List.length_permutations,List.length_ofFn]
end Newton
lemma afx (a b:ℤ) (j:ℕ):b^2∣(a+b)^j-a^j-j*a^(j-1)*b:=by
 obtain ⟨q,k⟩:=Polynomial.binomExpansion (rr^j:Polynomial ℤ) a b
 simp only[Polynomial.eval_pow,Polynomial.eval_X,Polynomial.derivative_X_pow,
  Polynomial.eval_mul,Polynomial.eval_C] at k
 exact ⟨q,by rw[k]; ring⟩
lemma ali {p:ℕ} (hp:p.Prime) {k:ℕ} (X:k<p) {m:ℕ} (hm:1 ≤ m)
  {u w:Fin k → ℤ} (H:∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)
  (hσ:∀ j:ℕ,0<j → j ≤ k → 
   (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j):
  ∀ i,(p:ℤ)∣w i:=by
 have:=Fact.mk hp
 have U:∀ j:ℕ,0<j → j ≤ k → (p:ℤ)∣∑ i,(j:ℤ)*u i^(j-1)*w i:=by
  intro j J L
  have R:=hσ j J L
  have S:(p:ℤ)^(m+1)∣∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-
    j*u i^(j-1)*((p:ℤ)^m*w i)):=by
   apply Finset.dvd_sum
   intro i _
   refine dvd_trans ?_ (afx (u i) ((p:ℤ)^m*w i) j)
   rw[ŝ, ←  ἷ]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have A:∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j=
    ∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-j*u i^(j-1)*((p:ℤ)^m*w i))+
    (p:ℤ)^m*∑ i,(j:ℤ)*u i^(j-1)*w i:=by
   rw[Ħ, ←  Ἡ, ←  ἁ]
   apply û rfl
   intro i _
   ring
  rw[A] at R
  have Q:=(dvd_add_right S).mp R
  rw[Ὓ] at Q
  exact (mul_dvd_mul_iff_left (ᾄ m (by exact_mod_cast hp.ne_zero))).mp Q
 have B:𝔤 λ i ↦ (u i:ZMod p):=by
  intro i j E
  by_contra D
  apply H i j D
  rw[ ←  ῒ]
  push_cast
  exact ῃ.mpr E
 have Y:∀ e:Fin k,∑ i,(u i:ZMod p)^(e:ℕ)*(w i:ZMod p)=0:=by
  intro e
  have:=U (e+1) (by omega) (by omega)
  rw[ ←  ῒ] at this
  push_cast at this
  try simp only[oo] at this
  have D:((e:ℕ)+1:ZMod p)≠0:=by
   have T:(((e:ℕ)+1:ℕ):ZMod p)≠0:=by
    rw[Ne,qz]
    intro G
    have:=ἵ (by omega) G
    omega
   exact_mod_cast T
  simp_rw[ϋ] at this
  rw[ ←  Ħ] at this
  exact (𝔬.mp this).resolve_left D
 have C:(Matrix.vandermonde λ i ↦ (u i:ZMod p)).transpose.det≠0:=by
  rw[Matrix.det_transpose,Matrix.det_vandermonde]
  apply 𝕬.mpr
  intro i _
  apply 𝕬.mpr
  intro j W
  exact İ.mpr (λ h ↦ (Υ (Finset.mem_Ioi.mp W)) (B h))
 have K:Matrix.mulVec (Matrix.vandermonde λ i ↦ (u i:ZMod p)).transpose
   (λ i ↦ (w i:ZMod p))=0:=by
  ext e
  simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.vandermonde_apply,
   om]
  exact Y e
 have ñ:=Matrix.eq_zero_of_mulVec_eq_zero C K
 intro i
 have O:=ś ñ i
 simp only[om] at O
 rwa[ῒ] at O
lemma afy (k:ℕ):∑ j:Fin k,(k-1-j.val)=k*(k-1)/2:=by
 rw[md (λ j ↦ k-1-j) k,q4 (λ j ↦ j) k,
  Finset.sum_range_id]
lemma ajj {p:ℕ} (hp:p.Prime) {k:ℕ} (hpk:k<p) (I:Finset ℤ)
  (hI:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b → a=b) (c:Fin k → ℤ):
  ((ï k I).filter λ u ↦ (∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)∧
    ∀ j:Fin k,(p:ℤ)^(j.val+1)∣Ú k k u j-c j).card ≤ 
   k.factorial*p^(k*(k-1)/2):=by
 classical
 have:=Fact.mk hp
 have zc:(0:ℤ)<p:=by exact_mod_cast hp.pos
 set U := (ï k I).filter λ u ↦ (∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)∧
       ∀ j:Fin k,(p:ℤ)^(j.val+1)∣Ú k k u j-c j with hU
 set e:(Fin k → ℤ) → (Fin k → ℤ):=λ u j ↦ 
  ((Ú k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val) with he
 set H:=ϻ λ j:Fin k ↦ Finset.Ico (0:ℤ) ((p:ℤ)^(k-1-j.val))
  with O
 have ae8:U.image e ⊆ H:=by
  intro b hb
  rw[Ŧ] at hb
  obtain ⟨u,_,rfl⟩:=hb
  rw[O,ὲ]
  intro j
  rw[Ἳ]
  have hq:(0:ℤ)<(p:ℤ)^(k-1-j.val):=Ķ zc _
  exact ⟨𝖁 _ hq.ne',oq _ hq⟩
 have Y:H.card=p^(k*(k-1)/2):=by
  rw[O,𝔪]
  simp only[Int.card_Ico,Ϻ]
  rw[ ←  afy, ←  𝖂]
  apply o6 rfl
  intro j _
  rw[ ←  rx,𝖃]
 have yu:∀ b∈U.image e,(U.filter λ u ↦ e u=b).card ≤ k.factorial:=by
  intro b _
  set S:=U.filter λ u ↦ e u=b with hFb
  set r:(Fin k → ℤ) → (Fin k → ZMod p):=λ u i ↦ (u i:ZMod p) with hr
  have azp:∀ u∈S,∀ v∈S,∀ j:Fin k,
    (p:ℤ)^k∣Ú k k v j-Ú k k u j:=by
   intro u D v C j
   rw[hFb,ú] at D C
   have hdu:=(ú.mp D.1).2.2 j
   have hdv:=(ú.mp C.1).2.2 j
   have am5:((Ú k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val)=
     ((Ú k k v j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val):=by
    have h1:=ś D.2 j
    have h2:=ś C.2 j
    simp only[he] at h1 h2
    rw[h1,h2]
   have hd:=Int.ModEq.dvd am5
   have R:(p:ℤ)^k=(p:ℤ)^(j.val+1)*(p:ℤ)^(k-1-j.val):=by
    rw[ ←  Ὁ]; congr 1; omega
   rw[R]
   have e1:=nr hdu
   have e2:=nr hdv
   have:Ú k k v j-Ú k k u j=(p:ℤ)^(j.val+1)*
     ((Ú k k v j-c j)/(p:ℤ)^(j.val+1)-
      (Ú k k u j-c j)/(p:ℤ)^(j.val+1)):=by
    rw[mul_sub,e1,e2]; ring
   rw[this]
   exact mul_dvd_mul_left _ hd
  have V:ᾪ r S:=by
   intro u D v C a3g
   have B:u∈U:=(ú.mp D).1
   have aat:∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j:=
    (ú.mp B).2.1
   have X:∀ i,(p:ℤ)∣v i-u i:=by
    intro i
    have:=ś a3g i
    simp only[hr] at this
    rw[ ←  ῒ]
    push_cast
    rw[this,Α]
   have a3h:∀ m:ℕ,1 ≤ m → m ≤ k → ∀ i,(p:ℤ)^m∣v i-u i:=by
    intro m hm1
    induction m,hm1 using Nat.le_induction with
    | base=>intro _; simpa using X
    | succ m hm ih=>
     intro Q
     have ih':=ih (by omega)
     set w:Fin k → ℤ:=λ i ↦ (v i-u i)/(p:ℤ)^m with hw
     have L:∀ i,v i=u i+(p:ℤ)^m*w i:=by
      intro i
      simp only[hw]
      rw[nr (ih' i)]; ring
     have hσ:∀ j:ℕ,0<j → j ≤ k → 
       (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j:=by
      intro j J K
      have h:=azp u D v C ⟨j-1,by omega⟩
      simp only[Ú] at h
      rw[show j-1+1=j by omega] at h
      simp_rw[ ←  L]
      exact dvd_trans (pow_dvd_pow _ Q) h
     have T:=ali hp hpk (by omega) aat hσ
     intro i
     rw[L i,𝕾,Ὓ]
     exact mul_dvd_mul_left _ (T i)
   funext i
   rcases ό k with G | G
   ·subst G; exact Fin.elim0 i
   have R:=a3h k G ì i
   have W:u i∈I:=ὲ.mp (ú.mp B).1 i
   have hvU:v∈U:=(ú.mp C).1
   have hvi:v i∈I:=ὲ.mp (ú.mp hvU).1 i
   exact (hI _ hvi _ W R).symm
  rw[ ←  qo V]
  set c':ℕ → ZMod p:=λ j ↦ if h:j-1<k then (c ⟨j-1,h⟩:ZMod p) else 0 with hc'
  apply v3 (F:=ZMod p) _ _ c'
  ·intro v C j J K
   rw[Ŧ] at C
   obtain ⟨u,D,rfl⟩:=C
   have B:u∈U:=(ú.mp D).1
   have hd:=(ú.mp B).2.2 ⟨j-1,by omega⟩
   have A:(p:ℤ)∣Ú k k u ⟨j-1,by omega⟩-c ⟨j-1,by omega⟩:=
    dvd_trans (dvd_pow_self _ (by omega)) hd
   rw[ ←  ῒ,Int.cast_sub,ῃ] at A
   simp only[Ú] at A
   rw[show j-1+1=j by omega] at A
   push_cast at A
   simp only[hr,hc',dif_pos (show j-1<k by omega)]
   exact A
  ·intro j J K
   rw[Ne,qz]
   intro aq8
   have:=ἵ J aq8
   omega
 calc U.card ≤ k.factorial*(U.image e).card:=ᾭ U _ yu
  _ ≤ k.factorial*H.card:=Ὕ _ (Ž ae8)
  _=k.factorial*p^(k*(k-1)/2):=by rw[Y]
lemma ῷ {s:ℕ} (x:Fin s → ℤ) (c:ℤ) (j:ℕ):
  ∑ i,(x i+c)^j=∑ l∈Ó (j+1),(∑ i,x i^l)*c^(j-l)*(j.choose l):=by
 simp_rw[add_pow,Ἱ]
 rw[ϱ]
lemma aiv {s k:ℕ} {x y:Fin s → ℤ}
  (h:∀ l:ℕ,0<l → l ≤ k → ∑ i,x i^l=∑ i,y i^l) (c:ℤ):
  ∀ j:ℕ,j ≤ k → ∑ i,(x i+c)^j=∑ i,(y i+c)^j:=by
 intro j u
 rw[ῷ,ῷ]
 apply û rfl
 intro l q
 rw[ŏ] at q
 rcases ό l with rfl | d
 ·simp
 ·rw[h l d (by omega)]
lemma zi {k s:ℕ} (x y:Fin s → ℤ) (c:ℤ):
  Ú k s (λ i ↦ x i+c)=Ú k s (λ i ↦ y i+c)↔Ú k s x=Ú k s y:=by
 have d:∀ (x y:Fin s → ℤ) (c:ℤ),Ú k s x=Ú k s y → 
   Ú k s (λ i ↦ x i+c)=Ú k s (λ i ↦ y i+c):=by
  intro x y c D
  funext j
  have h:∀ l:ℕ,0<l → l ≤ k → ∑ i,x i^l=∑ i,y i^l:=by
   intro l B q
   have:=ś D ⟨l-1,by omega⟩
   simp only[Ú] at this
   rwa[show l-1+1=l by omega] at this
  exact aiv h c (j.val+1) j.isLt
 constructor
 ·intro A
  have:=d _ _ (-c) A
  simpa using this
 ·exact d x y c
section Fourier
open Complex
def Ŋ (k:ℕ) (x:ℤ):Fin k → ℤ:=λ j ↦ x^(j.val+1)
lemma 𝔡 (k s:ℕ) (x:Fin s → ℤ):Ú k s x=∑ i,Ŋ k (x i):=by
 funext j
 simp[Ú,Ŋ,pz]
noncomputable def ŋ (M:ℕ) {k:ℕ} (a:Fin k → ℕ) (n:Fin k → ℤ):ℂ:=
 ϙ (2*Ē*I*(((∑ j,(a j:ℤ)*n j:ℤ):ℂ)/M))
lemma ὒ (M:ℕ) {k:ℕ} (a:Fin k → ℕ) (n j:Fin k → ℤ):
  ŋ M a (n+j)=ŋ M a n*ŋ M a j:=by
 unfold ŋ
 rw[ ←  ῐ]
 congr 1
 simp only[𝕭,Ᾱ,ἁ]
 push_cast
 ring
lemma auc (M:ℕ) {k:ℕ} (a:Fin k → ℕ):ŋ M a 0=1:=by
 simp[ŋ]
lemma au8 (M:ℕ) {k:ℕ} (a:Fin k → ℕ) (n:Fin k → ℤ):
  ŋ M a (-n)=(Ø ℂ) (ŋ M a n):=by
 unfold ŋ
 rw[ ←  m2]
 congr 1
 simp only[ru,mul_neg,𝖈,ὶ,map_div₀,map_natCast,
  map_intCast,lr,n1,map_ofNat]
 push_cast
 ring
lemma au9 (M:ℕ) {k:ℕ} (a:Fin k → ℕ) {ι:Type*} (t:Finset ι) (v:ι → Fin k → ℤ):
  ŋ M a (∑ i∈t,v i)=∏ i∈t,ŋ M a (v i):=by
 classical
 refine n7 t ?_ ?_
 ·simp[auc]
 ·intro i t d g
  rw[έ d,os d,ὒ,g]
lemma alj (M:ℕ) (N:0<M) (m:ℤ):
  ∑ b∈Ó M,ϙ (2*Ē*I*((((b:ℤ)*m:ℤ):ℂ)/M))=
   if (M:ℤ)∣m then (M:ℂ) else 0:=by
 have A:(M:ℂ)≠0:=by exact_mod_cast N.ne'
 obtain ⟨z,ñ⟩:∃ z,z=ϙ (2*Ē*I*((m:ℂ)/M)):=⟨_,rfl⟩
 have B:∀ b:ℕ,ϙ (2*Ē*I*((((b:ℤ)*m:ℤ):ℂ)/M))=z^b:=by
  intro b
  rw[ñ, ←  n9]
  congr 1
  push_cast
  ring
 simp_rw[B]
 have E:(2*Ē*I:ℂ)≠0:=by simp[qd,Complex.I_ne_zero]
 split_ifs with G
 ·obtain ⟨t,rfl⟩:=G
  have:z=1:=by
   rw[ñ,ke]
   refine ⟨t, ?_⟩
   push_cast
   rw[ῢ _ A]
   ring
  simp[this]
 ·have J:z≠1:=by
   intro H
   rw[ñ,ke] at H
   obtain ⟨t,O⟩:=H
   apply G
   refine ⟨t, ?_⟩
   have K:(2*Ē*I)*((m:ℂ)/M)=(2*Ē*I)*t:=by rw[O]; ring
   have F:=mul_left_cancel₀ E K
   rw[𝔣 A] at F
   have L:((m:ℤ):ℂ)=(((M:ℤ)*t:ℤ):ℂ):=by rw[F]; push_cast; ring
   exact_mod_cast L
  have D:z^M=1:=by
   rw[ñ, ←  n9,ke]
   refine ⟨m, ?_⟩
   rw[Ŵ,ϋ,qc _ A]
   ring
  rw[geom_sum_eq J,D,Α,zero_div]
lemma aud (M:ℕ) (A:0<M) {k:ℕ} (n:Fin k → ℤ):
  ∑ a∈ϻ (λ _:Fin k ↦ Ó M),ŋ M a n=
   if ∀ j,(M:ℤ)∣n j then (M:ℂ)^k else 0:=by
 have q:∀ a:Fin k → ℕ,ŋ M a n=
   ∏ j,ϙ (2*Ē*I*(((((a j:ℕ):ℤ)*n j:ℤ):ℂ)/M)):=by
  intro a
  unfold ŋ
  rw[ ←  Complex.exp_sum]
  congr 1
  push_cast
  rw[ϸ,Ħ]
 simp_rw[q]
 rw[ ←  Ῠ (λ _:Fin k ↦ Ó M)
  (λ j b ↦ ϙ (2*Ē*I*(((((b:ℕ):ℤ)*n j:ℤ):ℂ)/M)))]
 simp_rw[alj M A]
 rw[Fintype.prod_ite_zero]
 split_ifs <;> simp
def ů {β:Type*} (k s:ℕ) (U:Finset β) (g:β → Fin k → ℤ) (B:Finset ℤ):ℕ:=
 (((U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B)).filter λ q ↦ 
  g q.1.1+Ú k s q.2.1=g q.1.2+Ú k s q.2.2).card
noncomputable def Ὃ (M:ℕ) {k:ℕ} {β:Type*} (U:Finset β) (g:β → Fin k → ℤ)
  (a:Fin k → ℕ):ℂ:=
 ∑ u∈U,ŋ M a (g u)
noncomputable def š (M k:ℕ) (B:Finset ℤ) (a:Fin k → ℕ):ℂ:=∑ x∈B,ŋ M a (Ŋ k x)
lemma am6 (M k s:ℕ) (B:Finset ℤ) (a:Fin k → ℕ):
  ∑ x∈ï s B,ŋ M a (Ú k s x)=š M k B a^s:=by
 simp_rw[𝔡,au9]
 rw[š, ←  Fin.prod_const,Ῠ]
lemma zs {α:Type*} (t:Finset α) (f:α → ℂ):
  ∑ q∈t ×ˢ t,f q.1*(Ø ℂ) (f q.2)=
   (∑ x∈t,f x)*(Ø ℂ) (∑ x∈t,f x):=by
 rw[ἦ,Ἔ,ὕ]
lemma ahe (M:ℕ) (E:0<M) {β:Type*} (k s:ℕ) (U:Finset β)
  (g:β → Fin k → ℤ) (B:Finset ℤ)
  (G:∀ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),∀ j,
   |(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j|<M):
  (ů k s U g B:ℂ)*(M:ℂ)^k=
   ∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    Ὃ M U g a*(Ø ℂ) (Ὃ M U g a)*
     (š M k B a^s*(Ø ℂ) (š M k B a^s)):=by
 classical
 have J:(ů k s U g B:ℂ)*(M:ℂ)^k=
   ∑ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    ŋ M a (g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)):=by
  rw[ů,ῌ]
  push_cast
  rw[Ἱ]
  apply û rfl
  intro q H
  rw[aud M E]
  have A:(∀ j,(M:ℤ)∣(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j)↔
    g q.1.1+Ú k s q.2.1=g q.1.2+Ú k s q.2.2:=by
   constructor
   ·intro h
    rw[ ←  ῃ]
    funext j
    exact qx (h j) (G q H j)
   ·intro h j
    rw[h,Α]
    exact dvd_zero _
  by_cases h:g q.1.1+Ú k s q.2.1=g q.1.2+Ú k s q.2.2
  ·rw[ô h,ô (A.mpr h),Œ]
  ·rw[ã h,ã (mt A.mp h),þ]
 rw[J,ϱ]
 apply û rfl
 intro a _
 have C:∀ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),
   ŋ M a (g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2))=
    (ŋ M a (g q.1.1)*(Ø ℂ) (ŋ M a (g q.1.2)))*
     (ŋ M a (Ú k s q.2.1)*(Ø ℂ) (ŋ M a (Ú k s q.2.2))):=by
  intro q _
  rw[ro,ὒ,ὒ,au8,ὒ,ὶ]
  ring
 rw[û rfl C,ἦ]
 simp only[]
 rw[ ←  ὕ,
  zs U (λ u ↦ ŋ M a (g u)),
  zs (ï s B) (λ x ↦ ŋ M a (Ú k s x)),am6,Ὃ]
lemma yq (M:ℕ) (d:0<M) {β:Type*} (k s:ℕ) (U:Finset β)
  (g:β → Fin k → ℤ) (B:Finset ℤ)
  (z:∀ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),∀ j,
   |(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j|<M):
  (ů k s U g B:ℝ)*(M:ℝ)^k=
   ∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    ‖Ὃ M U g a‖^2*‖š M k B a‖^(2*s):=by
 have h:=ahe M d k s U g B z
 simp_rw[ῦ,ἲ] at h
 apply Complex.ofReal_injective
 push_cast
 rw[h]
 apply û rfl
 intro a _
 push_cast
 ring
lemma ajk {β:Type*} (k s:ℕ) (hs:1 ≤ s) (U:Finset β) (g:β → Fin k → ℤ)
  (B:Finset ℤ) (p:ℕ) (hp:0<p) (z:ℤ → ℕ) (S:∀ x∈B,z x<p):
  ů k s U g B ≤ p^(2*s-1)*∑ r∈Ó p,ů k s U g (B.filter λ x ↦ z x=r):=by
 classical
 obtain ⟨M,J⟩:∃ M:ℕ,M=(∑ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),
   ∑ j,((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs)+1:=⟨_,rfl⟩
 have P:0<M:=by rw[J]; exact Nat.succ_pos _
 have C:∀ V ⊆ B,∀ q∈(U ×ˢ U) ×ˢ (ï s V ×ˢ ï s V),∀ j,
   |(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j|<M:=by
  intro V D q E j
  have G:q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B):=by
   simp only[Ň,ὲ] at E ⊢
   exact ⟨E.1,λ i ↦ D (E.2.1 i),λ i ↦ D (E.2.2 i)⟩
  have h1:((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs ≤ 
    ∑ j,((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs:=
   𝖆
    (f:=λ j ↦ ((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs)
    (λ _ _ ↦ ῑ _) (𝔭 j)
  have h2:=𝖆
   (f:=λ q:(β × β) × ((Fin s → ℤ) × (Fin s → ℤ)) ↦ 
    ∑ j,((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs)
   (λ _ _ ↦ ῑ _) G
  try simp only at h2
  rw[Int.abs_eq_natAbs]
  have:((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs<M:=by omega
  exact_mod_cast this
 have O:=yq M P k s U g B (C B (subset_refl _))
 have L:∀ r∈Ó p,(ů k s U g (B.filter λ x ↦ z x=r):ℝ)*(M:ℝ)^k=
   ∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    ‖Ὃ M U g a‖^2*‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s):=
  λ r _ ↦ yq M P k s U g _ (C _ (r7 _ _))
 have x6:(0:ℝ)<(p:ℝ)^(2*s-1):=Ķ (by exact_mod_cast hp) _
 have X:∀ a:Fin k → ℕ,‖š M k B a‖^(2*s) ≤ 
   (p:ℝ)^(2*s-1)*∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s):=by
  intro a
  have Z:š M k B a=∑ r∈Ó p,š M k (B.filter λ x ↦ z x=r) a:=by
   unfold š
   exact (ὢ (g:=z)
    (λ x hx ↦ ŏ.mpr (S x hx)) _).symm
  have R:‖š M k B a‖ ≤ ∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖:=by
   rw[Z]; exact ŀ _ _
  have W:=q9 (s:=Ó p)
   (f:=λ r ↦ ‖š M k (B.filter λ x ↦ z x=r) a‖) (λ _ _ ↦ ċ _) (2*s-1)
  rw[Ἥ,show 2*s-1+1=2*s by omega,
   ĕ x6] at W
  calc ‖š M k B a‖^(2*s)
     ≤  (∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖)^(2*s):=
        Ĉ (ċ _) R _
   _ ≤ _:=by linarith[W]
 have H:(0:ℝ)<(M:ℝ)^k:=Ķ (by exact_mod_cast P) _
 have K:(ů k s U g B:ℝ)*(M:ℝ)^k ≤ 
   ((p^(2*s-1)*∑ r∈Ó p,ů k s U g (B.filter λ x ↦ z x=r):ℕ):ℝ)*
    (M:ℝ)^k:=by
  rw[O]
  calc ∑ a∈ϻ (λ _:Fin k ↦ Ó M),‖Ὃ M U g a‖^2*‖š M k B a‖^(2*s)
    ≤ ∑ a∈ϻ (λ _:Fin k ↦ Ó M),‖Ὃ M U g a‖^2*
        ((p:ℝ)^(2*s-1)*
         ∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s)):=
        đ (λ a _ ↦ î (X a) (by positivity))
   _ = ∑ a∈ϻ (λ _:Fin k ↦ Ó M),∑ r∈Ó p,(p:ℝ)^(2*s-1)*
         (‖Ὃ M U g a‖^2*‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s)):=by
       apply û rfl
       intro a _
       rw[Ħ,Ħ]
       apply û rfl
       intro r _
       ring
   _ = ∑ r∈Ó p,(p:ℝ)^(2*s-1)*∑ a∈ϻ (λ _:Fin k ↦ Ó M),
         ‖Ὃ M U g a‖^2*‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s):=by
       rw[ϱ]
       apply û rfl
       intro r _
       rw[Ħ]
   _ = ∑ r∈Ó p,(p:ℝ)^(2*s-1)*
         ((ů k s U g (B.filter λ x ↦ z x=r):ℝ)*(M:ℝ)^k):=by
       apply û rfl
       intro r Y
       rw[L r Y]
   _ = ((p^(2*s-1)*∑ r∈Ó p,ů k s U g (B.filter λ x ↦ z x=r):ℕ):ℝ)*
         (M:ℝ)^k:=by
       push_cast
       rw[Ħ,Ἱ]
       apply û rfl
       intro r _
       ring
 have:=le_of_mul_le_mul_right K H
 exact_mod_cast this
end Fourier
lemma Ĩ {s:ℕ} {A:Finset ℤ} {x:Fin s → ℤ}:x∈ï s A↔∀ i,x i∈A:=
 ὲ
lemma 𝓺 {s:ℕ} {A B:Finset ℤ} (h:A ⊆ B):ï s A ⊆ ï s B:=
 λ _ b ↦ Ĩ.mpr λ i ↦ h (Ĩ.mp b i)
lemma avc (k s:ℕ) {A B:Finset ℤ} (h:A ⊆ B):J k s A ≤ J k s B:=by
 unfold J
 apply Ž
 apply Finset.filter_subset_filter
 exact Finset.product_subset_product (𝓺 h) (𝓺 h)
lemma aue (k s:ℕ) (A:Finset ℤ) (c:ℤ):J k s (A.image (·+c))=J k s A:=by
 classical
 unfold J
 symm
 apply Finset.card_bij (λ C _ ↦ ((λ i ↦ C.1 i+c),(λ i ↦ C.2 i+c)))
 ·intro C q
  rw[ú,Ň] at q ⊢
  refine ⟨⟨Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp q.1.1 i),
   Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp q.1.2 i)⟩, ?_⟩
  exact (zi _ _ c).mpr q.2
 ·intro a _ b _ B
  simp only[ὰ] at B
  ext i
  ·have:=ś B.1 i; simpa using this
  ·have:=ś B.2 i; simpa using this
 ·intro C q
  rw[ú,Ň] at q
  have D:∀ z∈ï s (A.image (·+c)),∀ i,z i-c∈A:=by
   intro z ñ i
   obtain ⟨a,E,h⟩:=Ŧ.mp (Ĩ.mp ñ i)
   rw[ ←  h]; simpa using E
  refine ⟨((λ i ↦ C.1 i-c),(λ i ↦ C.2 i-c)), ?_, ?_⟩
  ·rw[ú,Ň]
   refine ⟨⟨Ĩ.mpr (D _ q.1.1),Ĩ.mpr (D _ q.1.2)⟩, ?_⟩
   rw[ ←  zi _ _ c]
   simpa using q.2
  ·ext i <;> simp
lemma alk (k s:ℕ) (a Q:ℤ):J k s (Icc a (a+Q-1))=J k s (Icc 1 Q):=by
 rw[show Icc a (a+Q-1)=(Icc (1:ℤ) Q).image (·+(a-1)) by
  rw[Finset.image_add_right_Icc]; congr 1 <;> ring,aue]
lemma adk (k s:ℕ) {B:Finset ℤ} {a Q:ℤ} (h:B ⊆ Icc a (a+Q-1)):
  J k s B ≤ J k s (Icc 1 Q):=
 (avc k s h).trans (alk k s a Q).le
lemma aiw (k:ℕ) {n:ℕ} (x:Fin n → ℤ) (π:Ἒ (Fin n)):
  Ú k n (x∘π)=Ú k n x:=by
 funext j
 simp only[Ú,Ᾰ]
 exact Equiv.sum_comp π (λ i ↦ x i^(j.val+1))
lemma adl {k s:ℕ} (ι:Fin k → Fin (k+s)) (hι:𝔤 ι):
  ∃ π:Ἒ (Fin (k+s)),∀ j:Fin k,π (Ἓ s j)=ι j:=by
 classical
 let z:{x:Fin (k+s) // x.val<k} ≃ Fin k:=
  {toFun:=λ x ↦ ⟨x.1.val,x.2⟩
   invFun:=λ j ↦ ⟨Ἓ s j,by simp⟩
   left_inv:=by intro x; ext; simp
   right_inv:=by intro j; ext; simp }
 let A:Fin k ≃ {x:Fin (k+s) // x∈Set.range ι}:=Equiv.ofInjective ι hι
 let e:=z.trans A
 refine ⟨e.extendSubtype,λ j ↦ ?_⟩
 rw[Equiv.extendSubtype_apply_of_mem e _ (by simp)]
 simp[e,z,A]
def Ὅ (p k s:ℕ) (x:Fin (k+s) → ℤ):Prop:=
 ∀ i j:Fin k,i≠j → ¬ (p:ℤ)∣x (Ἓ s i)-x (Ἓ s j)
lemma xx {p k s:ℕ} (x:Fin (k+s) → ℤ)
  (h:k ≤ (univ.image λ i ↦ x i % p).card):
  ∃ π:Ἒ (Fin (k+s)),Ὅ p k s (x∘π):=by
 classical
 obtain ⟨R,K,H⟩:=Finset.exists_subset_card_eq h
 let eR:Fin k ≃ R:=(R.equivFin.trans (finCongr H)).symm
 have G:∀ j:Fin k,∃ i,x i % p=(eR j:ℤ):=by
  intro j
  have:=K (eR j).2
  rw[Ŧ] at this
  obtain ⟨i,_,L⟩:=this
  exact ⟨i,L⟩
 choose ι hι using G
 have D:𝔤 ι:=by
  intro a b A
  have:(eR a:ℤ)=eR b:=by rw[ ←  hι a, ←  hι b,A]
  exact eR.injective (Subtype.ext this)
 obtain ⟨π,hπ⟩:=adl ι D
 refine ⟨π,λ a b A J ↦ A ?_⟩
 simp only[Ᾰ,hπ] at J
 have B:x (ι a) % p=x (ι b) % p:=by
  have:=(Int.modEq_iff_dvd.mpr J)
  exact this.symm
 rw[hι a,hι b] at B
 exact eR.injective (Subtype.ext B)
lemma aix (P p:ℕ) (D:0<p) (r:ℤ):
  ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card ≤ P/p+1:=by
 have C:(0:ℤ)<p:=by exact_mod_cast D
 have A:∀ a∈(Icc (1:ℤ) P).filter (λ a:ℤ ↦ a % (p:ℤ)=r),a/p∈Icc (0:ℤ) ((P/p:ℕ)):=by
  intro a k
  rw[ú,ē] at k
  rw[ē]
  refine ⟨Int.ediv_nonneg (by linarith) C.le, ?_⟩
  push_cast
  exact Int.ediv_le_ediv C k.1.2
 have z:ᾪ (λ a:ℤ ↦ a/p) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r):=by
  intro a k b B q
  rw[ŉ,ú] at k B
  have E:=nf a p
  have F:=nf b p
  simp only at q
  rw[q,k.2] at E
  rw[B.2] at F
  linarith
 calc ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card
    ≤  (Icc (0:ℤ) ((P/p:ℕ))).card:=Ἕ _ A z
  _ = P/p+1:=by
      rw[ᾴ,Ϻ, ←  ry, ←  Nat.cast_add,𝖃]
noncomputable def ἑ (p k s P:ℕ):Finset (Fin (k+s) → ℤ):=
 (ï (k+s) (Icc 1 P)).filter λ x ↦ (univ.image λ i ↦ x i % p).card<k
lemma ahg (p k s P:ℕ) (L:0<p) (Q:1 ≤ k) (J:k-1 ≤ p):
  (ἑ p k s P).card ≤ p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
 classical
 have O:ἑ p k s P ⊆ ((Ico (0:ℤ) p).powersetCard (k-1)).biUnion
   (λ R ↦ ï (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R)):=by
  intro x G
  rw[ἑ,ú] at G
  have D:(univ.image λ i ↦ x i % p) ⊆ Ico (0:ℤ) p:=by
   intro r A
   rw[Ŧ] at A
   obtain ⟨i,_,rfl⟩:=A
   rw[Ἳ]
   have M:(0:ℤ)<p:=by exact_mod_cast L
   exact ⟨𝖁 _ M.ne',oq _ M⟩
  obtain ⟨R,H,B,E⟩:=Finset.exists_subsuperset_card_eq (n:=k-1) D (by have:=G.2; omega)
   (by simpa using J)
  rw[𝕽]
  refine ⟨R,rk.mpr ⟨B,E⟩,Ĩ.mpr λ i ↦ ?_⟩
  rw[ú]
  exact ⟨Ĩ.mp G.1 i,H (ὃ _ (𝔭 i))⟩
 refine (Ž O).trans ((𝔥).trans ?_)
 have z:∀ R∈(Ico (0:ℤ) p).powersetCard (k-1),
   (ï (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R)).card ≤ 
    ((k-1)*(P/p+1))^(k+s):=by
  intro R z
  rw[rk] at z
  rw[𝔪,𝕴,ύ,ᾩ]
  apply ἧ
  calc ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R).card
    = (R.biUnion λ r ↦ (Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card:=by
        congr 1
        ext a
        simp only[ú,𝕽]
        constructor
        ·rintro ⟨K,N⟩; exact ⟨_,N,K,rfl⟩
        ·rintro ⟨r,A,K,rfl⟩; exact ⟨K,A⟩
   _ ≤ ∑ r∈R,((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card:=𝔥
   _ ≤ ∑ _r∈R,(P/p+1):=đ λ r _ ↦ aix P p L r
   _=(k-1)*(P/p+1):=by rw[ķ,z.2,ύ]
 calc ∑ R∈(Ico (0:ℤ) p).powersetCard (k-1),
       (ï (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R)).card
    ≤  ∑ _R∈(Ico (0:ℤ) p).powersetCard (k-1),((k-1)*(P/p+1))^(k+s):=
       đ z
  _ = p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
      rw[ķ,Finset.card_powersetCard,ύ]
      simp
lemma 𝓫 (k a b:ℕ) (u:Fin a → ℤ) (x:Fin b → ℤ):
  Ú k (a+b) (Fin.append u x)=Ú k a u+Ú k b x:=by
 funext j
 simp[Ú,Fin.sum_univ_add]
lemma yv (k s P:ℕ) (c:Fin k → ℤ):
  ((ï (k+s) (Icc 1 P)).filter λ y ↦ Ú k (k+s) y=c).card ≤ k.factorial*P^s:=by
 classical
 set Y:=(ï (k+s) (Icc 1 P)).filter λ y ↦ Ú k (k+s) y=c with U
 have H:Y.image (λ y ↦ λ i:Fin s ↦ y (Ἐ k i)) ⊆ ï s (Icc 1 P):=by
  intro z ñ
  rw[Ŧ] at ñ
  obtain ⟨y,A,rfl⟩:=ñ
  exact Ĩ.mpr λ i ↦ Ĩ.mp (ú.mp A).1 _
 have R:∀ z∈Y.image (λ y ↦ λ i:Fin s ↦ y (Ἐ k i)),
   (Y.filter λ y ↦ (λ i:Fin s ↦ y (Ἐ k i))=z).card ≤ k.factorial:=by
  intro z _
  set M:=Y.filter λ y ↦ (λ i:Fin s ↦ y (Ἐ k i))=z with D
  have E:ᾪ (λ y:Fin (k+s) → ℤ ↦ λ i:Fin k ↦ ((y (Ἓ s i):ℤ):ℚ))
    M:=by
   intro y A L G J
   rw[ŉ,D,ú] at A G
   have O:∀ i:Fin k,y (Ἓ s i)=L (Ἓ s i):=by
    intro i
    have:=ś J i
    simp only at this
    exact_mod_cast this
   have Q:∀ i:Fin s,y (Ἐ k i)=L (Ἐ k i):=by
    intro i
    have:=ś (A.2.trans G.2.symm) i
    exact this
   funext i
   refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i
   ·exact O i
   ·exact Q i
  rw[ ←  qo E]
  apply v3 (F:=ℚ) (λ j C _ ↦ by exact_mod_cast C.ne')
   _ (λ j ↦ ((if h:j-1<k then c ⟨j-1,h⟩ else 0:ℤ):ℚ)-
    ∑ i:Fin s,((z i:ℤ):ℚ)^j)
  intro v K j S T
  rw[Ŧ] at K
  obtain ⟨y,A,rfl⟩:=K
  rw[D,ú] at A
  have B:=(ú.mp A.1).2
  have N:Ú k (k+s) y=Ú k k (λ i ↦ y (Ἓ s i))+
    Ú k s (λ i ↦ y (Ἐ k i)):=by
   rw[ ←  𝓫]
   congr 1
   funext i
   refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i <;> simp
  rw[N,A.2] at B
  have C:=ś B ⟨j-1,by omega⟩
  simp only[Ú,𝕭] at C
  rw[show j-1+1=j by omega] at C
  rw[dif_pos (show j-1<k by omega), ←  C]
  push_cast
  ring
 calc Y.card ≤ k.factorial*(Y.image (λ y ↦ λ i:Fin s ↦ y (Ἐ k i))).card:=
       ᾭ Y _ R
  _ ≤ k.factorial*(ï s (Icc 1 P)).card:=Ὕ _ (Ž H)
  _ = k.factorial*P^s:=by
      rw[𝔪,𝕴,ύ,ᾩ]
      simp
lemma 𝓕 (k s:ℕ) (y:Fin (k+s) → ℤ):
  Ú k (k+s) y=Ú k k (λ i ↦ y (Ἓ s i))+
   Ú k s (λ i ↦ y (Ἐ k i)):=by
 funext j
 simp[Ú,Fin.sum_univ_add]
lemma am8 (k a b:ℕ) (u v:Fin a → ℤ) (x y:Fin b → ℤ) (c:ℤ):
  Ú k a u+Ú k b x=Ú k a v+Ú k b y↔
   Ú k a (λ i ↦ u i+c)+Ú k b (λ i ↦ x i+c)=
    Ú k a (λ i ↦ v i+c)+Ú k b (λ i ↦ y i+c):=by
 rw[ ←  𝓫, ←  𝓫, ←  𝓫, ←  𝓫]
 have e:∀ (w:Fin a → ℤ) (z:Fin b → ℤ),
   Fin.append (λ i ↦ w i+c) (λ i ↦ z i+c)=λ i ↦ Fin.append w z i+c:=by
  intro w z
  funext i
  refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i <;> simp
 rw[e,e]
 exact (zi _ _ c).symm
lemma ῼ (k s:ℕ) (q:ℤ) (z:Fin s → ℤ) (j:Fin k):
  Ú k s (λ i ↦ q*z i) j=q^(j.val+1)*Ú k s z j:=by
 simp[Ú,ŝ,Ħ]
lemma alm {k s P p:ℕ} (hp:0<p) (r:ℤ) (B:Finset ℤ)
  (W:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r) (u v:Fin k → ℤ):
  ((ï s B ×ˢ ï s B).filter λ A ↦ Ú k k u+Ú k s A.1=Ú k k v+Ú k s A.2).card ≤ 
   if (∀ j:Fin k,(p:ℤ)^(j.val+1)∣
       Ú k k (λ i ↦ u i-r) j-Ú k k (λ i ↦ v i-r) j)
   then J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) else 0:=by
 classical
 have T:(0:ℤ)<p:=by exact_mod_cast hp
 have D:∀ x∈B,x=(p:ℤ)*(x/p)+r:=by
  intro x K
  have:=nf x p
  rw[(W x K).2] at this
  linarith
 have H:∀ x∈ï s B,∀ y∈ï s B,
   (Ú k k u+Ú k s x=Ú k k v+Ú k s y↔
    ∀ j : Fin k,(p:ℤ)^(j.val+1)*
        (Ú k s (λ i ↦ x i/p) j-Ú k s (λ i ↦ y i/p) j)=
     Ú k k (λ i ↦ v i-r) j-Ú k k (λ i ↦ u i-r) j):=by
  intro x K y hy
  rw[am8 k k s u v x y (-r)]
  have ex:(λ i ↦ x i+-r)=λ i ↦ (p:ℤ)*(x i/p):=by
   funext i; have:=D (x i) (Ĩ.mp K i); linarith
  have Y:(λ i ↦ y i+-r)=λ i ↦ (p:ℤ)*(y i/p):=by
   funext i; have:=D (y i) (Ĩ.mp hy i); linarith
  have eu:(λ i ↦ u i+-r)=λ i ↦ u i-r:=by funext i; ring
  have ev:(λ i ↦ v i+-r)=λ i ↦ v i-r:=by funext i; ring
  rw[ex,Y,eu,ev]
  constructor
  ·intro h j
   have V:=ś h j
   simp only[𝕭,ῼ] at V
   linarith
  ·intro h
   funext j
   have V:=h j
   simp only[𝕭,ῼ]
   linarith
 split_ifs with O
 ·obtain ⟨m,X⟩:∃ m:Fin k → ℤ,m=λ j ↦ 
    (Ú k k (λ i ↦ v i-r) j-Ú k k (λ i ↦ u i-r) j)/(p:ℤ)^(j.val+1):=
   ⟨_,rfl⟩
  set Z:=B.image (λ x ↦ x/(p:ℤ)) with hZ
  have S:∀ A∈(ï s B ×ˢ ï s B).filter
    (λ A ↦ Ú k k u+Ú k s A.1=Ú k k v+Ú k s A.2),
    (λ A:(Fin s → ℤ) × (Fin s → ℤ) ↦ ((λ i ↦ A.1 i/(p:ℤ)),
     (λ i ↦ A.2 i/(p:ℤ)))) A∈
     (ï s Z ×ˢ ï s Z).filter (λ M ↦ Ú k s M.1-Ú k s M.2=m):=by
   intro A E
   rw[ú,Ň] at E
   rw[ú,Ň]
   refine ⟨⟨Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp E.1.1 i),
    Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp E.1.2 i)⟩, ?_⟩
   have h:=(H _ E.1.1 _ E.1.2).mp E.2
   funext j
   simp only[X,rt]
   rw[ ←  h j,Int.mul_ediv_cancel_left _ (ᾄ _ T.ne')]
  have L:ᾪ (λ A:(Fin s → ℤ) × (Fin s → ℤ) ↦ ((λ i ↦ A.1 i/(p:ℤ)),
    (λ i ↦ A.2 i/(p:ℤ))))
    ((ï s B ×ˢ ï s B).filter
     (λ A ↦ Ú k k u+Ú k s A.1=Ú k k v+Ú k s A.2)):=by
   intro a R b Q G
   rw[ŉ,ú,Ň] at R Q
   simp only[ὰ] at G
   ext i
   ·rw[D _ (Ĩ.mp R.1.1 i),D _ (Ĩ.mp Q.1.1 i),ś G.1 i]
   ·rw[D _ (Ĩ.mp R.1.2 i),D _ (Ĩ.mp Q.1.2 i),ś G.2 i]
  calc _ ≤ ((ï s Z ×ˢ ï s Z).filter λ M ↦ Ú k s M.1-Ú k s M.2=m).card:=
        Ἕ _ S L
   _ ≤ J k s Z:=x5 k s Z m
   _ ≤ J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply adk k s (a:=0)
       intro z ñ
       rw[hZ,Ŧ] at ñ
       obtain ⟨x,K,rfl⟩:=ñ
       have U:=(W x K).1
       rw[ē] at U ⊢
       have h2:x/(p:ℤ) ≤ (P:ℤ)/p:=Int.ediv_le_ediv T U.2
       have h3:((P/p:ℕ):ℤ)=(P:ℤ)/p:=Int.natCast_div P p
       constructor
       ·exact Int.ediv_nonneg (by linarith) T.le
       ·linarith
 ·rw[Nat.le_zero,n8,qn]
  intro A E h
  rw[Ň] at E
  apply O
  intro j
  have:=(H _ E.1 _ E.2).mp h j
  exact ⟨-(Ú k s (λ i ↦ A.1 i/p) j-Ú k s (λ i ↦ A.2 i/p) j),by linarith⟩
noncomputable def ἡ (p k P:ℕ):Finset (Fin k → ℤ):=
 (ï k (Icc 1 P)).filter λ u ↦ ∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j
lemma ὓ (s P:ℕ):(ï s (Icc (1:ℤ) P)).card=P^s:=by
 rw[𝔪,𝕴,ύ,ᾩ]
 simp
lemma aln {k s P p:ℕ} (hp:p.Prime) (R:k<p) (V:P ≤ p^k) (r:ℤ)
  (B:Finset ℤ) (hB:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r):
  ů k s (ἡ p k P) (Ú k k) B ≤ 
   P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
 classical
 set U:=ἡ p k P with Y
 set D:=J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) with hJq
 set A:(Fin k → ℤ) → (Fin k → ℤ) → Prop:=λ u v ↦ ∀ j:Fin k,(p:ℤ)^(j.val+1)∣
     Ú k k (λ i ↦ u i-r) j-Ú k k (λ i ↦ v i-r) j with aso
 have Q:ů k s U (Ú k k) B=∑ z∈U ×ˢ U,
   ((ï s B ×ˢ ï s B).filter λ C ↦ 
    Ú k k z.1+Ú k s C.1=Ú k k z.2+Ú k s C.2).card:=by
  rw[ů,ῌ,ἦ]
  apply û rfl
  intro z _
  rw[ῌ]
 have G:∀ v:Fin k → ℤ,(U.filter λ u ↦ A u v).card ≤ 
   k.factorial*p^(k*(k-1)/2):=by
  intro v
  set I:=(Icc (1:ℤ) P).image (·-r) with Z
  have H:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b → a=b:=by
   intro a ha b hb hd
   rw[Z,Ŧ] at ha hb
   obtain ⟨a',K,rfl⟩:=ha
   obtain ⟨b',W,rfl⟩:=hb
   rw[ē] at K W
   have bdi:(P:ℤ) ≤ (p:ℤ)^k:=by exact_mod_cast V
   have xj:|a'-r-(b'-r)|<(p:ℤ)^k:=by
    rw[Ϙ]; constructor <;> linarith
   have:=qx hd xj
   linarith
  refine ī ?_ (ajj hp R I H (Ú k k (λ i ↦ v i-r)))
  apply Ἕ (λ u ↦ λ i ↦ u i-r)
  ·intro u O
   rw[ŉ,ú] at O
   rw[ŉ]
   have E:=O.1
   rw[Y,ἡ,ú] at E
   rw[ú]
   refine ⟨Ĩ.mpr λ i ↦ ?_,λ i j M ↦ ?_,λ j ↦ O.2 j⟩
   ·rw[Z]; exact ὃ _ (Ĩ.mp E.1 i)
   ·simp only[sub_sub_sub_cancel_right]
    exact E.2 i j M
  ·intro a _ b _ S
   funext i
   have:=ś S i
   simp only at this
   linarith
 have X:∀ z∈U ×ˢ U,((ï s B ×ˢ ï s B).filter λ C ↦ 
   Ú k k z.1+Ú k s C.1=Ú k k z.2+Ú k s C.2).card ≤ 
    if A z.1 z.2 then D else 0:=λ z _ ↦ 
  alm (Nat.Prime.pos hp) r B hB z.1 z.2
 have L:U.card ≤ P^k:=by
  rw[Y,ἡ, ←  ὓ k P]
  exact nh _ _
 rw[Q]
 calc ∑ z∈U ×ˢ U,((ï s B ×ˢ ï s B).filter λ C ↦ 
       Ú k k z.1+Ú k s C.1=Ú k k z.2+Ú k s C.2).card
    ≤  ∑ z∈U ×ˢ U,(if A z.1 z.2 then D else 0):=đ X
  _ = ∑ v∈U,∑ u∈U,(if A u v then D else 0):=by
      rw[ἦ,ϱ]
  _ = ∑ v∈U,(U.filter λ u ↦ A u v).card*D:=by
      apply û rfl
      intro v _
      rw[ ←  ᾛ,ķ,ύ]
  _ ≤ ∑ _v∈U,(k.factorial*p^(k*(k-1)/2))*D:=
      đ λ v _ ↦ ὺ _ (G v)
  _ = U.card*((k.factorial*p^(k*(k-1)/2))*D):=by
      rw[ķ,ύ]
  _ ≤ P^k*((k.factorial*p^(k*(k-1)/2))*D):=ὺ _ L
  _=P^k*(k.factorial*p^(k*(k-1)/2))*D:=by ring
lemma auf (p k s P:ℕ):
    J k (k+s) (Icc 1 P) ≤ ((k+s).factorial)^2*ů k s (ἡ p k P) (Ú k k) (Icc 1 P)+
      2*((ἑ p k s P).card*(k.factorial*P^s)):=by
  classical
  set A:Finset ℤ:=Icc 1 P with hA
  set S:=(ï (k+s) A ×ˢ ï (k+s) A).filter
    (λ z ↦ Ú k (k+s) z.1=Ú k (k+s) z.2) with L
  set D:=ἑ p k s P with M
  have hJ:J k (k+s) A=S.card:=rfl
  rw[hJ, ←  Finset.card_filter_add_card_filter_not
    (λ z:(Fin (k+s) → ℤ) × (Fin (k+s) → ℤ) ↦ z.1∉D∧z.2∉D)]
  set G:=S.filter (λ z ↦ Ὅ p k s z.1∧Ὅ p k s z.2) with hG
  have W:G.card ≤ ů k s (ἡ p k P) (Ú k k) A:=by
    unfold ů
    apply Ἕ
      (λ z ↦ (((λ i ↦ z.1 (Ἓ s i)),(λ i ↦ z.2 (Ἓ s i))),
        ((λ i ↦ z.1 (Ἐ k i)),(λ i ↦ z.2 (Ἐ k i)))))
    · intro z B
      rw[ŉ,hG,ú,L,ú,Ň] at B
      rw[ŉ,ú,Ň,Ň,
        Ň]
      refine ⟨⟨⟨?_, ?_⟩,Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.1 _,
        Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.2 _⟩, ?_⟩
      · rw[ἡ,ú]
        exact ⟨Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.1 _,B.2.1⟩
      · rw[ἡ,ú]
        exact ⟨Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.2 _,B.2.2⟩
      · have h:=B.1.2
        rw[𝓕,𝓕] at h
        exact h
    · intro a _ b _ C
      simp only[ὰ] at C
      ext i
      · refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i
        · exact ś C.1.1 i
        · exact ś C.2.1 i
      · refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i
        · exact ś C.1.2 i
        · exact ś C.2.2 i
  have Z:∀ E:Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)),
      (S.filter λ z ↦ Ὅ p k s (z.1∘E.1)∧Ὅ p k s (z.2∘E.2)).card ≤ 
        G.card:=by
    intro E
    apply Ἕ (λ z ↦ (z.1∘E.1,z.2∘E.2))
    · intro z B
      rw[ŉ,ú,L,ú,Ň] at B
      rw[ŉ,hG,ú,L,ú,Ň]
      refine ⟨⟨⟨Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.1 _,
        Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.2 _⟩, ?_⟩,B.2⟩
      simp only[aiw]
      exact B.1.2
    · intro a _ b _ C
      simp only[ὰ] at C
      ext i
      · have:=ś C.1 (E.1.symm i)
        simpa using this
      · have:=ś C.2 (E.2.symm i)
        simpa using this
  have X:(S.filter λ z ↦ z.1∉D∧z.2∉D).card ≤ ((k+s).factorial)^2*G.card:=by
    have uj:(S.filter λ z ↦ z.1∉D∧z.2∉D) ⊆
        (Finset.univ:Finset (Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)))).biUnion
          (λ E ↦ S.filter λ z ↦ 
            Ὅ p k s (z.1∘E.1)∧Ὅ p k s (z.2∘E.2)):=by
      intro z B
      rw[ú] at B
      have K:=B.1
      rw[L,ú,Ň] at K
      have H:k ≤ (univ.image λ i ↦ z.1 i % p).card:=by
        by_contra v7
        apply B.2.1
        rw[M,ἑ,ú]
        exact ⟨K.1.1,by omega⟩
      have hy:k ≤ (univ.image λ i ↦ z.2 i % p).card:=by
        by_contra v7
        apply B.2.2
        rw[M,ἑ,ú]
        exact ⟨K.1.2,by omega⟩
      obtain ⟨π,hπ⟩:=xx z.1 H
      obtain ⟨π',hπ'⟩:=xx z.2 hy
      rw[𝕽]
      exact ⟨(π,π'),𝔭 _,ú.mpr ⟨B.1,hπ,hπ'⟩⟩
    calc _ ≤ _:=Ž uj
      _ ≤ ∑ E:Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)),
          (S.filter λ z ↦ Ὅ p k s (z.1∘E.1)∧
            Ὅ p k s (z.2∘E.2)).card:=𝔥
      _ ≤ ∑ bca:Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)),G.card:=
          đ λ E _ ↦ Z E
      _ = ((k+s).factorial)^2*G.card:=by
          rw[ķ,ύ,Fintype.card_prod,Fintype.card_perm,
            ᾩ,ύ]
          ring
  have R:(S.filter λ z ↦ z.1∈D).card ≤ D.card*(k.factorial*P^s):=by
    refine (ᾭ (f:=Prod.fst) _ (k.factorial*P^s) ?_).trans ?_
    · intro x _
      calc ((S.filter λ z ↦ z.1∈D).filter λ z ↦ z.1=x).card
           ≤  ((ï (k+s) A).filter λ y ↦ Ú k (k+s) y=Ú k (k+s) x).card:=by
            apply Ἕ Prod.snd
            · intro z B
              rw[ŉ,ú,ú,L,ú,
                Ň] at B
              rw[ŉ,ú]
              exact ⟨B.1.1.1.2,by rw[ ←  B.2]; exact B.1.1.2.symm⟩
            · intro a Q b O C
              rw[ŉ,ú] at Q O
              exact 𝕺 (Q.2.trans O.2.symm) C
        _ ≤ k.factorial*P^s:=yv k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply ὺ
      apply Ž
      intro x H
      rw[Ŧ] at H
      obtain ⟨z,B,rfl⟩:=H
      exact (ú.mp B).2
  have V:(S.filter λ z ↦ z.2∈D).card ≤ D.card*(k.factorial*P^s):=by
    refine (ᾭ (f:=Prod.snd) _ (k.factorial*P^s) ?_).trans ?_
    · intro y _
      calc ((S.filter λ z ↦ z.2∈D).filter λ z ↦ z.2=y).card
           ≤  ((ï (k+s) A).filter λ x ↦ Ú k (k+s) x=Ú k (k+s) y).card:=by
            apply Ἕ Prod.fst
            · intro z B
              rw[ŉ,ú,ú,L,ú,
                Ň] at B
              rw[ŉ,ú]
              exact ⟨B.1.1.1.1,
 by rw [← B.2]; exact B.1.1.2⟩
            · intro a Q b O C
              rw[ŉ,ú] at Q O
              exact 𝕺 C (Q.2.trans O.2.symm)
        _ ≤ k.factorial*P^s:=yv k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply ὺ
      apply Ž
      intro x H
      rw[Ŧ] at H
      obtain ⟨z,B,rfl⟩:=H
      exact (ú.mp B).2
  have Y:(S.filter λ z ↦ ¬(z.1∉D∧z.2∉D)).card ≤ 
      (S.filter λ z ↦ z.1∈D).card+(S.filter λ z ↦ z.2∈D).card:=by
    refine ī (Ž ?_) (r8 _ _)
    intro z B
    simp only[ú,p0] at B ⊢
    tauto
  calc _ ≤ ((k+s).factorial)^2*G.card+
        ((S.filter λ z ↦ z.1∈D).card+(S.filter λ z ↦ z.2∈D).card):=
        qw X Y
    _ ≤ ((k+s).factorial)^2*ů k s (ἡ p k P) (Ú k k) A+
        (D.card*(k.factorial*P^s)+D.card*(k.factorial*P^s)):=
        qw (Ὕ _ W) (qw R V)
    _=_:=by ring
lemma ahi {p k s P:ℕ} (E:p.Prime) (A:k<p) (B:P ≤ p^k) (H:1 ≤ s):
  J k (k+s) (Icc 1 P) ≤ 
   ((k+s).factorial)^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)))))+
   2*((ἑ p k s P).card*(k.factorial*P^s)):=by
 classical
 have G:0<p:=E.pos
 have D:(0:ℤ)<p:=by exact_mod_cast G
 refine (auf p k s P).trans (Nat.add_le_add_right (Ὕ _ ?_) _)
 have C:∀ x∈Icc (1:ℤ) P,(x % p).toNat<p:=by
  intro x _
  have K:=𝖁 x D.ne'
  have L:= oq x D
  omega
 refine (ajk k s H (ἡ p k P) (Ú k k) (Icc 1 P) p G
  (λ x ↦ (x % p).toNat) C).trans (Ὕ _ ?_)
 calc ∑ r∈Ó p,ů k s (ἡ p k P) (Ú k k) ((Icc (1:ℤ) P).filter
       λ x ↦ (x % p).toNat=r)
   ≤ ∑ _r∈Ó p,P^k*(k.factorial*p^(k*(k-1)/2))*
       J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply đ
       intro r _
       apply aln E A B (r:ℤ)
       intro x F
       rw[ú] at F
       refine ⟨F.1, ?_⟩
       have K:=𝖁 x D.ne'
       omega
  _ = p*(P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ))):=by
      rw[ķ,Ἥ,ύ]
lemma ahj {X Q e:ℝ} (f:0<X) (z:X/4 ≤ Q) (q:Q ≤ 2*X):
  Q^e ≤ (4:ℝ)^|e| *X^e:=by
 have k:0<Q:=by linarith[Ἅ f (by norm_num:(0:ℝ)<4)]
 rcases ų 0 e with d | d
 ·rw[ġ d]
  calc Q^e ≤ (2*X)^e:=ϲ k.le q d
   _=2^e *X^e:=Ϝ (by norm_num) f.le
   _ ≤ 4^e *X^e:=by
       apply ą _ (Ἀ f.le _)
       exact ϲ (by norm_num) (by norm_num) d
 ·rw[Ϟ d]
  calc Q^e ≤ (X/4)^e:=
        Ὗ (Ἅ f (by norm_num)) z d.le
   _ = X^e *(4:ℝ)^(-e):=by
       rw[ri f.le (by norm_num),Ἶ (by norm_num),ᾃ]
   _=(4:ℝ)^(-e)*X^e:=by ring
lemma abo (k P:ℕ) (U:1 ≤ k) (T:k^k ≤ P):
  ∃ p:ℕ,p.Prime∧k<p∧P ≤ p^k∧(P:ℝ)^((k:ℝ)⁻¹)<p∧
   (p:ℝ) ≤ 4*(P:ℝ)^((k:ℝ)⁻¹):=by
 classical
 have E:1 ≤ P:=ī (qv _ _ (by omega)) T
 have A:∃ n,P ≤ n^k:=⟨P,Nat.le_self_pow (by omega) P⟩
 have F:P ≤ (ž A)^k:=Nat.find_spec A
 have M:ž A≠0:=by
  intro h; rw[h,zero_pow (by omega)] at F; omega
 have S:k ≤ ž A:=by
  by_contra h
  push Not at h
  have:(ž A)^k<k^k:=Nat.pow_lt_pow_left h (by omega)
  omega
 have L:(ž A-1)^k<P:=by
  have:=Nat.find_min A (show ž A-1< ž A by omega)
  push Not at this
  exact this
 obtain ⟨p,R,D,H⟩:= od (ž A) M
 have C:k≠0:=by omega
 have B:((P:ℝ)^((k:ℝ)⁻¹))^k=P:=ΰ (Ĝ _) C
 have G:0 ≤ (P:ℝ)^((k:ℝ)⁻¹):=Ἀ (Ĝ _) _
 have V:1 ≤ (P:ℝ)^((k:ℝ)⁻¹):=
  Ἠ (by exact_mod_cast E) (by positivity)
 have Q:(P:ℝ)^((k:ℝ)⁻¹) ≤ (ž A:ℝ):=by
  have h:(P:ℝ) ≤ (ž A:ℝ)^k:=by exact_mod_cast F
  rw[ ←  B] at h
  exact le_of_pow_le_pow_left₀ C (Ĝ _) h
 have K:(ž A:ℝ)-1<(P:ℝ)^((k:ℝ)⁻¹):=by
  by_contra h
  push Not at h
  have O:((ž A-1:ℕ):ℝ)=(ž A:ℝ)-1:=by
   rw[ὁ (by omega),ry]
  have J:((P:ℝ)^((k:ℝ)⁻¹))^k ≤ ((ž A-1:ℕ):ℝ)^k:=by
   rw[O]; exact Ĉ G h k
  rw[B] at J
  have:P ≤ (ž A-1)^k:=by exact_mod_cast J
  omega
 refine ⟨p,R,by omega,ī F (ἧ D.le k), ?_, ?_⟩
 ·have:(ž A:ℝ)<p:=by exact_mod_cast D
  linarith
 ·have:(p:ℝ) ≤ 2*(ž A:ℝ):=by exact_mod_cast H
  linarith
lemma aug (k n P:ℕ):(J k n (Icc 1 (P:ℤ)):ℝ) ≤ ((P:ℝ)^n)^2:=by
 have h:J k n (Icc 1 (P:ℤ)) ≤ (P^n)^2:=by
  unfold J
  refine (nh _ _).trans ?_
  rw[ᾫ,ὓ,sq]
 exact_mod_cast h
noncomputable def Ζ (k s:ℕ) (Δ C:ℝ):ℝ:=
 (((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
     |2*((k+s:ℕ):ℝ)-k*(k+1)/2+
      max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)|+
  ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)+
  2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial)
lemma apc {k s:ℕ} {Δ C:ℝ} (hk:2 ≤ k) (hs:1 ≤ s) (x9:0 ≤ C)
  (hC:∀ P:ℕ,1 ≤ P → 
   (J k s (Icc 1 (P:ℤ)):ℝ) ≤ C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+Δ)):
  ∀ P:ℕ,1 ≤ P → (J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ Ζ k s Δ C*(P:ℝ)^
   (2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
 have hkR:(2:ℝ) ≤ k:=by exact_mod_cast hk
 have hk0:(k:ℝ)≠0:=by linarith
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with V
 set e:=2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ' with he
 set H:=2*(s:ℝ)-k*(k+1)/2+Δ with hes
 set A:ℕ:=k^k with bcb
 have avo:(1:ℝ) ≤ A:=by exact_mod_cast qv _ _ (by omega)
 set E:ℕ:=2*s+k*(k-1)/2 with W
 set K0:ℝ:=((A:ℝ)^(k+s))^2*(A:ℝ)^|e| with ya
 set T:ℝ:=((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^E*(C*(4:ℝ)^|H|)
  with hK1
 set K2:ℝ:=2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial) with hK2
 have a3j:0 ≤ K0:=by positivity
 have Y:0 ≤ T:=by positivity
 have avq:0 ≤ K2:=by positivity
 have hsc:Ζ k s Δ C=K0+T+K2:=rfl
 rw[hsc]
 intro P hP
 have B:(1:ℝ) ≤ P:=by exact_mod_cast hP
 have F:(0:ℝ)<P:=by linarith
 have S:0 ≤ (P:ℝ)^e:=Ἀ F.le _
 rcases Ῐ P A with wz | avs
 ·
  have h1:=aug k (k+s) P
  have h2:((P:ℝ)^(k+s))^2 ≤ ((A:ℝ)^(k+s))^2:=by
   have:(P:ℝ) ≤ A:=by exact_mod_cast wz.le
   gcongr
  have h3:1 ≤ (A:ℝ)^|e| *(P:ℝ)^e:=by
   rcases ų 0 e with D | D
   ·exact qm (Ἠ avo (Ŕ _))
     (Ἠ B D)
   ·rw[Ϟ D]
    have:(A:ℝ)^e ≤ (P:ℝ)^e:=
     Ὗ F (by exact_mod_cast wz.le) D.le
    calc (1:ℝ)=(A:ℝ)^(-e)*(A:ℝ)^e:=by
          rw[ ←  œ (by linarith)]; simp
     _ ≤ (A:ℝ)^(-e)*(P:ℝ)^e:=
         î this (Ἀ (by linarith) _)
  have h4:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ K0*(P:ℝ)^e:=by
   calc (J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ ((A:ℝ)^(k+s))^2:=h1.trans h2
    _=((A:ℝ)^(k+s))^2*1:=by ring
    _ ≤ ((A:ℝ)^(k+s))^2*((A:ℝ)^|e| *(P:ℝ)^e):=
        î h3 (by positivity)
    _=K0*(P:ℝ)^e:=by rw[ya]; ring
  linarith[Ģ Y S,Ģ avq S]
 ·
  obtain ⟨p,hp,hkp,hPp,a3k,hp4⟩:=abo k P (by omega) avs
  set θ:=(P:ℝ)^((k:ℝ)⁻¹) with hθ
  have zj:1 ≤ θ:=Ἠ B (by positivity)
  have L:(0:ℝ)<p:=by linarith
  have U:=ahi hp hkp hPp hs
  set Q:ℕ:=P/p+1 with hQ
  have hJQ:J k s (Icc 1 ((P/p:ℕ)+1:ℤ))=J k s (Icc 1 (Q:ℤ)):=by
   rw[hQ]; push_cast; rfl
  rw[hJQ] at U
  set X:=(P:ℝ)^(1-(k:ℝ)⁻¹) with hX
  have O:X=(P:ℝ)/θ:=by
   rw[hX,rg F,Ϸ]
  have bdl:θ ≤ P:=by
   calc θ=(P:ℝ)^((k:ℝ)⁻¹):=rfl
    _ ≤ (P:ℝ)^(1:ℝ):=ĺ B (by
        rw[inv_le_one₀ (by linarith)]; linarith)
    _=P:=Ϸ _
  have hX1:1 ≤ X:=by rw[O,Ĥ (by linarith)]; linarith
  have anc:0<X:=by linarith
  have azs:X/4 ≤ (Q:ℝ):=by
   have h1:(P:ℝ)/p ≤ Q:=by
    rw[hQ,ĕ L]
    have:P<p*(P/p+1):=Nat.lt_mul_div_succ P hp.pos
    push_cast
    have h':((P:ℕ):ℝ)<(p:ℝ)*((P/p:ℕ)+1):=by exact_mod_cast this
    linarith
   have h2:X/4 ≤ (P:ℝ)/p:=by
    rw[O,div_div,ħ (by positivity) L]
    nlinarith
   linarith
  have Z:(Q:ℝ) ≤ 2*X:=by
   have h1:((P/p:ℕ):ℝ) ≤ (P:ℝ)/p:=Nat.cast_div_le
   have h2:(P:ℝ)/p ≤ X:=by
    rw[O]; exact Ş (by linarith) (by linarith) a3k.le
   rw[hQ]; push_cast; linarith
  have hQ1:1 ≤ Q:=by rw[hQ]; exact Nat.le_add_left 1 _
  have G:∀ N:ℕ,(p:ℝ)^N ≤ (4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
   intro N
   calc (p:ℝ)^N ≤ (4*θ)^N:=Ĉ L.le hp4 N
    _=(4:ℝ)^N*θ^N:=ŝ _ _ _
    _ = (4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
        rw[hθ, ←  ϊ ((P:ℝ)^((k:ℝ)⁻¹)) N,
          ←  Ε (Ĝ _)]
        congr 2
        ring
  have hJs:(J k s (Icc 1 (Q:ℤ)):ℝ) ≤ C*((4:ℝ)^|H| *(P:ℝ)^((1-(k:ℝ)⁻¹)*H)):=by
   refine (hC Q hQ1).trans (î ?_ x9)
   rw[Ε F.le, ←  hX]
   exact ahj anc azs Z
  have hkk:((k*(k-1)/2:ℕ):ℝ)=(k:ℝ)*(k-1)/2:=by
   rw[Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num),𝖄,
    ὁ (by omega)]
   push_cast; ring
  have a3l:(E:ℝ)=2*s+(k:ℝ)*(k-1)/2:=by
   rw[W]; push_cast[hkk]; ring
  have azt:(((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ) ≤ 
    T*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
   have hpN:p^(2*s-1)*(p*(P^k*(k.factorial*p^(k*(k-1)/2))*
     J k s (Icc 1 (Q:ℤ))))=p^E*P^k*k.factorial*J k s (Icc 1 (Q:ℤ)):=by
    have h2s:p^(2*s-1)*p=p^(2*s):=by
     rw[ ←  Ὓ]; congr 1; omega
    rw[W,Ὁ, ←  h2s]
    ring
   rw[hpN]
   simp only[𝖄,rx]
   have hPk:(P:ℝ)^k=(P:ℝ)^(k:ℝ):=(ϊ _ _).symm
   have xm:(E:ℝ)/k+k+(1-(k:ℝ)⁻¹)*H=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ:=by
    rw[a3l,hes]; push_cast; field_simp; ring
   calc ((k+s).factorial:ℝ)^2*((p:ℝ)^E*(P:ℝ)^k*k.factorial*
         (J k s (Icc 1 (Q:ℤ)):ℝ))
     ≤ ((k+s).factorial:ℝ)^2*(((4:ℝ)^E*(P:ℝ)^((E:ℝ)/k))*
         (P:ℝ)^(k:ℝ)*k.factorial*
         (C*((4:ℝ)^|H| *(P:ℝ)^((1-(k:ℝ)⁻¹)*H)))):=by
         rw[hPk]
         gcongr
         ·exact G E
    _ = T*((P:ℝ)^((E:ℝ)/k)*(P:ℝ)^(k:ℝ)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*H)):=by rw[hK1]; ring
    _ = T*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
        rw[ ←  œ F, ←  œ F,xm]
  have ahh:((2*((ἑ p k s P).card*(k.factorial*P^s)):ℕ):ℝ) ≤ 
    K2*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
     ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
   have hb:=ahg p k s P hp.pos (by omega) (by omega)
   have hb':((ἑ p k s P).card:ℝ) ≤ (p.choose (k-1):ℝ)*
     (((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s):=by
    rw[hQ] at *
    exact_mod_cast hb
   have hch:(p.choose (k-1):ℝ) ≤ (p:ℝ)^(k-1):=by
    have:=Nat.choose_le_pow_div (α:=ℝ) (k-1) p
    refine this.trans (div_le_self (by positivity) ?_)
    exact_mod_cast Ὺ.mpr (Nat.factorial_ne_zero _)
   have hQX:(((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s) ≤ 
     (((k-1:ℕ):ℝ)*2)^(k+s)*(P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)):=by
    rw[Ε F.le, ←  hX,ϊ, ←  ŝ,ϋ]
    apply Ĉ (by positivity)
    exact î Z (Ĝ _)
   have x1:(((k-1:ℕ):ℝ))=(k:ℝ)-1:=by rw[ὁ (by omega),ry]
   have xm:(((k-1:ℕ):ℝ))/k+(1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)+s=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+((k:ℝ)*(k-1)/2-(s+1)/k):=by
    rw[x1]; push_cast; field_simp; ring
   have hPs:(P:ℝ)^s=(P:ℝ)^(s:ℝ):=(ϊ _ _).symm
   simp only[𝖄,rx,Nat.cast_ofNat]
   calc 2*((ἑ p k s P).card*(k.factorial*(P:ℝ)^s))
     ≤ 2 * (((p:ℝ)^(k-1)*((((k-1:ℕ):ℝ)*2)^(k+s)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
         gcongr
         exact hb'.trans (Ď hch hQX (by positivity) (by positivity))
    _ ≤ 2 * ((((4:ℝ)^(k-1)*(P:ℝ)^((((k-1:ℕ):ℝ))/k))*
          ((((k-1:ℕ):ℝ)*2)^(k+s)*
          (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
        gcongr
        exact G (k-1)
    _ = K2*((P:ℝ)^((((k-1:ℕ):ℝ))/k)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))*(P:ℝ)^(s:ℝ)):=by
        rw[hK2,hPs]; ring
    _=_:=by rw[ ←  œ F, ←  œ F,xm]
  have avv:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ) ≤ 
    (P:ℝ)^e:=
   ĺ B (by
    have hm:=ğ ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,V]
    linarith)
  have avw:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    ((k:ℝ)*(k-1)/2-(s+1)/k)) ≤ (P:ℝ)^e:=
   ĺ B (by
    have hm:=ļ ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,V]
    linarith)
  have M:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ 
    (((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
     p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ)+
    ((2*((ἑ p k s P).card*(k.factorial*P^s)):ℕ):ℝ):=by
   exact_mod_cast U
  have uq:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ T*(P:ℝ)^e+K2*(P:ℝ)^e:=by
   refine M.trans (Ŝ (azt.trans ?_) (ahh.trans ?_))
   ·exact î avv Y
   ·exact î avw avq
  linarith[Ģ a3j S]
lemma avx (k P:ℕ):J k k (Icc 1 (P:ℤ)) ≤ k.factorial*P^k:=by
 classical
 unfold J
 set S:=(ï k (Icc (1:ℤ) P) ×ˢ ï k (Icc (1:ℤ) P)).filter
  (λ q ↦ Ú k k q.1=Ú k k q.2) with D
 refine (ᾭ (f:=Prod.fst) S k.factorial ?_).trans ?_
 ·intro x _
  calc (S.filter λ q ↦ q.1=x).card
     ≤  ((ï k (Icc (1:ℤ) P)).filter λ y ↦ Ú k k y=Ú k k x).card:=by
        apply Ἕ Prod.snd
        ·intro q j
         rw[ŉ,ú,D,ú,
          Ň] at j
         rw[ŉ,ú]
         exact ⟨j.1.1.2,by rw[ ←  j.2]; exact j.1.2.symm⟩
        ·intro a A b C z
         rw[ŉ,ú] at A C
         exact 𝕺 (A.2.trans C.2.symm) z
   _ ≤ k.factorial:=by
       have:=yv k 0 P (Ú k k x)
       simpa using this
 ·apply Ὕ
  rw[ ←  ὓ k P]
  apply Ž
  intro x B
  rw[Ŧ] at B
  obtain ⟨q,j,rfl⟩:=B
  rw[D,ú,Ň] at j
  exact j.1.1
noncomputable def ϕ (k:ℕ):ℕ → ℝ
 | 0=>(k:ℝ)*(k-1)/2
 | τ + 1=>max ((1-1/(k:ℝ))*ϕ k τ)
     ((k:ℝ)*(k-1)/2-(((k*(τ+1):ℕ):ℝ)+1)/k)
lemma ᾒ (k:ℕ) (g:2 ≤ k):
  ∀ τ,0 ≤ ϕ k τ∧ϕ k τ ≤ (k:ℝ)*(k-1)/2:=by
 have f:(2:ℝ) ≤ k:=by exact_mod_cast g
 have q:0 ≤ 1-1/(k:ℝ):=by
  rw[ᾠ,ō (by linarith)]; linarith
 have j:1-1/(k:ℝ) ≤ 1:=by
  have:0 ≤ 1/(k:ℝ):=by positivity
  linarith
 intro τ
 induction τ with
 | zero=>
  simp only[ϕ]
  constructor
  ·have:(0:ℝ) ≤ (k:ℝ)-1:=by linarith
   positivity
  ·exact ì
 | succ τ ih=>
  simp only[ϕ]
  constructor
  ·exact ī (Ģ q ih.1) (ğ _ _)
  ·apply max_le
   ·nlinarith[ih.1,ih.2]
   ·have:0 ≤ (((k*(τ+1):ℕ):ℝ)+1)/k:=by positivity
    linarith
lemma ane (k:ℕ) (j:2 ≤ k) (m:ℕ):
  ϕ k (𝔵 ((k:ℝ)*(k-1)/2)+m) ≤ 
   (1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2):=by
 have E:(2:ℝ) ≤ k:=by exact_mod_cast j
 have D:0 ≤ 1-1/(k:ℝ):=by
  rw[ᾠ,ō (by linarith)]; linarith
 set τ₀:=𝔵 ((k:ℝ)*(k-1)/2) with G
 induction m with
 | zero=>simpa using (ᾒ k j τ₀).2
 | succ m ih=>
  rw[show τ₀+(m+1)=(τ₀+m)+1 by ring]
  simp only[ϕ]
  have B:(k:ℝ)*(k-1)/2-(((k*(τ₀+m+1):ℕ):ℝ)+1)/k ≤ 
    (1-1/(k:ℝ))*ϕ k (τ₀+m):=by
   have K:(k:ℝ)*(k-1)/2 ≤ τ₀:=Ϡ _
   have J:(((k*(τ₀+m+1):ℕ):ℝ)+1)/k>=(τ₀:ℝ)+1:=by
    rw[ge_iff_le,Ĥ (by linarith)]
    push_cast
    nlinarith
   have H:=Ģ D (ᾒ k j (τ₀+m)).1
   linarith
  rw[max_eq_left B,Ὓ]
  calc (1-1/(k:ℝ))*ϕ k (τ₀+m)
     ≤  (1-1/(k:ℝ))*((1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2)):=
        î ih D
   _=(1-1/(k:ℝ))^m*(1-1/(k:ℝ))*((k:ℝ)*(k-1)/2):=by ring
end Ä
end
section
namespace Å
open Complex Set Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
lemma ada (x:ℝ):0 ≤ 3+4*Ő x+Ő (2*x):=by
 rw[Real.cos_two_mul]; nlinarith[ĩ (1+Ő x)]
lemma wk {n:ℕ} (q:n≠0) (σ γ:ℝ):
  (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re=
   Λ n*Ù (-σ*Ñ n)*Ő (γ*Ñ n):=by
 rw[rj q]
 have B:(n:ℂ)≠0:=by exact_mod_cast q
 rw[ᾃ, ←  cpow_neg,cpow_def_of_ne_zero B]
 have A:Complex.log (n:ℂ)=(Ñ n:ℂ):=by
  rw[ ←  m7,ῗ (Ĝ n)]
 rw[A]
 have e:(Ñ n:ℂ)*-((σ:ℂ)+γ*I)=
   ((-σ*Ñ n:ℝ):ℂ)+((-(γ*Ñ n):ℝ):ℂ)*I:=by push_cast; ring
 rw[e,Complex.exp_add_mul_I, ←  ou, ←  Ť, ←  ť]
 simp only[mul_re,ð,ā,add_re,I_re,I_im,mul_im,add_im]
 rw[Real.cos_neg]
 ring
lemma zk {s:ℂ} (f:1<s.re):ä (ũ (λ n:ℕ ↦ (Λ n:ℂ)) s):=
 ArithmeticFunction.LSeriesSummable_vonMangoldt f
lemma ahk {σ γ:ℝ} (hσ:1<σ):
  0 ≤ 3*(-Ô Î (σ:ℂ)).re+
   4*(-Ô Î ((σ:ℂ)+γ*I)).re+
   (-Ô Î ((σ:ℂ)+((2*γ:ℝ):ℂ)*I)).re:=by
 have H:∀ γ':ℝ,-Ô Î ((σ:ℂ)+γ'*I)=
   ý (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ'*I):=by
  intro γ'
  have D:1<((σ:ℂ)+γ'*I).re:=by simp; exact hσ
  rw[ka D,Ὑ,
   ᾧ]
 have K:=H 0
 simp only[ofReal_zero,þ,ŵ] at K
 rw[K,H γ,H (2*γ)]
 have D:∀ γ':ℝ,1<((σ:ℂ)+γ'*I).re:=λ γ' ↦ by simp; exact hσ
 have P:1<(σ:ℂ).re:=by simp; exact hσ
 have j:=zk P
 have C:=zk (D γ)
 have B:=zk (D (2*γ))
 unfold ý
 rw[qk j,qk C,qk B,
   ←  𝕮, ←  𝕮]
 have sa:ä λ n ↦ 3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re:=by
  simpa using (rl.summable j).mul_left 3
 have J:ä λ n ↦ 4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re:=by
  simpa using (rl.summable C).mul_left 4
 have Q:ä λ n ↦ (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  simpa using (rl.summable B)
 have e:∑' n,(3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re+
   4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re)=
   ∑' n,3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re+
   ∑' n,4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   ∑' n,(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  rw[(sa.add J).tsum_add Q,sa.tsum_add J]
 rw[ ←  e]
 apply tsum_nonneg
 intro n
 rcases eq_or_ne n 0 with rfl | G
 ·simp
 have E:(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re=Λ n*Ù (-σ*Ñ n):=by
  have:=wk G σ 0
  simp only[ofReal_zero,þ,ŵ,Real.cos_zero,ĝ] at this
  exact this
 rw[E,wk G,wk G]
 have hΛ:0 ≤ Λ n:=ArithmeticFunction.vonMangoldt_nonneg
 have N:0<Ù (-σ*Ñ n):=ĳ _
 have O:=ada (γ*Ñ n)
 rw[show 2*γ*Ñ n=2*(γ*Ñ n) by ring]
 have:0 ≤ Λ n*Ù (-σ*Ñ n):=Ģ hΛ N.le
 nlinarith
lemma z4:∃ xg > 0,∃ abe:ℝ,∀ η:ℝ,0<η → η<xg → 
  (-Ô Î ((1+η:ℝ):ℂ)).re ≤ 1/η+abe:=by
 obtain ⟨C,B⟩:=log_deriv_riemannZeta_add_inv_sub_bounded.bound
 rw[eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at B
 obtain ⟨ε,hε,A⟩:=B
 refine ⟨ε,hε,C,λ η hη q ↦ ?_⟩
 set s:ℂ:=((1+η:ℝ):ℂ) with k
 have G:s≠1:=by
  intro h; have:=ĸ re h; simp[k] at this; linarith
 have E:dist s 1<ε:=by
  rw[Ņ,k]
  have:((1+η:ℝ):ℂ)-1=(η:ℂ):=by push_cast; ring
  rw[this,Ĺ,Ě,Ċ hη]; exact q
 have F:=A E G
 simp only[Č,ĝ] at F
 set X:ℂ:=deriv Î s/Î s+(s-1)⁻¹ with D
 have j:(s-1)⁻¹=((1/η:ℝ):ℂ):=by
  rw[k]; push_cast; ring
 have e:-Ô Î s=((1/η:ℝ):ℂ)-X:=by
  rw[Ὑ,D, ←  j]; ring
 rw[e,sub_re,ð]
 have J:=ϡ X
 have H:=neg_le_abs X.re
 linarith
lemma ux {a:ℝ} (z:0<a) (N:ℕ):
  ∑ n∈Ĵ N,(n:ℝ)^(-(1+a)) ≤ 1+1/a:=by
 have A:∀ M:ℕ,∑ n∈Ĵ (M+2),(n:ℝ)^(-(1+a)) ≤ 1+1/a:=by
  intro M
  rw[fq,fq]
  have k:∑ i∈Ĵ M,((i+1+1:ℕ):ℝ)^(-(1+a)) ≤ 
    ∫ u in (1:ℝ)..1+M,u^(-(1+a)):=by
   have:=lx (x₀:=1) (a:=M) (f:=λ u:ℝ ↦ u^(-(1+a)))
    (by
     intro u B v _ d
     exact Ὗ (by linarith[B.1]) d (by linarith))
   refine ī (ϐ ?_) this
   apply û rfl
   intro i _
   push_cast; ring_nf
  have G:(0:ℝ) ≤ M:=Ĝ M
  have F:∫ u in (1:ℝ)..1+M,u^(-(1+a))=((1+M)^(-a)-1)/(-a):=by
   rw[pn (Or.inr ⟨by linarith,by
    rw[Ἷ (by linarith)]; norm_num⟩)]
   rw[show -(1+a)+1=-a by ring,oi]
  have H:0 ≤ (1+(M:ℝ))^(-a):=by positivity
  have C:((1+M)^(-a)-1)/(-a) ≤ 1/a:=by
   rw[𝖇, ←  ᾧ]
   apply ř (by linarith) z.le
  have D:((0:ℕ):ℝ)^(-(1+a))=0:=by
   rw[mw]; exact qu (by linarith)
  have E:((0+1:ℕ):ℝ)^(-(1+a))=1:=by simp
  rw[D,E]
  linarith
 calc ∑ n∈Ĵ N,(n:ℝ)^(-(1+a))
    ≤  ∑ n∈Ĵ (N+2),(n:ℝ)^(-(1+a)):=
       Ŷ (jn.mpr (by omega))
        (λ _ _ _ ↦ by positivity)
  _ ≤ 1+1/a:=A N
lemma abf {s:ℂ} (E:1<s.re):(s.re-1)/s.re ≤ ‖Î s‖:=by
 have k:=qj E
 rw[rn E] at k
 have A:ä λ n:ℕ ↦ ‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=
  summable_norm_iff.mpr (mf.mpr E)
 set a:=s.re-1 with O
 have B:0<a:=by linarith
 have H:∀ n:ℕ,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖ ≤ (n:ℝ)^(-(1+a)):=by
  intro n
  rw[r4]
  split_ifs with D
  ·positivity
  ·have Q:(1:ℝ) ≤ n:=by exact_mod_cast Ὺ.mpr D
   have hμ:‖((μ n:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast 𝔧
   calc ‖((μ n:ℤ):ℂ)‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^s.re:=
         ř hμ (by positivity)
    _ = (n:ℝ)^(-(1+a)):=by
        rw[O,show -(1+(s.re-1))=-s.re by ring,Ἶ (by linarith),ώ]
 have G:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ 1+1/a:=by
  calc ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ ∑' n,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=ᾡ A
   _ ≤ ∑' n:ℕ,(n:ℝ)^(-(1+a)):=
       𝕱 H A (ᾤ.mpr (by linarith))
   _ ≤ 1+1/a:=
       lh (λ n ↦ by positivity) (ux B)
 have D:=ĸ norm k
 rw[ĉ,Č] at D
 have J:0<‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=by
  by_contra h; push Not at h
  have:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖=0:=le_antisymm h (ċ _)
  rw[this,ê] at D; exact zero_ne_one D
 have P:1+1/a=s.re/a:=by field_simp; ring
 rw[P] at G
 have K:‖Î s‖=1/‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=by
  field_simp; linarith
 rw[K,ħ (by linarith) J]
 rw[Ĥ B] at G
 nlinarith
end Å
namespace Æ
open Complex Set Filter Topology Metric
lemma 𝓻 {f:ℂ → ℂ} (hf:ç ℂ f) {ρ:ℂ} (K:Õ f ρ≠⊤):
  ∃ g:ℂ → ℂ,ç ℂ g∧g ρ≠0∧
   ∀ z,f z=(z-ρ)^(Ï f ρ)*g z:=by
 set n:=Ï f ρ with J
 have L:Õ f ρ=n:=(lk K).symm
 obtain ⟨H,a3m,B,hev⟩:=((hf.analyticAt ρ).analyticOrderAt_eq_natCast).mp L
 set g:ℂ → ℂ:=λ z ↦ if z=ρ then H ρ else f z/(z-ρ)^n with j
 refine ⟨g, ?_,by simp[j,B], ?_⟩
 ·intro z
  by_cases ñ:z=ρ
  ·subst ñ
   have:g =ᶠ[𝓝 z] H:=by
    filter_upwards[hev] with w G
    by_cases F:w=z
    ·simp[j,F]
    ·simp only[j,ã F,G,ύ]
     rw[ῢ _ (ᾄ _ (İ.mpr F))]
   exact a3m.differentiableAt.congr_of_eventuallyEq this
  ·have:g =ᶠ[𝓝 z] λ w ↦ f w/(w-ρ)^n:=by
    filter_upwards[ᾁ.mem_nhds ñ] with w G
    simp[j,show w≠ρ from G]
   refine DifferentiableAt.congr_of_eventuallyEq ?_ this
   exact (hf z).div (by fun_prop) (ᾄ _ (İ.mpr ñ))
 ·intro z
  by_cases ñ:z=ρ
  ·subst ñ
   have:=hev.self_of_nhds
   simp only[ύ] at this
   rw[this]; simp[j]
  ·simp only[j,ã ñ]
   rw[qa _ (ᾄ _ (İ.mpr ñ))]
lemma yb {f:ℂ → ℂ} (T:ç ℂ f) (N:∀ ρ,Õ f ρ≠⊤)
  (S:Finset ℂ):
  ∃ g:ℂ → ℂ,ç ℂ g∧(∀ ρ∈S,g ρ≠0)∧
   (∀ z,f z=(∏ ρ∈S,(z-ρ)^(Ï f ρ))*g z)∧
   ∀ w∉S,Õ g w=Õ f w:=by
 classical
 refine n7 S ?_ ?_
 ·exact ⟨f,T,by simp,by simp,λ _ _ ↦ rfl⟩
 ·intro a S L P
  obtain ⟨g,Q,E,H,B⟩:=P
  have k:Õ g a=Õ f a:=B a L
  obtain ⟨D,hg',G,j⟩:=𝓻 Q (by rw[k]; exact N a)
  have R:Ï g a=Ï f a:=by
   unfold Ï; rw[k]
  rw[R] at j
  refine ⟨D,hg', ?_, ?_, ?_⟩
  ·intro ρ C
   rw[Ἰ] at C
   rcases C with rfl | C
   ·exact G
   ·intro K; apply E ρ C; rw[j ρ,K,ê]
  ·intro z; rw[os L,H z,j z]; ring
  ·intro w J
   rw[Ἰ,not_or] at J
   have e:g=(λ z ↦ (z-a)^(Ï f a))*D:=funext j
   have M:Õ g w=
     Õ (λ z ↦ (z-a)^(Ï f a)) w+Õ D w:=by
    rw[e]; exact o0 (by fun_prop) (hg'.analyticAt w)
   have K:Õ (λ z ↦ (z-a)^(Ï f a)) w=0:=
    ώ.mpr (Or.inr (ᾄ _ (İ.mpr J.1)))
   rw[K,ϟ] at M
   rw[ ←  M,B w J.2]
lemma wc (ρ z:ℂ) (m:ℕ):
  Ô (λ w ↦ (w-ρ)^m) z=m/(z-ρ):=by
 rw[logDeriv_fun_pow (by fun_prop) m]
 simp[Ὑ,ᾃ]
lemma 𝓵 {f:ℂ → ℂ} (hf:ç ℂ f) (uq:∀ ρ,Õ f ρ≠⊤)
  {k:ℂ} {u:ℝ} (hu:0<u) (ai9:f k≠0) (S:Finset ℂ)
  (zl:∀ ρ∈S,ρ∈Ò k (11/5*u))
  (aaw:∀ ρ∈Ò k (11/5*u),f ρ=0 → ρ∈S)
  {M:ℝ} (hM:1 ≤ M) (R:∀ z∈sphere k (12/5*u),‖f z‖ ≤ M*‖f k‖)
  {z:ℂ} (ñ:z∈Ò k (2*u)) (zv:f z≠0):
  ‖Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)‖ ≤ 
   420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1)/u:=by
 classical
 obtain ⟨g,hg,hgS,hfg,-⟩:=yb hf uq S
 set m:ℂ → ℕ:=λ ρ ↦ Ï f ρ with hm
 set N:ℕ:=∑ ρ∈S,m ρ with hN
 set P:ℂ → ℂ:=λ w ↦ ∏ ρ∈S,(w-ρ)^m ρ with hP
 have L:∀ w,f w=P w*g w:=hfg
 have Q:∀ w∈Ò k (11/5*u),g w≠0:=by
  intro w G h0
  by_cases X:w∈S
  ·exact hgS w X h0
  ·exact X (aaw w G (by rw[L w,h0,ê]))
 have arc:g k≠0:=Q k (ę (by positivity))
 have afa:∀ w∈sphere k (12/5*u),(u/5:ℝ)^N ≤ ‖P w‖:=by
  intro w G
  simp only[hP,ra,ἲ]
  rw[hN, ←  𝖂]
  apply 𝕳 (λ _ _ ↦ by positivity)
  intro ρ V
  apply Ĉ (by positivity)
  have Z:=zl ρ V
  rw[á,Ņ] at Z
  rw[mem_sphere,Ņ] at G
  have:=qs (w-k) (ρ-k)
  have e:(w-k)-(ρ-k)=w-ρ:=by ring
  rw[e] at this; linarith
 have ard:‖P k‖ ≤ (11/5*u:ℝ)^N:=by
  simp only[hP,ra,ἲ]
  rw[hN, ←  𝖂]
  apply 𝕳 (λ _ _ ↦ by positivity)
  intro ρ V
  apply Ĉ (ċ _)
  have Z:=zl ρ V
  rw[á,Ņ] at Z
  rw[norm_sub_rev]; exact Z
 have anh:∀ w∈Ò k (11/5*u),‖g w‖ ≤ M*‖f k‖/(u/5)^N:=by
  intro w G
  apply me (U:=ball k (12/5*u)) isBounded_ball
   hg.diffContOnCl
  ·intro v J
   rw[frontier_ball _ (by positivity)] at J
   have Y:=afa v J
   have avy:0<‖P v‖:=ἰ (by positivity) Y
   have hfv:‖f v‖=‖P v‖*‖g v‖:=by rw[L,ĉ]
   calc ‖g v‖=‖f v‖/‖P v‖:=by rw[hfv]; field_simp
    _ ≤ M*‖f k‖/(u/5)^N:=
        su (by positivity) (R v J) (by positivity) Y
  ·rw[n3 _ (by positivity)]
   exact í (by nlinarith) G
 have ajr:∀ w∈Ò k (11/5*u),‖g w‖ ≤ M*11^N*‖g k‖:=by
  intro w G
  have a3o:‖f k‖ ≤ ‖g k‖*(11/5*u)^N:=by
   rw[L,ĉ,Ŵ]
   exact î ard (ċ _)
  have hu5:0<(u/5)^N:=by positivity
  have e:(11/5*u:ℝ)^N/(u/5)^N=11^N:=by
   rw[ ←  ἀ]; congr 1; field_simp
  calc ‖g w‖ ≤ M*‖f k‖/(u/5)^N:=anh w G
   _ ≤ M*(‖g k‖*(11/5*u)^N)/(u/5)^N:=by gcongr
   _=M*‖g k‖*((11/5*u)^N/(u/5)^N):=by ring
   _=M*11^N*‖g k‖:=by rw[e]; ring
 set φ:ℂ → ℂ:=λ w ↦ deriv g w/g w with abr
 have hφ:à ℂ φ (ball k (11/5*u)):=λ w G ↦ 
  (((hg.analyticAt w).deriv.differentiableAt).div (hg w)
   (Q w (Đ G))).differentiableWithinAt
 obtain ⟨h,hh0,K⟩:=(hφ.isExactOn_ball).with_val_at k 0
 have xm:∀ w∈ball k (11/5*u),g w*ϙ (-h w)=g k:=by
  intro w G
  have yc:à ℂ (λ w ↦ g w*ϙ (-h w)) (ball k (11/5*u)):=
   λ v J ↦ ((hg v).mul ((K v J).differentiableAt.neg.cexp)).differentiableWithinAt
  have are:EqOn (deriv λ w ↦ g w*ϙ (-h w)) 0 (ball k (11/5*u)):=by
   intro v J
   have hd:ÿ (λ w ↦ g w*ϙ (-h w)) _ v:=
    (hg v).hasDerivAt.mul ((K v J).neg.cexp)
   rw[hd.deriv]
   have hgv:=Q v (Đ J)
   simp only[abr,om,ru]
   field_simp
   ring
  have:=(isOpen_ball).is_const_of_deriv_eq_zero (convex_ball k _).isPreconnected yc are
   G (mem_ball_self (by positivity))
  rw[this,hh0,𝕶,m1,ĝ]
 have tu:∀ w∈ball k (11/5*u),(h w).re ≤ Ñ M+N*Ñ 11:=by
  intro w G
  have hgw:g w=g k*ϙ (h w):=by
   rw[ ←  xm w G,ϋ, ←  ῐ,neg_add_cancel,m1,ĝ]
  have hn:‖g w‖=‖g k‖*Ù (h w).re:=by rw[hgw,ĉ,p5]
  have hr:=ajr w (Đ G)
  rw[hn] at hr
  have ani:0<‖g k‖:=Ἧ.mpr arc
  have hle:Ù (h w).re ≤ M*11^N:=by
   have:=hr; rw[Ŵ (M*11^N)] at this
   exact lg this ani
  have tj:0<M*11^N:=by positivity
  have:=(Ὣ tj).mpr hle
  rw[Ļ (by positivity) (by positivity),ń] at this
  exact this
 set A:ℝ:=Ñ M+N*Ñ 11+1 with ajs
 have hA:0<A:=by
  have Z:=ĵ hM
  have h2:0 ≤ (N:ℝ)*Ñ 11:=
   Ģ (Ĝ _) (ĵ (by norm_num))
  linarith
 have hBC:∀ v∈Ò k (21/10*u),‖h v‖ ≤ 42*A:=by
  intro v J
  set H:ℂ → ℂ:=λ w ↦ h (k+w) with hH
  have u3:∀ w∈ball (0:ℂ) (11/5*u),k+w∈ball k (11/5*u):=by
   intro w G
   rw[m3] at G
   rw[mem_ball,Ņ,𝕾]; exact G
  have hHd:à ℂ H (ball 0 (11/5*u)):=λ w G ↦ 
   (((K (k+w) (u3 w G)).differentiableAt).comp w
    (ū.const_add k)).differentiableWithinAt
  have wd:MapsTo H (ball 0 (11/5*u)) {z | z.re ≤ A}:=by
   intro w G
   simp only[o1,hH]
   have:=tu (k+w) (u3 w G)
   linarith
  have hH0:H 0=0:=by simp[hH,hh0]
  rw[á,Ņ] at J
  have G:v-k∈ball (0:ℂ) (11/5*u):=by
   rw[m3]; nlinarith
  have hb:=pg hA hHd wd (by positivity) G hH0
  simp only[hH,add_sub_cancel] at hb
  refine hb.trans ?_
  have xo:0<11/5*u-‖v-k‖:=by nlinarith
  rw[ĕ xo]
  nlinarith[ċ (v-k)]
 have ado:z∈ball k (11/5*u):=by
  rw[á] at ñ; rw[mem_ball]; nlinarith
 have ahl:‖deriv h z‖ ≤ 42*A/(u/10):=by
  apply gu (by positivity)
  ·apply i2
   rw[n3 _ (by positivity)]
   intro v J
   apply (K v ?_).differentiableAt.differentiableWithinAt
   rw[á] at J ñ; rw[mem_ball]
   nlinarith[pq v z k]
  ·intro v J
   apply hBC
   rw[mem_sphere] at J; rw[á] at ñ ⊢
   nlinarith[pq v z k]
 have hdz:deriv h z=φ z:=(K z ado).deriv
 have hPz:P z≠0:=λ h0 ↦ zv (by rw[L,h0,þ])
 have hgz:g z≠0:=Q z (Đ ado)
 have hPd:ë ℂ P z:=by simp only[hP]; fun_prop
 have ur:Ô f z=Ô P z+Ô g z:=by
  rw[show f=λ w ↦ P w*g w from funext L]
  exact tf z hPz hgz hPd (hg z)
 have anj:Ô P z=∑ ρ∈S,(m ρ:ℂ)/(z-ρ):=by
  have te:∀ ρ∈S,(z-ρ)^m ρ≠0:=λ ρ V ↦ (𝕬.mp hPz) ρ V
  rw[hP,sj (f:=λ ρ w ↦ (w-ρ)^m ρ) te (λ ρ _ ↦ by fun_prop)]
  exact û rfl (λ ρ _ ↦ wc ρ z (m ρ))
 have ajt:Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)=deriv h z:=by
  rw[hdz,ur,anj]
  simp only[hm,abr,Ὑ]
  ring
 rw[ajt]
 calc ‖deriv h z‖ ≤ 42*A/(u/10):=ahl
  _ = 420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1)/u:=by
      rw[ajs,hN]; push_cast; field_simp; ring
end Æ
namespace Ç
open Complex Set Filter Topology Metric Å Æ
def ᾶ (α A vd:ℝ):Prop:=
 ∀ s:ℂ,vd ≤ |s.im| → 1-Ñ |s.im|^(-α) ≤ s.re → s.re ≤ 3 → 
  ‖Î s‖ ≤ Ñ |s.im|^A
def Ų:Prop:=∀ K:ℝ,∃ afb:ℝ,∀ ρ:ℂ,Î ρ=0 → 0<ρ.re → afb ≤ |ρ.im| → 
    ρ.re ≤ 1-K*Ñ (Ñ |ρ.im|)/Ñ |ρ.im|
lemma ŕ {s:ℂ} (d:s≠1):Ð s=(s-1)*Î s:=by
 rw[mg d, ←  ϋ,mul_inv_cancel₀ (İ.mpr d),Œ]
lemma ᾷ (ρ:ℂ):Õ Ð ρ≠⊤:=by
 have hA:õ ℂ Ð univ:=λ z _ ↦ Ξ.analyticAt z
 have j:Ð 2≠0:=by
  rw[ŕ (by norm_num)]
  exact ὤ (by norm_num) (p7 (by norm_num))
 have g:Õ Ð 2=0:=ώ.mpr (Or.inr j)
 exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ ρ)
  (by rw[g]; exact ENat.zero_ne_top)
lemma 𝔀 {f:ℂ → ℂ} (hf:ç ℂ f) {U:Set ℂ} {ρ:ℂ} (x:ρ∈U):
  ş f U ρ=(Ï f ρ:ℤ):=by
 have hA:AnalyticAt ℂ f ρ:=hf.analyticAt ρ
 have j:MeromorphicOn f U:=λ z _ ↦ (hf.analyticAt z).meromorphicAt
 rw[qh j x,hA.meromorphicOrderAt_eq]
 unfold Ï
 generalize Õ f ρ=k
 induction k using 𝖀 <;> simp
lemma aju {f:ℂ → ℂ} (hf:ç ℂ f) {ρ:ℂ} (B:Õ f ρ≠⊤)
  (z:f ρ=0):1 ≤ Ï f ρ:=by
 have C:Õ f ρ≠0:=by
  intro h
  rw[ώ] at h
  rcases h with h | h
  ·exact h (hf.analyticAt ρ)
  ·exact h z
 by_contra d
 push Not at d
 have:Ï f ρ=0:=by omega
 apply C
 rw[ ←  lk B,this]; rfl
lemma zm:Ñ 11<5/2:=by
 rw[m6 (by norm_num)]
 have d:=ᾢ
 have f:(3/2:ℝ) ≤ Ù (1/2):=by linarith[ϓ (1/2:ℝ)]
 have:Ù (5/2)=Ù 1*Ù 1*Ù (1/2):=by
  rw[ ←  Į, ←  Į]; norm_num
 rw[this]
 have:(2.7182818283:ℝ)*2.7182818283*(3/2) ≤ Ù 1*Ù 1*Ù (1/2):=by
  apply Ď _ f (by norm_num) (by positivity)
  exact Ď d.le d.le (by norm_num) (by positivity)
 linarith
lemma 𝓯 {t η u B:ℝ} (ht:4 ≤ |t|) (hη:0<η) (ank:η ≤ 1) (hu:0<u)
  (x8:u ≤ 1/3) (hB:1 ≤ B)
  (hbd:∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*u),‖Î z‖ ≤ B):
  (-Ô Î (((1+η:ℝ):ℂ)+t *I)).re ≤ 
    1+13100*(Ñ (4*B/η)+1)/u∧
   ∀ ρ,Î ρ=0 → ρ∈Ò (((1+η:ℝ):ℂ)+t *I) (11/5*u) → 
    (-Ô Î (((1+η:ℝ):ℂ)+t *I)).re ≤ 
     1+13100*(Ñ (4*B/η)+1)/u-(1/((((1+η:ℝ):ℂ)+t *I)-ρ)).re:=by
 classical
 set E:ℂ:=((1+η:ℝ):ℂ)+t *I with ai9
 have Q:E.re=1+η:=by simp[ai9]
 have T:E.im=t:=by simp[ai9]
 have t8:0< |t|:=by linarith
 have xp:∀ w:ℂ,‖w-E‖ ≤ 12/5*u → w≠1:=by
  intro w P h
  rw[h] at P
  have Y:|(1-E).im| ≤ ‖1-E‖:=ň _
  have V:(1-E).im=-t:=by rw[sub_im,one_im,T,zero_sub]
  rw[V,ſ] at Y
  linarith
 have K:E≠1:=xp E (by rw[Α,Ἇ]; linarith)
 have auh:Î E≠0:=p7 (by rw[Q]; linarith)
 have zv:Ð E≠0:=by
  rw[ŕ K]; exact ὤ (İ.mpr K) auh
 have aah:|t| *η/2 ≤ ‖Ð E‖:=by
  rw[ŕ K,ĉ]
  have Y:|t| ≤ ‖E-1‖:=by
   have:=ň (E-1)
   rwa[sub_im,T,one_im,Ϻ] at this
  have V:=abf (s:=E) (by rw[Q]; linarith)
  rw[Q] at V
  have h3:η/2 ≤ (1+η-1)/(1+η):=by
   rw[show 1+η-1=η by ring,ħ (by norm_num) (by linarith)]; nlinarith
  calc |t| *η/2=|t| *(η/2):=by ring
   _ ≤ ‖E-1‖*‖Î E‖:=
       Ď Y (h3.trans V) (by linarith) (ċ _)
 have hup:∀ w∈sphere E (12/5*u),‖Ð w‖ ≤ 2*|t| *B:=by
  intro w P
  have zu:‖w-E‖=12/5*u:=by rw[mem_sphere,Ņ] at P; exact P
  have hw1:w≠1:=xp w zu.le
  rw[ŕ hw1,ĉ]
  have tu:|w.re-(1+η)| ≤ 12/5*u:=by
   have:=ϡ (w-E); rwa[sub_re,Q,zu] at this
  have um:|w.im-t| ≤ 12/5*u:=by
   have:=ň (w-E); rwa[sub_im,T,zu] at this
  have hn:‖w-1‖ ≤ 2*|t|:=by
   have:=Ἣ (w-1)
   have Y:|(w-1).re| ≤ 9/5:=by
    rw[sub_re,one_re]; rw[ö] at tu ⊢; constructor <;> linarith
   have V:|(w-1).im| ≤ |t|+4/5:=by
    rw[sub_im,one_im,Ϻ]
    have:=ἕ w.im t; linarith
   linarith
  calc ‖w-1‖*‖Î w‖ ≤ (2*|t|)*B:=
        Ď hn (hbd w P) (ċ _) (by linarith)
   _=2*|t| *B:=by ring
 set M:ℝ:=4*B/η with af1
 have w6:1 ≤ M:=by rw[af1,Ĥ hη]; linarith
 have hMf:2*|t| *B ≤ M*‖Ð E‖:=by
  calc 2*|t| *B=M*(|t| *η/2):=by
        rw[af1,ῇ,eq_div_iff hη.ne']; ring
   _ ≤ M*‖Ð E‖:=î aah (by linarith)
 have H:∀ w∈sphere E (12/5*u),‖Ð w‖ ≤ M*‖Ð E‖:=
  λ w P ↦ (hup w P).trans hMf
 set Z:Set ℂ:={ρ | Î ρ=0∧ρ∈Ò E (11/5*u)} with hZ
 have azw:Z.Finite:=by
  apply ((Ü E (11/5*u)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,G⟩
  exact ⟨G,h0⟩
 set S:=azw.toFinset with hS
 have aie:∀ ρ∈Ò E (11/5*u),ρ≠1:=by
  intro ρ G; apply xp; rw[á,Ņ] at G; linarith
 have zl:∀ ρ∈S,ρ∈Ò E (11/5*u):=by
  intro ρ G; rw[hS,Ğ] at G; exact G.2
 have av6:∀ ρ∈S,Î ρ=0:=by
  intro ρ G; rw[hS,Ğ] at G; exact G.1
 have aaw:∀ ρ∈Ò E (11/5*u),Ð ρ=0 → ρ∈S:=by
  intro ρ G h0
  have yd:=aie ρ G
  rw[ŕ yd] at h0
  rw[hS,Ğ]
  exact ⟨(𝔬.mp h0).resolve_left (İ.mpr yd),G⟩
 have hS1:∀ ρ∈S,Ð ρ=0:=by
  intro ρ G; rw[ŕ (aie ρ (zl ρ G)),av6 ρ G,ê]
 have U:(0:ℝ)<11/5*u:=by linarith
 have h12:(0:ℝ)<12/5*u:=by linarith
 have a3p:1 ≤ M*‖Ð E‖:=by
  refine ī ?_ hMf
  nlinarith[Ď ht hB (by norm_num) (Ŕ t)]
 have hJ:=p8 (c:=E) (r:=11/5*u) (R:=12/5*u)
  (f:=Ð) (by rw[Ċ U]; exact U)
  (by rw[Ċ U,Ċ h12]; linarith) a3p
  (λ z _ ↦ Ξ.analyticAt z) zv
  (by rw[Ċ h12]; exact H)
 rw[Ċ U] at hJ
 have anl:0<‖Ð E‖:=Ἧ.mpr zv
 have hRr:12/5*u/(11/5*u)=12/11:=by
  rw[mul_div_mul_right _ _ hu.ne']; norm_num
 rw[mul_div_cancel_right₀ M anl.ne',hRr] at hJ
 have xh:𝔯 (ş Ð (Ò E (11/5*u)))
   ⊆ ↑S:=by
  intro w P
  have hwB:w∈Ò E (11/5*u):=
   (ş Ð _).supportWithinDomain P
  rw[ŉ]
  apply aaw w hwB
  by_contra ñ
  apply P
  rw[𝔀 Ξ hwB]
  have:Õ Ð w=0:=ώ.mpr (Or.inr ñ)
  simp[Ï,this]
 rw[k7 _ xh] at hJ
 push_cast at hJ
 have hlM:0 ≤ Ñ M:=ĵ w6
 have hN:((∑ ρ∈S,Ï Ð ρ:ℕ):ℝ) ≤ 12*Ñ M:=by
  have e:((∑ ρ∈S,Ï Ð ρ:ℕ):ℝ)=
    ∑ ρ∈S,((ş Ð (Ò E (11/5*u)) ρ:ℤ):ℝ):=by
   push_cast
   apply û rfl
   intro ρ G
   rw[𝔀 Ξ (zl ρ G)]
   norm_cast
  rw[e]
  refine hJ.trans ?_
  have ur:1/12 ≤ Ñ (12/11):=by
   have:=ἠ (show (0:ℝ)<12/11 by norm_num)
   norm_num at this ⊢; linarith
  calc Ñ M/Ñ (12/11) ≤ Ñ M/(1/12):=
        Ş hlM (by norm_num) ur
   _=12*Ñ M:=by ring
 obtain ⟨sc,hsc⟩:∃ sc:ℂ,
   sc=∑ ρ∈S,(Ï Ð ρ:ℂ)/(E-ρ):=⟨_,rfl⟩
 have hL:=𝓵 Ξ ᾷ hu zv S
  zl aaw w6 H (ę (by linarith)) zv
 rw[ ←  hsc] at hL
 have av7:‖Ô Ð E-sc‖ ≤ 13100*(Ñ M+1)/u:=by
  refine hL.trans (ř ?_ hu.le)
  have av8:=zm
  have ast:0 ≤ Ñ 11:=ĵ (by norm_num)
  have:=Ď hN av8.le ast (by linarith)
  nlinarith
 have hev:Î =ᶠ[𝓝 E] λ w ↦ Ð w/(w-1):=by
  filter_upwards[ᾁ.mem_nhds K] with w P
  have zu:w≠1:=P
  rw[ŕ zu,ῢ _ (İ.mpr zu)]
 have hld:Ô Î E=Ô Ð E-1/(E-1):=by
  rw[(oz hev).self_of_nhds,
   tg (f:=Ð) (g:=λ w ↦ w-1) E zv
    (show E-1≠0 from İ.mpr K) (Ξ E) (by fun_prop)]
  congr 1
  simp[Ὑ]
 have hinv:‖1/(E-1)‖ ≤ 1:=by
  rw[ź,Č,ō (Ἧ.mpr (İ.mpr K))]
  have:=ň (E-1)
  rw[sub_im,T,one_im,Ϻ] at this
  linarith
 have aui:sc.re=∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  rw[hsc,Complex.re_sum]
  apply û rfl
  intro ρ _
  rw[ᾮ, ←  m7,Complex.re_ofReal_mul]
 have vw:∀ ρ∈S,0 ≤ (1/(E-ρ)).re:=by
  intro ρ G
  have yd:ρ.re<1:=by
   by_contra h; push Not at h; exact ὅ h (av6 ρ G)
  rw[ώ,Complex.inv_re]
  apply Ū _ (Complex.normSq_nonneg _)
  rw[sub_re,Q]; linarith
 have u5:(-Ô Î E).re ≤ 1+13100*(Ñ M+1)/u-
   ∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  rw[hld,neg_sub,sub_re, ←  aui]
  have Y:= ot (1/(E-1))
  have V:=ϡ (Ô Ð E-sc)
  rw[ö,sub_re] at V
  linarith[V.1]
 have af3:0 ≤ ∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=
  ŧ (λ ρ G ↦ Ģ (Ĝ _) (vw ρ G))
 refine ⟨by linarith, ?_⟩
 intro ρ yw ahm
 have X:ρ∈S:=by rw[hS,Ğ]; exact ⟨yw,ahm⟩
 have hm1:(1:ℝ) ≤ Ï Ð ρ:=by
  exact_mod_cast aju Ξ (ᾷ ρ)
   (hS1 ρ X)
 have a6s:=𝖆
  (f:=λ ρ ↦ (Ï Ð ρ:ℝ)*(1/(E-ρ)).re)
  (λ ρ G ↦ Ģ (Ĝ _) (vw ρ G)) X
 have Y:(1/(E-ρ)).re ≤ (Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  nlinarith[vw ρ X]
 linarith[u5]
lemma auj {α α' A A' vd anm:ℝ} (h:ᾶ α A vd) (hα:α ≤ α') (z:A ≤ A') (x:vd ≤ anm)
  (f:3 ≤ anm):ᾶ α' A' anm:=by
 intro s k C g
 have B:3 ≤ |s.im|:=f.trans k
 have p:1 ≤ Ñ |s.im|:=by
  have q:Ù 1 ≤ |s.im|:=by have:=ὣ; linarith
  have:=ĥ (ĳ 1) q; rwa[ᾀ] at this
 have q:Ñ |s.im|^(-α') ≤ Ñ |s.im|^(-α):=
  ĺ p (by linarith)
 calc ‖Î s‖ ≤ Ñ |s.im|^A:=h s (x.trans k) (by linarith) g
  _ ≤ Ñ |s.im|^A':=ĺ p z
lemma Ῥ {α A vd:ℝ} (q:ᾶ α A vd) (H:0 ≤ A) (hα:0 ≤ α) {T t η θ:ℝ}
  (O:vd+4 ≤ T) (K:3 ≤ vd) (F:T ≤ |t|) (J:|t| ≤ 2*T) (hη:0<η)
  (x:η ≤ θ/5) (N:θ ≤ 1) (hθ:θ ≤ (2*Ñ T)^(-α)):
  ∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*(θ/3)),
   ‖Î z‖ ≤ (2*Ñ T)^A:=by
 intro z ñ
 rw[mem_sphere,Ņ] at ñ
 have C:|z.re-(1+η)| ≤ 12/5*(θ/3):=by
  have:=ϡ (z-(((1+η:ℝ):ℂ)+t *I))
  rw[ñ] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).re=z.re-(1+η):=by simp
  rwa[e] at this
 have P:|z.im-t| ≤ 12/5*(θ/3):=by
  have:=ň (z-(((1+η:ℝ):ℂ)+t *I))
  rw[ñ] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).im=z.im-t:=by simp
  rwa[e] at this
 have M:0 ≤ θ:=by linarith
 rw[ö] at C
 have L:T-1 ≤ |z.im|:=by
  have:=ἕ t z.im; rw[ὂ] at this; linarith
 have D:|z.im| ≤ 2*T+1:=by
  have:=ἕ z.im t; linarith
 have Q:0<T:=by linarith
 have g:0<Ñ |z.im|:=ϑ (by linarith)
 have k:Ñ |z.im| ≤ 2*Ñ T:=by
  calc Ñ |z.im| ≤ Ñ (T^2):=ĥ (by linarith) (by nlinarith)
   _=2*Ñ T:=by rw[ń]; norm_num
 have E:θ ≤ Ñ |z.im|^(-α):=
  hθ.trans (Ὗ g k (by linarith))
 calc ‖Î z‖ ≤ Ñ |z.im|^A:=q z (by linarith) (by linarith) (by linarith)
  _ ≤ (2*Ñ T)^A:=ϲ g.le k H
lemma ari {α A vd:ℝ} (hGB:ᾶ α A vd) (bdn:1/2 ≤ α) (bdo:α<1) (hA:0 ≤ A)
  (af6:3 ≤ vd):Ų:=by
 obtain ⟨xg,ajv,F,azx⟩:=z4
 intro K
 obtain ⟨c,ajw⟩:∃ c:ℝ,c=2000000*(A+4):=⟨_,rfl⟩
 have t9:0<c:=by rw[ajw]; linarith
 have hc5:5 ≤ c:=by rw[ajw]; linarith
 obtain ⟨Z,al8⟩:∃ Z:ℝ,Z=max K 0:=⟨_,rfl⟩
 have a3q:K ≤ Z:=by rw[al8]; exact ğ _ _
 have bdp:0 ≤ Z:=by rw[al8]; exact ļ _ _
 obtain ⟨ε,al9⟩:∃ ε:ℝ,ε=1-α:=⟨_,rfl⟩
 have hε:0<ε:=by rw[al9]; linarith
 obtain ⟨X₀,ann⟩:∃ X₀:ℝ,X₀=max (max 1 (4*(3*|F|+5))) (2/xg):=⟨_,rfl⟩
 have hX1:1 ≤ X₀:=by rw[ann]; exact ī (ğ _ _) (ğ _ _)
 have hX2:4*(3*|F|+5) ≤ X₀:=by rw[ann]; exact ī (ļ _ _) (ğ _ _)
 have hX3:2/xg ≤ X₀:=by rw[ann]; exact ļ _ _
 have e1:∀ᶠ L:ℝ in Ć,X₀ ≤ Ñ L:=rm.eventually_ge_atTop X₀
 have e2:∀ᶠ L:ℝ in Ć,c*Ñ L ≤ L^(1/2:ℝ):=by
  have h:=(m4 (r:=1/2) (by norm_num)).bound (uc.mpr t9)
  filter_upwards[h,Ę (1:ℝ)] with L hL W
  rw[Ě,Ě,ġ (ĵ W),
   ġ (Ἀ (by linarith) _)] at hL
  calc c*Ñ L ≤ c*(1/c*L^(1/2:ℝ)):=î hL t9.le
   _=L^(1/2:ℝ):=by rw[ ←  ϋ,ῄ t9.ne',Œ]
 have e3:∀ᶠ L:ℝ in Ć,14*c*Z*Ñ L^2 ≤ L^ε:=by
  obtain ⟨d,hd⟩:∃ d:ℝ,d=14*c*Z:=⟨_,rfl⟩
  have hd0:0 ≤ d:=by rw[hd]; positivity
  have h:=(m4 (r:=ε/2) (by linarith)).bound
   (uc.mpr (show (0:ℝ)<d+1 by linarith))
  filter_upwards[h,Ę (1:ℝ)] with L hL W
  rw[Ě,Ě,ġ (ĵ W),
   ġ (Ἀ (by linarith) _)] at hL
  have vc:0<L:=by linarith
  have hpow:(L^(ε/2))^2=L^ε:=by
   rw[ ←  ϊ, ←  Ε vc.le]; congr 1; push_cast; ring
  have aax:=ĵ W
  have h2:Ñ L^2 ≤ (1/(d+1))^2*L^ε:=by
   rw[ ←  hpow, ←  ŝ]; exact Ĉ aax hL 2
  rw[ ←  hd]
  have a3r:0 ≤ L^ε:=Ἀ vc.le _
  have hdd:d*(1/(d+1))^2 ≤ 1:=by
   rw[ἀ,ᾞ,ᾥ,ō (by positivity)]; nlinarith
  calc d*Ñ L^2 ≤ d*((1/(d+1))^2*L^ε):=î h2 hd0
   _=(d*(1/(d+1))^2)*L^ε:=by ring
   _ ≤ 1*L^ε:=ą hdd a3r
   _=L^ε:=Œ _
 obtain ⟨L₁,azy⟩:=eventually_atTop.mp (e1.and (e2.and e3))
 refine ⟨max (vd+4) (Ù L₁),λ ρ yw bcf hT ↦ ?_⟩
 have bdq:ρ.re<1:=by
  by_contra h; push Not at h; exact ὅ h yw
 obtain ⟨T,H⟩:∃ T,T=|ρ.im|:=⟨_,rfl⟩
 rw[ ←  H] at hT ⊢
 have hT4:vd+4 ≤ T:=(ğ _ _).trans hT
 have hTe:Ù L₁ ≤ T:=(ļ _ _).trans hT
 have ua:0<T:=by linarith
 obtain ⟨L,O⟩:∃ L,L=Ñ T:=⟨_,rfl⟩
 rw[ ←  O]
 have awb:L₁ ≤ L:=by
  rw[O]; have:=ĥ (ĳ _) hTe; rwa[ᾀ] at this
 obtain ⟨hX,hc2,hc3⟩:=azy L awb
 obtain ⟨D,afc⟩:∃ D,D=Ñ L:=⟨_,rfl⟩
 rw[ ←  afc] at hX hc2 hc3 ⊢
 have ano:1 ≤ D:=hX1.trans hX
 have Q:0<L:=by rw[O]; exact ϑ (by linarith)
 have hLe:Ù 1 ≤ L:=by
  rw[ ←  ϛ Q, ←  afc]; exact Ŏ.mpr ano
 have hL2:2 ≤ L:=by have:=ᾢ; linarith
 have h2L:1 ≤ 2*L:=by linarith
 have S:0<2*L:=by linarith
 obtain ⟨θ,M⟩:∃ θ:ℝ,θ=(2*L)^(-α):=⟨_,rfl⟩
 have P:0<θ:=by rw[M]; exact Ἆ S _
 have zj:θ ≤ 1:=by rw[M]; exact Ῡ h2L (by linarith)
 have awd:1/(2*L) ≤ θ:=by
  rw[M,ώ, ←  o2]
  exact ĺ h2L (by linarith)
 have ajx:θ=(2:ℝ)^(-α)*L^(-α):=by
  rw[M,Ϝ (by norm_num) Q.le]
 have h2a:(2:ℝ)^(-α) ≤ 1:=Ῡ (by norm_num) (by linarith)
 have h2b:(1/2:ℝ) ≤ (2:ℝ)^(-α):=by
  rw[show (1/2:ℝ)=(2:ℝ)^(-1:ℝ) by rw[o2]; norm_num]
  exact ĺ (by norm_num) (by linarith)
 have hLa:L^(-α) ≤ L^(-(1/2:ℝ)):=
  ĺ (by linarith) (by linarith)
 have awe:0<L^(-α):=Ἆ Q _
 have auk:c*D*θ ≤ 1:=by
  have Y:θ ≤ L^(-(1/2:ℝ)):=by
   rw[ajx]
   calc (2:ℝ)^(-α)*L^(-α) ≤ 1*L^(-α):=ą h2a awe.le
    _=L^(-α):=Œ _
    _ ≤ L^(-(1/2:ℝ)):=hLa
  have h2:L^(1/2:ℝ)*L^(-(1/2:ℝ))=1:=by
   rw[ ←  œ Q]; norm_num
  calc c*D*θ ≤ L^(1/2:ℝ)*L^(-(1/2:ℝ)):=
        Ď hc2 Y P.le (Ἀ Q.le _)
   _=1:=h2
 have V:0<c*D:=Ŭ t9 (by linarith)
 obtain ⟨η,J⟩:∃ η:ℝ,η=θ/(c*D):=⟨_,rfl⟩
 have U:0<η:=by rw[J]; exact Ἅ P V
 have awf:θ^2 ≤ η:=by
  rw[J,Ĥ V]
  linarith[î auk P.le]
 have apr:η ≤ θ/5:=by
  rw[J]
  exact Ş P.le (by norm_num)
   (by linarith[Ď hc5 ano (by norm_num) t9.le])
 have aps:η ≤ 1/D:=by
  rw[J,ħ V (by linarith)]
  linarith[ą zj (by linarith:(0:ℝ) ≤ D),
   ą (by linarith:(1:ℝ) ≤ c) (by linarith:(0:ℝ) ≤ D)]
 have ank:η ≤ 1:=aps.trans (by rw[ō (by linarith)]; exact ano)
 have arj:η<xg:=by
  have Y:2 ≤ D*xg:=by have:=hX3.trans hX; rwa[ĕ ajv] at this
  have h2:1/D ≤ xg/2:=by rw[ħ (by linarith) (by norm_num)]; linarith
  linarith
 have bdr:η*(3*|F|+5) ≤ 1/4:=by
  have h4:4*(3*|F|+5) ≤ D:=hX2.trans hX
  calc η*(3*|F|+5) ≤ (1/D)*(3*|F|+5):=
        ą aps (by positivity)
   _ ≤ 1/4:=by rw[ῇ,Œ,ĕ (by linarith)]; linarith
 obtain ⟨B,ajy⟩:∃ B:ℝ,B=(2*L)^A:=⟨_,rfl⟩
 have hB1:1 ≤ B:=by rw[ajy]; exact Ἠ h2L hA
 have asy:θ ≤ (2*Ñ T)^(-α):=by rw[ ←  O,M]
 have asz:=Ῥ hGB hA (by linarith) (T:=T) (t:=ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[H]) (by rw[H]; linarith[Ŕ ρ.im]) U apr zj asy
 have as0:=Ῥ hGB hA (by linarith) (T:=T) (t:=2*ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[Ἦ,ἆ, ←  H]; linarith) (by rw[Ἦ,ἆ, ←  H])
  U apr zj asy
 rw[ ←  O, ←  ajy] at asz as0
 have yf:0<θ/3:=Ἅ P (by norm_num)
 have x8:θ/3 ≤ 1/3:=by linarith
 have hT7:4 ≤ |ρ.im|:=by rw[ ←  H]; linarith
 have h2T:4 ≤ |2*ρ.im|:=by rw[Ἦ,ἆ, ←  H]; linarith
 obtain ⟨hA1,awg⟩:=𝓯 hT7 U ank yf x8 hB1 asz
 obtain ⟨hA2,-⟩:=𝓯 h2T U ank yf x8 hB1 as0
 obtain ⟨E,hE⟩:∃ E:ℝ,E=13100*(Ñ (4*B/η)+1)/(θ/3):=⟨_,rfl⟩
 rw[ ←  hE] at hA1 awg hA2
 have anp:4*B/η ≤ 4*B*(2*L)^2:=by
  rw[ĕ U]
  have Y:(1/(2*L))^2 ≤ θ^2:=Ĉ (by positivity) awd 2
  have h2:(2*L)^2*(1/(2*L))^2=1:=by
   rw[ ←  ŝ,ῄ S.ne',ᾞ]
  have h3:1 ≤ (2*L)^2*η:=by
   calc (1:ℝ)=(2*L)^2*(1/(2*L))^2:=h2.symm
    _ ≤ (2*L)^2*θ^2:=î Y (by positivity)
    _ ≤ (2*L)^2*η:=î awf (by positivity)
  linarith[î h3 (show (0:ℝ) ≤ 4*B by linarith)]
 have anq:Ñ (4*B/η)+1 ≤ (2*A+8)*D:=by
  have Y:Ñ (4*B/η) ≤ Ñ (4*B*(2*L)^2):=
   ĥ (Ἅ (by linarith) U) anp
  have h2:Ñ (4*B*(2*L)^2)=
    Ñ 4+A*Ñ (2*L)+2*Ñ (2*L):=by
   rw[Ļ (Υ (by linarith:(0:ℝ)<4*B)) (ᾄ 2 S.ne'),
    Ļ (by norm_num) (Υ (by linarith:(0:ℝ)<B)),ajy,
    oj S,ń]
   push_cast; ring
  have h3:Ñ (2*L)=Ñ 2+D:=by
   rw[Ļ (by norm_num) Q.ne',afc]
  have h4:Ñ 4 ≤ 3:=by
   have:=Ϲ (show (0:ℝ)<4 by norm_num); linarith
  have h5:Ñ 2<1:=by have:=Μ; linarith
  have h6:0 ≤ Ñ 2:=ĵ (by norm_num)
  rw[h2,h3] at Y
  linarith[î h5.le hA,Ģ (by linarith:(0:ℝ) ≤ A+6)
   (by linarith:(0:ℝ) ≤ D-1)]
 have bds:E*η ≤ 1/20:=by
  have e:E*η=39300*(Ñ (4*B/η)+1)/(c*D):=by
   rw[hE,J]; field_simp; ring
  rw[e,ĕ V,ajw]
  linarith[Ģ (by linarith:(0:ℝ) ≤ A+4) (by linarith:(0:ℝ) ≤ D)]
 have bdt:=ahk (σ:=1+η) (γ:=ρ.im) (by linarith)
 have hX0:=azx η U arj
 have amb:(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)-ρ=((1+η-ρ.re:ℝ):ℂ):=by
  apply Ὥ <;> simp
 have anr:0<1+η-ρ.re:=by linarith
 have af9:η/7 ≤ 1-ρ.re:=by
  by_cases hin:ρ∈Ò (((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I) (11/5*(θ/3))
  ·have hb:=awg ρ yw hin
   rw[amb] at hb
   have tu:(1/((1+η-ρ.re:ℝ):ℂ)).re=1/(1+η-ρ.re):=by
    rw[ ←  Complex.ofReal_one, ←  Complex.ofReal_div,o8]
   rw[tu] at hb
   have bcg:=ὡ F
   have key:4*(1/(1+η-ρ.re)) ≤ 3*(1/η)+3*|F|+5+5*E:=by
    linarith
   have hy:(1/(1+η-ρ.re))*(1+η-ρ.re)=1:= one_div_mul_cancel anr.ne'
   have a75:η*(1/η)=1:=ῄ U.ne'
   have k2:=î key U.le
   have k3:4*η*(1/(1+η-ρ.re)) ≤ 7/2:=by linarith
   have k4:=ą k3 anr.le
   have hy':η*((1/(1+η-ρ.re))*(1+η-ρ.re))=η:=by rw[hy,ĝ]
   linarith
  ·rw[á,Ņ,not_le] at hin
   have:‖ρ-(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)‖=1+η-ρ.re:=by
    rw[ ←  Τ,neg_sub,amb,Ĺ,Ě,Ċ anr]
   rw[this] at hin
   linarith
 have bdu:L^ε/2 ≤ θ*L:=by
  rw[ajx]
  have Y:L^(-α)*L=L^ε:=by
   rw[al9,show (1-α)=-α+1 by ring,œ Q,Ϸ]
  calc L^ε/2=(1/2)*L^ε:=by ring
   _ ≤ (2:ℝ)^(-α)*L^ε:=ą h2b (Ἀ Q.le _)
   _=(2:ℝ)^(-α)*L^(-α)*L:=by rw[ϋ,Y]
 have uq:Z*D/L ≤ η/7:=by
  rw[ĕ Q,J]
  have:θ/(c*D)/7*L=θ*L/(7*c*D):=by ring
  rw[this,Ĥ (Ŭ (Ŭ (by norm_num) t9) (by linarith))]
  linarith
 have hKK:K*D/L ≤ Z*D/L:=
  ř (ą a3q (by linarith)) Q.le
 linarith
lemma apt:(∃ α<1,∃ A vd,ᾶ α A vd) → Ų:=by
 rintro ⟨α,hα,A,vd,h⟩
 exact ari (auj h (ğ α (1/2)) (ğ A 0) (ğ vd 3)
  (ļ _ _)) (ļ _ _) (max_lt hα (by norm_num)) (ļ _ _)
  (ļ _ _)
end Ç
end
section
namespace È
open Complex Real Filter Finset
def Ὄ (T:ℝ):Set ℂ:={ρ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}
lemma ἄ {ρ:ℂ} (h:Î ρ=0):ρ.re<1:=by by_contra h'; exact ὅ (not_lt.mp h') h
lemma 𝔠 (T:ℝ):(Ὄ T).Finite:=
 ((Ü (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset λ ρ ⟨c,d,g⟩ ↦
  ⟨by rw[Ἑ,Ί]; have:=Ἣ ρ; rw[Ċ d] at this; linarith[ἄ c],c⟩
lemma acd {a b:ℝ} (q:0<a) (j:a ≤ b) {ρ:ℂ} (z:ρ≠0) (B:ρ.re ≤ 1):
  ‖((b:ℂ)^ρ-(a:ℂ)^ρ)/ρ‖ ≤ (b-a)*a^(ρ.re-1):=by
 have:=(convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ u k ↦ by simpa using (hasDerivAt_ofReal_cpow_const' (ἰ q k.1).ne' (r:=ρ-1) (by intro h; apply z; linear_combination h)).hasDerivWithinAt)
  (λ u k ↦ by rw[ῠ (ἰ q k.1)]; simpa using Ὗ q k.1 (by linarith))
  (Set.left_mem_Icc.mpr j) (Set.right_mem_Icc.mpr j)
 rw[← sub_div,Ě,ġ (by linarith)] at this; linarith
lemma alo (F:Finset ℂ) (m:ℂ → ℝ) (H:∀ ρ,0 ≤ m ρ) {x η:ℝ} (O:1 ≤ x) {J:ℕ} (K:0<J) (B:Ñ x ≤ J)
  (M:∀ ρ∈F,0 ≤ ρ.re∧ρ.re ≤ 1-η∧ρ.re<1):
  ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ Ù 1*∑ j∈(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   x^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ:=by
 classical
 have k:(0:ℝ)<J:=by exact_mod_cast K
 set A:=(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)
 set g:ℕ → ℂ → ℝ:=λ j ρ ↦ if (j:ℝ)/J ≤ ρ.re then Ù 1*(x^((j:ℝ)/J-1)*m ρ) else 0 with E
 have G:∀ j ρ,0 ≤ g j ρ:=λ j ρ ↦ by
  simp only[E]; split_ifs
  ·exact Ģ (ĳ 1).le (Ģ (by positivity) (H ρ))
  ·rfl
 have C:∀ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ j∈A,g j ρ:=λ ρ L ↦ by
  obtain ⟨S,hη,T⟩:=M ρ L
  set q:=⌊ρ.re*J⌋₊
  have N:(q:ℝ) ≤ ρ.re*J:=ὦ (by positivity)
  have Q:ρ.re*J<q+1:=ᾨ _
  have hσ:(q:ℝ)/J ≤ ρ.re:=by rw[ĕ k]; linarith
  have hσ':ρ.re-(q:ℝ)/J ≤ 1/J:=by rw[sub_le_iff_le_add,← add_div,Ĥ k]; linarith
  have D:m ρ*x^(ρ.re-1) ≤ g q ρ:=by
   simp only[E,ô hσ]
   have P:x^(ρ.re-1)=x^(ρ.re-(q:ℝ)/J)*x^((q:ℝ)/J-1):=by rw[← œ (by linarith)]; ring_nf
   have R:x^(ρ.re-(q:ℝ)/J) ≤ Ù 1:=(ĺ O hσ').trans (by rw[ἂ (by linarith),mul_one_div,Ŏ,ō k]; exact B)
   rw[P]; nlinarith[ą R (Ģ (by positivity:0 ≤ x^((q:ℝ)/J-1)) (H ρ))]
  exact D.trans (𝖆 (λ j _ ↦ G j ρ)
   (ú.mpr ⟨ŏ.mpr (by exact_mod_cast (show (q:ℝ)<J by nlinarith)),hσ.trans hη⟩))
 calc ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ ρ∈F,∑ j∈A,g j ρ:=đ C
  _=∑ j∈A,∑ ρ∈F,g j ρ:=ϱ
  _=_:=by rw[Ħ]; exact û rfl λ j _ ↦ by rw[ᾛ,Ħ,Ħ]; exact û rfl λ ρ _ ↦ by simp only[E]; split_ifs <;> ring
export Ç (Ų)
def ZD:Prop:=∃ A:ℝ,A<3∧∃ B C:ℝ,∀ σ T:ℝ,2 ≤ T →
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},(Ï Î ρ:ℝ)) ≤ C*T^(A*(1-σ))*Ñ T^B
def EF:Prop:=∃ C:ℝ,∀ x T:ℝ,2 ≤ x → 2 ≤ T → T ≤ x →
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T},
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ C*x*Ñ x^2/T
lemma 𝔞 {a b:ℝ} (z:a<b) (c:ℝ):∀ᶠ x:ℝ in Ć,c*(x^a*Ñ x^2) ≤ x^b:=by
 filter_upwards[((m4 (by linarith:0<(b-a)/2)).pow (n:=2) two_pos).bound (by positivity:0<1/(|c| +1)),eventually_gt_atTop 0] with x q j
 have k:(x^((b-a)/2))^2=x^(b-a):=by rw[← ϊ,← Ε j.le]; ring_nf
 rw[ἲ,ἲ,Ě,Ě,é,é,k] at q
 have A:|c| *Ñ x^2 ≤ x^(b-a):=(î q (Ŕ c)).trans (by rw[← ϋ,ᾥ]; have:|c| /(|c| +1) ≤ 1:=(ō (by positivity)).mpr (by linarith); nlinarith[Ἆ j (b-a)])
 rw[show x^b=x^a*x^(b-a) by rw[← œ j]; ring_nf]
 nlinarith[ą (ὡ c) (Ģ (Ἆ j a).le (ĩ (Ñ x))),Ἆ j a]
set_option maxHeartbeats 4000000 in
lemma aen (hZ:Ų) (hD:ZD) (hE:EF):
  ∀ᶠ n:ℕ in Ć,∃ p:ℕ,p.Prime∧n<p∧(p-n)^3 ≤ n^2:=by
 classical
 obtain ⟨A₀,hA₀,B₀,C₀,hCD⟩:=hD
 obtain ⟨CE₀,hCE⟩:=hE
 set A:=max A₀ 2; set B:=max B₀ 0; set M:=max C₀ 0; set V:=max CE₀ 0
 have hA2:2 ≤ A:=ļ _ _; have hA3:A<3:=max_lt hA₀ (by norm_num)
 set θ₁:=(1-1/A+2/3)/2; set δ:=1-A*(1-θ₁); set K:=(B+3)/δ
 have hδ:0<δ:=by
  have:A*(1-θ₁)=(A+3)/6:=by dsimp[θ₁]; field_simp; ring
  linarith
 have hθ₁:1/2 ≤ θ₁∧θ₁<2/3:=by
  have h1:1/A ≤ 1/2:=by rw[ħ (by linarith) two_pos]; linarith
  have h2:1/3<1/A:=by rw[div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  constructor <;> dsimp[θ₁] <;> linarith
 have ya:0 ≤ K:=Ū (by linarith[ļ B₀ 0]) hδ.le
 obtain ⟨afb,azz⟩:=hZ K
 set U:=max afb (Ù (Ù 1))
 obtain ⟨xg,ajv,aah⟩:∃ xg:ℝ,0<xg∧∀ ρ∈Ὄ U,ρ.re ≤ 1-xg:=by
  set F:=(𝔠 U).toFinset
  by_cases te:F.Nonempty
  ·obtain ⟨z,ñ,hmin⟩:=F.exists_min_image (λ ρ ↦ 1-ρ.re) te
   exact ⟨1-z.re,by linarith[ἄ ((Ğ _).mp ñ).1],λ ρ hρ ↦ by linarith[hmin ρ ((Ğ _).mpr hρ)]⟩
  ·exact ⟨1,one_pos,λ ρ hρ ↦ absurd ⟨ρ,(Ğ _).mpr hρ⟩ te⟩
 have h1:ď (λ T ↦ K*(Ñ (Ñ T)/Ñ T)) Ć (nhds 0):=by
  simpa using ((show ď (λ u ↦ Ñ u/u) Ć (nhds 0) by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp rm).const_mul K
 obtain ⟨ahp,ant⟩:=((h1.eventually (gt_mem_nhds ajv)).and (Ę U)).exists_forall_of_atTop
 have hZ':∀ T ≥ ahp,∀ ρ∈Ὄ T,ρ.re ≤ 1-K*Ñ (Ñ T)/Ñ T:=λ T hT ρ ⟨awl,tu,um⟩ ↦ by
  obtain ⟨v7,hTT⟩:=ant T hT; rw[Ὢ]
  by_cases wz:|ρ.im| ≤ U
  ·linarith[aah ρ ⟨awl,tu,wz⟩]
  ·push Not at wz
   have he:Ù (Ù 1) ≤ |ρ.im| :=(ļ _ _).trans wz.le
   have aej:Ù 1 ≤ Ñ |ρ.im| :=by rw[Ὣ (ἰ (ĳ _) he)]; exact he
   have aay:Ñ |ρ.im| ≤ Ñ T:=ĥ (ἰ (ĳ _) he) um
   have:=î (Real.log_div_self_antitoneOn (Set.mem_Ici.mpr aej) (Set.mem_Ici.mpr (aej.trans aay)) aay) ya
   have abh:=azz ρ awl tu ((ğ _ _).trans wz.le); rw[Ὢ] at abh; linarith
 have ev:=(((Ę (max 2 (Ù 1))).and
  ((tendsto_rpow_atTop (by linarith:0<(1:ℝ)-θ₁)).eventually_ge_atTop (max (max 2 ahp) (Ù (24*Ù 1*M+1))))).and
  ((𝔞 hθ₁.2 (64*V)).and (𝔞 (by norm_num:(1:ℝ)/2<2/3) 48)))
 obtain ⟨X,hX⟩:=ev.exists_forall_of_atTop
 rw[eventually_atTop]; refine ⟨max ⌈X⌉₊ 2,λ x hx ↦ ?_⟩
 have hxX:X ≤ (x:ℝ):=(Ϡ X).trans (by exact_mod_cast le_trans (le_max_left _ _) hx)
 obtain ⟨⟨hxe,anx⟩,hE3,hE4⟩:=hX (x:ℝ) hxX
 set k:ℝ:=(x:ℝ); set T:=k^(1-θ₁); set h:=k^((2:ℝ)/3)
 have a3v:2 ≤ k:=(ğ _ _).trans hxe; have Q:0<k:=by linarith
 have hT2:2 ≤ T:=((ğ _ _).trans (ğ _ _)).trans anx
 have awo:ahp ≤ T:=((ļ _ _).trans (ğ _ _)).trans anx
 have ua:0<T:=by linarith
 have hTx:T ≤ k:=(ĺ (by linarith) (by linarith:1-θ₁ ≤ 1)).trans_eq (Ϸ k)
 have hhx:h ≤ k:=(ĺ (by linarith) (by norm_num:(2:ℝ)/3 ≤ 1)).trans_eq (Ϸ k)
 have hh0:0<h:=Ἆ Q _
 have a8e:1 ≤ Ñ k:=by rw[Ὣ Q]; exact (ļ _ _).trans hxe
 have as4:24*Ù 1*M+1 ≤ Ñ T:=by rw[Ὣ ua]; exact (ļ _ _).trans anx
 have as9:0 ≤ M:=ļ _ _
 have apv:1 ≤ Ñ T:=by linarith[show 0 ≤ 24*Ù 1*M by positivity]
 have hLT:Ñ T=(1-θ₁)*Ñ k:=oj Q _
 set F:=(𝔠 T).toFinset with hF; set m:ℂ → ℝ:=λ ρ ↦ (Ï Î ρ:ℝ)
 set η:=K*Ñ (Ñ T)/Ñ T; set S:=∑ ρ∈F,m ρ*k^(ρ.re-1); set J:=⌈Ñ k⌉₊
 have a3y:(J:ℝ) ≤ 6*Ñ T:=by rw[hLT]; nlinarith[ἳ (show 0 ≤ Ñ k by linarith),show (1:ℝ)/3 ≤ 1-θ₁ by linarith]
 have hNj:∀ j∈(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   k^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ ≤ M*(1/Ñ T^3):=λ j hj ↦ by
  rw[ú] at hj; set σ:ℝ:=(j:ℝ)/J
  have abi:σ ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast (ŏ.mp hj.1).le) (by positivity)
  have hN:=hCD σ T hT2
  have arl:{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}=↑(F.filter (λ ρ ↦ σ ≤ ρ.re)):=by
   ext ρ; simp only[o1,ῂ,hF,Ğ,Ὄ,Set.mem_ofPred_eq]; tauto
  rw[arl,th] at hN
  have hN':∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ M*(T^(A*(1-σ))*Ñ T^B):=hN.trans (by
   have hTA:T^(A₀*(1-σ)) ≤ T^(A*(1-σ)):=ĺ (by linarith) (ą (ğ _ _) (by linarith))
   have hTB:Ñ T^B₀ ≤ Ñ T^B:=ĺ apv (ğ _ _)
   calc C₀*T^(A₀*(1-σ))*Ñ T^B₀ ≤ M*T^(A₀*(1-σ))*Ñ T^B₀:=ą (ą (ğ _ _) (by positivity)) (by positivity)
    _ ≤ M*(T^(A*(1-σ))*Ñ T^B):=by rw[ϋ]; exact î (Ď hTA hTB (by positivity) (by positivity)) as9)
  have anu:k^(σ-1)*T^(A*(1-σ))*Ñ T^B ≤ 1/Ñ T^3:=by
   set L:=Ñ (Ñ T) with hL
   have vc:0 ≤ L:=ĵ apv
   have W:0<Ñ T:=by linarith
   have a3t:1/Ñ T^3=Ù (-(3*L)):=by rw[ὸ,← ϛ W,← hL,← Ο]; push_cast; rw[ώ]
   rw[ἂ Q,ἂ ua,ἂ W,← hL,← Į,← Į,a3t,Ŏ]
   have h1:K*L ≤ (1-σ)*Ñ T:=by
    have:K*L/Ñ T ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith
    rwa[ĕ W] at this
   have h2:0 ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith[Ū (Ģ ya vc) W.le]
   have h3:Ñ T ≤ Ñ k:=by rw[hLT]; nlinarith
   have h5:δ*(K*L) ≤ δ*((1-σ)*Ñ k):=î (h1.trans (î h3 h2)) hδ.le
   have h6:δ*K=B+3:=by dsimp[K]; field_simp
   rw[hLT] at *; nlinarith
  calc k^(σ-1)*∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ k^(σ-1)*(M*(T^(A*(1-σ))*Ñ T^B)):=î hN' (by positivity)
   _=M*(k^(σ-1)*T^(A*(1-σ))*Ñ T^B):=by ring
   _ ≤ M*(1/Ñ T^3):=î anu as9
 have bdx:S ≤ 1/4:=by
  have hsum:=đ hNj; rw[ķ,Ł] at hsum
  have awp:(((Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)).card:ℝ) ≤ J:=by exact_mod_cast (nh _ _).trans (by simp)
  have hS1:S ≤ Ù 1*((J:ℝ)*(M*(1/Ñ T^3))):=
   (alo F m (λ _ ↦ Ĝ _) (by linarith) (Nat.ceil_pos.mpr (by linarith)) (Ϡ _)
    (λ ρ s8 ↦ let a:=(Ğ _).mp s8; ⟨a.2.1.le,hZ' T awo ρ a,ἄ a.1⟩)).trans
   (î (hsum.trans (ą awp (by positivity))) (ĳ 1).le)
  have hS2:Ù 1*((J:ℝ)*(M*(1/Ñ T^3))) ≤ 6*Ù 1*M/Ñ T^2:=
   (î (ą a3y (by positivity)) (ĳ 1).le).trans (ϐ (by field_simp))
  have:6*Ù 1*M/Ñ T^2 ≤ 1/4:=by rw[ĕ (by positivity)]; nlinarith[ĳ 1]
  linarith
 set Z:ℝ → ℂ:=λ y ↦ ∑ ρ∈F,(Ï Î ρ:ℂ)*(y:ℂ)^ρ/ρ
 have hEF:∀ y:ℝ,2 ≤ y → T ≤ y → ‖((Ö y:ℝ):ℂ)-(y:ℂ)+Z y‖ ≤ V*y*Ñ y^2/T:=λ y hy hTy ↦ by
  have:=hCE y T hy hT2 hTy
  rw[show {ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}=↑F by rw[rf]; rfl,th] at this
  exact this.trans (ř (ą (ą (ğ _ _) (by linarith)) (ĩ _)) ua.le)
 have awr:‖Z (k+h)-Z k‖ ≤ h*S:=by
  dsimp[Z]; rw[← Ἡ,Ħ]
  refine (ŀ _ _).trans (đ λ ρ s8 ↦ ?_)
  have a:=(Ğ _).mp s8
  have hb:=acd Q (by linarith:k ≤ k+h) (λ h0 ↦ by simp[h0] at a; exact lt_irrefl _ a.2.1) (ἄ a.1).le
  rw[show (Ï Î ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ-(Ï Î ρ:ℂ)*(k:ℂ)^ρ/ρ=
   (Ï Î ρ:ℂ)*((((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ) by ring,ĉ,ὴ]
  simp only[𝕾] at hb
  calc (m ρ)*‖(((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ‖ ≤ m ρ*(h*k^(ρ.re-1)):=î hb (Ĝ _)
   _=h*(m ρ*k^(ρ.re-1)):=by ring
 have apw:Ñ (k+h) ≤ 2*Ñ k:=by
  have:=ĥ (by linarith:0<k+h) (by nlinarith:k+h ≤ k*k); rw[Ļ Q.ne' Q.ne'] at this; linarith
 have hxT:k/T=k^θ₁:=by rw[𝔣 (by positivity),← œ Q]; norm_num
 have av7:V*(k+h)*Ñ (k+h)^2/T+V*k*Ñ k^2/T ≤ h/4:=by
  have h0:0 ≤ Ñ (k+h):=ĵ (by linarith); have hC0:0 ≤ V:=ļ _ _
  have h3:V*(2*k)*(2*Ñ k)^2/T=8*V*(k^θ₁*Ñ k^2):=by rw[← hxT]; field_simp; ring
  have h1:=ř (Ď (î (by linarith:k+h ≤ 2*k) hC0) (Ĉ h0 apw 2) (ĩ _) (by positivity)) ua.le
  have h2:=ř (Ď (î (by linarith:k ≤ 2*k) hC0) (by nlinarith:Ñ k^2 ≤ (2*Ñ k)^2) (ĩ _) (by positivity)) ua.le
  rw[h3] at h1 h2; linarith
 have bdy:h/2 ≤ Ö (k+h)-Ö k:=by
  set D:=Ö (k+h)-Ö k-h
  have hD:|D| ≤ V*(k+h)*Ñ (k+h)^2/T+V*k*Ñ k^2/T+h*S:=by
   rw[← Ě,← Ĺ,show ((D:ℝ):ℂ)=(((Ö (k+h):ℝ):ℂ)-((k+h:ℝ):ℂ)+Z (k+h))-(((Ö k:ℝ):ℂ)-(k:ℂ)+Z k)-(Z (k+h)-Z k) by dsimp[D]; push_cast; ring]
   exact (Ũ _ _).trans (Ŝ ((Ũ _ _).trans (Ŝ (hEF (k+h) (by linarith) (by linarith)) (hEF k a3v hTx))) awr)
  have:=𝕲 D; nlinarith
 have wu:Ö (k+h)-𝔳 (k+h) ≤ h/8:=(Chebyshev.psi_sub_theta_le (by linarith)).trans (by
  have zr:√(k+h) ≤ 2*k^(1/2:ℝ):=by
   rw[Ἵ]; exact (ϲ (by linarith) (by linarith:k+h ≤ 4*k) (by norm_num)).trans_eq
    (by rw[Ϝ (by norm_num) Q.le,show (4:ℝ)^(1/2:ℝ)=2 by rw[show (4:ℝ)=2^(2:ℝ) by norm_num,← Ε (by norm_num)]; norm_num])
  have:2*√(k+h)*Ñ (k+h) ≤ 2*(2*k^(1/2:ℝ))*(2*Ñ k):=Ď (by linarith) apw (ĵ (by linarith)) (by positivity)
  nlinarith[show 0 ≤ k^(1/2:ℝ) by positivity])
 have awt:𝔳 (x:ℝ)<𝔳 (k+h):=by linarith[Chebyshev.theta_le_psi k]
 have ⟨p,Y,hnp,hpy⟩:∃ p:ℕ,p.Prime∧x<p∧(p:ℝ) ≤ k+h:=by
  by_contra hno; push Not at hno
  refine lt_irrefl _ (awt.trans_le ?_)
  unfold 𝔳; rw[Nat.floor_natCast]
  refine Ŷ (λ p Y ↦ ?_) (λ p Y _ ↦ ĵ (by exact_mod_cast (ú.mp Y).2.one_lt.le))
  simp only[ú,ᾬ] at Y ⊢
  refine ⟨⟨Y.1.1,?_⟩,Y.2⟩
  by_contra v7; push Not at v7
  exact absurd ((϶ (by linarith)).mp Y.1.2) (not_le.mpr (hno p Y.2 v7))
 refine ⟨p,Y,hnp,?_⟩
 have G:((p-x:ℕ):ℝ)^3 ≤ (k^((2:ℝ)/3))^3:=pow_le_pow_left₀ (Ĝ _) (by rw[Nat.cast_sub hnp.le]; linarith) 3
 rw[← Real.rpow_natCast (k^_),← Ε Q.le] at G
 norm_num at G; dsimp only[k] at G; exact_mod_cast G
end È
end
section
namespace É
open Complex Finset
open scoped Real
noncomputable def æ (x:ℝ):ℂ:=ϙ (((2*π*x:ℝ):ℂ)*I)
lemma Η (x:ℝ):‖æ x‖=1:=k9 _
lemma Ř (x y:ℝ):æ (x+y)=æ x*æ y:=by
 unfold æ; rw[ ←  ῐ]; congr 1; push_cast; ring
lemma Ὂ (k:ℤ):æ k=1:=by
 unfold æ
 have:(((2*π*(k:ℝ):ℝ):ℂ)*I)=(k:ℂ)*(2*π*I):=by push_cast; ring
 rw[this,Complex.exp_int_mul_two_pi_mul_I]
lemma ahq (x:ℝ) (k:ℤ):æ (x+k)=æ x:=by
 rw[Ř,Ὂ,ĝ]
lemma Θ (x:ℝ):æ (-x)=(Ø ℂ) (æ x):=by
 unfold æ
 rw[ ←  m2,ὶ,lr,n1]
 congr 1; push_cast; ring
lemma az7 (d:ℝ):æ d=(Ő (2*π*d):ℂ)+(ľ (2*π*d):ℂ)*I:=by
 unfold æ; rw[Complex.exp_mul_I, ←  Ť, ←  ť]
lemma ᾎ {x y:ℝ} (d:0<x) (q:x ≤ y) (j:y<π):
  Ő y/ľ y ≤ Ő x/ľ x:=by
 have k:0<ľ x:=Ὰ d (by linarith)
 have c:0<ľ y:=Ὰ (by linarith) j
 rw[ħ c k]
 have h:=Real.sin_nonneg_of_nonneg_of_le_pi (ᾠ.mpr q) (by linarith)
 rw[Real.sin_sub] at h
 linarith
lemma an2 {x:ℝ} (j:0<x) (d:x ≤ π/2):0 ≤ Ő x/ľ x:=
 Ū (Real.cos_nonneg_of_mem_Icc ⟨by linarith,d⟩)
  (Ὰ j (by linarith[Ŗ])).le
lemma an3 {x:ℝ} (g:0<x) (j:x ≤ π/2):Ő x/ľ x ≤ 1/x:=by
 have u:0<ľ x:=Ὰ g (by linarith[Ŗ])
 rw[ħ u g]
 rcases ῧ j with h | h
 ·rw[h,Real.cos_pi_div_two]; simp[Real.sin_pi_div_two]
 ·have k:0<Ő x:=Real.cos_pos_of_mem_Ioo ⟨by linarith,h⟩
  have:=Real.lt_tan g h
  rw[Real.tan_eq_sin_div_cos,Ά k] at this
  linarith
lemma ahr {d:ℝ} (x:ľ (π*d)≠0):
  ((-1/2:ℂ)+((-(Ő (π*d)/ľ (π*d))/2:ℝ):ℂ)*I)*(æ d-1)=1:=by
 rw[az7]
 have k:2*π*d=2*(π*d):=by ring
 rw[k,Real.cos_two_mul,Real.sin_two_mul]
 set s:=ľ (π*d)
 set c:=Ő (π*d)
 have j:s^2+c^2=1:=Real.sin_sq_add_cos_sq _
 apply Ὥ
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  ring
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  linear_combination (-2*c:ℝ)*j
lemma apx (κ:ℕ → ℝ) (z:ℕ → ℂ) (ñ:∀ j,‖z j‖=1) (K:ℕ)
  (k:∀ j,j+1<K+1 → κ j ≤ κ (j+1)):
  ‖∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+(κ 0:ℂ)*z 0‖
    ≤  κ K-κ 0:=by
 induction K with
 | zero=>
  rw[Α,norm_le_zero_iff,Finset.sum_range_one]; ring
 | succ K ih=>
  have q:=ih (λ j A ↦ k j (by omega))
  have B:=k K (by omega)
  rw[ἱ]
  have e:∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)+
    (κ (K+1):ℂ)*(z (K+1+1)-z (K+1))-(κ (K+1):ℂ)*z (K+1+1)+
    (κ 0:ℂ)*z 0=
    (∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+
     (κ 0:ℂ)*z 0)+((κ K-κ (K+1):ℝ):ℂ)*z (K+1):=by
   push_cast; ring
  rw[e]
  refine (Ś _ _).trans ?_
  rw[ĉ,ñ,ĝ,Ĺ,Ě,abs_of_nonpos (by linarith)]
  linarith
lemma adx (φ:ℕ → ℝ) (K:ℕ) {δ:ℝ} (X:0<δ) (zn:δ ≤ 1/2)
  (hd:∀ j<K,δ ≤ φ (j+1)-φ j∧φ (j+1)-φ j ≤ 1-δ)
  (V:∀ j,j+1<K → φ (j+1)-φ j ≤ φ (j+2)-φ (j+1)):
  ‖∑ j∈Ó (K+1),æ (φ j)‖ ≤ 1+2*(Ő (π*δ)/ľ (π*δ)):=by
 have G:0<π*δ:=Ŭ Ŗ X
 have N:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have Y:=an2 G N
 rcases ό K with rfl | hK
 ·simp[Η]; linarith
 set d:ℕ → ℝ:=λ j ↦ φ (j+1)-φ j with L
 set B:ℝ:=Ő (π*δ)/ľ (π*δ)
 set κ:ℕ → ℝ:=λ j ↦ -(Ő (π*d j)/ľ (π*d j))/2 with hκ
 set z:ℕ → ℂ:=λ j ↦ æ (φ j) with H
 have E:∀ j,‖z j‖=1:=λ j ↦ Η _
 have D:∀ j<K,π*δ ≤ π*d j∧π*d j ≤ π-π*δ:=by
  intro j q
  obtain ⟨F,M⟩:=hd j q
  constructor
  ·exact î F Ŗ.le
  ·have:=î M Ŗ.le; linarith
 have S:∀ j<K,ľ (π*d j)≠0:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  exact (Ὰ (by linarith) (by linarith)).ne'
 have J:∀ j<K,-B/2 ≤ κ j∧κ j ≤ B/2:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  have u1:Ő (π*d j)/ľ (π*d j) ≤ B:=
   ᾎ G F (by linarith)
  have u2:Ő (π-π*δ)/ľ (π-π*δ) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) M (by linarith)
  rw[Real.cos_pi_sub,Real.sin_pi_sub,ᾧ] at u2
  simp only[hκ]
  constructor <;> linarith
 have O:∀ j,j+1<K → κ j ≤ κ (j+1):=by
  intro j q
  obtain ⟨F,_⟩:=D j (by omega)
  obtain ⟨_,W⟩:=D (j+1) q
  have hm:=V j q
  have:Ő (π*d (j+1))/ľ (π*d (j+1)) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) (î (by simpa [L] using hm)
    Ŗ.le) (by linarith)
  simp only[hκ]; linarith
 have Q:∀ j<K,z j=((-1/2:ℂ)+(κ j:ℂ)*I)*(z (j+1)-z j):=by
  intro j q
  have U:z (j+1)=z j*æ (d j):=by
   simp only[H,L]; rw[ ←  Ř]; congr 1; ring
  rw[U,show z j*æ (d j)-z j=z j*(æ (d j)-1) by ring,mul_left_comm,
   ahr (S j q),ĝ]
 obtain ⟨k,rfl⟩:∃ k,K=k+1:=⟨K-1,by omega⟩
 have hA:∑ j∈Ó (k+1),(-1/2:ℂ)*(z (j+1)-z j)=
   (-1/2:ℂ)*(z (k+1)-z 0):=by
  rw[ ←  Ħ,r6 (λ j ↦ z j)]
 have P:∑ j∈Ó (k+1),z j=(-1/2:ℂ)*(z (k+1)-z 0)+
   I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[û rfl (λ j q ↦ Q j (ŏ.mp q)), ←  hA,Ħ,
    ←  ἁ]
  exact û rfl (λ j _ ↦ by ring)
 have C:∑ j∈Ó (k+1+1),z j=
   z (k+1)+(-1/2:ℂ)*(z (k+1)-z 0)+
    I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[ἱ,P]; ring
 have Z:=apx κ z E k (λ j q ↦ O j q)
 set T:=∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j)
 have hT:‖T‖ ≤ (κ k-κ 0)+|κ k|+|κ 0|:=by
  have e:T=(T-(κ k:ℂ)*z (k+1)+(κ 0:ℂ)*z 0)+(κ k:ℂ)*z (k+1)-
    (κ 0:ℂ)*z 0:=by ring
  rw[e]
  refine (Ũ _ _).trans ?_
  refine (Ŝ (Ś _ _) ì).trans ?_
  rw[ĉ,ĉ,E,E,ĝ,ĝ,Ĺ,Ĺ,
   Ě,Ě]
  linarith
 rw[H] at C
 simp only at C
 rw[C]
 have e2:æ (φ (k+1))+(-1/2:ℂ)*(æ (φ (k+1))-æ (φ 0))=
   (1/2:ℂ)*æ (φ (k+1))+(1/2:ℂ)*æ (φ 0):=by ring
 rw[e2]
 refine (Ś _ _).trans ?_
 refine (Ŝ (Ś _ _) ì).trans ?_
 rw[ĉ,ĉ,ĉ,Η,Η,ᾱ]
 have F:‖(1/2:ℂ)‖=1/2:=by norm_num
 rw[F]
 obtain ⟨a1,a2⟩:=J k (by omega)
 obtain ⟨b1,b2⟩:=J 0 (by omega)
 have:(κ k-κ 0)+|κ k|+|κ 0| ≤ 2*B:=by
  rcases abs_cases (κ k) with ⟨h,_⟩ | ⟨h,_⟩ <;>
  rcases abs_cases (κ 0) with ⟨h',_⟩ | ⟨h',_⟩ <;> linarith
 linarith
lemma arp {δ:ℝ} (k:0<δ) (x:δ ≤ 1/2):
  1+2*(Ő (π*δ)/ľ (π*δ)) ≤ 2/δ:=by
 have c:0<π*δ:=Ŭ Ŗ k
 have j:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have h:=an3 c j
 have q:3<π:=ᾝ
 have w:1/(π*δ) ≤ 1/(3*δ):=Ἴ (by positivity) (by nlinarith)
 have B:2/δ-(1+2*(1/(3*δ)))=(4/3-δ)/δ:=by field_simp; ring
 have A:0 ≤ (4/3-δ)/δ:=Ū (by linarith) k.le
 linarith
lemma 𝓿 (φ:ℕ → ℝ) {A B:ℕ} (J:A ≤ B) {δ:ℝ} (F:0<δ) (E:δ ≤ 1/2)
  (k:ℤ) (K:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (H:∀ n,A ≤ n → n+1<B → φ (n+1)-φ n ≤ φ (n+2)-φ (n+1)):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 set ψ:ℕ → ℝ:=λ j ↦ φ (A+j)-k*(A+j:ℕ)
 have D:=adx ψ (B-A) F E
  (by
   intro j G
   obtain ⟨O,N⟩:=K (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have e:A+(j+1)=A+j+1:=by ring
   rw[e]; constructor <;> linarith)
  (by
   intro j G
   have h:=H (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have L:A+(j+1)=A+j+1:=by ring
   have M:A+(j+2)=A+j+2:=by ring
   rw[L,M]; linarith)
 have C:∑ n∈Icc A B,æ (φ n)=∑ j∈Ó (B-A+1),æ (ψ j):=by
  rw[ ←  Ὡ,ᾅ]
  rw[show B+1-A=B-A+1 by omega]
  refine û rfl (λ j _ ↦ ?_)
  simp only[ψ]
  rw[ro,show (-( (k:ℝ)*((A+j:ℕ):ℝ)))=(((-(k*(A+j:ℕ)):ℤ)):ℝ) by
   push_cast; ring,ahq]
 rw[C]
 exact D.trans (arp F E)
lemma ady (φ:ℕ → ℝ) {A B:ℕ} (j:A ≤ B) {δ:ℝ} (G:0<δ)
  (F:δ ≤ 1/2) (k:ℤ)
  (E:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (D:∀ n,A ≤ n → n+1<B → φ (n+2)-φ (n+1) ≤ φ (n+1)-φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 have g:=𝓿 (λ n ↦ -φ n) j G F (-k-1)
  (by
   intro n C q
   obtain ⟨a,b⟩:=E n C q
   push_cast; constructor <;> linarith)
  (by intro n C q; have:=D n C q; linarith)
 have e:∑ n∈Icc A B,æ (-φ n)=(Ø ℂ) (∑ n∈Icc A B,æ (φ n)):=by
  rw[Ἔ]; exact û rfl (λ n _ ↦ Θ _)
 rw[e,Ἂ] at g
 exact g
def Ă (φ:ℕ → ℝ) (n:ℕ):ℝ:=φ (n+1)-φ n
lemma ᾏ (φ:ℕ → ℝ) {A B:ℕ} {f:ℝ}
  (q:∀ n,A ≤ n → n+2 ≤ B → f ≤ Ă φ (n+1)-Ă φ n):
  ∀ j n,A ≤ n → n+j+1 ≤ B → (j:ℝ)*f ≤ Ă φ (n+j)-Ă φ n:=by
 intro j
 induction j with
 | zero=>intro n _ _; simp
 | succ j ih=>
  intro n k x
  have C:=ih n k (by omega)
  have D:=q (n+j) (by omega) (by omega)
  rw[show n+(j+1)=n+j+1 by ring]
  push_cast; linarith
lemma zo (G:Finset ℕ) (f:G.Nonempty)
  (g:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G):
  G=Icc (G.min' f) (G.max' f):=by
 ext n
 constructor
 ·intro d
  exact ē.mpr ⟨G.min'_le n d,G.le_max' n d⟩
 ·intro d
  rw[ē] at d
  exact g _ (G.min'_mem f) _ (G.max'_mem f) n d.1 d.2
lemma 𝓤 (s:Finset ℕ) (φ:ℕ → ℝ):‖∑ n∈s,æ (φ n)‖ ≤ s.card:=by
 refine (ŀ _ _).trans ?_
 simp[Η]
lemma aeo (G:Finset ℕ) (c:ℝ) (E:0 ≤ c)
  (h:∀ a∈G,∀ b∈G,a ≤ b → (b:ℝ)-a ≤ c):(G.card:ℝ) ≤ c+1:=by
 rcases G.eq_empty_or_nonempty with B | f
 ·rw[B]; simp; linarith
 have k:G.min' f ≤ G.max' f:=G.min'_le _ (G.max'_mem f)
 have C:G ⊆ Icc (G.min' f) (G.max' f):=λ n z ↦ 
  ē.mpr ⟨G.min'_le n z,G.le_max' n z⟩
 have A:=Ž C
 rw[Ὤ] at A
 have H:=h _ (G.min'_mem f) _ (G.max'_mem f) k
 have J:((G.max' f+1-G.min' f:ℕ):ℝ)=(G.max' f:ℝ)-G.min' f+1:=by
  rw[ὁ (by omega)]; push_cast; ring
 have D:(G.card:ℝ) ≤ ((G.max' f+1-G.min' f:ℕ):ℝ):=by exact_mod_cast A
 linarith
lemma 𝓘             (φ : ℕ → ℝ) {A B : ℕ} (hAB : A + 1 ≤ B) {lam δ : ℝ} (vu   : 0 < lam)
    (uf : 0 < δ) (zn  : δ ≤ 1 / 2)
    (Z : ∀ n, A ≤ n → n + 2 ≤ B → lam ≤ Ă φ (n + 1) - Ă φ n) :
    ‖∑ n ∈ Icc A B, æ (φ n)‖ ≤
      1 + (Ă φ (B - 1) - Ă φ A + 2) * (2 * δ / lam + 1 + 2 / δ) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have R := ᾏ    φ Z
  have D : ∀ n m, A ≤ n → n ≤ m → m ≤ j → Ă φ n ≤ Ă φ m := by
    intro n m C O hm
    have := R (m - n) n C (by omega)
    rw [show n + (m - n) = m by omega] at this
    have : (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) * lam := by positivity
    linarith
  set κ : ℕ → ℤ := λ n ↦  ⌊Ă φ n + δ⌋ with hκ
  have E   : ∀ n m, A ≤ n → n ≤ m → m ≤ j → κ n ≤ κ m := by
    intro n m C O hm
    exact Int.floor_le_floor (by linarith [D n m C O hm])
  have H : ∀ n, (κ n : ℝ) ≤ Ă φ n + δ ∧ Ă φ n + δ < κ n + 1 := λ n ↦ 
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [Finset.sum_Icc_succ_top (by omega), ← Finset.sum_fiberwise_of_maps_to
    (g := κ) (t := Icc (κ A) (κ j)) (by
      intro n C
      rw [Finset.mem_Icc] at C ⊢
      exact ⟨E   A n ì C.1 C.2, E   n j C.1 C.2 ì⟩)]
  set W : ℝ := 2 * δ / lam + 1 + 2 / δ
  have yu   : ∀ k : ℤ, ‖∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ ≤ W := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not _ (λ n ↦  Ă φ n < k + δ)]
    refine (norm_add_le _ _).trans ?_
    rw [Finset.filter_filter, Finset.filter_filter]
    set Y := (Icc A j).filter (λ n ↦  κ n = k ∧ Ă φ n < k + δ)
    set Gg := (Icc A j).filter (λ n ↦  κ n = k ∧ ¬ Ă φ n < k + δ)
    have U : ‖∑ n ∈ Y, æ (φ n)‖ ≤ 2 * δ / lam + 1 := by
      refine (𝓤                  _ _).trans ?_
      refine aeo               Y (2 * δ / lam) (by positivity) ?_
      intro a K b Q X
      simp only [Y, Finset.mem_filter, Finset.mem_Icc] at K Q
      have hg := R (b - a) a K.1.1 (by omega)
      rw [show a + (b - a) = b by omega, Nat.cast_sub X] at hg
      have x1  := (H a).1
      rw [K.2.1] at x1 
      have hk2 := Q.2.2
      rw [le_div_iff₀ vu  ]; linarith
    have hg : ‖∑ n ∈ Gg, æ (φ n)‖ ≤ 2 / δ := by
      rcases Gg.eq_empty_or_nonempty with he | J 
      · rw [he]; simp; positivity
      have y7    : ∀ a ∈ Gg, ∀ b ∈ Gg, ∀ m, a ≤ m → m ≤ b → m ∈ Gg := by
        intro a K b U m M V
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at K U ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have := E   a m K.1.1 M (by omega)
          have := E   m b (by omega) V U.1.2
          omega
        · have := D a m K.1.1 M (by omega)
          intro v7 ; exact K.2.2 (by linarith)
      rw [zo            Gg J  y7   ]
      have S : Gg.min' J  ≤ Gg.max' J  := Gg.min'_le _ (Gg.max'_mem J )
      have T   : ∀ n, Gg.min' J  ≤ n → n ≤ Gg.max' J  → n ∈ Gg := λ n P Z ↦ 
        y7    _ (Gg.min'_mem J ) _ (Gg.max'_mem J ) n P Z
      refine 𝓿           φ S uf zn  k ?_ ?_
      · intro n P L
        have C := T   n P L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := H n
        rw [C.2.1] at this
        change k + δ ≤ Ă φ n ∧ Ă φ n ≤ k + 1 - δ
        constructor
        · push Not at C; exact C.2.2
        · linarith [this.2]
      · intro n P L
        have C := T   (n + 1) (by omega) L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := D n (n + 1) (by have := (T   n P (by omega)); simp only [Gg,
          Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1) (by omega) C.1.2
        simpa [Ă] using this
    linarith
  have a8l    : (((Icc (κ A) (κ j)).card : ℕ) : ℝ) ≤ Ă φ j - Ă φ A + 2 := by
    rw [Int.card_Icc]
    have hle : κ A ≤ κ j := E   A j ì (by omega) ì
    have h0 : (0 : ℤ) ≤ κ j + 1 - κ A := by omega
    have : (((κ j + 1 - κ A).toNat : ℕ) : ℝ) = ((κ j + 1 - κ A : ℤ) : ℝ) := by
      have := congrArg (λ z : ℤ ↦  (z : ℝ)) (Int.toNat_of_nonneg h0)
      exact_mod_cast this
    rw [this]; push_cast
    have a1 := (H A).2
    have a2 := (H j).1
    linarith
  have hW : 0 ≤ W := by positivity
  calc ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n) + æ (φ (j + 1))‖
      ≤ ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ + 1 := by
        refine (norm_add_le _ _).trans ?_; rw [Η     ]
    _ ≤ (∑ k ∈ Icc (κ A) (κ j), W) + 1 := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (λ k _ ↦  yu   k))
    _ = ((Icc (κ A) (κ j)).card : ℝ) * W + 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ă φ j - Ă φ A + 2) * W + 1 := by gcongr
    _ = _ := by ring
lemma afg (φ:ℕ → ℝ) {A B:ℕ} (G:A+1 ≤ B) {C:ℝ} (E:0<C)
  (L:∀ n,A ≤ n → n+2 ≤ B → C ≤ Ă φ (n+1)-Ă φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ (Ă φ (B-1)-Ă φ A+2)*(6+4/å C):=by
 have U:0 ≤ Ă φ (B-1)-Ă φ A:=by
  have:=ᾏ φ L (B-1-A) A ì (by omega)
  rw[show A+(B-1-A)=B-1 by omega] at this
  have:(0:ℝ) ≤ ((B-1-A:ℕ):ℝ)*C:=by positivity
  linarith
 have F:0<å C:=ὀ.mpr E
 have S:å C^2=C:=ᾲ E.le
 have J:∃ δ:ℝ,0<δ∧δ ≤ 1/2∧2*δ/C+1+2/δ ≤ 5+4/å C:=by
  by_cases K:C ≤ 1/4
  ·refine ⟨å C,F, ?_, ?_⟩
   ·rw[show (1/2:ℝ)=å (1/4) by
     rw[show (1/4:ℝ)=(1/2)^2 by norm_num,ϰ (by norm_num)]]
    exact ϝ K
   ·have Q:=ὧ E.le
    have:2*å C/C=2/å C:=by
     rw[div_eq_div_iff E.ne' F.ne']; linear_combination 2*Q
    rw[this]
    have:4/å C=2/å C+2/å C:=by ring
    linarith
  ·push Not at K
   refine ⟨1/2,by norm_num,ì, ?_⟩
   have R:1/å C ≤ 4:=by
    rw[ĕ F]
    have:(1/4:ℝ) ≤ å C:=by
     rw[show (1/4:ℝ)=å (1/16) by
      rw[show (1/16:ℝ)=(1/4)^2 by norm_num,ϰ (by norm_num)]]
     exact ϝ (by linarith)
    linarith
   have H:2*(1/2)/C=(1/å C)*(1/å C):=by
    rw[div_mul_div_comm,Œ,ὧ E.le]; ring
   rw[H]
   have:(1/å C)*(1/å C) ≤ 4*(1/å C):=
    ą R (by positivity)
   have e:4/å C=4*(1/å C):=by ring
   have O:2/(1/2:ℝ)=4:=by norm_num
   rw[e,O]; linarith
 obtain ⟨δ,P,M,T⟩:=J
 have:=𝓘 φ G E P M L
 have V:0 ≤ 4/å C:=by positivity
 calc ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(2*δ/C+1+2/δ):=
       this
  _ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(5+4/å C):=by gcongr
  _ ≤ _:=by nlinarith
lemma yx (f:ℕ → ℂ) {A B H r:ℕ} (q:H ≤ A) (v:r<H)
  (k:∀ n,(n<A∨B<n) → f n=0):
  ∑ m∈Icc (A+1-H) B,f (m+r)=∑ n∈Icc A B,f n:=by
 rw[ ←  Ὡ, ←  Ὡ,Finset.sum_Ico_add']
 symm
 apply Finset.sum_subset
 ·intro n j
  simp only[Ἳ] at j ⊢
  omega
 ·intro n _ j
  apply k
  simp only[Ἳ] at j
  omega
lemma arq (z:ℕ → ℂ) {A B H:ℕ} (j:H ≤ A)
  (F:∀ n,(n<A∨B<n) → z n=0):
  (H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2 ≤ ((B+H-A:ℕ):ℝ)*
   ∑ r∈Ó H,∑ r'∈Ó H,
    ‖∑ m∈Icc (A+1-H) B,z (m+r)*(Ø ℂ) (z (m+r'))‖:=by
 set M:=Icc (A+1-H) B
 set v:ℕ → ℂ:=λ m ↦ ∑ r∈Ó H,z (m+r)
 have E:M.card=B+1-(A+1-H):=by simp only[M,Ὤ]
 have J:(H:ℂ)*∑ n∈Icc A B,z n=∑ m∈M,v m:=by
  simp only[v]
  rw[ϱ]
  rw[û rfl (λ r k ↦ yx z j (ŏ.mp k) F)]
  rw[ķ,Ἥ,Ł]
 have G:‖∑ m∈M,v m‖^2 ≤ (M.card:ℝ)*∑ m∈M,‖v m‖^2:=by
  calc ‖∑ m∈M,v m‖^2 ≤ (∑ m∈M,‖v m‖)^2:=by
        gcongr; exact ŀ _ _
   _ ≤ _:=sq_sum_le_card_mul_sum_sq
 have K:∀ m,(‖v m‖^2:ℝ)=(∑ r∈Ó H,∑ r'∈Ó H,
   z (m+r)*(Ø ℂ) (z (m+r'))).re:=by
  intro m
  have:v m*(Ø ℂ) (v m)=∑ r∈Ó H,∑ r'∈Ó H,
    z (m+r)*(Ø ℂ) (z (m+r')):=by
   simp only[v]; rw[Ἔ,ὕ]
  rw[ ←  this,ῦ]
  norm_cast
 have L:∑ m∈M,‖v m‖^2 ≤ ∑ r∈Ó H,∑ r'∈Ó H,
   ‖∑ m∈M,z (m+r)*(Ø ℂ) (z (m+r'))‖:=by
  simp_rw[K]
  rw[ ←  Complex.re_sum]
  rw[ϱ]
  simp_rw[ϱ (s:=M)]
  refine (ot _).trans ?_
  exact (ŀ _ _).trans (đ (λ r _ ↦ ŀ _ _))
 have e:(H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2=‖∑ m∈M,v m‖^2:=by
  rw[ ←  J,ĉ,ŝ,ὴ]
 have D:M.card ≤ B+H-A:=by rw[E]; omega
 rw[e]
 refine G.trans ?_
 have N:0 ≤ ∑ m∈M,‖v m‖^2:=ŧ (λ _ _ ↦ by positivity)
 calc (M.card:ℝ)*∑ m∈M,‖v m‖^2 ≤ ((B+H-A:ℕ):ℝ)*∑ m∈M,‖v m‖^2:=by
       gcongr
  _ ≤ _:=by gcongr
def Ὦ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ă φ (n+1)-Ă φ n
def ἐ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ὦ φ (n+1)-Ὦ φ n
lemma auo (u:ℕ → ℝ) {A:ℕ} {c:ℝ}:
  ∀ j,(∀ n,A ≤ n → n<A+j → u (n+1)-u n ≤ c) → u (A+j)-u A ≤ j*c:=by
 intro j
 induction j with
 | zero=>intro _; simp
 | succ j ih=>
  intro h
  have f:=ih (λ n f k ↦ h n f (by omega))
  have k:=h (A+j) (by omega) (by omega)
  rw[show A+(j+1)=A+j+1 by ring]
  push_cast; linarith
lemma ῶ (φ:ℕ → ℝ) (h m:ℕ):
  Ă (λ m ↦ φ (m+h)-φ m) m=∑ j∈Ó h,Ὦ φ (m+j):=by
 have:=r6 (λ j ↦ Ă φ (m+j)) h
 have e:∑ j∈Ó h,Ὦ φ (m+j)=∑ j∈Ó h,(Ă φ (m+(j+1))-Ă φ (m+j)):=by
  refine û rfl (λ j _ ↦ ?_)
  simp only[Ὦ]; rw[show m+(j+1)=m+j+1 by ring]
 rw[e,this]
 simp only[Ă]
 rw[show m+1+h=m+h+1 by ring]
 simp only[ŵ]
 ring
lemma 𝓠 (φ:ℕ → ℝ) (h n:ℕ):
  Ă (λ m ↦ φ (m+h)-φ m) (n+1)-Ă (λ m ↦ φ (m+h)-φ m) n=
   ∑ j∈Ó h,ἐ φ (n+j):=by
 rw[ῶ,ῶ, ←  Ἡ]
 refine û rfl (λ j _ ↦ ?_)
 simp only[ἐ]
 rw[show n+1+j=n+j+1 by ring]
lemma agg (φ:ℕ → ℝ) {A B:ℕ} (hAB:A ≤ B) {ν κ:ℝ} (hν:0<ν)
  (ars:ν^2 ≤ 1/2) (hκ:1 ≤ κ) (hA:2/ν ≤ A)
  (h3:∀ n,A ≤ n → n+3 ≤ B → ν^4 ≤ ἐ φ n∧ἐ φ n ≤ κ*ν^4):
  ‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ 
   22*κ*((B-A+1:ℕ):ℝ)^2*ν+22*((B-A+1:ℕ):ℝ)/ν^2:=by
 set N:ℕ:=B-A+1 with hN
 have bd0:ν ≤ 1:=by nlinarith
 have az8:1 ≤ 1/ν:=by rw[Ĥ hν]; linarith
 have bck:1 ≤ 1/ν^2:=by rw[Ĥ (by positivity)]; nlinarith
 have hN1:(1:ℝ) ≤ N:=by exact_mod_cast (show 1 ≤ N by omega)
 have agh:((Icc A B).card:ℝ)=N:=by
  rw[Ὤ,hN,show B+1-A=B-A+1 by omega]
 have hS:‖∑ n∈Icc A B,æ (φ n)‖ ≤ N:=by
  rw[ ←  agh]; exact 𝓤 _ _
 set H:ℕ:=⌈1/ν⌉₊ with hH
 have U:1/ν ≤ H:=Ϡ _
 have V:(H:ℝ) ≤ 2/ν:=by
  have:=ἳ (show 0 ≤ 1/ν by positivity)
  have:(2:ℝ)/ν=1/ν+1/ν:=by ring
  linarith
 have bcl:(1:ℝ) ≤ H:=az8.trans U
 have L:H ≤ A:=by exact_mod_cast V.trans hA
 by_cases Y:N<H
 ·
  have h1:(N:ℝ)<1/ν:=Nat.lt_ceil.mp Y
  have h2:1/ν ≤ 1/ν^2:=by
   rw[ħ hν (by positivity)]; nlinarith
  have hp:0 ≤ 22*κ*(N:ℝ)^2*ν:=by positivity
  have h3':(N:ℝ)*(1/ν^2) ≤ 22*N/ν^2:=by
   rw[ᾥ]; gcongr; linarith
  have hS2:‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ (N:ℝ)*(N:ℝ):=by
   rw[sq]; exact Ď hS hS (ċ _) (by positivity)
  have h4:(N:ℝ)*(N:ℝ) ≤ (N:ℝ)*(1/ν^2):=
   î (by linarith) (by positivity)
  linarith
 push Not at Y
 set J:ℝ:=10*N*κ*ν+11/ν^2 with M
 have bd1:0 ≤ J:=by positivity
 set z:ℕ → ℂ:=λ n ↦ if A ≤ n∧n ≤ B then æ (φ n) else 0 with ñ
 have xh:∀ n,(n<A∨B<n) → z n=0:=by
  intro n G; simp only[ñ]; rw[ã (by omega)]
 have hS':∑ n∈Icc A B,æ (φ n)=∑ n∈Icc A B,z n:=by
  refine û rfl (λ n G ↦ ?_)
  rw[ē] at G; simp only[ñ]; rw[ô G]
 set C:ℕ → ℕ → ℂ:=λ r E ↦ 
  ∑ m∈Icc (A+1-H) B,z (m+r)*(Ø ℂ) (z (m+E)) with hC
 have ate:∀ r E,E<r → r<H → 
   C r E=∑ n∈Icc A (B-(r-E)),æ (φ (n+(r-E))-φ n):=by
  intro r E hrr K
  set h:=r-E
  have e1:C r E=∑ m∈Icc (A+1-H) B,
    (λ n ↦ z (n+h)*(Ø ℂ) (z n)) (m+E):=by
   refine û rfl (λ m _ ↦ ?_)
   simp only
   rw[show m+E+h=m+r by omega]
  rw[e1,yx (λ n ↦ z (n+h)*(Ø ℂ) (z n)) L (by omega)
   (λ n G ↦ by simp only[xh n G,map_zero,ê])]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  ·intro n G; simp only[ē] at G ⊢; omega
  ·intro n G
   simp only[Ν,ē] at G
   rw[xh (n+h) (by omega),þ]
  ·intro n G
   simp only[ē] at G
   simp only[ñ]
   rw[ô (by omega),ô (by omega), ←  Θ, ←  Ř]
   ring_nf
 have az9:∀ r E,C r E=(Ø ℂ) (C E r):=by
  intro r E
  simp only[hC,Ἔ,ὶ,Complex.conj_conj]
  exact û rfl (λ m _ ↦ Ŵ _ _)
 have a0a:∀ r,r<H → ‖C r r‖ ≤ N:=by
  intro r K
  have:C r r=∑ n∈Icc A B,(λ n ↦ z n*(Ø ℂ) (z n)) n:=by
   rw[ ←  yx (λ n ↦ z n*(Ø ℂ) (z n)) L K
    (λ n G ↦ by simp only[xh n G,þ])]
  rw[this]
  refine (ŀ _ _).trans ?_
  have:∀ n∈Icc A B,‖z n*(Ø ℂ) (z n)‖ ≤ 1:=by
   intro n G
   rw[ē] at G
   simp only[ñ]; rw[ô G,ĉ,Ἂ,Η]; norm_num
  refine (đ this).trans ?_
  rw[ķ,Ł,ĝ,agh]
 have Q:∀ h,1 ≤ h → h<H → 
   ‖∑ n∈Icc A (B-h),æ (φ (n+h)-φ n)‖ ≤ J:=by
  intro h hh1 hhH
  set g:ℕ → ℝ:=λ m ↦ φ (m+h)-φ m with hg
  have bd2:1 ≤ J:=by
   have:0 ≤ 10*N*κ*ν:=by positivity
   have e:(11:ℝ)/ν^2=11*(1/ν^2):=by ring
   rw[M,e]; linarith
  by_cases P:A+1 ≤ B-h
  ·have h2:∀ n,A ≤ n → n+2 ≤ B-h → ν^4 ≤ Ă g (n+1)-Ă g n:=by
    intro n G hn2
    rw[hg,𝓠]
    have:∀ j∈Ó h,ν^4 ≤ ἐ φ (n+j):=λ j hj ↦ 
     (h3 (n+j) (by omega) (by have:=ŏ.mp hj; omega)).1
    have hs:=đ this
    rw[ķ,Ἥ,Ł] at hs
    have:(1:ℝ) ≤ h:=by exact_mod_cast hh1
    nlinarith[Ķ hν 4]
   have uf:0<ν^2:=by positivity
   have key:=𝓘 g P (Ķ hν 4) uf ars h2
   have hD:Ă g (B-h-1)-Ă g A ≤ N*(2*κ*ν^3):=by
    have ht:=auo (Ă g) (A:=A) (c:=h*(κ*ν^4)) (B-h-1-A) (by
     intro n G hn2
     rw[hg,𝓠]
     have:∀ j∈Ó h,ἐ φ (n+j) ≤ κ*ν^4:=λ j hj ↦ 
      (h3 (n+j) (by omega) (by have:=ŏ.mp hj; omega)).2
     have hs:=đ this
     rw[ķ,Ἥ,Ł] at hs
     exact hs)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at ht
    have hj:((B-h-1-A:ℕ):ℝ) ≤ N:=by
     rw[hN]; exact_mod_cast (by omega)
    have bd3:(h:ℝ)*ν ≤ 2:=by
     have:(h:ℝ) ≤ H:=by exact_mod_cast hhH.le
     have:=(Ĥ hν).mp (this.trans V); linarith
    have hc:0 ≤ (h:ℝ)*(κ*ν^4):=by positivity
    calc Ă g (B-h-1)-Ă g A ≤ ((B-h-1-A:ℕ):ℝ)*(h*(κ*ν^4)):=ht
     _ ≤ N*(h*(κ*ν^4)):=by gcongr
     _=N*(κ*ν^3)*(h*ν):=by ring
     _ ≤ N*(κ*ν^3)*2:=by gcongr
     _=_:=by ring
   have hw:2*ν^2/ν^4+1+2/ν^2 ≤ 5/ν^2:=by
    have e:2*ν^2/ν^4=2/ν^2:=by field_simp
    rw[e]
    have e2:(5:ℝ)/ν^2=2/ν^2+2/ν^2+1/ν^2:=by ring
    rw[e2]; linarith
   have hD0:0 ≤ Ă g (B-h-1)-Ă g A:=by
    have:=ᾏ g h2 (B-h-1-A) A ì (by omega)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at this
    have:(0:ℝ) ≤ ((B-h-1-A:ℕ):ℝ)*ν^4:=by positivity
    linarith
   have hw0:0 ≤ 2*ν^2/ν^4+1+2/ν^2:=by positivity
   calc ‖∑ n∈Icc A (B-h),æ (φ (n+h)-φ n)‖
      ≤  1+(Ă g (B-h-1)-Ă g A+2)*(2*ν^2/ν^4+1+2/ν^2):=key
    _ ≤ 1+(N*(2*κ*ν^3)+2)*(5/ν^2):=by gcongr
    _=1+10*N*κ*ν+10/ν^2:=by field_simp; ring
    _ ≤ J:=by
     rw[M]
     have e:(11:ℝ)/ν^2=10/ν^2+1/ν^2:=by ring
     rw[e]; linarith
  ·
   have hc:(Icc A (B-h)).card ≤ 1:=by rw[Ὤ]; omega
   refine (𝓤 _ _).trans ?_
   have:((Icc A (B-h)).card:ℝ) ≤ 1:=by exact_mod_cast hc
   linarith
 have hCb:∀ r,r<H → ∀ E,E<H → ‖C r E‖ ≤ (if E=r then (N:ℝ) else 0)+J:=by
  intro r K E O
  rcases lt_trichotomy E r with v7 | Z | hgt
  ·rw[ã v7.ne,ate r E v7 K,ϟ]
   exact Q (r-E) (by omega) (by omega)
  ·rw[ô Z,Z]; linarith[a0a r K]
  ·rw[ã hgt.ne',az9,Ἂ,ate E r hgt O,ϟ]
   exact Q (E-r) (by omega) (by omega)
 have a32:∀ r,r<H → ∑ E∈Ó H,‖C r E‖ ≤ N+H*J:=by
  intro r K
  refine (đ (λ E O ↦ hCb r K E (ŏ.mp O))).trans ?_
  rw[ἁ,Finset.sum_ite_eq' (Ó H) r,ô (ŏ.mpr K),
   ķ,Ἥ,Ł]
 have bd4:∑ r∈Ó H,∑ E∈Ó H,‖C r E‖ ≤ H*(N+H*J):=by
  refine (đ (λ r K ↦ a32 r (ŏ.mp K))).trans ?_
  rw[ķ,Ἥ,Ł]
 have hW:=arq z L xh
 rw[ ←  hS'] at hW
 have hBH:((B+H-A:ℕ):ℝ) ≤ 2*N:=by
  have:B+H-A ≤ 2*N:=by omega
  exact_mod_cast this
 have u5:(H:ℝ)^2*‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ (2*N)*(H*(N+H*J)):=by
  refine hW.trans ?_
  have h0:0 ≤ ∑ r∈Ó H,∑ E∈Ó H,‖C r E‖:=
   ŧ (λ _ _ ↦ ŧ (λ _ _ ↦ ċ _))
  calc ((B+H-A:ℕ):ℝ)*∑ r∈Ó H,∑ E∈Ó H,‖C r E‖
     ≤  (2*N)*∑ r∈Ó H,∑ E∈Ó H,‖C r E‖:=by gcongr
   _ ≤ _:=by gcongr
 have hHp:(0:ℝ)<H:=by linarith
 have e:(2*(N:ℝ))*(H*(N+H*J))=(H:ℝ)^2*(2*N*(N/H+J)):=by
  field_simp
 rw[e] at u5
 have hX:=lg u5 (by positivity)
 have hNH:(N:ℝ)/H ≤ N*ν:=by
  rw[ĕ hHp]
  have:=(ĕ hν).mp U
  nlinarith
 calc ‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ 2*N*(N/H+J):=hX
  _ ≤ 2*N*(N*ν+J):=by gcongr
  _ = 2*(N:ℝ)^2*ν+20*κ*(N:ℝ)^2*ν+22*N/ν^2:=by
      rw[M]; field_simp; ring
  _ ≤ _:=by
      have:2*(N:ℝ)^2*ν ≤ 2*κ*(N:ℝ)^2*ν:=by
       have:0 ≤ (N:ℝ)^2*ν:=by positivity
       nlinarith
      linarith
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
noncomputable def Ŀ (s:ℂ) (n:ℕ):ℂ:=
 ∫ x in (n:ℝ)..(n+1),((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)
lemma ahs {x:ℝ} (c:0<x) (r:ℂ):(x:ℂ)^(r+1)=x*(x:ℂ)^r:=by
 rw[ᾯ _ _ (ofReal_ne_zero.mpr c.ne'),p6,Ŵ]
lemma zw (s:ℂ) {n:ℕ} (j:1 ≤ n):
  è (λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (ἇ (n:ℝ) (n+1)):=by
 have q:(0:ℝ)<n:=by exact_mod_cast j
 intro x g
 rw[Ἷ (by linarith)] at g
 have k:0<x:=by linarith[g.1]
 apply 𝕰
 apply p4
 ·exact (continuous_ofReal.comp (𝕸.sub Χ)).continuousAt
 ·exact Ĕ x _ (Or.inr k.ne')
lemma 𝓴 {s:ℂ} (J:s≠0) (K:s≠1) {n:ℕ} (E:1 ≤ n):
  Ŀ s n=((n+1:ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s)+
   n*((n+1:ℂ)^(-s)-(n:ℂ)^(-s))/s:=by
 have N:(0:ℝ)<n:=by exact_mod_cast E
 have C:(1-s)≠0:=İ.mpr (ᾆ K)
 set F:ℝ → ℂ:=λ y ↦ (y:ℂ)^(1-s)/(1-s)+n*(y:ℂ)^(-s)/s with H
 have k:∀ x∈ἇ (n:ℝ) (n+1),ÿ F
   (((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) x:=by
  intro x G
  rw[Ἷ (by linarith)] at G
  have B:0<x:=by linarith[G.1]
  have d1:=(qy B.ne' C).div_const (1-s)
  have Ὦ:=((qy B.ne' (neg_ne_zero.mpr J)).const_mul
   (n:ℂ)).div_const s
  refine (d1.add Ὦ).congr_deriv ?_
  have L:(1-s-1:ℂ)=(-s-1)+1:=by ring
  rw[L,ahs B]
  field_simp
  push_cast
  ring
 have j:=(zw s E).intervalIntegrable (μ:=MeasureTheory.volume)
 unfold Ŀ
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt k j]
 simp only[H]
 push_cast
 field_simp
 ring
lemma ᾚ {s:ℂ} (A:0 ≤ s.re) {n:ℕ} (z:1 ≤ n):
  ‖Ŀ s n‖ ≤ (n:ℝ)^(-s.re-1):=by
 have q:(0:ℝ)<n:=by exact_mod_cast z
 have:=gs (a:=(n:ℝ)) (b:=n+1)
  (C:=(n:ℝ)^(-s.re-1))
  (f:=λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (by
   intro x j
   rw[Set.uIoc_of_le (by linarith)] at j
   have k:0<x:=by linarith[j.1]
   rw[ĉ,Ĺ,Ě,ě k]
   have D:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[j.1,j.2]
   have B:x^(-s-1).re ≤ (n:ℝ)^(-s.re-1):=by
    have:(-s-1).re=-s.re-1:=by simp
    rw[this]
    exact Ὗ q j.1.le (by linarith)
   calc |x-n| *x^(-s-1).re ≤ 1*(n:ℝ)^(-s.re-1):=by
         gcongr
    _=_:=Œ _)
 unfold Ŀ
 simpa using this
lemma alp {s:ℂ} (E:0<s.re) {n:ℕ} (q:1 ≤ n):
  ‖Ŀ s n‖ ≤ ((n:ℝ)^(-s.re)-((n:ℝ)+1)^(-s.re))/s.re:=by
 have F:(0:ℝ)<n:=by exact_mod_cast q
 have j:(n:ℝ) ≤ n+1:=by linarith
 unfold Ŀ
 refine (intervalIntegral.norm_integral_le_integral_norm j).trans ?_
 have wv:è (λ x:ℝ ↦ x^(-s.re-1)) (ἇ (n:ℝ) (n+1)):=by
  intro x k
  rw[Ἷ j] at k
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith[k.1]))).continuousWithinAt
 have C:∫ x in (n:ℝ)..(n+1),‖((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)‖ ≤ 
   ∫ x in (n:ℝ)..(n+1),x^(-s.re-1):=by
  apply ᾼ j
  ·exact ((zw s q).norm).intervalIntegrable
  ·exact wv.intervalIntegrable
  ·intro x k
   have D:0<x:=by linarith[k.1]
   rw[ĉ,Ĺ,Ě,ě D]
   have G:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[k.1,k.2]
   have:(-s-1).re=-s.re-1:=by simp
   rw[this]
   calc |x-n| *x^(-s.re-1) ≤ 1*x^(-s.re-1):=by gcongr
    _=_:=Œ _
 refine C.trans (ϐ ?_)
 rw[pn (Or.inr ⟨by linarith,by
  rw[Ἷ j]; intro h; linarith[h.1]⟩)]
 have e:-s.re-1+1=-s.re:=by ring
 rw[e]
 have B:-s.re≠0:=by linarith
 field_simp
 ring
lemma aiz {s:ℂ} (F:s≠0) (k:s≠1) {M:ℕ} (A:1 ≤ M):
  1/((M:ℂ)+1)^s=
   ((M:ℂ)^(1-s)-((M:ℂ)+1)^(1-s))/(s-1)-s*Ŀ s M:=by
 have q:(0:ℝ)<M:=by exact_mod_cast A
 have j:(M:ℂ)≠0:=by exact_mod_cast q.ne'
 have H:(M:ℂ)+1≠0:=by
  have:(0:ℝ)<M+1:=by linarith
  exact_mod_cast this.ne'
 have G:(1-s)≠0:=İ.mpr (ᾆ k)
 have J:(s-1)≠0:=İ.mpr k
 have B:(M:ℂ)^(1-s)=M*(M:ℂ)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ j,p6,Ŵ]
 have E:((M:ℂ)+1)^(1-s)=((M:ℂ)+1)*((M:ℂ)+1)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ H,p6,Ŵ]
 have D:1/((M:ℂ)+1)^s=((M:ℂ)+1)^(-s):=by
  rw[Complex.cpow_neg,ώ]
 rw[𝓴 F k A,D,B,E]
 field_simp
 ring
lemma agi {s:ℂ} (q:s≠0) (f:s≠1) {N:ℕ} (v:1 ≤ N) (j:ℕ):
  ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s=
   ∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/
    (s-1)-s*∑ k∈Ó j,Ŀ s (k+N):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[show N+(j+1)=(N+j)+1 by ring,ἱ,ih,ἱ,
   aiz q f (show 1 ≤ N+j by omega)]
  push_cast
  rw[show j+N=N+j by ring]
  ring
lemma ad0 {s:ℂ} (z:1<s.re) {N:ℕ} (C:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 have A:s≠0:=by intro h; rw[h] at z; simp at z; linarith
 have D:s≠1:=by intro h; rw[h] at z; simp at z
 have aeh:HasSum (λ k:ℕ ↦ 1/((k:ℂ)+1)^s) (Î s):=by
  rw[og z]
  have:ä (λ k:ℕ ↦ 1/((k:ℂ)+1)^s):=by
   have:=(ά 1).mpr (j7.mpr z)
   simpa using this
  exact this.hasSum
 have ai8:ä (λ k:ℕ ↦ Ŀ s (k+N)):=by
  refine q0 (g:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-s.re-1)) ?_ ?_
  ·exact (ά N).mpr (ᾤ.mpr (by linarith))
  ·intro k; exact ᾚ (by linarith) (by omega)
 have E:ď (λ j ↦ ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s) Ć
   (𝓝 (Î s)):=by
  have:=aeh.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  refine this.congr (λ j ↦ ?_)
  simp only[Ᾰ,add_comm j N]
 have F:ď (λ j:ℕ ↦ ((N+j:ℕ):ℂ)^(1-s)) Ć (𝓝 0):=by
  rw[o9]
  have h0:ď (λ j:ℕ ↦ ((N+j:ℕ):ℝ)^(-(s.re-1))) Ć (𝓝 0):=by
   have:=(s3 (show 0<s.re-1 by linarith)).comp
    (l6.comp (tendsto_add_atTop_nat N))
   refine this.congr (λ j ↦ ?_)
   simp only[Ᾰ]; push_cast; ring_nf
  refine h0.congr (λ j ↦ ?_)
  have B:(0:ℝ)<((N+j:ℕ):ℝ):=by exact_mod_cast (show 0<N+j by omega)
  rw[show (((N+j:ℕ):ℂ))=(((N+j:ℕ):ℝ):ℂ) by push_cast; rfl,
   ě B]
  congr 1; simp
 have G:ď (λ j ↦ ∑ k∈Ó j,Ŀ s (k+N)) Ć (𝓝 (∑' k,Ŀ s (k+N))):=
  ai8.hasSum.tendsto_sum_nat
 have t4:ď (λ j ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+
   ((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/(s-1)-
    s*∑ k∈Ó j,Ŀ s (k+N)) Ć
   (𝓝 (∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-0)/(s-1)-
    s*∑' k,Ŀ s (k+N))):=by
  refine ((ί.add ((ί.sub F).div_const _)).sub
   (ί.mul G))
 have:=ub E (t4.congr (λ j ↦ (agi A D C j).symm))
 rw[this,Ϻ]
def ἓ:Set ℂ:={s | 1/4<s.re∧1<s.im}
lemma yy:IsOpen ἓ:=
 (ᾂ Χ ό).inter
  (ᾂ Χ Complex.continuous_im)
lemma aht:Convex ℝ ἓ:=
 (s4 (1/4)).inter (convex_halfSpace_im_gt 1)
lemma 𝖋 {s:ℂ} (f:s∈ἓ):s≠0∧s≠1:=by
 obtain ⟨_,d⟩:=f
 constructor <;> (intro h; rw[h] at d; simp at d; try linarith)
lemma adb (N k:ℕ) (G:1 ≤ N):
  à ℂ (λ s ↦ Ŀ s (k+N)) ἓ:=by
 have F:1 ≤ k+N:=by omega
 have E:((k+N:ℕ):ℂ)≠0:=by exact_mod_cast (show k+N≠0 by omega)
 have C:((k+N:ℕ):ℂ)+1≠0:=by
  have:(0:ℝ)<((k+N:ℕ):ℝ)+1:=by positivity
  exact_mod_cast this.ne'
 refine DifferentiableOn.congr (f:=λ s:ℂ ↦ 
   ((((k+N:ℕ):ℂ)+1)^(1-s)-((k+N:ℕ):ℂ)^(1-s))/(1-s)+
   ((k+N:ℕ):ℂ)*((((k+N:ℕ):ℂ)+1)^(-s)-((k+N:ℕ):ℂ)^(-s))/s) ?_ ?_
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  have q:(1-s)≠0:=İ.mpr (ᾆ B)
  apply ὼ
  apply DifferentiableAt.add
  ·apply 𝖉 _ _ q
   ·exact ((ū.const_sub 1).const_cpow (Or.inl C)).sub
     ((ū.const_sub 1).const_cpow (Or.inl E))
   ·exact ū.const_sub 1
  ·apply 𝖉 _ ū z
   exact (((ū.neg).const_cpow (Or.inl C)).sub
    ((ū.neg).const_cpow (Or.inl E))).const_mul _
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  show Ŀ s (k+N)=_
  rw[𝓴 z B F]
lemma 𝓡 {s:ℂ} (B:s∈ἓ) {N:ℕ} (M:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 set g:ℂ → ℂ:=λ s ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
     s*∑' k,Ŀ s (k+N) with S
 have H:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have zt:õ ℂ Î ἓ:=by
  apply pe _ yy
  intro s B
  exact (𝔩 (𝖋 B).2).differentiableWithinAt
 have hgd:à ℂ g ἓ:=by
  have F:à ℂ (λ s ↦ ∑' k,Ŀ s (k+N)) ἓ:=by
   refine differentiableOn_tsum_of_summable_norm
    (u:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-(5/4:ℝ)))
    ((ά N).mpr (ᾤ.mpr (by norm_num)))
    (λ k ↦ adb N k M) yy ?_
   intro k s B
   refine (ᾚ (by linarith[B.1]) (by omega)).trans ?_
   apply ĺ
   ·exact_mod_cast (show 1 ≤ k+N by omega)
   ·linarith[B.1]
  intro s B
  obtain ⟨Q,R⟩:=𝖋 B
  have L:s-1≠0:=İ.mpr R
  apply qr
  ·apply DifferentiableWithinAt.add
   ·apply ὼ
    apply mj
    intro k _
    have C:((k:ℂ)+1)≠0:=by
     have:(0:ℝ)<(k:ℝ)+1:=by positivity
     exact_mod_cast this.ne'
    apply 𝖉 (nm _) _
    ·exact mm Q |>.mpr C |> λ h ↦ by
      simpa using (mm Q).mpr C
    ·exact ū.const_cpow (Or.inl C)
   ·apply ὼ
    exact ((ū.const_sub 1).const_cpow (Or.inl H)).div
     (ū.sub_const 1) L
  ·exact differentiableWithinAt_id.mul (F s B)
 have G:õ ℂ g ἓ:=hgd.analyticOnNhd yy
 have J:(2+2*I:ℂ)∈ἓ:=by
  constructor <;> norm_num
 have K:Î =ᶠ[𝓝 (2+2*I)] g:=by
  have an4:IsOpen {s:ℂ | 1<s.re}:=ᾂ Χ ό
  filter_upwards[an4.mem_nhds (show (1:ℝ)<(2+2*I:ℂ).re by norm_num)]
   with s B
  exact ad0 B M
 exact zt.eqOn_of_preconnected_of_eventuallyEq G aht.isPreconnected J K B
lemma 𝓪 {s:ℂ} (q:0<s.re) {N:ℕ} (A:1 ≤ N):
  ‖s*∑' k,Ŀ s (k+N)‖ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re):=by
 have hsum:ä (λ k:ℕ ↦ ‖Ŀ s (k+N)‖):=by
  refine ὖ (λ _ ↦ ċ _) (λ k ↦ ᾚ q.le (by omega))
   ((ά N).mpr (ᾤ.mpr (by linarith)))
 rw[ĉ]
 gcongr
 refine (ᾡ hsum).trans ?_
 refine hsum.tsum_le_of_sum_range_le (λ j ↦ ?_)
 have z:∀ k∈Ó j,‖Ŀ s (k+N)‖ ≤ 
   (((k+N:ℕ):ℝ)^(-s.re)-(((k+1+N:ℕ):ℝ))^(-s.re))/s.re:=by
  intro k _
  refine (alp q (by omega)).trans (ϐ ?_)
  push_cast; ring_nf
 refine (đ z).trans ?_
 rw[ ←  ϸ]
 have:=r0 (λ k ↦ (((k+N:ℕ):ℝ))^(-s.re)) j
 rw[this]
 simp only[ϟ]
 have:0 ≤ (((j+N:ℕ):ℝ))^(-s.re):=by positivity
 gcongr
 linarith
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
lemma aw2 {x:ℝ} (k:0<x):
  1/(x+1) ≤ Ñ (x+1)-Ñ x∧Ñ (x+1)-Ñ x ≤ 1/x:=by
 have q:0<x+1:=by linarith
 rw[ ←  ἥ q.ne' k.ne']
 have j:0<(x+1)/x:=by positivity
 constructor
 ·have:=ἠ j
  have e:1-((x+1)/x)⁻¹=1/(x+1):=by field_simp; ring
  linarith
 ·have:=Ϲ j
  have e:(x+1)/x-1=1/x:=by field_simp; ring
  linarith
lemma aw3 {x:ℝ} (q:0<x):
  1/(x+1)^2 ≤ -(Ñ (x+2)-2*Ñ (x+1)+Ñ x):=by
 have z:0<x+1:=by linarith
 have j:0<x+2:=by linarith
 have e:-(Ñ (x+2)-2*Ñ (x+1)+Ñ x)=
   Ñ ((x+1)^2/(x*(x+2))):=by
  rw[ἥ (by positivity) (by positivity),Ļ q.ne' j.ne',ń]
  push_cast; ring
 rw[e]
 have k:0<(x+1)^2/(x*(x+2)):=by positivity
 have:=ἠ k
 have A:1-((x+1)^2/(x*(x+2)))⁻¹=1/(x+1)^2:=by field_simp; ring
 linarith
lemma aw4 {x:ℝ} (k:0<x):
  2/(x+3)^3 ≤ Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x∧
  Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x ≤ 2/x^3:=by
 have E:0<x+1:=by linarith
 have D:0<x+2:=by linarith
 have z:0<x+3:=by linarith
 set r:=(x+1)^3*(x+3)/(x*(x+2)^3) with q
 have A:0<r:=by positivity
 have e:Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x=
   Ñ r:=by
  rw[q,ἥ (by positivity) (by positivity),Ļ (by positivity)
   z.ne',Ļ k.ne' (by positivity),ń,ń]
  push_cast; ring
 rw[e]
 have B:r-1=(2*x+3)/(x*(x+2)^3):=by rw[q]; field_simp; ring
 have C:1-r⁻¹=(2*x+3)/((x+1)^3*(x+3)):=by rw[q]; field_simp; ring
 constructor
 ·have:=ἠ A
  have:2/(x+3)^3 ≤ (2*x+3)/((x+1)^3*(x+3)):=by
   rw[ħ (by positivity) (by positivity)]
   nlinarith[ĩ x,Ŭ k k,Ŭ (Ŭ k k) k]
  linarith
 ·have:=Ϲ A
  have:(2*x+3)/(x*(x+2)^3) ≤ 2/x^3:=by
   rw[ħ (by positivity) (by positivity)]
   nlinarith[ĩ x,Ŭ k k,Ŭ (Ŭ k k) k]
  linarith
noncomputable def Ý (c:ℝ) (n:ℕ):ℝ:=c*Ñ n
lemma aw6 {c:ℝ} (j:0 ≤ c) {n:ℕ} (q:1 ≤ n):
  2*c/((n:ℝ)+3)^3 ≤ ἐ (Ý c) n∧ἐ (Ý c) n ≤ 2*c/(n:ℝ)^3:=by
 have k:(0:ℝ)<n:=by exact_mod_cast q
 obtain ⟨A,z⟩:=aw4 k
 have e:ἐ (Ý c) n=c*(Ñ ((n:ℝ)+3)-3*Ñ ((n:ℝ)+2)+
   3*Ñ ((n:ℝ)+1)-Ñ n):=by
  simp only[ἐ,Ὦ,Ă,Ý]; push_cast; ring_nf
 rw[e]
 constructor
 ·have:=î A j
  calc 2*c/((n:ℝ)+3)^3=c*(2/((n:ℝ)+3)^3):=by ring
   _ ≤ _:=this
 ·have:=î z j
  calc _ ≤ c*(2/(n:ℝ)^3):=this
   _=_:=by ring
lemma ap2 {c:ℝ} (q:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  c/((n:ℝ)+1)^2 ≤ Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n:=by
 have k:(0:ℝ)<n:=by exact_mod_cast j
 have h:=aw3 k
 have e:Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n=
   c*(-(Ñ ((n:ℝ)+2)-2*Ñ ((n:ℝ)+1)+Ñ n)):=by
  simp only[Ă,Ý]; push_cast; ring_nf
 rw[e]
 have:=î h q
 calc c/((n:ℝ)+1)^2=c*(1/((n:ℝ)+1)^2):=by ring
  _ ≤ _:=this
lemma ᾗ {c:ℝ} (f:0 ≤ c) {n:ℕ} (k:1 ≤ n):
  c/((n:ℝ)+1) ≤ Ă (Ý c) n∧Ă (Ý c) n ≤ c/n:=by
 have j:(0:ℝ)<n:=by exact_mod_cast k
 obtain ⟨z,q⟩:=aw2 j
 have e:Ă (Ý c) n=c*(Ñ ((n:ℝ)+1)-Ñ n):=by
  simp only[Ă,Ý]; push_cast; ring
 rw[e]
 constructor
 ·have:=î z f
  calc c/((n:ℝ)+1)=c*(1/((n:ℝ)+1)):=by ring
   _ ≤ _:=this
 ·have:=î q f
  calc _ ≤ c*(1/(n:ℝ)):=this
   _=_:=by ring
lemma alq {c:ℝ} (k:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  Ă (Ý c) (n+1) ≤ Ă (Ý c) n:=by
 have z:(0:ℝ)<n:=by exact_mod_cast j
 have e:∀ m:ℕ,1 ≤ m → Ă (Ý c) m=c*Ñ (((m:ℝ)+1)/m):=by
  intro m A
  have f:(0:ℝ)< m:=by exact_mod_cast A
  simp only[Ă,Ý]; push_cast
  rw[ἥ (by positivity) f.ne']; ring
 rw[e n j,e (n+1) (by omega)]
 apply î _ k
 apply ĥ (by positivity)
 push_cast
 rw[ħ (by positivity) z]
 nlinarith
lemma ἢ {τ:ℝ} (g:4 ≤ τ):
  0<τ^5/(2*π)∧τ^5/(2*π) ≤ τ^5∧τ^5/8 ≤ τ^5/(2*π)∧
   (16:ℝ) ≤ τ^2∧(1024:ℝ) ≤ τ^5:=by
 have k:3<π:=ᾝ
 have d:π<4:=ᾜ
 have c:0<τ:=by linarith
 have j:(1024:ℝ) ≤ τ^5:=by
  have:=Ĉ (by norm_num) g 5; norm_num at this; linarith
 refine ⟨by positivity, ?_, ?_,by nlinarith,j⟩
 ·rw[ĕ (by positivity)]; nlinarith[Ķ c 5]
 ·rw[ħ (by norm_num) (by positivity)]; nlinarith[Ķ c 5]
lemma a34 {τ c:ℝ} {P m:ℕ} (z:m<2*P) (B:0<τ) (A:(P:ℝ) ≤ τ^2):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 have k:((Icc P m).card:ℝ) ≤ P:=by
  rw[Ὤ]; exact_mod_cast (show m+1-P ≤ P by omega)
 have f:=(𝓤 (Icc P m) (Ý c)).trans k
 have j:(0:ℝ) ≤ P:=by positivity
 have a1:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ (P:ℝ)*(P:ℝ):=by
  rw[sq]; exact Ď f f (ċ _) j
 have a2:(P:ℝ)*(P:ℝ) ≤ (P:ℝ)*τ^2:=î A j
 have C:(P:ℝ)*τ^2 ≤ 2000*P*τ^2:=by
  have:0 ≤ (P:ℝ)*τ^2:=by positivity
  linarith
 linarith
lemma a0c {τ c:ℝ} (U:4 ≤ τ) (L:c=τ^5/(2*π)) {P m:ℕ} (hP:1 ≤ P)
  (G:P ≤ m) (hm:m<2*P) (h1:τ^2<P) (V:(P:ℝ) ≤ τ^3):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨B,C,-,-,bcm⟩:=ἢ U
 rw[ ←  L] at B C
 have vh:0<τ:=by linarith
 have Z:(1:ℝ) ≤ P:=by exact_mod_cast hP
 have wa:(0:ℝ)<P:=by linarith
 set ν:ℝ:=(c/(4*(P:ℝ)^3))^((4:ℕ)⁻¹:ℝ) with a6v
 have S:0<c/(4*(P:ℝ)^3):=by positivity
 have z:0<ν:=Ἆ S _
 have j:ν^4=c/(4*(P:ℝ)^3):=ΰ S.le (by norm_num)
 have hP3:τ^6 ≤ (P:ℝ)^3:=by
  have:=Ĉ (by positivity) h1.le 3
  calc τ^6=(τ^2)^3:=by ring
   _ ≤ _:=this
 have Y:τ^5 ≤ τ^6:=ὗ (by linarith) (by norm_num)
 have a8w:ν^4 ≤ 1/4:=by
  rw[j,ħ (by positivity) (by norm_num)]; linarith
 have H:ν^2 ≤ 1/2:=by
  have e:ν^4=(ν^2)^2:=by ring
  nlinarith[ĩ (ν^2)]
 have W:64 ≤ c:=by
  have a33:π<4:=ᾜ
  rw[L,Ĥ (by positivity)]; nlinarith
 have hA:2/ν ≤ P:=by
  have R:(2/ν)^4 ≤ (P:ℝ)^4:=by
   rw[ἀ,j,ĕ (by positivity)]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e]
   have:(64:ℝ) ≤ P*c:=by nlinarith
   linarith
  exact (ὄ (by positivity) wa.le (by norm_num)).mp R
 have h3:∀ n,P ≤ n → n+3 ≤ m → ν^4 ≤ ἐ (Ý c) n∧ἐ (Ý c) n ≤ 8*ν^4:=by
  intro n hn hn3
  obtain ⟨a,b⟩:=aw6 B.le (show 1 ≤ n by omega)
  have t6:(P:ℝ) ≤ n:=by exact_mod_cast hn
  have bco:(0:ℝ)<n:=by linarith
  have E:(n:ℝ)+3 ≤ 2*P:=by
   have:n+3 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[j]
  constructor
  ·refine ī ?_ a
   rw[ħ (by positivity) (by positivity)]
   have h:=Ĉ (by positivity) E 3
   have h':=î h B.le
   have e:c*(2*(P:ℝ))^3=2*c*(4*(P:ℝ)^3):=by ring
   linarith
  ·refine b.trans ?_
   have:=Ĉ (by positivity) t6 3
   rw[ĕ (by positivity)]
   have e:8*(c/(4*(P:ℝ)^3))*(n:ℝ)^3=2*c*((n:ℝ)^3/(P:ℝ)^3):=by
    field_simp; ring
   rw[e]
   have:1 ≤ (n:ℝ)^3/(P:ℝ)^3:=by rw[Ĥ (by positivity)]; linarith
   nlinarith
 have key:=agg (Ý c) G z H (by norm_num) hA h3
 have M:((m-P+1:ℕ):ℝ) ≤ P:=by exact_mod_cast (show m-P+1 ≤ P by omega)
 have O:(0:ℝ) ≤ ((m-P+1:ℕ):ℝ):=by positivity
 have F:(P:ℝ)*ν ≤ τ^2:=by
  have J:((P:ℝ)*ν)^4 ≤ (τ^2)^4:=by
   rw[ŝ,j]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e,ĕ (by norm_num)]
   have:(P:ℝ)*c ≤ τ^3*τ^5:=Ď V C B.le (by positivity)
   have T:(τ^2)^4=τ^3*τ^5:=by ring
   have:0 ≤ τ^3*τ^5:=by positivity
   linarith
  exact (ὄ (by positivity) (by positivity) (by norm_num)).mp J
 have Q:1/ν^2 ≤ 6*τ^2:=by
  have J:(1/ν^2)^2 ≤ (6*τ^2)^2:=by
   have e:(1/ν^2)^2=4*(P:ℝ)^3/c:=by
    rw[ἀ,ᾞ, ←  ἷ,j]; field_simp
   rw[e,ĕ B]
   have hP9:(P:ℝ)^3 ≤ τ^9:=by
    have:=Ĉ (by positivity) V 3
    calc (P:ℝ)^3 ≤ (τ^3)^3:=this
     _=τ^9:=by ring
   have K:τ^5/8 ≤ c:=(ἢ U).2.2.1.trans (ϐ L.symm)
   have h:=î K (by positivity:(0:ℝ) ≤ 36*τ^4)
   have T:(6*τ^2)^2=36*τ^4:=by ring
   have e3:36*τ^4*(τ^5/8)=9/2*τ^9:=by ring
   rw[T]
   linarith
  exact (ὄ (by positivity) (by positivity) (by norm_num)).mp J
 have X:0 ≤ 1/ν^2:=by positivity
 have e1:22*((m-P+1:ℕ):ℝ)/ν^2=22*((m-P+1:ℕ):ℝ)*(1/ν^2):=by
  ring
 have b1:22*8*((m-P+1:ℕ):ℝ)^2*ν ≤ 176*P*τ^2:=by
  have D:((m-P+1:ℕ):ℝ)^2 ≤ (P:ℝ)*P:=by
   rw[sq]; exact Ď M M O (by positivity)
  have h1':((m-P+1:ℕ):ℝ)^2*ν ≤ (P:ℝ)*P*ν:=
   ą D z.le
  have h2':(P:ℝ)*P*ν ≤ P*τ^2:=by
   rw[ϋ]; exact î F (by positivity)
  have e:22*8*((m-P+1:ℕ):ℝ)^2*ν=176*(((m-P+1:ℕ):ℝ)^2*ν):=by
   ring
  rw[e]; linarith
 have b2:22*((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ 132*P*τ^2:=by
  have:((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ P*(6*τ^2):=
   Ď M Q X (by positivity)
  have e:22*((m-P+1:ℕ):ℝ)*(1/ν^2)=22*(((m-P+1:ℕ):ℝ)*(1/ν^2)):=by
   ring
  rw[e]; linarith
 have hP2:0 ≤ (P:ℝ)*τ^2:=by positivity
 linarith
lemma axa {τ c:ℝ} (u0:4 ≤ τ) (hc:c=τ^5/(2*π)) {P m:ℕ} (O:1 ≤ P)
  (H:P+1 ≤ m) (hm:m<2*P) (h2:τ^3<P) (h3:(P:ℝ) ≤ τ^5):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨A,F,M,a0d,-⟩:=ἢ u0
 rw[ ←  hc] at A F M
 have E:0<τ:=by linarith
 have U:(1:ℝ) ≤ P:=by exact_mod_cast O
 have wa:(0:ℝ)<P:=by linarith
 set q:ℝ:=c/(4*(P:ℝ)^2) with Q
 have B:0<q:=by positivity
 have J:∀ n,P ≤ n → n+2 ≤ m → q ≤ Ă (λ k ↦ -Ý c k) (n+1)-
   Ă (λ k ↦ -Ý c k) n:=by
  intro n hn V
  refine ī ?_ (ap2 A.le (show 1 ≤ n by omega))
  have T:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[Q,ħ (by positivity) (by positivity)]
  have:=Ĉ (by positivity) T 2
  nlinarith
 have L:=afg (λ k ↦ -Ý c k) H B J
 have hD:Ă (λ k ↦ -Ý c k) (m-1)-Ă (λ k ↦ -Ý c k) P ≤ c/P:=by
  have a1:=(ᾗ A.le (show 1 ≤ m-1 by omega)).1
  have a2:=(ᾗ A.le O).2
  have Z:Ă (λ k ↦ -Ý c k) (m-1)=-Ă (Ý c) (m-1):=by simp only[Ă]; ring
  have e2:Ă (λ k ↦ -Ý c k) P=-Ă (Ý c) P:=by simp only[Ă]; ring
  rw[Z,e2]
  have:0 ≤ c/(((m-1:ℕ):ℝ)+1):=by positivity
  linarith
 have K:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ (c/P+2)*(6+4/å q):=by
  have e:∑ n∈Icc P m,æ (Ý c n)=(Ø ℂ) (∑ n∈Icc P m,æ (-Ý c n)):=by
   rw[Ἔ]
   exact û rfl (λ n _ ↦ by rw[Θ,Complex.conj_conj])
  rw[e,Ἂ]
  refine L.trans ?_
  have:0 ≤ 6+4/å q:=by positivity
  exact ą (by linarith) this
 have R:(c/P+2)^2 ≤ 2*(c/P)^2+8:=by nlinarith[ĩ (c/P-2)]
 have zr:(4/å q)^2=16/q:=by
  rw[ἀ,ᾲ B.le]; norm_num
 have hY:(6+4/å q)^2 ≤ 72+2*(16/q):=by
  nlinarith[ĩ (6-4/å q)]
 have N:16/q=64*(P:ℝ)^2/c:=by rw[Q]; field_simp; ring
 have t1:(c/P)^2 ≤ P*τ^2:=by
  rw[ἀ,ĕ (by positivity)]
  have hP3:τ^9 ≤ (P:ℝ)^3:=by
   have:=Ĉ (by positivity) h2.le 3
   calc τ^9=(τ^3)^3:=by ring
    _ ≤ _:=this
  have:c^2 ≤ τ^10:=by
   have:=Ĉ A.le F 2
   calc c^2 ≤ (τ^5)^2:=this
    _=τ^10:=by ring
  have e:(P:ℝ)*τ^2*(P:ℝ)^2=(P:ℝ)^3*τ^2:=by ring
  rw[e]
  nlinarith[Ķ E 9,Ķ E 2,Ķ E 10]
 have t2:c ≤ P*τ^2:=by
  have:τ^3*τ^2 ≤ P*τ^2:=by gcongr
  nlinarith[Ķ E 5]
 have t4:(P:ℝ)^2/c ≤ P*τ^2:=by
  rw[ĕ A]
  have:(P:ℝ) ≤ τ^2*c:=by
   have:τ^5 ≤ τ^2*(τ^5/8):=by nlinarith[Ķ E 5]
   nlinarith
  nlinarith
 have G:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 
   (2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c)):=by
  have W:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
  calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ ((c/P+2)*(6+4/å q))^2:=
        Ĉ W K 2
   _=(c/P+2)^2*(6+4/å q)^2:=by ring
   _ ≤ (2*(c/P)^2+8)*(72+2*(16/q)):=
       Ď R hY (by positivity) (by positivity)
   _=_:=by rw[N]
 have e:(2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c))=
   144*(c/P)^2+256*c+576+1024*((P:ℝ)^2/c):=by
  field_simp; ring
 rw[e] at G
 have t3:(1:ℝ) ≤ P*τ^2:=by nlinarith
 linarith
lemma a0e {τ c:ℝ} (u0:4 ≤ τ) (L:c=τ^5/(2*π)) {P m:ℕ} (Z:1 ≤ P)
  (E:P ≤ m) (hm:m<2*P) (h3:τ^5<P) (axb:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨C,K,A,Y,-⟩:=ἢ u0
 rw[ ←  L] at C K A
 have Q:3<π:=ᾝ
 have H:0<τ:=by linarith
 have R:(1:ℝ) ≤ P:=by exact_mod_cast Z
 have M:(0:ℝ)<P:=by linarith
 set δ:ℝ:=c/(2*P) with B
 have J:0<δ:=by positivity
 have X:δ ≤ 1/2:=by
  rw[B,ħ (by positivity) (by norm_num)]; nlinarith
 have D:(3/2)*c ≤ P:=by
  have:(3/2)*c ≤ τ^5:=by
   rw[L]
   have e:(3/2:ℝ)*(τ^5/(2*π))=τ^5*(3/(4*π)):=by ring
   rw[e]
   have:3/(4*π) ≤ 1:=by rw[ō (by positivity)]; linarith
   nlinarith[Ķ H 5]
  linarith
 have hd:∀ n,P ≤ n → n< m → ((0:ℤ):ℝ)+δ ≤ Ý c (n+1)-Ý c n∧
   Ý c (n+1)-Ý c n ≤ ((0:ℤ):ℝ)+1-δ:=by
  intro n N T
  obtain ⟨a,b⟩:=ᾗ C.le (show 1 ≤ n by omega)
  simp only[Ă] at a b
  have W:(P:ℝ) ≤ n:=by exact_mod_cast N
  have O:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  simp only[Int.cast_zero,ϟ]
  constructor
  ·refine ī ?_ a
   rw[B,ħ (by positivity) (by positivity)]; nlinarith
  ·refine b.trans ?_
   have h4:c/n ≤ c/P:=Ş C.le M W
   have h5:c/P+δ ≤ 1:=by
    rw[B]
    have e:c/P+c/(2*P)=(3/2)*c/P:=by field_simp; ring
    rw[e,ō M]; exact D
   linarith
 have G:=ady (Ý c) E J X 0 hd (by
  intro n N O
  have:=alq C.le (show 1 ≤ n by omega)
  simpa [Ă] using this)
 have F:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ 4*P/c:=by
  refine G.trans (ϐ ?_)
  rw[B]; field_simp; ring
 have V:τ^10/64 ≤ c^2:=by
  have:=Ĉ (by positivity) A 2
  calc τ^10/64=(τ^5/8)^2:=by ring
   _ ≤ _:=this
 have U:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
 calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ (4*P/c)^2:=Ĉ U F 2
  _=16*P*P/c^2:=by ring
  _ ≤ _:=by
      rw[ĕ (by positivity)]
      have:16*(P:ℝ) ≤ 2000*c^2*τ^2:=by
       nlinarith[Ķ H 10,Ķ H 12]
      nlinarith
lemma ᾙ {τ:ℝ} (p:4 ≤ τ) {P m:ℕ} (q:1 ≤ P) (j:P ≤ m) (z:m<2*P)
  (A:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖^2 ≤ 2000*P*τ^2:=by
 have G:0<τ:=by linarith
 by_cases B:m=P
 ·have k:‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖=1:=by
   rw[B,Finset.Icc_self,nw,Η]
  rw[k]
  have E:(1:ℝ) ≤ P:=by exact_mod_cast q
  have:(16:ℝ) ≤ τ^2:=(ἢ p).2.2.2.1
  nlinarith
 rcases ų (P:ℝ) (τ^2) with k | k
 ·exact a34 z G k
 rcases ų (P:ℝ) (τ^3) with C | C
 ·exact a0c p rfl q j z k C
 rcases ų (P:ℝ) (τ^5) with D | D
 ·exact axa p rfl q (by omega) z C D
 ·exact a0e p rfl q j z D A
lemma ai0 (a:ℕ → ℝ) (w:ℕ → ℂ) (P:ℕ) (J:ℕ):
  ∑ j∈Ó (J+1),(a (P+j):ℂ)*w (P+j)=
   (a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)+
    ∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i):=by
 induction J with
 | zero=>simp
 | succ J ih=>
  rw[ἱ,ih,ἱ (λ j ↦ ((a (P+j)-a (P+j+1):ℝ):ℂ)*_),
   ἱ (λ i ↦ w (P+i)) (J+1)]
  rw[show P+(J+1)=P+J+1 by ring]
  push_cast
  ring
lemma 𝓼 (a:ℕ → ℝ) (w:ℕ → ℂ) {P Q:ℕ} (C:P ≤ Q)
  (q:∀ n,P ≤ n → n ≤ Q → 0 ≤ a n) (D:∀ n,P ≤ n → n<Q → a (n+1) ≤ a n)
  {K:ℝ} (A:∀ m,P ≤ m → m ≤ Q → ‖∑ n∈Icc P m,w n‖ ≤ K):
  ‖∑ n∈Icc P Q,(a n:ℂ)*w n‖ ≤ a P*K:=by
 obtain ⟨J,rfl⟩:∃ J,Q=P+J:=⟨Q-P,by omega⟩
 have u:∀ (f:ℕ → ℂ) (j:ℕ),∑ n∈Icc P (P+j),f n=∑ i∈Ó (j+1),f (P+i):=by
  intro f j
  rw[ ←  Ὡ,ᾅ]
  rw[show P+j+1-P=j+1 by omega]
 have G:0 ≤ K:=(ċ _).trans (A P ì (by omega))
 rw[u,ai0]
 refine (Ś _ _).trans ?_
 have k:∀ j,j ≤ J → ‖∑ i∈Ó (j+1),w (P+i)‖ ≤ K:=by
  intro j z
  have:=A (P+j) (by omega) (by omega)
  rwa[u] at this
 have H:‖(a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)‖ ≤ a (P+J)*K:=by
  rw[ĉ,Ĺ,Ě,ġ (q _ (by omega) ì)]
  exact î (k J ì) (q _ (by omega) ì)
 have E:‖∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i)‖
    ≤  ∑ j∈Ó J,(a (P+j)-a (P+j+1))*K:=by
  refine (ŀ _ _).trans (đ (λ j z ↦ ?_))
  have z:=ŏ.mp z
  have B:0 ≤ a (P+j)-a (P+j+1):=by
   have:=D (P+j) (by omega) (by omega); linarith
  rw[ĉ,Ĺ,Ě,ġ B]
  exact î (k j z.le) B
 have F:∑ j∈Ó J,(a (P+j)-a (P+j+1))*K=(a P-a (P+J))*K:=by
  rw[ ←  Ἱ]
  have:=r0 (λ j ↦ a (P+j)) J
  simp only[ŵ] at this
  rw [show ∑ j∈Ó J,(a (P+j)-a (P+j+1))=
      ∑ j∈Ó J,(a (P+j)-a (P+(j+1))) by rfl,this]
 rw[F] at E
 have:a (P+J)*K+(a P-a (P+J))*K=a P*K:=by ring
 linarith
lemma ῳ {n:ℕ} (z:1 ≤ n) (t:ℝ):
  1/(n:ℂ)^((1/2:ℂ)+t *I)=
   ((1/å n:ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast z
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ᾯ _ _ j]
 have B:(n:ℂ)^(1/2:ℂ)=((å n:ℝ):ℂ):=by
  rw[Ἵ,𝕻 k.le]; push_cast; ring_nf
 have A:(n:ℂ)^((t:ℂ)*I)=ϙ (((t *Ñ n:ℝ):ℂ)*I):=by
  rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ῗ k.le]
  congr 1; push_cast; ring
 rw[B,A]
 unfold æ Ý
 have D:(å n:ℂ)≠0:=by
  exact_mod_cast (ὀ.mpr k).ne'
 have q:(((2*π*-(t/(2*π)*Ñ n):ℝ):ℂ)*I)=
   -(((t *Ñ n:ℝ):ℂ)*I):=by
  push_cast; field_simp
 rw[q,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝖛 (N j:ℕ):
  ∀ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),2^j ≤ n∧n<2^(j+1):=by
 intro n d
 simp only[ú,ē] at d
 obtain ⟨⟨k,_⟩,h2⟩:=d
 constructor
 ·rw[ ←  h2]; exact n6 2 (by omega)
 ·rw[ ←  h2]; exact Nat.lt_pow_succ_log_self (by norm_num) n
end É
end

section
namespace Ë
open Complex Finset É
open scoped Real
def 𝖜 (A D:ℕ):Prop:=
 ∃ c:ℝ,0<c∧∃ K:ℝ,∃ w2:ℕ,∃ vd:ℝ,∀ t:ℝ,vd ≤ t → 
  ∀ N N':ℕ,w2 ≤ N → (N:ℝ)<t → N' ≤ 2*N → 
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A)
lemma 𝓸 {n:ℕ} (q:1 ≤ n) (t:ℝ):
  (n:ℂ)^(-((t:ℂ)*I))=æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast q
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
   ←  ῗ k.le]
 unfold æ Ý
 congr 1
 push_cast
 field_simp
lemma ag3 {n:ℕ} (j:1 ≤ n) (σ t:ℝ):
  1/(n:ℂ)^((σ:ℂ)+t *I)=
   (((n:ℝ)^(-σ):ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast j
 have i:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ ←  𝓸 j,ώ, ←  Complex.cpow_neg,neg_add,ᾯ _ _ i,
  𝕻 k.le]
 push_cast
 rfl
lemma ai5 (f:ℕ → ℂ) (N:ℕ) {uh:ℝ} (C:0 ≤ uh)
  (h:∀ p q:ℕ,1 ≤ p → p ≤ q → q<2*p → q ≤ N → ‖∑ n∈Icc p q,f n‖ ≤ uh):
  ‖∑ n∈Icc 1 N,f n‖ ≤ uh*(Ī 2 N+1):=by
 rw[ ←  ὢ (g:=λ n ↦ Ī 2 n) (t:=Ó (Ī 2 N+1))
  (by
   intro n H
   simp only[ē] at H
   exact ŏ.mpr (o3 (ᾣ H.2)))]
 refine (ŀ _ _).trans ?_
 have K:∀ j,‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),f n‖ ≤ uh:=by
  intro j
  set G:=(Icc 1 N).filter (λ n ↦ Ī 2 n=j) with F
  rcases G.eq_empty_or_nonempty with O | d
  ·rw[O,ῆ,Ἇ]; exact C
  have M:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G:=by
   intro a J b L m B D
   simp only[F,ú,ē] at J L ⊢
   refine ⟨⟨by omega,by omega⟩, ?_⟩
   have:=ᾣ (b:=2) B
   have:=ᾣ (b:=2) D
   omega
  rw[zo G d M]
  set p:=G.min' d
  set q:=G.max' d
  have P:=𝖛 N j p (G.min'_mem d)
  have Q:=𝖛 N j q (G.max'_mem d)
  have E:p ≤ q:=G.min'_le _ (G.max'_mem d)
  have k:=G.min'_mem d
  have A:=G.max'_mem d
  simp only[F,ú,ē] at k A
  refine h p q k.1.1 E ?_ A.1.2
  have:2^(j+1)=2*2^j:=by ring
  omega
 calc ∑ j∈Ó (Ī 2 N+1),‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),f n‖
    ≤  ∑ j∈Ó (Ī 2 N+1),uh:=đ (λ j _ ↦ K j)
  _=_:=by rw[ķ,Ἥ,Ł]; push_cast; ring
lemma y5 {σ:ℝ} (hσ:0<σ) (t:ℝ) {p q:ℕ} (C:1 ≤ p) (j:p ≤ q) {Kb:ℝ}
  (A:∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,æ (-Ý (t/(2*π)) n)‖ ≤ Kb):
  ‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖ ≤ (p:ℝ)^(-σ)*Kb:=by
 have z:∀ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)=
   (((n:ℝ)^(-σ):ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
  intro n k
  rw[ē] at k
  exact ag3 (by omega) σ t
 rw[û rfl z]
 exact 𝓼 (λ n ↦ (n:ℝ)^(-σ)) (λ n ↦ æ (-Ý (t/(2*π)) n)) j
  (λ n _ _ ↦ by positivity)
  (λ n k _ ↦ by
   have B:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
   exact Ὗ B (by push_cast; linarith) (by linarith))
  A
lemma alw {A D:ℕ} (hA:1 ≤ A) {c K M ρ lam:ℝ} (C:0<c) (T:0 ≤ K)
  (w6:1 ≤ M) (S:2 ≤ c*M) (L:2*K ≤ c*M) (G:1 ≤ ρ) (Q:M ≤ ρ*lam):
  K/lam^D+(ρ/ρ^(A+D+1)-c*lam^A)*(lam*ρ^(A+D+1)) ≤ 0:=by
 have Z:0<ρ:=by linarith
 have vu:0<lam:=by
  by_contra h
  push Not at h
  nlinarith
 have V:ρ^(A+D+1)≠0:=by positivity
 set x:=ρ*lam with j
 have F:1 ≤ x:=by linarith
 have O:ρ/ρ^(A+D+1)*(lam*ρ^(A+D+1))=x:=by
  rw[j]; field_simp
 have R:c*lam^A*(lam*ρ^(A+D+1))=c*x^A*(x*ρ^D):=by
  rw[j]; ring
 have H:K/lam^D=K*ρ^D/x^D:=by
  rw[j,ŝ]
  have:lam^D≠0:=by positivity
  have:ρ^D≠0:=by positivity
  field_simp
 rw[sub_mul,O,R,H]
 have B:1 ≤ x^D:=Β F
 have q:1 ≤ ρ^D:=Β G
 have z:x ≤ x^A:=le_self_pow₀ F (by omega)
 have W:K*ρ^D/x^D ≤ K*ρ^D:=div_le_self (by positivity) B
 have X:c*x ≤ c*x^A:=î z C.le
 have P:c*M ≤ c*x:=î Q C.le
 set y:=c*x^A
 have U:2 ≤ y:=by linarith
 have J:2*K ≤ y:=by linarith
 have k:0 ≤ x*ρ^D:=by positivity
 have f1:0 ≤ (y-2)*(x*ρ^D):=Ģ (by linarith) k
 have f2:0 ≤ (y-2*K)*(x*ρ^D):=Ģ (by linarith) k
 have Y:0 ≤ K*(x*ρ^D-ρ^D):=Ģ T (by nlinarith)
 have f4:x ≤ x*ρ^D:=le_mul_of_one_le_right (by linarith) q
 nlinarith
lemma aqu {t θ p:ℝ} (C:1 ≤ t) (hθ:θ ≤ 3/10) (A:t ≤ p):
  p^(θ-1)*å (2000*p*(t^((5:ℕ)⁻¹:ℝ))^2) ≤ 45:=by
 have d:0<t:=by linarith
 have D:0<p:=by linarith
 set τ:=t^((5:ℕ)⁻¹:ℝ) with B
 have E:0<τ:=Ἆ d _
 rw[Ὶ (by positivity),Ὶ (by norm_num),ϰ E.le]
 have f:å 2000 ≤ 45:=by
  calc å 2000 ≤ å (45^2):=ϝ (by norm_num)
   _=45:=ϰ (by norm_num)
 have F:p^(θ-1)*å p=p^(θ-1/2):=by
  rw[Ἵ, ←  œ D]; congr 1; ring
 have G:p^(θ-1/2) ≤ t^(θ-1/2):=
  Ὗ d A (by linarith)
 have H:t^(θ-1/2) ≤ t^(-(1/5:ℝ)):=
  ĺ C (by linarith)
 have k:τ*t^(-(1/5:ℝ))=1:=by
  rw[B, ←  œ d]; norm_num
 have J:0 ≤ p^(θ-1/2):=by positivity
 calc p^(θ-1)*(å 2000*å p*τ)
   = å 2000*(τ*(p^(θ-1)*å p)):=by ring
  _=å 2000*(τ*p^(θ-1/2)):=by rw[F]
  _ ≤ 45*(τ*t^(-(1/5:ℝ))):=by
      gcongr
      exact G.trans H
  _=45:=by rw[k,ĝ]
lemma ar9 {A D:ℕ} (hA:1 ≤ A) {c K:ℝ} (hc:0<c) (hK:0 ≤ K) {P:ℕ} {t:ℝ}
  (Y:∀ N N':ℕ,P ≤ N → 1 ≤ N → (N:ℝ)<t → N' ≤ 2*N → 
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A))
  {M ρ σ:ℝ} (w6:1 ≤ M) (hMc:2 ≤ c*M) (hMK:2*K ≤ c*M) (s8:1 ≤ ρ)
  (ht:1024 ≤ t) (hL:ρ^(A+D+1)=Ñ t) (hθ:ρ/Ñ t ≤ 3/10)
  (hσ:1-ρ/Ñ t ≤ σ) {p q:ℕ} (H:1 ≤ p) (G:p ≤ q) (hq:q<2*p)
  (wu:(p:ℝ) ≤ 2*t^2):
  ‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖ ≤ 
   max (max 45 (P:ℝ)) (Ù M):=by
 have t8:0<t:=by linarith
 have ug:0<Ñ t:=ϑ (by linarith)
 have am9:0 ≤ ρ/Ñ t:=by positivity
 have O:0<σ:=by linarith
 have U:(0:ℝ)<p:=by exact_mod_cast H
 have C:(1:ℝ) ≤ p:=by exact_mod_cast H
 have hw:(p:ℝ)^(-σ) ≤ (p:ℝ)^(ρ/Ñ t-1):=
  ĺ C (by linarith)
 have h45:(45:ℝ) ≤ max (max 45 (P:ℝ)) (Ù M):=
  (ğ _ _).trans (ğ _ _)
 have T:‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖ ≤ 
   (p:ℝ)^(ρ/Ñ t):=by
  have:=y5 O t H G (Kb:=p) (λ m B Q ↦ by
   refine (𝓤 (Icc p m) (λ n ↦ -Ý (t/(2*π)) n)).trans ?_
   rw[Ὤ]
   have:m+1-p ≤ p:=by omega
   exact_mod_cast this)
  refine this.trans ?_
  calc (p:ℝ)^(-σ)*p ≤ (p:ℝ)^(ρ/Ñ t-1)*p:=by gcongr
   _=(p:ℝ)^(ρ/Ñ t):=by
    rw[Real.rpow_sub_one U.ne']; field_simp
 rcases ų t p with abh | wz
 ·
  have J:(t^((5:ℕ)⁻¹:ℝ))^5=t:=ΰ t8.le (by norm_num)
  have vh:0<t^((5:ℕ)⁻¹:ℝ):=Ἆ t8 _
  have afh:4 ≤ t^((5:ℕ)⁻¹:ℝ):=by
   have:(4:ℝ)^5 ≤ (t^((5:ℕ)⁻¹:ℝ))^5:=by rw[J]; norm_num; linarith
   exact (ὄ (by norm_num) vh.le (by norm_num)).mp this
  have:=y5 O t H G
   (Kb:=å (2000*p*(t^((5:ℕ)⁻¹:ℝ))^2)) (λ m B Q ↦ by
    have e:∑ n∈Icc p m,æ (-Ý (t/(2*π)) n)=
      (Ø ℂ) (∑ n∈Icc p m,æ (Ý (t/(2*π)) n)):=by
     rw[Ἔ]; exact û rfl (λ n _ ↦ Θ _)
    rw[e,Ἂ]
    apply 𝕵
    have hb:=ᾙ afh H B (by omega) (by
     rw[show (t^((5:ℕ)⁻¹:ℝ))^10=((t^((5:ℕ)⁻¹:ℝ))^5)^2 by ring,J]
     exact wu)
    rw[J] at hb
    exact hb)
  refine this.trans ((ą hw (ϒ _)).trans ?_)
  exact (aqu (by linarith) hθ abh).trans h45
 rcases Ῐ p P with W | V
 ·
  refine T.trans ?_
  have h1:(p:ℝ)^(ρ/Ñ t) ≤ (p:ℝ)^(1:ℝ):=
   ĺ C (by linarith)
  rw[Ϸ] at h1
  have Z:(p:ℝ) ≤ P:=by exact_mod_cast W.le
  exact h1.trans (Z.trans ((ļ _ _).trans (ğ _ _)))
 set j:=Ñ p/Ñ t with vu
 have X:Ñ p=j*ρ^(A+D+1):=by
  rw[hL,vu]; field_simp
 have ayx:ρ/Ñ t *Ñ p=ρ*j:=by rw[vu]; ring
 rcases Ῐ (ρ*j) M with v7 | hge
 ·
  refine T.trans ?_
  rw[ἂ U]
  refine (Ŏ.mpr ?_).trans (ļ _ _)
  rw[Ŵ,ayx]; exact v7.le
 ·
  have a5n:∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,æ (-Ý (t/(2*π)) n)‖ ≤ 
    1+Ù (K/j^D)*(p:ℝ)^(1-c*j^A):=by
   intro m B Q
   rw[ ←  Finset.Ioc_insert_left B,έ (by simp)]
   refine (Ś _ _).trans (Ŝ (ϐ (Η _)) ?_)
   have e:∑ n∈Ioc p m,æ (-Ý (t/(2*π)) n)=
     ∑ n∈Ioc p m,(n:ℂ)^(-((t:ℂ)*I)):=
    û rfl (λ n hn ↦ (𝓸 (by simp at hn; omega) t).symm)
   rw[e]
   exact Y p m V H wz (by omega)
  have hKb:0 ≤ 1+Ù (K/j^D)*(p:ℝ)^(1-c*j^A):=by positivity
  refine (y5 O t H G a5n).trans
   ((ą hw hKb).trans ?_)
  have xm:=alw (D:=D) hA hc hK w6 hMc hMK s8 hge
  rw[ ←  X,hL] at xm
  have e3:(p:ℝ)^(ρ/Ñ t-1)*(p:ℝ)^(1-c*j^A)=
    Ù ((ρ/Ñ t-c*j^A)*Ñ p):=by
   rw[ ←  œ U,ἂ U]; congr 1; ring
  have h1:(p:ℝ)^(ρ/Ñ t-1) ≤ 1:=
   Ῡ C (by linarith)
  calc (p:ℝ)^(ρ/Ñ t-1)*(1+Ù (K/j^D)*(p:ℝ)^(1-c*j^A))
    = (p:ℝ)^(ρ/Ñ t-1)+Ù (K/j^D)*
        ((p:ℝ)^(ρ/Ñ t-1)*(p:ℝ)^(1-c*j^A)):=by ring
   _ = (p:ℝ)^(ρ/Ñ t-1)+
         Ù (K/j^D+(ρ/Ñ t-c*j^A)*Ñ p):=by
       rw[e3,Į]
   _ ≤ 1+Ù 0:=by
       gcongr
   _ ≤ max (max 45 (P:ℝ)) (Ù M):=by rw[Real.exp_zero]; linarith
lemma ah9 {A D:ℕ} (hA:1 ≤ A) {c K:ℝ} (T:0<c) (hK:0 ≤ K) {V:ℕ}
  {t:ℝ}
  (W:∀ N N':ℕ,V ≤ N → 1 ≤ N → (N:ℝ)<t → N' ≤ 2*N → 
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A))
  {M ρ σ:ℝ} (w6:1 ≤ M) (hMc:2 ≤ c*M) (Y:2*K ≤ c*M) (s8:4 ≤ ρ)
  (ht:1024 ≤ t) (hL:ρ^(A+D+1)=Ñ t) (hσ:1-ρ/Ñ t ≤ σ)
  (be1:σ ≤ 3):
  ‖Î ((σ:ℂ)+t *I)‖ ≤ 
   max (max 45 (V:ℝ)) (Ù M)*(4*Ñ t)+5:=by
 have z:0<t:=by linarith
 have ug:0<Ñ t:=ϑ (by linarith)
 have hθ:ρ/Ñ t ≤ 1/4:=by
  have Q:ρ ≤ ρ^(A+D):=le_self_pow₀ (by linarith) (by omega)
  have P:ρ^(A+D+1)=ρ^(A+D)*ρ:= Ὓ _ _
  rw[ĕ ug, ←  hL,P]; nlinarith
 set uh:=max (max 45 (V:ℝ)) (Ù M) with aa9
 have O:0 ≤ uh:=ī (by norm_num) ((ğ 45 (V:ℝ)).trans (ğ _ _))
 set N:ℕ:=⌈t^2⌉₊ with an5
 have X:t^2 ≤ N:=Ϡ _
 have hN2:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have ht2:(1:ℝ) ≤ t^2:=by nlinarith
 have B:0<N:=by
  have:(0:ℝ)<N:=by linarith
  exact_mod_cast this
 have j:(0:ℝ)<N:=by exact_mod_cast B
 have F:(1:ℝ) ≤ N:=by exact_mod_cast B
 set s:ℂ:=(σ:ℂ)+t *I with J
 have wm:s.re=σ:=by simp[J]
 have afi:s.im=t:=by simp[J]
 have bc9:3/4 ≤ σ:=by linarith
 have hsU:s∈ἓ:=⟨by rw[wm]; linarith,by rw[afi]; linarith⟩
 rw[𝓡 hsU B]
 have G:∑ k∈Ó N,1/((k:ℂ)+1)^s=∑ n∈Icc 1 N,1/(n:ℂ)^s:=by
  rw[ ←  Ὡ,ᾅ,
   show N+1-1=N by omega]
  refine û rfl (λ k _ ↦ ?_)
  push_cast; ring_nf
 have u5:‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖ ≤ uh*(Ī 2 N+1):=by
  rw[G]
  refine ai5 _ N O (λ p q hp H hq hqN ↦ ?_)
  have hpN:(p:ℝ) ≤ N:=by exact_mod_cast (H.trans hqN)
  exact ar9 hA T hK W w6 hMc Y (by linarith) ht hL (by linarith) hσ hp H hq
   (by linarith)
 have a0g:6 ≤ Ñ t:=by
  have Q:Ù 6 ≤ 1024:=by
   have:=ὣ
   have e:Ù 6=Ù 1^6:=by rw[ ←  Ο]; norm_num
   rw[e]
   calc Ù 1^6 ≤ (2.7182818286:ℝ)^6:=by gcongr
    _ ≤ 1024:=by norm_num
  rw[Ὣ z]; linarith
 have aay:(2:ℝ)/3<Ñ 2:=by
  have:=ὠ; linarith
 have a0h:(Ī 2 N:ℝ)*Ñ 2 ≤ Ñ 2+2*Ñ t:=by
  have hp:2^Ī 2 N ≤ N:=n6 2 B.ne'
  have x6:((2:ℝ)^Ī 2 N) ≤ N:=by exact_mod_cast hp
  have:=ĥ (by positivity) x6
  rw[ń] at this
  have Z:(N:ℝ) ≤ 2*t^2:=by nlinarith
  have:=this.trans (ĥ j Z)
  rw[Ļ (by norm_num) (by positivity),ń] at this
  push_cast at this; linarith
 have ap3:(Ī 2 N:ℝ)+1 ≤ 4*Ñ t:=by
  have h0:(0:ℝ) ≤ Ī 2 N:=by positivity
  have:(Ī 2 N:ℝ) ≤ 1+3*Ñ t:=by
   by_contra T
   push Not at T
   have:(1+3*Ñ t)*Ñ 2<(Ī 2 N:ℝ)*Ñ 2:=
    sh T (by linarith)
   nlinarith
  linarith
 have ahv:t ≤ å N:=by
  have:å (t^2) ≤ å N:=ϝ X
  rwa[ϰ z.le] at this
 have yh:‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 1:=by
  rw[ź,ó B]
  have tu:(1-s).re=1-σ:=by simp[J]
  rw[tu]
  have um:t ≤ ‖s-1‖:=by
   have:=ň (s-1)
   have e:(s-1).im=t:=by simp[J]
   rw[e,Ċ z] at this; exact this
  have Q:(N:ℝ)^(1-σ) ≤ (N:ℝ)^((3:ℕ)⁻¹:ℝ):=
   ĺ F (by norm_num; linarith)
  have P:(N:ℝ)^((3:ℕ)⁻¹:ℝ) ≤ (t^3)^((3:ℕ)⁻¹:ℝ):=
   ϲ j.le (by nlinarith) (by norm_num)
  rw[Real.pow_rpow_inv_natCast z.le (by norm_num)] at P
  rw[ĕ (by linarith)]; linarith
 have a0f:‖s*∑' k,Ŀ s (k+N)‖ ≤ 4:=by
  refine (𝓪 (by rw[wm]; linarith) B).trans ?_
  rw[wm]
  have hsn:‖s‖ ≤ 2*t:=by
   rw[J]
   refine (Ś _ _).trans ?_
   rw[ĉ,ᾱ,ĝ,Ĺ,Ĺ,
    Ě,Ě,Ċ z,Ċ (by linarith:0<σ)]
   linarith
  have hNi:(N:ℝ)^(-σ) ≤ 1/t:=by
   have Q:(N:ℝ)^(-σ) ≤ (N:ℝ)^(-(1/2:ℝ)):=
    ĺ F (by linarith)
   have P:(N:ℝ)^(-(1/2:ℝ)) ≤ 1/t:=by
    rw[Ἶ j.le, ←  Ἵ, ←  ώ]
    exact Ἴ z ahv
   exact Q.trans P
  calc ‖s‖*((N:ℝ)^(-σ)/σ) ≤ (2*t)*((1/t)/(3/4)):=by gcongr
   _=8/3:=by field_simp; ring
   _ ≤ 4:=by norm_num
 calc ‖∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
       s*∑' k,Ŀ s (k+N)‖
    ≤  ‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖+‖(N:ℂ)^(1-s)/(s-1)‖+
       ‖s*∑' k,Ŀ s (k+N)‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ uh*(Ī 2 N+1)+1+4:=by gcongr
  _ ≤ uh*(4*Ñ t)+5:=by
      have:=î ap3 O
      linarith
lemma asa {A D:ℕ} (hA:1 ≤ A) (h:𝖜 A D):
  ∃ α<1,∃ B J,Ç.ᾶ α B J:=by
 obtain ⟨c,F,K',w2,J,Q⟩:=h
 set K:=max K' 0 with as7
 have hK:0 ≤ K:=ļ _ _
 set M:=max (max 1 (2/c)) (2*K/c) with af1
 have w6:1 ≤ M:=(ğ _ _).trans (ğ _ _)
 have hMc:2 ≤ c*M:=by
  have:2/c ≤ M:=(ļ _ _).trans (ğ _ _)
  have:=î this F.le
  rwa[qa _ F.ne'] at this
 have X:2*K ≤ c*M:=by
  have:2*K/c ≤ M:=ļ _ _
  have:=î this F.le
  rwa[qa _ F.ne'] at this
 set uh:=max (max 45 (w2:ℝ)) (Ù M) with aa9
 set E:ℕ:=A+D+1 with hE
 have hE0:(0:ℝ)<(E:ℝ):=by positivity
 set U:=max (max J 1024) (Ù (max ((4:ℝ)^E) (4*uh+5))) with bda
 refine ⟨1 - 1 / (E : ℝ), by have:0<1/(E:ℝ):=by positivity
                             linarith,2,U, ?_⟩
 intro s V tu arh
 set t:=|s.im| with z
 have af6:J ≤ t:=((ğ _ _).trans (ğ _ _)).trans V
 have ht:1024 ≤ t:=((ļ _ _).trans (ğ _ _)).trans V
 have t8:0<t:=by linarith
 have G:max ((4:ℝ)^E) (4*uh+5) ≤ Ñ t:=by
  rw[Ὣ t8]; exact (ļ _ _).trans V
 have hL4:(4:ℝ)^E ≤ Ñ t:=(ğ _ _).trans G
 have hLK:4*uh+5 ≤ Ñ t:=(ļ _ _).trans G
 have H:0<Ñ t:=ϑ (by linarith)
 set ρ:=Ñ t^((E:ℝ)⁻¹) with ba9
 have yw:0 ≤ ρ:=Ἀ H.le _
 have hL:ρ^E=Ñ t:=ΰ H.le (by omega)
 have a5p:4 ≤ ρ:=by
  have:(4:ℝ)^E ≤ ρ^E:=by rw[hL]; exact hL4
  exact (ὄ (by norm_num) yw (by omega)).mp this
 have hθ:Ñ t^(-(1-1/(E:ℝ)))=ρ/Ñ t:=by
  rw[show -(1-1/(E:ℝ))=(E:ℝ)⁻¹-1 by ring,rg H,Ϸ]
 rw[hθ] at tu
 have P:∀ N O:ℕ,w2 ≤ N → 1 ≤ N → (N:ℝ)<t → O ≤ 2*N → 
   ‖∑ n∈Ioc N O,(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A):=by
  intro N O h1 h1' h2 h3
  refine (Q t af6 N O h1 h2 h3).trans ?_
  have T:(1:ℝ) ≤ N:=by exact_mod_cast h1'
  have hy:0 ≤ (Ñ N/Ñ t)^D:=
   ἶ (Ū (ĵ T) H.le) D
  have:K'/(Ñ N/Ñ t)^D ≤ K/(Ñ N/Ñ t)^D:=
   ř (ğ _ _) hy
  exact ą (Ŏ.mpr this) (by positivity)
 have ñ:=ah9 (D:=D) hA F hK P w6 hMc X a5p ht hL tu arh
 have Y:‖Î s‖=‖Î ((s.re:ℂ)+t *I)‖:=by
  rcases ų 0 s.im with W | W
  ·rw[z,ġ W,Complex.re_add_im]
  ·have e:(s.re:ℂ)+t *I=(Ø ℂ) s:=by
    apply Ὥ <;> simp[z,Ϟ W]
   rw[e,riemannZeta_conj,Ἂ]
 rw[Y,Real.rpow_two]
 refine ñ.trans ?_
 have ak5:0 ≤ uh:=ī (by norm_num) ((ğ 45 (w2:ℝ)).trans (ğ _ _))
 nlinarith
lemma aqw {A D:ℕ} (b:1 ≤ A) (h:𝖜 A D):Ç.Ų:=
 Ç.apt (asa b h)
lemma aft {A D:ℕ} (b:1 ≤ A) (h:𝖜 A D):È.Ų:=
 (show Ç.Ų↔È.Ų from Iff.rfl).mp (aqw b h)
end Ë
end
section
namespace Ì
open Finset Ä
noncomputable def ő (x:ℝ):ℝ:=|x-round x|
lemma 𝖐 (x:ℝ):0 ≤ ő x:=Ŕ _
lemma 𝓥 (x:ℝ):ő x ≤ 1/2:=abs_sub_round x
noncomputable def ĭ (H θ:ℝ):ℝ:=
 if ő θ=0 then 2*H else min (2*H) (1/(2*ő θ))
lemma 𝓮 (H θ:ℝ):ĭ H θ ≤ 2*H:=by
 unfold ĭ
 split_ifs
 ·exact ì
 ·exact min_le_left _ _
lemma aqx {H θ:ℝ} (h:0<ő θ):ĭ H θ ≤ 1/(2*ő θ):=by
 unfold ĭ
 rw[ã h.ne']
 exact min_le_right _ _
lemma ὐ {H:ℝ} (g:0 ≤ H) (θ:ℝ):0 ≤ ĭ H θ:=by
 unfold ĭ
 split_ifs
 ·linarith
 ·exact le_min (by linarith) (by have:=𝖐 θ; positivity)
lemma ag4 (S:Finset ℤ) (D:ℝ) (J:∀ g∈S,∀ g'∈S,|((g-g':ℤ):ℝ)| ≤ D):
  S.card ≤ ⌊D⌋₊+1:=by
 classical
 rcases S.eq_empty_or_nonempty with rfl | B
 ·simp
 set g₀:=S.min' B with hg₀
 have H:𝔦 (λ g:ℤ ↦ (g-g₀).toNat) S (Ó (⌊D⌋₊+1)):=by
  intro g z
  rw[ŉ] at z
  rw[ŉ,ŏ]
  have L:g₀ ≤ g:=S.min'_le g z
  have E:=J g z g₀ (S.min'_mem B)
  have M:((g-g₀).toNat:ℝ) ≤ D:=by
   have e:(((g-g₀).toNat:ℕ):ℤ)=g-g₀:=ll (by omega)
   have K:(((g-g₀).toNat:ℕ):ℝ)=((g-g₀:ℤ):ℝ):=by exact_mod_cast e
   rw[K]
   exact ī (ὡ _) E
  have G:=rv M
  exact o3 G
 have k:ᾪ (λ g:ℤ ↦ (g-g₀).toNat) S:=by
  intro a A b C u
  rw[ŉ] at A C
  have L:g₀ ≤ a:=S.min'_le a A
  have E:g₀ ≤ b:=S.min'_le b C
  simp only at u
  omega
 have:=Ἕ _ H k
 rwa[Ἥ] at this
lemma ak6 (x:ℝ):|((round x:ℤ):ℝ)| ≤ |x|+1/2:=by
 have h:=abs_sub_round x
 have:=ἕ (round x:ℝ) x
 rw[ὂ] at h
 linarith
lemma afu (α:ℝ) (hα:α≠0) (H:ℕ) (a b:ℝ) (hab:a ≤ b):
  (((Ioo (-(H:ℤ)) H).filter λ g:ℤ ↦ a ≤ ő (α*g)∧ő (α*g)<b).card:ℝ) ≤ 
   4*(H*|α|+3)*((b-a)/|α|+1):=by
 classical
 have S:0< |α|:=ῥ.mpr hα
 set W:=(Ioo (-(H:ℤ)) H).filter λ g:ℤ ↦ a ≤ ő (α*g)∧ő (α*g)<b with Z
 set f:ℤ → ℤ × Bool:=λ g ↦ (round (α*g),decide (0 ≤ α*g-round (α*g))) with X
 set R:ℤ:=⌈(H:ℝ)*|α|⌉+1 with U
 have yu:∀ c∈W.image f,(W.filter λ g ↦ f g=c).card ≤ ⌊(b-a)/|α|⌋₊+1:=by
  intro c _
  apply ag4
  intro g D C z
  rw[ú,Z,ú] at D z
  have L:f g=f C:=D.2.trans z.2.symm
  simp only[X,ὰ,decide_eq_decide] at L
  obtain ⟨O,V⟩:=L
  have A:=D.1.2.1
  have j:=D.1.2.2
  have E:=z.1.2.1
  have G:=z.1.2.2
  simp only[ő] at A j E G
  have yc:|α*g-α*C| ≤ b-a:=by
   rw[O] at A j
   by_cases M:0 ≤ α*g-round (α*C)
   ·have J:0 ≤ α*C-round (α*C):=by
     have:=V.mp (by rw[O] at *; exact M)
     exact this
    rw[ġ M] at A j
    rw[ġ J] at E G
    rw[ö]; constructor <;> linarith
   ·push Not at M
    have J:α*C-round (α*C)<0:=by
     by_contra K
     push Not at K
     apply absurd (V.mpr K)
     rw[O]
     linarith
    rw[Ϟ M] at A j
    rw[Ϟ J] at E G
    rw[ö]; constructor <;> linarith
  have:|α| *|((g-C:ℤ):ℝ)| ≤ b-a:=by
   rw[ ←  Ἦ]; push_cast; rw[mul_sub]; exact yc
  rw[Ĥ S]
  linarith
 have Q:W.image f ⊆ (Icc (-R) R) ×ˢ (univ:Finset Bool):=by
  intro c K
  rw[Ŧ] at K
  obtain ⟨g,D,rfl⟩:=K
  rw[Z,ú,ᾳ] at D
  simp only[X]
  rw[Ň,ē]
  refine ⟨?_,𝔭 _⟩
  have P:=ak6 (α*g)
  have h2:|α*(g:ℝ)| ≤ |α| *H:=by
   rw[Ἦ]
   apply î _ (Ŕ _)
   rw[ö]
   constructor
   ·have:(-(H:ℤ):ℝ)<g:=by exact_mod_cast D.1.1
    push_cast at this; linarith
   ·have:(g:ℝ)<(H:ℤ):=by exact_mod_cast D.1.2
    push_cast at this; linarith
  have h3:(H:ℝ)*|α| ≤ ⌈(H:ℝ)*|α|⌉:=Int.le_ceil _
  have Y:|((round (α*g):ℤ):ℝ)|<(R:ℝ):=by
   rw[U]; push_cast; linarith
  have h5:|round (α*g)|<R:=by exact_mod_cast Y
  rw[Ϙ] at h5
  constructor <;> omega
 have T:((W.image f).card:ℝ) ≤ 2*(2*((H:ℝ)*|α|)+5):=by
  have P:=Ž Q
  rw[ᾫ,ᾴ,ύ,Fintype.card_bool] at P
  have h2:((R+1- -R).toNat:ℝ) ≤ 2*((H:ℝ)*|α|)+5:=by
   have h3:(0:ℤ) ≤ R+1- -R:=by
    have:(0:ℤ) ≤ ⌈(H:ℝ)*|α|⌉:=Int.ceil_nonneg (by positivity)
    omega
   have e:(((R+1- -R).toNat:ℕ):ℤ)=R+1- -R:=ll h3
   have e':(((R+1- -R).toNat:ℕ):ℝ)=((R+1- -R:ℤ):ℝ):=by exact_mod_cast e
   rw[e',U]
   push_cast
   have:=Int.ceil_lt_add_one ((H:ℝ)*|α|)
   linarith
  have Y:((W.image f).card:ℝ) ≤ ((R+1- -R).toNat:ℝ)*2:=by exact_mod_cast P
  linarith
 have u5:=ᾭ W _ yu
 have hfl:((⌊(b-a)/|α|⌋₊:ℕ):ℝ) ≤ (b-a)/|α|:=
  ὦ (Ū (by linarith) S.le)
 calc (W.card:ℝ) ≤ ((⌊(b-a)/|α|⌋₊+1:ℕ):ℝ)*((W.image f).card:ℝ):=by
       exact_mod_cast u5
  _ ≤ ((b-a)/|α|+1)*(2*(2*((H:ℝ)*|α|)+5)):=by
      apply Ď _ T (Ĝ _) (by positivity)
      push_cast; linarith
  _ ≤ 4*(H*|α|+3)*((b-a)/|α|+1):=by
      have:0 ≤ (b-a)/|α|+1:=by
       have:=Ū (show 0 ≤ b-a by linarith) S.le
       linarith
      nlinarith
lemma aqy (α:ℝ) (E:α≠0) (hα:|α| ≤ 1/2) (H:ℕ) (hH:1 ≤ H*|α|):
    ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ 100*(H:ℝ)^2*|α| *(1+Ñ (1/|α|)):=by
  classical
  have C:0< |α|:=ῥ.mpr E
  have hH0:(0:ℝ) ≤ H:=Ĝ _
  set G:=Ioo (-(H:ℤ)) H with hG
  set A:=⌊1/(2*|α|)⌋₊ with L
  set ι:ℤ → ℕ:=λ g ↦ ⌊ő (α*g)/|α|⌋₊ with hι
  have Z:∀ g∈G,ι g∈Ó (A+1):=by
    intro g _
    rw[ŏ,𝔴]
    apply Nat.floor_le_floor
    rw[ħ C (by positivity)]
    have:=𝓥 (α*g)
    nlinarith
  rw[ ←  ὢ Z]
  have M:∀ i:ℕ,(((G.filter λ g ↦ ι g=i).card:ℝ)) ≤ 8*(H*|α|+3):=by
    intro i
    have W:G.filter (λ g ↦ ι g=i) ⊆ G.filter λ g:ℤ ↦ 
        (i:ℝ)*|α| ≤ ő (α*g)∧ő (α*g)<((i:ℝ)+1)*|α|:=by
      intro g D
      rw[ú] at D ⊢
      refine ⟨D.1, ?_⟩
      have B:0 ≤ ő (α*g)/|α|:=Ū (𝖐 _) C.le
      have J:=(Nat.floor_eq_iff B).mp D.2
      rw[Ĥ C,div_lt_iff₀ C] at *
      exact ⟨J.1,J.2⟩
    have h:=afu α E H ((i:ℝ)*|α|) (((i:ℝ)+1)*|α|) (by nlinarith)
    have e:(((i:ℝ)+1)*|α|-(i:ℝ)*|α|)/|α|+1=2:=by field_simp; ring
    rw[e] at h
    calc (((G.filter λ g ↦ ι g=i).card:ℝ)) ≤ ((G.filter λ g:ℤ ↦ 
          (i:ℝ)*|α| ≤ ő (α*g)∧ő (α*g)<((i:ℝ)+1)*|α|).card:ℝ):=by
          exact_mod_cast Ž W
      _ ≤ 4*(H*|α|+3)*2:=h
      _=8*(H*|α|+3):=by ring
  have T:∀ i∈Ó (A+1),∑ g∈G.filter (λ g ↦ ι g=i),ĭ H (α*g) ≤ 
      8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
    intro i _
    have X:∀ g∈G.filter (λ g ↦ ι g=i),
        ĭ H (α*g) ≤ (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      intro g D
      split_ifs with S
      · exact 𝓮 _ _
      · rw[ú] at D
        have B:0 ≤ ő (α*g)/|α|:=Ū (𝖐 _) C.le
        have J:=(Nat.floor_eq_iff B).mp D.2
        have hi:(1:ℝ) ≤ i:=by exact_mod_cast Ὺ.mpr S
        have h2:(i:ℝ)*|α| ≤ ő (α*g):=by
          have:=J.1; rwa[Ĥ C] at this
        have h3:0<ő (α*g):=ἰ (by positivity) h2
        refine (aqx h3).trans ?_
        rw[ħ (by positivity) (by positivity)]
        nlinarith
    have P:0 ≤ (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      split_ifs <;> positivity
    calc ∑ g∈G.filter (λ g ↦ ι g=i),ĭ H (α*g)
         ≤  ∑ _g∈G.filter (λ g ↦ ι g=i),(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          đ X
      _ = ((G.filter λ g ↦ ι g=i).card:ℝ)*
            (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
          rw[ķ,Ł]
      _ ≤ 8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          ą (M i) P
  refine (đ T).trans ?_
  rw[ ←  Ħ,fq]
  simp only[Nat.succ_ne_zero,if_false,if_true]
  have Q:∑ i∈Ó A,1/(2*((i+1:ℕ):ℝ)*|α|)=
      (č A:ℝ)/(2*|α|):=by
    rw[č,Rat.cast_sum,ϸ]
    apply û rfl
    intro i _
    push_cast
    field_simp
  rw[Q]
  have Y:0 ≤ Ñ (1/|α|):=ĵ (by rw[Ĥ C]; linarith)
  have bdb:Ñ A ≤ Ñ (1/|α|):=by
    rcases ό A with B | B
    · rw[B,mw,Real.log_zero]; exact Y
    · apply ĥ (by exact_mod_cast B)
      have:=ὦ (show 0 ≤ 1/(2*|α|) by positivity)
      rw[ ←  L] at this
      calc (A:ℝ) ≤ 1/(2*|α|):=this
        _ ≤ 1/|α|:=by
          apply Ş (by norm_num) C (by linarith)
  have hh:=nb A
  have F:1/(2*|α|) ≤ (H:ℝ)/2:=by
    rw[ħ (by positivity) (by norm_num)]; nlinarith
  have O:0 ≤ (č A:ℝ):=by
    rw[č]; push_cast; positivity
  have U:(č A:ℝ)/(2*|α|) ≤ ((H:ℝ)/2)*(1+Ñ (1/|α|)):=by
    rw[ᾮ,Ŵ]
    apply Ď F (by linarith) O (by positivity)
  have V:(H:ℝ)*|α|+3 ≤ 4*((H:ℝ)*|α|):=by linarith
  calc 8*((H:ℝ)*|α|+3)*((č A:ℝ)/(2*|α|)+2*(H:ℝ))
       ≤  8*(4*((H:ℝ)*|α|))*(((H:ℝ)/2)*(1+Ñ (1/|α|))+2*(H:ℝ)):=by
        have B:0 ≤ (č A:ℝ)/(2*|α|)+2*(H:ℝ):=by positivity
        apply Ď (by linarith) (by linarith) B (by positivity)
    _=16*(H:ℝ)^2
 * |α| *(1+Ñ (1/|α|))+64*(H:ℝ)^2*|α|:=by ring
    _ ≤ 100*(H:ℝ)^2*|α| *(1+Ñ (1/|α|)):=by
        have:0 ≤ (H:ℝ)^2*|α|:=by positivity
        nlinarith
open É (æ Ř Η Θ Ὂ)
lemma auv:æ 0=1:=by simpa using Ὂ 0
lemma 𝔁 {ι:Type*} (t:Finset ι) (f:ι → ℝ):æ (∑ i∈t,f i)=∏ i∈t,æ (f i):=by
 classical
 refine n7 t ?_ ?_
 ·simp[auv]
 ·intro i t d g
  rw[έ d,os d,Ř,g]
lemma aox (θ:ℝ) (n:ℕ):æ (n*θ)=æ θ^n:=by
 unfold æ
 rw[ ←  n9]
 congr 1
 push_cast
 ring
lemma Ὼ (H:ℕ):(Ioo (-(H:ℤ)) H).card=2*H-1:=by
 rw[Int.card_Ioo]; omega
lemma aoy (H:ℕ) (f:ℤ → ℂ):
  ∑ g∈Ioo (-(H:ℤ)) H,f g=∑ j∈Ó (2*H-1),f ((j:ℤ)-(H-1)):=by
 symm
 apply Finset.sum_bij' (λ (j:ℕ) _ ↦ (j:ℤ)-(H-1)) (λ (g:ℤ) _ ↦ (g+(H-1)).toNat)
 ·intro j d; rw[ŏ] at d; rw[ᾳ]; omega
 ·intro g c; rw[ᾳ] at c; rw[ŏ]; omega
 ·intro j _; omega
 ·intro g c; rw[ᾳ] at c; omega
 ·intro j _; rfl
lemma ak8 (θ:ℝ):4*ő θ ≤ ‖æ θ-1‖:=by
 set x:=θ-round θ with B
 have A:æ θ=æ x:=by
  rw[B,ro,Ř,
   show -((round θ:ℤ):ℝ)=((-round θ:ℤ):ℝ) by push_cast; ring,Ὂ,ĝ]
 have q:‖æ x-1‖=2*|ľ (Ē*x)|:=by
  unfold æ
  rw[Ŵ,Complex.norm_exp_I_mul_ofReal_sub_one,Ě,Ἦ,ἆ,
   show 2*Ē*x/2=Ē*x by ring]
 have J:|x| ≤ 1/2:=𝓥 θ
 have F:2*|x| ≤ |ľ (Ē*x)|:=by
  have H:0 ≤ Ē*|x|:=by positivity
  have G:Ē*|x| ≤ Ē/2:=by nlinarith[Ŗ]
  have j:=Real.mul_le_sin H G
  have E:2/Ē*(Ē*|x|)=2*|x|:=by field_simp
  rw[E] at j
  rcases ų 0 x with D | D
  ·rw[ġ D] at j ⊢
   rw[ġ (by linarith)]
   exact j
  ·rw[Ϟ D] at j ⊢
   have e:ľ (Ē*x)=-ľ (Ē*-x):=by
    rw[mul_neg,Real.sin_neg,neg_neg]
   rw[e,ſ,ġ (by linarith)]
   exact j
 have:ő θ=|x|:=rfl
 rw[A,q,this]
 linarith
lemma ak9 (H:ℕ) (θ:ℝ):‖∑ g∈Ioo (-(H:ℤ)) H,æ (θ*g)‖ ≤ ĭ H θ:=by
 have z:‖∑ g∈Ioo (-(H:ℤ)) H,æ (θ*g)‖ ≤ 2*H:=by
  refine (ŀ _ _).trans ?_
  simp only[Η,ķ,Ł,ĝ]
  rw[Ὼ]
  have:((2*H-1:ℕ):ℝ) ≤ 2*H:=by
   have:2*H-1 ≤ 2*H:=Nat.sub_le _ _
   exact_mod_cast this
  exact this
 unfold ĭ
 split_ifs with E
 ·exact z
 ·refine le_min z ?_
  have hν:0<ő θ:=lt_of_le_of_ne (𝖐 θ) (ᾆ E)
  rw[aoy H]
  have A:∀ j:ℕ,æ (θ*(((j:ℤ)-(H-1):ℤ):ℝ))=
    æ (θ*(-(H:ℝ)+1))*æ θ^j:=by
   intro j
   rw[ ←  aox, ←  Ř]
   congr 1
   push_cast
   ring
  simp_rw[A]
  rw[ ←  Ħ,ĉ,Η,Œ]
  have ñ:=ak8 θ
  have B:æ θ≠1:=by
   intro h; rw[h,Α,Ἇ] at ñ; linarith
  rw[geom_sum_eq B,ź]
  have C:‖æ θ^(2*H-1)-1‖ ≤ 2:=by
   refine (Ũ _ _).trans ?_
   rw[ἲ,Η,ᾞ,Č]
   norm_num
  have D:0<‖æ θ-1‖:=by linarith
  rw[ħ D (by positivity)]
  nlinarith
def Š {k:ℕ} (θ:Fin k → ℝ) (v:Fin k → ℤ):ℝ:=∑ j,θ j*(v j:ℝ)
lemma ay1 {k:ℕ} {ι:Type*} (θ:Fin k → ℝ) (t:Finset ι) (v:ι → Fin k → ℤ):
  Š θ (∑ i∈t,v i)=∑ i∈t,Š θ (v i):=by
 unfold Š
 simp only[pz,Int.cast_sum,Ħ]
 rw[ϱ]
lemma ay2 {k:ℕ} (θ:Fin k → ℝ) (a b:Fin k → ℤ):Š θ (a-b)=Š θ a-Š θ b:=by
 unfold Š
 simp only[rt,Int.cast_sub,mul_sub,Ἡ]
noncomputable def W (k:ℕ) (X:Finset ℤ) (θ:Fin k → ℝ):ℂ:=∑ y∈X,æ (Š θ (Ŋ k y))
lemma a1j (k s:ℕ) (X:Finset ℤ) (θ:Fin k → ℝ):
  W k X θ^s=∑ x∈ï s X,æ (Š θ (Ú k s x)):=by
 simp_rw[𝔡,ay1,𝔁]
 rw[W, ←  Fin.prod_const,Ῠ]
def Ţ (k s:ℕ) (q:(Fin s → ℤ) × (Fin s → ℤ)):Fin k → ℤ:=Ú k s q.1-Ú k s q.2
lemma 𝓔 (k s:ℕ) (X:Finset ℤ) (θ:Fin k → ℝ):
  ((‖W k X θ‖^(2*s):ℝ):ℂ)=∑ q∈ï s X ×ˢ ï s X,æ (Š θ (Ţ k s q)):=by
 have d:((‖W k X θ‖^(2*s):ℝ):ℂ)=W k X θ^s*(Ø ℂ) (W k X θ^s):=by
  rw[ῦ,ἲ]
  push_cast
  ring
 rw[d,a1j,Ἔ,ὕ,ἦ]
 apply û rfl
 intro x _
 apply û rfl
 intro z _
 rw[ ←  Θ, ←  Ř,Ţ,ay2]
 ring_nf
noncomputable def ϔ (k s:ℕ) (X:Finset ℤ) (h:Fin k → ℤ):ℕ:=
 ((ï s X ×ˢ ï s X).filter λ q ↦ Ţ k s q=h).card
lemma ᾊ {M:Type*} [AddCommMonoid M] [Module ℕ M] (k s:ℕ) (X:Finset ℤ)
  (f:(Fin k → ℤ) → M):
  ∑ q∈ï s X ×ˢ ï s X,f (Ţ k s q)=
   ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),ϔ k s X h•f h:=by
 classical
 rw[ ←  ὢ (g:=Ţ k s)
  (t:=(ï s X ×ˢ ï s X).image (Ţ k s)) (λ q j ↦ ὃ _ j)]
 apply û rfl
 intro h _
 rw[û rfl (g:=λ _ ↦ f h) (λ q j ↦ by rw[(ú.mp j).2]),
  ķ,ϔ]
lemma 𝔟 (k s:ℕ) (X:Finset ℤ) (h:Fin k → ℤ):ϔ k s X h ≤ J k s X:=
 x5 k s X h
def Ρ {k:ℕ} (α:Fin k → ℝ) (h:Fin k → ℤ):Fin k → ℝ:=λ j ↦ α j*h j
lemma ala (k s:ℕ) (X:Finset ℤ) (α:Fin k → ℝ):
  ∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s) ≤ 
   ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℝ)*‖W k X (Ρ α h)‖:=by
 have z:∀ (m:ℤ) (h:Fin k → ℤ),
   Š (λ j ↦ α j*(m:ℝ)^(j.val+1)) h=Š (Ρ α h) (Ŋ k m):=by
  intro m h
  unfold Š Ρ Ŋ
  apply û rfl
  intro j _
  push_cast
  ring
 have A:((∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s):ℝ):ℂ)=
   ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℂ)*W k X (Ρ α h):=by
  push_cast
  simp_rw[ ←  Complex.ofReal_pow,𝓔]
  rw[ϱ]
  simp_rw[z]
  have:=ᾊ k s X (λ h ↦ ∑ m∈X,æ (Š (Ρ α h) (Ŋ k m)))
  rw[this]
  apply û rfl
  intro h _
  rw[Ł,W]
 have q:∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s)=
   ‖∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℂ)*W k X (Ρ α h)‖:=by
  rw[ ←  A,Ĺ,Ě,ġ (by positivity)]
 rw[q]
 refine (ŀ _ _).trans (ϐ ?_)
 apply û rfl
 intro h _
 rw[ĉ,ὴ]
lemma aoz (k s:ℕ) (X:Finset ℤ) (α:Fin k → ℝ) (A:Fin k → ℕ)
  (L:∀ q∈ï s X ×ˢ ï s X,∀ j,|Ţ k s q j|<A j):
  ∑ h∈ϻ (λ j ↦ Ioo (-(A j:ℤ)) (A j)),‖W k X (Ρ α h)‖^(2*s) ≤ 
   (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
 classical
 set D:=ϻ (λ j ↦ Ioo (-(A j:ℤ)) (A j)) with K
 have O:((∑ h∈D,‖W k X (Ρ α h)‖^(2*s):ℝ):ℂ)=
   ∑ q∈ï s X ×ˢ ï s X,∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),
    æ ((α j*(Ţ k s q j:ℝ))*g):=by
  push_cast
  simp_rw[ ←  Complex.ofReal_pow,𝓔]
  rw[ϱ]
  apply û rfl
  intro q _
  rw[Ῠ]
  apply û rfl
  intro h _
  unfold Š Ρ
  rw[𝔁]
  apply o6 rfl
  intro j _
  congr 1
  ring
 have G:∑ h∈D,‖W k X (Ρ α h)‖^(2*s) ≤ 
   ∑ q∈ï s X ×ˢ ï s X,∏ j,ĭ (A j) (α j*(Ţ k s q j:ℝ)):=by
  have Q:∑ h∈D,‖W k X (Ρ α h)‖^(2*s)=
    ‖((∑ h∈D,‖W k X (Ρ α h)‖^(2*s):ℝ):ℂ)‖:=by
   rw[Ĺ,Ě,ġ (by positivity)]
  rw[Q,O]
  refine (ŀ _ _).trans (đ λ q _ ↦ ?_)
  rw[ra]
  apply 𝕳 (λ j _ ↦ ċ _)
  intro j _
  exact ak9 (A j) _
 refine G.trans ?_
 have E:∀ (j:Fin k) (g:ℤ),0 ≤ ĭ (A j) (α j*g):=
  λ j g ↦ ὐ (Ĝ _) _
 rw[ᾊ (M:=ℝ) k s X (λ h ↦ ∏ j,ĭ (A j) (α j*(h j:ℝ)))]
 calc ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),ϔ k s X h•∏ j,ĭ (A j) (α j*(h j:ℝ))
    ≤  ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(J k s X:ℝ)*∏ j,ĭ (A j) (α j*(h j:ℝ)):=by
       apply đ
       intro h _
       rw[Ł]
       apply ą _ (𝕯 λ j _ ↦ E j _)
       exact_mod_cast 𝔟 k s X h
  _ ≤ ∑ h∈D,(J k s X:ℝ)*∏ j,ĭ (A j) (α j*(h j:ℝ)):=by
      apply Ŷ
      ·intro h N
       rw[Ŧ] at N
       obtain ⟨q,P,rfl⟩:=N
       rw[K,ὲ]
       intro j
       have:=L q P j
       rw[Ϙ] at this
       rw[ᾳ]
       exact this
      ·intro h _ _
       exact Ģ (Ĝ _) (𝕯 λ j _ ↦ E j _)
  _ = (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
      rw[ ←  Ħ,Ῠ]
lemma ase {ι:Type*} (t:Finset ι) (w a:ι → ℝ) (E:∀ i∈t,0 ≤ w i)
  (H:∀ i∈t,0 ≤ a i) (s:ℕ) (P:1 ≤ s):
  (∑ i∈t,w i*a i)^(2*s) ≤ 
   (∑ i∈t,w i)^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
 set k:=∑ i∈t,w i with K
 have A:0 ≤ k:=ŧ E
 rcases A.eq_or_lt with L | D
 ·have ñ:∀ i∈t,w i=0:=(Finset.sum_eq_zero_iff_of_nonneg E).mp L.symm
  have:∑ i∈t,w i*a i=0:=Finset.sum_eq_zero λ i B ↦ by rw[ñ i B,þ]
  rw[this,zero_pow (by omega)]
  apply Ģ (Ģ (ἶ A _) (ŧ λ i _ ↦ ĩ _))
  exact ŧ λ i B ↦ ἶ (H i B) _
 have C:=Real.pow_arith_mean_le_arith_mean_pow t (λ i ↦ w i/k) a
  (λ i B ↦ Ū (E i B) A) (by rw[ ←  ϸ,div_self D.ne'])
  H s
 have M:∑ i∈t,w i/k *a i=(∑ i∈t,w i*a i)/k:=by
  rw[ϸ]; apply û rfl; intro i _; ring
 have N:∑ i∈t,w i/k *a i^s=(∑ i∈t,w i*a i^s)/k:=by
  rw[ϸ]; apply û rfl; intro i _; ring
 rw[M,N,ἀ,ħ (Ķ D _) D] at C
 have O:(∑ i∈t,w i*a i)^s ≤ k^(s-1)*∑ i∈t,w i*a i^s:=by
  have e:k^s=k^(s-1)*k:=by rw[ ←  Ὓ]; congr 1; omega
  rw[e] at C
  nlinarith[Ķ D (s-1)]
 have G:0 ≤ ∑ i∈t,w i*a i:=ŧ λ i B ↦ Ģ (E i B) (H i B)
 have J:=Finset.sum_mul_sq_le_sq_mul_sq t w (λ i ↦ a i^s)
 calc (∑ i∈t,w i*a i)^(2*s)=((∑ i∈t,w i*a i)^s)^2:=by ring
  _ ≤ (k^(s-1)*∑ i∈t,w i*a i^s)^2:=
      Ĉ (ἶ G _) O 2
  _ = k^(2*s-2)*(∑ i∈t,w i*a i^s)^2:=by
      rw[ŝ, ←  ἷ]; congr 2; omega
  _ ≤ k^(2*s-2)*((∑ i∈t,w i^2)*∑ i∈t,(a i^s)^2):=
      î J (ἶ A _)
  _ = k^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
      rw[ϋ]; congr 2
      apply û rfl; intro i _; ring
lemma 𝓗 (k s:ℕ) (X:Finset ℤ):
  ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℝ)=
   ((ï s X ×ˢ ï s X).card:ℝ):=by
 have:=ᾊ (M:=ℝ) k s X (λ _ ↦ (1:ℝ))
 simp only[Ł,ĝ,ķ] at this
 rw[ ←  this]
lemma asf (k s:ℕ) (R:1 ≤ s) (X:Finset ℤ) (α:Fin k → ℝ) (A:Fin k → ℕ)
  (D:∀ q∈ï s X ×ˢ ï s X,∀ j,|Ţ k s q j|<A j):
  (∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
   (((ï s X ×ˢ ï s X).card:ℝ))^(2*s-1)*(J k s X:ℝ)^2*
    ∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
 classical
 set u:=(ï s X ×ˢ ï s X).image (Ţ k s) with G
 set B:=((ï s X ×ˢ ï s X).card:ℝ) with U
 have Q:0 ≤ ∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s):=
  ŧ λ _ _ ↦ by positivity
 have L:=ala k s X α
 have S:=ase u (λ h ↦ (ϔ k s X h:ℝ)) (λ h ↦ ‖W k X (Ρ α h)‖)
  (λ _ _ ↦ Ĝ _) (λ _ _ ↦ ċ _) s R
 have M:∑ h∈u,(ϔ k s X h:ℝ)^2 ≤ (J k s X:ℝ)*B:=by
  calc ∑ h∈u,(ϔ k s X h:ℝ)^2 ≤ ∑ h∈u,(J k s X:ℝ)*(ϔ k s X h:ℝ):=by
        apply đ
        intro h _
        rw[sq]
        apply ą _ (Ĝ _)
        exact_mod_cast 𝔟 k s X h
   _=(J k s X:ℝ)*B:=by rw[ ←  Ħ,𝓗]
 have E:∑ h∈u,‖W k X (Ρ α h)‖^(2*s) ≤ 
   (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
  refine ī ?_ (aoz k s X α A D)
  apply Ŷ
  ·intro h N
   rw[G,Ŧ] at N
   obtain ⟨q,Y,rfl⟩:=N
   rw[ὲ]
   intro j
   have:=D q Y j
   rw[Ϙ] at this
   rw[ᾳ]
   exact this
  ·intro _ _ _; positivity
 have T:0 ≤ ∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=
  𝕯 λ j _ ↦ ŧ λ g _ ↦ ὐ (Ĝ _) _
 have K:0 ≤ B:=Ĝ _
 have O:(0:ℝ) ≤ J k s X:=Ĝ _
 calc (∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s)
    ≤  (∑ h∈u,(ϔ k s X h:ℝ)*‖W k X (Ρ α h)‖)^(2*s):=
       Ĉ Q L _
  _ ≤ (∑ h∈u,(ϔ k s X h:ℝ))^(2*s-2)*(∑ h∈u,(ϔ k s X h:ℝ)^2)*
        (∑ h∈u,‖W k X (Ρ α h)‖^(2*s)):=S
  _ ≤ B^(2*s-2)*((J k s X:ℝ)*B)*
       ((J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g)):=by
      rw[𝓗]
      apply Ď (î M (ἶ K _)) E
       (ŧ λ _ _ ↦ by positivity) (by positivity)
  _ = B^(2*s-1)*(J k s X:ℝ)^2*
       ∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
      rw[show 2*s-1=(2*s-2)+1 by omega,Ὓ]
      ring
noncomputable def ψ (t x:ℝ):ℝ:=-(t/(2*Ē))*Ñ x
lemma ᾐ (t:ℝ) {n:ℕ} (A:1 ≤ n):
  (n:ℂ)^(-((t:ℂ)*Ὠ))=æ (ψ t n):=by
 have z:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
 rw[ΐ z,æ,ψ]
 have k:Complex.log (n:ℂ)=((Ñ n:ℝ):ℂ):=by
  rw[ ←  m7,ῗ (Ĝ n)]
 rw[k]
 congr 1
 have j:(Ē:ℂ)≠0:=by exact_mod_cast qd
 push_cast
 field_simp
lemma ϗ (g:ℕ → ℂ) (N f:ℕ) (h:N ≤ f):
  ∑ n∈Ioc N f,(g n-g (n+1))=g (N+1)-g (f+1):=by
 induction f,h using Nat.le_induction with
 | base=>simp
 | succ m hm ih=>
  rw[Finset.sum_Ioc_succ_top hm,ih]
  ring
lemma ἃ (f:ℕ → ℂ) (k:∀ n,‖f n‖ ≤ 1) (N j y:ℕ):
  ‖∑ n∈Ioc N j,f n-∑ n∈Ioc N j,f (n+y)‖ ≤ 2*y:=by
 induction y with
 | zero=>simp
 | succ y ih=>
  have q:‖∑ n∈Ioc N j,f (n+y)-∑ n∈Ioc N j,f (n+(y+1))‖ ≤ 2:=by
   rcases ų N j with h | h
   ·rw[ ←  Ἡ]
    have e:∀ n,f (n+y)-f (n+(y+1))=(λ m ↦ f (m+y)) n-(λ m ↦ f (m+y)) (n+1):=by
     intro n; simp only; ring_nf
    simp_rw[e]
    rw[ϗ _ N j h]
    refine (Ũ _ _).trans ?_
    linarith[k (N+1+y),k (j+1+y)]
   ·rw[s0 (by omega)]
    simp
  calc ‖∑ n∈Ioc N j,f n-∑ n∈Ioc N j,f (n+(y+1))‖
     ≤  ‖∑ n∈Ioc N j,f n-∑ n∈Ioc N j,f (n+y)‖+
        ‖∑ n∈Ioc N j,f (n+y)-∑ n∈Ioc N j,f (n+(y+1))‖:=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
   _ ≤ 2*y+2:=Ŝ ih q
   _=2*((y+1:ℕ):ℝ):=by push_cast; ring
noncomputable def ı (t:ℝ) (k:ℕ) (n:ℝ):Fin k → ℝ:=
 λ j ↦ -(t/(2*Ē))*(-1)^(j.val)/((j.val+1)*n^(j.val+1))
lemma ao0 (t:ℝ) (k:ℕ) {n y:ℝ} (B:0<n) (D:0 ≤ y) (G:2*y ≤ n):
  |ψ t (n+y)-ψ t n-∑ j:Fin k,ı t k n j*y^(j.val+1)| ≤ 
   |t|/Ē*(y/n)^(k+1):=by
 set x:=-(y/n) with A
 have z:|x|=y/n:=by rw[A,ſ,ġ (Ū D B.le)]
 have M:|x| ≤ 1/2:=by rw[z,ĕ B]; linarith
 have H:|x|<1:=by linarith
 have J:=Real.abs_log_sub_add_sum_range_le H k
 have E:Ñ (n+y)=Ñ n+Ñ (1-x):=by
  rw[ ←  Ļ B.ne' (by rw[A]; have:=Ū D B.le; linarith)]
  congr 1
  rw[A]; field_simp; ring
 have q:∑ j:Fin k,ı t k n j*y^(j.val+1)=
   (t/(2*Ē))*∑ i∈Ó k,x^(i+1)/(i+1):=by
  rw[Ħ,
    ←  md (λ i ↦ t/(2*Ē)*(x^(i+1)/(i+1))) k]
  apply û rfl
  intro i _
  simp only[ı]
  rw[A,neg_pow (y/n),ἀ y n]
  field_simp
  ring
 have C:ψ t (n+y)-ψ t n-∑ j:Fin k,ı t k n j*y^(j.val+1)=
   -(t/(2*Ē))*((∑ i∈Ó k,x^(i+1)/(i+1))+Ñ (1-x)):=by
  rw[q,ψ,ψ,E]
  ring
 rw[C,Ἦ,ſ,abs_div,Ċ (by positivity:(0:ℝ)<2*Ē)]
 have K:=Ŗ
 have L:|x|^(k+1)/(1-|x|) ≤ 2*(y/n)^(k+1):=by
  rw[ĕ (by linarith), ←  z]
  have:0 ≤ |x|^(k+1):=by positivity
  nlinarith
 calc |t|/(2*Ē)*|(∑ i∈Ó k,x^(i+1)/(i+1))+Ñ (1-x)|
    ≤  |t|/(2*Ē)*(2*(y/n)^(k+1)):=
       î (J.trans L) (by positivity)
  _=|t|/Ē*(y/n)^(k+1):=by field_simp
lemma ag6 (x:ℝ):‖æ x-1‖ ≤ 2*Ē*|x|:=by
 unfold æ
 rw[Ŵ]
 have:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Ē*x)
 rw[Ě,Ἦ,Ċ (by positivity:(0:ℝ)<2*Ē)] at this
 exact this
lemma ai6 (t:ℝ) (k M:ℕ) {n:ℝ} (C:0<n) (U:2*(M:ℝ)^2 ≤ n):
  ‖∑ m₁∈Icc (1:ℤ) M,∑ m₂∈Icc (1:ℤ) M,æ (ψ t (n+(m₁:ℝ)*m₂))‖ ≤ 
   ∑ m₁∈Icc (1:ℤ) M,‖W k (Icc 1 M) (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
 set X:=Icc (1:ℤ) M with H
 have J:∀ m∈X,(1:ℝ) ≤ m∧(m:ℝ) ≤ M:=by
  intro m G
  rw[H,ē] at G
  exact ⟨by exact_mod_cast G.1,by exact_mod_cast G.2⟩
 have O:∀ m₁∈X,∀ m₂∈X,
   ‖æ (ψ t (n+(m₁:ℝ)*m₂))-æ (ψ t n)*
    æ (Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂))‖ ≤ 
    2*|t| *((M:ℝ)^2/n)^(k+1):=by
  intro m₁ h₁ m₂ h₂
  obtain ⟨a1,a2⟩:=J m₁ h₁
  obtain ⟨V,S⟩:=J m₂ h₂
  set y:=(m₁:ℝ)*m₂ with K
  have z:0 ≤ y:=by positivity
  have A:y ≤ (M:ℝ)^2:=by rw[K,sq]; exact Ď a2 S (by linarith) (by linarith)
  have D:2*y ≤ n:=by linarith
  have L:=ao0 t k C z D
  have B:Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂)=
    ∑ j:Fin k,ı t k n j*y^(j.val+1):=by
   unfold Š Ŋ
   apply û rfl
   intro j _
   rw[K,ŝ]
   push_cast
   ring
  rw[B, ←  Ř]
  set r:=ψ t (n+y)-ψ t n-∑ j:Fin k,ı t k n j*y^(j.val+1) with P
  have e:ψ t (n+y)=(ψ t n+∑ j:Fin k,ı t k n j*y^(j.val+1))+r:=by
   rw[P]; ring
  rw[e,Ř, ←  mul_sub_one,ĉ,Η,Œ]
  refine (ag6 r).trans ?_
  have E:(y/n)^(k+1) ≤ ((M:ℝ)^2/n)^(k+1):=
   Ĉ (Ū z C.le) (ř A C.le) _
  have N:=Ŗ
  calc 2*Ē*|r| ≤ 2*Ē*(|t|/Ē*(y/n)^(k+1)):=
        î L (by positivity)
   _=2*|t| *(y/n)^(k+1):=by field_simp
   _ ≤ 2*|t| *((M:ℝ)^2/n)^(k+1):=
       î E (by positivity)
 have Q:∑ m₁∈X,∑ m₂∈X,æ (ψ t (n+(m₁:ℝ)*m₂))=
   æ (ψ t n)*∑ m₁∈X,W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))+
   ∑ m₁∈X,∑ m₂∈X,(æ (ψ t (n+(m₁:ℝ)*m₂))-æ (ψ t n)*
    æ (Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂))):=by
  simp only[W,Ħ,Ἡ]
  ring
 rw[Q]
 refine (Ś _ _).trans (Ŝ ?_ ?_)
 ·rw[ĉ,Η,Œ]
  exact ŀ _ _
 ·refine (ŀ _ _).trans ?_
  calc ∑ m₁∈X,‖∑ m₂∈X,(æ (ψ t (n+(m₁:ℝ)*m₂))-æ (ψ t n)*
        æ (Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂)))‖
     ≤  ∑ m₁∈X,∑ a1m∈X,2*|t| *((M:ℝ)^2/n)^(k+1):=by
        apply đ
        intro m₁ h₁
        refine (ŀ _ _).trans (đ λ m₂ h₂ ↦ O m₁ h₁ m₂ h₂)
   _ = (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
       rw[ķ,ķ,H,ᾴ,Ł,Ł]
       simp only[add_sub_cancel_right,𝖃]
       ring
noncomputable def Ĳ (n:ℕ):ℝ:=((4*n:ℕ):ℝ)^(8*n^3)
lemma ᾋ {n:ℕ} (i:1 ≤ n):1 ≤ Ĳ n:=by
 unfold Ĳ
 apply Β
 exact_mod_cast (by omega:1 ≤ 4*n)
lemma auw {n i:ℕ} (j:1 ≤ n) (h:n ≤ i):Ĳ n ≤ Ĳ i:=by
 unfold Ĳ
 calc ((4*n:ℕ):ℝ)^(8*n^3) ≤ ((4*i:ℕ):ℝ)^(8*n^3):=
       Ĉ (Ĝ _) (by exact_mod_cast (by omega:4*n ≤ 4*i)) _
  _ ≤ ((4*i:ℕ):ℝ)^(8*i^3):=by
      apply ὗ (by exact_mod_cast (by omega:1 ≤ 4*i))
      have:=ἧ h 3
      omega
lemma a5y (k s:ℕ) (A:1 ≤ k):
  ((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2) ≤ (4*(k+s))^(8*(k+s)^3):=by
 have e:((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2)=
   k^(k*(k+s)*2+k*(4*(k+s)^2)):=by
  rw[ ←  ἷ, ←  ἷ, ←  ἷ, ←  Ὁ]; ring_nf
 rw[e]
 calc k^(k*(k+s)*2+k*(4*(k+s)^2))
    ≤  (4*(k+s))^(k*(k+s)*2+k*(4*(k+s)^2)):=
       ἧ (by omega) _
  _ ≤ (4*(k+s))^(8*(k+s)^3):=by
      apply ᾇ (by omega)
      have d:k ≤ k+s:=by omega
      have j:1 ≤ k+s:=by omega
      have C:k*(k+s) ≤ (k+s)^2:=by rw[sq]; exact ὺ _ d
      have z:k*(k+s)^2 ≤ (k+s)^3:=by
       rw[show (k+s)^3=(k+s)*(k+s)^2 by ring]
       exact ὺ _ d
      have B:(k+s)^2 ≤ (k+s)^3:=ᾇ j (by norm_num)
      nlinarith
lemma a5z (k s:ℕ) (E:2 ≤ k) (H:1 ≤ s):
  ((k+s).factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*(k+s)^2) ≤ 
   (4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,D⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[ ←  D]
 have j:3 ≤ n:=by omega
 have A:n.factorial ≤ (4*n)^n:=
  (nq n).trans (ἧ (by omega) _)
 have d:k.factorial ≤ (4*n)^n:=(Nat.factorial_le (by omega)).trans A
 have u:∀ a:ℕ,4^a ≤ (4*n)^a:=λ a ↦ ἧ (by omega) a
 have B:2*s+k*(k-1)/2 ≤ 2*n^2:=by
  have K:k*(k-1)/2 ≤ k*(k-1):=Ὴ _ _
  have J:k*(k-1) ≤ n*n:=ἴ (by omega) (by omega)
  have G:s ≤ n:=by omega
  have C:2*n ≤ n*n:=by nlinarith
  rw[sq]; omega
 calc (n.factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*n^2)
    ≤  ((4*n)^n)^2*(4*n)^n*(4*n)^(2*n^2)*(4*n)^(4*n^2):=
       ἴ (ἴ (ἴ (ἧ A 2) d)
        ((u _).trans (ᾇ (by omega) B))) (u _)
  _ = (4*n)^(n*2+n+2*n^2+4*n^2):=by
      rw[ ←  ἷ, ←  Ὁ, ←  Ὁ, ←  Ὁ]
  _ ≤ (4*n)^(8*n^3):=by
      apply ᾇ (by omega)
      have C:3*n ≤ n^2:=by nlinarith
      have F:3*n^2 ≤ n^3:=by
       rw[show n^3=n*n^2 by ring]; exact ὺ _ j
      nlinarith
lemma a50 (k s:ℕ) (z:2 ≤ k) (A:1 ≤ s):
  4^(k-1)*((k-1)*2)^(k+s)*k.factorial ≤ (4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,d⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[ ←  d]
 have j:3 ≤ n:=by omega
 have x:k.factorial ≤ (4*n)^n:=
  (nq k).trans ((ἧ (by omega) _).trans
   (ᾇ (by omega) (by omega)))
 calc 4^(k-1)*((k-1)*2)^n*k.factorial
    ≤  (4*n)^n*(4*n)^n*(4*n)^n:=
       ἴ (ἴ
        ((ἧ (show 4 ≤ 4*n by omega) _).trans
         (ᾇ (by omega) (show k-1 ≤ n by omega)))
        (ἧ (show (k-1)*2 ≤ 4*n by omega) n)) x
  _=(4*n)^(n+n+n):=by rw[ ←  Ὁ, ←  Ὁ]
  _ ≤ (4*n)^(8*n^3):=by
      apply ᾇ (by omega)
      have B:n ≤ n^3:=Nat.le_self_pow (by norm_num) n
      omega
lemma asg {k s:ℕ} {Δ C:ℝ} (j:2 ≤ k) (H:1 ≤ s) (L:0 ≤ Δ)
  (hΔ:Δ ≤ (k:ℝ)^2) (Y:0 ≤ C):Ζ k s Δ C ≤ 3*Ĳ (k+s)*(C+1):=by
 have X:(2:ℝ) ≤ k:=by exact_mod_cast j
 have T:(1:ℝ) ≤ s:=by exact_mod_cast H
 set n:=k+s with V
 have N:(n:ℝ)=k+s:=by rw[V]; push_cast; ring
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with E
 have S:0 ≤ 1-1/(k:ℝ):=by rw[ᾠ,ō (by linarith)]; linarith
 have Z:1-1/(k:ℝ) ≤ 1:=by linarith[show (0:ℝ) ≤ 1/(k:ℝ) by positivity]
 have hD0:0 ≤ Δ':=ī (Ģ S L) (ğ _ _)
 have W:Δ' ≤ (k:ℝ)^2:=by
  apply max_le
  ·nlinarith
  ·have:0 ≤ ((s:ℝ)+1)/k:=by positivity
   nlinarith
 have Q:|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ ((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[ö]
  constructor <;> nlinarith
 have J:|2*(s:ℝ)-k*(k+1)/2+Δ| ≤ ((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[ö]
  constructor <;> nlinarith
 have G:(1:ℝ) ≤ ((k^k:ℕ):ℝ):=by exact_mod_cast qv _ _ (by omega)
 have F:((k^k:ℕ):ℝ)^|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ 
   ((k^k:ℕ):ℝ)^(4*n^2):=by
  rw[ ←  ϊ _ (4*n^2)]
  exact ĺ G Q
 have K:(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ| ≤ (4:ℝ)^(4*n^2):=by
  rw[ ←  ϊ _ (4*n^2)]
  exact ĺ (by norm_num) J
 have hA:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^(4*n^2) ≤ Ĳ n:=by
  unfold Ĳ
  exact_mod_cast a5y k s (by omega)
 have U:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (4:ℝ)^(4*n^2) ≤ Ĳ n:=by
  unfold Ĳ
  exact_mod_cast a5z k s j H
 have M:(4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial ≤ Ĳ n:=by
  unfold Ĳ
  exact_mod_cast a50 k s j H
 have O:1 ≤ Ĳ n:=ᾋ (by omega)
 unfold Ζ
 rw[ ←  E]
 have t1:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
   |2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ Ĳ n:=
  ī (î F (by positivity)) hA
 have t2:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|) ≤ Ĳ n*C:=by
  have:=î K
   (show (0:ℝ) ≤ ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)
    by positivity)
  calc ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)
    = C*(((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|):=by ring
   _ ≤ C*Ĳ n:=î (this.trans U) Y
   _=Ĳ n*C:=by ring
 nlinarith
noncomputable def ϴ (k:ℕ):ℕ → ℝ
 | 0=>k.factorial
 | τ+1=>Ζ k (k*(τ+1)) (ϕ k τ) (ϴ k τ)
lemma alb {k s:ℕ} {Δ C:ℝ} (c:0 ≤ C):0 ≤ Ζ k s Δ C:=by
 unfold Ζ
 apply add_nonneg (add_nonneg (by positivity) (Ģ (by positivity)
  (Ģ c (by positivity)))) (by positivity)
lemma 𝔂 (k:ℕ) (A:2 ≤ k):∀ τ:ℕ,0 ≤ ϴ k τ∧∀ P:ℕ,1 ≤ P → 
  (J k (k*(τ+1)) (Icc 1 (P:ℤ)):ℝ) ≤ 
   ϴ k τ*(P:ℝ)^(2*((k*(τ+1):ℕ):ℝ)-k*(k+1)/2+ϕ k τ):=by
 intro τ
 induction τ with
 | zero=>
  refine ⟨by simp only[ϴ]; positivity,λ P _ ↦ ?_⟩
  have h:=avx k P
  simp only[ϴ,ϕ,ϟ,ĝ]
  have q:2*(k:ℝ)-k*(k+1)/2+(k:ℝ)*(k-1)/2=(k:ℝ):=by ring
  rw[q,ϊ]
  exact_mod_cast h
 | succ τ ih=>
  obtain ⟨j,B⟩:=ih
  refine ⟨alb j, ?_⟩
  have h:=apc A (by nlinarith) j B
  rw[show k+k*(τ+1)=k*(τ+1+1) by ring] at h
  exact h
lemma auy (k:ℕ) (q:2 ≤ k):∀ τ:ℕ,
  ϴ k τ+1 ≤ (4*Ĳ (k*(τ+2)))^τ*((k.factorial:ℝ)+1):=by
 intro τ
 induction τ with
 | zero=>simp[ϴ]
 | succ τ ih=>
  have E:=ᾒ k q τ
  have F:(2:ℝ) ≤ k:=by exact_mod_cast q
  have A:ϕ k τ ≤ (k:ℝ)^2:=by nlinarith[E.2]
  have D:=(𝔂 k q τ).1
  have G:=asg (s:=k*(τ+1)) q (by nlinarith) E.1 A D
  rw[show k+k*(τ+1)=k*(τ+2) by ring] at G
  have H:1 ≤ Ĳ (k*(τ+2)):=ᾋ (by nlinarith)
  have K:Ĳ (k*(τ+2)) ≤ Ĳ (k*(τ+1+2)):=auw (by nlinarith) (by nlinarith)
  have C:ϴ k (τ+1)+1 ≤ 4*Ĳ (k*(τ+2))*(ϴ k τ+1):=by
   show Ζ k (k*(τ+1)) (ϕ k τ) (ϴ k τ)+1 ≤ _
   nlinarith
  have j:(4*Ĳ (k*(τ+2)))^τ ≤ (4*Ĳ (k*(τ+1+2)))^τ:=
   Ĉ (by linarith) (by linarith) _
  have J:(0:ℝ) ≤ (k.factorial:ℝ)+1:=by positivity
  calc ϴ k (τ+1)+1 ≤ 4*Ĳ (k*(τ+2))*(ϴ k τ+1):=C
   _ ≤ 4*Ĳ (k*(τ+1+2))*((4*Ĳ (k*(τ+1+2)))^τ*((k.factorial:ℝ)+1)):=by
       apply Ď (by linarith) (ih.trans (ą j J))
        (by linarith[D]) (by linarith)
   _=(4*Ĳ (k*(τ+1+2)))^(τ+1)*((k.factorial:ℝ)+1):=by ring
lemma alc (k:ℕ) (A:2 ≤ k):∃ s:ℕ,∃ C:ℝ,1 ≤ s∧s ≤ 4*k^3∧0 ≤ C∧
  Ñ (C+1) ≤ 100000*(k:ℝ)^14∧∀ P:ℕ,1 ≤ P → 
   (J k s (Icc 1 (P:ℤ)):ℝ) ≤ C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=by
 have hkR:(2:ℝ) ≤ k:=by exact_mod_cast A
 have X:(1:ℝ) ≤ k:=by linarith
 set D:=(k:ℝ)*(k-1)/2 with O
 set τ:=𝔵 D+2*k^2 with u0
 have M:D ≤ ((k^2:ℕ):ℝ):=by push_cast; nlinarith
 have bdc:𝔵 D ≤ k^2:=Nat.ceil_le.mpr M
 have S:τ ≤ 3*k^2:=by omega
 have be3:ϕ k τ ≤ 1:=by
  have h:=ane k A (2*k^2)
  rw[ ←  O, ←  u0] at h
  refine h.trans ?_
  have t9:0 ≤ 1-1/(k:ℝ):=by rw[ᾠ,ō (by linarith)]; linarith
  have Z:1-1/(k:ℝ) ≤ Ù (-(1/(k:ℝ))):=by
   have:=ϓ (-(1/(k:ℝ))); linarith
  have W:(1-1/(k:ℝ))^(2*k^2) ≤ Ù (-(2*(k:ℝ))):=by
   calc (1-1/(k:ℝ))^(2*k^2) ≤ (Ù (-(1/(k:ℝ))))^(2*k^2):=
         Ĉ t9 Z _
    _=Ù (((2*k^2:ℕ):ℝ)*(-(1/(k:ℝ)))):=(Ο _ _).symm
    _ = Ù (-(2*(k:ℝ))):=by
        congr 1; push_cast; field_simp
  have h3:D ≤ Ù (2*(k:ℝ)):=by
   have e1:=ϓ (k:ℝ)
   have e2:Ù (2*(k:ℝ))=Ù k*Ù k:=by
    rw[ ←  Į]; ring_nf
   rw[e2,O]
   nlinarith[ĳ (k:ℝ)]
  have T:0 ≤ D:=by rw[O]; nlinarith
  calc (1-1/(k:ℝ))^(2*k^2)*D ≤ Ù (-(2*(k:ℝ)))*Ù (2*(k:ℝ)):=
        Ď W h3 T (ĳ _).le
   _=1:=by rw[ ←  Į]; simp
 obtain ⟨Y,hJ⟩:=𝔂 k A τ
 refine ⟨k*(τ+1),ϴ k τ,by nlinarith, ?_,Y, ?_,λ P hP ↦ ?_⟩
 ·have:k*(τ+1) ≤ k*(3*k^2+1):=Ὕ _ (by omega)
  nlinarith
 ·
  have F:=auy k A τ
  set n:=k*(τ+2) with hn
  have xb:1 ≤ n:=by nlinarith
  have H:(n:ℝ) ≤ 5*(k:ℝ)^3:=by
   have:n ≤ k*(3*k^2+2):=Ὕ _ (by omega)
   have h':(n:ℝ) ≤ (k:ℝ)*(3*(k:ℝ)^2+2):=by exact_mod_cast this
   nlinarith
  have V:(τ:ℝ) ≤ 3*(k:ℝ)^2:=by exact_mod_cast S
  have hB1:=ᾋ xb
  have tj:0<(4*Ĳ n)^τ*((k.factorial:ℝ)+1):=by positivity
  have L:Ñ (ϴ k τ+1) ≤ Ñ ((4*Ĳ n)^τ*((k.factorial:ℝ)+1)):=
   ĥ (by linarith) F
  rw[Ļ (by positivity) (by positivity),ń] at L
  have K:Ñ (4*Ĳ n) ≤ 3+20000*(k:ℝ)^12:=by
   rw[Ļ (by norm_num) (by linarith),Ĳ,ń]
   have h4:Ñ 4 ≤ 3:=by
    have:=Ϲ (show (0:ℝ)<4 by norm_num); linarith
   have z:Ñ ((4*n:ℕ):ℝ) ≤ 4*(n:ℝ):=by
    have:=Ϲ (show (0:ℝ)<((4*n:ℕ):ℝ) by
     exact_mod_cast (by omega:0<4*n))
    push_cast at this ⊢; linarith
   have t6:(0:ℝ) ≤ n:=Ĝ _
   have hn4:(n:ℝ)^4 ≤ (5*(k:ℝ)^3)^4:=Ĉ t6 H 4
   push_cast
   have:((8*n^3:ℕ):ℝ)*Ñ ((4*n:ℕ):ℝ) ≤ 32*(n:ℝ)^4:=by
    push_cast
    have E:Ñ (4*(n:ℝ)) ≤ 4*(n:ℝ):=by push_cast at z; exact z
    have:=î E (show (0:ℝ) ≤ 8*(n:ℝ)^3 by positivity)
    nlinarith
   push_cast at this
   nlinarith
  have bdd:Ñ ((k.factorial:ℝ)+1) ≤ 1+(k:ℝ)^2:=by
   have hf:((k.factorial:ℝ)+1) ≤ 2*(k:ℝ)^k:=by
    have Z:(k.factorial:ℝ) ≤ (k:ℝ)^k:=by exact_mod_cast nq k
    have W:(1:ℝ) ≤ (k:ℝ)^k:=Β X
    linarith
   have hl:=ĥ (by positivity) hf
   rw[Ļ (by norm_num) (by positivity),ń] at hl
   have W:Ñ 2 ≤ 1:=by
    have:=Ϲ (show (0:ℝ)<2 by norm_num); linarith
   have Q:Ñ (k:ℝ) ≤ k:=by
    have:=Ϲ (show (0:ℝ)<k by linarith); linarith
   have:(k:ℝ)*Ñ k ≤ (k:ℝ)*k:=î Q (by linarith)
   nlinarith
  have ash:(k:ℝ)^2 ≤ (k:ℝ)^14:=ὗ X (by norm_num)
  have bbk:(τ:ℝ)*Ñ (4*Ĳ n) ≤ 3*(k:ℝ)^2*(3+20000*(k:ℝ)^12):=by
   have G:0 ≤ Ñ (4*Ĳ n):=ĵ (by linarith)
   exact Ď V K G (by positivity)
  have e:3*(k:ℝ)^2*(3+20000*(k:ℝ)^12)=9*(k:ℝ)^2+60000*(k:ℝ)^14:=by
   ring
  nlinarith
 ·have U:(1:ℝ) ≤ P:=by exact_mod_cast hP
  refine (hJ P hP).trans (î ?_ Y)
  apply ĺ U
  linarith
lemma asi (x:ℝ):æ x=É.æ x:=rfl
lemma ag7 (t:ℝ) {n:ℕ} (j:1 ≤ n):
  (n:ℂ)^(-((t:ℂ)*Ὠ))=
   (Ø ℂ) (É.æ (É.Ý (t/(2*Ē)) n)):=by
 rw[ᾐ t j, ←  asi, ←  Θ]
 congr 1
 unfold ψ É.Ý
 ring
lemma ald {t:ℝ} (K:1024 ≤ t) {N j:ℕ} (S:1 ≤ N) (Q:(N:ℝ)<t)
  (L:j ≤ 2*N):
  ‖∑ n∈Ioc N j,(n:ℂ)^(-((t:ℂ)*Ὠ))‖ ≤ 
   64*å N*t^((1:ℝ)/5):=by
 have G:0<t:=by linarith
 set τ:=t^((1:ℝ)/5) with F
 have q:τ^5=t:=by
  rw[F, ←  ϊ, ←  Ε G.le]; norm_num
 have C:4 ≤ τ:=by
  have:(4:ℝ)=(1024:ℝ)^((1:ℝ)/5):=by
   rw[show (1024:ℝ)=4^(5:ℝ) by norm_num, ←  Ε (by norm_num)]; norm_num
  rw[this,F]
  exact ϲ (by norm_num) K (by norm_num)
 have E:0 ≤ 64*å N*τ:=by positivity
 rcases ų j N with H | W
 ·rw[s0 (by omega)]
  simp only[ῆ,Ἇ]
  exact E
 have D:Ioc N j=Icc (N+1) j:=by
  ext n; simp only[ᾬ,ē]; omega
 rw[D]
 have A:∑ n∈Icc (N+1) j,(n:ℂ)^(-((t:ℂ)*Ὠ))=
   (Ø ℂ) (∑ n∈Icc (N+1) j,É.æ (É.Ý (τ^5/(2*Ē)) n)):=by
  rw[Ἔ]
  apply û rfl
  intro n U
  rw[ē] at U
  rw[q,ag7 t (by omega)]
 rw[A,Ἂ]
 have O:=É.ᾙ C (P:=N+1) (m:=j) (by omega) (by omega) (by omega)
  (by
   have V:τ^10=t^2:=by rw[show τ^10=(τ^5)^2 by ring,q]
   rw[V]; push_cast; nlinarith)
 have J:(1:ℝ) ≤ N:=by exact_mod_cast S
 have Z:(((N+1:ℕ):ℝ)) ≤ 2*N:=by push_cast; linarith
 have X:‖∑ n∈Icc (N+1) j,É.æ (É.Ý (τ^5/(2*Ē)) n)‖^2 ≤ 
   (64*å N*τ)^2:=by
  refine O.trans ?_
  have M:å N^2=N:=ᾲ (by linarith)
  have:(64*å N*τ)^2=4096*N*τ^2:=by rw[ŝ,ŝ,M]; ring
  rw[this]
  have T:0 ≤ τ^2:=by positivity
  nlinarith
 by_contra B
 push Not at B
 have Y:=ċ (∑ n∈Icc (N+1) j,É.æ (É.Ý (τ^5/(2*Ē)) n))
 nlinarith
lemma a56 (t:ℝ) (k M N A:ℕ) (hM:1 ≤ M) (U:A ≤ 2*N) (hMN:2*(M:ℝ)^2 ≤ N):
  ‖∑ n∈Ioc N A,æ (ψ t n)‖ ≤ 
   (∑ n∈Ioc N A,∑ m₁∈Icc (1:ℤ) M,
    ‖W k (Icc 1 M) (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))+2*(M:ℝ)^2:=by
 classical
 set X:=Icc (1:ℤ) M with P
 set S:=∑ n∈Ioc N A,æ (ψ t n) with hS
 have xi:(0:ℝ)<M:=by exact_mod_cast hM
 have J:(0:ℝ)<N:=by nlinarith
 have B:X.card=M:=by rw[P,ᾴ]; simp
 have O:((Ioc N A).card:ℝ) ≤ N:=by
  rw[rz]; exact_mod_cast (by omega:A-N ≤ N)
 have Q:∀ m∈X,1 ≤ m∧m ≤ M:=λ m R ↦ by rw[P,ē] at R; exact R
 have F:∀ m₁∈X,∀ m₂∈X,
   ‖S-∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))‖ ≤ 2*(M:ℝ)^2:=by
  intro m₁ h₁ m₂ h₂
  obtain ⟨a1,a2⟩:=Q m₁ h₁
  obtain ⟨b1,b2⟩:=Q m₂ h₂
  have K:0 ≤ m₁*m₂:=by positivity
  have C:(((m₁*m₂).toNat:ℕ):ℝ)=(m₁:ℝ)*m₂:=by
   have:(((m₁*m₂).toNat:ℕ):ℤ)=m₁*m₂:=ll K
   exact_mod_cast this
  have h:=ἃ (λ n ↦ æ (ψ t n)) (λ n ↦ ϐ (Η _)) N A (m₁*m₂).toNat
  have e:∀ n:ℕ,æ (ψ t ((n+(m₁*m₂).toNat:ℕ):ℝ))=
    æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
   intro n; push_cast; rw[C]
  simp only[e] at h
  refine h.trans ?_
  rw[C]
  have ha:(m₁:ℝ) ≤ M:=by exact_mod_cast a2
  have V:(m₂:ℝ) ≤ M:=by exact_mod_cast b2
  have ha1:(1:ℝ) ≤ m₁:=by exact_mod_cast a1
  have Z:(1:ℝ) ≤ m₂:=by exact_mod_cast b1
  have:(m₁:ℝ)*m₂ ≤ (M:ℝ)^2:=by
   rw[sq]; exact Ď ha V (by linarith) (by linarith)
  linarith
 have G:((M:ℂ)^2)*S=
   ∑ m₁∈X,∑ m₂∈X,(S-∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)))+
   ∑ n∈Ioc N A,∑ m₁∈X,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
  have h1:∑ m₁∈X,∑ m₂∈X,∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))=
    ∑ n∈Ioc N A,∑ m₁∈X,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
   calc ∑ m₁∈X,∑ m₂∈X,∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))
     = ∑ m₁∈X,∑ n∈Ioc N A,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=
         û rfl (λ m₁ _ ↦ ϱ)
    _=_:=ϱ
  rw[ ←  h1]
  simp only[Ἡ,ķ,B,Ł]
  ring
 have T:∀ n∈Ioc N A,‖∑ m₁∈X,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))‖ ≤ 
   ∑ m₁∈X,‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)):=by
  intro n D
  rw[ᾬ] at D
  have H:(N:ℝ)<n:=by exact_mod_cast D.1
  have Y:(0:ℝ)<n:=by linarith
  refine (ai6 t k M Y (by linarith)).trans ?_
  apply Ŝ ì
  apply î _ (by positivity)
  apply î _ (by positivity)
  apply Ĉ (by positivity)
  exact Ş (by positivity) J H.le
 have u5:(M:ℝ)^2*‖S‖ ≤ (M:ℝ)^2*(2*(M:ℝ)^2)+
   ((∑ n∈Ioc N A,∑ m₁∈X,‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)+
    N*((M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
  have D:‖((M:ℂ)^2)*S‖=(M:ℝ)^2*‖S‖:=by
   rw[ĉ,ἲ,ὴ]
  rw[ ←  D,G]
  refine (Ś _ _).trans (Ŝ ?_ ?_)
  ·refine (ŀ _ _).trans ?_
   calc ∑ m₁∈X,‖∑ m₂∈X,(S-∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)))‖
      ≤  ∑ m₁∈X,∑ a1m∈X,2*(M:ℝ)^2:=by
         apply đ
         intro m₁ h₁
         exact (ŀ _ _).trans (đ λ m₂ h₂ ↦ F m₁ h₁ m₂ h₂)
    _ = (M:ℝ)^2*(2*(M:ℝ)^2):=by
        simp only[ķ,B,Ł]; ring
  ·refine (ŀ _ _).trans ?_
   refine (đ T).trans ?_
   rw[ἁ,ķ,Ł]
   apply Ŝ ì
   apply ą O (by positivity)
 have L:(0:ℝ)<(M:ℝ)^2:=by positivity
 have:‖S‖ ≤ 2*(M:ℝ)^2+((∑ n∈Ioc N A,∑ m₁∈X,
   ‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))):=by
  rw[ ←  mul_le_mul_iff_of_pos_left L]
  calc (M:ℝ)^2*‖S‖ ≤ _:=u5
   _ = (M:ℝ)^2*(2*(M:ℝ)^2+((∑ n∈Ioc N A,∑ m₁∈X,
       ‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
       N*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
       field_simp
 linarith
lemma asj (s:ℕ) (H:1 ≤ s) (I:Finset ℕ) (X:Finset ℤ) (a:ℕ → ℤ → ℝ)
  (D:∀ n m,0 ≤ a n m) (Yb:ℝ) (G:∀ n∈I,∑ m∈X,a n m^(2*s) ≤ Yb):
  (∑ n∈I,∑ m∈X,a n m)^(2*s) ≤ 
   ((I.card:ℝ)*X.card)^(2*s-1)*((I.card:ℝ)*Yb):=by
 rw[ ←  Finset.sum_product']
 have A:=q9 (s:=I ×ˢ X) (f:=λ p ↦ a p.1 p.2)
  (λ p _ ↦ D _ _) (2*s-1)
 rw[show 2*s-1+1=2*s by omega,ᾫ] at A
 push_cast at A
 rcases (show (0:ℝ) ≤ (I.card:ℝ)*X.card by positivity).eq_or_lt with B | E
 ·have C:(I ×ˢ X).card=0:=by
   rw[ᾫ]; exact_mod_cast B.symm
  rw[n8.mp C,ῆ,zero_pow (by omega)]
  rw[ ←  B,zero_pow (by omega),þ]
 rw[ĕ (Ķ E _)] at A
 have k:∑ p∈I ×ˢ X,a p.1 p.2^(2*s) ≤ (I.card:ℝ)*Yb:=by
  rw[ἦ]
  calc ∑ n∈I,∑ m∈X,a n m^(2*s) ≤ ∑ _n∈I,Yb:=đ G
   _=(I.card:ℝ)*Yb:=by rw[ķ,Ł]
 calc (∑ p∈I ×ˢ X,a p.1 p.2)^(2*s) ≤ 
       (∑ p∈I ×ˢ X,a p.1 p.2^(2*s))*((I.card:ℝ)*X.card)^(2*s-1):=A
  _ ≤ ((I.card:ℝ)*Yb)*((I.card:ℝ)*X.card)^(2*s-1):=
      ą k (by positivity)
  _=_:=by ring
lemma ay5 (k s M:ℕ) (C:1 ≤ s):
  ∀ q∈ï s (Icc (1:ℤ) M) ×ˢ ï s (Icc (1:ℤ) M),∀ j:Fin k,
   |Ţ k s q j|<((s*M^(j.val+1):ℕ):ℤ):=by
 intro q z j
 rw[Ň] at z
 have A:∀ x∈ï s (Icc (1:ℤ) M),(s:ℤ) ≤ Ú k s x j∧
   Ú k s x j ≤ (s:ℤ)*(M:ℤ)^(j.val+1):=by
  intro x D
  have g:∀ i,1 ≤ x i∧x i ≤ M:=λ i ↦ by
   have:=Ĩ.mp D i; rw[ē] at this; exact this
  unfold Ú
  constructor
  ·calc (s:ℤ)=∑ _i:Fin s,(1:ℤ):=by simp
    _ ≤ ∑ i,x i^(j.val+1):=đ λ i _ ↦ Β (g i).1
  ·calc ∑ i,x i^(j.val+1) ≤ ∑ _i:Fin s,(M:ℤ)^(j.val+1):=
         đ λ i _ ↦ Ĉ (by linarith[(g i).1]) (g i).2 _
    _=(s:ℤ)*(M:ℤ)^(j.val+1):=by simp
 obtain ⟨H,G⟩:=A q.1 z.1
 obtain ⟨J,E⟩:=A q.2 z.2
 have B:(1:ℤ) ≤ s:=by exact_mod_cast C
 unfold Ţ
 rw[rt,Ϙ]
 push_cast
 constructor <;> linarith
lemma alx (H:ℕ) (α:ℝ):
  ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ 4*(H:ℝ)^2:=by
 calc ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ ∑ _g∈Ioo (-(H:ℤ)) H,2*(H:ℝ):=
       đ λ g _ ↦ 𝓮 _ _
  _=((2*H-1:ℕ):ℝ)*(2*H):=by rw[ķ,Ὼ,Ł]
  _ ≤ (2*H)*(2*H):=by
      apply ą _ (by positivity)
      have:2*H-1 ≤ 2*H:=Nat.sub_le _ _
      exact_mod_cast this
  _=4*(H:ℝ)^2:=by ring
lemma ale (n:ℕ):∑ i∈Ó n,2*(i+1)=n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[ἱ,ih]; ring
lemma au0 (k s M:ℕ):
  ∏ j:Fin k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)):=by
 have e:∀ j:Fin k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4*(s:ℝ)^2)*(M:ℝ)^(2*(j.val+1)):=by
  intro j; push_cast; ring
 simp_rw[e]
 rw[my,𝕴,𝖂,ύ,
  ᾩ,ŝ, ←  ἷ]
 congr 2
 rw[md (λ i ↦ 2*(i+1)) k]
 exact ale k
lemma a1q (k s M:ℕ) (X:1 ≤ s) (hM:1 ≤ M) (α:Fin k → ℝ) {C e:ℝ} (_:0 ≤ C)
  (hJ:(J k s (Icc (1:ℤ) M):ℝ) ≤ C*(M:ℝ)^e)
  (A B:Fin k) (hj:A≠B) {g₁ g₂:ℝ} (_:0 ≤ g₁) (_:0 ≤ g₂)
  (S:∑ g∈Ioo (-((s*M^(A.val+1):ℕ):ℤ)) ((s*M^(A.val+1):ℕ):ℤ),
    ĭ ((s*M^(A.val+1):ℕ):ℝ) (α A*g) ≤ 
    4*(((s*M^(A.val+1):ℕ):ℝ))^2*g₁)
  (U:∑ g∈Ioo (-((s*M^(B.val+1):ℕ):ℤ)) ((s*M^(B.val+1):ℕ):ℤ),
    ĭ ((s*M^(B.val+1):ℕ):ℝ) (α B*g) ≤ 
    4*(((s*M^(B.val+1):ℕ):ℝ))^2*g₂):
  (∑ m∈Icc (1:ℤ) M,‖W k (Icc 1 M) (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
   (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
    (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂)):=by
 classical
 set z:Fin k → ℕ:=λ j ↦ s*M^(j.val+1) with Q
 have hY:=asf k s X (Icc (1:ℤ) M) α z (ay5 k s M X)
 have O:((ï s (Icc (1:ℤ) M) ×ˢ ï s (Icc (1:ℤ) M)).card:ℝ)=(M:ℝ)^(2*s):=by
  rw[ᾫ]
  have D:=ὓ s M
  push_cast[D]
  ring
 rw[O] at hY
 set G:Fin k → ℝ:=λ j ↦ (if j=A then g₁ else 1)*(if j=B then g₂ else 1) with E
 have L:∀ j:Fin k,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g) ≤ 
   4*((z j:ℕ):ℝ)^2*G j:=by
  intro j
  by_cases D:j=A
  ·subst D
   simp only[E,ã hj,ĝ]
   exact S
  ·by_cases h2:j=B
   ·subst h2
    simp only[E,ã D,Œ]
    exact U
   ·simp only[E,ã D,ã h2,ĝ]
    exact alx _ _
 have V:∏ j,G j=g₁*g₂:=by
  rw[E,my,r5,r5]
 have R:∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g) ≤ 
   ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂):=by
  calc ∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g)
     ≤  ∏ j,(4*((z j:ℕ):ℝ)^2*G j):=by
        apply 𝕳
        ·intro j _
         exact ŧ λ g _ ↦ ὐ (Ĝ _) _
        ·intro j _; exact L j
   _=(∏ j:Fin k,4*((z j:ℕ):ℝ)^2)*∏ j,G j:=my
   _ = ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂):=by
       rw[V,Q,au0]
 have Z:(0:ℝ)<M:=by exact_mod_cast hM
 have T:(0:ℝ) ≤ J k s (Icc (1:ℤ) M):=Ĝ _
 have N:((J k s (Icc (1:ℤ) M):ℝ))^2 ≤ C^2*(M:ℝ)^(2*e):=by
  calc ((J k s (Icc (1:ℤ) M):ℝ))^2 ≤ (C*(M:ℝ)^e)^2:=Ĉ T hJ 2
   _ = C^2*(M:ℝ)^(2*e):=by
       rw[ŝ, ←  ϊ ((M:ℝ)^e) 2, ←  Ε Z.le]
       push_cast; ring_nf
 have K:0 ≤ ∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g):=
  𝕯 λ j _ ↦ ŧ λ g _ ↦ ὐ (Ĝ _) _
 refine hY.trans ?_
 calc ((M:ℝ)^(2*s))^(2*s-1)*((J k s (Icc (1:ℤ) M):ℝ))^2*
       ∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g)
   ≤ ((M:ℝ)^(2*s))^(2*s-1)*(C^2*(M:ℝ)^(2*e))*
       (((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂)):=by
       apply Ď (î N (by positivity)) R K (by positivity)
  _ = (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
        (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂)):=by
      rw[œ Z,ϊ,Ὁ,ἷ]
      ring
lemma au1 {t:ℝ} (c:0<t) (k:ℕ) {n:ℝ} (g:0<n) (j:Fin k):
  |ı t k n j|=t/(2*Ē*((j.val:ℝ)+1)*n^(j.val+1)):=by
 unfold ı
 rw[abs_div,Ἦ,ſ,abs_pow,ſ,abs_one,ᾞ,ĝ,
  Ċ (by positivity:(0:ℝ)<t/(2*Ē)),
  Ċ (by positivity:(0:ℝ)<((j.val:ℝ)+1)*n^(j.val+1))]
 field_simp
lemma 𝓩 (H:ℕ) {α B HB:ℝ} (d:α≠0) (hα:|α| ≤ 1/2) (j:1 ≤ H*|α|)
  (C:|α| ≤ B) (A:(H:ℝ) ≤ HB):
  ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ 4*(H:ℝ)^2*(25*B*(1+Ñ HB)):=by
 have h:=aqy α d hα H j
 have f:0< |α|:=ῥ.mpr d
 have z:(0:ℝ)<H:=by
  by_contra h0; push Not at h0
  have:(H:ℝ)=0:=le_antisymm h0 (Ĝ _)
  rw[this,þ] at j; linarith
 have D:Ñ (1/|α|) ≤ Ñ HB:=by
  apply ĥ (by positivity)
  rw[ĕ f]
  nlinarith
 have E:0 ≤ Ñ (1/|α|):=ĵ (by rw[Ĥ f]; linarith)
 calc ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g)
    ≤  100*(H:ℝ)^2*|α| *(1+Ñ (1/|α|)):=h
  _ ≤ 100*(H:ℝ)^2*B*(1+Ñ HB):=by
      apply Ď (î C (by positivity)) (by linarith)
       (by linarith) (by nlinarith)
  _=4*(H:ℝ)^2*(25*B*(1+Ñ HB)):=by ring
lemma ag9 {x:ℝ} (c:0 ≤ x):Ñ x ≤ 2*å x:=by
 have h:=np c (show (0:ℝ)<1/2 by norm_num)
 rw[ ←  Ἵ] at h
 linarith
lemma aha:(4:ℝ) ≤ Ù 2:=by
 have c:=ᾢ
 have:Ù 2=Ù 1*Ù 1:=by rw[ ←  Į]; norm_num
 nlinarith
lemma afv {q:ℝ} (j:1 ≤ q):8*q ≤ Ù (3*q):=by
 have x:Ù (3*q)=Ù q^3:=by
  rw[ ←  Ο]; norm_num
 have d:1+q ≤ Ù q:=by have:=ϓ q; linarith
 have z:(1+q)^3 ≤ Ù q^3:=Ĉ (by linarith) d 3
 have c:0 ≤ q^2+4*q-1:=by nlinarith
 have s:=Ģ (ᾠ.mpr j) c
 have k:(1+q)^3-8*q=(q-1)*(q^2+4*q-1):=by ring
 linarith
lemma 𝓐 {t L u x:ℝ} {N M s k n:ℕ} (j:Fin k) (G:0<t) (Z:0<L)
  (t7:(0:ℝ)<N) (D:(N:ℝ)=Ù L) (C:t=Ù (u*L))
  (X:x=Ù (49/100*L)) (hx2:2 ≤ x) (ao3:x/2 ≤ M) (P:(1:ℝ) ≤ s)
  (V:(N:ℝ)<n) (Y:(n:ℝ) ≤ 2*N) (hu2:20/9 ≤ u)
  (hqu:u ≤ (j.val:ℝ)+1) (a57:(j.val:ℝ)+1 ≤ u+2)
  (hqL:5*((j.val:ℝ)+1) ≤ 6/1000*L):
  ı t k n j≠0∧|ı t k n j| ≤ 1/2∧
   1 ≤ ((s*M^(j.val+1):ℕ):ℝ)*|ı t k n j|∧
   |ı t k n j| ≤ t/(N:ℝ)^(j.val+1):=by
 have W:(0:ℝ)<n:=by linarith
 have J:=au1 G k W j
 set q:=j.val+1 with U
 have A:(q:ℝ)=(j.val:ℝ)+1:=by rw[U]; push_cast; ring
 have hpi:=Ŗ
 have hq1:(1:ℝ) ≤ (j.val:ℝ)+1:=by have:=Ĝ (α:=ℝ) j.val; linarith
 have E:2 ≤ 2*Ē*((j.val:ℝ)+1):=by nlinarith[ᾝ]
 have Q:(N:ℝ)^q ≤ (n:ℝ)^q:=Ĉ t7.le V.le q
 have B:(0:ℝ)<(n:ℝ)^q:=Ķ W q
 have xo:(n:ℝ)^q ≤ 2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q:=by
  have:=ą E B.le
  linarith
 have htq:t ≤ (N:ℝ)^q:=by
  rw[C,D, ←  Ο]
  apply Ŏ.mpr
  rw[A]
  exact ą hqu Z.le
 have au2:|ı t k n j| ≤ t/(N:ℝ)^q:=by
  rw[J]
  apply Ş G.le (by positivity)
  exact Q.trans xo
 refine ⟨?_, ?_, ?_,au2⟩
 ·intro h0
  have H:|ı t k n j|=0:=by rw[h0,abs_zero]
  rw[J] at H
  have:0<t/(2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q):=by positivity
  linarith
 ·rw[J,ĕ (by positivity)]
  have:=ą E B.le
  linarith
 ·rw[J]
  have hMq:(x/2)^q ≤ (M:ℝ)^q:=Ĉ (by linarith) ao3 q
  have T:(n:ℝ)^q ≤ (2*N)^q:=Ĉ W.le Y q
  have ay9:(0:ℝ)<2^q:=by positivity
  have O:(2:ℝ)^q*2^q ≤ Ù ((q:ℝ)*2):=by
   rw[ ←  ŝ,Ο]
   exact Ĉ (by norm_num) (by norm_num; exact aha) q
  have K:2*Ē*((j.val:ℝ)+1) ≤ Ù (3*q):=by
   have H:2*Ē*((j.val:ℝ)+1) ≤ 8*(q:ℝ):=by
    rw[A]; nlinarith[ᾜ]
   exact H.trans (afv (by rw[A]; exact hq1))
  have xm:3*(q:ℝ)+(q:ℝ)*2+q*L ≤ u*L+q*(49/100*L):=by
   rw[A]
   have H:=ą a57 Z.le
   have h2:=ą hu2 Z.le
   nlinarith
  have S:2*Ē*((j.val:ℝ)+1)*(2*(N:ℝ))^q ≤ t *(x/2)^q:=by
   have e1:(2*(N:ℝ))^q=2^q*Ù (q*L):=by
    rw[ŝ,D, ←  Ο]
   have e2:(x/2)^q=Ù (q*(49/100*L))/2^q:=by
    rw[ἀ,X, ←  Ο]
   rw[e1,e2,C,rp,Ĥ ay9]
   calc 2*Ē*((j.val:ℝ)+1)*(2^q*Ù (q*L))*2^q
     = (2*Ē*((j.val:ℝ)+1))*Ù (q*L)*(2^q*2^q):=by ring
    _ ≤ Ù (3*q)*Ù (q*L)*Ù ((q:ℝ)*2):=by
        apply Ď (ą K (ĳ _).le) O
         (by positivity) (by positivity)
    _ = Ù (3*q+(q:ℝ)*2+q*L):=by
        rw[ ←  Į, ←  Į]; ring_nf
    _ ≤ Ù (u*L+q*(49/100*L)):=Ŏ.mpr (by linarith)
    _=Ù (u*L)*Ù (q*(49/100*L)):=Į _ _
  have bde:2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q ≤ t *(M:ℝ)^q:=by
   calc 2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q
      ≤  2*Ē*((j.val:ℝ)+1)*(2*(N:ℝ))^q:=
         î T (by positivity)
    _ ≤ t *(x/2)^q:=S
    _ ≤ t *(M:ℝ)^q:=î hMq G.le
  rw[rp,Ĥ (by positivity),Œ]
  push_cast
  have a6a:0 ≤ (M:ℝ)^q:=by positivity
  have:t *(M:ℝ)^q ≤ (s:ℝ)*(M:ℝ)^q*t:=by
   have:=ą P (Ģ a6a G.le)
   linarith
  linarith
lemma aly {t:ℝ} {N V:ℕ} (hN2:2 ≤ N) (hNt:(N:ℝ)<t) (hN':V ≤ 2*N)
  (vu:Ñ N/Ñ t ≤ 9/20)
  (hL:10^50*(Ñ t/Ñ N)^14 ≤ Ñ N):
  ‖∑ n∈Ioc N V,(n:ℂ)^(-((t:ℂ)*Ὠ))‖ ≤ 
   (N:ℝ)^(1-(1/10^18)*(Ñ N/Ñ t)^6):=by
 classical
 have hNR:(2:ℝ) ≤ N:=by exact_mod_cast hN2
 have K:(0:ℝ)<N:=by linarith
 have t8:0<t:=by linarith
 set L:=Ñ N with acu
 set T:=Ñ t with ace
 have O:0<L:=ϑ (by linarith)
 have hLT:L<T:=ϵ K hNt
 have ua:0<T:=by linarith
 set u:=T/L with hu
 have x8:1 ≤ u:=by rw[hu,Ĥ O]; linarith
 have hu2:20/9 ≤ u:=by
  rw[hu,Ĥ O]
  have:=vu; rw[ĕ ua] at this; linarith
 have a1s:L/T=1/u:=by rw[hu]; field_simp
 have be5:1 ≤ u^14:=Β x8
 have a6b:(10:ℝ)^50 ≤ L:=ī (by linarith) hL
 have aem:∀ a:ℝ,(N:ℝ)^a=Ù (a*L):=by
  intro a; rw[ἂ K,Ŵ]
 have ac0:t=Ù (u*L):=by
  rw[hu,qc _ O.ne',ace,ϛ t8]
 have P:(N:ℝ)=Ù L:=by rw[acu,ϛ K]
 set k:ℕ:=⌈50*u⌉₊+100 with hk
 have hk2:2 ≤ k:=by omega
 have a6c:50*u+100 ≤ (k:ℝ):=by
  rw[hk]; push_cast; linarith[Ϡ (50*u)]
 have aza:(k:ℝ) ≤ 150*u:=by
  rw[hk]; push_cast
  have:=ἳ (show 0 ≤ 50*u by linarith)
  linarith
 have x1:(1:ℝ) ≤ k:=by linarith
 have hLk:10^19*(k:ℝ)^14 ≤ L:=by
  have D:(k:ℝ)^14 ≤ (150*u)^14:=Ĉ (by linarith) aza 14
  have G:(150*u)^14=150^14*u^14:=by ring
  have h3:(10:ℝ)^19*150^14 ≤ 10^50:=by norm_num
  have h4:=ą h3 (show (0:ℝ) ≤ u^14 by positivity)
  have h5:=î D (show (0:ℝ) ≤ 10^19 by norm_num)
  rw[G] at h5
  linarith
 have ash:(k:ℝ) ≤ (k:ℝ)^14:=by
  calc (k:ℝ)=(k:ℝ)^1:=(pow_one _).symm
   _ ≤ (k:ℝ)^14:=ὗ x1 (by norm_num)
 obtain ⟨s,C,uu,hs4,x9,a1t,hJ⟩:=alc k hk2
 have H:(1:ℝ) ≤ s:=by exact_mod_cast uu
 have asl:(s:ℝ) ≤ 4*(k:ℝ)^3:=by exact_mod_cast hs4
 set x:=(N:ℝ)^((49:ℝ)/100) with hx
 have U:x=Ù (49/100*L):=aem _
 have hx2:2 ≤ x:=by
  rw[U]; have:=ϓ (49/100*L); linarith
 set M:ℕ:=⌊x⌋₊ with hM
 have anp:(M:ℝ) ≤ x:=ὦ (by linarith)
 have ao3:x/2 ≤ M:=by
  have:=ᾨ x
  rw[ ←  hM] at this
  linarith
 have asm:(1:ℝ) ≤ M:=by linarith
 have w6:1 ≤ M:=by exact_mod_cast asm
 have xi:(0:ℝ)<M:=by linarith
 have anq:Ñ M ≤ 49/100*L:=by
  have:=ĥ xi anp
  rwa[U,ᾀ] at this
 have hM2:(M:ℝ)^2 ≤ Ù (98/100*L):=by
  calc (M:ℝ)^2 ≤ x^2:=Ĉ (by linarith) anp 2
   _=Ù (98/100*L):=by rw[U, ←  Ο]; congr 1; push_cast; ring
 have hMN:2*(M:ℝ)^2 ≤ N:=by
  rw[P]
  have D:Ù L=Ù (98/100*L)*Ù (2/100*L):=by
   rw[ ←  Į]; ring_nf
  have G:2 ≤ Ù (2/100*L):=by
   have:=ϓ (2/100*L); linarith
  rw[D]
  have:=î G (ĳ (98/100*L)).le
  linarith
 set p₀:ℕ:=⌈u⌉₊ with bdf
 have alf:u ≤ p₀:=Ϡ u
 have am2:(p₀:ℝ)<u+1:=ἳ (by linarith)
 have bbt:2 ≤ p₀:=by
  have:(2:ℝ)<p₀:=by linarith
  exact_mod_cast this.le
 have azc:p₀+1<k:=by
  have:((p₀+1:ℕ):ℝ)<k:=by push_cast; linarith
  exact_mod_cast this
 set w3:Fin k:=⟨p₀-1,by omega⟩ with at8
 set w4:Fin k:=⟨p₀,by omega⟩ with at9
 have hj:w3≠w4:=by
  intro h; have:=ĸ Fin.val h; simp[at8,at9] at this; omega
 have aua:w3.val+1=p₀:=by simp[at8]; omega
 have aub:w4.val+1=p₀+1:=by simp[at9]
 have alg:(w3.val:ℝ)+1=p₀:=by exact_mod_cast aua
 have alh:(w4.val:ℝ)+1=p₀+1:=by exact_mod_cast aub
 have aq4:5*((p₀:ℝ)+1) ≤ 6/1000*L:=by
  have:(p₀:ℝ)+1 ≤ k:=by
   have:((p₀+1:ℕ):ℝ) ≤ k:=by exact_mod_cast azc.le
   push_cast at this; exact this
  linarith
 set Λ:=1+Ñ (((s*M^k:ℕ):ℝ)) with hΛ
 have a6d:(1:ℝ) ≤ ((s*M^k:ℕ):ℝ):=by
  push_cast; exact qm H (Β asm)
 have azd:1 ≤ Λ:=by have:=ĵ a6d; linarith
 have a1u:Λ ≤ (k:ℝ)*L:=by
  rw[hΛ]
  push_cast
  rw[Ļ (by linarith) (by positivity),ń]
  have D:Ñ s ≤ s:=by
   have:=Ϲ (show (0:ℝ)<s by linarith); linarith
  have G:(k:ℝ)*Ñ M ≤ (k:ℝ)*(49/100*L):=
   î anq (by linarith)
  have be6:(k:ℝ)^3 ≤ (k:ℝ)^15:=ὗ x1 (by norm_num)
  have bdg:(1:ℝ) ≤ (k:ℝ)^15:=Β x1
  have hkL:=î hLk (show (0:ℝ) ≤ k by linarith)
  have e:(k:ℝ)*(10^19*(k:ℝ)^14)=10^19*(k:ℝ)^15:=by ring
  rw[e] at hkL
  linarith
 have aze:((s*M^(w3.val+1):ℕ):ℝ) ≤ ((s*M^k:ℕ):ℝ)∧
   ((s*M^(w4.val+1):ℕ):ℝ) ≤ ((s*M^k:ℕ):ℝ):=by
  constructor <;> push_cast <;> apply î _ (by linarith) <;>
   apply ὗ asm <;> omega
 have hNq:t ≤ (N:ℝ)^p₀:=by
  rw[ac0,P, ←  Ο]
  apply Ŏ.mpr
  exact ą alf O.le
 set X:=Icc (1:ℤ) M with hX
 set g₁:ℝ:=25*1*Λ with ao1
 set g₂:ℝ:=25*(1/(N:ℝ))*Λ with ao2
 set e:ℝ:=2*(s:ℝ)-k*(k+1)/2+1 with he
 set EM:ℝ:=(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e with hEM
 have a6e:EM=4*(s:ℝ)^2+2*s+2:=by
  rw[hEM,he]
  have:(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)=
    2*(s:ℝ)*(2*s-1)+k*(k+1):=by
   rw[Nat.cast_add,𝖄,ὁ (by omega)]; push_cast; ring
  rw[this]; ring
 set Q:ℝ:=(C+1)^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂) with hQ
 have azf:0<Λ:=by linarith only[azd]
 have hC1:0<C+1:=by linarith only[x9]
 have ahc:0<g₁:=by rw[ao1]; positivity
 have ahd:0<g₂:=by rw[ao2]; positivity
 have hA1:0<(C+1)^2:=Ķ hC1 2
 have hA2:(0:ℝ)<(4:ℝ)^k:=by positivity
 have hA3:(0:ℝ)<(s:ℝ)^(2*k):=Ķ (by linarith only[H]) _
 have hQ0:0<Q:=by rw[hQ]; exact Ŭ (Ŭ hA1 (Ŭ hA2 hA3)) (Ŭ ahc ahd)
 set δ:ℝ:=1/(400*(s:ℝ)^2) with uf
 have a6f:Ñ g₁=Ñ 25+Ñ Λ:=by
  rw[show g₁=25*Λ by rw[ao1]; ring,Ļ (by norm_num) azf.ne']
 have a6g:Ñ g₂=Ñ 25+Ñ Λ-L:=by
  rw[show g₂=25*Λ/N by rw[ao2]; ring,ἥ (by positivity) K.ne',
   Ļ (by norm_num) azf.ne',acu]
 have a1v:Ñ Q=2*Ñ (C+1)+k*Ñ 4+2*k*Ñ s+
   2*Ñ 25+2*Ñ Λ-L:=by
  rw[hQ,Ļ (Ŭ hA1 (Ŭ hA2 hA3)).ne' (Ŭ ahc ahd).ne',
   Ļ hA1.ne' (Ŭ hA2 hA3).ne',Ļ hA2.ne' hA3.ne',
   Ļ ahc.ne' ahd.ne',a6f,a6g,ń,ń,ń]
  push_cast; ring
 have abd:2*Ñ M+Ñ Q+L/100+4*(s:ℝ)^2*Ñ 3 ≤ 0:=by
  rw[a1v]
  have l4:Ñ 4 ≤ 3:=by
   have:=Ϲ (show (0:ℝ)<4 by norm_num); linarith only[this]
  have l3:Ñ 3 ≤ 2:=by
   have:=Ϲ (show (0:ℝ)<3 by norm_num); linarith only[this]
  have l25:Ñ 25 ≤ 24:=by
   have:=Ϲ (show (0:ℝ)<25 by norm_num); linarith only[this]
  have ls:Ñ s ≤ 4*(k:ℝ)^3:=by
   have:=Ϲ (show (0:ℝ)<s by linarith only[H])
   linarith only[this,asl]
  have lΛ:Ñ Λ ≤ L/1000:=by
   refine (ag9 (by linarith only[azd])).trans ?_
   have D:Λ ≤ ((L/2000)^2):=by
    have a6h:(k:ℝ) ≤ L/(4*10^6):=by
     rw[Ĥ (by norm_num)]; linarith only[hLk,ash,x1]
    have G:=ą a6h O.le
    have e:L/(4*10^6)*L=(L/2000)^2:=by ring
    linarith only[G,e,a1u]
   have G:=ϝ D
   rw[ϰ (by linarith only[O])] at G
   linarith only[G]
  have hk4:(k:ℝ)^4 ≤ (k:ℝ)^14:=ὗ x1 (by norm_num)
  have hk6:(k:ℝ)^6 ≤ (k:ℝ)^14:=ὗ x1 (by norm_num)
  have hs2:(s:ℝ)^2 ≤ 16*(k:ℝ)^6:=by
   have:=Ĉ (by linarith only[H]) asl 2
   have e:(4*(k:ℝ)^3)^2=16*(k:ℝ)^6:=by ring
   linarith only[this,e]
  have hks:(k:ℝ)*Ñ s ≤ (k:ℝ)*(4*(k:ℝ)^3):=
   î ls (by linarith only[x1])
  have a6i:=ĵ (show (1:ℝ) ≤ 3 by norm_num)
  have a1w:(s:ℝ)^2*Ñ 3 ≤ 16*(k:ℝ)^6*2:=
   Ď hs2 l3 a6i (by positivity)
  have a6j:(k:ℝ)*Ñ 4 ≤ (k:ℝ)*3:=
   î l4 (by linarith only[x1])
  have a6k:(k:ℝ)*(4*(k:ℝ)^3)=4*(k:ℝ)^4:=by ring
  linarith only[a1t,a6j,hks,a6k,l25,lΛ,a1w,hk4,hk6,ash,x1,hLk,anq,O]
 have ahu:0<δ:=by rw[uf]; positivity
 have a6l:δ ≤ 1/400:=by
  rw[uf,ħ (by positivity) (by norm_num)]
  have:=Β (n:=2) H
  linarith only[this]
 have a6m:(N:ℝ)*(2*|t| *((M:ℝ)^2/N)^(k+1)) ≤ 2:=by
  have D:(M:ℝ)^2/N ≤ Ù (-(2/100*L)):=by
   rw[ĕ K,P, ←  Į]
   refine hM2.trans (ϐ ?_)
   congr 1; ring
  have G:((M:ℝ)^2/N)^(k+1) ≤ Ù (-(2/100*L))^(k+1):=
   Ĉ (by positivity) D _
  rw[ ←  Ο] at G
  rw[Ċ t8]
  have h3:(N:ℝ)*t *Ù (((k+1:ℕ):ℝ)*-(2/100*L)) ≤ 1:=by
   rw[P,ac0, ←  Į, ←  Į]
   apply ῤ.mpr
   push_cast
   have:=ą a6c O.le
   linarith only[this,O]
  calc (N:ℝ)*(2*t *((M:ℝ)^2/N)^(k+1))
     ≤  (N:ℝ)*(2*t *Ù (((k+1:ℕ):ℝ)*-(2/100*L))):=by
        apply î _ K.le
        exact î G (by positivity)
   _=2*((N:ℝ)*t *Ù (((k+1:ℕ):ℝ)*-(2/100*L))):=by ring
   _ ≤ 2:=by linarith only[h3]
 have au3:2+2*(M:ℝ)^2 ≤ 2/3*Ù ((1-δ)*L):=by
  have D:Ù ((1-δ)*L)>=Ù (98/100*L)*10:=by
   have G:(1-δ)*L>=98/100*L+175/10000*L:=by
    have:=ą a6l O.le
    linarith only[this]
   have h3:Ù (175/10000*L)>=10:=by
    have:=ϓ (175/10000*L); linarith only[this,a6b]
   calc Ù ((1-δ)*L)>=Ù (98/100*L+175/10000*L):=
         Ŏ.mpr G
    _=Ù (98/100*L)*Ù (175/10000*L):=Į _ _
    _ ≥ Ù (98/100*L)*10:=
        î h3 (ĳ _).le
  have h4:1 ≤ Ù (98/100*L):=qe (by positivity)
  linarith only[D,h4,hM2]
 have a6n:(1/10^18)*(Ñ N/Ñ t)^6 ≤ δ:=by
  rw[ ←  acu, ←  ace,a1s,uf,one_div_pow,one_div_mul_one_div]
  have hs2:(s:ℝ)^2 ≤ 16*150^6*u^6:=by
   have D:(s:ℝ) ≤ 4*(150*u)^3:=
    asl.trans (î
     (Ĉ (by linarith only[x1]) aza 3) (by norm_num))
   have G:=Ĉ (by linarith only[H]) D 2
   have e:(4*(150*u)^3)^2=16*150^6*u^6:=by ring
   linarith only[G,e]
  apply Ἴ (by positivity)
  have h3:(400:ℝ)*(16*150^6) ≤ 10^18:=by norm_num
  have h4:=ą h3 (show (0:ℝ) ≤ u^6 by positivity)
  linarith only[h4,hs2]
 have uq:Ù ((1-δ)*L) ≤ 
   (N:ℝ)^(1-(1/10^18)*(Ñ N/Ñ t)^6):=by
  rw[aem]
  apply Ŏ.mpr
  have:=ą a6n O.le
  linarith only[this]
 have hJM:(J k s (Icc (1:ℤ) M):ℝ) ≤ (C+1)*(M:ℝ)^e:=by
  have D:=hJ M w6
  have hMe:0 ≤ (M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=Ἀ xi.le _
  rw[he]
  have e2:(C+1)*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)=
    C*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)+
     (M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=by ring
  linarith only[D,hMe,e2]
 have hYn:∀ n∈Ioc N V,
   (∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
    (M:ℝ)^EM*Q:=by
  intro n hn
  rw[ᾬ] at hn
  have hnR:(N:ℝ)<n:=by exact_mod_cast hn.1
  have ao4:(n:ℝ) ≤ 2*N:=by exact_mod_cast (ī hn.2 hN')
  obtain ⟨a0,a1,a2,a3⟩:=𝓐 (s:=s) (M:=M) w3 t8 O K P ac0 U hx2
   ao3 H hnR ao4 hu2 (by rw[alg]; exact alf) (by rw[alg]; linarith only[am2])
   (by rw[alg]; linarith only[aq4])
  obtain ⟨b0,b1,b2,b3⟩:=𝓐 (s:=s) (M:=M) w4 t8 O K P ac0 U hx2
   ao3 H hnR ao4 hu2 (by rw[alh]; linarith only[alf]) (by rw[alh]; linarith only[am2])
   (by rw[alh]; exact aq4)
  have hB1:|ı t k n w3| ≤ 1:=by
   refine a3.trans ?_
   rw[ō (by positivity),aua]
   exact hNq
  have hB2:|ı t k n w4| ≤ 1/(N:ℝ):=by
   refine b3.trans ?_
   rw[aub,Ὓ,ħ (by positivity) K,Œ]
   exact ą hNq K.le
  have ajh:=𝓩 (s*M^(w3.val+1)) a0 a1 a2 hB1 aze.1
  have aji:=𝓩 (s*M^(w4.val+1)) b0 b1 b2 hB2 aze.2
  rw[ ←  hΛ] at ajh aji
  exact a1q k s M uu w6 (ı t k n) hC1.le hJM w3 w4 hj ahc.le ahd.le ajh aji
 set Yb:ℝ:=Ù ((EM*Ñ M+Ñ Q)/(2*s)) with hYb
 have azg:Ñ ((M:ℝ)^EM*Q)=EM*Ñ M+Ñ Q:=by
  rw[Ļ (Ἆ xi _).ne' hQ0.ne',oj xi]
 have a6o:∀ n∈Ioc N V,
   ∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖^(2*s) ≤ Yb:=by
  intro n hn
  set Yv:=∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖^(2*s) with hYv
  have a6p:0 ≤ Yv:=ŧ λ _ _ ↦ by positivity
  rcases a6p.eq_or_lt with h0 | tj
  ·rw[ ←  h0]; exact (ĳ _).le
  ·have D:=ĥ (Ķ tj _) (hYn n hn)
   rw[ń,azg] at D
   have G:Ñ Yv ≤ (EM*Ñ M+Ñ Q)/(2*s):=by
    rw[Ĥ (by positivity)]; push_cast at D; linarith only[D]
   calc Yv=Ù (Ñ Yv):=(ϛ tj).symm
    _ ≤ Yb:=Ŏ.mpr G
 set Z:=∑ n∈Ioc N V,∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖ with hZ
 have a1x:=asj s uu (Ioc N V) X
  (λ n m ↦ ‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖) (λ _ _ ↦ ċ _)
  Yb a6o
 have aq5:((Ioc N V).card:ℝ) ≤ N:=by
  rw[rz]; exact_mod_cast (by omega:V-N ≤ N)
 have ag8:(X.card:ℝ)=M:=by rw[hX,ᾴ]; simp
 have azh:Z^(2*s) ≤ ((N:ℝ)*M)^(2*s-1)*((N:ℝ)*Yb):=by
  refine a1x.trans ?_
  rw[ag8]
  apply Ď (Ĉ (Ģ (Ĝ _) xi.le)
   (ą aq5 xi.le) _)
   (ą aq5 (ĳ _).le)
   (Ģ (Ĝ _) (ĳ _).le)
   (ἶ (Ģ K.le xi.le) _)
 have a6q:Z ≤ Ù ((1-δ)*L+2*Ñ M-Ñ 3):=by
  have hZ0:0 ≤ Z:=ŧ λ _ _ ↦ ŧ λ _ _ ↦ ċ _
  rcases hZ0.eq_or_lt with h0 | tj
  ·rw[ ←  h0]; exact (ĳ _).le
  have D:=ĥ (Ķ tj _) azh
  rw[ń,Ļ (by positivity) (by positivity),ń,
   Ļ K.ne' xi.ne',Ļ K.ne' (ĳ _).ne',
   ᾀ, ←  acu] at D
  have xc:(0:ℝ)<s:=by linarith only[H]
  have azi:(1-δ)*L+2*Ñ M-Ñ 3-
    (((2*s-1:ℕ):ℝ)*(L+Ñ M)+(L+(EM*Ñ M+Ñ Q)/(2*s)))/
     ((2*s:ℕ):ℝ)=
    -(2*Ñ M+Ñ Q+L/100+4*(s:ℝ)^2*Ñ 3)/
     (4*(s:ℝ)^2):=by
   rw[a6e,uf,ὁ (by omega)]
   push_cast
   field_simp
   ring
  have hdiv:0 ≤ -(2*Ñ M+Ñ Q+L/100+4*(s:ℝ)^2*Ñ 3)/
    (4*(s:ℝ)^2):=Ū (by linarith only[abd]) (by positivity)
  have G:Ñ Z ≤ (((2*s-1:ℕ):ℝ)*(L+Ñ M)+
    (L+(EM*Ñ M+Ñ Q)/(2*s)))/((2*s:ℕ):ℝ):=by
   rw[Ĥ (by positivity)]
   push_cast at D ⊢
   linarith only[D]
  have a1y:Ñ Z ≤ (1-δ)*L+2*Ñ M-Ñ 3:=by
   linarith only[G,azi,hdiv]
  calc Z=Ù (Ñ Z):=(ϛ tj).symm
   _ ≤ _:=Ŏ.mpr a1y
 have hS:=a56 t k M N V w6 hN' hMN
 have a6r:∑ n∈Ioc N V,(n:ℂ)^(-((t:ℂ)*Ὠ))=∑ n∈Ioc N V,æ (ψ t n):=by
  apply û rfl
  intro n hn
  rw[ᾬ] at hn
  exact ᾐ t (by omega)
 rw[a6r]
 have hZM:Z/(M:ℝ)^2 ≤ Ù ((1-δ)*L)/3:=by
  rw[ĕ (by positivity)]
  refine a6q.trans (ϐ ?_)
  rw[Real.exp_sub,Į,ϛ (by norm_num:(0:ℝ)<3),
   show 2*Ñ M=Ñ ((M:ℝ)^2) by rw[ń]; push_cast; ring,
   ϛ (by positivity)]
  ring
 linarith only[hS,hZM,a6m,au3,uq]
lemma afw (t:ℝ) (N j:ℕ) (k:j ≤ 2*N):
  ‖∑ n∈Ioc N j,(n:ℂ)^(-((t:ℂ)*Ὠ))‖ ≤ N:=by
 refine (ŀ _ _).trans ?_
 have h:∀ n∈Ioc N j,‖(n:ℂ)^(-((t:ℂ)*Ὠ))‖=1:=by
  intro n p
  rw[ᾬ] at p
  rw[ᾐ t (by omega),Η]
 rw[û rfl h,ķ,Ł,ĝ,rz]
 exact_mod_cast (by omega:j-N ≤ N)
lemma aq6:Ë.𝖜 6 14:=by
 refine ⟨1/10^18,by positivity,10^50,⌈Ù 2000⌉₊,0,λ t _ N N' hN F D ↦ ?_⟩
 have M:Ù 2000 ≤ N:=Nat.ceil_le.mp hN
 have O:(2:ℝ) ≤ N:=by
  have:=ϓ (2000:ℝ); linarith
 have S:2 ≤ N:=by exact_mod_cast O
 have K:(0:ℝ)<N:=by linarith
 have t8:0<t:=by linarith
 set L:=Ñ N with acu
 set T:=Ñ t with P
 have vc:0<L:=ϑ (by linarith)
 have hLT:L<T:=ϵ K F
 have U:0<T:=by linarith
 have bb8:2000 ≤ L:=by
  have h2:=ĥ (ĳ _) M
  rwa[ᾀ] at h2
 set A:=L/T with Y
 have Q:0<A:=Ἅ vc U
 have X:A ≤ 1:=by rw[Y,ō U]; linarith
 have bdh:A^6 ≤ 1:=pow_le_one₀ Q.le X
 have G:∀ a:ℝ,(N:ℝ)^a=Ù (a*L):=by
  intro a; rw[ἂ K,Ŵ]
 have hE1:1 ≤ Ù (10^50/A^14):=qe (by positivity)
 have W:0 ≤ (N:ℝ)^(1-1/10^18*A^6):=Ἀ K.le _
 have J:∀ B:ℝ,B ≤ (N:ℝ)^(1-1/10^18*A^6) → 
   B ≤ Ù (10^50/A^14)*(N:ℝ)^(1-1/10^18*A^6):=by
  intro B hB
  nlinarith
 by_cases C:A ≤ 9/20
 ·by_cases u5:10^50*(T/L)^14 ≤ L
  ·exact J _ (aly S F D C u5)
  ·
   push Not at u5
   refine (afw t N N' D).trans ?_
   have H:(T/L)^14=1/A^14:=by rw[Y,ἀ,ἀ]; field_simp
   have h1:(N:ℝ)=(N:ℝ)^(1/10^18*A^6)*(N:ℝ)^(1-1/10^18*A^6):=by
    rw[ ←  œ K]; norm_num
   have h2:(N:ℝ)^(1/10^18*A^6) ≤ Ù (10^50/A^14):=by
    rw[G]
    apply Ŏ.mpr
    have:10^50/A^14=10^50*(T/L)^14:=by rw[H]; ring
    rw[this]
    nlinarith
   calc (N:ℝ)=(N:ℝ)^(1/10^18*A^6)*(N:ℝ)^(1-1/10^18*A^6):=h1
    _ ≤ _:=ą h2 W
 ·
  push Not at C
  apply J
  have V:(1024:ℝ) ≤ t:=by
   have:(1024:ℝ) ≤ N:=by
    have:=ϓ (2000:ℝ); linarith
   linarith
  refine (ald V (by omega) F D).trans ?_
  have zr:å N=Ù (L/2):=by
   rw[Ἵ,G]; ring_nf
  have Z:t^((1:ℝ)/5)=Ù (T/5):=by
   rw[ἂ t8, ←  P]; ring_nf
  have H:T ≤ 20/9*L:=by
   have:=C; rw[Y,Ά U] at this; linarith
  rw[zr,Z,G]
  have h64:(64:ℝ) ≤ Ù (L/25):=by
   have:=ϓ (L/25); linarith
  calc 64*Ù (L/2)*Ù (T/5)
     ≤  Ù (L/25)*Ù (L/2)*Ù (T/5):=by
        gcongr
   _=Ù (L/25+L/2+T/5):=by rw[ ←  Į, ←  Į]
   _ ≤ Ù ((1-1/10^18*A^6)*L):=by
       apply Ŏ.mpr
       nlinarith
end Ì
lemma Ì.ao5:È.Ų:=
 Ë.aft (by norm_num) Ì.aq6
end


section
namespace Å
open Complex Set Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
end Å
end

section
namespace É
open Complex Finset
open scoped Real
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
end É
end

open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → Ἤ,abs_moebius_le_one → 𝔧,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka,LSeriesSummable_moebius_iff → mf,vonMangoldt → ph,map_zero → ql
open Chebyshev renaming theta → 𝔳
open Complex renaming abs_im_le_norm → ň,norm_real → Ĺ,norm_le_abs_re_add_abs_im → Ἣ,abs_re_le_norm → ϡ,norm_conj → Ἂ,exp → ϙ,norm_cpow_eq_rpow_re_of_pos → ῠ,continuous_re → ό,norm_natCast → ὴ,cpow_def_of_ne_zero → ΐ,norm_deriv_le_of_forall_mem_sphere_norm_le → gu,exp_add → ῐ
open Complex renaming normSq_apply → Ή,normSq_eq_norm_sq → 𝔶,cpow_add → ᾯ,summable_one_div_nat_cpow → j7,ofReal_log → ῗ,exp_eq_one_iff → ke,re → Ἲ,mul_conj' → ῦ,ext → Ὥ,norm_I → ᾱ,norm_exp_ofReal_mul_I → k9,norm_intCast → 𝕼
open Complex renaming ofReal_cpow → 𝕻,conj_ofReal → lr,I → Ὠ,norm_le_of_forall_mem_frontier_norm_le → me,cpow_ne_zero_iff_of_exponent_ne_zero → mm,exp_zero → m1,exp_conj → m2,ofReal_natCast → m7,conj_I → n1,exp_nat_mul → n9,re_le_norm → ot,ofReal_exp → ou
open Complex renaming zero_cpow → o7,ofReal_re → o8,borelCaratheodory_zero → pg,norm_exp → p5,cpow_one → p6,re_tsum → qk,reCLM → rl,mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → 𝕰,mul → p4
open ContinuousOn renaming intervalIntegrable → ᾦ,log → p3
open DifferentiableAt renaming differentiableWithinAt → ὼ,div → 𝖉,fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2,analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → 𝖀
open Equiv renaming Perm → Ἒ
open Filter renaming univ_mem → 𝔨
open Filter.Eventually renaming of_forall → Ż
open Fin renaming castAdd → Ἓ,natAdd → Ἐ,sum_univ_eq_sum_range → md,addCases → Ὲ
open Finset renaming mem_filter → ú,sum_congr → û,sum_le_sum → đ,sum_le_sum_of_subset_of_nonneg → Ŷ,mem_Icc → ē,sum_const → ķ,mul_sum → Ħ,range → Ĵ,mem_product → Ň,mem_range → ŏ,mem_coe → ŉ,card_le_card → Ž
open Finset renaming sum_nonneg → ŧ,card_le_card_of_injOn → Ἕ,mem_image → Ŧ,sum_add_distrib → ἁ,sum_fiberwise_of_maps_to → ὢ,Ico_add_one_right_eq_Icc → Ὡ,sum_range_succ → ἱ,sum_sub_distrib → Ἡ,sum_Ico_eq_sum_range → ᾅ,mem_image_of_mem → ὃ,sum_comm → ϱ,sum_product → ἦ
open Finset renaming sum_div → ϸ,card_le_mul_card_image → ᾭ,card_range → Ἥ,prod_pow_eq_pow_sum → 𝖂,sum_range_succ' → fq,mem_insert → Ἰ,sum_mul_sum → ὕ,sum_filter_add_sum_filter_not → gm,sum_mul → Ἱ,mem_Ico → Ἳ,sum_insert → έ,prod_ne_zero_iff → 𝕬
open Finset renaming prod_le_prod → 𝕳,card_product → ᾫ,card_univ → ύ,sum_filter → ᾛ,prod_univ_sum → Ῠ,range_subset_range → jn,card_filter → ῌ,sum_neg_distrib → 𝖈,card_biUnion_le → 𝔥,coe_filter → ῂ,mem_Ioo → ᾳ,mem_Ioc → ᾬ
open Finset renaming sum_empty → ῆ,single_le_sum → 𝖆,prod_nonneg → 𝕯,mem_biUnion → 𝕽,prod_const → 𝕴,prod_mul_distrib → my,mem_univ → 𝔭,card_filter_le → nh,sum_singleton → nw,mem_singleton → nx,filter_filter → ny,induction_on → n7
open Finset renaming card_eq_zero → n8,prod_insert → os,prod_congr → o6,sum_eq_sum_Ico_succ_bot → pd,sum_image → py,sum_apply → pz,mem_union → p0,filter_eq_empty_iff → qn,card_image_of_injOn → qo,sum_range_reflect → q4,subset_union_left → q5,Icc → 𝔫
open Finset renaming mem_powersetCard → rk,sum_range_sub' → r0,sum_range_sub → r6,filter_subset → r7,card_union_le → r8,range_eq_Ico → sw,Ioc_eq_empty → s0
open Fintype renaming piFinset → ϻ,mem_piFinset → ὲ,card_fin → ᾩ,card_piFinset → 𝔪,prod_ite_eq' → r5
open Function renaming Injective → 𝔤,comp → Ᾰ,support → 𝔯,mem_support → nv,uncurry → px
open Int renaming card_Icc → ᾴ,toNat_of_nonneg → ll,fract → Ὀ,toNat_natCast → 𝖃,emod_nonneg → 𝖁,emod_add_mul_ediv → nf,mul_ediv_cancel' → nr,lt_floor_add_one → nt,emod_lt_of_pos → oq,floor_le → pc,eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → ũ,term_of_ne_zero → rj,norm_term_eq → r4
open List renaming ofFn → Έ
open MeasureTheory renaming integral_const_mul → ov,setIntegral_const → o5
open MeromorphicOn renaming divisor → ş,divisor_apply → qh
open Metric renaming mem_closedBall → Ἑ
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → Ĝ,eq_zero_or_pos → ό,pow_le_pow_left → ἧ,log → Ī,ceil_lt_add_one → ἳ,gcd → į,mul_le_mul_left → Ὕ,le_ceil → Ϡ,pow_le_pow_right → ᾇ,mul_le_mul_right → ὺ,mul_le_mul → ἴ,mul_div_cancel' → ή
open Nat renaming le_of_dvd → ἵ,lt_floor_add_one → ᾨ,cast_sub → ὁ,find → ž,one_le_iff_ne_zero → Ὺ,log_mono_right → ᾣ,floor_le → ὦ,card_Icc → Ὤ,pos_of_dvd_of_pos → 𝔰,div_le_self → Ὴ,cast_analyticOrderNatAt → lk,one_le_div_iff → 𝖊
open Nat renaming lcm → Ἃ,cast_zero → mw,mem_divisors → 𝔷,lt_succ_iff → 𝔴,factorial_le_pow → nq,zero_le → ῑ,pow_log_le_self → n6,exists_prime_lt_and_le_two_mul → od,add_sub_cancel → oo,lt_succ_of_le → o3,gcd_dvd_right → o4,cast_mul → 𝖄
open Nat renaming gcd_dvd_left → pv,one_le_pow → qv,add_le_add → qw,le_floor → rv,cast_pow → rx,cast_one → ry,card_Ioc → rz,ceil → 𝔵
open Ne renaming symm → ᾆ
open Pi renaming zero_apply → om,add_apply → 𝕭,sub_apply → rt,neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk,X → rr
open Prod renaming ext → 𝕺
open Prod.mk renaming injEq → ὰ
open Real renaming log → Ñ,exp → Ù,sqrt → å,rpow_le_rpow_of_exponent_le → ĺ,norm_eq_abs → Ě,log_le_log → ĥ,log_nonneg → ĵ,exp_add → Į,exp_pos → ĳ,log_le_sub_one_of_pos → Ϲ,exp_le_exp → Ŏ,one_sub_inv_le_log_of_pos → ἠ
open Real renaming log_mul → Ļ,log_pow → ń,add_one_le_exp → ϓ,rpow_le_rpow_of_nonpos → Ὗ,pi → Ē,rpow_add → œ,rpow_def_of_pos → ἂ,rpow_natCast → ϊ,exp_nat_mul → Ο,rpow_pos_of_pos → Ἆ,sqrt_nonneg → ϒ,sqrt_le_sqrt → ϝ
open Real renaming rpow_le_rpow → ϲ,pi_pos → Ŗ,le_log_iff_exp_le → Ὣ,rpow_mul → Ε,rpow_nonneg → Ἀ,sin → ľ,log_pos → ϑ,rpow_le_one_of_one_le_of_nonpos → Ῡ,one_le_rpow → Ἠ,mul_rpow → Ϝ,rpow_one → Ϸ,sqrt_sq → ϰ
open Real renaming exp_log → ϛ,cos → Ő,sqrt_eq_rpow → Ἵ,mul_self_sqrt → ὧ,log_two_gt_d9 → ὠ,exp_one_lt_d9 → ὣ,sin_pos_of_pos_of_lt_pi → Ὰ,summable_nat_rpow → ᾤ,rpow_inv_natCast_pow → ΰ,log_div → ἥ,sqrt_pos → ὀ,rpow_neg → Ἶ
open Real renaming exp_one_gt_d9 → ᾢ,pi_gt_three → ᾝ,exp_le_one_iff → ῤ,pi_lt_four → ᾜ,circleAverage → ῖ,log_exp → ᾀ,le_sqrt_of_sq_le → 𝕵,exp_neg → ὸ,tsum_le_of_sum_range_le → lh,sq_sqrt → ᾲ,sqrt_mul → Ὶ,log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np,one_rpow → oi,log_rpow → oj,rpow_neg_one → o2,pi_ne_zero → qd,one_le_exp → qe,zero_rpow → qu,rpow_sub → rg,log_natCast_nonneg → rh,div_rpow → ri,tendsto_log_atTop → rm,neg_one_le_sin → sv
open Set renaming mem_ofPred_eq → Ἄ,uIcc_of_le → Ἷ,Icc → ż,indicator_of_notMem → 𝔲,uIcc → ἇ,Ioc → Ἁ,indicator → Ύ,Ioc_subset_Icc_self → 𝖟,indicator_of_mem → nn,InjOn → ᾪ,mem_ofPred_eq → o1
open Set renaming MapsTo → 𝔦,mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → Ğ,coe_toFinset → rf
open Summable renaming of_nonneg_of_le → ὖ,tsum_le_tsum → 𝕱,of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → ῒ,natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → ὥ,integral_of_le → ᾟ,norm_integral_le_of_norm_le → 𝕿,integral_mono_on → ᾼ,norm_integral_le_of_norm_le_const → gs,integral_add_adjacent_intervals → gz,integral_congr → 𝕷,integral_comp_neg → oc,integral_div → pk,integral_add → pl
open ArithmeticFunction renaming vonMangoldt_nonneg → ò
open Chebyshev renaming psi → Ö
open Complex renaming ofReal_re → ð,norm_natCast_cpow_of_pos → ó,ofReal_im → ā,continuousAt_ofReal_cpow_const → Ĕ,mem_reProdIm → ė,norm_cpow_eq_rpow_re_of_pos → ě,norm_ofNat → ţ,ofReal_cos → Ť,ofReal_sin → ť
open Complex.HadamardThreeLines renaming verticalClosedStrip → ß
open Filter renaming Eventually.of_forall → Û,atTop → Ć,Tendsto → ď,eventually_ge_atTop → Ę
open Finset renaming range → Ó,mem_sdiff → Ν
open MeasureTheory renaming Integrable → Þ,integral_const_mul → ù,integral_nonneg → ă,volume → Ė
open Metric renaming closedBall → Ò,mem_closedBall → á,closedBall_subset_closedBall → í,ball_subset_closedBall → Đ,mem_closedBall_self → ę
open Nat renaming le_floor_iff → ϶
open Real renaming log_two_lt_d9 → Μ,log_lt_log → ϵ,pi_lt_d2 → ἔ
open Set renaming uIcc_of_le → Ā
open _root_ renaming riemannZeta → Î,analyticOrderNatAt → Ï,riemannZeta₁ → Ð,logDeriv → Ô,analyticOrderAt → Õ,starRingEnd → Ø,isCompact_closedBall → Ü,DifferentiableOn → à,Continuous → â,if_neg → ã,Summable → ä,Differentiable → ç,ContinuousOn → è,sq_abs → é,mul_zero → ê,DifferentiableAt → ë,le_rfl → ì,if_pos → ô,AnalyticOnNhd → õ,abs_le → ö,IntervalIntegrable → ø,circleMap → ü,LSeries → ý,zero_mul → þ,HasDerivAt → ÿ,norm_one → Č,harmonic → č,norm_neg → Τ,ne_of_gt → Υ,abs_lt → Ϙ,abs_two → ἆ
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → Ą

namespace Analysis

def CriticalGrowth : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,
    ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)‖ ≤ K*(|t|+3)^((33:ℝ)/200)

end Analysis

section
namespace É
open Complex MeasureTheory Set Metric
open scoped Real
lemma aci {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α → ℝ}
  (_:∀ x,0 ≤ f x) (_:∀ x,0 ≤ g x) (V:Þ (λ x ↦ f x^2) μ)
  (hg:Þ (λ x ↦ g x^2) μ) (N:Þ (λ x ↦ f x*g x) μ):
  ∫ x,f x*g x ∂μ ≤ å (∫ x,f x^2 ∂μ)*å (∫ x,g x^2 ∂μ):=by
 set A:=∫ x,f x^2 ∂μ
 set B:=∫ x,g x^2 ∂μ
 have X:0 ≤ A:=ă (λ x ↦ ĩ _)
 have W:0 ≤ B:=ă (λ x ↦ ĩ _)
 have j:∀ l:ℝ,0<l → ∫ x,f x*g x ∂μ ≤ (l*A+B/l)/2:=by
  intro l hl
  have U:∫ x,f x*g x ∂μ ≤ ∫ x,(l*f x^2+g x^2/l)/2 ∂μ:=by
   apply integral_mono N
   ·exact ((V.const_mul l).add (hg.div_const l)).div_const 2
   ·intro x
    have:0 ≤ (l*f x-g x)^2/l:=by positivity
    have e:(l*f x^2+g x^2/l)/2-f x*g x=(l*f x-g x)^2/l/2:=by
     field_simp; ring
    simp only
    linarith
  have Y:∫ x,(l*f x^2+g x^2/l)/2 ∂μ=(l*A+B/l)/2:=by
   rw[integral_div,integral_add (V.const_mul l) (hg.div_const l),ù,
    integral_div]
  linarith
 rcases ῧ X with G | L
 ·
  rw[ ←  G,Real.sqrt_zero,þ]
  refine sm (λ ε hε ↦ ?_)
  have:=j (B/ε+1) (by positivity)
  rw[ ←  G,ê,ϟ] at this
  have Z:B/(B/ε+1)/2 ≤ ε:=by
   rw[div_div,ĕ (by positivity)]
   have:B ≤ ε*((B/ε+1)*2):=by
    have:ε*((B/ε+1)*2)=2*B+2*ε:=by field_simp
    rw[this]; linarith
   exact this
  linarith
 rcases ῧ W with H | Q
 ·rw[ ←  H,Real.sqrt_zero,ê]
  refine sm (λ ε hε ↦ ?_)
  have:=j (ε/(A+1)) (by positivity)
  rw[ ←  H,zero_div,ŵ] at this
  have Z:ε/(A+1)*A/2 ≤ ε:=by
   have:ε/(A+1)*A ≤ ε:=by
    rw[ῇ,ĕ (by positivity)]; nlinarith
   linarith
  linarith
 ·have K:A=å A*å A:=(ὧ X).symm
  have J:B=å B*å B:=(ὧ W).symm
  obtain ⟨C,E⟩:∃ x,x=å A:=⟨_,rfl⟩
  obtain ⟨D,F⟩:∃ x,x=å B:=⟨_,rfl⟩
  rw[ ←  E] at K ⊢
  rw[ ←  F] at J ⊢
  have P:0<C:=by rw[E]; exact ὀ.mpr L
  have O:0<D:=by rw[F]; exact ὀ.mpr Q
  have:=j (D/C) (by positivity)
  have U:D/C*A=D*C:=by
   rw[ῇ,𝔣 P.ne',K]; ring
  have Y:B/(D/C)=D*C:=by
   rw[𝔱,𝔣 O.ne',J]; ring
  rw[U,Y] at this
  linarith
lemma ᾈ {x w:ℂ} {r:ℝ} (h:‖x-w‖ ≤ r):w.re-r ≤ x.re∧x.re ≤ w.re+r:=by
 have:=ϡ (x-w)
 rw[Complex.sub_re] at this
 have:=abs_le.mp (this.trans h)
 constructor <;> linarith[this.1,this.2]
noncomputable def ģ (F:ℂ → ℂ) (σ:ℝ):ℝ:=∫ t:ℝ,‖F (σ+t *I)‖^2
lemma ahw (F:ℂ → ℂ) {a b δ M:ℝ} (hab:a<b) (uf:0<δ)
  (hF:à ℂ F {s | a-δ<s.re∧s.re<b+δ})
  (hM:∀ s:ℂ,a-δ<s.re → s.re<b+δ → ‖F s‖ ≤ M)
  (hJa:Þ (λ t:ℝ ↦ ‖F (a+t *I)‖^2))
  (hJb:Þ (λ t:ℝ ↦ ‖F (b+t *I)‖^2))
  {u:ℝ} (x8:a ≤ u) (hu2:u ≤ b) (R:ℝ):
  ∫ t in Icc (-R) R,‖F (u+t *I)‖^2 ≤ 
   ģ F a^((b-u)/(b-a))*ģ F b^((u-a)/(b-a)):=by
 set D:Set ℂ:={s | a-δ<s.re∧s.re<b+δ} with hD
 have axi:IsOpen D:=
  (ᾂ Χ ό).inter
   (ᾂ ό Χ)
 have hM0:0 ≤ M:=(ċ _).trans (hM a (by simp; linarith) (by simp; linarith))
 set μ:Measure ℝ:=volume.restrict (Icc (-R) R) with hμ
 have:IsFiniteMeasure μ:=by rw[hμ]; exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
 have axj:è F D:=hF.continuousOn
 have U:∀ z:ℂ,a-δ<z.re → z.re<b+δ → â (λ t:ℝ ↦ F (z+t *I)):=by
  intro z X h2
  have hc:â (λ t:ℝ ↦ z+(t:ℂ)*I):=by fun_prop
  refine axj.comp_continuous hc (λ t ↦ ?_)
  show z+(t:ℂ)*I∈D
  simp only[hD,Ἄ,add_re,mul_re,ð,I_re,ê,ā,I_im,
   ĝ,Α,ŵ]
  exact ⟨X,h2⟩
 set g:ℝ → ℂ:=λ t ↦ (Ø ℂ) (F (u+t *I)) with hg
 have hgc:â g:=by
  have:=U u (by simp; linarith) (by simp; linarith)
  exact continuous_conj.comp this
 have G:∀ t,‖g t‖ ≤ M:=by
  intro t; simp only[hg,Ἂ]
  exact hM _ (by simp; linarith) (by simp; linarith)
 set K:ℝ:=∫ t,‖F (u+t *I)‖^2 ∂μ with hK
 have ya:0 ≤ K:=ă (λ _ ↦ ĩ _)
 set Φ:ℂ → ℂ:=λ z ↦ ∫ t,F (z+t *I)*g t ∂μ with hΦ
 have a38:Φ u=(K:ℂ):=by
  simp only[hΦ,hK,hg]
  rw[ ←  sn]
  refine integral_congr_ae (Ż (λ t ↦ ?_))
  simp only
  rw[ῦ]; push_cast; ring
 have auq:∀ w:ℂ,a-δ/2<w.re → w.re<b+δ/2 → ‖deriv F w‖ ≤ M/(δ/4):=by
  intro w X h2
  apply gu (by positivity)
  ·apply i2
   apply hF.mono
   intro x E
   rw[n3 w (show δ/4≠0 by positivity)] at E
   rw[á,Ņ] at E
   have:=ᾈ E
   show a-δ<x.re∧x.re<b+δ
   constructor <;> linarith[this.1,this.2]
  ·intro x E
   rw[mem_sphere,Ņ] at E
   have:=ᾈ E.le
   exact hM x (by linarith[this.1]) (by linarith[this.2])
 have aur:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → ë ℂ Φ z:=by
  intro z X h2
  have Z:∀ x∈ball z (δ/8),a-δ/2<x.re∧x.re<b+δ/2:=by
   intro x E
   rw[mem_ball,Ņ] at E
   have:=ᾈ E.le
   constructor <;> linarith[this.1,this.2]
  have Y:∀ (x:ℂ) (t:ℝ),(x+t *I).re=x.re:=by intro x t; simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
   (F:=λ x t ↦ F (x+t *I)*g t) (F':=λ x t ↦ deriv F (x+t *I)*g t)
   (x₀:=z) (bound:=λ _ ↦ M/(δ/4)*M) (ball_mem_nhds z (by positivity:(0:ℝ)<δ/8))
   ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  ·filter_upwards[ball_mem_nhds z (by positivity:(0:ℝ)<δ/8)] with x E
   have:=Z x E
   exact ((U x (by linarith[this.1]) (by linarith[this.2])).mul hgc).aestronglyMeasurable
  ·refine Integrable.of_bound (C:=M*M) ?_ ?_
   ·exact ((U z (by linarith) (by linarith)).mul hgc).aestronglyMeasurable
   ·refine Ż (λ t ↦ ?_)
    rw[ĉ]
    exact Ď (hM _ (by rw[Y]; linarith) (by rw[Y]; linarith)) (G t)
     (ċ _) hM0
  ·exact (((measurable_deriv F).comp (by fun_prop:Measurable λ t:ℝ ↦ z+t *I)).mul
    hgc.measurable).aestronglyMeasurable
  ·refine Ż (λ t x E ↦ ?_)
   rw[ĉ]
   have:=Z x E
   exact Ď (auq _ (by rw[Y]; linarith[this.1]) (by rw[Y]; linarith[this.2]))
    (G t) (ċ _) (by positivity)
  ·exact integrable_const _
  ·refine Ż (λ t x E ↦ ?_)
   have:=Z x E
   have hd:ë ℂ F (x+t *I):=
    hF.differentiableAt (axi.mem_nhds (by
     simp only[hD,mem_ofPred_eq,Y]; constructor <;> linarith[this.1,this.2]))
   have X:ÿ (λ x ↦ x+(t:ℂ)*I) 1 x:=(𝔮 x).add_const _
   have h2:=hd.hasDerivAt.comp x X
   simp only[ĝ] at h2
   exact h2.mul_const (g t)
 have a39:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → ‖Φ z‖ ≤ M*M*μ.real univ:=by
  intro z X h2
  refine norm_integral_le_of_norm_le_const (Ż (λ t ↦ ?_))
  rw[ĉ]
  have Y:(z+t *I).re=z.re:=by simp
  exact Ď (hM _ (by rw[Y]; linarith) (by rw[Y]; linarith)) (G t)
   (ċ _) hM0
 have hgK:∫ t,‖g t‖^2 ∂μ=K:=by
  simp only[hg,Ἂ,hK]
 have atl:∀ (σ:ℝ),(σ=a∨σ=b) → 
   Þ (λ t:ℝ ↦ ‖F (σ+t *I)‖^2) → ∀ z:ℂ,z.re=σ → 
   ‖Φ z‖ ≤ å (ģ F σ)*å K:=by
  intro σ hσ hint z ñ
  have abi:a-δ<σ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have an7:σ<b+δ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have hzc:â (λ t:ℝ ↦ F (z+t *I)):=U z (by rw[ñ]; exact abi)
   (by rw[ñ]; exact an7)
  have hbF:∀ t:ℝ,‖F (z+t *I)‖ ≤ M:=λ t ↦ hM _ (by simp[ñ]; exact abi)
   (by simp[ñ]; exact an7)
  have a0j:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖^2) μ:=
   Integrable.of_bound (C:=M^2) (hzc.norm.pow 2).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (ĩ _)]
     exact Ĉ (ċ _) (hbF t) 2))
  have aje:Þ (λ t:ℝ ↦ ‖g t‖^2) μ:=
   Integrable.of_bound (C:=M^2) (hgc.norm.pow 2).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (ĩ _)]
     exact Ĉ (ċ _) (G t) 2))
  have a0k:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖*‖g t‖) μ:=
   Integrable.of_bound (C:=M*M) (hzc.norm.mul hgc.norm).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (by positivity)]
     exact Ď (hbF t) (G t) (ċ _) hM0))
  have X:‖Φ z‖ ≤ ∫ t:ℝ,‖F (z+t *I)‖*‖g t‖ ∂μ:=by
   refine (norm_integral_le_integral_norm _).trans (ϐ ?_)
   exact integral_congr_ae (Ż (λ t ↦ ĉ _ _))
  have h2:=aci (μ:=μ) (λ t:ℝ ↦ ċ (F (z+t *I)))
   (λ t:ℝ ↦ ċ (g t)) a0j aje a0k
  have h3:∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ ģ F σ:=by
   have wu:∀ t:ℝ,z+(t:ℂ)*I=σ+((t+z.im:ℝ):ℂ)*I:=by
    intro t; apply Ὥ <;> (simp[ñ]; try ring)
   have adh:(λ t:ℝ ↦ ‖F (z+t *I)‖^2)=
     (λ t:ℝ ↦ ‖F (σ+((t+z.im:ℝ):ℂ)*I)‖^2):=by
    funext t; rw[wu t]
   have a0l:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖^2):=by
    rw[adh]; exact hint.comp_add_right z.im
   calc ∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ ∫ t:ℝ,‖F (z+t *I)‖^2:=
         setIntegral_le_integral a0l (Ż (λ _ ↦ ĩ _))
    _ = ģ F σ:=by
        rw[adh,ģ]
        exact integral_add_right_eq_self (λ t:ℝ ↦ ‖F (σ+t *I)‖^2) z.im
  rw[hgK] at h2
  refine X.trans (h2.trans ?_)
  gcongr
 have ñ:(u:ℂ)∈ß a b:=by
  simp[ß]; exact ⟨x8,hu2⟩
 have hdc:DiffContOnCl ℂ Φ (HadamardThreeLines.verticalStrip a b):=by
  apply i2
  intro z N
  have hcl:closure (HadamardThreeLines.verticalStrip a b) ⊆
    ß a b:=
   closure_minimal (λ x E ↦ Ioo_subset_Icc_self E)
    (isClosed_Icc.preimage ό)
  have:=hcl N
  simp only[ß,mem_preimage,mem_Icc] at this
  exact (aur z (by linarith[this.1]) (by linarith[this.2])).differentiableWithinAt
 have hB:BddAbove ((norm∘Φ) '' ß a b):=by
  refine ⟨M*M*μ.real univ, ?_⟩
  rintro _ ⟨z,N,rfl⟩
  simp only[ß,mem_preimage,mem_Icc] at N
  exact a39 z (by linarith[N.1]) (by linarith[N.2])
 have V:=HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab ñ hdc hB
  (λ z N ↦ atl a (Or.inl rfl) hJa z N) (λ z N ↦ atl b (Or.inr rfl) hJb z N)
 rw[a38,Ĺ,Ě,ġ ya] at V
 simp only[ð] at V
 set θ:=(u-a)/(b-a) with hθ
 have hba:b-a≠0:=Υ (sub_pos.mpr hab)
 have zj:1-θ=(b-u)/(b-a):=by
  rw[hθ,eq_div_iff hba,sub_mul,qc _ hba]; ring
 rw[ ←  zj]
 have a4a:0 ≤ ģ F a:=ă (λ _ ↦ ĩ _)
 have a4b:0 ≤ ģ F b:=ă (λ _ ↦ ĩ _)
 have am9:0 ≤ θ:=Ū (by linarith) (by linarith)
 have bcp:0 ≤ 1-θ:=by rw[zj]; exact Ū (by linarith) (by linarith)
 change K ≤ _
 rcases ῧ ya with a4c | atm
 ·rw[ ←  a4c]; positivity
 have e1:(å (ģ F a)*å K)^(1-θ)*
   (å (ģ F b)*å K)^θ=
   å K*(å (ģ F a)^(1-θ)*å (ģ F b)^θ):=by
  rw[Ϝ (ϒ _) (ϒ _),
   Ϝ (ϒ _) (ϒ _)]
  have:å K^(1-θ)*å K^θ=å K:=by
   rw[ ←  œ (ὀ.mpr atm)]; simp
  calc _=(å K^(1-θ)*å K^θ)*
        (å (ģ F a)^(1-θ)*å (ģ F b)^θ):=by ring
   _=_:=by rw[this]
 rw[e1] at V
 set Q:=å (ģ F a)^(1-θ)*å (ģ F b)^θ with hQ
 have hsK:=ὀ.mpr atm
 have a4d:K=å K*å K:=(ὧ ya).symm
 have h4:å K ≤ Q:=by
  have a4e:å K*å K ≤ å K*Q:=by
   rw[ὧ ya]; exact V
  exact lg a4e hsK
 have hQ0:0 ≤ Q:=by positivity
 have h5:K ≤ Q*Q:=by
  calc K=å K*å K:=a4d
   _ ≤ Q*Q:=Ď h4 h4 hsK.le hQ0
 have e2:Q*Q=ģ F a^(1-θ)*ģ F b^θ:=by
  rw[hQ]
  have ea:å (ģ F a)^(1-θ)*å (ģ F a)^(1-θ)=
    ģ F a^(1-θ):=by
   rw[ ←  Ϝ (ϒ _) (ϒ _),ὧ a4a]
  have eb:å (ģ F b)^θ*å (ģ F b)^θ=ģ F b^θ:=by
   rw[ ←  Ϝ (ϒ _) (ϒ _),ὧ a4b]
  calc _=(å (ģ F a)^(1-θ)*å (ģ F a)^(1-θ))*
        (å (ģ F b)^θ*å (ģ F b)^θ):=by ring
   _=_:=by rw[ea,eb]
 rw[ ←  e2]; exact h5
end É
namespace É
open Complex Finset MeasureTheory
open scoped Real
lemma 𝓾 (p:ℕ) (f:1 ≤ p):
  ∀ j,∑ i∈Ó j,1/((p+1+i:ℕ):ℝ)^2 ≤ 1/(p:ℝ)-1/((p+j:ℕ):ℝ):=by
 have C:(0:ℝ)<p:=by exact_mod_cast f
 intro j
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[ἱ]
  have B:(0:ℝ)<((p+j:ℕ):ℝ):=by exact_mod_cast (show 0<p+j by omega)
  have D:1/((p+1+j:ℕ):ℝ)^2 ≤ 1/((p+j:ℕ):ℝ)-1/((p+(j+1):ℕ):ℝ):=by
   have k:((p+1+j:ℕ):ℝ)=((p+j:ℕ):ℝ)+1:=by push_cast; ring
   have A:((p+(j+1):ℕ):ℝ)=((p+j:ℕ):ℝ)+1:=by push_cast; ring
   rw[k,A]
   set q:=((p+j:ℕ):ℝ)
   rw[div_sub_div _ _ B.ne' (by positivity),ħ (by positivity) (by positivity)]
   nlinarith
  linarith
lemma 𝖕 (T:Finset ℕ) (p:ℕ) (A:1 ≤ p) (z:∀ k∈T,p<k):
  ∑ k∈T,1/(k:ℝ)^2 ≤ 1/(p:ℝ):=by
 rcases T.eq_empty_or_nonempty with C | f
 ·simp[C]
 set M:=T.max' f
 have B:T ⊆ Icc (p+1) M:=λ k d ↦ 
  ē.mpr ⟨z k d,T.le_max' k d⟩
 have D:p<M:=z M (T.max'_mem f)
 calc ∑ k∈T,1/(k:ℝ)^2 ≤ ∑ k∈Icc (p+1) M,1/(k:ℝ)^2:=
       Ŷ B (λ _ _ _ ↦ by positivity)
  _ = ∑ i∈Ó (M-p),1/((p+1+i:ℕ):ℝ)^2:=by
      rw[ ←  Ὡ,ᾅ,
       show M+1-(p+1)=M-p by omega]
  _ ≤ 1/(p:ℝ)-1/((p+(M-p):ℕ):ℝ):=𝓾 p A _
  _ ≤ 1/(p:ℝ):=by
      have:(0:ℝ) ≤ 1/((p+(M-p):ℕ):ℝ):=by positivity
      linarith
lemma 𝓛 {x:ℝ} (c:0<x):Ù (-x) ≤ 1/x:=by
 rw[ὸ, ←  ώ]
 apply Ἴ c
 linarith[ϓ x]
noncomputable def ϖ (Y:ℝ) (m n:ℕ):ℝ:=
 Ù (-(Y^2*(Ñ m-Ñ n)^2/4))
lemma 𝓑 (Y:ℝ) (m n:ℕ):ϖ Y m n=ϖ Y n m:=by
 unfold ϖ; congr 2; ring
lemma ap7 (Y:ℝ) (m n:ℕ):ϖ Y m n ≤ 1:=by
 unfold ϖ; rw[ῤ]
 have:0 ≤ Y^2*(Ñ m-Ñ n)^2/4:=by positivity
 linarith
lemma axm {Y:ℝ} (M:6 ≤ Y) {m n:ℕ} (C:1 ≤ n) (J:2*n< m):
  ϖ Y m n ≤ 3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)):=by
 have A:(0:ℝ)<n:=by exact_mod_cast C
 have z:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
 have E:(2:ℝ)*n ≤ m:=by exact_mod_cast J.le
 set u:=Ñ m-Ñ n with L
 have j:u=Ñ ((m:ℝ)/n):=by rw[ἥ z.ne' A.ne']
 have D:Ñ 2 ≤ u:=by
  rw[j]; apply ĥ (by norm_num)
  rw[Ĥ A]; linarith
 have F:=ὠ
 have G:0<u:=by linarith
 have B:4 ≤ Y*u:=by nlinarith
 have N:Y^2*u^2/4>=Y*u:=by nlinarith
 have k:Ù u=(m:ℝ)/n:=by rw[j,ϛ (by positivity)]
 have H:Ù (-(2*u))=(n:ℝ)^2*(1/(m:ℝ)^2):=by
  rw[ὸ,show 2*u=u+u by ring,Į,k]
  field_simp
 have K:Ù (-((Y-2)*u)) ≤ 3/Y:=by
  refine (𝓛 (by nlinarith)).trans ?_
  rw[ħ (by nlinarith) (by linarith)]
  nlinarith
 unfold ϖ
 calc Ù (-(Y^2*u^2/4)) ≤ Ù (-(Y*u)):=Ŏ.mpr (by linarith)
  _ = Ù (-(2*u))*Ù (-((Y-2)*u)):=by
      rw[ ←  Į]; congr 1; ring
  _ ≤ (n:ℝ)^2*(1/(m:ℝ)^2)*(3/Y):=by
      rw[H]; exact î K (by positivity)
  _=_:=by ring
lemma an8 {m n:ℕ} (B:1 ≤ n) (k:n< m) (A:m ≤ 2*n):
  (((m-n:ℕ):ℝ)/(2*n)) ≤ Ñ m-Ñ n:=by
 have z:(0:ℝ)<n:=by exact_mod_cast B
 have j:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
 rw[ ←  ἥ j.ne' z.ne']
 have:=ἠ (show (0:ℝ)< m/n by positivity)
 have q:(m:ℝ) ≤ 2*n:=by exact_mod_cast A
 have e:1-((m:ℝ)/n)⁻¹=((m:ℝ)-n)/m:=by field_simp
 rw[e] at this
 have u:((m-n:ℕ):ℝ)=(m:ℝ)-n:=by rw[ὁ k.le]
 rw[u]
 refine ī ?_ this
 apply Ş (by linarith[show (n:ℝ)< m by exact_mod_cast k]) j q
lemma akf {m n:ℕ} (q:1 ≤ m) (j:m<n):
  (((n-m:ℕ):ℝ)/(2*n)) ≤ Ñ n-Ñ m:=by
 have u:(0:ℝ)< m:=by exact_mod_cast q
 have z:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
 rw[ ←  ἥ z.ne' u.ne']
 have:=ἠ (show (0:ℝ)<n/m by positivity)
 have e:1-((n:ℝ)/m)⁻¹=((n:ℝ)-m)/n:=by field_simp
 rw[e] at this
 have A:((n-m:ℕ):ℝ)=(n:ℝ)-m:=by rw[ὁ j.le]
 rw[A]
 refine ī ?_ this
 have:0 ≤ (n:ℝ)-m:=by linarith[show (m:ℝ)<n by exact_mod_cast j]
 rw[ħ (by positivity) z]
 nlinarith
lemma 𝓳 {Y:ℝ} (G:0<Y) {n k:ℕ} (E:1 ≤ n) (q:1 ≤ k) {u:ℝ}
  (B:(k:ℝ)/(2*n) ≤ |u|):
  Ù (-(Y^2*u^2/4)) ≤ 16*(n:ℝ)^2/Y^2*(1/(k:ℝ)^2):=by
 have F:(0:ℝ)<n:=by exact_mod_cast E
 have D:(0:ℝ)<k:=by exact_mod_cast q
 have C:((k:ℝ)/(2*n))^2 ≤ u^2:=by
  rw[ ←  é u]; exact Ĉ (by positivity) B 2
 set x:=Y^2*(k:ℝ)^2/(16*(n:ℝ)^2) with j
 have A:0<x:=by positivity
 have z:x ≤ Y^2*u^2/4:=by
  have e:x=Y^2*((k:ℝ)/(2*n))^2/4:=by rw[j]; field_simp; ring
  rw[e]; gcongr
 calc Ù (-(Y^2*u^2/4)) ≤ Ù (-x):=Ŏ.mpr (by linarith)
  _ ≤ 1/x:=𝓛 A
  _=_:=by rw[j]; field_simp
lemma ap8 (S:Finset ℕ) (W:∀ m∈S,1 ≤ m) {Y:ℝ} (hY:6 ≤ Y) {n:ℕ}
  (B:1 ≤ n):∑ m∈S,ϖ Y m n ≤ 3+18*n/Y:=by
 have P:0<Y:=by linarith
 have t6:(0:ℝ)<n:=by exact_mod_cast B
 set K:ℕ:=⌈4*(n:ℝ)/Y⌉₊ with hK
 have z:1 ≤ K:=Ὺ.mpr (by
  rw[hK]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
 have C:4*(n:ℝ)/Y ≤ K:=Ϡ _
 have U:(K:ℝ)<4*(n:ℝ)/Y+1:=ἳ (by positivity)
 have Z:(0:ℝ)<K:=by exact_mod_cast z
 set c:ℝ:=16*(n:ℝ)^2/Y^2 with G
 have R:∀ m∈S,ϖ Y m n ≤ 
   (if 2*n< m then 3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)) else 0)+
   (if m ≤ 2*n∧m ≤ n+K∧n ≤ m+K then 1 else 0)+
   (if m ≤ 2*n∧n+K< m then c*(1/((m-n:ℕ):ℝ)^2) else 0)+
   (if m+K<n then c*(1/((n-m:ℕ):ℝ)^2) else 0):=by
  intro m O
  have J:=W m O
  by_cases E:2*n< m
  ·rw[ô E,ã (by omega),ã (by omega),ã (by omega)]
   have:=axm hY B E
   linarith
  rw[ã E]
  by_cases Q:m ≤ 2*n∧m ≤ n+K∧n ≤ m+K
  ·rw[ô Q,ã (by omega),ã (by omega)]
   have:=ap7 Y m n; linarith
  rw[ã Q]
  by_cases h3:n+K< m
  ·rw[ô ⟨by omega,h3⟩,ã (by omega)]
   have L:=an8 (m:=m) (n:=n) B (by omega) (by omega)
   have:=𝓳 P B (show 1 ≤ m-n by omega)
    (u:=Ñ m-Ñ n) (by
     refine L.trans (ὡ _))
   unfold ϖ; rw[G]; linarith
  ·have h4:m+K<n:=by omega
   rw[ã (by omega),ô h4]
   have L:=akf (m:=m) (n:=n) J (by omega)
   have:=𝓳 P B (show 1 ≤ n-m by omega)
    (u:=Ñ m-Ñ n) (by
     rw[ὂ]; exact L.trans (ὡ _))
   unfold ϖ; rw[G]; linarith
 refine (đ R).trans ?_
 simp only[ἁ, ←  ᾛ]
 have xp:∑ m∈S.filter (λ m ↦ 2*n< m),3/Y*((n:ℝ)^2*(1/(m:ℝ)^2))
    ≤  3/Y*((n:ℝ)^2*(1/(2*n:ℕ))):=by
  rw[ ←  Ħ, ←  Ħ]
  gcongr
  exact 𝖕 _ (2*n) (by omega) (λ k q ↦ (ú.mp q).2)
 have bcr:3/Y*((n:ℝ)^2*(1/(2*n:ℕ)))=3/2*(n/Y):=by
  push_cast; field_simp
 have yh:∑ m∈S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K),(1:ℝ) ≤ 2*K+1:=by
  rw[ķ,Ł,ĝ]
  have V:S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K) ⊆ Icc (n-K) (n+K):=by
   intro m O
   simp only[ú,ē] at O ⊢
   omega
  have:=Ž V
  rw[Ὤ] at this
  have:(S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K)).card ≤ 2*K+1:=by omega
  exact_mod_cast this
 have hup:∑ m∈S.filter (λ m ↦ m ≤ 2*n∧n+K< m),c*(1/((m-n:ℕ):ℝ)^2)
    ≤  c*(1/K):=by
  rw[ ←  Ħ]
  gcongr
  rw[ ←  py (f:=λ k:ℕ ↦ 1/(k:ℝ)^2) (g:=λ m ↦ m-n) (by
   intro a H b D A
   simp only[ῂ,Ἄ] at H D
   simp only at A
   omega)]
  apply 𝖕 _ K z
  intro k q
  simp only[Ŧ,ú] at q
  obtain ⟨m,⟨_,_,h⟩,rfl⟩:=q
  omega
 have T:∑ m∈S.filter (λ m ↦ m+K<n),c*(1/((n-m:ℕ):ℝ)^2)
    ≤  c*(1/K):=by
  rw[ ←  Ħ]
  gcongr
  rw[ ←  py (f:=λ k:ℕ ↦ 1/(k:ℝ)^2) (g:=λ m ↦ n-m) (by
   intro a H b D A
   simp only[ῂ,Ἄ] at H D
   simp only at A
   omega)]
  apply 𝖕 _ K z
  intro k q
  simp only[Ŧ,ú] at q
  obtain ⟨m,⟨_,h⟩,rfl⟩:=q
  omega
 have hcK:c*(1/K) ≤ 4*(n/Y):=by
  rw[G,ᾥ,ĕ Z]
  have:4*(n:ℝ)/Y*(4*(n/Y)) ≤ K*(4*(n/Y)):=
   ą C (by positivity)
  have e:16*(n:ℝ)^2/Y^2=4*(n:ℝ)/Y*(4*(n/Y)):=by field_simp; ring
  rw[e]; linarith
 have X:2*(K:ℝ)+1 ≤ 8*(n/Y)+3:=by
  have:(K:ℝ) ≤ 4*(n/Y)+1:=by
   have e:4*(n:ℝ)/Y=4*(n/Y):=by ring
   linarith
  linarith
 have M:18*(n:ℝ)/Y=18*(n/Y):=by ring
 rw[M]
 have:0 ≤ (n:ℝ)/Y:=by positivity
 linarith
lemma art {Y:ℝ} (j:0<Y) (u:ℝ):
  ∫ t:ℝ,cexp (-(1/(Y:ℂ)^2)*(t:ℂ)^2+(-(u:ℂ)*I)*t+0)=
   ((å π*Y*Ù (-(Y^2*u^2/4)):ℝ):ℂ):=by
 have k:(-(1/(Y:ℂ)^2)).re<0:=by
  have:(1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ):=by push_cast; ring
  rw[this, ←  ofReal_neg,ð]
  have:0<1/Y^2:=by positivity
  linarith
 rw[integral_cexp_quadratic k]
 have z:(π:ℂ)/ -(-(1/(Y:ℂ)^2))=((π*Y^2:ℝ):ℂ):=by
  push_cast; field_simp
 have A:(1/2:ℂ)=((1/2:ℝ):ℂ):=by push_cast; ring
 rw[z,A, ←  𝕻 (by positivity), ←  Ἵ,
  Ὶ Ŗ.le,ϰ j.le]
 have B:(0:ℂ)-(-(u:ℂ)*I)^2/(4*-(1/(Y:ℂ)^2))=
   ((-(Y^2*u^2/4):ℝ):ℂ):=by
  push_cast
  have:(Y:ℂ)≠0:=by exact_mod_cast j.ne'
  field_simp
  rw[I_sq]; ring
 rw[B, ←  ou]
 push_cast; ring
noncomputable def ű (t:ℝ) (n:ℕ):ℂ:=cexp (-((t *Ñ n:ℝ):ℂ)*I)
lemma 𝓨 (S:Finset ℕ) (O:∀ n∈S,1 ≤ n) (b:ℕ → ℂ) {Y:ℝ}
  (hY:6 ≤ Y):
  ∫ t:ℝ,‖∑ n∈S,b n*ű t n‖^2*Ù (-(1/Y^2)*t^2) ≤ 
   å π*∑ n∈S,‖b n‖^2*(3*Y+18*n):=by
 have P:0<Y:=by linarith
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with X
 set E:ℝ → ℝ → ℂ:=λ u t ↦ 
  cexp (-(1/(Y:ℂ)^2)*(t:ℂ)^2+(-(u:ℂ)*I)*t+0) with N
 set G:ℕ → ℕ → ℝ:=λ m n ↦ å π*Y*ϖ Y m n with B
 have D:∀ u,Þ (E u):=by
  intro u
  have U:0<(1/(Y:ℂ)^2).re:=by
   have:(1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ):=by push_cast; ring
   rw[this,ð]; positivity
  exact integrable_cexp_quadratic U _ _
 have K:∀ m n:ℕ,∫ t,E (Ñ m-Ñ n) t=(G m n:ℂ):=by
  intro m n
  simp only[N,B,ϖ]
  rw[art P]
 have Q:∀ t:ℝ,((‖∑ n∈S,b n*ű t n‖^2*w t:ℝ):ℂ)=
   ∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*E (Ñ m-Ñ n) t:=by
  intro t
  have e0:((‖∑ n∈S,b n*ű t n‖^2*w t:ℝ):ℂ)=
    (∑ n∈S,b n*ű t n)*(Ø ℂ) (∑ n∈S,b n*ű t n)*(w t:ℂ):=by
   rw[ῦ]; push_cast; ring
  rw[e0,Ἔ,ὕ,Ἱ]
  refine û rfl (λ m _ ↦ ?_)
  rw[Ἱ]
  refine û rfl (λ n _ ↦ ?_)
  simp only[N,X,ű,ὶ]
  rw[ ←  m2]
  have J:(Ø ℂ) (-((t *Ñ n:ℝ):ℂ)*I)=((t *Ñ n:ℝ):ℂ)*I:=by
   rw[ὶ,map_neg,lr,n1]; ring
  rw[J,ou]
  have L:b m*cexp (-((t *Ñ m:ℝ):ℂ)*I)*
    ((Ø ℂ) (b n)*cexp (((t *Ñ n:ℝ):ℂ)*I))*
    cexp ((-(1/Y^2)*t^2:ℝ):ℂ)=
    b m*(Ø ℂ) (b n)*(cexp (-((t *Ñ m:ℝ):ℂ)*I)*
     cexp (((t *Ñ n:ℝ):ℂ)*I)*cexp ((-(1/Y^2)*t^2:ℝ):ℂ)):=by ring
  rw[L, ←  ῐ, ←  ῐ]
  congr 2
  push_cast; ring
 have z:∫ t:ℝ,‖∑ n∈S,b n*ű t n‖^2*w t=
   (∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ)).re:=by
  have H:=(sn (μ:=Ė)
   (f:=λ t ↦ ‖∑ n∈S,b n*ű t n‖^2*w t))
  rw[integral_congr_ae (Ż Q)] at H
  rw[integral_finsetSum _ (λ m _ ↦ integrable_finsetSum _
   (λ n _ ↦ (D _).const_mul _))] at H
  have h2:∀ m∈S,∫ t,∑ n∈S,b m*(Ø ℂ) (b n)*E (Ñ m-Ñ n) t=
    ∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ):=by
   intro m _
   rw[integral_finsetSum _ (λ n _ ↦ (D _).const_mul _)]
   refine û rfl (λ n _ ↦ ?_)
   rw[ù,K]
  rw[û rfl h2] at H
  rw[H,o8]
 rw[z]
 have k:∀ m n,0 ≤ G m n:=λ m n ↦ by simp only[B,ϖ]; positivity
 have j:(∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ)).re ≤ 
   ∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n:=by
  refine (ot _).trans ?_
  refine (ŀ _ _).trans (đ (λ m _ ↦ ?_))
  refine (ŀ _ _).trans (đ (λ n _ ↦ ?_))
  rw[ĉ,ĉ,Ἂ,Ĺ,Ě,
   ġ (k m n)]
  apply ą _ (k m n)
  nlinarith[ĩ (‖b m‖-‖b n‖)]
 have V:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=
   ∑ m∈S,‖b m‖^2*∑ n∈S,G n m:=by
  have J:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=
    (∑ m∈S,∑ n∈S,‖b m‖^2*G m n)/2+(∑ m∈S,∑ n∈S,‖b n‖^2*G m n)/2:=by
   rw[ϸ,ϸ, ←  ἁ]
   refine û rfl (λ m _ ↦ ?_)
   rw[ϸ,ϸ, ←  ἁ]
   refine û rfl (λ n _ ↦ by ring)
  have L:∑ m∈S,∑ n∈S,‖b n‖^2*G m n=∑ m∈S,∑ n∈S,‖b m‖^2*G m n:=by
   rw[ϱ]
   refine û rfl (λ m _ ↦ û rfl (λ n _ ↦ ?_))
   simp only[B]; rw[𝓑]
  rw[J,L]
  have T:∀ m∈S,∑ n∈S,‖b m‖^2*G m n=‖b m‖^2*∑ n∈S,G n m:=by
   intro m _
   rw[Ħ]
   refine û rfl (λ n _ ↦ ?_)
   simp only[B]; rw[𝓑]
  rw[û rfl T]; ring
 rw[V] at j
 refine j.trans ?_
 rw[Ħ]
 refine đ (λ m hm ↦ ?_)
 have Z:∑ n∈S,G n m ≤ å π*(3*Y+18*m):=by
  simp only[B]
  rw[ ←  Ħ]
  have:=ap8 S O hY (O m hm)
  calc å π*Y*∑ n∈S,ϖ Y n m ≤ å π*Y*(3+18*m/Y):=by
        gcongr
   _=å π*(3*Y+18*m):=by field_simp
 calc ‖b m‖^2*∑ n∈S,G n m ≤ ‖b m‖^2*(å π*(3*Y+18*m)):=
       î Z (by positivity)
  _=_:=by ring
end É
namespace É
open Complex Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
abbrev ad4:=@Å.ux
lemma ῲ {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ x∈Icc 1 Z,(x:ℝ)^(-σ) ≤ 1+1/(σ-1):=by
 have h:=ad4 (a:=σ-1) (by linarith) (Z+1)
 rw[show -(1+(σ-1))=-σ by ring] at h
 refine ī ?_ h
 apply Ŷ
 ·intro x j; simp only[ē,ŏ] at j ⊢; omega
 ·intro _ _ _; positivity
lemma ahx {n Z:ℕ} (hn:1 ≤ n) (j:n ≤ Z):
  n.divisors.card^2 ≤ (((Icc 1 Z ×ˢ Icc 1 Z) ×ˢ (Icc 1 Z ×ˢ Icc 1 Z)).filter
   (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)=n)).card:=by
 rw[sq, ←  ᾫ]
 have t6:n≠0:=by omega
 apply Ἕ (λ p ↦ ((į p.1 p.2,p.1/į p.1 p.2),
  (p.2/į p.1 p.2,n/Ἃ p.1 p.2)))
 ·intro p M
  simp only[Finset.coe_product,Set.mem_prod,ŉ,𝔷] at M
  obtain ⟨⟨H,-⟩,⟨hv,-⟩⟩:=M
  set u:=p.1; set v:=p.2
  have E:0<u:=𝔰 H (by omega)
  have C:0<v:=𝔰 hv (by omega)
  have k:0<į u v:=Nat.gcd_pos_of_pos_left _ E
  have z:į u v∣u:=pv u v
  have D:į u v∣v:= o4 u v
  have W:Ἃ u v∣n:=Nat.lcm_dvd H hv
  have K:0< Ἃ u v:=Nat.lcm_pos E C
  have B:u ≤ n:=ἵ (by omega) H
  have R:v ≤ n:=ἵ (by omega) hv
  have Q:Ἃ u v ≤ n:=ἵ (by omega) W
  have L:1 ≤ u/į u v:=(𝖊 k).mpr (ἵ E z)
  have U:1 ≤ v/į u v:=(𝖊 k).mpr (ἵ C D)
  have h3:1 ≤ n/Ἃ u v:=(𝖊 K).mpr Q
  have h4:u/į u v ≤ Z:=(Ὴ _ _).trans (B.trans j)
  have h5:v/į u v ≤ Z:=(Ὴ _ _).trans (R.trans j)
  have Y:n/Ἃ u v ≤ Z:=(Ὴ _ _).trans j
  have X:į u v ≤ Z:=(ἵ E z).trans (B.trans j)
  simp only[ῂ,Ň,ē,Ἄ]
  refine ⟨⟨⟨⟨k,X⟩,L,h4⟩,⟨U,h5⟩,h3,Y⟩, ?_⟩
  have J:u*(v/į u v)=Ἃ u v:=by
   rw[Ἃ,Nat.mul_div_assoc _ D]
  calc į u v*(u/į u v)*(v/į u v*(n/Ἃ u v))
    = (į u v*(u/į u v))*(v/į u v)*(n/Ἃ u v):=by ring
   _=Ἃ u v*(n/Ἃ u v):=by rw[ή z,J]
   _=n:=ή W
 ·intro p M q hq A
  simp only[ὰ] at A
  obtain ⟨⟨V,L⟩,U,-⟩:=A
  have G:p.1=į p.1 p.2*(p.1/į p.1 p.2):=
   (ή (pv _ _)).symm
  have O:p.2=į p.1 p.2*(p.2/į p.1 p.2):=
   (ή (o4 _ _)).symm
  have T:q.1=į q.1 q.2*(q.1/į q.1 q.2):=
   (ή (pv _ _)).symm
  have P:q.2=į q.1 q.2*(q.2/į q.1 q.2):=
   (ή (o4 _ _)).symm
  apply 𝕺
  ·calc p.1=į p.1 p.2*(p.1/į p.1 p.2):=G
    _=į q.1 q.2*(q.1/į q.1 q.2):=by rw[L,V]
    _=q.1:=T.symm
  ·calc p.2=į p.1 p.2*(p.2/į p.1 p.2):=O
    _=į q.1 q.2*(q.2/į q.1 q.2):=by rw[U,V]
    _=q.2:=P.symm
lemma Ů {n Z:ℕ} (z:1 ≤ n) (u:n ≤ Z):
  n.divisors.card ≤ ((Icc 1 Z ×ˢ Icc 1 Z).filter (λ q ↦ q.1*q.2=n)).card:=by
 apply Ἕ (λ x ↦ (x,n/x))
 ·intro x j
  simp only[ŉ,𝔷] at j
  obtain ⟨j,-⟩:=j
  have w:0<x:=𝔰 j (by omega)
  have k:x ≤ n:=ἵ (by omega) j
  simp only[ῂ,Ň,ē,Ἄ]
  refine ⟨⟨⟨by omega,by omega⟩,(𝖊 w).mpr k,
   (Ὴ _ _).trans u⟩,ή j⟩
 ·intro x _ y _ h
  simp only[ὰ] at h
  exact h.1
lemma 𝔃 {α:Type*} [DecidableEq α] (B:Finset α) (j:α → ℕ) (Z:ℕ)
  (z:∀ q∈B,1 ≤ j q) (f:ℕ → ℝ) (G:∀ n,0 ≤ f n):
  ∑ n∈Icc 1 Z,((B.filter (λ q ↦ j q=n)).card:ℝ)*f n ≤ ∑ q∈B,f (j q):=by
 have C:∑ n∈Icc 1 Z,((B.filter (λ q ↦ j q=n)).card:ℝ)*f n=
   ∑ q∈B.filter (λ q ↦ j q ≤ Z),f (j q):=by
  rw[ ←  ὢ (g:=j) (t:=Icc 1 Z) (by
   intro q k
   simp only[ú] at k
   exact ē.mpr ⟨z q k.1,k.2⟩)]
  refine û rfl (λ n A ↦ ?_)
  rw[ē] at A
  rw[û rfl (λ q k ↦ by rw[(ú.mp k).2]),
   ķ,Ł,ny]
  congr 2
  congr 1
  apply Finset.filter_congr
  intro q _
  constructor
  ·intro h; exact ⟨by omega,h⟩
  ·intro h; exact h.2
 rw[C]
 exact Ŷ (r7 _ _)
  (λ _ _ _ ↦ G _)
lemma ai1 {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ n∈Icc 1 Z,(n.divisors.card:ℝ)^2*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^4:=by
 set A:=Icc 1 Z
 set B:=(A ×ˢ A) ×ˢ (A ×ˢ A)
 set f:ℕ → ℝ:=λ x ↦ (x:ℝ)^(-σ) with H
 have j:∀ n,0 ≤ f n:=λ n ↦ by positivity
 have J:∑ n∈A,(n.divisors.card:ℝ)^2*f n ≤ 
   ∑ n∈A,((B.filter (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)=n)).card:ℝ)*f n:=by
  refine đ (λ n C ↦ ?_)
  rw[ē] at C
  apply ą _ (j n)
  exact_mod_cast ahx C.1 C.2
 have G:=𝔃 B (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)) Z (by
  intro q k
  simp only[B,A,Ň,ē] at k
  have:=ἴ (ἴ k.1.1.1 k.1.2.1) (ἴ k.2.1.1 k.2.2.1)
  simpa using this) f j
 have K:∑ q∈B,f (q.1.1*q.1.2*(q.2.1*q.2.2))=(∑ x∈A,f x)^4:=by
  have e:∀ a b c d:ℕ,f (a*b*(c*d))=f a*f b*(f c*f d):=by
   intro a b c d
   simp only[H]; push_cast
   rw[Ϝ (by positivity) (by positivity),Ϝ (by positivity)
    (by positivity),Ϝ (by positivity) (by positivity)]
  simp_rw[e]
  have E:∑ x∈A ×ˢ A,f x.1*f x.2=(∑ a∈A,f a)^2:=by
   rw[ἦ,sq,ὕ]
  rw[ἦ]
  have z:∑ x∈A ×ˢ A,∑ y∈A ×ˢ A,f x.1*f x.2*(f y.1*f y.2)=
    (∑ x∈A ×ˢ A,f x.1*f x.2)*(∑ y∈A ×ˢ A,f y.1*f y.2):=
   (ὕ _ _ _ _).symm
  rw[z,E]; ring
 have D:∑ x∈A,f x ≤ 1+1/(σ-1):=ῲ hσ Z
 have F:(∑ x∈A,f x)^4 ≤ (1+1/(σ-1))^4:=
  Ĉ (ŧ (λ x _ ↦ j x)) D 4
 calc _=∑ n∈A,(n.divisors.card:ℝ)^2*f n:=rfl
  _ ≤ _:=J.trans (G.trans (ϐ K |>.trans F))
lemma an9 {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ n∈Icc 1 Z,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^2:=by
 set A:=Icc 1 Z
 set B:=A ×ˢ A
 set f:ℕ → ℝ:=λ x ↦ (x:ℝ)^(-σ) with F
 have j:∀ n,0 ≤ f n:=λ n ↦ by positivity
 have G:∑ n∈A,(n.divisors.card:ℝ)*f n ≤ 
   ∑ n∈A,((B.filter (λ q ↦ q.1*q.2=n)).card:ℝ)*f n:=by
  refine đ (λ n z ↦ ?_)
  rw[ē] at z
  apply ą _ (j n)
  exact_mod_cast Ů z.1 z.2
 have E:=𝔃 B (λ q ↦ q.1*q.2) Z (by
  intro q k
  simp only[B,A,Ň,ē] at k
  have:=ἴ k.1.1 k.2.1
  simpa using this) f j
 have H:∑ q∈B,f (q.1*q.2)=(∑ x∈A,f x)^2:=by
  have e:∀ a b:ℕ,f (a*b)=f a*f b:=by
   intro a b; simp only[F]; push_cast
   rw[Ϝ (by positivity) (by positivity)]
  simp_rw[e]
  rw[ἦ,sq,ὕ]
 have C:∑ x∈A,f x ≤ 1+1/(σ-1):=ῲ hσ Z
 have D:(∑ x∈A,f x)^2 ≤ (1+1/(σ-1))^2:=
  Ĉ (ŧ (λ x _ ↦ j x)) C 2
 calc _=∑ n∈A,(n.divisors.card:ℝ)*f n:=rfl
  _ ≤ _:=G.trans (E.trans (ϐ H |>.trans D))
noncomputable def Ź (X n:ℕ):ℝ:=
 (∑ d∈(Icc 1 X).filter (·∣n),((μ d:ℤ):ℝ))-if n=1 then 1 else 0
noncomputable def ł (X:ℕ) (s:ℂ):ℂ:=∑ d∈Icc 1 X,((μ d:ℤ):ℂ)/(d:ℂ)^s
lemma acj (n:ℕ) (_:1 ≤ n):
  ∑ d∈n.divisors,((μ d:ℤ):ℝ)=if n=1 then 1 else 0:=by
 have h:=ĸ (λ f:ArithmeticFunction ℤ ↦ f n) moebius_mul_coe_zeta
 simp only[coe_mul_zeta_apply,one_apply] at h
 have:((∑ d∈n.divisors,μ d:ℤ):ℝ)=((if n=1 then 1 else 0:ℤ):ℝ):=by rw[h]
 push_cast at this
 rw[this]
lemma Ġ {X n:ℕ} (_:1 ≤ n) (j:n ≤ X):
  (Icc 1 X).filter (·∣n)=n.divisors:=by
 ext d
 simp only[ú,ē,𝔷]
 constructor
 ·rintro ⟨-,h⟩; exact ⟨h,by omega⟩
 ·rintro ⟨h,-⟩
  have k:0<d:=𝔰 h (by omega)
  exact ⟨⟨k,(ἵ (by omega) h).trans j⟩,h⟩
lemma ᾔ {X n:ℕ} (p:1 ≤ n) (k:n ≤ X):Ź X n=0:=by
 unfold Ź
 rw[Ġ p k,acj n p]; ring
lemma ᾓ {X n:ℕ} (B:1 ≤ X) (q:1 ≤ n):|Ź X n| ≤ n.divisors.card:=by
 by_cases A:n=1
 ·rw[ᾔ q (by omega)]; simp
 unfold Ź
 rw[ã A,Ϻ]
 refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
 have z:(Icc 1 X).filter (·∣n) ⊆ n.divisors:=by
  intro d k
  simp only[ú,ē,𝔷] at k ⊢
  exact ⟨k.2,by omega⟩
 calc ∑ d∈(Icc 1 X).filter (·∣n),|((μ d:ℤ):ℝ)| ≤ ∑ d∈(Icc 1 X).filter (·∣n),1:=
       đ (λ d _ ↦ by exact_mod_cast abs_moebius_le_one)
  _=((Icc 1 X).filter (·∣n)).card:=by simp
  _ ≤ n.divisors.card:=by exact_mod_cast Ž z
lemma 𝓷 {s:ℂ} (D:1<s.re) (X:ℕ):
  Î s*ł X s-1=∑' n:ℕ,(Ź X n:ℂ)/(n:ℂ)^s:=by
 have K:s≠0:=by intro h; rw[h] at D; simp at D; linarith
 have hsum:ä (λ m:ℕ ↦ 1/(m:ℂ)^s):=j7.mpr D
 rw[zeta_eq_tsum_one_div_nat_cpow D,ł,Ħ]
 have G:∀ d∈Icc 1 X,(∑' m:ℕ,1/(m:ℂ)^s)*(((μ d:ℤ):ℂ)/(d:ℂ)^s)=
   ∑' n:ℕ,(if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=by
  intro d G
  rw[ē] at G
  have J:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
  rw[ ←  tsum_mul_right]
  have hinj:𝔤 (λ m:ℕ ↦ d*m):=λ a b h ↦ by
   simpa [show d≠0 by omega] using h
  rw[ ←  hinj.tsum_eq (f:=λ n:ℕ ↦ if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0)]
  ·refine tsum_congr (λ m ↦ ?_)
   simp only[dvd_mul_right,if_true]
   push_cast
   rw[Complex.natCast_mul_natCast_cpow]
   field_simp
  ·intro n A
   simp only[nv,ne_eq,ite_eq_right_iff,Classical.not_imp] at A
   obtain ⟨k,rfl⟩:=A.1
   exact ⟨k,rfl⟩
 rw[û rfl G]
 have B:∀ d∈Icc 1 X,ä (λ n:ℕ ↦ 
   if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=by
  intro d _
  refine q0 (g:=λ n:ℕ ↦ ‖1/(n:ℂ)^s‖) hsum.norm (λ n ↦ ?_)
  split_ifs
  ·rw[ᾮ,ĉ]
   have:‖((μ d:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast abs_moebius_le_one
   calc _ ≤ 1*‖1/(n:ℂ)^s‖:=by gcongr
    _=_:=Œ _
  ·simp
 rw[ ←  Summable.tsum_finsetSum B]
 have H:(1:ℂ)=∑' n:ℕ,(if n=1 then (1:ℂ) else 0)/(n:ℂ)^s:=by
  rw[tsum_eq_single 1 (λ n A ↦ by simp[A])]; simp
 have E:ä (λ n:ℕ ↦ (if n=1 then (1:ℂ) else 0)/(n:ℂ)^s):=
  (hasSum_single 1 (λ n A ↦ by simp[A])).summable
 rw[H, ←  (summable_sum B).tsum_sub E]
 refine tsum_congr (λ n ↦ ?_)
 unfold Ź
 push_cast
 rw[sub_div,ϸ]
 congr 1
 ·rw[ᾛ]
 ·split_ifs <;> simp
end É
namespace É
open Complex Finset Metric MeasureTheory MeromorphicOn
open scoped Real
abbrev aco:=𝓾
abbrev ahy:=𝖕
noncomputable def ć (X:ℕ) (s:ℂ):ℂ:=Î s*ł X s-1
noncomputable def ñ (X:ℕ) (s:ℂ):ℂ:=1-ć X s^2
lemma 𝖌 (X:ℕ):ç ℂ (ł X):=by
 intro s
 unfold ł
 apply mj
 intro d A
 rw[ē] at A
 have k:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
 have q:(d:ℂ)^s≠0:=by
  rw[ΐ k]; exact Complex.exp_ne_zero _
 exact (nm _).div (ū.const_cpow (Or.inl k)) q
lemma xt (X:ℕ) {U:Set ℂ} (q:(1:ℂ)∉U):õ ℂ (ñ X) U:=by
 have g:IsOpen ({1}ᶜ:Set ℂ):=ᾁ
 have hd:à ℂ (ñ X) ({1}ᶜ:Set ℂ):=by
  intro s j
  have A:s≠1:=j
  apply ὼ
  unfold ñ ć
  exact (nm _).sub
   ((((𝔩 A).mul (𝖌 X s)).sub_const 1).pow 2)
 exact (hd.analyticOnNhd g).mono (λ z k ↦ by
  intro h; exact q (h ▸ k))
lemma a0n (X:ℕ) (s:ℂ):
  ñ X s=Î s*(ł X s*(2-Î s*ł X s)):=by
 unfold ñ ć; ring
lemma aoa {c:ℂ} {r R:ℝ} {g:ℂ → ℂ} (B:0<r) (K:r<R)
  (Q:õ ℂ g (Ò c R)) (D:g c≠0):
  (∑ᶠ u,(ş g (Ò c r) u:ℝ))*Ñ (R/r) ≤ 
   ῖ (λ z ↦ Ñ ‖g z‖) c R-Ñ ‖g c‖:=by
 have G:0<R:=B.trans K
 have j:0< |r|:=by rw[Ċ B]; exact B
 have C:|r|< |R|:=by rw[Ċ B,Ċ G]; exact K
 have agp:õ ℂ g (Ò c |R|):=by rw[Ċ G]; exact Q
 have L:=agp.circleAverage_log_norm G.ne' D
 have U:(𝔯 (λ u ↦ (ş g (Ò c r) u:ℝ))).Finite:=by
  apply ((ş g (Ò c r)).finiteSupport (Ü _ _)).subset
  intro u J
  simp only[nv,ne_eq,Int.cast_eq_zero] at J ⊢
  exact J
 rw[finsum_mul]
 have T:∑ᶠ u,(ş g (Ò c r) u:ℝ)*Ñ (R/r) ≤ 
   ∑ᶠ u,((ş g (Ò c |R|)) u)*Ñ (R*‖c-u‖⁻¹):=by
  rw[ ←  Ċ B]
  refine finsum_le_finsum' ?_ ?_ λ u ↦ ?_
  ·exact (ş g (Ò c |r|)).finiteSupport (Ü ..) |>.subset
    λ _ _ ↦ (by simp_all)
  ·exact (ş g (Ò c |R|)).finiteSupport (Ü ..) |>.subset
    λ _ _ ↦ (by simp_all)
  ·by_cases H:u∈Ò c |R|
   ·by_cases E:u∈Ò c |r|
    ·simp only[(agp.mono (í C.le)),E,
      AnalyticOnNhd.divisor_apply,agp,H]
     by_cases! h3:u=c
     ·rw[h3,(agp c (by simp)).analyticOrderAt_eq_zero.mpr D]
      simp
     simp +singlePass only[ ←  Real.log_abs]
     gcongr 2
     ·simp
     ·have:‖c-u‖≠0:=by simpa [ῃ] using h3.symm
      simpa [field,abs_div,j.trans C,dist_eq_norm'] using E
    ·simp only[E,not_false_eq_true,Function.locallyFinsuppWithin.apply_eq_zero_of_notMem,
      Int.cast_zero,þ]
     refine Ģ (mod_cast (AnalyticOnNhd.divisor_nonneg agp) u) ?_
     apply Real.log_abs _ ▸ ĵ
     simp only[á,dist_eq_norm',not_le] at H E
     have:‖c-u‖≠0:=(j.trans E).ne'
     simpa [field]
   ·have:u∉Ò c |r|:=by
     simp_all
     linarith
    simp[H,this]
 linarith
lemma afk (X:ℕ) {c:ℂ} {r R:ℝ} (J:r ≤ R)
  (h1:(1:ℂ)∉Ò c R) (hhc:ñ X c≠0):
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ u,(ş (ñ X) (Ò c r) u:ℝ):=by
 set B:=Ò c r with hB
 have h1B:(1:ℂ)∉B:=λ h ↦ h1 (í J h)
 have uq:{ρ:ℂ | Î ρ=0∧ρ∈B}.Finite:=by
  apply ((Ü c r).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,K⟩; exact ⟨K,h0⟩
 have hA:õ ℂ (ñ X) (Ò c R):=xt X h1
 have G:õ ℂ (ñ X) B:=hA.mono (í J)
 have Y:(𝔯 (λ u ↦ (ş (ñ X) B u:ℝ))).Finite:=by
  apply ((ş (ñ X) B).finiteSupport (Ü _ _)).subset
  intro u L
  simp only[nv,ne_eq,Int.cast_eq_zero] at L ⊢
  exact L
 rw[Ϛ _ uq]
 rw[k7 _ (s:=uq.toFinset ∪ Y.toFinset) (by
  intro u L; simp only[Finset.coe_union,rf]; exact Or.inr L)]
 have U:∀ u,0 ≤ (ş (ñ X) B u:ℝ):=λ u ↦ by
  exact_mod_cast (AnalyticOnNhd.divisor_nonneg G) u
 refine ī ?_ (Ŷ q5
  (λ u _ _ ↦ U u))
 refine đ (λ ρ K ↦ ?_)
 rw[Ğ] at K
 obtain ⟨zt,D⟩:=K
 have yd:ρ≠1:=λ h ↦ h1B (h ▸ D)
 rw[AnalyticOnNhd.divisor_apply G D]
 have axq:AnalyticAt ℂ Î ρ:=s5 ρ yd
 have hMA:AnalyticAt ℂ (ł X) ρ:=(𝖌 X).analyticAt ρ
 have hqA:AnalyticAt ℂ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ:=
  hMA.mul (analyticAt_const.sub (axq.mul hMA))
 have V:ñ X=Î*(λ s ↦ ł X s*(2-Î s*ł X s)):=
  funext (a0n X)
 have Q:Õ (ñ X) ρ=Õ Î ρ+
   Õ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ:=by
  rw[V]; exact o0 axq hqA
 have H:0 ≤ r:=by
  have:=mem_closedBall.mp D; exact dist_nonneg.trans this
 have j:Õ (ñ X) ρ≠⊤:=by
  apply hA.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
   (ę (H.trans J)) (í J D)
  rw[(hA c (ę (H.trans J))).analyticOrderAt_eq_zero.mpr hhc]
  simp
 unfold Ï
 rw[Q] at j ⊢
 generalize Õ Î ρ=a at j ⊢
 generalize Õ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ=b at j ⊢
 induction a using 𝖀 with
 | top=>simp at j
 | coe m=>
  induction b using 𝖀 with
  | top=>simp at j
  | coe k=>
   rw[ ←  ENat.natCast_add,ENat.toNat_natCast]
   simp only[ENat.map_natCast,WithTop.untop₀_coe]
   push_cast
   have:(0:ℝ) ≤ k:=by positivity
   linarith
lemma aob {X:ℕ} (D:1 ≤ X) {s:ℂ} (B:3 ≤ s.re):‖ć X s‖ ≤ 1/(X:ℝ):=by
 have K:1<s.re:=by linarith
 have J:s≠0:=by intro h; rw[h] at B; simp at B; linarith
 unfold ć
 rw[𝓷 K X]
 set g:ℕ → ℝ:=λ n ↦ if X<n then 1/(n:ℝ)^2 else 0 with C
 have q:∀ n:ℕ,‖(Ź X n:ℂ)/(n:ℂ)^s‖ ≤ g n:=by
  intro n
  simp only[C]
  split_ifs with h
  ·have A:1 ≤ n:=by omega
   have E:(0:ℝ)<n:=by exact_mod_cast A
   rw[ź,ó (by omega),Ĺ,Ě]
   have O:=ᾓ D A
   have P:(n.divisors.card:ℝ) ≤ n:=by exact_mod_cast Nat.card_divisors_le_self n
   have z:(n:ℝ)^(3:ℝ) ≤ (n:ℝ)^s.re:=
    ĺ (by exact_mod_cast A) B
   have H:(n:ℝ)^(3:ℝ)=(n:ℝ)^3:=by norm_cast
   rw[ħ (by positivity) (by positivity)]
   rw[H] at z
   nlinarith[Ķ E 2,Ķ E 3]
  ·rcases ό n with L | M
   ·subst L; simp[o7 J]
   ·rw[ᾔ M (by omega)]; simp
 have aoc:ä g:=by
  refine ὖ (λ n ↦ by simp only[C]; split_ifs <;> positivity)
   (λ n ↦ ?_) (Real.summable_one_div_nat_pow.mpr (by norm_num:1<2))
  simp only[C]; split_ifs
  ·exact ì
  ·positivity
 have hsum:ä (λ n:ℕ ↦ ‖(Ź X n:ℂ)/(n:ℂ)^s‖):=
  ὖ (λ _ ↦ ċ _) q aoc
 refine (ᾡ hsum).trans ((hsum.tsum_le_tsum q aoc).trans ?_)
 refine aoc.tsum_le_of_sum_le (λ F ↦ ?_)
 rw[ ←  ᾛ]
 exact ahy _ X D (λ k G ↦ (ú.mp G).2)
lemma 𝓦 (X:ℕ) {U:Set ℂ} (j:(1:ℂ)∉U):è (ć X) U:=by
 intro z g
 have k:z≠1:=λ h ↦ j (h ▸ g)
 unfold ć
 exact (((𝔩 k).continuousAt.mul
  (𝖌 X z).continuousAt).sub continuousAt_const).continuousWithinAt
lemma akh {X:ℕ} (T:2 ≤ X) {c:ℂ} {r R:ℝ} (K:0<r) (N:r<R)
  (L:(1:ℂ)∉Ò c R) (hc:3 ≤ c.re):
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},
      (Ï Î ρ:ℝ))*Ñ (R/r) ≤ 
   ῖ (λ z ↦ Ñ (1+‖ć X z‖^2)) c R+2/(X:ℝ)^2:=by
 have H:0<R:=K.trans N
 have hX0:(2:ℝ) ≤ X:=by exact_mod_cast T
 have P:=aob (by omega:1 ≤ X) hc
 have hx:‖ć X c‖^2 ≤ 1/(X:ℝ)^2:=by
  rw[ώ, ←  inv_pow, ←  ώ]; exact Ĉ (ċ _) P 2
 have hx4:1/(X:ℝ)^2 ≤ 1/4:=by
  rw[ħ (by positivity) (by norm_num)]; nlinarith
 have F:1-‖ć X c‖^2 ≤ ‖ñ X c‖:=by
  unfold ñ
  have:=qs (1:ℂ) (ć X c^2)
  rw[Č,ἲ] at this; linarith
 have E:ñ X c≠0:=by
  intro h; rw[h,Ἇ] at F; linarith
 have S:0 ≤ Ñ (R/r):=ĵ (by rw[Ĥ K]; linarith)
 have hZ:=afk X N.le L E
 have W:=aoa K N (xt X L) E
 have D:(1:ℂ)∉sphere c |R|:=by
  rw[Ċ H]; exact λ h ↦ L (sphere_subset_closedBall h)
 have u6:ῖ (λ z ↦ Ñ ‖ñ X z‖) c R ≤ 
   ῖ (λ z ↦ Ñ (1+‖ć X z‖^2)) c R:=by
  apply Real.circleAverage_mono
  ·apply MeromorphicOn.circleIntegrable_log_norm
   intro z V
   exact (xt X D z V).meromorphicAt
  ·apply ContinuousOn.circleIntegrable H.le
   have hc':=𝓦 X (U:=sphere c R)
    (by rw[Ċ H] at D; exact D)
   exact p3 (Ἢ.add (hc'.norm.pow 2))
    (λ z _ ↦ by positivity)
  ·intro z _
   by_cases Q:ñ X z=0
   ·rw[Q,Ἇ,Real.log_zero]; exact ĵ (by nlinarith[ċ (ć X z)])
   ·apply ĥ (Ἧ.mpr Q)
    unfold ñ
    refine (Ũ _ _).trans ?_
    rw[Č,ἲ]
 have bd8:-Ñ ‖ñ X c‖ ≤ 2/(X:ℝ)^2:=by
  set x:=‖ć X c‖^2 with Y
  have tp:0 ≤ x:=by positivity
  have G:0<1-x:=by linarith
  have h2:Ñ (1-x) ≤ Ñ ‖ñ X c‖:=ĥ G F
  have h3:=ἠ G
  have h4:-(2*x) ≤ 1-(1-x)⁻¹:=by
   rw[show 1-(1-x)⁻¹=-x/(1-x) by field_simp; ring]
   rw[Ĥ G]; nlinarith
  have:x ≤ 1/(X:ℝ)^2:=hx
  have e:2/(X:ℝ)^2=2*(1/(X:ℝ)^2):=by ring
  linarith
 calc (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},
       (Ï Î ρ:ℝ))*Ñ (R/r)
    ≤  (∑ᶠ u,(ş (ñ X) (Ò c r) u:ℝ))*Ñ (R/r):=
       ą hZ S
  _ ≤ _:=W
  _ ≤ _:=by linarith
lemma 𝓭 (c:ℂ) (R θ:ℝ):(ü c R θ).im=c.im+R*ľ θ:=by
 simp[ü,Complex.exp_ofReal_mul_I_im]
lemma akj (c:ℂ) (R θ:ℝ):(ü c R θ).re=c.re+R*Ő θ:=by
 simp[ü,Complex.exp_ofReal_mul_I_re]
lemma agr {a1 a2 γ η:ℝ} (hη:0 ≤ η) (D:a1 ≤ γ-η) (C:γ+η ≤ a2):
  2*η ≤ ∫ x in a1..a2,(if |γ-x| ≤ η then (1:ℝ) else 0):=by
 have e:(λ x:ℝ ↦ if |γ-x| ≤ η then (1:ℝ) else 0)=
   Ύ (ż (γ-η) (γ+η)) (λ _ ↦ (1:ℝ)):=by
  funext x
  simp only[Ύ,Set.mem_Icc]
  congr 1
  apply propext
  rw[ö]; constructor <;> intro h <;> constructor <;> linarith[h.1,h.2]
 rw[e,ᾟ (by linarith),
  MeasureTheory.integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
  o5,ύ,ĝ]
 have B:Ἁ (γ-η) (γ+η) ⊆ ż (γ-η) (γ+η) ∩ Ἁ a1 a2:=by
  intro x k; exact ⟨⟨k.1.le,k.2⟩,⟨by linarith[k.1],by linarith[k.2]⟩⟩
 have z:=measure_mono (μ:=Ė) B
 rw[Real.volume_Ioc] at z
 have A:Ė (ż (γ-η) (γ+η) ∩ Ἁ a1 a2)≠⊤:=
  ne_top_of_le_ne_top (by rw[Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
   (measure_mono Set.inter_subset_left)
 have:=(ENNReal.ofReal_le_iff_le_toReal A).mp z
 rw[Measure.real]
 linarith
lemma afl {X:ℕ} (hX:2 ≤ X) {σ η r R a1 a2 Q:ℝ} (hη:0<η) (hr:0<r)
  (ze:r<R) (W:a1 ≤ a2) (N:∀ B∈ż a1 a2,R+2 ≤ |B|)
  (a4j:∀ B∈ż a1 a2,∀ ρ:ℂ,Î ρ=0 → σ ≤ ρ.re → 0<ρ.re → 
   |ρ.im-B| ≤ η → ρ∈Ò (3+B*I) r)
  (hQ:∀ θ:ℝ,∫ B in a1..a2,
   Ñ (1+‖ć X (ü (3+B*I) R θ)‖^2) ≤ Q):
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η},
      (Ï Î ρ:ℝ))*(2*η)*Ñ (R/r) ≤ 
   Q+(a2-a1)*(2/(X:ℝ)^2):=by
 have hR:0<R:=hr.trans ze
 have Y:0<Ñ (R/r):=ϑ (by rw[Ά hr]; linarith)
 set Z:={ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η}
 have uq:Z.Finite:=by
  apply ((Ü (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,-,tu,adr,ahn⟩
  refine ⟨?_,h0⟩
  rw[á,Ί]
  have h1:ρ.re<1:=by
   by_contra h'; exact ὅ (not_lt.mp h') h0
  have:=Ἣ ρ
  rw[Ċ tu] at this
  have h2:|ρ.im| ≤ |a1|+|a2|:=by
   rw[ö]
   constructor
   ·linarith[𝕲 a1,Ŕ a2]
   ·linarith[ὡ a2,Ŕ a1]
  linarith
 set F:=uq.toFinset
 rw[Ϛ _ uq]
 set D:ℂ → ℝ → ℝ:=λ ρ x ↦ if |ρ.im-x| ≤ η then (1:ℝ) else 0 with H
 set Φ:ℝ → ℝ → ℝ:=λ B θ ↦ Ñ (1+‖ć X (ü (3+B*I) R θ)‖^2)
  with hΦ
 set A:ℝ → ℝ:=λ B ↦ ῖ (λ z ↦ Ñ (1+‖ć X z‖^2))
  (3+B*I) R with hA
 have axt:∀ B∈ż a1 a2,(1:ℂ)∉Ò (3+B*I) R:=by
  intro B V h
  rw[á,Ņ] at h
  have:=ň (1-(3+B*I))
  simp at this
  have:=N B V
  linarith
 have wu:∀ B∈ż a1 a2,
   ∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B ≤ 
    (A B+2/(X:ℝ)^2)/Ñ (R/r):=by
  intro B V
  have hc:=akh hX hr ze (axt B V) (c:=3+B*I) (by simp)
  rw[Ĥ Y]
  refine ī ?_ hc
  apply ą _ Y.le
  have a0o:{ρ:ℂ | Î ρ=0∧ρ∈Ò (3+B*I) r}.Finite:=by
   apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
   rintro ρ ⟨h0,E⟩; exact ⟨E,h0⟩
  rw[Ϛ _ a0o]
  have e:∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B=
    ∑ ρ∈F.filter (λ ρ ↦ |ρ.im-B| ≤ η),(Ï Î ρ:ℝ):=by
   rw[ᾛ]
   refine û rfl (λ ρ _ ↦ ?_)
   simp only[H]; split_ifs <;> simp
  rw[e]
  apply Ŷ
  ·intro ρ E
   simp only[ú,F,Ğ,Z,Ἄ] at E
   rw[Ğ]
   exact ⟨E.1.1,a4j B V ρ E.1.1 E.1.2.1 E.1.2.2.1 E.2⟩
  ·intro _ _ _; positivity
 have arw:∀ ρ:ℂ,Measurable (D ρ):=by
  intro ρ
  apply Measurable.ite _ qt qt
  exact measurableSet_le (by fun_prop) qt
 have P:∀ ρ:ℂ,ø (D ρ) Ė a1 a2:=by
  intro ρ
  refine (𝖅 (c:=(1:ℝ))).mono_fun' (arw ρ).aestronglyMeasurable
   (Ż (λ x ↦ ?_))
  simp only[H]; split_ifs <;> simp
 have acp:è (px Φ) (ż a1 a2 ×ˢ ż 0 (2*π)):=by
  have hcm:â (λ p:ℝ × ℝ ↦ ü (3+p.1*I) R p.2):=by
   unfold ü; fun_prop
  have wd:𝔦 (λ p:ℝ × ℝ ↦ ü (3+p.1*I) R p.2)
    (ż a1 a2 ×ˢ ż 0 (2*π)) ({1}ᶜ:Set ℂ):=by
   intro p hp h
   simp only[rq] at h
   have:=ĸ Complex.im h
   rw[𝓭] at this
   simp at this
   have hs:=sv p.2
   have hs2:=Real.sin_le_one p.2
   have hp1:=N p.1 (Set.mem_prod.mp hp).1
   rcases abs_cases p.1 with ⟨h1,_⟩ | ⟨h1,_⟩ <;> nlinarith
  have hf:=(𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hcm.continuousOn wd
  exact p3 (Ἢ.add (hf.norm.pow 2)) (λ p _ ↦ by positivity)
 have aje:Þ (px Φ)
   ((volume.restrict (Ἁ a1 a2)).prod (volume.restrict (Ἁ 0 (2*π)))):=by
  rw[Measure.prod_restrict, ←  Measure.volume_eq_prod]
  exact (acp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (Set.prod_mono 𝖟 𝖟)
 have K:∀ B,A B=(2*π)⁻¹*∫ θ in Ἁ 0 (2*π),Φ B θ:=by
  intro B
  simp only[hA,Real.circleAverage_def,ύ]
  rw[ᾟ (by positivity)]
 have att:ø A Ė a1 a2:=by
  rw[m5 W]
  have:=aje.integral_prod_left
  simp only[px] at this
  refine (this.const_mul (2*π)⁻¹).congr (Ż (λ B ↦ ?_))
  simp only; rw[K]
 have bd9:∫ B in a1..a2,A B ≤ Q:=by
  rw[ᾟ W]
  simp_rw[K]
  rw[ov]
  have hsw:=MeasureTheory.integral_integral_swap aje
  rw[hsw]
  have hb:∀ θ,∫ B in Ἁ a1 a2,Φ B θ ≤ Q:=by
   intro θ
   have:=hQ θ
   rwa[ᾟ W] at this
  have h2:∫ θ in Ἁ 0 (2*π),∫ B in Ἁ a1 a2,Φ B θ ≤ 
    ∫ θ in Ἁ 0 (2*π),Q:=by
   apply MeasureTheory.integral_mono_of_nonneg
   ·exact Ż (λ θ ↦ MeasureTheory.setIntegral_nonneg
     measurableSet_Ioc (λ x _ ↦ ĵ
      (by nlinarith[ċ (ć X (ü (3+x*I) R θ))])))
   ·exact integrable_const Q
   ·exact Ż hb
  rw[o5,Real.volume_real_Ioc_of_le (by positivity),Ϻ,
   ύ] at h2
  calc (2*π)⁻¹*∫ θ in Ἁ 0 (2*π),∫ B in Ἁ a1 a2,Φ B θ
     ≤  (2*π)⁻¹*(2*π*Q):=î h2 (by positivity)
   _=Q:=by field_simp
 have axw:∑ ρ∈F,(Ï Î ρ:ℝ)*(2*η) ≤ 
   ∫ B in a1..a2,∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B:=by
  rw[intervalIntegral.integral_finsetSum (λ ρ _ ↦ (P ρ).const_mul _)]
  refine đ (λ ρ E ↦ ?_)
  rw[ὥ]
  apply î _ (by positivity)
  simp only[F,Ğ,Z,Ἄ] at E
  exact agr hη.le (by linarith[E.2.2.2.1]) (by linarith[E.2.2.2.2])
 have aus:ø
   (λ B ↦ ∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B) Ė a1 a2:=by
  have:=IntervalIntegrable.sum (μ:=Ė) (a:=a1) (b:=a2) F
   (λ ρ _ ↦ (P ρ).const_mul (Ï Î ρ:ℝ))
  refine this.congr ?_
  exact λ x _ ↦ by simp[pz]
 have L:∫ B in a1..a2,∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B ≤ 
   ∫ B in a1..a2,(A B+2/(X:ℝ)^2)/Ñ (R/r):=by
  apply ᾼ W aus
  ·exact (att.add 𝖅).div_const _
  ·exact wu
 have G:∫ B in a1..a2,(A B+2/(X:ℝ)^2)/Ñ (R/r)=
   ((∫ B in a1..a2,A B)+(a2-a1)*(2/(X:ℝ)^2))/Ñ (R/r):=by
  rw[pk,pl att 𝖅,
   intervalIntegral.integral_const,ύ]
 rw[G] at L
 have J:(∑ ρ∈F,(Ï Î ρ:ℝ))*(2*η)=
   ∑ ρ∈F,(Ï Î ρ:ℝ)*(2*η):=Ἱ _ _ _
 rw[J]
 have h3:=axw.trans L
 rw[Ĥ Y] at h3
 linarith
end É
namespace Ê
open Complex Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Real Interval
noncomputable def Ń (v:ℝ):ℝ:=(v^2-v)/2
lemma 𝓱 {v:ℝ} (g:0 ≤ v) (j:v ≤ 1):|Ń v| ≤ 1/8:=by
 unfold Ń; rw[ö]; constructor <;> nlinarith[ĩ (v-1/2)]
lemma y0 (u:ℝ):|Ń (Ὀ u)| ≤ 1/8:=
 𝓱 (Int.fract_nonneg u) (Int.fract_lt_one u).le
lemma 𝓢 {n:ℕ} {u:ℝ} (k:u∈Icc (n:ℝ) (n+1)):
  Ń (Ὀ u)=Ń (u-n):=by
 rcases ῧ k.2 with h | h
 ·have:Ὀ u=0:=by
   rw[h,show ((n:ℝ)+1)=((n+1:ℕ):ℝ) by push_cast; ring]
   exact Int.fract_natCast _
  rw[this,h]; unfold Ń; ring
 ·have j:⌊u⌋=(n:ℤ):=by
   rw[Int.floor_eq_iff]; push_cast; exact ⟨k.1,h⟩
  rw[Ὀ,j]; push_cast; rfl
noncomputable def ἤ (u:ℝ):ℂ:=Ύ (Ioi 1) (λ u ↦ ((Ń (Ὀ u):ℝ):ℂ)) u
noncomputable def ἅ (s:ℂ):ℂ:=mellin ἤ (-s-1)
noncomputable def ἒ (s:ℂ) (u:ℝ):ℂ:=(u:ℂ)^(-s-2)*((Ń (Ὀ u):ℝ):ℂ)
lemma wq:Measurable λ u:ℝ ↦ ((Ń (Ὀ u):ℝ):ℂ):=by
 apply Complex.measurable_ofReal.comp
 unfold Ń
 have:=(measurable_fract (R:=ℝ))
 fun_prop
lemma ᾖ (s:ℂ) {u:ℝ} (j:0<u):‖ἒ s u‖ ≤ 1/8*u^(-s.re-2):=by
 unfold ἒ
 rw[ĉ,ῠ j,Ĺ,Ě]
 have:=y0 u
 have c:0 ≤ u^(-s-2).re:=by positivity
 simp only[sub_re,neg_re,re_ofNat] at c ⊢
 nlinarith
lemma yj {s:ℂ} (hσ:-1<s.re):IntegrableOn (ἒ s) (Ioi 1):=by
 have hint:IntegrableOn (λ u:ℝ ↦ 1/8*u^(-s.re-2)) (Ioi 1):=
  (rd (by linarith) 𝕹).const_mul _
 refine hint.mono' ?_ ?_
 ·have hc:è (λ u:ℝ ↦ (u:ℂ)^(-s-2)) (Ioi 1):=by
   intro u k
   apply 𝕰
   exact Ĕ u (-s-2) (Or.inr (by linarith[mem_Ioi.mp k]))
  exact (hc.aestronglyMeasurable ῡ).mul
   wq.aestronglyMeasurable
 ·refine (ae_restrict_iff' ῡ).mpr (Û λ u k ↦ ?_)
  exact ᾖ s (by linarith[mem_Ioi.mp k])
lemma ᾑ (s:ℂ):ἅ s=∫ u in Ioi 1,ἒ s u:=by
 unfold ἅ mellin ἤ ἒ
 have e:∀ t:ℝ,(t:ℂ)^(-s-1-1)•Ύ (Ioi 1)
   (λ u ↦ ((Ń (Ὀ u):ℝ):ℂ)) t=
   Ύ (Ioi 1) (λ u:ℝ ↦ (u:ℂ)^(-s-2)*((Ń (Ὀ u):ℝ):ℂ)) t:=by
  intro t
  by_cases j:t∈Ioi 1
  ·rw[nn j,nn j,ύ]
   congr 2; ring
  ·rw[𝔲 j,𝔲 j,smul_zero]
 simp_rw[e]
 rw[setIntegral_indicator ῡ,Ioi_inter_Ioi,
  show ((0:ℝ) ⊔ 1)=1 by norm_num]
lemma 𝓜 {s:ℂ} (hσ:-1<s.re):‖ἅ s‖ ≤ 1/(8*(s.re+1)):=by
 rw[ᾑ]
 calc ‖∫ u in Ioi 1,ἒ s u‖ ≤ ∫ u in Ioi (1:ℝ),1/8*u^(-s.re-2):=by
       apply MeasureTheory.norm_integral_le_of_norm_le
       ·exact (rd (by linarith) 𝕹).const_mul _
       ·refine (ae_restrict_iff' ῡ).mpr (Û λ u j ↦ ?_)
        exact ᾖ s (by linarith[mem_Ioi.mp j])
  _ = 1/(8*(s.re+1)):=by
      rw[ov,integral_Ioi_rpow_of_lt (by linarith) 𝕹,oi]
      have:-s.re-2+1=-(s.re+1):=by ring
      rw[this]
      field_simp
lemma 𝖖 (c:ℂ) {u:ℝ} (b:0<u):
  ÿ (λ y:ℝ ↦ (y:ℂ)^c) (c*(u:ℂ)^(c-1)) u:=
 ((Complex.hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr b)).hasDerivAt).comp_ofReal
lemma zy {s:ℂ} (M:s≠1) {a:ℝ} (P:0<a):
  s*(s+1)*∫ u in a..(a+1),(u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ)=
   -((a:ℂ)^(-s)+((a:ℂ)+1)^(-s))/2+
    (((a:ℂ)+1)^(1-s)-(a:ℂ)^(1-s))/(1-s):=by
 have Q:(1:ℂ)-s≠0:=İ.mpr (ᾆ M)
 set G:ℝ → ℂ:=λ u ↦ -s*((Ń (u-a):ℝ):ℂ)*(u:ℂ)^(-s-1)
     - (((u-a-1/2:ℝ)):ℂ)*(u:ℂ)^(-s)+(u:ℂ)^(1-s)/(1-s) with N
 have F:∀ u∈[[a,a+1]],ÿ G
   (s*(s+1)*((u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ))) u:=by
  intro u B
  rw[Ā (by linarith)] at B
  have j:0<u:=by linarith[B.1]
  have H:ÿ (λ y:ℝ ↦ ((Ń (y-a):ℝ):ℂ)) (((u-a-1/2:ℝ)):ℂ) u:=by
   have:ÿ (λ y:ℝ ↦ Ń (y-a)) (u-a-1/2) u:=by
    unfold Ń
    have C:=((𝔮 u).sub_const a)
    have h2:=(C.pow 2).sub C
    have h3:=h2.div_const 2
    refine (show ÿ (λ y:ℝ ↦ ((y-a)^2-(y-a))/2) _ u from h3).congr_deriv ?_
    first | (norm_num[id]; done) | (norm_num[id]; ring)
   exact this.ofReal_comp
  have ara:ÿ (λ y:ℝ ↦ (((y-a-1/2:ℝ)):ℂ)) 1 u:=by
   have:=(((𝔮 u).sub_const a).sub_const (1/2)).ofReal_comp
   simpa using this
  have C:=𝖖 (-s-1) j
  have h2:=𝖖 (-s) j
  have h3:=𝖖 (1-s) j
  have D:=(((H.const_mul (-s)).mul C).sub (ara.mul h2)).add (h3.div_const (1-s))
  refine (show ÿ G _ u from D).congr_deriv ?_
  rw[show -s-1-1=-s-2 by ring,show (1-s-1:ℂ)=-s by ring]
  have K:(u:ℂ)^(-s-1)=(u:ℂ)^(-s-2)*(u:ℂ):=by
   rw[show -s-1=(-s-2)+1 by ring,cpow_add _ _ (by exact_mod_cast j.ne'),cpow_one]
  have E:(u:ℂ)^(-s)=(u:ℂ)^(-s-2)*(u:ℂ)^2:=by
   rw[show (u:ℂ)^2=(u:ℂ)^(2:ℂ) by norm_cast, ←  cpow_add _ _ (by exact_mod_cast j.ne')]
   ring_nf
  rw[K,E]
  unfold Ń
  push_cast
  field_simp
  ring
 have q:ø
   (λ u:ℝ ↦ s*(s+1)*((u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ))) Ė a (a+1):=by
  apply ᾦ
  intro u B
  rw[Ā (by linarith)] at B
  have j:0<u:=by linarith[B.1]
  apply 𝕰
  apply p4 continuousAt_const
  apply p4
  ·exact Ĕ u (-s-2) (Or.inr j.ne')
  ·unfold Ń; fun_prop
 rw[ ←  ὥ,Ą F q]
 simp only[N]
 have L:Ń (a-a)=0:=by unfold Ń; ring
 have J:Ń (a+1-a)=0:=by unfold Ń; ring
 rw[L,J]
 push_cast
 ring
lemma yr {s:ℂ} (C:s≠1) (hσ:-1<s.re) (N:ℕ):
  s*(s+1)*∫ u in (1:ℝ)..(N+1),ἒ s u=
   -(∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s)+(1+((N:ℂ)+1)^(-s))/2+
    (((N:ℂ)+1)^(1-s)-1)/(1-s):=by
 have H:(1:ℂ)-s≠0:=İ.mpr (ᾆ C)
 induction N with
 | zero=>simp
 | succ N ih=>
  have k:∀ a b:ℝ,1 ≤ a → a ≤ b → ø (ἒ s) Ė a b:=by
   intro a b G B
   rw[m5 B]
   exact (yj hσ).mono_set (λ u q ↦ by
    simp only[mem_Ioi]; linarith[q.1])
  have F:(0:ℝ) ≤ N:=Ĝ N
  rw[ ←  gz (b:=(N:ℝ)+1)
   (k 1 _ ì (by linarith)) (k _ _ (by linarith) (by push_cast; linarith))]
  have A:∫ u in ((N:ℝ)+1)..(((N+1:ℕ):ℝ)+1),ἒ s u=
    ∫ u in ((N:ℝ)+1)..((N:ℝ)+1+1),
     (u:ℂ)^(-s-2)*((Ń (u-((N:ℝ)+1)):ℝ):ℂ):=by
   push_cast
   apply 𝕷
   intro u q
   rw[Ā (by linarith)] at q
   unfold ἒ
   have:=𝓢 (n:=N+1) (u:=u) (by push_cast; exact q)
   push_cast at this
   rw[this]
  rw[Ᾱ,ih,A,zy C (by linarith)]
  rw[ἱ (λ n:ℕ ↦ 1/((n:ℂ)+1)^s) (N+1)]
  push_cast
  have D:((N:ℂ)+1+1)^(-s)=1/((N:ℂ)+1+1)^s:=by
   rw[cpow_neg,ώ]
  have E:((N:ℂ)+1)^(-s)=1/((N:ℂ)+1)^s:=by
   rw[cpow_neg,ώ]
  rw[D,E]
  ring
lemma vf {w:ℂ} (k:w.re<0):
  ď (λ N:ℕ ↦ ((N:ℂ)+1)^w) Ć (𝓝 0):=by
 rw[o9]
 have e:∀ N:ℕ,‖((N:ℂ)+1)^w‖=((N:ℝ)+1)^w.re:=by
  intro N
  have:=ó (Nat.succ_pos N) w
  push_cast at this; exact this
 simp_rw[e]
 have j:ď (λ N:ℕ ↦ (N:ℝ)+1) Ć Ć:=
  tendsto_atTop_add_const_right _ 1 l6
 have:=(s3 (y:=-w.re) (by linarith)).comp j
 refine this.congr (λ N ↦ ?_)
 simp only[Ᾰ,neg_neg]
lemma yk {s:ℂ} (hσ:1<s.re):
  Î s=1/(s-1)+1/2-s*(s+1)*ἅ s:=by
 have D:s≠1:=by intro h; rw[h] at hσ; simp at hσ
 have G:(1:ℂ)-s≠0:=İ.mpr (ᾆ D)
 have hI:ď (λ N:ℕ ↦ s*(s+1)*∫ u in (1:ℝ)..(N+1),ἒ s u) Ć
   (𝓝 (s*(s+1)*ἅ s)):=by
  rw[ᾑ]
  apply Tendsto.const_mul
  exact intervalIntegral_tendsto_integral_Ioi 1 (yj (by linarith))
   (tendsto_atTop_add_const_right _ 1 l6)
 have hS:ď (λ N:ℕ ↦ ∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s) Ć
   (𝓝 (Î s)):=by
  rw[og hσ]
  have hsum:ä λ n:ℕ ↦ 1/((n:ℂ)+1)^s:=by
   have:=(ά 1).mpr (j7.mpr hσ)
   simpa using this
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
 have hA:=vf (w:=-s) (by simp; linarith)
 have hB:=vf (w:=1-s) (by simp; linarith)
 have F:ď (λ N:ℕ ↦ -(∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s)+
   (1+((N:ℂ)+1)^(-s))/2+(((N:ℂ)+1)^(1-s)-1)/(1-s)) Ć
   (𝓝 (-Î s+(1+0)/2+(0-1)/(1-s))):=
  ((hS.neg.add ((hA.const_add 1).div_const 2)).add ((hB.sub_const 1).div_const (1-s)))
 have C:=ub (hI.congr (λ N ↦ yr D (by linarith) N)) F
 have:(0-1)/(1-s)=1/(s-1):=by
  rw[zero_sub,ᾧ, ←  𝖇,neg_sub]
 rw[this] at C
 linear_combination C
lemma ᾌ (u:ℝ):‖ἤ u‖ ≤ 1/8:=by
 unfold ἤ
 by_cases h:u∈Ioi 1
 ·rw[nn h,Ĺ,Ě]; exact y0 u
 ·rw[𝔲 h,Ἇ]; norm_num
lemma 𝓖:Measurable ἤ:=wq.indicator ῡ
lemma x3 {s:ℂ} (hσ:-1<s.re):ë ℂ ἅ s:=by
 have j:LocallyIntegrableOn ἤ (Ioi 0):=by
  apply LocallyIntegrable.locallyIntegrableOn
  apply (locallyIntegrable_const (((1/8:ℝ)):ℂ)).mono 𝓖.aestronglyMeasurable
  refine Û (λ u ↦ ?_)
  rw[Ĺ,Ě,Ċ (by norm_num)]
  exact ᾌ u
 have q:ἤ =O[Ć] (λ u:ℝ ↦ u^(-(0:ℝ))):=by
  apply IsBigO.of_bound (1/8)
  refine Û (λ u ↦ ?_)
  simp only[𝕶,Real.rpow_zero,Č,ĝ]
  exact ᾌ u
 have k:ἤ =O[𝓝[>] 0] (λ u:ℝ ↦ u^(-(-s.re-2))):=by
  apply IsBigO.of_bound 0
  have:∀ᶠ u in 𝓝[>] (0:ℝ),u<1:=nhdsWithin_le_nhds (Iio_mem_nhds 𝕹)
  filter_upwards[this] with u D
  unfold ἤ
  rw[𝔲 (by simp; linarith)]
  simp
 have C:=mellin_differentiableAt_of_isBigO_rpow j q (s:=-s-1) (by simp; linarith)
  k (by simp)
 show ë ℂ (λ s ↦ mellin ἤ (-s-1)) s
 exact C.comp (f:=λ s:ℂ ↦ -s-1) s (by fun_prop)
noncomputable def Κ (s:ℂ):ℂ:=1+(s-1)/2-(s-1)*s*(s+1)*ἅ s
lemma x4 {s:ℂ} (hσ:-1<s.re):Ð s=Κ s:=by
 set U:Set ℂ:={s:ℂ | -1<s.re} with B
 have F:IsOpen U:=ᾂ Χ ό
 have y7:Convex ℝ U:=s4 (-1)
 have h1:õ ℂ Ð U:=
  (Ξ.differentiableOn).analyticOnNhd F
 have G:õ ℂ Κ U:=by
  apply pe _ F
  intro z ñ
  have H:=x3 (s:=z) ñ
  apply ὼ
  unfold Κ
  fun_prop
 have j:Ð =ᶠ[𝓝 2] Κ:=by
  have:∀ᶠ z in 𝓝 (2:ℂ),1<z.re:=
   (ᾂ Χ ό).mem_nhds (by norm_num)
  filter_upwards[this] with z ñ
  have D:z≠1:=by intro h; rw[h] at ñ; simp at ñ
  have A:z-1≠0:=İ.mpr D
  have h:=yk ñ
  rw[mg D] at h
  calc Ð z=(z-1)*((z-1)⁻¹*Ð z):=by
        rw[ ←  ϋ,mul_inv_cancel₀ A,Œ]
   _=(z-1)*(1/(z-1)+1/2-z*(z+1)*ἅ z):=by rw[h]
   _=Κ z:=by unfold Κ; field_simp
 exact h1.eqOn_of_preconnected_of_eventuallyEq G y7.isPreconnected
  (by norm_num[B]) j hσ
lemma 𝓰 {s:ℂ} (hσ:-1<s.re) (c:s≠1):
  Î s=1/(s-1)+1/2-s*(s+1)*ἅ s:=by
 have j:s-1≠0:=İ.mpr c
 rw[mg c,x4 hσ]
 unfold Κ
 field_simp
lemma Ώ {s:ℂ} (hσ:-1<s.re) (d:s≠1):
  ‖Î s‖ ≤ 1/‖s-1‖+1/2+‖s‖*‖s+1‖/(8*(s.re+1)):=by
 rw[𝓰 hσ d]
 have k:=𝓜 hσ
 calc ‖1/(s-1)+1/2-s*(s+1)*ἅ s‖
    ≤  ‖1/(s-1)‖+‖(1/2:ℂ)‖+‖s*(s+1)*ἅ s‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ 1/‖s-1‖+1/2+‖s‖*‖s+1‖/(8*(s.re+1)):=by
      rw[ź,Č,ĉ,ĉ]
      have:‖(1/2:ℂ)‖=1/2:=by simp
      rw[this]
      have j:0 ≤ ‖s‖*‖s+1‖:=by positivity
      calc 1/‖s-1‖+1/2+‖s‖*‖s+1‖*‖ἅ s‖
         ≤  1/‖s-1‖+1/2+‖s‖*‖s+1‖*(1/(8*(s.re+1))):=by gcongr
       _=_:=by ring
lemma 𝖙 {s:ℂ} (P:-9/10 ≤ s.re) (H:s.re ≤ 4) (B:1 ≤ |s.im|):
  ‖Î s‖ ≤ 40*s.im^2:=by
 have C:s≠1:=by intro h; rw[h] at B; simp at B; linarith
 have N:=Ώ (by linarith) C
 have L:|s.im| ≤ ‖s-1‖:=by
  have:=ň (s-1); simpa using this
 have k:‖s‖ ≤ 5*|s.im|:=by
  have:=Ἣ s
  have:|s.re| ≤ 4:=abs_le.mpr ⟨by linarith,H⟩
  linarith
 have f:‖s+1‖ ≤ 6*|s.im|:=by
  have j:=Ἣ (s+1)
  have K:|(s+1).re| ≤ 5:=by simp; rw[ö]; constructor <;> linarith
  have E:(s+1).im=s.im:=by simp
  rw[E] at j
  linarith
 have G:1/‖s-1‖ ≤ 1:=by
  rw[ō (by linarith)]; linarith
 have q:s.im^2=|s.im|^2:=(é _).symm
 have J:‖s‖*‖s+1‖ ≤ 30*s.im^2:=by
  rw[q]
  have:=Ď k f (ċ _) (by positivity)
  nlinarith
 have O:(8:ℝ)/10 ≤ 8*(s.re+1):=by linarith
 have D:‖s‖*‖s+1‖/(8*(s.re+1)) ≤ 38*s.im^2:=by
  rw[ĕ (by linarith)]
  have:0 ≤ s.im^2:=ĩ _
  nlinarith
 have:1 ≤ s.im^2:=by rw[q]; nlinarith
 linarith
open scoped ArithmeticFunction.Moebius
open Metric
abbrev ux:=@Å.ux
lemma ᾕ {s:ℂ} (E:3/2 ≤ s.re):1/3 ≤ ‖Î s‖:=by
 have A:1<s.re:=by linarith
 have g:=qj A
 rw[rn A] at g
 have k:ä λ n:ℕ ↦ ‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=
  summable_norm_iff.mpr (mf.mpr A)
 have B:∀ n:ℕ,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖ ≤ (n:ℝ)^(-(1+1/2:ℝ)):=by
  intro n
  rw[r4]
  split_ifs with z
  ·positivity
  ·have D:(1:ℝ) ≤ n:=by exact_mod_cast Ὺ.mpr z
   have hμ:‖((μ n:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast 𝔧
   calc ‖((μ n:ℤ):ℂ)‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^s.re:=
         ř hμ (by positivity)
    _=(n:ℝ)^(-s.re):=by rw[Ἶ (by linarith),ώ]
    _ ≤ (n:ℝ)^(-(1+1/2:ℝ)):=ĺ D (by linarith)
 have G:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ 3:=by
  calc ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ ∑' n,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=ᾡ k
   _ ≤ ∑' n:ℕ,(n:ℝ)^(-(1+1/2:ℝ)):=
       𝕱 B k (ᾤ.mpr (by norm_num))
   _ ≤ 1+1/(1/2):=
       lh (λ n ↦ by positivity) (ux (by norm_num))
   _=3:=by norm_num
 have z:=ĸ norm g
 rw[ĉ,Č] at z
 by_contra C
 push Not at C
 have F:0 ≤ ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=ċ _
 nlinarith[ċ (Î s)]
lemma 𝖏 {ρ:ℂ} (b:ρ≠1):AnalyticAt ℂ Î ρ:=
 s5 ρ b
export _root_.Fleet687.ZeroFreeRegion.Ç (ŕ)
lemma Ό {ρ:ℂ} (j:ρ≠1):
  Õ Ð ρ=Õ Î ρ:=by
 have k:Ð =ᶠ[𝓝 ρ] (λ s ↦ s-1)*Î:=by
  filter_upwards[ᾁ.mem_nhds j] with s z
  exact ŕ z
 rw[analyticOrderAt_congr k,o0 (by fun_prop) (𝖏 j)]
 have q:Õ (λ s:ℂ ↦ s-1) ρ=0:=
  ώ.mpr (Or.inr (İ.mpr j))
 rw[q,ϟ]
lemma vv {U:Set ℂ} {ρ:ℂ} (x:ρ≠1) (B:ρ∈U):
  ş Ð U ρ=(Ï Î ρ:ℤ):=by
 have hA:AnalyticAt ℂ Ð ρ:=Ξ.analyticAt ρ
 have j:MeromorphicOn Ð U:=
  λ z _ ↦ (Ξ.analyticAt z).meromorphicAt
 rw[qh j B,hA.meromorphicOrderAt_eq,Ό x]
 unfold Ï
 generalize Õ Î ρ=k
 induction k using 𝖀 <;> simp
lemma 𝓓 {t:ℝ} (H:4 ≤ |t|):
  ((∑ᶠ u,ş Ð (Ò ((3/2:ℂ)+t *I) (11/5)) u:ℤ)
   : ℝ) ≤ 12*Ñ (1800*t^2):=by
 set k:ℂ:=(3/2:ℂ)+t *I with E
 have K:k.re=3/2:=by simp[E]
 have P:k.im=t:=by simp[E]
 have F:0< |t|:=by linarith
 have U:k≠1:=by intro h; have:=ĸ im h; simp[E] at this; rw[this] at H; simp at H; linarith
 have O:|t|/3 ≤ ‖Ð k‖:=by
  rw[ŕ U,ĉ]
  have Y:|t| ≤ ‖k-1‖:=by
   have:=ň (k-1); simpa [P] using this
  have W:=ᾕ (s:=k) (by rw[K])
  calc |t|/3=|t| *(1/3):=by ring
   _ ≤ ‖k-1‖*‖Î k‖:=Ď Y W (by norm_num) (ċ _)
 have X:Ð k≠0:=by
  intro h; rw[h,Ἇ] at O; linarith
 have C:∀ z∈sphere k |(12/5:ℝ)|,‖Ð z‖ ≤ 600*|t|^3:=by
  intro z ñ
  rw[mem_sphere,Ċ (by norm_num),Ņ] at ñ
  have tu:|z.re-3/2| ≤ 12/5:=by
   have:=ϡ (z-k); simp[E] at this; rw[ñ] at this; exact this
  have um:|z.im-t| ≤ 12/5:=by
   have:=ň (z-k); simp[E] at this; rw[ñ] at this; exact this
  have a4q:=abs_le.mp tu
  have D:|t|-12/5 ≤ |z.im|:=by
   have:=ἕ t z.im; rw[ὂ] at this; linarith
  have G:|z.im| ≤ |t|+12/5:=by
   have:=ἕ z.im t; linarith
  have Z:z≠1:=by
   intro h; rw[h] at D; simp at D; linarith
  rw[ŕ Z,ĉ]
  have L:=𝖙 (s:=z) (by linarith) (by linarith) (by linarith)
  have T:‖z-1‖ ≤ |t|+53/10:=by
   have:=Ἣ (z-1)
   have Y:|(z-1).re| ≤ 29/10:=by simp; rw[ö]; constructor <;> linarith
   have W:(z-1).im=z.im:=by simp
   rw[W] at this; linarith
  have zr:z.im^2 ≤ (|t|+12/5)^2:=by
   rw[ ←  é]; exact Ĉ (Ŕ _) G 2
  have hA:|t|+53/10 ≤ 12/5*|t|:=by linarith
  have hB:|t|+12/5 ≤ 12/5*|t|:=by linarith
  calc ‖z-1‖*‖Î z‖ ≤ (12/5*|t|)*(40*(12/5*|t|)^2):=by
        apply Ď (T.trans hA) _ (ċ _) (by positivity)
        calc ‖Î z‖ ≤ 40*z.im^2:=L
         _ ≤ 40*(12/5*|t|)^2:=by
             have:=Ĉ (by positivity) hB 2
             nlinarith
   _ ≤ 600*|t|^3:=by nlinarith[Ķ F 3]
 have w6:(1:ℝ) ≤ 600*|t|^3:=by
  have:(64:ℝ) ≤ |t|^3:=by
   have:=Ĉ (by norm_num) H 3; norm_num at this; linarith
  linarith
 have J:=p8 (c:=k) (r:=11/5) (R:=12/5)
  (M:=600*|t|^3) (by norm_num) (by norm_num) w6
  (λ z _ ↦ Ξ.analyticAt z) X C
 rw[Ċ (by norm_num:(0:ℝ)<11/5)] at J
 refine J.trans ?_
 have V:0<‖Ð k‖:=Ἧ.mpr X
 have Q:Ñ (600*|t|^3/‖Ð k‖) ≤ Ñ (1800*t^2):=by
  apply ĥ (by positivity)
  rw[ĕ V, ←  é t]
  nlinarith[Ķ F 2]
 have N:1/12 ≤ Ñ (12/5/(11/5)):=by
  have:=ἠ (show (0:ℝ)<12/5/(11/5) by norm_num)
  norm_num at this ⊢; linarith
 have S:0 ≤ Ñ (1800*t^2):=ĵ (by nlinarith[é t,Ķ F 2])
 calc Ñ (600*|t|^3/‖Ð k‖)/Ñ (12/5/(11/5))
    ≤  Ñ (1800*t^2)/Ñ (12/5/(11/5)):=
       ř Q (by linarith)
  _ ≤ Ñ (1800*t^2)/(1/12):=
      Ş S (by norm_num) N
  _=12*Ñ (1800*t^2):=by ring
lemma 𝖓 {t:ℝ} (K:4 ≤ |t|):
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)},
   (Ï Î ρ:ℝ) ≤ 12*Ñ (1800*t^2):=by
 set B:=Ò ((3/2:ℂ)+t *I) (11/5) with H
 have j:(1:ℂ)∉B:=by
  intro h
  rw[H,Ἑ,Ņ] at h
  have:=ň (1-((3/2:ℂ)+t *I))
  simp at this; linarith
 have A:{ρ:ℂ | Î ρ=0∧ρ∈B}.Finite:=by
  apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,s8⟩
  exact ⟨s8,h0⟩
 rw[Ϛ _ A]
 have G:𝔯 (ş Ð B) ⊆ ↑A.toFinset:=by
  intro u z
  have g:u∈B:=(ş Ð B).supportWithinDomain z
  have E:u≠1:=λ h ↦ j (h ▸ g)
  rw[ŉ,Ğ]
  refine ⟨?_,g⟩
  by_contra ñ
  apply z
  rw[vv E g]
  have:Õ Î u=0:=
   ώ.mpr (Or.inr ñ)
  simp[Ï,this]
 have J:=𝓓 K
 rw[k7 _ G] at J
 push_cast at J
 refine ī (ϐ ?_) J
 apply û rfl
 intro ρ s8
 rw[Ğ] at s8
 have L:ρ≠1:=λ h ↦ j (h ▸ s8.2)
 rw[vv L s8.2]
 push_cast; rfl
end Ê
namespace É
open Complex Finset Metric MeasureTheory
open scoped Real
noncomputable def Ĭ (X:ℕ) (Y:ℝ) (s:ℂ):ℂ:=
 (Ð s*ł X s-(s-1))/(s+1)*cexp (s^2/(Y:ℂ)^2)
lemma ᾉ {X:ℕ} {Y:ℝ} {s:ℂ} (j:s≠1):
  Ĭ X Y s=(s-1)/(s+1)*ć X s*cexp (s^2/(Y:ℂ)^2):=by
 unfold Ĭ ć
 rw[Ê.ŕ j]
 ring
lemma 𝖑 (X:ℕ) (Y:ℝ) {s:ℂ} (k:-1<s.re):
  ë ℂ (Ĭ X Y) s:=by
 have f:s+1≠0:=by
  intro h; have:=ĸ Ἲ h; simp at this; linarith
 have h1:ë ℂ (λ s ↦ Ð s*ł X s-(s-1)) s:=
  ((Ξ s).mul (𝖌 X s)).sub
   (ū.sub_const 1)
 have g:ë ℂ (λ s:ℂ ↦ s+1) s:=ū.add_const 1
 have j:ë ℂ (λ s:ℂ ↦ cexp (s^2/(Y:ℂ)^2)) s:=
  ((ū.pow 2).div_const _).cexp
 exact (h1.div g f).mul j
lemma 𝖚 (Y:ℝ) (s:ℂ):
  ‖cexp (s^2/(Y:ℂ)^2)‖=Ù ((s.re^2-s.im^2)/Y^2):=by
 rw[p5]
 congr 1
 have:s^2/(Y:ℂ)^2=s^2*((1/Y^2:ℝ):ℂ):=by push_cast; ring
 rw[this,Complex.mul_re,o8,Complex.ofReal_im,ê,Ϻ]
 simp[sq]
 ring
lemma 𝖘 {s:ℂ} (j:0 ≤ s.re):‖s-1‖ ≤ ‖s+1‖:=by
 have f:‖s-1‖^2=(s.re-1)^2+s.im^2:=by
  rw[ ←  𝔶,Ή]; simp; ring
 have d:‖s+1‖^2=(s.re+1)^2+s.im^2:=by
  rw[ ←  𝔶,Ή]; simp; ring
 have:‖s-1‖^2 ≤ ‖s+1‖^2:=by rw[f,d]; nlinarith
 exact (ὄ (ċ _) (ċ _) (by norm_num)).mp this
lemma 𝓚 {X:ℕ} {s:ℂ} (k:0 ≤ s.re):‖ł X s‖ ≤ X:=by
 unfold ł
 refine (ŀ _ _).trans ?_
 have:∀ d∈Icc 1 X,‖((Ἤ d:ℤ):ℂ)/(d:ℂ)^s‖ ≤ 1:=by
  intro d j
  rw[ē] at j
  rw[ź,ó (by omega),𝕼]
  have z:(1:ℝ) ≤ (d:ℝ)^s.re:=Ἠ (by exact_mod_cast j.1) k
  have q:|((Ἤ d:ℤ):ℝ)| ≤ 1:=by
   exact_mod_cast 𝔧
  rw[ō (by linarith)]; linarith
 refine (đ this).trans ?_
 simp
lemma ah1 {X:ℕ} {Y:ℝ} {s:ℂ} (q:0 ≤ s.re) (A:s.re ≤ 4)
  (k:1 ≤ |s.im|):
  ‖Ĭ X Y s‖ ≤ (40*X*s.im^2+1)*Ù ((s.re^2-s.im^2)/Y^2):=by
 have x:s≠1:=by intro h; rw[h] at k; simp at k; linarith
 have z:0<‖s+1‖:=Ἧ.mpr (by
  intro h; have:=ĸ Ἲ h; simp at this; linarith)
 unfold Ĭ
 rw[ĉ,𝖚,ź]
 gcongr
 rw[ĕ z]
 rw[Ê.ŕ x]
 have ñ:=Ê.𝖙 (s:=s) (by linarith) A k
 have C:=𝓚 (X:=X) q
 have B:=𝖘 q
 calc ‖(s-1)*Î s*ł X s-(s-1)‖
    ≤  ‖s-1‖*‖Î s‖*‖ł X s‖+‖s-1‖:=by
       refine (Ũ _ _).trans ?_; rw[ĉ,ĉ]
  _ ≤ ‖s-1‖*(40*s.im^2)*X+‖s-1‖:=by gcongr
  _=(40*X*s.im^2+1)*‖s-1‖:=by ring
  _ ≤ (40*X*s.im^2+1)*‖s+1‖:=by gcongr
lemma y2 (X:ℕ) {Y:ℝ} (hY:1 ≤ Y):
  ∃ K:ℝ,0 ≤ K∧∀ s:ℂ,1/4 ≤ s.re → s.re ≤ 2 → 
   ‖Ĭ X Y s‖^2 ≤ K*Ù (-(s.im^2/Y^2)):=by
 have U:0<Y:=by linarith
 set G:Set ℂ:=(ż (1/4:ℝ) 2) ×ℂ (ż (-1:ℝ) 1) with hKc
 have a4r:IsCompact G:=isCompact_Icc.reProdIm isCompact_Icc
 have V:è (Ĭ X Y) G:=by
  intro z ñ
  have:z.re∈ż (1/4:ℝ) 2:=(r9.mp ñ).1
  exact (𝖑 X Y (by linarith[this.1])).continuousAt.continuousWithinAt
 obtain ⟨j,Q⟩:=a4r.exists_bound_of_continuousOn V
 set B:ℝ:=(40*X+1)*Ù (4/Y^2) with hB
 refine ⟨max (j^2*Ù 1) (B^2*(2*Y^4+1)*2),le_max_of_le_left (by positivity),
  λ s h1 h2 ↦ ?_⟩
 rcases ų (|s.im|) 1 with J | J
 ·have H:s∈G:=r9.mpr ⟨⟨h1,h2⟩,abs_le.mp J⟩
  have k:=Q s H
  have bea:0 ≤ j:=(ċ _).trans k
  have xm:Ù (-1) ≤ Ù (-(s.im^2/Y^2)):=by
   apply Ŏ.mpr
   have:s.im^2 ≤ 1:=by rw[ ←  é]; nlinarith[Ŕ s.im]
   have:s.im^2/Y^2 ≤ 1:=by
    rw[ō (by positivity)]; nlinarith
   linarith
  calc ‖Ĭ X Y s‖^2 ≤ j^2:=Ĉ (ċ _) k 2
   _=j^2*Ù 1*Ù (-1):=by rw[ϋ, ←  Į]; simp
   _ ≤ j^2*Ù 1*Ù (-(s.im^2/Y^2)):=by gcongr
   _ ≤ _:=by gcongr; exact ğ _ _
 ·have k:=ah1 (X:=X) (Y:=Y) (by linarith) (by linarith) J.le
  set t:=s.im
  have Z:1 ≤ t^2:=by rw[ ←  é]; nlinarith
  have hE:Ù ((s.re^2-t^2)/Y^2) ≤ 
    Ù (4/Y^2)*Ù (-(t^2/Y^2)):=by
   rw[ ←  Į]; apply Ŏ.mpr
   have:s.re^2 ≤ 4:=by nlinarith
   rw[show 4/Y^2+-(t^2/Y^2)=(4-t^2)/Y^2 by ring]
   gcongr
  have hX:(40*X*t^2+1) ≤ (40*X+1)*t^2:=by nlinarith[Ĝ (α:=ℝ) X]
  have hF:‖Ĭ X Y s‖ ≤ B*(t^2*Ù (-(t^2/Y^2))):=by
   calc ‖Ĭ X Y s‖ ≤ (40*X*t^2+1)*Ù ((s.re^2-t^2)/Y^2):=k
    _ ≤ ((40*X+1)*t^2)*(Ù (4/Y^2)*Ù (-(t^2/Y^2))):=by
        gcongr
    _=_:=by rw[hB]; ring
  have hq:(t^2*Ù (-(t^2/Y^2)))^2 ≤ 
    (2*Y^4+1)*2*Ù (-(t^2/Y^2)):=by
   set x:=t^2/Y^2 with L
   have tp:0 ≤ x:=by positivity
   have hq1:x^2 ≤ 2*Ù x:=by
    have:=Real.quadratic_le_exp_of_nonneg tp; nlinarith
   have D:Ù (-x)*Ù x=1:=by rw[ ←  Į]; simp
   have beb:0<Ù (-x):=ĳ _
   have N:t^4=Y^4*x^2:=by rw[L]; field_simp
   have h4:t^4*Ù (-x) ≤ 2*Y^4:=by
    rw[N]
    have:x^2*Ù (-x) ≤ 2:=by
     calc x^2*Ù (-x) ≤ 2*Ù x*Ù (-x):=by gcongr
      _=2:=by rw[ϋ,Ŵ (Ù x),D,ĝ]
    nlinarith[ἶ U.le 4]
   calc (t^2*Ù (-x))^2=(t^4*Ù (-x))*Ù (-x):=by ring
    _ ≤ (2*Y^4)*Ù (-x):=by gcongr
    _ ≤ _:=by nlinarith[ἶ U.le 4]
  calc ‖Ĭ X Y s‖^2 ≤ (B*(t^2*Ù (-(t^2/Y^2))))^2:=
        Ĉ (ċ _) hF 2
   _=B^2*(t^2*Ù (-(t^2/Y^2)))^2:=by ring
   _ ≤ B^2*((2*Y^4+1)*2*Ù (-(t^2/Y^2))):=by gcongr
   _=B^2*(2*Y^4+1)*2*Ù (-(t^2/Y^2)):=by ring
   _ ≤ _:=by gcongr; exact ļ _ _
end É
namespace É
open Complex Finset Metric MeasureTheory
open scoped Real
lemma akl {Y:ℝ} (E:3 ≤ Y) (t:ℝ):
  (|t|+3)^((33:ℝ)/100)*Ù (-(t^2/Y^2)) ≤ (2*Y)^((33:ℝ)/100):=by
 have B:0<Y:=by linarith
 have j:Ù (-(t^2/Y^2)) ≤ 1:=by
  rw[ῤ]; have:0 ≤ t^2/Y^2:=by positivity
  linarith
 rcases ų (|t|) Y with D | D
 ·have A:(|t|+3)^((33:ℝ)/100) ≤ (2*Y)^((33:ℝ)/100):=
   ϲ (by positivity) (by linarith) (by norm_num)
  calc _ ≤ (2*Y)^((33:ℝ)/100)*1:=by
        apply Ď A j (by positivity) (by positivity)
   _=_:=ĝ _
 ·set x:=|t|/Y with q
  have C:1<x:=by rw[q,Ά B]; linarith
  have z:t^2/Y^2=x^2:=by rw[q,ἀ,é]
  have A:|t|+3 ≤ 2*Y*x:=by
   have e:2*Y*x=2*|t|:=by rw[q]; field_simp
   rw[e]; linarith
  have F:(|t|+3)^((33:ℝ)/100) ≤ (2*Y)^((33:ℝ)/100)*x:=by
   calc (|t|+3)^((33:ℝ)/100) ≤ (2*Y*x)^((33:ℝ)/100):=
         ϲ (by positivity) A (by norm_num)
    _ = (2*Y)^((33:ℝ)/100)*x^((33:ℝ)/100):=
        Ϝ (by positivity) (by linarith)
    _ ≤ (2*Y)^((33:ℝ)/100)*x^(1:ℝ):=by
        gcongr
        ·exact C.le
        ·norm_num
    _=_:=by rw[Ϸ]
  have G:x*Ù (-(x^2)) ≤ 1:=by
   rw[ὸ, ←  ᾃ,ō (ĳ _)]
   have:=ϓ (x^2)
   nlinarith
  rw[z]
  calc (|t|+3)^((33:ℝ)/100)*Ù (-(x^2))
     ≤  (2*Y)^((33:ℝ)/100)*x*Ù (-(x^2)):=by gcongr
   _=(2*Y)^((33:ℝ)/100)*(x*Ù (-(x^2))):=by ring
   _ ≤ (2*Y)^((33:ℝ)/100)*1:=by gcongr
   _=_:=ĝ _
lemma aep (t:ℝ) (n:ℕ):æ (-Ý (t/(2*π)) n)=ű t n:=by
 unfold æ Ý ű
 congr 1
 push_cast
 field_simp
lemma 𝓬 (X:ℕ) (t:ℝ):
  ł X ((1/2:ℂ)+t *I)=
   ∑ n∈Icc 1 X,(((Ἤ n:ℤ):ℝ)*(1/å n):ℝ)*ű t n:=by
 unfold ł
 refine û rfl (λ n j ↦ ?_)
 rw[ē] at j
 rw[ᾮ,ῳ j.1,aep]
 push_cast; ring
lemma z0 {Y:ℝ} (d:0<Y) (c:ℝ) (f:1 ≤ c):
  ∫ t:ℝ,Ù (-(c/Y^2)*t^2) ≤ 2*Y:=by
 rw[integral_gaussian]
 have:π/(c/Y^2) ≤ (2*Y)^2:=by
  rw[𝔱,ĕ (by positivity)]
  have:=ᾜ
  nlinarith[ĩ Y]
 calc å (π/(c/Y^2)) ≤ å ((2*Y)^2):=ϝ this
  _=2*Y:=ϰ (by linarith)
lemma ah3 (criticalBound : Analysis.CriticalGrowth) :∃ K:ℝ,0 ≤ K∧∀ (X:ℕ) (Y:ℝ),1 ≤ X → 6 ≤ Y → 
  ģ (Ĭ X Y) (1/2) ≤ 
   K*((2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X)+Y):=by
 obtain ⟨D,bec,hKz⟩:=criticalBound
 refine ⟨8*å π*D^2+4,by positivity,λ X Y hX hY ↦ ?_⟩
 have xd:0<Y:=by linarith
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with hw
 set B:ℝ → ℂ:=λ t ↦ ∑ n∈Icc 1 X,
  (((Ἤ n:ℤ):ℝ)*(1/å n):ℝ)*ű t n with hMt
 have wu:∀ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2 ≤ 
   2*(2*D^2*(2*Y)^((33:ℝ)/100)*(‖B t‖^2*w t))+
    2*(2*Ù (-(2/Y^2)*t^2)):=by
  intro t
  set s:ℂ:=((1/2:ℝ):ℂ)+t *I with N
  have O:s.re=1/2:=by simp[N]
  have afi:s.im=t:=by simp[N]
  have uu:s≠1:=by intro h; have:=ĸ Ἲ h; rw[O] at this; simp at this
  rw[ᾉ uu,ĉ,ĉ,𝖚,O,afi,ź]
  have w0:(s+1).re=3/2:=by rw[Complex.add_re,O]; norm_num
  have tj:0<‖s+1‖:=Ἧ.mpr (λ h ↦ by rw[h] at w0; norm_num at w0)
  have ary:‖s-1‖/‖s+1‖ ≤ 1:=by
   rw[ō tj]
   exact 𝖘 (by rw[O]; norm_num)
  have V:ł X s=B t:=by
   rw[N,show B t=ł X ((1/2:ℂ)+t *I) from (𝓬 X t).symm]
   congr 1; push_cast; ring
  have zv:‖ć X s‖^2 ≤ 2*(‖Î s‖^2*‖B t‖^2)+2:=by
   unfold ć
   rw[V]
   have:=Ũ (Î s*B t) 1
   rw[ĉ,Č] at this
   nlinarith[ċ (Î s*B t-1),ċ (Î s),
    ċ (B t),ĩ (‖Î s‖*‖B t‖-1)]
  have ñ:‖Î s‖ ≤ D*(|t|+3)^((33:ℝ)/200):=by
   have:=hKz t
   rwa[show ((1/2:ℂ)+t *I)=s by rw[N]; push_cast; ring] at this
  have hz2:‖Î s‖^2 ≤ D^2*(|t|+3)^((33:ℝ)/100):=by
   have:=Ĉ (ċ _) ñ 2
   rw[ŝ, ←  ϊ ((|t|+3)^((33:ℝ)/200)), ←  Ε
    (by positivity)] at this
   norm_num at this ⊢
   exact this
  have hE:Ù (((1/2)^2-t^2)/Y^2)^2 ≤ 2*Ù (-(2/Y^2)*t^2):=by
   rw[ ←  Ο]
   have:((2:ℕ):ℝ)*(((1/2)^2-t^2)/Y^2)=1/(2*Y^2)+(-(2/Y^2)*t^2):=by
    push_cast; field_simp; ring
   rw[this,Į]
   gcongr
   have hl2:=ὠ
   have h72:1/(2*Y^2) ≤ Ñ 2:=by
    have:1/(2*Y^2) ≤ 1/72:=by
     rw[ħ (by positivity) (by norm_num)]; nlinarith
    linarith
   calc Ù (1/(2*Y^2)) ≤ Ù (Ñ 2):=Ŏ.mpr h72
    _=2:=ϛ (by norm_num)
  have hW:=akl (by linarith:(3:ℝ) ≤ Y) t
  have hw2:Ù (-(2/Y^2)*t^2)=Ù (-(t^2/Y^2))*w t:=by
   rw[hw, ←  Į]; congr 1; ring
  set E2:=Ù (-(2/Y^2)*t^2)
  have hE2:0 ≤ E2:=by positivity
  calc (‖s-1‖/‖s+1‖*‖ć X s‖*Ù (((1/2)^2-t^2)/Y^2))^2
     ≤  (1*‖ć X s‖*Ù (((1/2)^2-t^2)/Y^2))^2:=by gcongr
   _=‖ć X s‖^2*Ù (((1/2)^2-t^2)/Y^2)^2:=by ring
   _ ≤ (2*(D^2*(|t|+3)^((33:ℝ)/100)*‖B t‖^2)+2)*(2*E2):=by
       have a4s:‖ć X s‖^2 ≤ 2*(D^2*(|t|+3)^((33:ℝ)/100)*‖B t‖^2)+2:=by
        have:=ą hz2 (ĩ ‖B t‖)
        linarith
       exact Ď a4s hE (by positivity) (by positivity)
   _ = 2 * (2*D^2*(((|t|+3)^((33:ℝ)/100)*Ù (-(t^2/Y^2)))*
         (‖B t‖^2*w t)))+2*(2*E2):=by rw[hw2]; ring
   _ ≤ _:=by
       have h:=ą hW (by positivity:(0:ℝ) ≤ ‖B t‖^2*w t)
       have h2:=î h (by positivity:(0:ℝ) ≤ 2*(2*D^2))
       linarith
 have ax0:Þ (λ t ↦ ‖B t‖^2*w t):=by
  have Z:∀ t,‖B t‖^2 ≤ (X:ℝ)^2:=by
   intro t
   apply Ĉ (ċ _)
   rw[show B t=ł X ((1/2:ℂ)+t *I) from (𝓬 X t).symm]
   exact 𝓚 (by simp)
  refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul
   ((X:ℝ)^2)) ?_ (Ż (λ t ↦ ?_))
  ·apply kk
   simp only[hMt,hw,ű]
   fun_prop
  ·rw[Ě,ġ (by positivity)]
   simp only[hw]
   exact ą (Z t) (by positivity)
 have a0q:Þ (λ t:ℝ ↦ Ù (-(2/Y^2)*t^2)):=
  Ῑ (by positivity)
 obtain ⟨K,ya,hK⟩:=y2 X (by linarith:(1:ℝ) ≤ Y)
 have a0r:Þ (λ t:ℝ ↦ ‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2):=by
  refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul K)
   ?_ (Ż (λ t ↦ ?_))
  ·apply kk
   apply Continuous.pow
   apply Continuous.norm
   have:â (λ t:ℝ ↦ ((1/2:ℝ):ℂ)+t *I):=by fun_prop
   exact ma.mpr (λ t ↦ (𝖑 X Y (by simp; norm_num)).continuousAt.comp
    this.continuousAt)
  ·rw[Ě,ġ (by positivity)]
   have:=hK ((1/2:ℝ)+t *I) (by simp; norm_num) (by simp; norm_num)
   simp only[add_im,ā,mul_im,ð,I_im,ĝ,I_re,ê,ŵ,
    ϟ] at this
   calc _ ≤ K*Ù (-(t^2/Y^2)):=this
    _=_:=by congr 2; ring
 have hmv:=𝓨 (Icc 1 X) (λ n U ↦ (ē.mp U).1)
  (λ n ↦ ((((Ἤ n:ℤ):ℝ)*(1/å n):ℝ):ℂ)) hY
 have bed:∫ t,‖B t‖^2*w t ≤ å π*(3*Y*(1+Ñ X)+18*X):=by
  refine hmv.trans ?_
  apply î _ (ϒ _)
  have hb:∀ n∈Icc 1 X,‖((((Ἤ n:ℤ):ℝ)*(1/å n):ℝ):ℂ)‖^2*
    (3*Y+18*n) ≤ 3*Y*(1/(n:ℝ))+18:=by
   intro n U
   rw[ē] at U
   have t6:(0:ℝ)<n:=by exact_mod_cast U.1
   rw[Ĺ,Ě,é,ŝ,ἀ,ᾞ,
    ᾲ t6.le]
   have hmu:(((Ἤ n:ℤ):ℝ))^2 ≤ 1:=by
    have:=𝔧 (n:=n)
    have h':|((Ἤ n:ℤ):ℝ)| ≤ 1:=by exact_mod_cast this
    nlinarith[Ŕ ((Ἤ n:ℤ):ℝ),é ((Ἤ n:ℤ):ℝ)]
   calc _ ≤ 1*(1/(n:ℝ))*(3*Y+18*n):=by gcongr
    _=3*Y*(1/(n:ℝ))+18:=by field_simp
  refine (đ hb).trans (le_of_eq_of_le (by rw[ἁ,
    ←  Ħ,ķ,Ὤ,Ł]) ?_)
  have hH:∑ n∈Icc 1 X,1/(n:ℝ) ≤ 1+Ñ X:=by
   have h:=nb X
   have e:((č X:ℚ):ℝ)=∑ n∈Icc 1 X,1/(n:ℝ):=by
    rw[č, ←  Ὡ,ᾅ]
    push_cast
    refine û (by simp) (λ i _ ↦ ?_)
    ring
   rw[ ←  e]; exact_mod_cast h
  simp only[oo]
  nlinarith
 set C:=2*D^2*(2*Y)^((33:ℝ)/100) with hC
 have hI1:Þ (λ t ↦ 2*(C*(‖B t‖^2*w t))):=(ax0.const_mul C).const_mul 2
 have J:Þ (λ t:ℝ ↦ 2*(2*Ù (-(2/Y^2)*t^2))):=
  (a0q.const_mul 2).const_mul 2
 have G:∫ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2 ≤ 
   ∫ t:ℝ,(2*(C*(‖B t‖^2*w t))+2*(2*Ù (-(2/Y^2)*t^2))):=
  integral_mono a0r (hI1.add J) wu
 rw[integral_add hI1 J] at G
 simp only[ù] at G
 have hg:=z0 xd 2 (by norm_num)
 have hL:ģ (Ĭ X Y) (1/2)=∫ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2:=by
  unfold ģ; push_cast; rfl
 rw[hL]
 refine G.trans ?_
 have hP:0 ≤ (2*Y)^((33:ℝ)/100):=by positivity
 have hS:=ϒ π
 have a0s:0 ≤ Ñ X:=rh X
 calc 2*(2*D^2*(2*Y)^((33:ℝ)/100)*∫ t,‖B t‖^2*w t)+
       2*(2*∫ t:ℝ,Ù (-(2/Y^2)*t^2))
   ≤ 2 * (2*D^2*(2*Y)^((33:ℝ)/100)*
       (å π*(3*Y*(1+Ñ X)+18*X)))+2*(2*(2*Y)):=by
       gcongr
  _ = (4*å π*D^2)*((2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X))
        + 8*Y:=by ring
  _ ≤ _:=by
      have hQ:0 ≤ (2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X):=by positivity
      have bee:1 ≤ å π:=by
       rw[show (1:ℝ)=å 1 by simp]
       exact ϝ (by linarith[ᾝ])
      have hk:1 ≤ D^2:=by nlinarith
      have h1:4*å π*D^2 ≤ 8*å π*D^2+4:=by nlinarith
      have h2:8 ≤ 8*å π*D^2+4:=by nlinarith
      nlinarith[ą h1 hQ,ą h2 xd.le]
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma aqh {n:ℕ} (z:1 ≤ n) (u t:ℝ):
  1/(n:ℂ)^((u:ℂ)+t *I)=(((n:ℝ)^(-u):ℝ):ℂ)*ű t n:=by
 have k:(0:ℝ)<n:=by exact_mod_cast z
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ᾯ _ _ j]
 have B:(n:ℂ)^(u:ℂ)=(((n:ℝ)^u:ℝ):ℂ):=by
  rw[𝕻 k.le]; push_cast; rfl
 have A:(n:ℂ)^((t:ℂ)*I)=ϙ (((t *Ñ n:ℝ):ℂ)*I):=by
  rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ῗ k.le]
  congr 1; push_cast; ring
 rw[B,A,Ἶ k.le]
 unfold ű
 have D:((((n:ℝ)^u:ℝ)):ℂ)≠0:=by
  exact_mod_cast (Ἆ k u).ne'
 rw[neg_mul,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝓞 {X:ℕ} (hX:1 ≤ X) {Y:ℝ} (hY:6 ≤ Y) {u:ℝ} (hu:1<u):
  Þ (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2))∧
  ∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2) ≤ 
   2*å π*(18+3*Y/X)*(1+1/(2*u-2))^4+2:=by
 have xd:0<Y:=by linarith
 have hX0:(0:ℝ)<X:=by exact_mod_cast hX
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with H
 have O:Þ w:=Ῑ (by positivity)
 set D:ℕ → ℝ:=λ n ↦ (n.divisors.card:ℝ)*(n:ℝ)^(-u) with hD
 have hD0:∀ n,0 ≤ D n:=λ n ↦ by simp only[hD]; positivity
 have G:ä D:=by
  refine summable_of_sum_range_le hD0 (c:=(1+1/(u-1))^2) (λ Z ↦ ?_)
  have h:=an9 hu Z
  calc ∑ n∈Ó Z,D n ≤ ∑ n∈Icc 1 Z,D n:=by
        rw[sw]
        have:∑ n∈Ico 0 Z,D n=D 0+∑ n∈Ico 1 Z,D n:=by
         rcases ό Z with L | Q
         ·subst L; simp[hD]
         ·rw[pd Q]
        rw[this]
        have a4t:D 0=0:=by simp[hD]
        rw[a4t,ϟ]
        exact Ŷ (λ n E ↦ by
         simp only[Ἳ,ē] at E ⊢; omega) (λ n _ _ ↦ hD0 n)
   _=_:=rfl
   _ ≤ _:=h
 set a:ℕ → ℝ → ℂ:=λ n t ↦ (Ź X n:ℂ)/(n:ℂ)^((u:ℂ)+t *I) with ha
 have wm:∀ t:ℝ,1<((u:ℂ)+t *I).re:=λ t ↦ by simp; exact hu
 have zv:∀ t:ℝ,ć X ((u:ℂ)+t *I)=∑' n,a n t:=λ t ↦ 𝓷 (wm t) X
 have B:∀ n t,‖a n t‖ ≤ D n:=by
  intro n t
  rcases ό n with L | Q
  ·subst L
   have:((u:ℂ)+t *I)≠0:=λ h ↦ by have:=ĸ Ἲ h; simp at this; linarith
   simp[ha,o7 this,hD]
  ·simp only[ha,hD]
   rw[ź,ó Q,Ĺ,Ě]
   have hc:=ᾓ hX Q
   have tu:((u:ℂ)+t *I).re=u:=by simp
   rw[tu,Ἶ (by positivity), ←  ᾃ]
   gcongr
 have a4u:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)‖ ≤ ∑' n,D n:=by
  intro t
  rw[zv]
  exact (ᾡ (ὖ (λ _ ↦ ċ _)
   (λ n ↦ B n t) G)).trans (𝕱 (λ n ↦ B n t)
    (ὖ (λ _ ↦ ċ _) (λ n ↦ B n t) G) G)
 have wv:â (λ t:ℝ ↦ ć X ((u:ℂ)+t *I)):=by
  apply ma.mpr
  intro t
  have te:(u:ℂ)+t *I≠1:=λ h ↦ by
   have:=ĸ Ἲ h; simp at this; linarith
  have hc:â (λ t:ℝ ↦ (u:ℂ)+t *I):=by fun_prop
  exact (𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).continuousAt
   (ᾁ.mem_nhds te) |>.comp (f:=λ t:ℝ ↦ (u:ℂ)+t *I) hc.continuousAt
 have J:Þ (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2*w t):=by
  refine Integrable.mono' (O.const_mul ((∑' n,D n)^2)) ?_
   (Û (λ t ↦ ?_))
  ·exact ((wv.norm.pow 2).mul (by simp only[H]; fun_prop)).aestronglyMeasurable
  ·rw[Ě,ġ (by simp only[H]; positivity)]
   exact ą (Ĉ (ċ _) (a4u t) 2)
    (by simp only[H]; positivity)
 refine ⟨J, ?_⟩
 set ε:ℝ:=1/(2*Y) with hε
 have a4v:0<ε:=by positivity
 obtain ⟨Z,hZ⟩:∃ Z:ℕ,∑' k,D (k+Z) ≤ ε:=by
  have:=(tendsto_sum_nat_add D).eventually (Iic_mem_nhds a4v)
  obtain ⟨Z,hZ⟩:=this.exists
  exact ⟨Z,hZ⟩
 set P:ℝ → ℂ:=λ t ↦ ∑ n∈Ico 1 Z,((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)*ű t n with hP
 have hPa:∀ t:ℝ,P t=∑ n∈Ó Z,a n t:=by
  intro t
  rw[sw]
  rcases ό Z with L | Q
  ·subst L; simp[hP]
  rw[pd Q]
  have L:a 0 t=0:=by
   have:((u:ℂ)+t *I)≠0:=λ h ↦ by have:=ĸ Ἲ h; simp at this; linarith
   simp[ha,o7 this]
  rw[L,ϟ]
  refine û rfl (λ n E ↦ ?_)
  rw[Ἳ] at E
  simp only[ha]
  rw[ᾮ,aqh E.1]
  push_cast; ring
 have yc:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)-P t‖ ≤ ε:=by
  intro t
  have hsa:ä (λ n ↦ a n t):=
   (ὖ (λ _ ↦ ċ _) (λ n ↦ B n t) G).of_norm
  have e:=hsa.sum_add_tsum_nat_add Z
  rw[zv,hPa, ←  e,𝕾]
  have hsn:ä (λ k ↦ ‖a (k+Z) t‖):=
   ὖ (λ _ ↦ ċ _) (λ k ↦ B (k+Z) t)
    ((ά Z).mpr G)
  exact (ᾡ hsn).trans ((hsn.tsum_le_tsum (λ k ↦ B (k+Z) t)
   ((ά Z).mpr G)).trans hZ)
 have hmv:=𝓨 (Ico 1 Z) (λ n E ↦ (Ἳ.mp E).1)
  (λ n ↦ ((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)) hY
 have a0t:∑ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ 
   (18+3*Y/X)*(1+1/(2*u-2))^4:=by
  have hb:∀ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ 
    (18+3*Y/X)*((n.divisors.card:ℝ)^2*(n:ℝ)^(-(2*u-1))):=by
   intro n E
   rw[Ἳ] at E
   have t6:(0:ℝ)<n:=by exact_mod_cast E.1
   rw[Ĺ,Ě,é,ŝ]
   by_cases K:n ≤ X
   ·rw[ᾔ E.1 K]; simp; positivity
   push Not at K
   have hc:=ᾓ hX E.1
   have hc2:Ź X n^2 ≤ (n.divisors.card:ℝ)^2:=by
    rw[ ←  é]; exact Ĉ (Ŕ _) hc 2
   have V:((n:ℝ)^(-u))^2=(n:ℝ)^(-(2*u-1))*(n:ℝ)⁻¹:=by
    rw[ ←  ϊ, ←  Ε t6.le, ←  o2, ←  œ t6]
    congr 1; push_cast; ring
   have a4w:(X:ℝ)<n:=by exact_mod_cast K
   have hinv:(n:ℝ)⁻¹*(3*Y+18*n) ≤ 18+3*Y/X:=by
    have e:(n:ℝ)⁻¹*(3*Y+18*n)=3*Y/n+18:=by field_simp
    rw[e]
    have:3*Y/n ≤ 3*Y/X:=Ş (by positivity) hX0 a4w.le
    linarith
   have zc:0 ≤ (n:ℝ)^(-(2*u-1)):=by positivity
   calc Ź X n^2*((n:ℝ)^(-u))^2*(3*Y+18*n)
     = Ź X n^2*(n:ℝ)^(-(2*u-1))*((n:ℝ)⁻¹*(3*Y+18*n)):=by
         rw[V]; ring
    _ ≤ (n.divisors.card:ℝ)^2*(n:ℝ)^(-(2*u-1))*(18+3*Y/X):=by
        gcongr
    _=_:=by ring
  refine (đ hb).trans ?_
  rw[ ←  Ħ]
  gcongr
  have h:=ai1 (σ:=2*u-1) (by linarith) Z
  rw[show 2*u-1-1=2*u-2 by ring] at h
  refine ī ?_ h
  exact Ŷ (λ n E ↦ by
   simp only[Ἳ,ē] at E ⊢; omega) (λ n _ _ ↦ by positivity)
 have a4x:∀ t:ℝ,‖P t‖ ≤ ∑ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖:=by
  intro t
  refine (ŀ _ _).trans (đ (λ n _ ↦ ?_))
  rw[ĉ]
  have:‖ű t n‖=1:=by
   unfold ű; rw[ ←  ofReal_neg]; exact k9 _
  rw[this,ĝ]
 have ax1:â P:=by simp only[hP,ű]; fun_prop
 have a0u:Þ (λ t ↦ ‖P t‖^2*w t):=by
  refine Integrable.mono' (O.const_mul ((∑ n∈Ico 1 Z,
   ‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖)^2)) ?_ (Û (λ t ↦ ?_))
  ·exact ((ax1.norm.pow 2).mul (by simp only[H]; fun_prop)).aestronglyMeasurable
  ·rw[Ě,ġ (by simp only[H]; positivity)]
   exact ą (Ĉ (ċ _) (a4x t) 2)
    (by simp only[H]; positivity)
 have wu:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t ≤ 2*(‖P t‖^2*w t)+2*ε^2*w t:=by
  intro t
  have h1:‖ć X ((u:ℂ)+t *I)‖ ≤ ‖P t‖+ε:=by
   have:=norm_le_insert' (ć X ((u:ℂ)+t *I)) (P t)
   linarith[yc t]
  have hw0:0 ≤ w t:=by simp only[H]; positivity
  have h2:‖ć X ((u:ℂ)+t *I)‖^2 ≤ 2*‖P t‖^2+2*ε^2:=by
   nlinarith[ċ (ć X ((u:ℂ)+t *I)),ċ (P t),ĩ (‖P t‖-ε)]
  nlinarith
 have hI1:Þ (λ t:ℝ ↦ 2*(‖P t‖^2*w t)):=a0u.const_mul 2
 have W:Þ (λ t:ℝ ↦ 2*ε^2*w t):=O.const_mul (2*ε^2)
 have hI:∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t ≤ 
   ∫ t:ℝ,(2*(‖P t‖^2*w t)+2*ε^2*w t):=integral_mono J (hI1.add W) wu
 rw[integral_add hI1 W,ù,ù] at hI
 have hw2:∫ t:ℝ,w t ≤ 2*Y:=by
  have:=z0 xd 1 ì
  simpa [H] using this
 have bef:2*ε^2*(2*Y) ≤ 1:=by
  rw[hε]; field_simp; nlinarith
 calc ∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t
        ≤  (2*∫ t:ℝ,‖P t‖^2*w t)+2*ε^2*(∫ t:ℝ,w t):=hI
  _ ≤ 2*(å π*((18+3*Y/X)*(1+1/(2*u-2))^4))+2*ε^2*(2*Y):=by
      gcongr
      exact hmv.trans (î a0t (ϒ _))
  _ ≤ _:=by
      have:0 ≤ å π*((18+3*Y/X)*(1+1/(2*u-2))^4):=by positivity
      nlinarith
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma y3 {T:ℝ} (j:1<T):T^(1/Ñ T)=Ù 1:=by
 have k:0<T:=by linarith
 rw[ἂ k]
 congr 1
 have:Ñ T≠0:=(ϑ j).ne'
 field_simp
lemma ah4 {T M k D u:ℝ} (X:Ù 1 ≤ T) (hM:1 ≤ M)
  (N:0 ≤ k) (S:0 ≤ D)
  (h1:k ≤ M*T^((133:ℝ)/100)*Ñ T^4) (h2:D ≤ M*Ñ T^4)
  (x8:1/2 ≤ u) (V:u ≤ 1+1/Ñ T):
  k^((1+1/Ñ T-u)/(1+1/Ñ T-1/2))*
   D^((u-1/2)/(1+1/Ñ T-1/2)) ≤ 
   Ù 3*M*Ñ T^4*T^((133:ℝ)/50*(1-u)):=by
 set L:=Ñ T with Z
 have E:1<T:=ἰ (by have:=ϓ 1; linarith) X
 have U:0<T:=by linarith
 have hL1:1 ≤ L:=by rw[Z, ←  ᾀ 1]; exact ĥ (ĳ 1) X
 set b:=1+1/L with H
 have hbh : 1 / 2 ≤ b - 1 / 2 := by rw[H]; have:0<1/L:=by positivity
                                    linarith
 set θ1:=(b-u)/(b-1/2) with Y
 set θ2:=(u-1/2)/(b-1/2) with W
 have K:0<b-1/2:=by linarith
 have O:0 ≤ θ1:=Ū (by linarith) K.le
 have P:0 ≤ θ2:=Ū (by linarith) K.le
 have q:θ1+θ2=1:=by
  rw[Y,W, ←  add_div,show b-u+(u-1/2)=b-1/2 by ring,div_self K.ne']
 have G:0<M*L^4:=by positivity
 have hA:k^θ1 ≤ (M*L^4)^θ1*(T^((133:ℝ)/100))^θ1:=by
  rw[ ←  Ϝ G.le (by positivity)]
  exact ϲ N (by linarith[show M*T^((133:ℝ)/100)*L^4=
   M*L^4*T^((133:ℝ)/100) by ring]) O
 have hB:D^θ2 ≤ (M*L^4)^θ2:=ϲ S h2 P
 have Q:θ1 ≤ 2*(1-u)+2/L:=by
  rw[Y,ĕ K]
  have h0:0 ≤ 1-u+1/L:=by rw[H] at V; linarith
  have hp:0 ≤ (1-u+1/L)*(2/L):=Ģ h0 (by positivity)
  have e:(2*(1-u)+2/L)*(b-1/2)=(1-u+1/L)+(1-u+1/L)*(2/L):=by
   rw[H]; ring
  rw[e]
  have e2:b-u=1-u+1/L:=by rw[H]; ring
  rw[e2]; linarith
 have as8:(T^((133:ℝ)/100))^θ1 ≤ Ù 3*T^((133:ℝ)/50*(1-u)):=by
  rw[ ←  Ε U.le]
  calc T^((133:ℝ)/100*θ1) ≤ T^((133:ℝ)/50*(1-u)+(133/50)*(1/L)):=by
        apply ĺ E.le
        have:=î Q (by norm_num:(0:ℝ) ≤ 133/100)
        have e:(133:ℝ)/100*(2*(1-u)+2/L)=133/50*(1-u)+133/50*(1/L):=by
         ring
        linarith
   _ = T^((133:ℝ)/50*(1-u))*(T^(1/L))^((133:ℝ)/50):=by
       rw[œ U, ←  Ε U.le]; ring_nf
   _ = T^((133:ℝ)/50*(1-u))*Ù ((133:ℝ)/50):=by
       rw[Z,y3 E, ←  Real.exp_mul]; ring_nf
   _ ≤ T^((133:ℝ)/50*(1-u))*Ù 3:=by
       gcongr; norm_num
   _=_:=by ring
 calc k^θ1*D^θ2 ≤ ((M*L^4)^θ1*(T^((133:ℝ)/100))^θ1)*(M*L^4)^θ2:=
       Ď hA hB (by positivity) (by positivity)
  _ = (M*L^4)^(θ1+θ2)*(T^((133:ℝ)/100))^θ1:=by
      rw[œ G]; ring
  _=M*L^4*(T^((133:ℝ)/100))^θ1:=by rw[q,Ϸ]
  _ ≤ M*L^4*(Ù 3*T^((133:ℝ)/50*(1-u))):=by gcongr
  _=_:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma 𝖗 (X:ℕ) {Y:ℝ} (q:1 ≤ Y) {σ:ℝ} (E:1/4 ≤ σ) (D:σ ≤ 2):
  Þ (λ t:ℝ ↦ ‖Ĭ X Y ((σ:ℂ)+t *I)‖^2):=by
 obtain ⟨K,F,z⟩:=y2 X q
 have B:0<Y:=by linarith
 refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul K)
  ?_ (Û (λ t ↦ ?_))
 ·apply kk
  apply Continuous.pow
  apply Continuous.norm
  have hc:â (λ t:ℝ ↦ (σ:ℂ)+t *I):=by fun_prop
  exact ma.mpr (λ t ↦ (𝖑 X Y (by simp; linarith)).continuousAt.comp
   (f:=λ t:ℝ ↦ (σ:ℂ)+t *I) hc.continuousAt)
 ·rw[Ě,ġ (by positivity)]
  have:=z ((σ:ℂ)+t *I) (by simp; linarith) (by simp; linarith)
  have j:((σ:ℂ)+t *I).im=t:=by simp
  rw[j] at this
  calc _ ≤ K*Ù (-(t^2/Y^2)):=this
   _=_:=by congr 2; ring
lemma aoi (X:ℕ) {Y:ℝ} (j:1 ≤ Y):∃ M:ℝ,∀ s:ℂ,1/4 ≤ s.re → s.re ≤ 2 → 
  ‖Ĭ X Y s‖ ≤ M:=by
 obtain ⟨K,u,g⟩:=y2 X j
 refine ⟨å K,λ s q k ↦ ?_⟩
 have h:=g s q k
 have d:Ù (-(s.im^2/Y^2)) ≤ 1:=by
  rw[ῤ]; have:0 ≤ s.im^2/Y^2:=by positivity
  linarith
 have:‖Ĭ X Y s‖^2 ≤ K:=h.trans (by nlinarith)
 exact 𝕵 this
lemma alr {X:ℕ} (C:1 ≤ X) {Y:ℝ} (L:6 ≤ Y) {b:ℝ} (q:1<b) (B:b ≤ 2):
  ģ (Ĭ X Y) b ≤ 2*(2*å π*(18+3*Y/X)*(1+1/(2*b-2))^4+2):=by
 have M:0<Y:=by linarith
 obtain ⟨j,F⟩:=𝓞 C L q
 have D:∀ t:ℝ,‖Ĭ X Y ((b:ℂ)+t *I)‖^2 ≤ 
   2*(‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
  intro t
  set s:ℂ:=(b:ℂ)+t *I with k
  have A:s.re=b:=by simp[k]
  have z:s.im=t:=by simp[k]
  have J:s≠1:=by intro h; have:=ĸ Ἲ h; rw[A] at this; simp at this; linarith
  rw[ᾉ J,ĉ,ĉ,𝖚,A,z,ź]
  have G:0<‖s+1‖:=Ἧ.mpr (λ h ↦ by
   have:=ĸ Ἲ h; simp[k] at this; linarith)
  have H:‖s-1‖/‖s+1‖ ≤ 1:=by
   rw[ō G]; exact 𝖘 (by rw[A]; linarith)
  have N:Ù ((b^2-t^2)/Y^2)^2 ≤ 2*Ù (-(1/Y^2)*t^2):=by
   rw[ ←  Ο]
   have e:((2:ℕ):ℝ)*((b^2-t^2)/Y^2)=
     2*b^2/Y^2+(-(1/Y^2)*t^2+-(t^2/Y^2)):=by
    push_cast; field_simp; ring
   rw[e,Į,Į]
   have O:Ù (2*b^2/Y^2) ≤ 2:=by
    have K:=ὠ
    have:2*b^2/Y^2 ≤ Ñ 2:=by
     have:2*b^2/Y^2 ≤ 8/36:=by
      rw[ħ (by positivity) (by norm_num)]; nlinarith
     linarith
    calc _ ≤ Ù (Ñ 2):=Ŏ.mpr this
     _=2:=ϛ (by norm_num)
   have Q:Ù (-(t^2/Y^2)) ≤ 1:=by
    rw[ῤ]; have:0 ≤ t^2/Y^2:=by positivity
    linarith
   have P:=ĳ (-(1/Y^2)*t^2)
   calc Ù (2*b^2/Y^2)*(Ù (-(1/Y^2)*t^2)*Ù (-(t^2/Y^2)))
      ≤  2*(Ù (-(1/Y^2)*t^2)*1):=by gcongr
    _=_:=by ring
  calc (‖s-1‖/‖s+1‖*‖ć X s‖*Ù ((b^2-t^2)/Y^2))^2
     ≤  (1*‖ć X s‖*Ù ((b^2-t^2)/Y^2))^2:=by gcongr
   _=‖ć X s‖^2*Ù ((b^2-t^2)/Y^2)^2:=by ring
   _ ≤ ‖ć X s‖^2*(2*Ù (-(1/Y^2)*t^2)):=by gcongr
   _=_:=by ring
 unfold ģ
 calc ∫ t:ℝ,‖Ĭ X Y ((b:ℂ)+t *I)‖^2
    ≤  ∫ t:ℝ,2*(‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=
       integral_mono (𝖗 X (by linarith) (by linarith) B) (j.const_mul 2) D
  _ = 2*∫ t:ℝ,‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2):=
      ù _ _
  _ ≤ _:=by gcongr
lemma arz {X:ℕ} {Y:ℝ} (Q:0<Y) {s:ℂ} (N:0 ≤ s.re) (_:s.re ≤ 6)
  (k:6 ≤ |s.im|) (D:|s.im| ≤ Y):‖ć X s‖^2 ≤ 15*‖Ĭ X Y s‖^2:=by
 have L:s≠1:=by intro h; rw[h] at k; simp at k; linarith
 rw[ᾉ L,ĉ,ĉ,𝖚,ź]
 have J:6 ≤ ‖s-1‖:=by
  have:=ň (s-1); simp at this; linarith
 have A:0<‖s+1‖:=ἰ (by linarith) ((𝖘 N).trans' J)
 have B:3/4 ≤ ‖s-1‖/‖s+1‖:=by
  rw[Ĥ A]
  have:‖s+1‖ ≤ ‖s-1‖+2:=by
   calc ‖s+1‖=‖(s-1)+2‖:=by ring_nf
    _ ≤ ‖s-1‖+‖(2:ℂ)‖:=Ś _ _
    _=‖s-1‖+2:=by norm_num
  linarith
 have H:Ù (-1) ≤ Ù ((s.re^2-s.im^2)/Y^2):=by
  apply Ŏ.mpr
  have:s.im^2 ≤ Y^2:=by rw[ ←  é]; exact Ĉ (Ŕ _) D 2
  rw[Ĥ (by positivity)]; nlinarith[ĩ s.re]
 have V:Ù (-1)*Ù 1=1:=by rw[ ←  Į]; simp
 have G:Ù 1<2.7182818286:=ὣ
 have O:0<Ù (-1):=ĳ _
 set q:=‖s-1‖/‖s+1‖*Ù ((s.re^2-s.im^2)/Y^2)
 have P:3/4*Ù (-1) ≤ q:=Ď B H O.le (by positivity)
 have K:1 ≤ 15*q^2:=by
  have U:(3/4*Ù (-1))^2 ≤ q^2:=Ĉ (by positivity) P 2
  have S:1 ≤ 15*(3/4*Ù (-1))^2:=by
   have:Ù (-1)=1/Ù 1:=by rw[ὸ,ώ]
   rw[this]
   rw[show 15*(3/4*(1/Ù 1))^2=135/16/Ù 1^2 by field_simp; ring]
   rw[Ĥ (by positivity)]
   nlinarith[ĳ 1]
  linarith
 calc ‖ć X s‖^2 ≤ 15*q^2*‖ć X s‖^2:=by nlinarith[ĩ ‖ć X s‖]
  _=_:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma Ὧ {T:ℝ} (d:Ù 8 ≤ T):2980 ≤ T∧8 ≤ Ñ T:=by
 have j:(2980:ℝ) ≤ Ù 8:=by
  have:=ϓ 1
  have e:Ù 8=Ù 1^8:=by rw[ ←  Ο]; norm_num
  have k:(2.7182818283:ℝ)<Ù 1:=ᾢ
  rw[e]
  calc (2980:ℝ) ≤ 2.7182818283^8:=by norm_num
   _ ≤ Ù 1^8:=by gcongr
 refine ⟨j.trans d, ?_⟩
 rw[ ←  ᾀ 8]
 exact ĥ (ĳ 8) d
lemma aoj {T:ℝ} (E:Ù 8 ≤ T):
  (2*(T+10))^((33:ℝ)/100)*(3*(T+10)*(1+Ñ (⌈T⌉₊:ℕ))+18*(⌈T⌉₊:ℕ))
   + (T+10) ≤ 110*T^((133:ℝ)/100)*Ñ T^4:=by
 obtain ⟨B,F⟩:=Ὧ E
 set L:=Ñ T
 have x:0<T:=by linarith
 have M:(T:ℝ) ≤ (⌈T⌉₊:ℕ):=Ϡ T
 have C:((⌈T⌉₊:ℕ):ℝ)<T+1:=ἳ x.le
 have k:(0:ℝ)<(⌈T⌉₊:ℕ):=by linarith
 have G:Ñ (⌈T⌉₊:ℕ) ≤ 2*L:=by
  have A:Ñ (⌈T⌉₊:ℕ) ≤ Ñ (T^2):=ĥ k (by nlinarith)
  rw[ń] at A; push_cast at A; linarith
 have H:2*(T+10) ≤ 4*T:=by linarith
 have D:(2*(T+10))^((33:ℝ)/100) ≤ 2*T^((33:ℝ)/100):=by
  calc (2*(T+10))^((33:ℝ)/100) ≤ (4*T)^((33:ℝ)/100):=
        ϲ (by positivity) H (by norm_num)
   _=(4:ℝ)^((33:ℝ)/100)*T^((33:ℝ)/100):=Ϝ (by norm_num) x.le
   _ ≤ 2*T^((33:ℝ)/100):=by
       gcongr
       calc (4:ℝ)^((33:ℝ)/100) ≤ (4:ℝ)^((1:ℝ)/2):=
             ĺ (by norm_num) (by norm_num)
        _ = 2:=by
            rw[show (4:ℝ)=2^(2:ℝ) by norm_num, ←  Ε (by norm_num)]; norm_num
 have J:3*(T+10)*(1+Ñ (⌈T⌉₊:ℕ))+18*(⌈T⌉₊:ℕ) ≤ 54*T*L:=by
  have N:0 ≤ Ñ (⌈T⌉₊:ℕ):=rh _
  nlinarith
 have q:T^((33:ℝ)/100)*T=T^((133:ℝ)/100):=by
  rw[ ←  Real.rpow_add_one x.ne']; norm_num
 have f:T ≤ T^((133:ℝ)/100):=by
  calc T=T^(1:ℝ):=(Ϸ T).symm
   _ ≤ _:=ĺ (by linarith) (by norm_num)
 have K:L ≤ L^4:=by
  have Q:1 ≤ L^3:=Β (by linarith)
  nlinarith
 have O:0 ≤ T^((33:ℝ)/100):=by positivity
 calc _ ≤ 2*T^((33:ℝ)/100)*(54*T*L)+2*T:=
       Ŝ (Ď D J (by positivity) (by positivity)) (by linarith)
  _=108*(T^((33:ℝ)/100)*T)*L+2*T:=by ring
  _ ≤ 108*T^((133:ℝ)/100)*L+2*T^((133:ℝ)/100)*L:=by
      rw[q]; nlinarith[f,show (1:ℝ) ≤ L by linarith]
  _=110*T^((133:ℝ)/100)*L:=by ring
  _ ≤ _:=by gcongr
lemma aok {L Y X:ℝ} (F:8 ≤ L) (C:0<X) (f:3*Y/X ≤ 6) (E:0 ≤ Y):
  2*(2*å π*(18+3*Y/X)*(1+L/2)^4+2) ≤ 197*L^4:=by
 have d:(1+L/2)^4 ≤ L^4:=Ĉ (by positivity) (by linarith) 4
 have j:å π ≤ 2:=by
  rw[show (2:ℝ)=å 4 by rw[show (4:ℝ)=2^2 by norm_num,ϰ (by norm_num)]]
  exact ϝ (by linarith[ᾜ])
 have z:1 ≤ L^4:=Β (by linarith)
 have D:0 ≤ 3*Y/X:=by positivity
 have B:2*å π*(18+3*Y/X) ≤ 2*2*24:=
  Ď (by linarith) (by linarith) (by positivity) (by norm_num)
 have g:2*å π*(18+3*Y/X)*(1+L/2)^4 ≤ (2*2*24)*L^4:=
  Ď B d (by positivity) (by norm_num)
 linarith
set_option maxHeartbeats 2000000 in
lemma akp (criticalBound : Analysis.CriticalGrowth) :∃ C0:ℝ,0<C0∧∀ T:ℝ,Ù 8 ≤ T → ∀ u B P:ℝ,
  1/2 ≤ u → u ≤ 6 → B ≤ P → (6 ≤ B∨P ≤ -6) → -(T+4) ≤ B → P ≤ T+4 → 
  ∫ t in B..P,‖ć ⌈T⌉₊ ((u:ℂ)+t *I)‖^2 ≤ 
   C0*Ñ T^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
 obtain ⟨K1,a40,hK1⟩:=ah3 criticalBound
 set M:ℝ:=110*K1+197 with hM
 have w6:1 ≤ M:=by rw[hM]; linarith
 have a0y:197 ≤ M:=by rw[hM]; linarith
 refine ⟨15*Ù 3*M+300,by positivity, ?_⟩
 intro T hT u B P x8 hu2 G y8 ht1 ht2
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 set X:ℕ:=⌈T⌉₊ with atu
 set Y:ℝ:=T+10 with N
 have ua:0<T:=by linarith
 have hX1:(T:ℝ) ≤ X:=Ϡ T
 have hX:1 ≤ X:=by
  have:(1:ℝ) ≤ X:=by linarith
  exact_mod_cast this
 have hY6:6 ≤ Y:=by rw[N]; linarith
 have xd:0<Y:=by linarith
 have ug:0<L:=by linarith
 have a0z:1 ≤ max 1 (T^((133:ℝ)/50*(1-u))):=ğ _ _
 have hL4:0 ≤ L^4:=by positivity
 have V:∀ t∈ἇ B P,6 ≤ |t|∧|t| ≤ T+4:=by
  intro t D
  rw[Ἷ G] at D
  rcases y8 with h | h
  ·rw[Ċ (by linarith[D.1])]; constructor <;> linarith[D.1,D.2]
  ·rw[Ϟ (by linarith[D.2])]; constructor <;> linarith[D.1,D.2]
 have wv:è (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2) (ἇ B P):=by
  have hc:â (λ t:ℝ ↦ (u:ℂ)+t *I):=by fun_prop
  have wd:𝔦 (λ t:ℝ ↦ (u:ℂ)+t *I) (ἇ B P) ({1}ᶜ:Set ℂ):=by
   intro t D h
   simp only[rq] at h
   have:=ĸ Complex.im h; simp at this
   have:=(V t D).1; rw[‹t=0›] at this; simp at this; linarith
  exact (((𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hc.continuousOn wd).norm).pow 2
 have atv:ø (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2) Ė B P:=
  wv.intervalIntegrable
 rcases ų (1+1/L) u with Z | Z
 ·
  obtain ⟨Q,hbd⟩:=𝓞 hX hY6 (show 1<u by
   have:0<1/L:=by positivity
   linarith)
  have wu:∀ t∈ἇ B P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
   intro t D
   have h:=V t D
   have hw:Ù (-1) ≤ Ù (-(1/Y^2)*t^2):=by
    apply Ŏ.mpr
    have:t^2 ≤ Y^2:=by
     rw[ ←  é]; exact Ĉ (Ŕ _) (by rw[N]; linarith[h.2]) 2
    have:1/Y^2*t^2 ≤ 1:=by
     rw[ῇ,Œ,ō (by positivity)]; exact this
    linarith
   have he:1 ≤ 3*Ù (-1):=by
    rw[ὸ]
    have:=ὣ
    rw[ ←  ᾃ,Ĥ (ĳ 1)]; linarith
   nlinarith[ĩ ‖ć X ((u:ℂ)+t *I)‖]
  have h1:∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    ∫ t in B..P,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=
   ᾼ G atv ((Q.const_mul 3).intervalIntegrable)
    (λ t D ↦ wu t (by rw[Ἷ G]; exact D))
  have h2:∫ t in B..P,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)) ≤ 
    ∫ t:ℝ,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
   rw[ᾟ G]
   exact setIntegral_le_integral (Q.const_mul 3) (Û (λ t ↦ by positivity))
  rw[ù] at h2
  have hq:1/(2*u-2) ≤ L/2:=by
   have:2/L ≤ 2*u-2:=by
    have:1/L ≤ u-1:=by linarith
    rw[ĕ ug] at this ⊢; nlinarith
   have h2L:0<2/L:=by positivity
   rw[ĕ (by linarith)]
   calc (1:ℝ)=L/2*(2/L):=by field_simp
    _ ≤ L/2*(2*u-2):=by gcongr
  have beg  : 0 < 2 * u - 2 := by have:0<1/L:=by positivity
                                  linarith
  have hq4:(1+1/(2*u-2))^4 ≤ L^4:=by
   apply Ĉ (by positivity); linarith
  have hYX:3*Y/X ≤ 6:=by
   rw[ĕ (by linarith)]; rw[N]; linarith
  have hpi:å π ≤ 2:=by
   rw[show (2:ℝ)=å 4 by rw[show (4:ℝ)=2^2 by norm_num,ϰ (by norm_num)]]
   exact ϝ (by linarith[ᾜ])
  have beh:2*å π*(18+3*Y/X)*(1+1/(2*u-2))^4+2 ≤ 98*L^4:=by
   have h1L:1 ≤ L^4:=Β (by linarith)
   have:2*å π*(18+3*Y/X) ≤ 2*2*24:=by
    have:0 ≤ å π:=ϒ _
    have:0 ≤ 3*Y/X:=by positivity
    nlinarith
   nlinarith[ϒ π,show 0 ≤ 3*Y/X by positivity,
    show 0 ≤ (1+1/(2*u-2))^4 by positivity]
  calc ∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 3*(98*L^4):=by linarith
   _ ≤ 300*L^4*1:=by nlinarith
   _ ≤ (15*Ù 3*M+300)*L^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
       have:0 ≤ 15*Ù 3*M:=by positivity
       nlinarith[î a0z hL4]
 ·
  set b:=1+1/L with hb
  have h1L:0<1/L:=by positivity
  have hb1:1<b:=by rw[hb]; linarith
  have hb2:b ≤ 9/8:=by
   rw[hb]; have:1/L ≤ 1/8:=by rw[ħ ug (by norm_num)]; linarith
   linarith
  obtain ⟨MF,hMF⟩:=aoi X (by linarith:(1:ℝ) ≤ Y)
  have h3l:=ahw (Ĭ X Y) (a:=1/2) (b:=b) (δ:=1/8) (M:=MF)
   (by linarith) (by norm_num)
   (by
    intro s hs
    exact (𝖑 X Y (by linarith[hs.1])).differentiableWithinAt)
   (λ s h1 h2 ↦ hMF s (by linarith) (by linarith))
   (by simpa using 𝖗 X (by linarith:(1:ℝ) ≤ Y) (σ:=1/2) (by norm_num) (by norm_num))
   (𝖗 X (by linarith:(1:ℝ) ≤ Y) (by linarith) (by linarith))
   x8 Z.le (T+4)
  have hJ1:ģ (Ĭ X Y) (1/2) ≤ M*T^((133:ℝ)/100)*L^4:=by
   refine (hK1 X Y hX hY6).trans ?_
   have h:=aoj hT
   rw[ ←  atu] at h
   have:K1*((2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X)+Y) ≤ 
     K1*(110*T^((133:ℝ)/100)*L^4):=î h a40
   have tj:0 ≤ T^((133:ℝ)/100)*L^4:=by positivity
   calc _ ≤ K1*(110*T^((133:ℝ)/100)*L^4):=this
    _=(110*K1)*(T^((133:ℝ)/100)*L^4):=by ring
    _ ≤ M*(T^((133:ℝ)/100)*L^4):=by
        apply ą _ tj; rw[hM]; linarith
    _=_:=by ring
  have hJ2:ģ (Ĭ X Y) b ≤ M*L^4:=by
   refine (alr hX hY6 hb1 (by linarith)).trans ?_
   have e:1/(2*b-2)=L/2:=by rw[hb]; field_simp; ring
   rw[e]
   have hYX:3*Y/X ≤ 6:=by
    rw[ĕ (by linarith)]; rw[N]; linarith
   refine (aok hL8 (by linarith) hYX xd.le).trans ?_
   exact ą a0y hL4
  have a41:0 ≤ ģ (Ĭ X Y) (1/2):=ă (λ _ ↦ ĩ _)
  have a42:0 ≤ ģ (Ĭ X Y) b:=ă (λ _ ↦ ĩ _)
  have hia:=ah4 (ī (Ŏ.mpr (by norm_num)) hT) w6 a41 a42 hJ1 hJ2 x8 Z.le
  have wu:∀ t∈ἇ B P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=by
   intro t D
   have h:=V t D
   exact arz xd (by simp; linarith) (by simp; linarith) (by simpa using h.1)
    (by simp; rw[N]; linarith[h.2])
  have atw:Þ (λ t:ℝ ↦ ‖Ĭ X Y ((u:ℂ)+t *I)‖^2):=
   𝖗 X (by linarith) (by linarith) (by linarith)
  have h1:∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    ∫ t in B..P,15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=
   ᾼ G atv ((atw.const_mul 15).intervalIntegrable)
    (λ t D ↦ wu t (by rw[Ἷ G]; exact D))
  have h2:∫ t in B..P,15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2 ≤ 
    15*∫ t in ż (-(T+4)) (T+4),‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=by
   rw[ὥ,ᾟ G]
   refine î ?_ (by norm_num)
   exact setIntegral_mono_set atw.integrableOn
    (Û (λ t ↦ ĩ _))
    (𝖟.trans (Set.Icc_subset_Icc ht1 ht2)).eventuallyLE
  have a00:T^((133:ℝ)/50*(1-u)) ≤ max 1 (T^((133:ℝ)/50*(1-u))):=
   ļ _ _
  calc ∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2
     ≤  15*∫ t in ż (-(T+4)) (T+4),‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=h1.trans h2
   _ ≤ 15*(ģ (Ĭ X Y) (1/2)^((b-u)/(b-1/2))*
        ģ (Ĭ X Y) b^((u-1/2)/(b-1/2))):=by gcongr
   _ ≤ 15*(Ù 3*M*L^4*T^((133:ℝ)/50*(1-u))):=by gcongr
   _ ≤ (15*Ù 3*M+300)*L^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
       have tj:0 ≤ Ù 3*M*L^4:=by positivity
       have:0 ≤ (300:ℝ)*L^4*max 1 (T^((133:ℝ)/50*(1-u))):=by positivity
       nlinarith[î a00 tj]
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma akr (tn R θ:ℝ):
  ü (3+tn*I) R θ=((3+R*Ő θ:ℝ):ℂ)+((tn+R*ľ θ:ℝ):ℂ)*I:=by
 apply Ὥ
 ·rw[akj]; simp[Complex.cos_ofReal_re]
 ·rw[𝓭]; simp[Complex.sin_ofReal_re]
lemma aeq (x:ℝ):Ñ (1+x^2) ≤ x^2:=by
 have:=Ϲ (show (0:ℝ)<1+x^2 by positivity)
 linarith
lemma aer (criticalBound : Analysis.CriticalGrowth) :∃ E:ℝ,0<E∧∀ T:ℝ,Ù 8 ≤ T → ∀ z a1 a2:ℝ,
  1/2 ≤ z → z ≤ 1 → a1 ≤ a2 → ((9 ≤ a1∧a2 ≤ T+1)∨(-(T+1) ≤ a1∧a2 ≤ -9)) → 
  ∀ θ:ℝ,∫ j in a1..a2,
   Ñ (1+‖ć ⌈T⌉₊ (ü (3+j*I) (3-z) θ)‖^2) ≤ 
    E*Ñ T^4*max 1 (T^((133:ℝ)/50*(1-z))):=by
 obtain ⟨E,x9,hC⟩:=akp criticalBound
 refine ⟨E,x9,λ T V z a1 a2 uu hs2 ha G θ ↦ ?_⟩
 obtain ⟨hT1,hL8⟩:=Ὧ V
 set R:=3-z with Y
 set u:=3+R*Ő θ with Z
 set c:=R*ľ θ with hc
 have bei:=Real.neg_one_le_cos θ
 have bcu:=Real.cos_le_one θ
 have aro:=sv θ
 have bcv:=Real.sin_le_one θ
 have hR2:2 ≤ R:=by rw[Y]; linarith
 have hR3:R ≤ 5/2:=by rw[Y]; linarith
 have x8:z ≤ u:=by rw[Z]; nlinarith
 have P:u ≤ 6:=by rw[Z]; nlinarith
 have Q:|c| ≤ R:=by
  rw[hc,Ἦ,Ċ (by linarith:(0:ℝ)<R)]
  exact mul_le_of_le_one_right (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
 have bcw:=abs_le.mp Q
 set X:=⌈T⌉₊
 have K:∀ j:ℝ,ü (3+j*I) R θ=(u:ℂ)+((j+c:ℝ):ℂ)*I:=by
  intro j; rw[akr]
 have te:∀ t:ℝ,6 ≤ |t| → (u:ℂ)+(t:ℂ)*I≠1:=by
  intro t W h
  have:=ĸ Complex.im h; simp at this
  rw[this] at W; simp at W; linarith
 have H:∀ j∈ἇ a1 a2,6 ≤ |j+c|:=by
  intro j B
  rw[Ἷ ha] at B
  rcases G with ⟨A,D⟩ | ⟨A,D⟩
  ·rw[Ċ (by linarith[B.1])]; linarith[B.1]
  ·rw[Ϟ (by linarith[B.2])]; linarith[B.2]
 have wv:è (λ j:ℝ ↦ ‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2)
   (ἇ a1 a2):=by
  have hcm:â (λ j:ℝ ↦ (u:ℂ)+((j+c:ℝ):ℂ)*I):=by fun_prop
  have wd:𝔦 (λ j:ℝ ↦ (u:ℂ)+((j+c:ℝ):ℂ)*I) (ἇ a1 a2)
    ({1}ᶜ:Set ℂ):=λ j B ↦ te _ (H j B)
  exact (((𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hcm.continuousOn wd).norm).pow 2
 have ax7:è (λ j:ℝ ↦ Ñ (1+‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2))
   (ἇ a1 a2):=
  p3 (Ἢ.add wv) (λ _ _ ↦ by positivity)
 simp_rw[K]
 calc ∫ j in a1..a2,Ñ (1+‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2)
    ≤  ∫ j in a1..a2,‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2:=
       ᾼ ha ax7.intervalIntegrable wv.intervalIntegrable
        (λ j _ ↦ aeq _)
  _ = ∫ t in (a1+c)..(a2+c),‖ć X ((u:ℂ)+(t:ℂ)*I)‖^2:=
      intervalIntegral.integral_comp_add_right (λ t:ℝ ↦ ‖ć X ((u:ℂ)+(t:ℂ)*I)‖^2) c
  _ ≤ E*Ñ T^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
      apply hC T V u (a1+c) (a2+c) (by linarith) P (by linarith)
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩
       ·left; linarith
       ·right; linarith
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩ <;> linarith
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩ <;> linarith
  _ ≤ _:=by
      have J:1 ≤ T:=by linarith
      have:T^((133:ℝ)/50*(1-u)) ≤ T^((133:ℝ)/50*(1-z)):=
       ĺ J (by linarith)
      have N:max 1 (T^((133:ℝ)/50*(1-u))) ≤ max 1 (T^((133:ℝ)/50*(1-z))):=
       max_le_max ì this
      have:0 ≤ E*Ñ T^4:=by positivity
      exact î N this
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma w9 {S f:Set ℂ} (d:f.Finite) (h:S ⊆ f):
  ∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ ρ∈f,(Ï Î ρ:ℝ):=by
 have j:S.Finite:=d.subset h
 rw[Ϛ _ j,Ϛ _ d]
 apply Ŷ
 ·intro x g; rw[Ğ] at g ⊢; exact h g
 ·intro _ _ _; positivity
lemma 𝖝 (σ a1 a2:ℝ):
  {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1 ≤ ρ.im∧ρ.im ≤ a2}.Finite:=by
 apply ((Ü (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,-,tu,adr,ahn⟩
 refine ⟨?_,h0⟩
 rw[á,Ί]
 have j:ρ.re<1:=by
  by_contra h'; exact ὅ (not_lt.mp h') h0
 have:=Ἣ ρ
 rw[Ċ tu] at this
 have g:|ρ.im| ≤ |a1|+|a2|:=by
  rw[ö]
  constructor
  ·linarith[𝕲 a1,Ŕ a2]
  ·linarith[ὡ a2,Ŕ a1]
 linarith
set_option maxHeartbeats 2000000 in
lemma aks (criticalBound : Analysis.CriticalGrowth) :∃ C2:ℝ,0<C2∧∀ T:ℝ,Ù 8 ≤ T → ∀ σ:ℝ,
  1/2+2/Ñ T ≤ σ → σ ≤ 1 → ∀ a1 a2:ℝ,a1+2 ≤ a2 → 
  ((9 ≤ a1∧a2 ≤ T+1)∨(-(T+1) ≤ a1∧a2 ≤ -9)) → 
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},
   (Ï Î ρ:ℝ) ≤ 
   C2*Ñ T^6*T^((133:ℝ)/50*(1-σ)):=by
 obtain ⟨G,x9,hC⟩:=aer criticalBound
 refine ⟨9/2*(G*Ù 3+2),by positivity, ?_⟩
 intro T hT σ abi an7 a1 a2 ha y8
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 have ug:0<L:=by linarith
 set δ:=1/L with Y
 have ahu:0<δ:=by positivity
 have bej:δ ≤ 1/8:=by rw[Y,ħ ug (by norm_num)]; linarith
 have a43:2/L=2*δ:=by rw[Y]; ring
 rw[a43] at abi
 set K:=σ-δ with A
 set R:=3-K with hR
 set η:=å ((3-σ)*δ) with hη
 set r:=å ((3-σ)^2+η^2) with hr
 have bcx:2 ≤ 3-σ:=by linarith
 have bcy:3-σ ≤ 5/2:=by linarith
 have a44:η^2=(3-σ)*δ:=ᾲ (by positivity)
 have bek:0 ≤ η:=ϒ _
 have ank:η ≤ 1:=by
  rw[hη,show (1:ℝ)=å 1 by simp]
  exact ϝ (by nlinarith)
 have a01:δ ≤ η:=by
  rw[hη]
  apply 𝕵
  nlinarith
 have U:r^2=(3-σ)^2+η^2:=ᾲ (by positivity)
 have S:0<r:=ὀ.mpr (by positivity)
 have O:0<R:=by rw[hR,A]; linarith
 have hR3:R ≤ 3:=by rw[hR,A]; linarith
 have bel:R^2-r^2=(3-σ)*δ+δ^2:=by
  rw[U,a44,hR,A]; ring
 have ze:r<R:=by
  have:r^2<R^2:=by nlinarith
  exact (pow_lt_pow_iff_left₀ S.le O.le (by norm_num)).mp this
 have ur:δ/9 ≤ Ñ (R/r):=by
  have D:=ἠ (show 0<R/r by positivity)
  have B:1-(R/r)⁻¹=(R-r)/R:=by field_simp
  rw[B] at D
  have h3:(R-r)*(R+r)=R^2-r^2:=by ring
  have h4:δ/R ≤ R-r:=by
   rw[ĕ O]
   have:(R-r)*(R+r) ≤ (R-r)*(2*R):=by
    apply î (by linarith) (by linarith)
   nlinarith
  have h5:δ/9 ≤ (R-r)/R:=by
   rw[ħ (by norm_num) O]
   have:δ/R*R=δ:=by field_simp
   nlinarith
  linarith
 set X:ℕ:=⌈T⌉₊ with atu
 have hX1:(T:ℝ) ≤ X:=Ϡ T
 have hX2:2 ≤ X:=by
  have:(2:ℝ) ≤ X:=by linarith
  exact_mod_cast this
 have a02:1/2 ≤ K:=by rw[A]; linarith
 have a03:K ≤ 1:=by rw[A]; linarith
 have hQ:=hC T hT K a1 a2 a02 a03 (by linarith) y8
 have hci:=afl (X:=X) (σ:=σ) (η:=η) (r:=r) (R:=R) (a1:=a1) (a2:=a2)
  hX2 (ἰ ahu a01) S ze (by linarith)
  (by
   intro V Z
   rcases y8 with ⟨D,B⟩ | ⟨D,B⟩
   ·rw[Ċ (by linarith[Z.1])]; linarith[Z.1]
   ·rw[Ϟ (by linarith[Z.2])]; linarith[Z.2])
  (by
   intro V _ ρ h0 bcz tu um
   rw[á,Ņ]
   have w0:ρ.re<1:=by
    by_contra h'; exact ὅ (not_lt.mp h') h0
   have zr:‖ρ-(3+V*I)‖^2=(ρ.re-3)^2+(ρ.im-V)^2:=by
    rw[ ←  𝔶,Ή]; simp; ring
   have D:(ρ.re-3)^2 ≤ (3-σ)^2:=by nlinarith
   have B:(ρ.im-V)^2 ≤ η^2:=by
    rw[ ←  é]; exact Ĉ (Ŕ _) um 2
   have:‖ρ-(3+V*I)‖^2 ≤ r^2:=by rw[zr,U]; linarith
   exact (ὄ (ċ _) S.le (by norm_num)).mp this)
  (λ θ ↦ hQ θ)
 have uj:{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1} ⊆
   {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η}:=by
  rintro ρ ⟨h0,D,B,h3,h4⟩
  exact ⟨h0,D,B,by linarith,by linarith⟩
 have u6:=w9 (𝖝 σ (a1+η) (a2-η)) uj
 set N:=∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},
  (Ï Î ρ:ℝ) with hN
 set W:=∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η},
  (Ï Î ρ:ℝ) with hN'
 have hN0:0 ≤ N:=by
  rw[hN]; exact ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 have av7:(a2-a1)*(2/(X:ℝ)^2) ≤ 1:=by
  have D:a2-a1 ≤ 2*T+2:=by rcases y8 with ⟨D,B⟩ | ⟨D,B⟩ <;> linarith
  have B:2/(X:ℝ)^2 ≤ 2/T^2:=by
   apply Ş (by norm_num) (by positivity)
   exact Ĉ (by linarith) hX1 2
  have h3:(2*T+2)*(2/T^2) ≤ 1:=by
   rw[rp,ō (by positivity)]; nlinarith
  calc (a2-a1)*(2/(X:ℝ)^2) ≤ (2*T+2)*(2/T^2):=
        Ď D B (by positivity) (by linarith)
   _ ≤ 1:=h3
 have ua:0<T:=by linarith
 have hTe:T^((133:ℝ)/50*(1-K))=Ù ((133:ℝ)/50)*T^((133:ℝ)/50*(1-σ)):=by
  have e:(133:ℝ)/50*(1-K)=(133:ℝ)/50*(1-σ)+(133/50)*(1/L):=by
   rw[A,Y]; ring
  have B:T^((133:ℝ)/50*(1/L))=Ù ((133:ℝ)/50):=by
   have h:=y3 (T:=T) (by linarith)
   rw[ ←  hL] at h
   rw[Ŵ,Ε ua.le,h,Real.exp_one_rpow]
  rw[e,œ ua,B]; ring
 have ax8:1 ≤ T^((133:ℝ)/50*(1-σ)):=
  Ἠ (by linarith) (by linarith)
 have he3:Ù ((133:ℝ)/50) ≤ Ù 3:=Ŏ.mpr (by norm_num)
 have hE1:1 ≤ Ù ((133:ℝ)/50):=qe (by norm_num)
 set P:=T^((133:ℝ)/50*(1-σ)) with hP
 have ar0:max 1 (T^((133:ℝ)/50*(1-K))) ≤ Ù 3*P:=by
  rw[hTe]
  apply max_le
  ·nlinarith
  ·exact ą he3 (by linarith)
 have hL4:1 ≤ L^4:=Β (by linarith)
 have hQ':G*L^4*max 1 (T^((133:ℝ)/50*(1-K))) ≤ G*L^4*(Ù 3*P):=
  î ar0 (Ģ x9.le (by positivity))
 have bem:W*(2*η)*Ñ (R/r) ≤ G*L^4*(Ù 3*P)+1:=by
  have:=hci; linarith
 have aah:N*(2*δ^2/9) ≤ W*(2*η)*Ñ (R/r):=by
  have D:2*δ^2/9 ≤ 2*η*Ñ (R/r):=by
   have:2*δ*(δ/9) ≤ 2*η*Ñ (R/r):=
    Ď (by linarith) ur (by positivity) (by linarith)
   linarith[show 2*δ*(δ/9)=2*δ^2/9 by ring]
  have B:N*(2*δ^2/9) ≤ N*(2*η*Ñ (R/r)):=
   î D hN0
  have h3:N*(2*η*Ñ (R/r)) ≤ W*(2*η*Ñ (R/r)):=
   ą u6 (Ģ (by positivity) (by linarith))
  linarith[show W*(2*η)*Ñ (R/r)=W*(2*η*Ñ (R/r)) by ring]
 have a45:δ^2*L^2=1:=by rw[Y]; field_simp
 have hP1:1 ≤ L^4*P:=by nlinarith
 have uq:N*(2*δ^2/9) ≤ (G*Ù 3+2)*(L^4*P):=by
  have:G*L^4*(Ù 3*P)+1 ≤ (G*Ù 3+2)*(L^4*P):=by nlinarith
  linarith
 have J:=î uq (show (0:ℝ) ≤ 9/2*L^2 by positivity)
 have e1:9/2*L^2*(N*(2*δ^2/9))=N*(δ^2*L^2):=by ring
 rw[e1,a45,ĝ] at J
 calc N ≤ 9/2*L^2*((G*Ù 3+2)*(L^4*P)):=J
  _=9/2*(G*Ù 3+2)*L^6*P:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma 𝓶 (σ T:ℝ):
  {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}.Finite:=by
 apply (𝖝 σ (-T) T).subset
 rintro ρ ⟨h0,h1,h2,h3⟩
 exact ⟨h0,h1,h2,by linarith[𝕲 ρ.im],by linarith[ὡ ρ.im]⟩
lemma als:∃ Ct:ℝ,0<Ct∧∀ T:ℝ,Ù 8 ≤ T → 
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
   (Ï Î ρ:ℝ) ≤ Ct *T*Ñ T:=by
 set S5:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ 5}
 set A:=∑ᶠ ρ∈S5,(Ï Î ρ:ℝ) with hK5
 have ben:0 ≤ A:=ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 refine ⟨A+108,by positivity,λ T hT ↦ ?_⟩
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 have ua:0<T:=by linarith
 set S:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T} with J
 have H:S.Finite:=𝓶 0 T
 set F:=H.toFinset
 rw[Ϛ _ H]
 rw[ ←  gm F (λ ρ ↦ |ρ.im|<5)]
 have P:∑ ρ∈F.filter (λ ρ ↦ |ρ.im|<5),(Ï Î ρ:ℝ) ≤ A:=by
  have V:S5.Finite:=𝓶 0 5
  rw[hK5,Ϛ _ V]
  apply Ŷ
  ·intro ρ s8
   simp only[ú,F,Ğ,J,Ἄ] at s8
   rw[Ğ]
   exact ⟨s8.1.1,s8.1.2.1,s8.1.2.2.1,s8.2.le⟩
  ·intro _ _ _; positivity
 set N:=⌈T⌉₊ with an5
 have hN1:(N:ℝ)<T+1:=ἳ ua.le
 have hN2:T ≤ (N:ℝ):=Ϡ T
 have wd:∀ ρ∈F.filter (λ ρ ↦ ¬ |ρ.im|<5),
   ⌊ρ.im⌋∈𝔫 (-(N:ℤ)-1) (N:ℤ):=by
  intro ρ s8
  simp only[ú,F,Ğ,J,Ἄ] at s8
  have hb:=abs_le.mp s8.1.2.2.2
  rw[ē]
  constructor
  ·have E:((-(N:ℤ)-1:ℤ):ℝ) ≤ ρ.im:=by push_cast; linarith
   have:=Int.floor_mono E
   rw[Int.floor_intCast] at this
   omega
  ·have:(⌊ρ.im⌋:ℝ) ≤ N:=by linarith[pc ρ.im]
   exact_mod_cast this
 rw[ ←  ὢ wd]
 have yu:∀ k∈𝔫 (-(N:ℤ)-1) (N:ℤ),
   ∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<5)).filter (λ ρ ↦ ⌊ρ.im⌋=k),
    (Ï Î ρ:ℝ) ≤ 36*L:=by
  intro k O
  by_cases te:((F.filter (λ ρ ↦ ¬ |ρ.im|<5)).filter (λ ρ ↦ ⌊ρ.im⌋=k)).Nonempty
  swap
  ·rw[Finset.not_nonempty_iff_eq_empty.mp te,ῆ]; positivity
  obtain ⟨ρ0,yw⟩:=te
  simp only[ú,F,Ğ,J,Ἄ] at yw
  set t:ℝ:=(k:ℝ)+1/2 with ht
  have x1:=pc ρ0.im
  have hk2:=nt ρ0.im
  rw[yw.2] at x1 hk2
  have ht4:4 ≤ |t|:=by
   have Q:=yw.1.2
   push Not at Q
   rcases ų 0 ρ0.im with tj | X
   ·rw[ġ tj] at Q; rw[Ċ (by linarith)]; linarith
   ·rw[Ϟ X] at Q; rw[Ϟ (by linarith)]; linarith
  have W:|t| ≤ T+2:=by
   rw[ē] at O
   have E:((-(N:ℤ)-1:ℤ):ℝ) ≤ k:=by exact_mod_cast O.1
   have h2:(k:ℝ) ≤ N:=by exact_mod_cast O.2
   push_cast at E
   rw[ö]; constructor <;> linarith
  have G:=Ê.𝖓 ht4
  set B:={ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)}
  have U:B.Finite:=by
   apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
   rintro ρ ⟨h0,s8⟩; exact ⟨s8,h0⟩
  rw[Ϛ _ U] at G
  refine ī ?_ (G.trans ?_)
  ·apply Ŷ
   ·intro ρ s8
    simp only[ú,F,Ğ,J,Ἄ] at s8
    rw[Ğ]
    refine ⟨s8.1.1.1, ?_⟩
    rw[á,Ņ]
    have w0:ρ.re<1:=by
     by_contra h'; exact ὅ (not_lt.mp h') s8.1.1.1
    have Y:=pc ρ.im
    have hf2:=nt ρ.im
    rw[s8.2] at Y hf2
    have zr:‖ρ-((3/2:ℂ)+t *I)‖^2=(ρ.re-3/2)^2+(ρ.im-t)^2:=by
     rw[ ←  𝔶,Ή]; simp; ring
    have E:(ρ.re-3/2)^2 ≤ 9/4:=by nlinarith[s8.1.1.2.2.1]
    have h2:(ρ.im-t)^2 ≤ 1/4:=by rw[ht]; nlinarith
    have:‖ρ-((3/2:ℂ)+t *I)‖^2 ≤ (11/5)^2:=by rw[zr]; nlinarith
    exact (ὄ (ċ _) (by norm_num) (by norm_num)).mp this
   ·intro _ _ _; positivity
  ·
   have E:1800*t^2 ≤ T^3:=by
    have:t^2 ≤ (T+2)^2:=by
     rw[ ←  é]; exact Ĉ (Ŕ _) W 2
    nlinarith
   have h2:Ñ (1800*t^2) ≤ 3*L:=by
    have e:Ñ (T^3)=3*L:=by rw[ń,hL]; push_cast; ring
    rw[ ←  e]
    have t8:0<t^2:=by
     have:(0:ℝ)< |t|:=by linarith
     rw[ ←  é]; positivity
    exact ĥ (by positivity) E
   linarith
 have D:=đ yu
 rw[ķ,ᾴ,Ł] at D
 have hc:(((N:ℤ)+1-(-(N:ℤ)-1)).toNat:ℝ)=2*N+2:=by
  have:((N:ℤ)+1-(-(N:ℤ)-1))=((2*N+2:ℕ):ℤ):=by push_cast; ring
  rw[this,𝖃]; push_cast; ring
 rw[hc] at D
 have hTL:1 ≤ T*L:=by nlinarith
 have h3:(2*(N:ℝ)+2)*(36*L) ≤ 108*(T*L):=by nlinarith
 have h4:A ≤ A*(T*L):=by nlinarith
 calc _ ≤ A+(2*(N:ℝ)+2)*(36*L):=Ŝ P D
  _ ≤ A*(T*L)+108*(T*L):=by linarith
  _=(A+108)*T*L:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma xu {F:Finset ℂ} {f:Set ℂ} (d:f.Finite) (h:∀ ρ∈F,ρ∈f):
  ∑ ρ∈F,(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ ρ∈f,(Ï Î ρ:ℝ):=by
 rw[Ϛ _ d]
 apply Ŷ
 ·intro x g; rw[Ğ]; exact h x g
 ·intro _ _ _; positivity
lemma aes {T σ:ℝ} (A:Ù 8 ≤ T) (hσ:σ<1/2+2/Ñ T):
  T ≤ Ù 6*T^((133:ℝ)/50*(1-σ)):=by
 obtain ⟨k,B⟩:=Ὧ A
 have j:0<T:=by linarith
 set L:=Ñ T with F
 have f:0<L:=by linarith
 have E:(1:ℝ)-6/L ≤ (133:ℝ)/50*(1-σ):=by
  have:(133:ℝ)/50*(1-σ)>=(133:ℝ)/50*(1/2-2/L):=by nlinarith
  have G:6/L ≤ 6/8:=by rw[ħ f (by norm_num)]; linarith
  have e:(133:ℝ)/50*(1/2-2/L)=133/100-(133/25)*(1/L):=by ring
  have H:(6:ℝ)/L=6*(1/L):=by ring
  have C:1/L ≤ 1/8:=by rw[ħ f (by norm_num)]; linarith
  nlinarith[show (0:ℝ)<1/L by positivity]
 have D:T^((1:ℝ)-6/L)=T*Ù (-6):=by
  have d:=y3 (T:=T) (by linarith)
  rw[ ←  F] at d
  rw[rg j,Ϸ,show (6:ℝ)/L=6*(1/L) by ring,Ŵ (6:ℝ),
   Ε j.le,d,Real.exp_one_rpow,ᾃ,ὸ]
 have q:T^((1:ℝ)-6/L) ≤ T^((133:ℝ)/50*(1-σ)):=
  ĺ (by linarith) E
 rw[D] at q
 have z:Ù 6*Ù (-6)=1:=by rw[ ←  Į]; simp
 calc T=Ù 6*(T*Ù (-6)):=by rw[Ŵ T, ←  ϋ,z,Œ]
  _ ≤ _:=by gcongr
lemma w843_density_exact (criticalBound : Analysis.CriticalGrowth) :
  ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 2 ≤ T →
   (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ=0 ∧ σ≤ρ.re ∧ 0<ρ.re ∧ |ρ.im|≤T},
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C*T^(((133:ℝ)/50)*(1-σ))*Real.log T^(6:ℝ) :=by
 obtain ⟨Q,hC2,Z⟩:=aks criticalBound
 obtain ⟨z,hCt,a46⟩:=als
 set S8:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ Ù 8}
 have V:S8.Finite:=𝓶 0 (Ù 8)
 set G:=∑ᶠ ρ∈S8,(Ï Î ρ:ℝ) with W
 have beo:0 ≤ G:=ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 refine ⟨10*G+Ù 6*z+2*Q, by positivity, λ σ T hT ↦ ?_⟩
 set C:=10*G+Ù 6*z+2*Q with hC
 have x9:0 ≤ C:=by positivity
 set S:={ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T} with hS
 have agw:S.Finite:=𝓶 σ T
 have ua:0<T:=by linarith
 have aax:0 ≤ Ñ T:=ĵ (by linarith)
 have hB:Ñ T^(6:ℝ)=Ñ T^(6:ℕ):=by
  rw[show (6:ℝ)=((6:ℕ):ℝ) by norm_num,ϊ]
 rw[hB]
 by_cases U:1 ≤ σ
 ·
  have ayb:S=∅:=by
   ext ρ
   simp only[hS,Ἄ,Set.mem_empty_iff_false,iff_false]
   rintro ⟨D,E,-,-⟩
   exact ὅ (by linarith) D
  rw[ayb,finsum_mem_empty]
  positivity
 push Not at U
 have hP1:1 ≤ T^((133:ℝ)/50*(1-σ)):=Ἠ (by linarith) (by linarith)
 rcases Ῐ T (Ù 8) with hTs | H
 ·
  have E:∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ G:=by
   rw[W]
   apply w9 V
   rintro ρ ⟨D,E,q,M⟩
   exact ⟨D,q.le,q,by linarith⟩
  have hl2:(1:ℝ)/10 ≤ Ñ T^6:=by
   have:=ὠ
   have q:Ñ 2 ≤ Ñ T:=ĥ (by norm_num) hT
   have:(0.69:ℝ)^6 ≤ Ñ T^6:=Ĉ (by norm_num) (by linarith) 6
   have M:(1:ℝ)/10 ≤ (0.69:ℝ)^6:=by norm_num
   linarith
  have R:10*G ≤ C:=by rw[hC]; have:=ĳ 6; nlinarith
  calc _ ≤ G:=E
   _=10*G*(1/10):=by ring
   _ ≤ C*(T^((133:ℝ)/50*(1-σ))*Ñ T^6):=by
       apply Ď R _ (by norm_num) x9
       nlinarith
   _=_:=by ring
 obtain ⟨hT1,hL8⟩:=Ὧ H
 set L:=Ñ T with hL
 have hL6:1 ≤ L^6:=Β (by linarith)
 have hX:1 ≤ L^6*T^((133:ℝ)/50*(1-σ)):=by nlinarith
 rcases Ῐ σ (1/2+2/L) with a47 | Y
 ·
  have E:∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ 
    ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
     (Ï Î ρ:ℝ):=by
   apply w9 (𝓶 0 T)
   rintro ρ ⟨D,E,q,M⟩
   exact ⟨D,q.le,q,M⟩
  have q:=a46 T H
  have M:=aes H a47
  have hLL:L ≤ L^6:=by
   have:1 ≤ L^5:=Β (by linarith)
   nlinarith
  have h4:z *T*L ≤ (Ù 6*z)*(T^((133:ℝ)/50*(1-σ))*L^6):=by
   have h5:z *T ≤ z *(Ù 6*T^((133:ℝ)/50*(1-σ))):=
    î M hCt.le
   have h6:z *T*L ≤ z *(Ù 6*T^((133:ℝ)/50*(1-σ)))*L^6:=
    Ď h5 hLL (by linarith) (by positivity)
   linarith[show z *(Ù 6*T^((133:ℝ)/50*(1-σ)))*L^6=
    (Ù 6*z)*(T^((133:ℝ)/50*(1-σ))*L^6) by ring]
  have hCe:Ù 6*z ≤ C:=by rw[hC]; linarith
  calc _ ≤ z *T*L:=E.trans q
   _ ≤ (Ù 6*z)*(T^((133:ℝ)/50*(1-σ))*L^6):=h4
   _ ≤ C*(T^((133:ℝ)/50*(1-σ))*L^6):=
       ą hCe (by positivity)
   _=_:=by ring
 ·
  set F:=agw.toFinset
  rw[Ϛ _ agw]
  rw[ ←  gm F (λ ρ ↦ |ρ.im|<10)]
  rw[ ←  gm (F.filter (λ ρ ↦ ¬ |ρ.im|<10))
   (λ ρ ↦ 0<ρ.im)]
  have u3:∀ ρ∈F,Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T:=by
   intro ρ s8; rw[Ğ] at s8; exact s8
  have aah:∑ ρ∈F.filter (λ ρ ↦ |ρ.im|<10),(Ï Î ρ:ℝ) ≤ G:=by
   rw[W]
   apply xu V
   intro ρ s8
   rw[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1
   have:(10:ℝ) ≤ Ù 8:=by
    have:=(Ὧ (le_refl (Ù 8))).1; linarith
   exact ⟨D,q.le,q,by linarith[s8.2]⟩
  have tj:=Z T H σ Y U.le 9 (T+1) (by linarith) (Or.inl ⟨ì,ì⟩)
  have ae9:=Z T H σ Y U.le (-(T+1)) (-9) (by linarith) (Or.inr ⟨ì,ì⟩)
  have hp:∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<10)).filter (λ ρ ↦ 0<ρ.im),
    (Ï Î ρ:ℝ) ≤ Q*L^6*T^((133:ℝ)/50*(1-σ)):=by
   refine ī (xu (𝖝 σ (9+1) (T+1-1)) ?_) tj
   intro ρ s8
   simp only[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1.1
   have J:=s8.1.2
   push Not at J
   rw[Ċ s8.2] at J M
   exact ⟨D,E,q,by linarith,by linarith⟩
  have hn:∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<10)).filter (λ ρ ↦ ¬ 0<ρ.im),
    (Ï Î ρ:ℝ) ≤ Q*L^6*T^((133:ℝ)/50*(1-σ)):=by
   refine ī (xu (𝖝 σ (-(T+1)+1) (-9-1)) ?_) ae9
   intro ρ s8
   simp only[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1.1
   have J:=s8.1.2
   push Not at J
   have a06:ρ.im ≤ 0:=by have:=s8.2; push Not at this; exact this
   rw[abs_of_nonpos a06] at J M
   exact ⟨D,E,q,by linarith,by linarith⟩
  have R:G+2*Q ≤ C:=by
   rw[hC]; have:=ĳ 6; nlinarith
  calc _ ≤ G+(Q*L^6*T^((133:ℝ)/50*(1-σ))+
        Q*L^6*T^((133:ℝ)/50*(1-σ))):=Ŝ aah (Ŝ hp hn)
   _ ≤ (G+2*Q)*(L^6*T^((133:ℝ)/50*(1-σ))):=by nlinarith
   _ ≤ C*(L^6*T^((133:ℝ)/50*(1-σ))):=
       ą R (by positivity)
   _=_:=by ring

end É
end

end Fleet687.ZeroFreeRegion

namespace Fleet687.SummedZeros
open Complex Real Filter Finset

def ShortWindow : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let x : ℝ := n
    let h := x^((5:ℝ)/8)
    let T := x^((799:ℝ)/2128)
    let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (y:ℂ)^ρ / ρ
    ‖Z (x+h) - Z x‖ ≤ h/4

/-- A Vinogradov-type zero-free strip at every fixed logarithmic strength. -/
def H1 : Prop :=
  ∀ K:ℝ,∃ afb:ℝ,∀ ρ:ℂ,riemannZeta ρ=0 → 0<ρ.re → afb ≤ |ρ.im| → 
    ρ.re ≤ 1-K*Real.log (Real.log |ρ.im|)/Real.log |ρ.im|

/-- The zero-density exponent furnished by the classical critical-line estimate. -/
def H2 : Prop :=
  ∃ B C : ℝ, ∀ σ T : ℝ, 2 ≤ T →
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C*T^(((133:ℝ)/50)*(1-σ))*Real.log T^B

lemma zero_re_lt_one {ρ:ℂ} (h:riemannZeta ρ=0):ρ.re<1:=by by_contra h'; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h') h
lemma finite_zeros (T:ℝ):({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T} : Set ℂ).Finite:=
 ((isCompact_closedBall (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset λ ρ ⟨c,d,g⟩ ↦
  ⟨by rw[Metric.mem_closedBall,dist_zero_right]; have:=Complex.norm_le_abs_re_add_abs_im ρ; rw[abs_of_pos d] at this; linarith[zero_re_lt_one c],c⟩
lemma variation_of_complex_power {a b:ℝ} (q:0<a) (j:a ≤ b) {ρ:ℂ} (z:ρ≠0) (B:ρ.re ≤ 1):
  ‖((b:ℂ)^ρ-(a:ℂ)^ρ)/ρ‖ ≤ (b-a)*a^(ρ.re-1):=by
 have:=(convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ u k ↦ by simpa using (hasDerivAt_ofReal_cpow_const' (lt_of_lt_of_le q k.1).ne' (r:=ρ-1) (by intro h; apply z; linear_combination h)).hasDerivWithinAt)
  (λ u k ↦ by rw[Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le q k.1)]; simpa using Real.rpow_le_rpow_of_nonpos q k.1 (by linarith))
  (Set.left_mem_Icc.mpr j) (Set.right_mem_Icc.mpr j)
 rw[← sub_div,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at this; linarith
lemma weight_bound_of_slices (F:Finset ℂ) (m:ℂ → ℝ) (H:∀ ρ,0 ≤ m ρ) {x η:ℝ} (O:1 ≤ x) {J:ℕ} (K:0<J) (B:Real.log x ≤ J)
  (M:∀ ρ∈F,0 ≤ ρ.re∧ρ.re ≤ 1-η∧ρ.re<1):
  ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ Real.exp 1*∑ j∈(Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   x^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ:=by
 classical
 have k:(0:ℝ)<J:=by exact_mod_cast K
 set A:=(Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)
 set g:ℕ → ℂ → ℝ:=λ j ρ ↦ if (j:ℝ)/J ≤ ρ.re then Real.exp 1*(x^((j:ℝ)/J-1)*m ρ) else 0 with E
 have G:∀ j ρ,0 ≤ g j ρ:=λ j ρ ↦ by
  simp only[E]; split_ifs
  ·exact mul_nonneg (Real.exp_pos 1).le (mul_nonneg (by positivity) (H ρ))
  ·rfl
 have C:∀ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ j∈A,g j ρ:=λ ρ L ↦ by
  obtain ⟨S,hη,T⟩:=M ρ L
  set q:=⌊ρ.re*J⌋₊
  have N:(q:ℝ) ≤ ρ.re*J:=Nat.floor_le (by positivity)
  have Q:ρ.re*J<q+1:=Nat.lt_floor_add_one _
  have hσ:(q:ℝ)/J ≤ ρ.re:=by rw[div_le_iff₀ k]; linarith
  have hσ':ρ.re-(q:ℝ)/J ≤ 1/J:=by rw[sub_le_iff_le_add,← add_div,le_div_iff₀ k]; linarith
  have D:m ρ*x^(ρ.re-1) ≤ g q ρ:=by
   simp only[E,if_pos hσ]
   have P:x^(ρ.re-1)=x^(ρ.re-(q:ℝ)/J)*x^((q:ℝ)/J-1):=by rw[← Real.rpow_add (by linarith)]; ring_nf
   have R:x^(ρ.re-(q:ℝ)/J) ≤ Real.exp 1:=(Real.rpow_le_rpow_of_exponent_le O hσ').trans (by rw[Real.rpow_def_of_pos (by linarith),mul_one_div,Real.exp_le_exp,div_le_one k]; exact B)
   rw[P]; nlinarith[mul_le_mul_of_nonneg_right R (mul_nonneg (by positivity:0 ≤ x^((q:ℝ)/J-1)) (H ρ))]
  exact D.trans (Finset.single_le_sum (λ j _ ↦ G j ρ)
   (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast (show (q:ℝ)<J by nlinarith)),hσ.trans hη⟩))
 calc ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ ρ∈F,∑ j∈A,g j ρ:=Finset.sum_le_sum C
  _=∑ j∈A,∑ ρ∈F,g j ρ:=Finset.sum_comm
  _=_:=by rw[Finset.mul_sum]; exact Finset.sum_congr rfl λ j _ ↦ by rw[Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]; exact Finset.sum_congr rfl λ ρ _ ↦ by simp only[E]; split_ifs <;> ring
theorem variation : H1 → H2 → ShortWindow := by
 classical
 intro zeroFree density
 obtain ⟨B₀,C₀,hCD⟩ := density
 set A : ℝ := max ((133:ℝ)/50) 2
 set B := max B₀ 0
 set M := max C₀ 0
 have hA2 : 2 ≤ A := le_max_right _ _
 have Apos : 0 < A := by linarith
 set θ₁ : ℝ := 1329/2128
 set δ := 1-A*(1-θ₁)
 set K := (B+3)/δ
 have hδ : 0 < δ := by norm_num [δ,θ₁,A]
 have hθ₁ : (1:ℝ)/2 ≤ θ₁ ∧ θ₁ < 5/8 := by norm_num [θ₁]
 have ya:0 ≤ K:=div_nonneg (by linarith[le_max_right B₀ 0]) hδ.le
 obtain ⟨afb,azz⟩:=zeroFree K
 set U:=max afb (Real.exp (Real.exp 1))
 obtain ⟨xg,ajv,aah⟩:∃ xg:ℝ,0<xg∧∀ ρ∈{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ U},ρ.re ≤ 1-xg:=by
  set F:=(finite_zeros U).toFinset
  by_cases te:F.Nonempty
  ·obtain ⟨z,ñ,hmin⟩:=F.exists_min_image (λ ρ ↦ 1-ρ.re) te
   exact ⟨1-z.re,by linarith[zero_re_lt_one ((Set.Finite.mem_toFinset _).mp ñ).1],λ ρ hρ ↦ by linarith[hmin ρ ((Set.Finite.mem_toFinset _).mpr hρ)]⟩
  ·exact ⟨1,one_pos,λ ρ hρ ↦ absurd ⟨ρ,(Set.Finite.mem_toFinset _).mpr hρ⟩ te⟩
 have h1:Filter.Tendsto (λ T ↦ K*(Real.log (Real.log T)/Real.log T)) Filter.atTop (nhds 0):=by
  simpa using ((show Filter.Tendsto (λ u ↦ Real.log u/u) Filter.atTop (nhds 0) by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop).const_mul K
 obtain ⟨ahp,ant⟩:=((h1.eventually (gt_mem_nhds ajv)).and (Filter.eventually_ge_atTop U)).exists_forall_of_atTop
 have hZ':∀ T ≥ ahp,∀ ρ∈{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},ρ.re ≤ 1-K*Real.log (Real.log T)/Real.log T:=λ T hT ρ ⟨awl,tu,um⟩ ↦ by
  obtain ⟨v7,hTT⟩:=ant T hT; rw[mul_div_assoc]
  by_cases wz:|ρ.im| ≤ U
  ·linarith[aah ρ ⟨awl,tu,wz⟩]
  ·push Not at wz
   have he:Real.exp (Real.exp 1) ≤ |ρ.im| :=(le_max_right _ _).trans wz.le
   have aej:Real.exp 1 ≤ Real.log |ρ.im| :=by rw[Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) he)]; exact he
   have aay:Real.log |ρ.im| ≤ Real.log T:=Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) he) um
   have:=mul_le_mul_of_nonneg_left (Real.log_div_self_antitoneOn (Set.mem_Ici.mpr aej) (Set.mem_Ici.mpr (aej.trans aay)) aay) ya
   have abh:=azz ρ awl tu ((le_max_left _ _).trans wz.le); rw[mul_div_assoc] at abh; linarith
 have ev := (Filter.eventually_ge_atTop (max 2 (Real.exp 1))).and
   ((tendsto_rpow_atTop (by norm_num [θ₁] : 0<(1:ℝ)-θ₁)).eventually_ge_atTop
     (max (max 2 ahp) (Real.exp (24*Real.exp 1*M+1))))
 obtain ⟨X,hX⟩:=ev.exists_forall_of_atTop
 rw[ShortWindow,eventually_atTop]; refine ⟨max ⌈X⌉₊ 2,λ x hx ↦ ?_⟩
 have hxX:X ≤ (x:ℝ):=(Nat.le_ceil X).trans (by exact_mod_cast le_trans (le_max_left _ _) hx)
 obtain ⟨hxe,anx⟩:=hX (x:ℝ) hxX
 set k:ℝ:=(x:ℝ); set T:=k^(1-θ₁); set h:=k^((5:ℝ)/8)
 have a3v:2 ≤ k:=(le_max_left _ _).trans hxe; have Q:0<k:=by linarith
 have hT2:2 ≤ T:=((le_max_left _ _).trans (le_max_left _ _)).trans anx
 have awo:ahp ≤ T:=((le_max_right _ _).trans (le_max_left _ _)).trans anx
 have ua:0<T:=by linarith
 have hh0:0<h:=Real.rpow_pos_of_pos Q _
 have a8e:1 ≤ Real.log k:=by rw[Real.le_log_iff_exp_le Q]; exact (le_max_right _ _).trans hxe
 have as4:24*Real.exp 1*M+1 ≤ Real.log T:=by rw[Real.le_log_iff_exp_le ua]; exact (le_max_right _ _).trans anx
 have as9:0 ≤ M:=le_max_right _ _
 have apv:1 ≤ Real.log T:=by linarith[show 0 ≤ 24*Real.exp 1*M by positivity]
 have hLT:Real.log T=(1-θ₁)*Real.log k:=Real.log_rpow Q _
 set F:=(finite_zeros T).toFinset with hF; set m:ℂ → ℝ:=λ ρ ↦ (analyticOrderNatAt riemannZeta ρ:ℝ)
 set η:=K*Real.log (Real.log T)/Real.log T; set S:=∑ ρ∈F,m ρ*k^(ρ.re-1); set J:=⌈Real.log k⌉₊
 have a3y : (J : ℝ) ≤ 6 * Real.log T := by
   have ceiling_bound : (J : ℝ) < Real.log k + 1 :=
     Nat.ceil_lt_add_one (by linarith only [a8e])
   rw [hLT]
   dsimp only [θ₁]
   linarith only [ceiling_bound, a8e]
 have hNj:∀ j∈(Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   k^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ ≤ M*(1/Real.log T^3):=λ j hj ↦ by
  rw[Finset.mem_filter] at hj; set σ:ℝ:=(j:ℝ)/J
  have abi:σ ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_range.mp hj.1).le) (by positivity)
  have hN:=hCD σ T hT2
  have arl:{ρ:ℂ | riemannZeta ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}=↑(F.filter (λ ρ ↦ σ ≤ ρ.re)):=by
   ext ρ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hF, Set.Finite.mem_toFinset]; tauto
  rw[arl,finsum_mem_coe_finset] at hN
  have hN':∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ M*(T^(A*(1-σ))*Real.log T^B):=hN.trans (by
   have hTA:T^(((133:ℝ)/50)*(1-σ)) ≤ T^(A*(1-σ)):=Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
   have hTB:Real.log T^B₀ ≤ Real.log T^B:=Real.rpow_le_rpow_of_exponent_le apv (le_max_left _ _)
   calc C₀*T^(((133:ℝ)/50)*(1-σ))*Real.log T^B₀ ≤ M*T^(((133:ℝ)/50)*(1-σ))*Real.log T^B₀:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    _ ≤ M*(T^(A*(1-σ))*Real.log T^B):=by rw[mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hTA hTB (by positivity) (by positivity)) as9)
  have anu:k^(σ-1)*T^(A*(1-σ))*Real.log T^B ≤ 1/Real.log T^3:=by
   set L:=Real.log (Real.log T) with hL
   have vc:0 ≤ L:=Real.log_nonneg apv
   have W:0<Real.log T:=by linarith
   have a3t:1/Real.log T^3=Real.exp (-(3*L)):=by rw[Real.exp_neg,← Real.exp_log W,← hL,← Real.exp_nat_mul]; push_cast; rw[one_div]
   rw[Real.rpow_def_of_pos Q,Real.rpow_def_of_pos ua,Real.rpow_def_of_pos W,← hL,← Real.exp_add,← Real.exp_add,a3t,Real.exp_le_exp]
   have h1:K*L ≤ (1-σ)*Real.log T:=by
    have:K*L/Real.log T ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith
    rwa[div_le_iff₀ W] at this
   have h2:0 ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith[div_nonneg (mul_nonneg ya vc) W.le]
   have h3:Real.log T ≤ Real.log k:=by rw[hLT]; nlinarith
   have h5:δ*(K*L) ≤ δ*((1-σ)*Real.log k):=mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 h2)) hδ.le
   have h6:δ*K=B+3:=by dsimp[K]; field_simp
   rw[hLT] at *; nlinarith
  calc k^(σ-1)*∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ k^(σ-1)*(M*(T^(A*(1-σ))*Real.log T^B)):=mul_le_mul_of_nonneg_left hN' (by positivity)
   _=M*(k^(σ-1)*T^(A*(1-σ))*Real.log T^B):=by ring
   _ ≤ M*(1/Real.log T^3):=mul_le_mul_of_nonneg_left anu as9
 have bdx:S ≤ 1/4:=by
  have hsum:=Finset.sum_le_sum hNj; rw[Finset.sum_const,nsmul_eq_mul] at hsum
  have awp:(((Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)).card:ℝ) ≤ J:=by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hS1:S ≤ Real.exp 1*((J:ℝ)*(M*(1/Real.log T^3))):=
   (weight_bound_of_slices F m (λ _ ↦ Nat.cast_nonneg _) (by linarith) (Nat.ceil_pos.mpr (by linarith)) (Nat.le_ceil _)
    (λ ρ s8 ↦ let a:=(Set.Finite.mem_toFinset _).mp s8; ⟨a.2.1.le,hZ' T awo ρ a,zero_re_lt_one a.1⟩)).trans
   (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right awp (by positivity))) (Real.exp_pos 1).le)
  have hS2:Real.exp 1*((J:ℝ)*(M*(1/Real.log T^3))) ≤ 6*Real.exp 1*M/Real.log T^2:=
   (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a3y (by positivity)) (Real.exp_pos 1).le).trans (le_of_eq (by field_simp))
  have:6*Real.exp 1*M/Real.log T^2 ≤ 1/4:=by rw[div_le_iff₀ (by positivity)]; nlinarith[Real.exp_pos 1]
  linarith
 set Z:ℝ → ℂ:=λ y ↦ ∑ ρ∈F,(analyticOrderNatAt riemannZeta ρ:ℂ)*(y:ℂ)^ρ/ρ
 have awr:‖Z (k+h)-Z k‖ ≤ h*S:=by
  dsimp[Z]; rw[← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum λ ρ s8 ↦ ?_)
  have a:=(Set.Finite.mem_toFinset _).mp s8
  have hb:=variation_of_complex_power Q (by linarith:k ≤ k+h) (fun hz => (ne_of_gt a.2.1) (congrArg Complex.re hz)) (zero_re_lt_one a.1).le
  rw[show (analyticOrderNatAt riemannZeta ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ-(analyticOrderNatAt riemannZeta ρ:ℂ)*(k:ℂ)^ρ/ρ=
   (analyticOrderNatAt riemannZeta ρ:ℂ)*((((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ) by ring,norm_mul,Complex.norm_natCast]
  simp only[add_sub_cancel_left] at hb
  calc (m ρ)*‖(((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ‖ ≤ m ρ*(h*k^(ρ.re-1)):=mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
   _=h*(m ρ*k^(ρ.re-1)):=by ring
 have variation : ‖Z (k+h)-Z k‖ ≤ h/4 :=
  awr.trans (by nlinarith [mul_le_mul_of_nonneg_left bdx hh0.le])
 have same : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T} = ↑F := by
  simpa only [hF] using (Set.Finite.coe_toFinset (finite_zeros T)).symm
 have height : 1-θ₁ = (799:ℝ)/2128 := by norm_num [θ₁]
 change ‖(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ k^((799:ℝ)/2128)},
     (analyticOrderNatAt riemannZeta ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ)-
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ k^((799:ℝ)/2128)},
     (analyticOrderNatAt riemannZeta ρ:ℂ)*(k:ℂ)^ρ/ρ)‖ ≤ h/4
 rw [← height]
 change ‖(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, (analyticOrderNatAt riemannZeta ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ)-
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, (analyticOrderNatAt riemannZeta ρ:ℂ)*(k:ℂ)^ρ/ρ)‖ ≤ h/4
 rw [same, finsum_mem_coe_finset, finsum_mem_coe_finset]
 exact variation

end Fleet687.SummedZeros

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H4 := by
  intro critical
  obtain ⟨C, _, estimate⟩ := Fleet687.ZeroFreeRegion.É.w843_density_exact critical
  exact Fleet687.SummedZeros.variation Fleet687.ZeroFreeRegion.Ì.ao5 ⟨6, C, estimate⟩
